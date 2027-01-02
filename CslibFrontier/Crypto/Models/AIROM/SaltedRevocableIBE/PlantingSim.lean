/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.PlantingStep
import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.Internal.OracleAux

/-!
# Phase 1 and Phase 2 Simulation Projection for Salted Revocable IBE

Internal proof module projecting good trajectories of the passive tracker (`revIbeTrackPhase1`,
`revIbeTrackPhase2`) onto the trapdoor-free BDH simulator (`revIbeBdhSimPhase1`,
`revIbeBdhSimPhase2`):

* `good_keyFree_back_phase2`, `good_keyFree_back_phase1`: backward propagation of `KeyFree` and
  `GoodTrackState` through Phase 2 and Phase 1.
* `tsum_eval_trackPhase2_le_bdhSimPhase2`, `tsum_eval_trackPhase1_le_bdhSimPhase1`: expectation
  projection bounds from passive tracking to the trapdoor-free BDH simulator.
-/

namespace Cslib.Crypto.AIROM.SaltedRevocableIBE.Internal

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal NNReal Probability

variable {F Salt Id Epoch G₁ G₂ Gₜ State Req : Type} {mLen : ℕ}
  [Field F]
  [AddCommGroup G₂] [Module F G₂]
  [DecidableEq Salt] [DecidableEq Id] [DecidableEq Epoch] [LE Epoch] [DecidableLE Epoch]

/-! ### Phase 2 Backward Propagation and Expectation Projection -/

/-- Backward propagation of `KeyFree` and `GoodTrackState` through `revIbeTrackPhase2`. -/
public theorem good_keyFree_back_phase2 (mode : Bool) (g₂ : G₂) (pk₁ : G₁) (pk₂ : G₂)
    (a : Salt) (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (chalId : Id) (chalEp : Epoch)
    (x₀ : Id ⊕ (Id × Epoch)) (targetIdx : ℕ)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) :
    ∀ (rem : ℕ) (skLog : List Id) (kuLog revLog : List (Id × Epoch))
      (st : Option State) (rep : RevIbeReply G₁ G₂ mLen) (tr : RevIbeTrackState Id Epoch G₁ Gₜ)
      (skLog₂ : List Id) (kuLog₂ : List (Id × Epoch)) (tr₂ : RevIbeTrackState Id Epoch G₁ Gₜ),
      (skLog₂, kuLog₂, tr₂) ∈ (ProbComp.eval (revIbeTrackPhase2 mode g₂ pk₁ pk₂ a H0 tId tEp chalId
        chalEp B rem skLog kuLog revLog st rep tr)).support →
      KeyFree mode x₀ skLog₂ kuLog₂ → GoodTrackState x₀ targetIdx tr₂ →
      KeyFree mode x₀ skLog kuLog ∧ GoodTrackState x₀ targetIdx tr := by
  intro rem
  induction rem with
  | zero =>
    intro skLog kuLog revLog st rep tr skLog₂ kuLog₂ tr₂ hz hkf hgood
    unfold revIbeTrackPhase2 at hz
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
    rcases hz with ⟨⟨act, tr'⟩, h0, h1⟩
    have heq : (skLog₂, kuLog₂, tr₂) = (skLog, kuLog, tr') := by
      cases act <;> simpa [ProbComp.eval_pure] using h1
    rcases Prod.mk.inj heq with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    exact ⟨hkf, good_of_mem_support_runWith_det _ _
      (trackOracle_back mode g₂ a H0 tId tEp x₀ targetIdx) _ tr (act, tr₂)
      (by simpa [eval_runState] using h0) hgood⟩
  | succ rem' ih =>
    intro skLog kuLog revLog st rep tr skLog₂ kuLog₂ tr₂ hz hkf hgood
    unfold revIbeTrackPhase2 at hz
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
    rcases hz with ⟨⟨act, tr'⟩, h0, h1⟩
    have hstep : KeyFree mode x₀ skLog kuLog ∧ GoodTrackState x₀ targetIdx tr' := by
      cases act with
      | guess _ | challenge _ _ _ _ =>
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl, rfl⟩
        exact ⟨hkf, hgood⟩
      | extract id st' =>
        dsimp only at h1
        by_cases hforb :
            id = chalId ∧ ((chalId, chalEp) ∈ kuLog ∨ revIbeIsRevoked revLog chalId chalEp = false)
        · rw [ite_eq_left hforb] at h1
          exact ih _ _ _ _ _ _ _ _ _ h1 hkf hgood
        · rw [ite_eq_right hforb] at h1
          obtain ⟨hkf', hg'⟩ := ih _ _ _ _ _ _ _ _ _ h1 hkf hgood
          exact keyFree_good_back_cons_sk hkf' hg'
      | keyUpdate id ep st' =>
        dsimp only at h1
        by_cases hforb :
            revIbeIsRevoked revLog id ep ∨ (id = chalId ∧ ep = chalEp ∧ chalId ∈ skLog)
        · rw [ite_eq_left hforb] at h1
          exact ih _ _ _ _ _ _ _ _ _ h1 hkf hgood
        · rw [ite_eq_right hforb] at h1
          obtain ⟨hkf', hg'⟩ := ih _ _ _ _ _ _ _ _ _ h1 hkf hgood
          exact keyFree_good_back_cons_ku hkf' hg'
      | revoke _ _ _ => exact ih _ _ _ _ _ _ _ _ _ h1 hkf hgood
    exact ⟨hstep.1, good_of_mem_support_runWith_det _ _
      (trackOracle_back mode g₂ a H0 tId tEp x₀ targetIdx) _ tr (act, tr')
      (by simpa [eval_runState] using h0) hstep.2⟩

private theorem tsum_phase2_zero_of_not_good {mode : Bool} {g₂ : G₂} {pk₁ : G₁} {pk₂ : G₂}
    {a : Salt} {H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen}
    {tId : Id → F} {tEp : Id × Epoch → F} {chalId : Id} {chalEp : Epoch}
    {x₀ : Id ⊕ (Id × Epoch)} {targetIdx : ℕ}
    {B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen}
    {Fpad : List (Id × Epoch × G₁ × Gₜ) → ℝ≥0∞}
    {rem : ℕ} {skLog : List Id} {kuLog revLog : List (Id × Epoch)}
    {st : Option State} {rep : RevIbeReply G₁ G₂ mLen} {tr : RevIbeTrackState Id Epoch G₁ Gₜ}
    (hbad : ¬ (KeyFree mode x₀ skLog kuLog ∧ GoodTrackState x₀ targetIdx tr)) :
    (∑' z : List Id × List (Id × Epoch) × RevIbeTrackState Id Epoch G₁ Gₜ,
      ProbComp.eval (revIbeTrackPhase2 mode g₂ pk₁ pk₂ a H0 tId tEp chalId chalEp B
        rem skLog kuLog revLog st rep tr) z *
      match z with
      | (sk, ku, tr₂) =>
        open scoped Classical in
        if KeyFree mode x₀ sk ku ∧ GoodTrackState x₀ targetIdx tr₂ then Fpad tr₂.padLog else 0) =
      0 := by
  classical
  refine tsum_eq_zero_iff.mpr fun ⟨sk₂, ku₂, tr₂⟩ => ?_
  by_cases hz : (sk₂, ku₂, tr₂) ∈ (ProbComp.eval (revIbeTrackPhase2 mode g₂ pk₁ pk₂ a H0 tId tEp
      chalId chalEp B rem skLog kuLog revLog st rep tr)).support
  · by_cases hkg : KeyFree mode x₀ sk₂ ku₂ ∧ GoodTrackState x₀ targetIdx tr₂
    · exact absurd (good_keyFree_back_phase2 mode g₂ pk₁ pk₂ a H0 tId tEp chalId chalEp x₀
        targetIdx B rem skLog kuLog revLog st rep tr sk₂ ku₂ tr₂ hz hkg.1 hkg.2) hbad
    · simp [hkg]
  · rw [PMF.mem_support_iff, not_not] at hz
    simp [hz]

/-- Expectation-level projection of `revIbeTrackPhase2` onto `revIbeBdhSimPhase2` on all
`KeyFree` and `GoodTrackState` outcomes. -/
public theorem tsum_eval_trackPhase2_le_bdhSimPhase2 (mode : Bool) (g₂ : G₂)
    (pk₁ : G₁) (pk₂ : G₂) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (c : F)
    (chalId : Id) (chalEp : Epoch) (x₀ : Id ⊕ (Id × Epoch)) (targetIdx : ℕ)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen)
    (Fpad : List (Id × Epoch × G₁ × Gₜ) → ℝ≥0∞) :
    ∀ (rem : ℕ) (skLog : List Id) (kuLog revLog : List (Id × Epoch))
      (st : Option State) (rep : RevIbeReply G₁ G₂ mLen) (tr : RevIbeTrackState Id Epoch G₁ Gₜ),
      (∑' z : List Id × List (Id × Epoch) × RevIbeTrackState Id Epoch G₁ Gₜ,
        ProbComp.eval (revIbeTrackPhase2 mode g₂ pk₁ pk₂ a H0
          (patchTId mode x₀ tId c) (patchTEp mode x₀ tEp c) chalId chalEp B
          rem skLog kuLog revLog st rep tr) z *
        match z with
        | (sk, ku, tr₂) =>
          open scoped Classical in
          if KeyFree mode x₀ sk ku ∧ GoodTrackState x₀ targetIdx tr₂ then Fpad tr₂.padLog else 0) ≤
      ∑' w : Option (RevIbePlantState Id Epoch G₁ Gₜ),
        ProbComp.eval (revIbeBdhSimPhase2 mode g₂ pk₁ pk₂ a H0 tId tEp (c • g₂) targetIdx
          chalId chalEp B rem skLog kuLog revLog st rep (tr.toPlant targetIdx)) w *
        match w with
        | none => 0
        | some sim₂ => Fpad sim₂.padLog := by
  classical
  intro rem skLog kuLog revLog st rep tr
  by_cases hmatch :
      match mode, x₀ with | true, .inl _ => True | false, .inr _ => True | _, _ => False
  · induction rem generalizing skLog kuLog revLog st rep tr with
    | zero =>
      unfold revIbeTrackPhase2 revIbeBdhSimPhase2
      refine tsum_bind_trackOracle_le_plantOracle mode g₂ a H0 tId tEp c x₀ targetIdx hmatch _
        _ _ _ _ (fun act tr' _ => by
          cases act <;> (
            simp only [ProbComp.eval_pure, PMF.pure_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq]
            split_ifs <;> simp [RevIbeTrackState.toPlant]))
        (fun act tr' hng => by cases act <;> simp [ProbComp.eval_pure, PMF.pure_apply, hng]) tr
    | succ rem' ih =>
      unfold revIbeTrackPhase2 revIbeBdhSimPhase2
      refine tsum_bind_trackOracle_le_plantOracle mode g₂ a H0 tId tEp c x₀ targetIdx hmatch _
        _ _ _ _ (fun act tr' hg => by
          cases act with
          | guess _ | challenge _ _ _ _ =>
            simp only [ProbComp.eval_pure, PMF.pure_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq]
            split_ifs <;> simp [RevIbeTrackState.toPlant]
          | extract id _ =>
            by_cases hforb : id = chalId ∧
                ((chalId, chalEp) ∈ kuLog ∨ revIbeIsRevoked revLog chalId chalEp = false)
            · simp only [ite_eq_left hforb]
              exact ih _ _ _ _ _ tr'
            · simp only [ite_eq_right hforb]
              by_cases hhit : mode = true ∧ x₀ = .inl id
              · rcases hhit with ⟨rfl, rfl⟩
                exact (tsum_phase2_zero_of_not_good (mode := true) (x₀ := .inl id)
                  fun h => h.1 List.mem_cons_self).trans_le zero_le
              · obtain ⟨htid, hnoab, _⟩ := extract_step_agree (tId := tId) (c := c) hg hhit
                simp only [hnoab, Bool.false_eq_true, ↓reduceIte, htid]
                cases mode <;> exact ih _ _ _ _ _ _
          | keyUpdate id ep _ =>
            by_cases hforb : revIbeIsRevoked revLog id ep ∨
                (id = chalId ∧ ep = chalEp ∧ chalId ∈ skLog)
            · simp only [ite_eq_left hforb]
              exact ih _ _ _ _ _ tr'
            · simp only [ite_eq_right hforb]
              by_cases hhit : mode = false ∧ x₀ = .inr (id, ep)
              · rcases hhit with ⟨rfl, rfl⟩
                exact (tsum_phase2_zero_of_not_good (mode := false) (x₀ := .inr (id, ep))
                  fun h => h.1 List.mem_cons_self).trans_le zero_le
              · obtain ⟨htep, hnoab, _⟩ := keyUpdate_step_agree (tEp := tEp) (c := c) hg hhit
                simp only [hnoab, Bool.false_eq_true, ↓reduceIte, htep]
                cases mode <;> exact ih _ _ _ _ _ _
          | revoke _ _ _ => exact ih _ _ _ _ _ tr')
        (fun act tr' hng => by
          cases act with
          | guess _ | challenge _ _ _ _ => simp [ProbComp.eval_pure, PMF.pure_apply, hng]
          | extract _ _ | keyUpdate _ _ _ =>
            dsimp only
            split_ifs <;> exact tsum_phase2_zero_of_not_good fun h => hng (by
              first | exact h.2 | exact good_back_cons_seen h.2)
          | revoke _ _ _ => exact tsum_phase2_zero_of_not_good fun h => hng h.2) tr
  · simp [not_keyFree_of_not_match hmatch]

/-! ### Phase 1 Backward Propagation and Expectation Projection -/

/-- Backward propagation of `KeyFree` and `GoodTrackState` along any Phase-1 support trajectory
reaching a `.challenged` outcome. -/
public theorem good_keyFree_back_phase1 (mode : Bool) (g₂ : G₂) (pk₁ : G₁) (pk₂ : G₂)
    (a : Salt) (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (x₀ : Id ⊕ (Id × Epoch)) (targetIdx : ℕ)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) :
    ∀ (rem : ℕ) (skLog : List Id) (kuLog revLog : List (Id × Epoch))
      (st : Option State) (rep : RevIbeReply G₁ G₂ mLen) (tr : RevIbeTrackState Id Epoch G₁ Gₜ)
      (id : Id) (ep : Epoch) (req : Req) (st' : State)
      (skLog₁ : List Id) (kuLog₁ revLog₁ : List (Id × Epoch))
      (tr₁ : RevIbeTrackState Id Epoch G₁ Gₜ),
      (.challenged id ep req st' skLog₁ kuLog₁ revLog₁, tr₁) ∈
        (ProbComp.eval (revIbeTrackPhase1 mode g₂ pk₁ pk₂ a H0 tId tEp B
          rem skLog kuLog revLog st rep tr)).support →
      KeyFree mode x₀ skLog₁ kuLog₁ → GoodTrackState x₀ targetIdx tr₁ →
      KeyFree mode x₀ skLog kuLog ∧ GoodTrackState x₀ targetIdx tr := by
  intro rem
  induction rem with
  | zero =>
    intro skLog kuLog revLog st rep tr id ep req st' skLog₁ kuLog₁ revLog₁ tr₁ hz hkf hgood
    unfold revIbeTrackPhase1 at hz
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
    rcases hz with ⟨⟨act, tr'⟩, h0, h1⟩
    cases act with
    | challenge id' ep' req' st'' =>
      dsimp only at h1
      split_ifs at h1
      · simp [ProbComp.eval_pure] at h1
      · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq,
          RevIbePhase1Out.challenged.injEq] at h1
        rcases h1 with ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, _⟩, rfl⟩
        exact ⟨hkf, good_of_mem_support_runWith_det _ _
          (trackOracle_back mode g₂ a H0 tId tEp x₀ targetIdx) _ tr
          (RevIbeAction.challenge id ep req st', tr₁)
          (by simpa [eval_runState] using h0) hgood⟩
    | _ => simp [ProbComp.eval_pure] at h1
  | succ rem' ih =>
    intro skLog kuLog revLog st rep tr id ep req st' skLog₁ kuLog₁ revLog₁ tr₁ hz hkf hgood
    unfold revIbeTrackPhase1 at hz
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
    rcases hz with ⟨⟨act, tr'⟩, h0, h1⟩
    have hstep : KeyFree mode x₀ skLog kuLog ∧ GoodTrackState x₀ targetIdx tr' := by
      cases act with
      | guess _ => simp [ProbComp.eval_pure] at h1
      | challenge _ _ _ _ =>
        dsimp only at h1
        split_ifs at h1
        · simp [ProbComp.eval_pure] at h1
        · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq,
            RevIbePhase1Out.challenged.injEq] at h1
          rcases h1 with ⟨⟨_, _, _, _, rfl, rfl, _⟩, rfl⟩
          exact ⟨hkf, hgood⟩
      | extract id' st'' =>
        obtain ⟨hkf', hg'⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 hkf hgood
        exact keyFree_good_back_cons_sk hkf' hg'
      | keyUpdate id' ep' st'' =>
        dsimp only at h1
        by_cases hrev : revIbeIsRevoked revLog id' ep'
        · rw [ite_eq_left hrev] at h1
          exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 hkf hgood
        · rw [ite_eq_right hrev] at h1
          obtain ⟨hkf', hg'⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 hkf hgood
          exact keyFree_good_back_cons_ku hkf' hg'
      | revoke _ _ _ => exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 hkf hgood
    exact ⟨hstep.1, good_of_mem_support_runWith_det _ _
      (trackOracle_back mode g₂ a H0 tId tEp x₀ targetIdx) _ tr (act, tr')
      (by simpa [eval_runState] using h0) hstep.2⟩

private theorem tsum_phase1_zero_of_not_good {mode : Bool} {g₂ : G₂} {pk₁ : G₁} {pk₂ : G₂}
    {a : Salt} {H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen}
    {tId : Id → F} {tEp : Id × Epoch → F} {x₀ : Id ⊕ (Id × Epoch)} {targetIdx : ℕ}
    {B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen}
    {Fout : RevIbePhase1Out Id Epoch State Req → RevIbeTrackState Id Epoch G₁ Gₜ → ℝ≥0∞}
    (hF : ∀ out tr₁, Fout out tr₁ ≠ 0 →
      ∃ id ep req st' skLog₁ kuLog₁ revLog₁,
        out = .challenged id ep req st' skLog₁ kuLog₁ revLog₁ ∧
        KeyFree mode x₀ skLog₁ kuLog₁ ∧ GoodTrackState x₀ targetIdx tr₁)
    {rem : ℕ} {skLog : List Id} {kuLog revLog : List (Id × Epoch)}
    {st : Option State} {rep : RevIbeReply G₁ G₂ mLen} {tr : RevIbeTrackState Id Epoch G₁ Gₜ}
    (hbad : ¬ (KeyFree mode x₀ skLog kuLog ∧ GoodTrackState x₀ targetIdx tr)) :
    (∑' z : RevIbePhase1Out Id Epoch State Req × RevIbeTrackState Id Epoch G₁ Gₜ,
      ProbComp.eval (revIbeTrackPhase1 mode g₂ pk₁ pk₂ a H0 tId tEp B
        rem skLog kuLog revLog st rep tr) z * Fout z.1 z.2) = 0 := by
  refine tsum_eq_zero_iff.mpr fun ⟨out, tr₁⟩ => ?_
  by_cases hz : (out, tr₁) ∈ (ProbComp.eval (revIbeTrackPhase1 mode g₂ pk₁ pk₂ a H0 tId tEp B
      rem skLog kuLog revLog st rep tr)).support
  · by_cases hnz : Fout out tr₁ = 0
    · simp [hnz]
    · obtain ⟨id, ep, req, st', sk₁, ku₁, rev₁, rfl, hkf, hgood⟩ := hF out tr₁ hnz
      exact absurd (good_keyFree_back_phase1 mode g₂ pk₁ pk₂ a H0 tId tEp x₀ targetIdx B rem
        skLog kuLog revLog st rep tr id ep req st' sk₁ ku₁ rev₁ tr₁ hz hkf hgood) hbad
  · rw [PMF.mem_support_iff, not_not] at hz
    simp [hz]

omit [Field F] [AddCommGroup G₂] [Module F G₂]
  [DecidableEq Salt] [DecidableEq Id] [DecidableEq Epoch]
  [LE Epoch] [DecidableLE Epoch] in
private theorem phase1_pure_le {targetIdx : ℕ}
    {F₁ : RevIbePhase1Out Id Epoch State Req → RevIbeTrackState Id Epoch G₁ Gₜ → ℝ≥0∞}
    {F₂ : RevIbePhase1Out Id Epoch State Req → RevIbePlantState Id Epoch G₁ Gₜ → ℝ≥0∞}
    (hF_le : ∀ out tr₁, F₁ out tr₁ ≤ F₂ out (tr₁.toPlant targetIdx))
    (out : RevIbePhase1Out Id Epoch State Req) (tr' : RevIbeTrackState Id Epoch G₁ Gₜ) :
    (∑' z : RevIbePhase1Out Id Epoch State Req × RevIbeTrackState Id Epoch G₁ Gₜ,
      ProbComp.eval (pure (out, tr')) z * F₁ z.1 z.2) ≤
      ∑' w : Option (RevIbePhase1Out Id Epoch State Req × RevIbePlantState Id Epoch G₁ Gₜ),
        ProbComp.eval (pure (some (out, tr'.toPlant targetIdx))) w *
        match w with | none => 0 | some (o, s) => F₂ o s := by
  simp only [ProbComp.eval_pure, PMF.pure_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq]
  exact hF_le out tr'

omit [Field F] [AddCommGroup G₂] [Module F G₂]
  [DecidableEq Salt] [DecidableEq Id] [DecidableEq Epoch]
  [LE Epoch] [DecidableLE Epoch] in
private theorem phase1_pure_zero_of_not_good {mode : Bool} {x₀ : Id ⊕ (Id × Epoch)}
    {targetIdx : ℕ}
    {F₁ : RevIbePhase1Out Id Epoch State Req → RevIbeTrackState Id Epoch G₁ Gₜ → ℝ≥0∞}
    (hF_supp : ∀ out tr₁, F₁ out tr₁ ≠ 0 →
      ∃ id ep req st' skLog₁ kuLog₁ revLog₁,
        out = .challenged id ep req st' skLog₁ kuLog₁ revLog₁ ∧
        KeyFree mode x₀ skLog₁ kuLog₁ ∧ GoodTrackState x₀ targetIdx tr₁)
    (out : RevIbePhase1Out Id Epoch State Req) (tr' : RevIbeTrackState Id Epoch G₁ Gₜ)
    (hng : ¬ GoodTrackState x₀ targetIdx tr') :
    (∑' z : RevIbePhase1Out Id Epoch State Req × RevIbeTrackState Id Epoch G₁ Gₜ,
      ProbComp.eval (pure (out, tr')) z * F₁ z.1 z.2) = 0 := by
  simp only [ProbComp.eval_pure, PMF.pure_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq]
  by_contra hnz
  obtain ⟨_, _, _, _, _, _, _, _, _, hgood⟩ := hF_supp out tr' hnz
  exact hng hgood

/-- Expectation-level projection of `revIbeTrackPhase1` onto `revIbeBdhSimPhase1` for any
continuation weight `F1` supported on `challenged` outcomes with `KeyFree` and `GoodTrackState`. -/
public theorem tsum_eval_trackPhase1_le_bdhSimPhase1 (mode : Bool) (g₂ : G₂)
    (pk₁ : G₁) (pk₂ : G₂) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (c : F)
    (x₀ : Id ⊕ (Id × Epoch)) (targetIdx : ℕ)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen)
    (F₁ : RevIbePhase1Out Id Epoch State Req → RevIbeTrackState Id Epoch G₁ Gₜ → ℝ≥0∞)
    (F₂ : RevIbePhase1Out Id Epoch State Req → RevIbePlantState Id Epoch G₁ Gₜ → ℝ≥0∞)
    (hF_supp : ∀ out tr₁, F₁ out tr₁ ≠ 0 →
      ∃ id ep req st' skLog₁ kuLog₁ revLog₁,
        out = .challenged id ep req st' skLog₁ kuLog₁ revLog₁ ∧
        KeyFree mode x₀ skLog₁ kuLog₁ ∧ GoodTrackState x₀ targetIdx tr₁)
    (hF_le : ∀ out tr₁, F₁ out tr₁ ≤ F₂ out (tr₁.toPlant targetIdx)) :
    ∀ (rem : ℕ) (skLog : List Id) (kuLog revLog : List (Id × Epoch))
      (st : Option State) (rep : RevIbeReply G₁ G₂ mLen) (tr : RevIbeTrackState Id Epoch G₁ Gₜ),
      (∑' z : RevIbePhase1Out Id Epoch State Req × RevIbeTrackState Id Epoch G₁ Gₜ,
        ProbComp.eval (revIbeTrackPhase1 mode g₂ pk₁ pk₂ a H0
          (patchTId mode x₀ tId c) (patchTEp mode x₀ tEp c) B
          rem skLog kuLog revLog st rep tr) z * F₁ z.1 z.2) ≤
      ∑' w : Option (RevIbePhase1Out Id Epoch State Req × RevIbePlantState Id Epoch G₁ Gₜ),
        ProbComp.eval (revIbeBdhSimPhase1 mode g₂ pk₁ pk₂ a H0 tId tEp (c • g₂) targetIdx B
          rem skLog kuLog revLog st rep (tr.toPlant targetIdx)) w *
        match w with
        | none => 0
        | some (out, sim₁) => F₂ out sim₁ := by
  intro rem skLog kuLog revLog st rep tr
  by_cases hmatch :
      match mode, x₀ with | true, .inl _ => True | false, .inr _ => True | _, _ => False
  · induction rem generalizing skLog kuLog revLog st rep tr with
    | zero =>
      unfold revIbeTrackPhase1 revIbeBdhSimPhase1
      refine tsum_bind_trackOracle_le_plantOracle mode g₂ a H0 tId tEp c x₀ targetIdx hmatch _
        _ _ _ _ (fun act tr' _ => by
          cases act <;> dsimp only
          all_goals try split_ifs
          all_goals exact phase1_pure_le hF_le _ tr')
        (fun act tr' hng => by
          cases act <;> dsimp only
          all_goals try split_ifs
          all_goals exact phase1_pure_zero_of_not_good hF_supp _ tr' hng) tr
    | succ rem' ih =>
      unfold revIbeTrackPhase1 revIbeBdhSimPhase1
      refine tsum_bind_trackOracle_le_plantOracle mode g₂ a H0 tId tEp c x₀ targetIdx hmatch _
        _ _ _ _ (fun act tr' hg => by
          cases act with
          | guess _ | challenge _ _ _ _ =>
            dsimp only
            try split_ifs
            all_goals exact phase1_pure_le hF_le _ tr'
          | extract id _ =>
            by_cases hhit : mode = true ∧ x₀ = .inl id
            · rcases hhit with ⟨rfl, rfl⟩
              exact (tsum_phase1_zero_of_not_good (mode := true) (x₀ := .inl id) hF_supp
                fun h => h.1 List.mem_cons_self).trans_le zero_le
            · obtain ⟨htid, hnoab, _⟩ := extract_step_agree (tId := tId) (c := c) hg hhit
              simp only [hnoab, Bool.false_eq_true, ↓reduceIte, htid]
              cases mode <;> exact ih _ _ _ _ _ _
          | keyUpdate id ep _ =>
            by_cases hrev : revIbeIsRevoked revLog id ep
            · simp only [ite_eq_left hrev]
              exact ih _ _ _ _ _ tr'
            · simp only [ite_eq_right hrev]
              by_cases hhit : mode = false ∧ x₀ = .inr (id, ep)
              · rcases hhit with ⟨rfl, rfl⟩
                exact (tsum_phase1_zero_of_not_good (mode := false) (x₀ := .inr (id, ep)) hF_supp
                  fun h => h.1 List.mem_cons_self).trans_le zero_le
              · obtain ⟨htep, hnoab, _⟩ := keyUpdate_step_agree (tEp := tEp) (c := c) hg hhit
                simp only [hnoab, Bool.false_eq_true, ↓reduceIte, htep]
                cases mode <;> exact ih _ _ _ _ _ _
          | revoke _ _ _ => exact ih _ _ _ _ _ tr')
        (fun act tr' hng => by
          cases act with
          | guess _ | challenge _ _ _ _ =>
            dsimp only
            try split_ifs
            all_goals exact phase1_pure_zero_of_not_good hF_supp _ tr' hng
          | extract _ _ | keyUpdate _ _ _ | revoke _ _ _ =>
            dsimp only
            try split_ifs
            all_goals exact tsum_phase1_zero_of_not_good hF_supp fun h => hng (by
              first | exact h.2 | exact good_back_cons_seen h.2)) tr
  · refine (tsum_eq_zero_iff.mpr fun z => mul_eq_zero_of_right _ ?_).trans_le zero_le
    by_contra hnz
    obtain ⟨_, _, _, _, sk₁, ku₁, _, _, hkf, _⟩ := hF_supp z.1 z.2 hnz
    exact not_keyFree_of_not_match hmatch sk₁ ku₁ hkf

end Cslib.Crypto.AIROM.SaltedRevocableIBE.Internal
