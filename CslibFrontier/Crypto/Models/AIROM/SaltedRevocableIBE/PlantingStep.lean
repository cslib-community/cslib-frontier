/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.PlantingTrack
import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.Internal.OracleAux

/-!
# Single-Step Planting Agreement and Table Resampling for Salted Revocable IBE

Internal proof module defining `GoodTrackState`, `KeyFree`, `patchTId`, `patchTEp`, single-step
oracle intertwining between the passive tracker and the trapdoor-free BDH simulator
(`tsum_bind_trackOracle_le_plantOracle`), shared Phase 1/2 key-step helpers, and uniform table
resampling (`resample_tables_patch`).
-/

namespace Cslib.Crypto.AIROM.SaltedRevocableIBE.Internal

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal NNReal Probability

variable {F Salt Id Epoch G₁ G₂ Gₜ : Type} {mLen : ℕ}
  [Field F]
  [AddCommGroup G₂] [Module F G₂]
  [DecidableEq Salt] [DecidableEq Id] [DecidableEq Epoch]

/-! ### Good Planting Trajectories and Table Patching -/

/-- A passive tracker state is `GoodTrackState x0 targetIdx` if `x0` only enters `seen` via
`roOrder`, every occurrence of `x0` in `roOrder` lies at index `targetIdx`, and index `targetIdx`
holds `x0` once reached. -/
@[expose] public def GoodTrackState (x₀ : Id ⊕ (Id × Epoch)) (targetIdx : ℕ)
    (tr : RevIbeTrackState Id Epoch G₁ Gₜ) : Prop :=
  (x₀ ∈ tr.seen → x₀ ∈ tr.roOrder) ∧
  (∀ j, j < tr.roOrder.length → tr.roOrder[j]? = some x₀ → j = targetIdx) ∧
  (targetIdx < tr.roOrder.length → tr.roOrder[targetIdx]? = some x₀)

/-- `KeyFree mode x0 skLog kuLog` states that `x0` matches `mode` and was never answered by the
corresponding key oracle (`extract` for `mode = true`, `keyUpdate` for `mode = false`). -/
@[expose] public def KeyFree (mode : Bool) (x₀ : Id ⊕ (Id × Epoch))
    (skLog : List Id) (kuLog : List (Id × Epoch)) : Prop :=
  match mode, x₀ with
  | true, .inl id₀ => id₀ ∉ skLog
  | false, .inr p₀ => p₀ ∉ kuLog
  | _, _ => False

/-- Replace `tId` at `id0` with `c` in Type 2 mode (`mode = true, x0 = .inl id0`). -/
@[expose] public def patchTId (mode : Bool) (x₀ : Id ⊕ (Id × Epoch)) (tId : Id → F) (c : F) :
    Id → F :=
  match mode, x₀ with
  | true, .inl id₀ => Function.update tId id₀ c
  | _, _ => tId

/-- Replace `tEp` at `p0` with `c` in Type 1 mode (`mode = false, x0 = .inr p0`). -/
@[expose] public def patchTEp (mode : Bool) (x₀ : Id ⊕ (Id × Epoch)) (tEp : Id × Epoch → F)
    (c : F) : Id × Epoch → F :=
  match mode, x₀ with
  | false, .inr p₀ => Function.update tEp p₀ c
  | _, _ => tEp

/-- Deterministic transition function underlying `revIbePlantOracle`. -/
public def revIbePlantOracleDet (mode : Bool) (g₂ : G₂) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (qStar : G₂) (targetIdx : ℕ) :
    RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbePlantState Id Epoch G₁ Gₜ →
      RevIbeRange G₂ mLen × RevIbePlantState Id Epoch G₁ Gₜ :=
  fun (a', tag) sim =>
    if a' ≠ a then (H0 (a', tag), sim)
    else
      match tag with
      | .padHash id ep u k =>
        (H0 (a, .padHash id ep u k), { sim with padLog := (id, ep, u, k) :: sim.padLog })
      | .idHash id =>
        if mode then
          let res := revIbePlantStep (.inl id) (tId id • g₂) qStar targetIdx sim
          ((res.1, (H0 (a, .idHash id)).2), res.2)
        else ((tId id • g₂, (H0 (a, .idHash id)).2), sim)
      | .epHash id ep =>
        if mode then ((tEp (id, ep) • g₂, (H0 (a, .epHash id ep)).2), sim)
        else
          let res := revIbePlantStep (.inr (id, ep)) (tEp (id, ep) • g₂) qStar targetIdx sim
          ((res.1, (H0 (a, .epHash id ep)).2), res.2)

/-! ### Single-Step Oracle Agreement and Backward Propagation -/

omit [Field F] [AddCommGroup G₂] [Module F G₂] [DecidableEq Salt] in
private theorem trackStep_back (x₀ : Id ⊕ (Id × Epoch)) (targetIdx : ℕ)
    (k : Id ⊕ (Id × Epoch)) (tr : RevIbeTrackState Id Epoch G₁ Gₜ)
    (h : GoodTrackState x₀ targetIdx (revIbeTrackStep k tr)) :
    GoodTrackState x₀ targetIdx tr := by
  unfold revIbeTrackStep at h
  split_ifs at h with hk
  · exact h
  · rcases h with ⟨hseen, huniq, hat⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hx
      have hne : x₀ ≠ k := fun heq => hk (heq ▸ hx)
      rcases List.mem_append.mp (hseen (List.mem_cons_of_mem _ hx)) with h1 | h2
      · exact h1
      · exact absurd (List.mem_singleton.mp h2) hne
    · intro j hj hget
      exact huniq j (by simp [Nat.lt_succ_of_lt hj]) (by rwa [List.getElem?_append_left hj])
    · intro hlt
      simpa [List.getElem?_append_left hlt] using hat (by simp [Nat.lt_succ_of_lt hlt])

omit [Field F] [AddCommGroup G₂] [Module F G₂] [DecidableEq Salt] in
private theorem trackStep_agree (x₀ : Id ⊕ (Id × Epoch)) (targetIdx : ℕ)
    (k : Id ⊕ (Id × Epoch)) (fb qStar : G₂) (tr : RevIbeTrackState Id Epoch G₁ Gₜ)
    (h : GoodTrackState x₀ targetIdx (revIbeTrackStep k tr)) :
    (if k = x₀ then qStar else fb) =
        (revIbePlantStep k fb qStar targetIdx (tr.toPlant targetIdx)).1 ∧
      (revIbeTrackStep k tr).toPlant targetIdx =
        (revIbePlantStep k fb qStar targetIdx (tr.toPlant targetIdx)).2 := by
  obtain ⟨hseen, huniq, hat⟩ := trackStep_back x₀ targetIdx k tr h
  rcases h with ⟨_, huniq', hat'⟩
  unfold revIbeTrackStep revIbePlantStep RevIbeTrackState.toPlant
  cases hget : tr.roOrder[targetIdx]? with
  | some pt =>
    have hlt : targetIdx < tr.roOrder.length := (List.getElem?_eq_some_iff.mp hget).1
    rcases Option.some.inj ((hat hlt).symm.trans hget) with rfl
    by_cases hk : k ∈ tr.seen
    · by_cases hkx : k = x₀
      · subst hkx
        simp [hk, hget]
      · simp [hk, hkx, Ne.symm hkx, hget]
    · have hne : k ≠ x₀ := fun heq => by
        subst heq
        have := huniq' tr.roOrder.length (by simp [revIbeTrackStep, hk])
          (by simp [revIbeTrackStep, hk])
        omega
      simp [hk, hne, hne.symm, List.getElem?_append_left hlt, hget]
  | none =>
    have hge : tr.roOrder.length ≤ targetIdx := List.getElem?_eq_none_iff.mp hget
    by_cases hk : k ∈ tr.seen
    · have hne : k ≠ x₀ := fun heq' => by
        subst heq'
        rcases List.getElem_of_mem (hseen hk) with ⟨j, hj, hgj⟩
        have := huniq j hj (by simp [List.getElem?_eq_getElem hj, hgj])
        omega
      simp [hk, hne, hget]
    · by_cases heq : tr.roOrder.length = targetIdx
      · have hgot : (tr.roOrder ++ [k])[targetIdx]? = some x₀ := by
          simpa [revIbeTrackStep, hk] using hat' (by simp [revIbeTrackStep, hk, heq])
        rw [List.getElem?_append_right hge, heq, Nat.sub_self] at hgot
        rcases Option.some.inj (by simpa using hgot) with rfl
        simp [hk, heq]
      · have hne : k ≠ x₀ := fun heq' => by
          subst heq'
          exact heq (huniq' tr.roOrder.length (by simp [revIbeTrackStep, hk])
            (by simp [revIbeTrackStep, hk]))
        have hlen : (tr.roOrder ++ [k]).length ≤ targetIdx := by
          rw [List.length_append, List.length_singleton]
          exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hge heq)
        simp [hk, heq, hne, List.getElem?_eq_none hlen]

/-- Backward propagation of `GoodTrackState` through one `revIbeTrackOracle` query. -/
public theorem trackOracle_back (mode : Bool) (g₂ : G₂) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (x₀ : Id ⊕ (Id × Epoch)) (targetIdx : ℕ)
    (q : RevIbeDomain Salt Id Epoch G₁ Gₜ) (tr : RevIbeTrackState Id Epoch G₁ Gₜ)
    (h : GoodTrackState x₀ targetIdx (revIbeTrackOracle mode g₂ a H0 tId tEp q tr).2) :
    GoodTrackState x₀ targetIdx tr := by
  rcases q with ⟨a', tag⟩
  by_cases ha : a' = a
  · subst ha
    cases tag with
    | padHash _ _ _ _ => simpa [revIbeTrackOracle, GoodTrackState] using h
    | idHash id =>
      simp only [revIbeTrackOracle, ne_eq, not_true_eq_false, ↓reduceIte] at h
      split_ifs at h
      · exact trackStep_back x₀ targetIdx (.inl id) tr h
      · exact h
    | epHash id ep =>
      simp only [revIbeTrackOracle, ne_eq, not_true_eq_false, ↓reduceIte] at h
      split_ifs at h
      · exact h
      · exact trackStep_back x₀ targetIdx (.inr (id, ep)) tr h
  · simpa [revIbeTrackOracle, ha] using h

private theorem trackOracle_agree (mode : Bool) (g₂ : G₂) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (c : F) (x₀ : Id ⊕ (Id × Epoch)) (targetIdx : ℕ)
    (hmatch : match mode, x₀ with | true, .inl _ => True | false, .inr _ => True | _, _ => False)
    (q : RevIbeDomain Salt Id Epoch G₁ Gₜ) (tr : RevIbeTrackState Id Epoch G₁ Gₜ)
    (h : GoodTrackState x₀ targetIdx
      (revIbeTrackOracle mode g₂ a H0 (patchTId mode x₀ tId c) (patchTEp mode x₀ tEp c) q tr).2) :
    (revIbeTrackOracle mode g₂ a H0 (patchTId mode x₀ tId c) (patchTEp mode x₀ tEp c) q tr).1 =
        (revIbePlantOracleDet mode g₂ a H0 tId tEp (c • g₂) targetIdx q (tr.toPlant targetIdx)).1 ∧
      (revIbeTrackOracle mode g₂ a H0 (patchTId mode x₀ tId c)
          (patchTEp mode x₀ tEp c) q tr).2.toPlant targetIdx =
        (revIbePlantOracleDet mode g₂ a H0 tId tEp (c • g₂) targetIdx q
          (tr.toPlant targetIdx)).2 := by
  rcases q with ⟨a', tag⟩
  by_cases ha : a' = a
  · subst ha
    cases tag with
    | padHash _ _ _ _ => simp [revIbeTrackOracle, revIbePlantOracleDet, revIbePatchGrp,
        revIbePatchGrpRaw, RevIbeTrackState.toPlant]
    | idHash id =>
      cases mode <;> cases x₀
      · cases hmatch
      · simp [revIbeTrackOracle, revIbePlantOracleDet, revIbePatchGrp, revIbePatchGrpRaw, patchTId]
      · rename_i id₀
        simp only [revIbeTrackOracle, ne_eq, not_true_eq_false, ↓reduceIte] at h ⊢
        obtain ⟨h1, h2⟩ := trackStep_agree (.inl id₀) targetIdx (.inl id) (tId id • g₂) (c • g₂)
          tr h
        have hval : patchTId (Epoch := Epoch) true (.inl id₀) tId c id • g₂ =
            if Sum.inl (β := Id × Epoch) id = .inl id₀ then c • g₂ else tId id • g₂ := by
          by_cases hid : id = id₀ <;> simp [patchTId, hid]
        simp only [revIbePlantOracleDet, revIbePatchGrp, revIbePatchGrpRaw, ne_eq,
          not_true_eq_false, ↓reduceIte, Prod.mk.injEq, and_true]
        rw [hval]
        exact ⟨h1, h2⟩
      · cases hmatch
    | epHash id ep =>
      cases mode <;> cases x₀
      · cases hmatch
      · rename_i p₀
        simp only [revIbeTrackOracle, ne_eq, not_true_eq_false, ↓reduceIte,
          Bool.false_eq_true] at h ⊢
        obtain ⟨h1, h2⟩ := trackStep_agree (.inr p₀) targetIdx (.inr (id, ep))
          (tEp (id, ep) • g₂) (c • g₂) tr h
        have hval : patchTEp false (.inr p₀) tEp c (id, ep) • g₂ =
            if Sum.inr (α := Id) (id, ep) = .inr p₀ then c • g₂ else tEp (id, ep) • g₂ := by
          by_cases hp : (id, ep) = p₀ <;> simp [patchTEp, hp]
        simp only [revIbePlantOracleDet, revIbePatchGrp, revIbePatchGrpRaw, ne_eq,
          not_true_eq_false, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq, and_true]
        rw [hval]
        exact ⟨h1, h2⟩
      · simp [revIbeTrackOracle, revIbePlantOracleDet, revIbePatchGrp, revIbePatchGrpRaw, patchTEp]
      · cases hmatch
  · simp [revIbeTrackOracle, revIbePlantOracleDet, revIbePatchGrp, revIbePatchGrpRaw, ha]

/-- Expectation-level bind projection for one round of `revIbeTrackOracle` vs `revIbePlantOracle`.
-/
public theorem tsum_bind_trackOracle_le_plantOracle {α β γ : Type}
    (mode : Bool) (g₂ : G₂) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (c : F)
    (x₀ : Id ⊕ (Id × Epoch)) (targetIdx : ℕ)
    (hmatch : match mode, x₀ with | true, .inl _ => True | false, .inr _ => True | _, _ => False)
    (A : ProbOracleComp (fun _ : RevIbeDomain Salt Id Epoch G₁ Gₜ => RevIbeRange G₂ mLen) α)
    (k₁ : α × RevIbeTrackState Id Epoch G₁ Gₜ → ProbComp β)
    (k₂ : α × RevIbePlantState Id Epoch G₁ Gₜ → ProbComp γ)
    (w₁ : β → ℝ≥0∞) (w₂ : γ → ℝ≥0∞)
    (hgood : ∀ act tr', GoodTrackState x₀ targetIdx tr' →
      (∑' b, ProbComp.eval (k₁ (act, tr')) b * w₁ b) ≤
        ∑' g, ProbComp.eval (k₂ (act, tr'.toPlant targetIdx)) g * w₂ g)
    (hbad : ∀ act tr', ¬ GoodTrackState x₀ targetIdx tr' →
      (∑' b, ProbComp.eval (k₁ (act, tr')) b * w₁ b) = 0)
    (tr : RevIbeTrackState Id Epoch G₁ Gₜ) :
    (∑' b, ProbComp.eval (((A.runState fun q u =>
        pure (revIbeTrackOracle mode g₂ a H0 (patchTId mode x₀ tId c)
          (patchTEp mode x₀ tEp c) q u)).run tr) >>= k₁) b * w₁ b) ≤
      ∑' g, ProbComp.eval (((A.runState (revIbePlantOracle mode g₂ a H0 tId tEp (c • g₂)
        targetIdx)).run (tr.toPlant targetIdx)) >>= k₂) g * w₂ g := by
  have hplant : revIbePlantOracle mode g₂ a H0 tId tEp (c • g₂) targetIdx =
      fun q u => pure (revIbePlantOracleDet mode g₂ a H0 tId tEp (c • g₂) targetIdx q u) := by
    funext ⟨a', tag⟩ sim
    by_cases ha : a' = a
    · subst ha
      cases tag with
      | padHash _ _ _ _ => simp [revIbePlantOracle, revIbePlantOracleDet]
      | idHash _ | epHash _ _ =>
        simp only [revIbePlantOracle, revIbePlantOracleDet, ne_eq, not_true_eq_false, ↓reduceIte]
        split_ifs <;> rfl
    · simp [revIbePlantOracle, revIbePlantOracleDet, ha]
  simp only [ProbComp.eval_bind, PMF.bind_apply, hplant]
  simp_rw [← ENNReal.tsum_mul_right, mul_assoc]
  conv_lhs => rw [tsum_comm]
  conv_rhs => rw [tsum_comm]
  simp_rw [ENNReal.tsum_mul_left]
  exact tsum_eval_runState_le_of_good
    (revIbeTrackOracle mode g₂ a H0 (patchTId mode x₀ tId c) (patchTEp mode x₀ tEp c))
    (revIbePlantOracleDet mode g₂ a H0 tId tEp (c • g₂) targetIdx)
    (GoodTrackState x₀ targetIdx) (RevIbeTrackState.toPlant targetIdx)
    (trackOracle_back mode g₂ a H0 _ _ x₀ targetIdx)
    (trackOracle_agree mode g₂ a H0 tId tEp c x₀ targetIdx hmatch) _ _ hgood hbad A tr

/-! ### Shared Phase 1 / Phase 2 Key-Step Helpers -/

omit [Field F] [AddCommGroup G₂] [Module F G₂] [DecidableEq Salt] [DecidableEq Id]
  [DecidableEq Epoch] in
/-- Prepending a seen element preserves `GoodTrackState` backward. -/
public theorem good_back_cons_seen {x₀ k : Id ⊕ (Id × Epoch)} {targetIdx : ℕ}
    {tr : RevIbeTrackState Id Epoch G₁ Gₜ}
    (h : GoodTrackState x₀ targetIdx { tr with seen := k :: tr.seen }) :
    GoodTrackState x₀ targetIdx tr :=
  let ⟨hseen, huniq, hat⟩ := h
  ⟨fun hx => hseen (List.mem_cons_of_mem _ hx), huniq, hat⟩

omit [Field F] [AddCommGroup G₂] [Module F G₂] [DecidableEq Salt] [DecidableEq Id]
  [DecidableEq Epoch] in
/-- On a good tracker state, the planted slot cannot hold any key other than `x0`. -/
public theorem planted_ne_of_good {x₀ k : Id ⊕ (Id × Epoch)} {targetIdx : ℕ}
    {tr : RevIbeTrackState Id Epoch G₁ Gₜ} (hg : GoodTrackState x₀ targetIdx tr) (hne : k ≠ x₀) :
    (tr.toPlant targetIdx).planted ≠ some k := by
  obtain ⟨_, _, hat⟩ := hg
  intro hpl
  simp only [RevIbeTrackState.toPlant] at hpl
  exact hne (Option.some.inj (hpl.symm.trans (hat (List.getElem?_eq_some_iff.mp hpl).1)))

omit [Field F] [AddCommGroup G₂] [Module F G₂] [DecidableEq Salt] [DecidableEq Id]
  [DecidableEq Epoch] in
/-- Backward propagation of `KeyFree` and `GoodTrackState` across an answered `extract` step. -/
public theorem keyFree_good_back_cons_sk {mode : Bool} {x₀ : Id ⊕ (Id × Epoch)} {targetIdx : ℕ}
    {id : Id} {skLog : List Id} {kuLog : List (Id × Epoch)} {tr : RevIbeTrackState Id Epoch G₁ Gₜ}
    (hkf : KeyFree mode x₀ (id :: skLog) kuLog)
    (hg : GoodTrackState x₀ targetIdx
      (if mode then { tr with seen := .inl id :: tr.seen } else tr)) :
    KeyFree mode x₀ skLog kuLog ∧ GoodTrackState x₀ targetIdx tr := by
  refine ⟨?_, ?_⟩
  · cases mode with
    | false => cases x₀ <;> exact hkf
    | true =>
      cases x₀ with
      | inl _ => simpa [KeyFree] using fun h => hkf (List.mem_cons_of_mem _ h)
      | inr _ => exact hkf
  · cases mode
    · exact hg
    · exact good_back_cons_seen hg

omit [Field F] [AddCommGroup G₂] [Module F G₂] [DecidableEq Salt] [DecidableEq Id]
  [DecidableEq Epoch] in
/-- Backward propagation of `KeyFree` and `GoodTrackState` across an answered `keyUpdate` step. -/
public theorem keyFree_good_back_cons_ku {mode : Bool} {x₀ : Id ⊕ (Id × Epoch)} {targetIdx : ℕ}
    {id : Id} {ep : Epoch} {skLog : List Id} {kuLog : List (Id × Epoch)}
    {tr : RevIbeTrackState Id Epoch G₁ Gₜ}
    (hkf : KeyFree mode x₀ skLog ((id, ep) :: kuLog))
    (hg : GoodTrackState x₀ targetIdx
      (if !mode then { tr with seen := .inr (id, ep) :: tr.seen } else tr)) :
    KeyFree mode x₀ skLog kuLog ∧ GoodTrackState x₀ targetIdx tr := by
  refine ⟨?_, ?_⟩
  · cases mode with
    | false =>
      cases x₀ with
      | inl _ => exact hkf
      | inr _ => simpa [KeyFree] using fun h => hkf (List.mem_cons_of_mem _ h)
    | true => cases x₀ <;> exact hkf
  · cases mode
    · exact good_back_cons_seen hg
    · exact hg

omit [Field F] [AddCommGroup G₂] [Module F G₂] [DecidableEq Salt] in
/-- Off the planted identity, `patchTId` equals `tId`, the simulator does not abort, and
`toPlant` commutes with recording `.inl id` in `seen`. -/
public theorem extract_step_agree {mode : Bool} {x₀ : Id ⊕ (Id × Epoch)} {targetIdx : ℕ}
    {tId : Id → F} {c : F} {id : Id} {tr : RevIbeTrackState Id Epoch G₁ Gₜ}
    (hg : GoodTrackState x₀ targetIdx tr) (hnhit : ¬ (mode = true ∧ x₀ = .inl id)) :
    patchTId mode x₀ tId c id = tId id ∧
      (mode && decide ((tr.toPlant targetIdx).planted = some (.inl id))) = false ∧
      (if mode then { tr with seen := .inl id :: tr.seen } else tr).toPlant targetIdx =
        (if mode then { tr.toPlant targetIdx with seen := .inl id :: (tr.toPlant targetIdx).seen }
          else tr.toPlant targetIdx) := by
  refine ⟨?_, ?_, by cases mode <;> rfl⟩
  · cases mode with
    | false => rfl
    | true =>
      cases x₀ with
      | inl id₀ =>
        by_cases hid : id = id₀
        · exact absurd ⟨rfl, congrArg Sum.inl hid.symm⟩ hnhit
        · simp [patchTId, hid]
      | inr _ => rfl
  · cases mode
    · rfl
    · simp only [Bool.true_and, decide_eq_false_iff_not]
      exact planted_ne_of_good hg fun heq => hnhit ⟨rfl, heq.symm⟩

omit [Field F] [AddCommGroup G₂] [Module F G₂] [DecidableEq Salt] in
/-- Off the planted `(id, ep)` pair, `patchTEp` equals `tEp`, the simulator does not abort, and
`toPlant` commutes with recording `.inr (id, ep)` in `seen`. -/
public theorem keyUpdate_step_agree {mode : Bool} {x₀ : Id ⊕ (Id × Epoch)} {targetIdx : ℕ}
    {tEp : Id × Epoch → F} {c : F} {id : Id} {ep : Epoch} {tr : RevIbeTrackState Id Epoch G₁ Gₜ}
    (hg : GoodTrackState x₀ targetIdx tr) (hnhit : ¬ (mode = false ∧ x₀ = .inr (id, ep))) :
    patchTEp mode x₀ tEp c (id, ep) = tEp (id, ep) ∧
      ((!mode) && decide ((tr.toPlant targetIdx).planted = some (.inr (id, ep)))) = false ∧
      (if !mode then { tr with seen := .inr (id, ep) :: tr.seen } else tr).toPlant targetIdx =
        (if !mode then { tr.toPlant targetIdx with
            seen := .inr (id, ep) :: (tr.toPlant targetIdx).seen }
          else tr.toPlant targetIdx) := by
  refine ⟨?_, ?_, by cases mode <;> rfl⟩
  · cases mode with
    | false =>
      cases x₀ with
      | inl _ => rfl
      | inr p₀ =>
        by_cases hp : (id, ep) = p₀
        · exact absurd ⟨rfl, congrArg Sum.inr hp.symm⟩ hnhit
        · simp [patchTEp, hp]
    | true => rfl
  · cases mode
    · simp only [Bool.not_false, Bool.true_and, decide_eq_false_iff_not]
      exact planted_ne_of_good hg fun heq => hnhit ⟨rfl, heq.symm⟩
    · rfl

omit [Field F] [AddCommGroup G₂] [Module F G₂] [DecidableEq Salt] [DecidableEq Id]
  [DecidableEq Epoch] in
/-- If `x0` does not match `mode`, `KeyFree` is always false. -/
public theorem not_keyFree_of_not_match {mode : Bool} {x₀ : Id ⊕ (Id × Epoch)}
    (hnm : ¬ (match mode, x₀ with | true, .inl _ => True | false, .inr _ => True | _, _ => False))
    (skLog : List Id) (kuLog : List (Id × Epoch)) : ¬ KeyFree mode x₀ skLog kuLog := by
  intro h
  cases mode <;> cases x₀ <;> simp [KeyFree] at h <;> exact hnm trivial

/-! ### Uniform Table Resampling for Single-Point Patching -/

omit [Field F] [AddCommGroup G₂] [Module F G₂] [DecidableEq Salt] in
/-- Resampling the single table entry at `x0` with a fresh uniform `c : F` preserves the joint
uniform distribution of `(tId, tEp)`. -/
public theorem resample_tables_patch [Fintype F] [Nonempty F] [Fintype Id] [Fintype Epoch]
    (mode : Bool) (x₀ : Id ⊕ (Id × Epoch)) (f : (Id → F) → (Id × Epoch → F) → ℝ≥0∞) :
    (∑' tId : Id → F, uniformOracle Id F tId *
      ∑' tEp : Id × Epoch → F, uniformOracle (Id × Epoch) F tEp * f tId tEp) =
    ∑' c : F, PMF.uniformOfFintype F c *
      ∑' tId : Id → F, uniformOracle Id F tId *
        ∑' tEp : Id × Epoch → F, uniformOracle (Id × Epoch) F tEp *
          f (patchTId mode x₀ tId c) (patchTEp mode x₀ tEp c) := by
  classical
  have hupd {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) (g : (ι → F) → ℝ≥0∞) :
      (∑' t : ι → F, uniformOracle ι F t * g t) =
      ∑' c : F, PMF.uniformOfFintype F c *
        ∑' t : ι → F, uniformOracle ι F t * g (Function.update t i₀ c) := by
    let O₀ : BitFixingOracle ι F 0 := ⟨∅, Nat.zero_le 0, fun _ => Classical.arbitrary F⟩
    have hO₀ : O₀.toPMF = uniformOracle ι F := BitFixingOracle.toPMF_empty_eq_uniformOracle _
    have hpmf : ((uniformOracle ι F).bind fun t => (PMF.uniformOfFintype F).map fun c =>
        Function.update t i₀ c) = uniformOracle ι F := by
      simpa only [hO₀] using O₀.toPMF_bind_update_uniform (x := i₀) (Finset.notMem_empty i₀)
    conv_lhs => rw [← hpmf]
    simp only [PMF.bind_apply, PMF.map_apply]
    simp_rw [← ENNReal.tsum_mul_right, mul_assoc]
    rw [tsum_comm]
    conv_rhs =>
      simp only [← ENNReal.tsum_mul_left]
      rw [tsum_comm]
    refine tsum_congr fun t => ?_
    rw [ENNReal.tsum_mul_left]
    simp_rw [← ENNReal.tsum_mul_right]
    rw [tsum_comm, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun c => ?_
    simp_rw [ite_mul, zero_mul, tsum_ite_eq]
    exact mul_left_comm _ _ _
  cases mode with
  | false =>
    cases x₀ with
    | inl _ => simp only [patchTId, patchTEp, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    | inr p₀ =>
      simp only [patchTId, patchTEp]
      simp_rw [hupd p₀ (f _), ← ENNReal.tsum_mul_left]
      rw [tsum_comm]
      exact tsum_congr fun _ => tsum_congr fun _ => tsum_congr fun _ => by rw [mul_left_comm]
  | true =>
    cases x₀ with
    | inl id₀ =>
      simp only [patchTId, patchTEp]
      exact hupd id₀ fun tId =>
        ∑' tEp : Id × Epoch → F, uniformOracle (Id × Epoch) F tEp * f tId tEp
    | inr _ => simp only [patchTId, patchTEp, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end Cslib.Crypto.AIROM.SaltedRevocableIBE.Internal
