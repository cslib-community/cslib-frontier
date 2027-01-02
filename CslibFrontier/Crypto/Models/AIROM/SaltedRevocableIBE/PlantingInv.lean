/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.PlantingSetup
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# Passive Tracker Support Invariants for Salted Revocable IBE

Internal proof module establishing `RevIbeTrackInv` and `trackExec_support_invariants`: every
supported challenged execution of `revIbeTrackExec` satisfies the adaptive admissibility
invariant, `roOrder` nodup / `seen` accounting, and `roOrder.length <= Q`, `padLog.length <= Q`
(`Q = revIbeAdvQueries q1 q2 T`).
-/

namespace Cslib.Crypto.AIROM.SaltedRevocableIBE.Internal

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal NNReal Probability

variable {F Salt Id Epoch G₁ G₂ Gₜ State Req : Type} {mLen : ℕ}
  [Field F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ]
  [DecidableEq Salt] [DecidableEq Id] [DecidableEq Epoch] [LE Epoch] [DecidableLE Epoch]

/-- Structural invariant on `RevIbeTrackState`: `roOrder` has no duplicates, every entry of
`roOrder` is in `seen`, and every entry of `seen` outside `roOrder` came from an answered
`extract` (`mode = true`) or `keyUpdate` (`mode = false`) query. -/
@[expose] public def RevIbeTrackInv (mode : Bool) (skLog : List Id) (kuLog : List (Id × Epoch))
    (tr : RevIbeTrackState Id Epoch G₁ Gₜ) : Prop :=
  tr.roOrder.Nodup ∧
  (∀ k ∈ tr.roOrder, k ∈ tr.seen) ∧
  (∀ k ∈ tr.seen, k ∈ tr.roOrder ∨
    if mode then ∃ id, k = .inl id ∧ id ∈ skLog
    else ∃ p, k = .inr p ∧ p ∈ kuLog)

omit [Field F] [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Salt] [LE Epoch] [DecidableLE Epoch] in
private theorem revIbeTrackStep_inv (mode : Bool) (skLog : List Id) (kuLog : List (Id × Epoch))
    (key : Id ⊕ (Id × Epoch)) (tr : RevIbeTrackState Id Epoch G₁ Gₜ)
    (h : RevIbeTrackInv mode skLog kuLog tr) :
    RevIbeTrackInv mode skLog kuLog (revIbeTrackStep key tr) := by
  unfold revIbeTrackStep
  split_ifs with hmem
  · exact h
  · rcases h with ⟨hnodup, hsub, hseen⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hnodup, List.nodup_singleton _, fun x hx y hy heq => ?_⟩
      simp only [List.mem_singleton] at hy
      subst hy
      exact hmem (heq ▸ hsub x hx)
    · intro k hk
      rcases List.mem_append.mp hk with h1 | h2
      · exact List.mem_cons_of_mem _ (hsub k h1)
      · simp only [List.mem_singleton] at h2
        exact h2 ▸ List.mem_cons_self
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk'
      · exact Or.inl (List.mem_append_right _ List.mem_cons_self)
      · rcases hseen k hk' with hro | hkey
        · exact Or.inl (List.mem_append_left _ hro)
        · exact Or.inr hkey

omit [AddCommGroup G₁] [Module F G₁] [AddCommGroup Gₜ] [Module F Gₜ]
  [LE Epoch] [DecidableLE Epoch] in
private theorem trackOracle_support_inv {α : Type} {T : ℕ} (mode : Bool) (g₂ : G₂) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F)
    (skLog : List Id) (kuLog : List (Id × Epoch))
    {A : ProbOracleComp (fun _ : RevIbeDomain Salt Id Epoch G₁ Gₜ => RevIbeRange G₂ mLen) α}
    (hA : A.IsQueryBounded T) (tr : RevIbeTrackState Id Epoch G₁ Gₜ)
    (hinv : RevIbeTrackInv mode skLog kuLog tr)
    {z : α × RevIbeTrackState Id Epoch G₁ Gₜ}
    (hz : z ∈ (ProbComp.eval ((A.runState fun q u =>
      pure (revIbeTrackOracle mode g₂ a H0 tId tEp q u)).run tr)).support) :
    RevIbeTrackInv mode skLog kuLog z.2 ∧
      z.2.roOrder.length ≤ tr.roOrder.length + T ∧
      z.2.padLog.length ≤ tr.padLog.length + T := by
  have hstep_inv : ∀ q s (w : _),
      w ∈ (ProbComp.eval (pure (revIbeTrackOracle mode g₂ a H0 tId tEp q s))).support →
      RevIbeTrackInv mode skLog kuLog s → RevIbeTrackInv mode skLog kuLog w.2 := by
    intro ⟨a', tag⟩ s w hw hs
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hw
    subst hw
    by_cases ha : a' = a
    · subst ha
      cases tag with
      | padHash _ _ _ _ => simpa [revIbeTrackOracle, RevIbeTrackInv] using hs
      | idHash id =>
        simp only [revIbeTrackOracle, ne_eq, not_true_eq_false, ↓reduceIte]
        split_ifs
        · exact revIbeTrackStep_inv mode skLog kuLog (.inl id) s hs
        · exact hs
      | epHash id ep =>
        simp only [revIbeTrackOracle, ne_eq, not_true_eq_false, ↓reduceIte]
        split_ifs
        · exact hs
        · exact revIbeTrackStep_inv mode skLog kuLog (.inr (id, ep)) s hs
    · simpa [revIbeTrackOracle, ha] using hs
  have hinv' : RevIbeTrackInv mode skLog kuLog z.2 :=
    ProbOracleComp.run_interpret_invariant _ (RevIbeTrackInv mode skLog kuLog)
      (fun q s hs r s' hstep => hstep_inv q s (r, s') hstep hs) A tr hinv z.1 z.2
      (ProbOracleComp.eval_run_interpret _ A tr ▸ hz)
  have hlen (f : RevIbeTrackState Id Epoch G₁ Gₜ → ℕ)
      (hpad : ∀ id ep u k s, f { s with padLog := (id, ep, u, k) :: s.padLog } ≤ f s + 1)
      (hstep : ∀ key s, f (revIbeTrackStep key s) ≤ f s + 1) : f z.2 ≤ f tr + T :=
    measure_runState_le hA (fun q u => pure (revIbeTrackOracle mode g₂ a H0 tId tEp q u)) f
      (fun ⟨a', tag⟩ s w hw => by
        simp only [StateT.run, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hw
        subst hw
        by_cases ha : a' = a
        · subst ha
          cases tag with
          | padHash id ep u k => simpa [revIbeTrackOracle] using hpad id ep u k s
          | idHash id =>
            simp only [revIbeTrackOracle, ne_eq, not_true_eq_false, ↓reduceIte]
            split_ifs
            · exact hstep (.inl id) s
            · exact Nat.le_succ _
          | epHash id ep =>
            simp only [revIbeTrackOracle, ne_eq, not_true_eq_false, ↓reduceIte]
            split_ifs
            · exact Nat.le_succ _
            · exact hstep (.inr (id, ep)) s
        · simp [revIbeTrackOracle, ha]) tr z hz
  refine ⟨hinv', hlen (fun s => s.roOrder.length) (fun _ _ _ _ _ => Nat.le_succ _) (fun key s => by
      unfold revIbeTrackStep
      split_ifs <;> simp),
    hlen (fun s => s.padLog.length) (fun _ _ _ _ _ => le_rfl) (fun key s => by
      unfold revIbeTrackStep
      split_ifs <;> simp)⟩

omit [Field F] [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Salt] [DecidableEq Id] [DecidableEq Epoch]
  [LE Epoch] [DecidableLE Epoch] in
private theorem trackInv_cons_sk (mode : Bool) (id : Id) (skLog : List Id)
    (kuLog : List (Id × Epoch)) (tr : RevIbeTrackState Id Epoch G₁ Gₜ)
    (h : RevIbeTrackInv mode skLog kuLog tr) :
    RevIbeTrackInv mode (id :: skLog) kuLog
      (if mode then { tr with seen := .inl id :: tr.seen } else tr) := by
  rcases h with ⟨hnodup, hsub, hseen⟩
  cases mode with
  | false => exact ⟨hnodup, hsub, hseen⟩
  | true =>
    refine ⟨hnodup, fun k hk => List.mem_cons_of_mem _ (hsub k hk), fun k hk => ?_⟩
    rcases List.mem_cons.mp hk with rfl | hk'
    · exact Or.inr ⟨id, rfl, List.mem_cons_self⟩
    · rcases hseen k hk' with hro | ⟨j, rfl, hj⟩
      · exact Or.inl hro
      · exact Or.inr ⟨j, rfl, List.mem_cons_of_mem _ hj⟩

omit [Field F] [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Salt] [DecidableEq Id] [DecidableEq Epoch]
  [LE Epoch] [DecidableLE Epoch] in
private theorem trackInv_cons_ku (mode : Bool) (id : Id) (ep : Epoch) (skLog : List Id)
    (kuLog : List (Id × Epoch)) (tr : RevIbeTrackState Id Epoch G₁ Gₜ)
    (h : RevIbeTrackInv mode skLog kuLog tr) :
    RevIbeTrackInv mode skLog ((id, ep) :: kuLog)
      (if !mode then { tr with seen := .inr (id, ep) :: tr.seen } else tr) := by
  rcases h with ⟨hnodup, hsub, hseen⟩
  cases mode with
  | true => exact ⟨hnodup, hsub, hseen⟩
  | false =>
    refine ⟨hnodup, fun k hk => List.mem_cons_of_mem _ (hsub k hk), fun k hk => ?_⟩
    rcases List.mem_cons.mp hk with rfl | hk'
    · exact Or.inr ⟨(id, ep), rfl, List.mem_cons_self⟩
    · rcases hseen k hk' with hro | ⟨p, rfl, hp⟩
      · exact Or.inl hro
      · exact Or.inr ⟨p, rfl, List.mem_cons_of_mem _ hp⟩

omit [Field F] [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Salt] [DecidableEq Id] [DecidableEq Epoch]
  [LE Epoch] [DecidableLE Epoch] in
private theorem lengths_if_cons_seen (b : Bool) (k : Id ⊕ (Id × Epoch))
    (tr : RevIbeTrackState Id Epoch G₁ Gₜ) :
    (if b then { tr with seen := k :: tr.seen } else tr).roOrder.length = tr.roOrder.length ∧
      (if b then { tr with seen := k :: tr.seen } else tr).padLog.length = tr.padLog.length := by
  cases b <;> exact ⟨rfl, rfl⟩

omit [AddCommGroup G₁] [Module F G₁] [AddCommGroup Gₜ] [Module F Gₜ] in
/-- Support invariants for `revIbeTrackPhase1`. -/
public theorem trackPhase1_support {T : ℕ} (mode : Bool) (g₂ : G₂) (pk₁ : G₁) (pk₂ : G₂)
    (a : Salt) (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F)
    {B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (skLog : List Id) (kuLog revLog : List (Id × Epoch))
      (st : Option State) (rep : RevIbeReply G₁ G₂ mLen) (tr : RevIbeTrackState Id Epoch G₁ Gₜ)
      (id : Id) (ep : Epoch) (req : Req) (st' : State)
      (skLog₁ : List Id) (kuLog₁ revLog₁ : List (Id × Epoch))
      (tr₁ : RevIbeTrackState Id Epoch G₁ Gₜ),
      RevIbeTrackInv mode skLog kuLog tr →
      (.challenged id ep req st' skLog₁ kuLog₁ revLog₁, tr₁) ∈
        (ProbComp.eval (revIbeTrackPhase1 mode g₂ pk₁ pk₂ a H0 tId tEp B
          rem skLog kuLog revLog st rep tr)).support →
      ¬ (id ∈ skLog₁ ∧ (id, ep) ∈ kuLog₁) ∧
        RevIbeTrackInv mode skLog₁ kuLog₁ tr₁ ∧
        tr₁.roOrder.length ≤ tr.roOrder.length + (rem + 1) * T ∧
        tr₁.padLog.length ≤ tr.padLog.length + (rem + 1) * T := by
  intro rem
  induction rem with
  | zero =>
    intro skLog kuLog revLog st rep tr id ep req st' skLog₁ kuLog₁ revLog₁ tr₁ hinv hz
    unfold revIbeTrackPhase1 at hz
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
    rcases hz with ⟨⟨act, tr'⟩, h0, h1⟩
    obtain ⟨hinv', hro', hpad'⟩ :=
      trackOracle_support_inv mode g₂ a H0 tId tEp skLog kuLog (hB _) tr hinv h0
    cases act with
    | challenge id' ep' req' st'' =>
      dsimp only at h1
      split_ifs at h1 with hbad
      · simp [ProbComp.eval_pure] at h1
      · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq,
          RevIbePhase1Out.challenged.injEq] at h1
        rcases h1 with ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
        exact ⟨hbad, hinv', by simpa using hro', by simpa using hpad'⟩
    | _ => simp [ProbComp.eval_pure] at h1
  | succ rem' ih =>
    intro skLog kuLog revLog st rep tr id ep req st' skLog₁ kuLog₁ revLog₁ tr₁ hinv hz
    unfold revIbeTrackPhase1 at hz
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
    rcases hz with ⟨⟨act, tr'⟩, h0, h1⟩
    obtain ⟨hinv', hro', hpad'⟩ :=
      trackOracle_support_inv mode g₂ a H0 tId tEp skLog kuLog (hB _) tr hinv h0
    cases act with
    | guess _ => simp [ProbComp.eval_pure] at h1
    | challenge id' ep' req' st'' =>
      dsimp only at h1
      split_ifs at h1 with hbad
      · simp [ProbComp.eval_pure] at h1
      · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq,
          RevIbePhase1Out.challenged.injEq] at h1
        rcases h1 with ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
        exact ⟨hbad, hinv', by nlinarith, by nlinarith⟩
    | extract id' st'' =>
      obtain ⟨hadm, hi, hr, hp⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (trackInv_cons_sk mode id' skLog kuLog tr' hinv') h1
      obtain ⟨hroEq, hpadEq⟩ := lengths_if_cons_seen mode (.inl id') tr'
      exact ⟨hadm, hi, by nlinarith, by nlinarith⟩
    | keyUpdate id' ep' st'' =>
      dsimp only at h1
      by_cases hrev : revIbeIsRevoked revLog id' ep'
      · rw [ite_eq_left hrev] at h1
        obtain ⟨hadm, hi, hr, hp⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ hinv' h1
        exact ⟨hadm, hi, by nlinarith, by nlinarith⟩
      · rw [ite_eq_right hrev] at h1
        obtain ⟨hadm, hi, hr, hp⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (trackInv_cons_ku mode id' ep' skLog kuLog tr' hinv') h1
        obtain ⟨hroEq, hpadEq⟩ := lengths_if_cons_seen (!mode) (.inr (id', ep')) tr'
        exact ⟨hadm, hi, by nlinarith, by nlinarith⟩
    | revoke _ _ _ =>
      obtain ⟨hadm, hi, hr, hp⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ hinv' h1
      exact ⟨hadm, hi, by nlinarith, by nlinarith⟩

omit [AddCommGroup G₁] [Module F G₁] [AddCommGroup Gₜ] [Module F Gₜ] in
/-- Support invariants for `revIbeTrackPhase2`. -/
public theorem trackPhase2_support {T : ℕ} (mode : Bool) (g₂ : G₂) (pk₁ : G₁) (pk₂ : G₂)
    (a : Salt) (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (chalId : Id) (chalEp : Epoch)
    {B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (skLog : List Id) (kuLog revLog : List (Id × Epoch))
      (st : Option State) (rep : RevIbeReply G₁ G₂ mLen) (tr : RevIbeTrackState Id Epoch G₁ Gₜ)
      (skLog₂ : List Id) (kuLog₂ : List (Id × Epoch)) (tr₂ : RevIbeTrackState Id Epoch G₁ Gₜ),
      ¬ (chalId ∈ skLog ∧ (chalId, chalEp) ∈ kuLog) →
      RevIbeTrackInv mode skLog kuLog tr →
      (skLog₂, kuLog₂, tr₂) ∈
        (ProbComp.eval (revIbeTrackPhase2 mode g₂ pk₁ pk₂ a H0 tId tEp chalId chalEp B
          rem skLog kuLog revLog st rep tr)).support →
      ¬ (chalId ∈ skLog₂ ∧ (chalId, chalEp) ∈ kuLog₂) ∧
        RevIbeTrackInv mode skLog₂ kuLog₂ tr₂ ∧
        tr₂.roOrder.length ≤ tr.roOrder.length + (rem + 1) * T ∧
        tr₂.padLog.length ≤ tr.padLog.length + (rem + 1) * T := by
  intro rem
  induction rem with
  | zero =>
    intro skLog kuLog revLog st rep tr skLog₂ kuLog₂ tr₂ hadm hinv hz
    unfold revIbeTrackPhase2 at hz
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
    rcases hz with ⟨⟨act, tr'⟩, h0, h1⟩
    obtain ⟨hinv', hro', hpad'⟩ :=
      trackOracle_support_inv mode g₂ a H0 tId tEp skLog kuLog (hB _) tr hinv h0
    cases act <;> (
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl⟩
      exact ⟨hadm, hinv', by simpa using hro', by simpa using hpad'⟩)
  | succ rem' ih =>
    intro skLog kuLog revLog st rep tr skLog₂ kuLog₂ tr₂ hadm hinv hz
    unfold revIbeTrackPhase2 at hz
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
    rcases hz with ⟨⟨act, tr'⟩, h0, h1⟩
    obtain ⟨hinv', hro', hpad'⟩ :=
      trackOracle_support_inv mode g₂ a H0 tId tEp skLog kuLog (hB _) tr hinv h0
    cases act with
    | guess _ | challenge _ _ _ _ =>
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl⟩
      exact ⟨hadm, hinv', by nlinarith, by nlinarith⟩
    | extract id' st'' =>
      dsimp only at h1
      by_cases hforb : id' = chalId ∧ (chalId, chalEp) ∈ kuLog
      · rw [ite_eq_left hforb] at h1
        obtain ⟨ha, hi, hr, hp⟩ := ih _ _ _ _ _ _ _ _ _ hadm hinv' h1
        exact ⟨ha, hi, by nlinarith, by nlinarith⟩
      · rw [ite_eq_right hforb] at h1
        have hadm' : ¬ (chalId ∈ id' :: skLog ∧ (chalId, chalEp) ∈ kuLog) := fun ⟨hsk, hku⟩ =>
          (List.mem_cons.mp hsk).elim (fun h => hforb ⟨h.symm, hku⟩) fun h => hadm ⟨h, hku⟩
        obtain ⟨ha, hi, hr, hp⟩ := ih _ _ _ _ _ _ _ _ _ hadm'
          (trackInv_cons_sk mode id' skLog kuLog tr' hinv') h1
        obtain ⟨hroEq, hpadEq⟩ := lengths_if_cons_seen mode (.inl id') tr'
        exact ⟨ha, hi, by nlinarith, by nlinarith⟩
    | keyUpdate id' ep' st'' =>
      dsimp only at h1
      by_cases hforb :
          revIbeIsRevoked revLog id' ep' ∨ (id' = chalId ∧ ep' = chalEp ∧ chalId ∈ skLog)
      · rw [ite_eq_left hforb] at h1
        obtain ⟨ha, hi, hr, hp⟩ := ih _ _ _ _ _ _ _ _ _ hadm hinv' h1
        exact ⟨ha, hi, by nlinarith, by nlinarith⟩
      · rw [ite_eq_right hforb] at h1
        have hadm' : ¬ (chalId ∈ skLog ∧ (chalId, chalEp) ∈ (id', ep') :: kuLog) :=
          fun ⟨hsk, hku⟩ =>
            (List.mem_cons.mp hku).elim (fun h => hforb (Or.inr ⟨(Prod.mk.inj h).1.symm,
              (Prod.mk.inj h).2.symm, hsk⟩)) fun h => hadm ⟨hsk, h⟩
        obtain ⟨ha, hi, hr, hp⟩ := ih _ _ _ _ _ _ _ _ _ hadm'
          (trackInv_cons_ku mode id' ep' skLog kuLog tr' hinv') h1
        obtain ⟨hroEq, hpadEq⟩ := lengths_if_cons_seen (!mode) (.inr (id', ep')) tr'
        exact ⟨ha, hi, by nlinarith, by nlinarith⟩
    | revoke _ _ _ =>
      obtain ⟨ha, hi, hr, hp⟩ := ih _ _ _ _ _ _ _ _ _ hadm hinv' h1
      exact ⟨ha, hi, by nlinarith, by nlinarith⟩

omit [AddCommGroup G₁] [Module F G₁] [AddCommGroup Gₜ] [Module F Gₜ] in
/-- Support invariants for `revIbeTrackExec`: every supported challenged execution satisfies
adaptive admissibility, `RevIbeTrackInv`, and `roOrder.length, padLog.length <= revIbeAdvQueries`.
-/
public theorem trackExec_support_invariants {T : ℕ} (mode : Bool) (g₂ : G₂)
    (pk₁ : G₁) (pk₂ : G₂) (uStar : G₁) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (q₁ q₂ : ℕ)
    {B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen}
    (hB : ∀ c, (B c).IsQueryBounded T)
    {id : Id} {ep : Epoch} {skLog₂ : List Id} {kuLog₂ : List (Id × Epoch)}
    {tr₂ : RevIbeTrackState Id Epoch G₁ Gₜ}
    (hz : some (id, ep, skLog₂, kuLog₂, tr₂) ∈
      (ProbComp.eval (revIbeTrackExec mode g₂ pk₁ pk₂ uStar a H0 tId tEp q₁ q₂ B)).support) :
    ¬ (id ∈ skLog₂ ∧ (id, ep) ∈ kuLog₂) ∧
      RevIbeTrackInv mode skLog₂ kuLog₂ tr₂ ∧
      tr₂.roOrder.length ≤ revIbeAdvQueries q₁ q₂ T ∧
      tr₂.padLog.length ≤ revIbeAdvQueries q₁ q₂ T := by
  unfold revIbeTrackExec at hz
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
  rcases hz with ⟨⟨out₁, tr₁⟩, h1, h2⟩
  cases out₁ with
  | halt _ => simp [ProbComp.eval_pure] at h2
  | challenged id' ep' req' st' skLog₁ kuLog₁ revLog₁ =>
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at h2
    rcases h2 with ⟨uPad, _, h3⟩
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at h3
    rcases h3 with ⟨⟨skLog₂', kuLog₂', tr₂'⟩, h4, h5⟩
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq,
      Prod.mk.injEq] at h5
    rcases h5 with ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hinv0 : RevIbeTrackInv mode ([] : List Id) ([] : List (Id × Epoch))
        (⟨[], [], []⟩ : RevIbeTrackState Id Epoch G₁ Gₜ) := by
      simp [RevIbeTrackInv]
    obtain ⟨hadm₁, hinv₁, hro₁, hpad₁⟩ :=
      trackPhase1_support mode g₂ pk₁ pk₂ a H0 tId tEp hB q₁ [] [] [] none .init ⟨[], [], []⟩
        id ep req' st' skLog₁ kuLog₁ revLog₁ tr₁ hinv0 h1
    obtain ⟨hadm₂, hinv₂, hro₂, hpad₂⟩ :=
      trackPhase2_support mode g₂ pk₁ pk₂ a H0 tId tEp id ep hB q₂ skLog₁ kuLog₁ revLog₁
        (some st') _ tr₁ skLog₂ kuLog₂ tr₂ hadm₁ hinv₁ h4
    have hsum : (q₁ + 1) * T + (q₂ + 1) * T = revIbeAdvQueries q₁ q₂ T := by
      dsimp only [revIbeAdvQueries]
      ring
    exact ⟨hadm₂, hinv₂, by simp only [List.length_nil, zero_add] at hro₁; omega,
      by simp only [List.length_nil, zero_add] at hpad₁; omega⟩

end Cslib.Crypto.AIROM.SaltedRevocableIBE.Internal
