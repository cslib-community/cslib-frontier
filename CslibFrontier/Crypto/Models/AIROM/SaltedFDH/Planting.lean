/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Defs
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Positivity

/-!
# Bellare-Rogaway Target-Planting Coupling for Salted Full-Domain Hash

Proves the two core cylinder-sum couplings on a uniform preimage table `r : M -> X` used by
`CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Reduction`:

* `Cslib.Crypto.AIROM.SaltedFDH.expected_saltedFdhTrackLoop_le_simLoop`: couples the real
  index-`i`-tracked execution `saltedFdhTrackLoop` against the trapdoor-free target-planted
  simulation `saltedFdhSimLoop`.
* `Cslib.Crypto.AIROM.SaltedFDH.expected_saltedFdhUnqueriedLoop_le`: bounds the probability of an
  unqueried forgery by `1 / |X|`.
-/

namespace Cslib.Crypto.AIROM.SaltedFDH

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Public Tracking Loops Used by the Reduction -/

/-- Index-`targetIdx` tracking RO handler: answers all queries identically to
`m |-> fwd pk (r m)` on salt `a` and `H0` off salt `a`, while updating `SaltedFdhSimState`
identically to `saltedFdhPlantOracle`. -/
@[expose] public def saltedFdhTrackOracle {PK Salt M X : Type}
    [DecidableEq Salt] [DecidableEq M]
    (fwd : PK → X → X) (pk : PK) (a : Salt) (H0 : Salt × M → X) (r : M → X) (targetIdx : ℕ) :
    (Salt × M) → StateT (SaltedFdhSimState M) ProbComp X :=
  fun (a', m) sim =>
    if a' ≠ a then pure (H0 (a', m), sim)
    else match sim.planted with
      | some mt =>
        let sim' := if m ∈ sim.seen then sim
          else ⟨m :: sim.seen, sim.roCount + 1, some mt⟩
        pure (fwd pk (r m), sim')
      | none =>
        if m ∈ sim.seen then pure (fwd pk (r m), sim)
        else if sim.roCount = targetIdx then
          pure (fwd pk (r m), ⟨m :: sim.seen, sim.roCount + 1, some m⟩)
        else
          pure (fwd pk (r m), ⟨m :: sim.seen, sim.roCount + 1, none⟩)

/-- Real execution loop tracking whether the winning forgery message equals the `targetIdx`-th
fresh salt-`a` RO query. -/
@[expose] public def saltedFdhTrackLoop {PK Salt M X State : Type}
    [DecidableEq Salt] [DecidableEq M] [DecidableEq X]
    (fwd : PK → X → X) (pk : PK) (a : Salt) (H0 : Salt × M → X) (r : M → X) (targetIdx : ℕ)
    (B : SaltedFdhChallenge PK Salt X State →
      ProbOracleComp (fun _ : Salt × M => X) (SaltedFdhQuery M Salt X State)) :
    ℕ → List M → Option (State × SaltedFdhSig Salt X) → SaltedFdhSimState M → ProbComp Bool
  | rem, log, st, sim => do
    let (resp, sim') ←
      (ProbOracleComp.runState (B ⟨pk, a, st⟩)
        (saltedFdhTrackOracle fwd pk a H0 r targetIdx)).run sim
    match resp with
    | .forge m sig =>
      return decide (m ∉ log ∧ sig.salt = a ∧ fwd pk sig.preimage = fwd pk (r m) ∧
        sim'.planted = some m)
    | .sign m st' =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        let sim'' : SaltedFdhSimState M := ⟨m :: sim'.seen, sim'.roCount, sim'.planted⟩
        saltedFdhTrackLoop fwd pk a H0 r targetIdx B rem' (m :: log) (some (st', ⟨a, r m⟩)) sim''

/-- Seen-set tracking RO handler for bounding unqueried forgeries. -/
@[expose] public def saltedFdhSeenOracle {PK Salt M X : Type}
    [DecidableEq Salt] [DecidableEq M]
    (fwd : PK → X → X) (pk : PK) (a : Salt) (H0 : Salt × M → X) (r : M → X) :
    (Salt × M) → StateT (List M) ProbComp X :=
  fun (a', m) seen =>
    if a' ≠ a then pure (H0 (a', m), seen)
    else pure (fwd pk (r m), if m ∈ seen then seen else m :: seen)

/-- Unqueried-forgery loop accepting iff the final forgery message `m` was never seen on salt `a`
and satisfies `fwd pk sig.preimage = fwd pk (r m)`. -/
@[expose] public def saltedFdhUnqueriedLoop {PK Salt M X State : Type}
    [DecidableEq Salt] [DecidableEq M] [DecidableEq X]
    (fwd : PK → X → X) (pk : PK) (a : Salt) (H0 : Salt × M → X) (r : M → X)
    (B : SaltedFdhChallenge PK Salt X State →
      ProbOracleComp (fun _ : Salt × M => X) (SaltedFdhQuery M Salt X State)) :
    ℕ → Option (State × SaltedFdhSig Salt X) → List M → ProbComp Bool
  | rem, st, seen => do
    let (resp, seen') ←
      (ProbOracleComp.runState (B ⟨pk, a, st⟩) (saltedFdhSeenOracle fwd pk a H0 r)).run seen
    match resp with
    | .forge m sig => return decide (m ∉ seen' ∧ fwd pk sig.preimage = fwd pk (r m))
    | .sign m st' =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        saltedFdhUnqueriedLoop fwd pk a H0 r B rem' (some (st', ⟨a, r m⟩)) (m :: seen')

private abbrev FdhAdv (PK Salt M X State : Type) :=
  SaltedFdhChallenge PK Salt X State →
    ProbOracleComp (fun _ : Salt × M => X) (SaltedFdhQuery M Salt X State)

/-! ### Cylinder Sums on Uniform Preimage Tables -/

section CylSum

variable {M X : Type} [Fintype M] [DecidableEq M] [Fintype X] [Nonempty X] [DecidableEq X]

private noncomputable def cylSum (J : Finset M) (z : M → X) (g : (M → X) → ℝ) : ℝ :=
  ∑ r : M → X, if ∀ m ∈ J, r m = z m then (uniformOracle M X r).toReal * g r else 0

private noncomputable def xAvg (g : X → ℝ) : ℝ :=
  (Fintype.card X : ℝ)⁻¹ * ∑ y : X, g y

private theorem cylSum_empty (z : M → X) (g : (M → X) → ℝ) :
    cylSum ∅ z g = ∑ r : M → X, (uniformOracle M X r).toReal * g r := by
  simp [cylSum]

private theorem cylSum_nonneg (J : Finset M) (z : M → X) {g : (M → X) → ℝ}
    (hg : ∀ r, 0 ≤ g r) : 0 ≤ cylSum J z g :=
  Finset.sum_nonneg fun r _ => by
    split_ifs
    · exact mul_nonneg ENNReal.toReal_nonneg (hg r)
    · exact le_rfl

private theorem cylSum_congr (J : Finset M) (z : M → X) {g₁ g₂ : (M → X) → ℝ}
    (h : ∀ r, (∀ m ∈ J, r m = z m) → g₁ r = g₂ r) :
    cylSum J z g₁ = cylSum J z g₂ :=
  Finset.sum_congr rfl fun r _ => by
    by_cases hr : ∀ m ∈ J, r m = z m
    · rw [ite_eq_left hr, ite_eq_left hr, h r hr]
    · rw [ite_eq_right hr, ite_eq_right hr]

private theorem cylSum_congr_le (J : Finset M) (z : M → X) {g₁ g₁' g₂ g₂' : (M → X) → ℝ}
    (h₁ : ∀ r, (∀ m ∈ J, r m = z m) → g₁ r = g₁' r)
    (h₂ : ∀ r, (∀ m ∈ J, r m = z m) → g₂ r = g₂' r)
    (hle : cylSum J z g₁' ≤ cylSum J z g₂') :
    cylSum J z g₁ ≤ cylSum J z g₂ := by
  rwa [cylSum_congr J z h₁, cylSum_congr J z h₂]

private theorem cylSum_le (J : Finset M) (z : M → X) {g₁ g₂ : (M → X) → ℝ}
    (h : ∀ r, (∀ m ∈ J, r m = z m) → g₁ r ≤ g₂ r) :
    cylSum J z g₁ ≤ cylSum J z g₂ :=
  Finset.sum_le_sum fun r _ => by
    by_cases hr : ∀ m ∈ J, r m = z m
    · rw [ite_eq_left hr, ite_eq_left hr]
      exact mul_le_mul_of_nonneg_left (h r hr) ENNReal.toReal_nonneg
    · rw [ite_eq_right hr, ite_eq_right hr]

private theorem cylSum_const_mul (J : Finset M) (z : M → X) (c : ℝ) (g : (M → X) → ℝ) :
    cylSum J z (fun r => c * g r) = c * cylSum J z g := by
  unfold cylSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> ring

private theorem cylSum_fin_sum {ι : Type*} [Fintype ι] (J : Finset M) (z : M → X)
    (g : ι → (M → X) → ℝ) :
    cylSum J z (fun r => ∑ i : ι, g i r) = ∑ i : ι, cylSum J z (g i) := by
  unfold cylSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : ∀ m ∈ J, r m = z m
  · rw [ite_eq_left hr, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (ite_eq_left hr).symm
  · rw [ite_eq_right hr]
    exact (Finset.sum_eq_zero fun i _ => ite_eq_right hr).symm

private theorem cylSum_split (J : Finset M) (z : M → X) {m : M} (hm : m ∉ J)
    (g : (M → X) → ℝ) :
    cylSum J z g = ∑ x : X, cylSum (insert m J) (Function.update z m x) g := by
  unfold cylSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : ∀ u ∈ J, r u = z u
  · rw [ite_eq_left hr, Finset.sum_eq_single (r m)]
    · have hins : ∀ u ∈ insert m J, r u = Function.update z m (r m) u := fun u hu => by
        rcases Finset.mem_insert.mp hu with rfl | huJ
        · simp
        · simp [show u ≠ m from fun h => hm (h ▸ huJ), hr u huJ]
      rw [ite_eq_left hins]
    · intro x _ hne
      have hnot : ¬ ∀ u ∈ insert m J, r u = Function.update z m x u := fun h =>
        hne (by simpa using (h m (Finset.mem_insert_self m J)).symm)
      rw [ite_eq_right hnot]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hr]
    symm
    refine Finset.sum_eq_zero fun x _ => ?_
    have hnot : ¬ ∀ u ∈ insert m J, r u = Function.update z m x u := fun h =>
      hr fun u huJ => by
        simpa [show u ≠ m from fun h' => hm (h' ▸ huJ)] using h u (Finset.mem_insert_of_mem huJ)
    rw [ite_eq_right hnot]

private theorem cylSum_split_le (seen : List M) (z : M → X) {m : M} (hm : m ∉ seen)
    {g₁ g₂ : (M → X) → ℝ} {g₁' g₂' : X → (M → X) → ℝ}
    (h₁ : ∀ x r, r m = x → g₁ r = g₁' x r) (h₂ : ∀ x r, r m = x → g₂ r = g₂' x r)
    (hle : ∀ x, cylSum (m :: seen).toFinset (Function.update z m x) (g₁' x) ≤
      cylSum (m :: seen).toFinset (Function.update z m x) (g₂' x)) :
    cylSum seen.toFinset z g₁ ≤ cylSum seen.toFinset z g₂ := by
  have hm' : m ∉ seen.toFinset := fun h => hm (List.mem_toFinset.mp h)
  rw [cylSum_split seen.toFinset z hm', cylSum_split seen.toFinset z hm']
  refine Finset.sum_le_sum fun x _ => cylSum_congr_le _ _
    (fun r hr => h₁ x r (by simpa using hr m (Finset.mem_insert_self m _)))
    (fun r hr => h₂ x r (by simpa using hr m (Finset.mem_insert_self m _))) ?_
  rw [← List.toFinset_cons]
  exact hle x

private theorem cylSum_update_avg (J : Finset M) (z : M → X) {m : M} (hm : m ∉ J)
    (g : (M → X) → ℝ) :
    cylSum J z g =
      (Fintype.card X : ℝ)⁻¹ * ∑ x : X, cylSum J z (fun r => g (Function.update r m x)) := by
  let h : (M → X) → ℝ := fun r => if ∀ u ∈ J, r u = z u then g r else 0
  have hlhs : cylSum J z g = ∑ r : M → X, (PMF.uniformOfFintype (M → X) r).toReal * h r :=
    Finset.sum_congr rfl fun r _ => by
      dsimp only [h]
      split_ifs <;> simp [uniformOracle]
  have hupd := congrArg (fun ν : PMF (M → X) => ∑ r : M → X, (ν r).toReal * h r)
    (Probability.PMF.uniformOfFintype_update (ι := M) (γ := X) m)
  rw [hlhs, ← hupd]
  have hmap (x : X) :
      ∑ r : M → X, (((PMF.uniformOfFintype (M → X)).map fun r0 => Function.update r0 m x) r).toReal
          * h r = cylSum J z (fun r0 => g (Function.update r0 m x)) := by
    rw [Probability.PMF.sum_map_mul]
    refine Finset.sum_congr rfl fun r0 _ => ?_
    have hiff : (∀ u ∈ J, Function.update r0 m x u = z u) ↔ ∀ u ∈ J, r0 u = z u :=
      forall₂_congr fun u hu => by simp [show u ≠ m from fun h' => hm (h' ▸ hu)]
    dsimp only [h, uniformOracle]
    by_cases hr : ∀ u ∈ J, r0 u = z u
    · rw [ite_eq_left (hiff.mpr hr), ite_eq_left hr]
    · rw [ite_eq_right (mt hiff.mp hr), ite_eq_right hr, mul_zero]
  have h1 (r : M → X) :
      (((PMF.uniformOfFintype X).bind fun x =>
        (PMF.uniformOfFintype (M → X)).map fun r0 => Function.update r0 m x) r).toReal =
      (Fintype.card X : ℝ)⁻¹ * ∑ x : X,
        (((PMF.uniformOfFintype (M → X)).map fun r0 => Function.update r0 m x) r).toReal := by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    simp_rw [ENNReal.toReal_mul, Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]
  simp_rw [h1, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact congrArg ((Fintype.card X : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun x _ => hmap x)

private theorem cylSum_insert_const (J : Finset M) (z : M → X) {m : M} (hm : m ∉ J) (x : X) :
    cylSum (insert m J) (Function.update z m x) (fun _ => 1) =
      (Fintype.card X : ℝ)⁻¹ * cylSum J z (fun _ => 1) := by
  have heq (x' : X) : cylSum (insert m J) (Function.update z m x') (fun _ => 1) =
      cylSum (insert m J) (Function.update z m x) (fun _ => 1) := by
    let e := Equiv.piCongrRight fun u : M => if u = m then Equiv.swap x x' else Equiv.refl X
    refine Fintype.sum_equiv e _ _ fun r => ?_
    have hiff : (∀ u ∈ insert m J, e r u = Function.update z m x u) ↔
        ∀ u ∈ insert m J, r u = Function.update z m x' u := forall₂_congr fun u hu => by
      rcases Finset.mem_insert.mp hu with rfl | huJ
      · simp [e, Equiv.swap_apply_eq_iff]
      · simp [e, show u ≠ m from fun h => hm (h ▸ huJ)]
    exact if_congr hiff.symm (by simp [uniformOracle]) rfl
  have hsp := cylSum_split J z hm (fun _ => 1)
  simp_rw [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsp
  rw [hsp, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := X)), one_mul]

omit [Fintype M] [Fintype X] [Nonempty X] [DecidableEq X] in
private theorem toFinset_cons_of_mem {m : M} {l : List M} (hm : m ∈ l) :
    (m :: l).toFinset = l.toFinset := by
  ext u
  simp only [List.toFinset_cons, Finset.mem_insert, or_iff_right_iff_imp]
  exact fun h => h ▸ List.mem_toFinset.mpr hm

end CylSum

/-! ### `runState` Query Helpers -/

private theorem prob_runState_query_inl {D R σ α : Type}
    (O : D → StateT σ ProbComp R) (m : ℕ)
    (cont : probOracleSpec (fun _ : D => R) (Sum.inl m) → ProbOracleComp (fun _ : D => R) α)
    (s : σ) (next : α × σ → ProbComp Bool) :
    Pr[(ProbOracleComp.runState (OracleComp.query (Sum.inl m) >>= cont) O).run s >>= next] =
      ((m + 1 : ℕ) : ℝ)⁻¹ *
        ∑ c : Fin (m + 1), Pr[(ProbOracleComp.runState (cont c) O).run s >>= next] := by
  have heq :
      (ProbOracleComp.runState (OracleComp.query (Sum.inl m) >>= cont) O).run s >>= next =
        ProbComp.unifFin m >>= fun c => (ProbOracleComp.runState (cont c) O).run s >>= next := by
    simp only [runState_bind]
    rfl
  rw [heq, ProbComp.probability_bind]
  simp only [ProbComp.eval_unifFin, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fin]
  rw [← Finset.mul_sum]

private theorem prob_runState_query_inr {D R σ α : Type}
    (O : D → StateT σ ProbComp R) (q : D)
    (cont : probOracleSpec (fun _ : D => R) (Sum.inr q) → ProbOracleComp (fun _ : D => R) α)
    (s : σ) (next : α × σ → ProbComp Bool) :
    (ProbOracleComp.runState (OracleComp.query (Sum.inr q) >>= cont) O).run s >>= next =
      O q s >>= fun rs => (ProbOracleComp.runState (cont rs.1) O).run rs.2 >>= next := by
  change (ProbOracleComp.runState (ProbOracleComp.query q >>= cont) O).run s >>= next = _
  rw [runState_bind, runState_query]
  simp only [StateT.run_bind, bind_assoc]
  rfl

/-! ### Unqueried Forgery Bound -/

section Unqueried

variable {PK Salt M X State : Type}
  [Fintype M] [DecidableEq M] [Fintype X] [Nonempty X] [DecidableEq X] [DecidableEq Salt]

private theorem cylSum_unqueriedStep_le {α : Type}
    (f : PK → X ≃ X) (pk : PK) (a : Salt) (H0 : Salt × M → X)
    (p : ProbOracleComp (fun _ : Salt × M => X) α)
    (next : (M → X) → α × List M → ProbComp Bool)
    (hnext : ∀ (v : α) (seen : List M) (z : M → X),
      cylSum seen.toFinset z (fun r => Pr[next r (v, seen)]) ≤
        cylSum seen.toFinset z (fun _ => (Fintype.card X : ℝ)⁻¹)) :
    ∀ (seen : List M) (z : M → X),
      cylSum seen.toFinset z (fun r =>
        Pr[(ProbOracleComp.runState p
          (saltedFdhSeenOracle (fun pk => f pk) pk a H0 r)).run seen >>= next r]) ≤
        cylSum seen.toFinset z (fun _ => (Fintype.card X : ℝ)⁻¹) := by
  induction p using OracleComp.induction with
  | pure v =>
    exact fun seen z => by simpa [runState_pure, StateT.run_pure, pure_bind] using hnext v seen z
  | query_bind q cont ih =>
    intro seen z
    cases q with
    | inl n =>
      change cylSum seen.toFinset z (fun r =>
        Pr[(ProbOracleComp.runState (OracleComp.query (Sum.inl n) >>= cont) _).run seen >>=
          next r]) ≤ _
      rw [cylSum_congr seen.toFinset z fun r _ => prob_runState_query_inl _ n cont seen (next r),
        cylSum_const_mul, cylSum_fin_sum]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c seen z)
        (by positivity)).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact inv_mul_cancel_left₀ (by positivity) _
    | inr q =>
      rcases q with ⟨a', m⟩
      change cylSum seen.toFinset z (fun r =>
        Pr[(ProbOracleComp.runState (OracleComp.query (Sum.inr (a', m)) >>= cont) _).run seen >>=
          next r]) ≤ _
      rw [cylSum_congr seen.toFinset z fun r _ => congrArg (Pr[·])
        (prob_runState_query_inr _ (a', m) cont seen (next r))]
      dsimp only [saltedFdhSeenOracle]
      by_cases ha : a' ≠ a
      · simpa [ha, pure_bind] using ih (H0 (a', m)) seen z
      · simp only [ha, ↓reduceIte, pure_bind]
        by_cases hm : m ∈ seen
        · exact cylSum_congr_le _ _ (fun r hr => by
            rw [ite_eq_left hm, hr m (List.mem_toFinset.mpr hm)]) (fun _ _ => rfl)
            (ih (f pk (z m)) seen z)
        · exact cylSum_split_le seen z hm (fun x r hrm => by rw [ite_eq_right hm, hrm])
            (fun _ _ _ => rfl) fun x => ih (f pk x) (m :: seen) (Function.update z m x)

omit [DecidableEq Salt] in
private theorem cylSum_unqueriedForge_le (f : PK → X ≃ X) (pk : PK)
    (m : M) (sig : SaltedFdhSig Salt X) (seen : List M) (z : M → X) :
    cylSum seen.toFinset z (fun r =>
      Pr[pure (decide (m ∉ seen ∧ f pk sig.preimage = f pk (r m)))]) ≤
      cylSum seen.toFinset z (fun _ => (Fintype.card X : ℝ)⁻¹) := by
  rw [show cylSum seen.toFinset z (fun _ => (Fintype.card X : ℝ)⁻¹) =
    (Fintype.card X : ℝ)⁻¹ * cylSum seen.toFinset z (fun _ => 1) by
    simpa only [mul_one] using cylSum_const_mul seen.toFinset z (Fintype.card X : ℝ)⁻¹ (fun _ => 1)]
  by_cases hm : m ∈ seen
  · rw [show cylSum seen.toFinset z (fun r =>
        Pr[pure (decide (m ∉ seen ∧ f pk sig.preimage = f pk (r m)))]) = 0 by simp [cylSum, hm]]
    exact mul_nonneg (by positivity) (cylSum_nonneg _ _ fun _ => zero_le_one)
  · have hm' : m ∉ seen.toFinset := fun h => hm (List.mem_toFinset.mp h)
    rw [cylSum_split seen.toFinset z hm', Finset.sum_eq_single sig.preimage]
    · rw [← cylSum_insert_const seen.toFinset z hm' sig.preimage]
      exact cylSum_le _ _ fun r hr => by
        simp [hm, show r m = sig.preimage by simpa using hr m (Finset.mem_insert_self m _)]
    · exact fun x _ hne => by
        refine (cylSum_congr _ _ (g₂ := fun _ => 0) fun r hr => ?_).trans (by simp [cylSum])
        simp [show sig.preimage ≠ r m from fun h =>
          hne (by simpa [h] using (hr m (Finset.mem_insert_self m _)).symm)]
    · exact fun h => absurd (Finset.mem_univ _) h

private theorem cylSum_unqueriedLoop_le (f : PK → X ≃ X) (pk : PK) (a : Salt) (H0 : Salt × M → X)
    (B : FdhAdv PK Salt M X State) :
    ∀ (rem : ℕ) (st : Option (State × SaltedFdhSig Salt X)) (seen : List M) (z : M → X),
      cylSum seen.toFinset z (fun r =>
        Pr[saltedFdhUnqueriedLoop (fun pk => f pk) pk a H0 r B rem st seen]) ≤
        cylSum seen.toFinset z (fun _ => (Fintype.card X : ℝ)⁻¹)
  | rem, st, seen, z => by
    have hstep (r : M → X) :
        saltedFdhUnqueriedLoop (fun pk => f pk) pk a H0 r B rem st seen =
          (ProbOracleComp.runState (B ⟨pk, a, st⟩)
            (saltedFdhSeenOracle (fun pk => f pk) pk a H0 r)).run seen >>=
          fun p => match p.1 with
            | .forge m sig => pure (decide (m ∉ p.2 ∧ f pk sig.preimage = f pk (r m)))
            | .sign m st' => match rem with
              | 0 => pure false
              | rem' + 1 => saltedFdhUnqueriedLoop (fun pk => f pk) pk a H0 r B rem'
                  (some (st', ⟨a, r m⟩)) (m :: p.2) := by
      rw [saltedFdhUnqueriedLoop]
    simp_rw [hstep]
    refine cylSum_unqueriedStep_le f pk a H0 (B ⟨pk, a, st⟩) _ (fun resp seen' z' => ?_) seen z
    cases resp with
    | forge m sig => exact cylSum_unqueriedForge_le f pk m sig seen' z'
    | sign m st' =>
      dsimp only
      cases rem with
      | zero =>
        simp only [ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
          ENNReal.toReal_zero, mul_zero, ite_self, cylSum, Finset.sum_const_zero]
        exact cylSum_nonneg _ _ fun _ => by positivity
      | succ rem' =>
        dsimp only
        by_cases hm : m ∈ seen'
        · exact cylSum_congr_le _ _ (fun r hr => by rw [hr m (List.mem_toFinset.mpr hm)])
            (fun _ _ => rfl) (by
              rw [← toFinset_cons_of_mem hm]
              exact cylSum_unqueriedLoop_le f pk a H0 B rem'
                (some (st', ⟨a, z' m⟩)) (m :: seen') z')
        · exact cylSum_split_le seen' z' hm (fun x r hrm => by rw [hrm]) (fun _ _ _ => rfl)
            fun x => cylSum_unqueriedLoop_le f pk a H0 B rem' (some (st', ⟨a, x⟩)) (m :: seen')
              (Function.update z' m x)

/-- Expected probability of an unqueried forgery over uniform `r : M -> X` is at most `1 / |X|`. -/
public theorem expected_saltedFdhUnqueriedLoop_le (f : PK → X ≃ X) (pk : PK) (a : Salt)
    (H0 : Salt × M → X) (q : ℕ)
    (B : SaltedFdhChallenge PK Salt X State →
      ProbOracleComp (fun _ : Salt × M => X) (SaltedFdhQuery M Salt X State)) :
    ∑ r : M → X, (uniformOracle M X r).toReal *
        Pr[saltedFdhUnqueriedLoop (fun pk => f pk) pk a H0 r B q none []] ≤
      1 / (Fintype.card X : ℝ) := by
  have hz := cylSum_unqueriedLoop_le f pk a H0 B q none [] (fun _ => Classical.choice ‹Nonempty X›)
  simp only [List.toFinset_nil, cylSum_empty, ← Finset.sum_mul, Probability.PMF.sum_toReal,
    one_mul] at hz
  simpa [one_div] using hz

end Unqueried

/-! ### Target-Planting Coupling (Phase 2 and Phase 1) -/

section Planting

variable {PK Salt M X State : Type} [DecidableEq Salt] [DecidableEq M] [DecidableEq X]

omit [DecidableEq X] in
private theorem trackStep_eq_zero_of_mem_log {α : Type} (fwd : PK → X → X) (pk : PK) (a : Salt)
    (H0 : Salt × M → X) (r : M → X) (i : ℕ)
    (p : ProbOracleComp (fun _ : Salt × M => X) α)
    (next : α × SaltedFdhSimState M → ProbComp Bool) {mt : M}
    (hnext : ∀ v sim', sim'.planted = some mt → Pr[next (v, sim')] = 0) :
    ∀ sim : SaltedFdhSimState M, sim.planted = some mt →
      Pr[(ProbOracleComp.runState p (saltedFdhTrackOracle fwd pk a H0 r i)).run sim >>= next] =
        0 := by
  induction p using OracleComp.induction with
  | pure v =>
    intro sim hsim
    simpa [runState_pure, StateT.run_pure, pure_bind] using hnext v sim hsim
  | query_bind q cont ih =>
    intro sim hsim
    cases q with
    | inl n =>
      change Pr[(ProbOracleComp.runState (OracleComp.query (Sum.inl n) >>= cont) _).run sim >>=
        next] = 0
      rw [prob_runState_query_inl]
      simp_rw [ih _ sim hsim]
      simp
    | inr q =>
      rcases q with ⟨a', m⟩
      change Pr[(ProbOracleComp.runState (OracleComp.query (Sum.inr (a', m)) >>= cont) _).run sim
        >>= next] = 0
      rw [prob_runState_query_inr]
      dsimp only [saltedFdhTrackOracle]
      by_cases ha : a' ≠ a
      · simpa [ha, pure_bind] using ih (H0 (a', m)) sim hsim
      · simp only [ha, ↓reduceIte, hsim, pure_bind]
        refine ih (fwd pk (r m)) _ ?_
        split_ifs
        · exact hsim
        · rfl

private theorem trackLoop_eq_zero_of_mem_log (fwd : PK → X → X) (pk : PK) (a : Salt)
    (H0 : Salt × M → X) (r : M → X) (i : ℕ) (B : FdhAdv PK Salt M X State) {mt : M} :
    ∀ (rem : ℕ) (log : List M) (st : Option (State × SaltedFdhSig Salt X))
      (sim : SaltedFdhSimState M),
      mt ∈ log → sim.planted = some mt →
      Pr[saltedFdhTrackLoop fwd pk a H0 r i B rem log st sim] = 0
  | rem, log, st, sim, hlog, hpl => by
    rw [saltedFdhTrackLoop]
    refine trackStep_eq_zero_of_mem_log fwd pk a H0 r i (B ⟨pk, a, st⟩) _ (fun resp sim' hpl' => ?_)
      sim hpl
    cases resp with
    | forge m sig =>
      have hnot : ¬ (m ∉ log ∧ sig.salt = a ∧ fwd pk sig.preimage = fwd pk (r m) ∧
          sim'.planted = some m) := fun h => by
        rw [hpl'] at h
        exact h.1 ((Option.some.inj h.2.2.2).symm ▸ hlog)
      dsimp only
      rw [decide_eq_false hnot]
      simp
    | sign m st' =>
      dsimp only
      cases rem with
      | zero => simp
      | succ rem' =>
        exact trackLoop_eq_zero_of_mem_log fwd pk a H0 r i B rem' (m :: log)
          (some (st', ⟨a, r m⟩)) ⟨m :: sim'.seen, sim'.roCount, sim'.planted⟩
          (List.mem_cons_of_mem m hlog) hpl'

omit [DecidableEq X] in
private theorem trackStep_le_simStep_of_planted {α : Type}
    (f : PK → X ≃ X) (pk : PK) (a : Salt) (H0 : Salt × M → X) (r : M → X) (y : X) (i : ℕ) {mt : M}
    (p : ProbOracleComp (fun _ : Salt × M => X) α)
    (next₁ next₂ : α × SaltedFdhSimState M → ProbComp Bool)
    (hnext : ∀ v sim', sim'.planted = some mt → mt ∈ sim'.seen →
      Pr[next₁ (v, sim')] ≤ Pr[next₂ (v, sim')]) :
    ∀ sim : SaltedFdhSimState M, sim.planted = some mt → mt ∈ sim.seen →
      Pr[(ProbOracleComp.runState p
        (saltedFdhTrackOracle (fun pk => f pk) pk a H0
          (Function.update r mt ((f pk).symm y)) i)).run sim >>= next₁] ≤
      Pr[(ProbOracleComp.runState p
        (saltedFdhPlantOracle (fun pk => f pk) pk a H0 r y i)).run sim >>= next₂] := by
  induction p using OracleComp.induction with
  | pure v =>
    intro sim hpl hseen
    simpa [runState_pure, StateT.run_pure, pure_bind] using hnext v sim hpl hseen
  | query_bind q cont ih =>
    intro sim hpl hseen
    cases q with
    | inl n =>
      change Pr[(ProbOracleComp.runState (OracleComp.query (Sum.inl n) >>= cont) _).run sim >>=
        next₁] ≤
        Pr[(ProbOracleComp.runState (OracleComp.query (Sum.inl n) >>= cont) _).run sim >>= next₂]
      rw [prob_runState_query_inl, prob_runState_query_inl]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c sim hpl hseen)
        (by positivity)
    | inr q =>
      rcases q with ⟨a', m⟩
      change Pr[(ProbOracleComp.runState (OracleComp.query (Sum.inr (a', m)) >>= cont) _).run sim
        >>= next₁] ≤
        Pr[(ProbOracleComp.runState (OracleComp.query (Sum.inr (a', m)) >>= cont) _).run sim >>=
          next₂]
      rw [prob_runState_query_inr, prob_runState_query_inr]
      dsimp only [saltedFdhTrackOracle, saltedFdhPlantOracle]
      by_cases ha : a' ≠ a
      · simpa [ha, pure_bind] using ih (H0 (a', m)) sim hpl hseen
      · simp only [ha, ↓reduceIte, hpl, pure_bind]
        rw [show f pk (Function.update r mt ((f pk).symm y) m) = if m = mt then y else f pk (r m)
          by by_cases hm : m = mt <;> simp [hm]]
        refine ih _ _ ?_ (by split_ifs <;> simp [hseen])
        split_ifs
        · exact hpl
        · rfl

private theorem trackForge_le_simForge_of_planted (f : PK → X ≃ X) (pk : PK) (a : Salt)
    (r : M → X) (y : X) (log : List M) (sim : SaltedFdhSimState M) {mt : M}
    (hpl : sim.planted = some mt) (m : M) (sig : SaltedFdhSig Salt X) :
    Pr[pure (decide (m ∉ log ∧ sig.salt = a ∧
      f pk sig.preimage = f pk (Function.update r mt ((f pk).symm y) m) ∧ sim.planted = some m))] ≤
    Pr[pure (decide (f pk sig.preimage = y))] := by
  by_cases hwin : m ∉ log ∧ sig.salt = a ∧
      f pk sig.preimage = f pk (Function.update r mt ((f pk).symm y) m) ∧ sim.planted = some m
  · have hmt : mt = m := Option.some.inj (hpl.symm.trans hwin.2.2.2)
    have hfy : f pk sig.preimage = y := by simpa [hmt] using hwin.2.2.1
    rw [decide_eq_true hwin, decide_eq_true hfy]
  · rw [decide_eq_false hwin]
    simp

private theorem trackLoop_le_simLoop_of_planted (f : PK → X ≃ X) (pk : PK) (a : Salt)
    (H0 : Salt × M → X) (r : M → X) (y : X) (i : ℕ) (B : FdhAdv PK Salt M X State) {mt : M} :
    ∀ (rem : ℕ) (log : List M) (st : Option (State × SaltedFdhSig Salt X))
      (sim : SaltedFdhSimState M),
      sim.planted = some mt → mt ∈ sim.seen →
      Pr[saltedFdhTrackLoop (fun pk => f pk) pk a H0
        (Function.update r mt ((f pk).symm y)) i B rem log st sim] ≤
      Pr[saltedFdhSimLoop (fun pk => f pk) pk a H0 r y i B rem st sim]
  | rem, log, st, sim, hpl, hseen => by
    rw [saltedFdhTrackLoop, saltedFdhSimLoop]
    refine trackStep_le_simStep_of_planted f pk a H0 r y i (B ⟨pk, a, st⟩) _ _
      (fun resp sim' hpl' hseen' => ?_) sim hpl hseen
    cases resp with
    | forge m sig => exact trackForge_le_simForge_of_planted f pk a r y log sim' hpl' m sig
    | sign m st' =>
      dsimp only
      cases rem with
      | zero => simp
      | succ rem' =>
        dsimp only
        by_cases hmt : m = mt
        · subst hmt
          rw [trackLoop_eq_zero_of_mem_log _ _ _ _ _ _ _ _ _ _
            ⟨m :: sim'.seen, sim'.roCount, sim'.planted⟩ List.mem_cons_self hpl']
          exact ENNReal.toReal_nonneg
        · simp only [Function.update_of_ne hmt]
          exact trackLoop_le_simLoop_of_planted f pk a H0 r y i B rem' (m :: log)
            (some (st', ⟨a, r m⟩)) ⟨m :: sim'.seen, sim'.roCount, sim'.planted⟩
            hpl' (List.mem_cons_of_mem m hseen')

private theorem cylSum_trackStep_inl [Fintype M] [Fintype X] [Nonempty X] {α : Type}
    (f : PK → X ≃ X) (pk : PK) (a : Salt) (H0 : Salt × M → X) (i n : ℕ)
    (cont : probOracleSpec (fun _ : Salt × M => X) (Sum.inl n) →
      ProbOracleComp (fun _ : Salt × M => X) α)
    (next₁ : (M → X) → α × SaltedFdhSimState M → ProbComp Bool)
    (next₂ : (M → X) → X → α × SaltedFdhSimState M → ProbComp Bool)
    (sim : SaltedFdhSimState M) (z : M → X)
    (ih : ∀ c, cylSum sim.seen.toFinset z (fun r =>
        Pr[(ProbOracleComp.runState (cont c)
          (saltedFdhTrackOracle (fun pk => f pk) pk a H0 r i)).run sim >>= next₁ r]) ≤
      cylSum sim.seen.toFinset z (fun r => xAvg fun y =>
        Pr[(ProbOracleComp.runState (cont c)
          (saltedFdhPlantOracle (fun pk => f pk) pk a H0 r y i)).run sim >>= next₂ r y])) :
    cylSum sim.seen.toFinset z (fun r =>
      Pr[(ProbOracleComp.runState (OracleComp.query (Sum.inl n) >>= cont)
        (saltedFdhTrackOracle (fun pk => f pk) pk a H0 r i)).run sim >>= next₁ r]) ≤
    cylSum sim.seen.toFinset z (fun r => xAvg fun y =>
      Pr[(ProbOracleComp.runState (OracleComp.query (Sum.inl n) >>= cont)
        (saltedFdhPlantOracle (fun pk => f pk) pk a H0 r y i)).run sim >>= next₂ r y]) := by
  rw [cylSum_congr sim.seen.toFinset z fun r _ => prob_runState_query_inl _ n cont sim (next₁ r),
    cylSum_congr sim.seen.toFinset z fun r _ => congrArg xAvg
      (funext fun y => prob_runState_query_inl _ n cont sim (next₂ r y)),
    cylSum_const_mul, cylSum_fin_sum]
  have hrhs : cylSum sim.seen.toFinset z (fun r => xAvg fun y =>
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (n + 1),
        Pr[(ProbOracleComp.runState (cont c)
          (saltedFdhPlantOracle (fun pk => f pk) pk a H0 r y i)).run sim >>= next₂ r y]) =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (n + 1), cylSum sim.seen.toFinset z (fun r => xAvg fun y =>
        Pr[(ProbOracleComp.runState (cont c)
          (saltedFdhPlantOracle (fun pk => f pk) pk a H0 r y i)).run sim >>= next₂ r y]) := by
    rw [← cylSum_fin_sum, ← cylSum_const_mul]
    refine cylSum_congr _ _ fun r _ => ?_
    dsimp only [xAvg]
    rw [← Finset.mul_sum, Finset.sum_comm, ← Finset.mul_sum]
    ring
  rw [hrhs]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c) (by positivity)

private theorem cylSum_trackStep_plant [Fintype M] [Fintype X] [Nonempty X] {α : Type}
    (f : PK → X ≃ X) (pk : PK) (a : Salt) (H0 : Salt × M → X) (i : ℕ) (m : M)
    (cont : X → ProbOracleComp (fun _ : Salt × M => X) α)
    (next₁ : (M → X) → α × SaltedFdhSimState M → ProbComp Bool)
    (next₂ : (M → X) → X → α × SaltedFdhSimState M → ProbComp Bool)
    (sim : SaltedFdhSimState M) (z : M → X) (hm : m ∉ sim.seen)
    (hnext_some : ∀ (v : α) (sim' : SaltedFdhSimState M) (mt : M) (r : M → X) (y : X),
      sim'.planted = some mt → mt ∈ sim'.seen →
      Pr[next₁ (Function.update r mt ((f pk).symm y)) (v, sim')] ≤ Pr[next₂ r y (v, sim')]) :
    cylSum sim.seen.toFinset z (fun r => Pr[(ProbOracleComp.runState (cont (f pk (r m)))
        (saltedFdhTrackOracle (fun pk => f pk) pk a H0 r i)).run
          ⟨m :: sim.seen, i + 1, some m⟩ >>= next₁ r]) ≤
      cylSum sim.seen.toFinset z (fun r => xAvg fun y => Pr[(ProbOracleComp.runState (cont y)
        (saltedFdhPlantOracle (fun pk => f pk) pk a H0 r y i)).run
          ⟨m :: sim.seen, i + 1, some m⟩ >>= next₂ r y]) := by
  rw [cylSum_update_avg sim.seen.toFinset z (fun h => hm (List.mem_toFinset.mp h)),
    Fintype.sum_equiv (f pk) _ (fun y => cylSum sim.seen.toFinset z (fun r =>
      Pr[(ProbOracleComp.runState (cont y)
        (saltedFdhTrackOracle (fun pk => f pk) pk a H0
          (Function.update r m ((f pk).symm y)) i)).run
          ⟨m :: sim.seen, i + 1, some m⟩ >>=
        next₁ (Function.update r m ((f pk).symm y))])) (fun x => by simp)]
  dsimp only [xAvg]
  rw [cylSum_const_mul, cylSum_fin_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => cylSum_le _ _ fun r _ =>
    trackStep_le_simStep_of_planted f pk a H0 r y i (cont y)
      (next₁ (Function.update r m ((f pk).symm y))) (next₂ r y)
      (fun v sim' hpl' hseen' => hnext_some v sim' m r y hpl' hseen')
      ⟨m :: sim.seen, i + 1, some m⟩ rfl List.mem_cons_self) (by positivity)

private theorem cylSum_trackStep_le_simStep [Fintype M] [Fintype X] [Nonempty X] {α : Type}
    (f : PK → X ≃ X) (pk : PK) (a : Salt) (H0 : Salt × M → X) (i : ℕ)
    (p : ProbOracleComp (fun _ : Salt × M => X) α)
    (next₁ : (M → X) → α × SaltedFdhSimState M → ProbComp Bool)
    (next₂ : (M → X) → X → α × SaltedFdhSimState M → ProbComp Bool)
    (hnext_none : ∀ (v : α) (sim' : SaltedFdhSimState M) (z : M → X), sim'.planted = none →
      cylSum sim'.seen.toFinset z (fun r => Pr[next₁ r (v, sim')]) ≤
        cylSum sim'.seen.toFinset z (fun r => xAvg fun y => Pr[next₂ r y (v, sim')]))
    (hnext_some : ∀ (v : α) (sim' : SaltedFdhSimState M) (mt : M) (r : M → X) (y : X),
      sim'.planted = some mt → mt ∈ sim'.seen →
      Pr[next₁ (Function.update r mt ((f pk).symm y)) (v, sim')] ≤ Pr[next₂ r y (v, sim')]) :
    ∀ (sim : SaltedFdhSimState M) (z : M → X), sim.planted = none →
      cylSum sim.seen.toFinset z (fun r =>
        Pr[(ProbOracleComp.runState p
          (saltedFdhTrackOracle (fun pk => f pk) pk a H0 r i)).run sim >>= next₁ r]) ≤
      cylSum sim.seen.toFinset z (fun r => xAvg fun y =>
        Pr[(ProbOracleComp.runState p
          (saltedFdhPlantOracle (fun pk => f pk) pk a H0 r y i)).run sim >>= next₂ r y]) := by
  induction p using OracleComp.induction with
  | pure v =>
    intro sim z hpl
    simpa [runState_pure, StateT.run_pure, pure_bind] using hnext_none v sim z hpl
  | query_bind q cont ih =>
    intro sim z hpl
    cases q with
    | inl n =>
      exact cylSum_trackStep_inl f pk a H0 i n cont next₁ next₂ sim z fun c => ih c sim z hpl
    | inr q =>
      rcases q with ⟨a', m⟩
      change cylSum sim.seen.toFinset z (fun r =>
        Pr[(ProbOracleComp.runState
          (OracleComp.query (Sum.inr (a', m)) >>= cont) _).run sim >>= next₁ r]) ≤
        cylSum sim.seen.toFinset z (fun r => xAvg fun y =>
          Pr[(ProbOracleComp.runState
            (OracleComp.query (Sum.inr (a', m)) >>= cont) _).run sim >>= next₂ r y])
      rw [cylSum_congr sim.seen.toFinset z fun r _ => congrArg (Pr[·])
          (prob_runState_query_inr _ (a', m) cont sim (next₁ r)),
        cylSum_congr sim.seen.toFinset z fun r _ => congrArg xAvg
          (funext fun y => congrArg (Pr[·])
            (prob_runState_query_inr _ (a', m) cont sim (next₂ r y)))]
      dsimp only [saltedFdhTrackOracle, saltedFdhPlantOracle]
      by_cases ha : a' ≠ a
      · simpa [ha, pure_bind] using ih (H0 (a', m)) sim z hpl
      · simp only [ha, ↓reduceIte, hpl]
        by_cases hm : m ∈ sim.seen
        · simp only [hm, ↓reduceIte, pure_bind]
          exact cylSum_congr_le _ _ (fun r hr => by rw [hr m (List.mem_toFinset.mpr hm)])
            (fun r hr => by rw [hr m (List.mem_toFinset.mpr hm)]) (ih (f pk (z m)) sim z hpl)
        · by_cases hcnt : sim.roCount = i
          · simp only [hm, ↓reduceIte, hcnt, pure_bind]
            exact cylSum_trackStep_plant f pk a H0 i m cont next₁ next₂ sim z hm hnext_some
          · simp only [hm, ↓reduceIte, hcnt, pure_bind]
            exact cylSum_split_le sim.seen z hm (fun x r hrm => by rw [hrm])
              (fun x r hrm => by rw [hrm]) fun x =>
                ih (f pk x) ⟨m :: sim.seen, sim.roCount + 1, none⟩ (Function.update z m x) rfl

private theorem saltedFdhTrackLoop_unfold (fwd : PK → X → X) (pk : PK) (a : Salt)
    (H0 : Salt × M → X) (r : M → X) (i : ℕ) (B : FdhAdv PK Salt M X State)
    (rem : ℕ) (log : List M) (st : Option (State × SaltedFdhSig Salt X))
    (sim : SaltedFdhSimState M) :
    saltedFdhTrackLoop fwd pk a H0 r i B rem log st sim =
      (ProbOracleComp.runState (B ⟨pk, a, st⟩) (saltedFdhTrackOracle fwd pk a H0 r i)).run sim >>=
        fun p => match p.1 with
          | .forge m sig => pure (decide (m ∉ log ∧ sig.salt = a ∧
              fwd pk sig.preimage = fwd pk (r m) ∧ p.2.planted = some m))
          | .sign m st' => match rem with
            | 0 => pure false
            | rem' + 1 => saltedFdhTrackLoop fwd pk a H0 r i B rem' (m :: log)
                (some (st', ⟨a, r m⟩)) ⟨m :: p.2.seen, p.2.roCount, p.2.planted⟩ := by
  rw [saltedFdhTrackLoop]

private theorem saltedFdhSimLoop_unfold (fwd : PK → X → X) (pk : PK) (a : Salt)
    (H0 : Salt × M → X) (r : M → X) (y : X) (i : ℕ) (B : FdhAdv PK Salt M X State)
    (rem : ℕ) (st : Option (State × SaltedFdhSig Salt X)) (sim : SaltedFdhSimState M) :
    saltedFdhSimLoop fwd pk a H0 r y i B rem st sim =
      (ProbOracleComp.runState (B ⟨pk, a, st⟩)
        (saltedFdhPlantOracle fwd pk a H0 r y i)).run sim >>= fun p =>
        match p.1 with
        | .forge _ sig => pure (decide (fwd pk sig.preimage = y))
        | .sign m st' => match rem with
          | 0 => pure false
          | rem' + 1 => saltedFdhSimLoop fwd pk a H0 r y i B rem'
              (some (st', ⟨a, r m⟩)) ⟨m :: p.2.seen, p.2.roCount, p.2.planted⟩ := by
  rw [saltedFdhSimLoop]
  rfl

private theorem trackSign_le_simSign_of_planted (f : PK → X ≃ X) (pk : PK) (a : Salt)
    (H0 : Salt × M → X) (r : M → X) (y : X) (i : ℕ) (B : FdhAdv PK Salt M X State) {mt : M}
    (rem : ℕ) (log : List M) (sim' : SaltedFdhSimState M) (hpl' : sim'.planted = some mt)
    (hseen' : mt ∈ sim'.seen) (m : M) (st' : State) :
    Pr[match rem with
      | 0 => pure false
      | rem' + 1 => saltedFdhTrackLoop (fun pk => f pk) pk a H0
          (Function.update r mt ((f pk).symm y)) i B rem' (m :: log)
          (some (st', ⟨a, Function.update r mt ((f pk).symm y) m⟩))
          ⟨m :: sim'.seen, sim'.roCount, sim'.planted⟩] ≤
    Pr[match rem with
      | 0 => pure false
      | rem' + 1 => saltedFdhSimLoop (fun pk => f pk) pk a H0 r y i B rem'
          (some (st', ⟨a, r m⟩)) ⟨m :: sim'.seen, sim'.roCount, sim'.planted⟩] := by
  cases rem with
  | zero => simp
  | succ rem' =>
    dsimp only
    by_cases hmt : m = mt
    · subst hmt
      rw [trackLoop_eq_zero_of_mem_log _ _ _ _ _ _ _ _ _ _
        ⟨m :: sim'.seen, sim'.roCount, sim'.planted⟩ List.mem_cons_self hpl']
      exact ENNReal.toReal_nonneg
    · simp only [Function.update_of_ne hmt]
      exact trackLoop_le_simLoop_of_planted f pk a H0 r y i B rem' (m :: log)
        (some (st', ⟨a, r m⟩)) ⟨m :: sim'.seen, sim'.roCount, sim'.planted⟩
        hpl' (List.mem_cons_of_mem m hseen')

private theorem cylSum_trackLoop_le_simLoop [Fintype M] [Fintype X] [Nonempty X]
    (f : PK → X ≃ X) (pk : PK) (a : Salt) (H0 : Salt × M → X) (i : ℕ)
    (B : FdhAdv PK Salt M X State) :
    ∀ (rem : ℕ) (log : List M) (st : Option (State × SaltedFdhSig Salt X))
      (sim : SaltedFdhSimState M) (z : M → X), sim.planted = none →
      cylSum sim.seen.toFinset z (fun r =>
        Pr[saltedFdhTrackLoop (fun pk => f pk) pk a H0 r i B rem log st sim]) ≤
      cylSum sim.seen.toFinset z (fun r => xAvg fun y =>
        Pr[saltedFdhSimLoop (fun pk => f pk) pk a H0 r y i B rem st sim])
  | rem, log, st, sim, z, hpl => by
    rw [cylSum_congr sim.seen.toFinset z fun r _ => congrArg (Pr[·])
        (saltedFdhTrackLoop_unfold (fun pk => f pk) pk a H0 r i B rem log st sim),
      cylSum_congr sim.seen.toFinset z fun r _ => congrArg xAvg
        (funext fun y => congrArg (Pr[·])
          (saltedFdhSimLoop_unfold (fun pk => f pk) pk a H0 r y i B rem st sim))]
    refine cylSum_trackStep_le_simStep f pk a H0 i (B ⟨pk, a, st⟩) _ _
      (fun resp sim' z' hpl' => ?_) (fun resp sim' mt r y hpl' hseen' => ?_) sim z hpl
    · cases resp with
      | forge m sig =>
        simp only [cylSum, hpl', reduceCtorEq, and_false, decide_false, ProbComp.eval_pure,
          PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero, mul_zero, ite_self,
          Finset.sum_const_zero]
        exact Finset.sum_nonneg fun _ _ => by
          split_ifs
          · exact mul_nonneg ENNReal.toReal_nonneg
              (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg))
          · exact le_rfl
      | sign m st' =>
        cases rem with
        | zero => simp [xAvg, cylSum]
        | succ rem' =>
          dsimp only
          by_cases hm : m ∈ sim'.seen
          · exact cylSum_congr_le _ _ (fun r hr => by rw [hr m (List.mem_toFinset.mpr hm), hpl'])
              (fun r hr => by rw [hr m (List.mem_toFinset.mpr hm), hpl']) (by
                rw [← toFinset_cons_of_mem hm]
                exact cylSum_trackLoop_le_simLoop f pk a H0 i B rem' (m :: log)
                  (some (st', ⟨a, z' m⟩)) ⟨m :: sim'.seen, sim'.roCount, none⟩ z' rfl)
          · exact cylSum_split_le sim'.seen z' hm (fun x r hrm => by rw [hrm, hpl'])
              (fun x r hrm => by rw [hrm, hpl']) fun x =>
                cylSum_trackLoop_le_simLoop f pk a H0 i B rem' (m :: log) (some (st', ⟨a, x⟩))
                  ⟨m :: sim'.seen, sim'.roCount, none⟩ (Function.update z' m x) rfl
    · cases resp with
      | forge m sig => exact trackForge_le_simForge_of_planted f pk a r y log sim' hpl' m sig
      | sign m st' =>
        exact trackSign_le_simSign_of_planted f pk a H0 r y i B rem log sim' hpl' hseen' m st'

/-- Expected index-`i` tracked forgery probability over uniform `r : M -> X` is bounded by the
expected trapdoor-free Bellare-Rogaway target-inversion probability over uniform `(r, y)`. -/
public theorem expected_saltedFdhTrackLoop_le_simLoop [Fintype M] [Fintype X] [Nonempty X]
    (f : PK → X ≃ X) (pk : PK) (a : Salt) (H0 : Salt × M → X) (q i : ℕ)
    (B : SaltedFdhChallenge PK Salt X State →
      ProbOracleComp (fun _ : Salt × M => X) (SaltedFdhQuery M Salt X State)) :
    ∑ r : M → X, (uniformOracle M X r).toReal *
        Pr[saltedFdhTrackLoop (fun pk => f pk) pk a H0 r i B q [] none ⟨[], 0, none⟩] ≤
      ∑ r : M → X, (uniformOracle M X r).toReal * ((Fintype.card X : ℝ)⁻¹ * ∑ y : X,
        Pr[saltedFdhSimLoop (fun pk => f pk) pk a H0 r y i B q none ⟨[], 0, none⟩]) := by
  have hz := cylSum_trackLoop_le_simLoop f pk a H0 i B q [] none ⟨[], 0, none⟩
    (fun _ => Classical.choice ‹Nonempty X›) rfl
  simpa only [List.toFinset_nil, cylSum_empty, xAvg] using hz

end Planting

end Cslib.Crypto.AIROM.SaltedFDH
