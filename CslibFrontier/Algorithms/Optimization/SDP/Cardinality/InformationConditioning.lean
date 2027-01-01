/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Optimization.SDP.Cardinality.Lasserre
public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.MutualInformation
public import CslibFrontier.Probability.PMF.Variance
public import Cslib.Probability.StatisticalDistance
import CslibFrontier.Probability.Conditioning.Observation
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.MutualInformation.Extended
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mutual-information conditioning and BRS variance bounds for Lasserre SDP solutions

Formalizes the information-theoretic global-correlation conditioning framework of
[RaghavendraTan2012, Sections 4--5 and Appendix B, pp. 9--11, 30] and the categorical conditional-
variance inequalities of [BarakRaghavendraSteurer2011, Section 5 and Appendix C, pp. 11, 30] atop
`CslibFrontier.Algorithms.Optimization.SDP.Cardinality.Lasserre`: Pinsker covariance-to-mutual-
information bounds (`sum_abs_sub_mul_le_sqrt_two_mul_mutualInfo`,
`inv_two_mul_log_two_mul_sum_sq_le_mutualInfo` with exact `1 / (2 * ln 2)` via
`KLBridge.pinsker_bits`, `abs_pairCov_le_sqrt_two_mul_pairMutualInfo`), Lemma 5.2
(`abs_inner_boolOrthVec_le`), Lemma 4.5 (`exists_step_iterConditionExpect_globalCorrelation_le`),
Theorem 4.6 (`exists_conditionSet_alphaIndependent_max` / `_min` and explicit ceil corollaries),
and BRS11 Lemmas C.1--C.2 and 5.1--5.2 (`variance_sub_expectedCondVar`, `expectedCondVar_le_comp`,
`expectedCondVar_bool`, `two_mul_dist_pairDist_prodMarginals`,
`varCatVar_sub_expectedCondCatVar_ge`).

## References

* [P. Raghavendra, N. Tan, *Approximating CSPs with Global Cardinality Constraints Using SDP
  Hierarchies*][RaghavendraTan2012], Sections 4--5 and Appendix B (Fact B.5).
* [B. Barak, P. Raghavendra, D. Steurer, *Rounding Semidefinite Programming Hierarchies via Global
  Correlation*][BarakRaghavendraSteurer2011], Section 5 and Appendix C.

Built atop `CslibFrontier` foundations by Samuel Schlesinger (`Probability.Conditioning`,
`Probability.Conditioning.Observation`, `Probability.MutualInformation`, `Probability.Divergence`,
`Probability.PMF.{ExactCoupling, Expect, Variance}`, `Tactic.ENNRealToReal`), Edward Lockhart
(`MutualInformation.KLBridge`, `PMF.Variance`), Brandon Weeks (`Divergence`,
`MutualInformation.Extended`), Christian Reitwiessner (`PMF.ExactCoupling`), Renfei Zhou
(`PMF.Expect`), Karn Seth and Davide Paglieri (`PMF.Variance`), plus upstream
`Cslib.Probability.StatisticalDistance`.
-/

public section

open Finset Cslib.Probability Cslib.Probability.PMF Cslib.Probability.MutualInformation
open scoped RealInnerProductSpace BigOperators ENNReal
namespace Cslib.Algorithms.Optimization.SDP.Cardinality

/-! ### Iterated single-variable conditioning -/
namespace LasserreSolution
variable {V D : Type*} [DecidableEq V] {r : ℕ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
section IteratedConditioning
/-- Single-variable conditioning from `r + 1` rounds to `r` rounds (avoids `Nat.sub` casts). -/
noncomputable def conditionSucc (sol : LasserreSolution V D (r + 1) E) (i : V) (b : D)
    (hpos : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b) :
    LasserreSolution V D r E :=
  sol.conditionSet {i} (by simp; omega) (fun _ => b) (by simpa [varProb_eq_assignProb] using hpos)
theorem conditionSucc_def (sol : LasserreSolution V D (r + 1) E) (i : V) (b : D)
    (hpos : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b) :
    sol.conditionSucc i b hpos =
      sol.conditionSet {i} (by simp; omega) (fun _ => b)
        (by simpa [varProb_eq_assignProb] using hpos) := by rfl
theorem conditionSucc_satisfiesCardinality [Fintype V] [Fintype D]
    {sol : LasserreSolution V D (r + 1) E} {spec : CardinalitySpec V D}
    (hcard : sol.SatisfiesCardinality spec) (i : V) (b : D)
    (hpos : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b) :
    (sol.conditionSucc i b hpos).SatisfiesCardinality spec :=
  conditionSet_satisfiesCardinality hcard {i} (by simp; omega) (fun _ => b)
    (by simpa [varProb_eq_assignProb] using hpos)
theorem restrict_conditionSucc {r' : ℕ} (sol : LasserreSolution V D (r + 1) E) (hrr' : r' ≤ r)
    (i : V) (b : D) (hpos : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b) :
    (sol.restrict (Nat.succ_le_succ hrr')).conditionSucc i b (by rwa [restrict_varProb]) =
      (sol.conditionSucc i b hpos).restrict hrr' := by
  rw [conditionSucc_def, conditionSucc_def, sol.conditionSet_restrict hrr']
  exact sol.restrict_conditionSet (Nat.succ_le_succ hrr') {i} (by simp; omega) (fun _ => b)
    (by simpa [varProb_eq_assignProb] using hpos)
theorem sum_varProb_mul_conditionSucc_obj [Fintype D] {k : ℕ} (sol : LasserreSolution V D (r + 1) E)
    (I : WeightedGCSP V D k) (hk : k ≤ r) (i : V) :
    (∑ b : D, if h : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b then
        sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b * (sol.conditionSucc i b h).obj I hk
      else 0) = sol.obj I (hk.trans (Nat.le_succ r)) := by
  let e : D ≃ (↥({i} : Finset V) → D) :=
    ⟨fun b _ => b, fun α => α ⟨i, mem_singleton_self i⟩, fun _ => rfl,
      fun _ => funext fun ⟨_, hv⟩ => by rcases mem_singleton.mp hv with rfl; rfl⟩
  rw [← sol.sum_assignProb_mul_conditionSet_obj I {i} (by simp; omega) hk]
  exact Fintype.sum_equiv e _ _ fun _ => by
    simp only [e, varProb_eq_assignProb, conditionSucc_def]
    rfl
theorem conditionSucc_varDist (sol : LasserreSolution V D (r + 1) E) (h1 : 1 ≤ r) (i j : V) (b : D)
    (hpos : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b) :
    (sol.conditionSucc i b hpos).varDist h1 j =
      conditionalSnd (sol.pairDist (Nat.succ_le_succ h1) i j) b := by
  have hfst := sol.pairDist_map_fst (Nat.succ_le_succ h1) i j
  have hb : b ∈ ((sol.pairDist (Nat.succ_le_succ h1) i j).map Prod.fst).support := by
    rw [hfst, PMF.mem_support_iff]
    intro h0
    rw [varProb_def, h0, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  ext a
  ennreal_to_real
  rw [conditionalSnd_apply _ b hb, hfst, ENNReal.toReal_div, ← pairProb_def,
    ← varProb_def (h1 := h1), ← varProb_def (h1 := Nat.succ_le_succ (Nat.zero_le r)),
    varProb_eq_assignProb, conditionSucc_def, sol.conditionSet_assignProb,
    ← sol.varProb_eq_assignProb (Nat.succ_le_succ (Nat.zero_le r)) i b,
    ← sol.inner_varVec_eq_pairProb (Nat.succ_le_succ h1) i j b a, varVec_def, varVec_def,
    sol.inner_vec_eq]
theorem conditionSet_empty_localDist (sol : LasserreSolution V D r E)
    (hpos : 0 < sol.assignProb ∅ (by simp) isEmptyElim) (T : Finset V) (hT : T.card ≤ r) :
    (sol.conditionSet ∅ (by simp) isEmptyElim hpos).localDist T hT = sol.localDist T hT := by
  ext β
  ennreal_to_real
  rw [← assignProb_def, sol.conditionSet_assignProb, sol.assignProb_empty, div_one,
    jointAssignProb_of_agree _ ((assignAgree_iff _ _).mpr fun _ hE => absurd hE (notMem_empty _))]
  exact congrArg ENNReal.toReal (sol.localDist_eq_of_eq (empty_union T) _ hT _ β fun _ _ => by
    simp [glueAssign])
theorem exists_insert_conditionSet_of_conditionSucc (sol : LasserreSolution V D (r + 1) E)
    (i : V) (b : D) (hpos : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b)
    (S : Finset V) {r' : ℕ} (hSr : S.card + r' ≤ r) (α : ↥S → D)
    (hposS : 0 < (sol.conditionSucc i b hpos).assignProb S
      ((Nat.le_add_right S.card r').trans hSr) α) :
    ∃ (hSr' : (insert i S).card + r' ≤ r + 1) (α' : ↥(insert i S) → D)
      (hpos' : 0 < sol.assignProb (insert i S) ((Nat.le_add_right _ r').trans hSr') α'),
      ∀ (T : Finset V) (hT : T.card ≤ r'),
        ((sol.conditionSucc i b hpos).conditionSet S hSr α hposS).localDist T hT =
          (sol.conditionSet (insert i S) hSr' α' hpos').localDist T hT := by
  have hSr' : (insert i S).card + r' ≤ r + 1 :=
    (Nat.add_le_add_right (card_insert_le i S) r').trans (by omega)
  have hp_eq := sol.conditionSet_assignProb {i} (by simp; omega) (fun _ => b)
    (by simpa [varProb_eq_assignProb] using hpos) S ((Nat.le_add_right S.card r').trans hSr) α
  rw [← sol.conditionSucc_def i b hpos,
    ← sol.varProb_eq_assignProb (Nat.succ_le_succ (Nat.zero_le r)) i b] at hp_eq
  rw [hp_eq, div_pos_iff_of_pos_right hpos] at hposS
  have hag : AssignAgree (fun _ : ↥({i} : Finset V) => b) α := by
    by_contra hna
    exact lt_irrefl 0 (jointAssignProb_of_not_agree _ hna ▸ hposS)
  rw [jointAssignProb_of_agree _ hag, ← assignProb_def] at hposS
  let α' : ↥(insert i S) → D := glueAssign (fun _ : ↥({i} : Finset V) => b) α
  have hpos' : 0 < sol.assignProb (insert i S) ((Nat.le_add_right _ r').trans hSr') α' := hposS
  refine ⟨hSr', α', hpos', fun T hT => ?_⟩
  ext β
  ennreal_to_real
  rw [← assignProb_def, ← assignProb_def, conditionSet_assignProb, conditionSet_assignProb,
    conditionSucc_def, sol.conditionSet_jointAssignProb, sol.conditionSet_assignProb,
    ← sol.varProb_eq_assignProb (Nat.succ_le_succ (Nat.zero_le r)) i b]
  simp only [hag, ↓reduceIte, jointAssignProb_of_agree _ hag, div_div_div_cancel_right₀ hpos.ne',
    ← assignProb_def]
  rfl
end IteratedConditioning

/-! ### Pairwise mutual information, global correlation, and `α`-independence -/
section GlobalCorrelation
variable [Fintype D] (sol : LasserreSolution V D r E)
/-- Pairwise mutual information `I(X_i; X_j)` in bits (`2 ≤ r`)
[RaghavendraTan2012, Definition 4.1, p. 9]. -/
noncomputable def pairMutualInfo (h2 : 2 ≤ r) (i j : V) : ℝ := mutualInfo (sol.pairDist h2 i j)
theorem pairMutualInfo_def (h2 : 2 ≤ r) (i j : V) :
    sol.pairMutualInfo h2 i j = mutualInfo (sol.pairDist h2 i j) := by rfl
theorem pairMutualInfo_nonneg (h2 : 2 ≤ r) (i j : V) : 0 ≤ sol.pairMutualInfo h2 i j :=
  mutualInfo_nonneg _
scoped grind_pattern pairMutualInfo_nonneg => sol.pairMutualInfo h2 i j
theorem pairMutualInfo_le_log_card (h2 : 2 ≤ r) (i j : V) :
    sol.pairMutualInfo h2 i j ≤ Real.logb 2 (Fintype.card D) :=
  (mutualInfo_le_entropy_map_snd _).trans (entropy_le_log_card _)
theorem pairMutualInfo_symm (h2 : 2 ≤ r) (i j : V) :
    sol.pairMutualInfo h2 i j = sol.pairMutualInfo h2 j i := by
  have hmi (q : PMF (D × D)) :
      mutualInfo q = entropy (q.map Prod.fst) + entropy (q.map Prod.snd) - entropy q := by
    simpa only [show (q.map fun p : D × D => (p.1, p.2)) = q from PMF.map_id q] using
      mutualInfo_map q Prod.fst Prod.snd
  rw [pairMutualInfo_def, pairMutualInfo_def, ← sol.pairDist_swap h2 i j, hmi, hmi,
    PMF.map_comp, PMF.map_comp, entropy_map_of_injective _ Prod.swap_injective]
  change _ = entropy ((sol.pairDist h2 i j).map Prod.snd) +
      entropy ((sol.pairDist h2 i j).map Prod.fst) - _
  ring
/-- Weighted global correlation `E_{i, j ~ W}[I(X_i; X_j)]` in bits (`2 ≤ r`)
[RaghavendraTan2012, Definition 4.1, p. 9]. -/
noncomputable def globalCorrelation [Fintype V] (h2 : 2 ≤ r) (W : V → ℝ) : ℝ :=
  ∑ i : V, ∑ j : V, W i * W j * sol.pairMutualInfo h2 i j
theorem globalCorrelation_def [Fintype V] (h2 : 2 ≤ r) (W : V → ℝ) :
    sol.globalCorrelation h2 W = ∑ i : V, ∑ j : V, W i * W j * sol.pairMutualInfo h2 i j := by rfl
theorem globalCorrelation_nonneg [Fintype V] (h2 : 2 ≤ r) {W : V → ℝ} (hW : ∀ i, 0 ≤ W i) :
    0 ≤ sol.globalCorrelation h2 W :=
  sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hW i) (hW j)) (sol.pairMutualInfo_nonneg h2 i j)
@[simp, scoped grind =] theorem restrict_pairMutualInfo {r' : ℕ} (hrr' : r' ≤ r) (h2 : 2 ≤ r')
    (i j : V) :
    (sol.restrict hrr').pairMutualInfo h2 i j = sol.pairMutualInfo (h2.trans hrr') i j := by
  rw [pairMutualInfo_def, pairMutualInfo_def, restrict_pairDist]
@[simp, scoped grind =] theorem restrict_globalCorrelation [Fintype V] {r' : ℕ} (hrr' : r' ≤ r)
    (h2 : 2 ≤ r') (W : V → ℝ) :
    (sol.restrict hrr').globalCorrelation h2 W = sol.globalCorrelation (h2.trans hrr') W := by
  simp only [globalCorrelation_def, restrict_pairMutualInfo]
/-- `α`-independence of a Lasserre solution under vertex distribution `W`
[RaghavendraTan2012, Definition 4.1, p. 9]. -/
def IsAlphaIndependent [Fintype V] (h2 : 2 ≤ r) (W : V → ℝ) (α : ℝ) : Prop :=
  sol.globalCorrelation h2 W ≤ α
theorem isAlphaIndependent_iff [Fintype V] (h2 : 2 ≤ r) (W : V → ℝ) (α : ℝ) :
    sol.IsAlphaIndependent h2 W α ↔ sol.globalCorrelation h2 W ≤ α := Iff.rfl
theorem IsAlphaIndependent.mono [Fintype V] {sol : LasserreSolution V D r E} {h2 : 2 ≤ r}
    {W : V → ℝ} {α α' : ℝ} (h : sol.IsAlphaIndependent h2 W α) (hle : α ≤ α') :
    sol.IsAlphaIndependent h2 W α' := h.trans hle
end GlobalCorrelation
end LasserreSolution

/-! ### Pinsker bounds relating mutual information, covariance, and orthogonal vectors -/
section PinskerBounds
variable {α β : Type*}
/-- Statistical distance between `joint` and the product of its marginals is at most
`√(I(X; Y) / 2)`, via `KLBridge.pinsker_bits` and `Extended.extendedMutualInfo_eq_ofReal`. -/
theorem dist_prodMarginals_le_sqrt_mutualInfo [Fintype α] [Fintype β] (joint : PMF (α × β)) :
    dist joint ((joint.map Prod.fst).bind fun a => (joint.map Prod.snd).map (a, ·)) ≤
      Real.sqrt (mutualInfo joint / 2) := by
  have hmi : (extendedMutualInfo joint).toReal = mutualInfo joint := by
    rw [extendedMutualInfo_eq_ofReal, ENNReal.toReal_ofReal (mutualInfo_nonneg joint)]
  exact hmi ▸ pinsker_bits (support_subset_bind_map_prodMk joint)
/-- **Raghavendra–Tan Fact 4.3 / Fact B.5** (`L¹` form) [RaghavendraTan2012, pp. 9, 30]:
`∑ a, ∑ b, |P(a, b) - P(a) P(b)| ≤ √(2 I(X; Y))`. -/
theorem sum_abs_sub_mul_le_sqrt_two_mul_mutualInfo [Fintype α] [Fintype β] (joint : PMF (α × β)) :
    ∑ a : α, ∑ b : β,
        |(joint (a, b)).toReal -
          ((joint.map Prod.fst) a).toReal * ((joint.map Prod.snd) b).toReal| ≤
      Real.sqrt (2 * mutualInfo joint) := by
  have hp := dist_prodMarginals_le_sqrt_mutualInfo joint
  rw [show ∑ a : α, ∑ b : β, |(joint (a, b)).toReal -
        ((joint.map Prod.fst) a).toReal * ((joint.map Prod.snd) b).toReal| =
      2 * dist joint ((joint.map Prod.fst).bind fun a => (joint.map Prod.snd).map (a, ·)) by
      rw [dist_eq, Fintype.sum_prod_type, mul_div_cancel₀ _ two_ne_zero]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
        rw [bind_map_prodMk_apply, ENNReal.toReal_mul],
    show Real.sqrt (2 * mutualInfo joint) = 2 * Real.sqrt (mutualInfo joint / 2) by
      rw [show (2 : ℝ) * Real.sqrt (mutualInfo joint / 2) =
          Real.sqrt (2 ^ 2) * Real.sqrt (mutualInfo joint / 2) by rw [Real.sqrt_sq (by norm_num)],
        ← Real.sqrt_mul (by norm_num)]
      congr 1
      ring]
  linarith
/-- Pointwise Pinsker covariance bound [RaghavendraTan2012, Fact 4.3, p. 9]:
`|P(a, b) - P(a) P(b)| ≤ √(2 I(X; Y))`. -/
theorem abs_sub_mul_le_sqrt_two_mul_mutualInfo [Finite α] [Finite β] (joint : PMF (α × β))
    (a : α) (b : β) :
    |(joint (a, b)).toReal - ((joint.map Prod.fst) a).toReal * ((joint.map Prod.snd) b).toReal| ≤
      Real.sqrt (2 * mutualInfo joint) := by
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  have h1 := single_le_sum (f := fun b' : β =>
    |(joint (a, b')).toReal - ((joint.map Prod.fst) a).toReal * ((joint.map Prod.snd) b').toReal|)
    (fun _ _ => abs_nonneg _) (mem_univ b)
  have h2 := single_le_sum (f := fun a' : α => ∑ b' : β,
    |(joint (a', b')).toReal - ((joint.map Prod.fst) a').toReal * ((joint.map Prod.snd) b').toReal|)
    (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ a)
  exact (h1.trans h2).trans (sum_abs_sub_mul_le_sqrt_two_mul_mutualInfo joint)
/-- **Raghavendra–Tan Fact 4.3 / Fact B.5** (`L²` form with the exact `1 / (2 ln 2)` constant,
correcting Appendix B's dropped factor of `1/2`) [RaghavendraTan2012, pp. 9, 30]:
`(1 / (2 ln 2)) ∑_{a, b} (P(a, b) - P(a) P(b))² ≤ I(X; Y)`. -/
theorem inv_two_mul_log_two_mul_sum_sq_le_mutualInfo [Fintype α] [Fintype β] (joint : PMF (α × β)) :
    (1 / (2 * Real.log 2)) * ∑ a : α, ∑ b : β,
        ((joint (a, b)).toReal -
          ((joint.map Prod.fst) a).toReal * ((joint.map Prod.snd) b).toReal) ^ 2 ≤
      mutualInfo joint := by
  let prod := indepCoupling (joint.map Prod.fst) (joint.map Prod.snd)
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hkl : 2 * dist joint prod ^ 2 ≤ Real.log 2 * mutualInfo joint := by
    refine (two_mul_dist_sq_le_sum_mul_log_div (support_subset_bind_map_prodMk joint)).trans_eq ?_
    rw [← ENNReal.toReal_ofReal (mutualInfo_nonneg joint), ← extendedMutualInfo_eq_ofReal,
      extendedMutualInfo, indepCoupling,
      toReal_klDivBits_eq_sum (support_subset_bind_map_prodMk joint), mul_sum]
    exact sum_congr rfl fun _ _ => by rw [Real.logb, mul_div_assoc', mul_div_cancel₀ _ hlog.ne']
  have hl2 : ∑ p : α × β, ((joint p).toReal - (prod p).toReal) ^ 2 ≤
      (2 * dist joint prod) ^ 2 := by
    rw [dist_eq, mul_div_cancel₀ _ two_ne_zero]
    refine (sum_le_sum fun p _ => ?_).trans_eq (by rw [← sum_mul, sq])
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left (single_le_sum
      (f := fun q : α × β => |(joint q).toReal - (prod q).toReal|)
      (fun _ _ => abs_nonneg _) (mem_univ p)) (abs_nonneg _)
  rw [show ∑ a, ∑ b, ((joint (a, b)).toReal -
        ((joint.map Prod.fst) a).toReal * ((joint.map Prod.snd) b).toReal) ^ 2 =
        ∑ p, ((joint p).toReal - (prod p).toReal) ^ 2 by
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
        simp only [prod, indepCoupling, bind_map_prodMk_apply, ENNReal.toReal_mul],
    one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  nlinarith
end PinskerBounds
namespace LasserreSolution
variable {V D : Type*} [DecidableEq V] {r : ℕ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem abs_pairCov_le_sqrt_two_mul_pairMutualInfo [Fintype D] (sol : LasserreSolution V D r E)
    (h2 : 2 ≤ r) (i : V) (a : D) (j : V) (b : D) :
    |sol.pairCov h2 i a j b| ≤ Real.sqrt (2 * sol.pairMutualInfo h2 i j) := by
  simpa only [pairCov_def, pairProb_def, varProb_def, pairMutualInfo_def,
    sol.pairDist_map_fst h2 i j, sol.pairDist_map_snd h2 i j] using
    abs_sub_mul_le_sqrt_two_mul_mutualInfo (sol.pairDist h2 i j) a b
theorem inv_two_mul_log_two_mul_sum_pairCov_sq_le_pairMutualInfo [Fintype D]
    (sol : LasserreSolution V D r E) (h2 : 2 ≤ r) (i j : V) :
    (1 / (2 * Real.log 2)) * ∑ a : D, ∑ b : D, sol.pairCov h2 i a j b ^ 2 ≤
      sol.pairMutualInfo h2 i j := by
  simpa only [pairCov_def, pairProb_def, varProb_def, pairMutualInfo_def,
    sol.pairDist_map_fst h2 i j, sol.pairDist_map_snd h2 i j] using
    inv_two_mul_log_two_mul_sum_sq_le_mutualInfo (sol.pairDist h2 i j)
/-- **Raghavendra–Tan Lemma 5.2** [RaghavendraTan2012, p. 11]:
`|⟪w_i, w_j⟫| ≤ 4 √(2 I(X_i; X_j))`. -/
theorem abs_inner_boolOrthVec_le (sol : LasserreSolution V Bool r E) (h2 : 2 ≤ r) (i j : V) :
    |⟪sol.boolOrthVec (by omega) i, sol.boolOrthVec (by omega) j⟫| ≤
      4 * Real.sqrt (2 * sol.pairMutualInfo h2 i j) := by
  rw [sol.inner_boolOrthVec_eq h2 i j, ← sol.pairCov_def h2 i true j true, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  exact mul_le_mul_of_nonneg_left (sol.abs_pairCov_le_sqrt_two_mul_pairMutualInfo h2 i true j true)
    (by norm_num)

/-! ### Mutual-information chain-rule telescoping (Raghavendra–Tan Lemma 4.5) -/
section EntropyTelescoping
variable [Fintype V] [Fintype D]
/-- Weighted average single-variable entropy `E_{i ~ W}[H(X_i)]` in bits (`1 ≤ r`). -/
noncomputable def avgEntropy (sol : LasserreSolution V D r E) (h1 : 1 ≤ r) (W : V → ℝ) : ℝ :=
  ∑ i : V, W i * entropy (sol.varDist h1 i)
theorem avgEntropy_def (sol : LasserreSolution V D r E) (h1 : 1 ≤ r) (W : V → ℝ) :
    sol.avgEntropy h1 W = ∑ i : V, W i * entropy (sol.varDist h1 i) := by rfl
theorem avgEntropy_nonneg (sol : LasserreSolution V D r E) (h1 : 1 ≤ r) {W : V → ℝ}
    (hW : ∀ i, 0 ≤ W i) : 0 ≤ sol.avgEntropy h1 W :=
  sum_nonneg fun i _ => mul_nonneg (hW i) (entropy_nonneg _)
theorem avgEntropy_le_log_card (sol : LasserreSolution V D r E) (h1 : 1 ≤ r) {W : V → ℝ}
    (hW0 : ∀ i, 0 ≤ W i) (hW1 : ∑ i, W i = 1) :
    sol.avgEntropy h1 W ≤ Real.logb 2 (Fintype.card D) :=
  (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (entropy_le_log_card _) (hW0 i)).trans_eq
    (by rw [← sum_mul, hW1, one_mul])
/-- One-step expected value of `f` after sampling `i ~ W` and conditioning on `X_i ~ μ_i`. -/
noncomputable def stepConditionExpect (W : V → ℝ) (sol : LasserreSolution V D (r + 1) E)
    (f : LasserreSolution V D r E → ℝ) : ℝ :=
  ∑ i : V, W i * ∑ b : D,
    if h : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b then
      sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b * f (sol.conditionSucc i b h)
    else 0
theorem stepConditionExpect_def (W : V → ℝ) (sol : LasserreSolution V D (r + 1) E)
    (f : LasserreSolution V D r E → ℝ) :
    stepConditionExpect W sol f = ∑ i : V, W i * ∑ b : D,
      if h : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b then
        sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b * f (sol.conditionSucc i b h)
      else 0 := by rfl
theorem stepConditionExpect_linear (W : V → ℝ) (sol : LasserreSolution V D (r + 1) E)
    (a b : ℝ) (f g : LasserreSolution V D r E → ℝ) :
    stepConditionExpect W sol (fun s => a * f s + b * g s) =
      a * stepConditionExpect W sol f + b * stepConditionExpect W sol g := by
  simp only [stepConditionExpect, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> ring
theorem stepConditionExpect_const {W : V → ℝ} (hW1 : ∑ i, W i = 1)
    (sol : LasserreSolution V D (r + 1) E) (c : ℝ) :
    stepConditionExpect W sol (fun _ => c) = c := by
  have h1 (i : V) : (∑ b : D, if _ : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b then
      sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b * c else 0) = c := by
    rw [show _ = ∑ b : D, sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b * c from
      sum_congr rfl fun b _ => by
        split_ifs with h
        · rfl
        · rw [le_antisymm (not_lt.mp h) (sol.varProb_nonneg ..), zero_mul],
      ← sum_mul, sol.sum_varProb_eq_one, one_mul]
  simp only [stepConditionExpect, h1, ← sum_mul, hW1, one_mul]
theorem stepConditionExpect_nonneg {W : V → ℝ} (hW0 : ∀ i, 0 ≤ W i)
    (sol : LasserreSolution V D (r + 1) E) {f : LasserreSolution V D r E → ℝ}
    (hf : ∀ s, 0 ≤ f s) : 0 ≤ stepConditionExpect W sol f :=
  sum_nonneg fun i _ => mul_nonneg (hW0 i) <| sum_nonneg fun _ _ => by
    split_ifs with h
    · exact mul_nonneg h.le (hf _)
    · exact le_rfl
theorem stepConditionExpect_obj {k : ℕ} {W : V → ℝ} (hW1 : ∑ i, W i = 1)
    (sol : LasserreSolution V D (r + 1) E) (I : WeightedGCSP V D k) (hk : k ≤ r) :
    stepConditionExpect W sol (fun s => s.obj I hk) = sol.obj I (hk.trans (Nat.le_succ r)) := by
  simp only [stepConditionExpect, sol.sum_varProb_mul_conditionSucc_obj I hk, ← sum_mul, hW1,
    one_mul]
/-- One-step entropy drop equals global correlation:
`E_j[H(X_j)] - E_{i ~ W, b ~ μ_i}[E_j[H(X_j | X_i = b)]] = E_{i, j ~ W}[I(X_i; X_j)]`. -/
theorem avgEntropy_sub_stepConditionExpect {W : V → ℝ} (hW1 : ∑ i, W i = 1)
    (sol : LasserreSolution V D (r + 1) E) (h1 : 1 ≤ r) :
    sol.avgEntropy (Nat.succ_le_succ (Nat.zero_le r)) W -
        stepConditionExpect W sol (fun s => s.avgEntropy h1 W) =
      sol.globalCorrelation (Nat.succ_le_succ h1) W := by
  have hce (i j : V) : (∑ b : D, if h : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b then
      sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b *
        entropy ((sol.conditionSucc i b h).varDist h1 j) else 0) =
      conditionalEntropy (sol.pairDist (Nat.succ_le_succ h1) i j) := by
    rw [conditionalEntropy_eq_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [sol.pairDist_map_fst (Nat.succ_le_succ h1) i j, ← varProb_def]
    split_ifs with h
    · rw [sol.conditionSucc_varDist h1 i j b h]
    · rw [le_antisymm (not_lt.mp h) (sol.varProb_nonneg ..), zero_mul]
  rw [show stepConditionExpect W sol (fun s => s.avgEntropy h1 W) =
      ∑ i, ∑ j, W i * W j * conditionalEntropy (sol.pairDist (Nat.succ_le_succ h1) i j) by
      simp only [stepConditionExpect, avgEntropy]
      refine sum_congr rfl fun i _ => ?_
      simp_rw [mul_assoc, ← mul_sum]
      congr 1
      trans ∑ b : D, ∑ j : V, W j *
          (if h : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b then
            sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b *
              entropy ((sol.conditionSucc i b h).varDist h1 j) else 0)
      · refine sum_congr rfl fun _ _ => ?_
        split_ifs <;> [rw [mul_sum]; simp]
        exact sum_congr rfl fun _ _ => by ring
      · rw [sum_comm]
        exact sum_congr rfl fun j _ => by rw [← mul_sum, hce i j],
    globalCorrelation, show sol.avgEntropy (Nat.succ_le_succ (Nat.zero_le r)) W =
      ∑ i, ∑ j, W i * W j * entropy (sol.varDist (Nat.succ_le_succ (Nat.zero_le r)) j) by
      simp_rw [mul_assoc, ← mul_sum, ← sum_mul, hW1, one_mul, avgEntropy_def], ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by
      rw [← mul_sub, pairMutualInfo, mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy,
        sol.pairDist_map_snd (Nat.succ_le_succ h1) i j]
/-- `t`-step iterated conditioning expectation reducing an `(l + t)`-round solution to `l` rounds.
-/
noncomputable def iterConditionExpect (W : V → ℝ) (l : ℕ) :
    ∀ (t : ℕ), LasserreSolution V D (l + t) E → (LasserreSolution V D l E → ℝ) → ℝ
  | 0, sol, f => f sol
  | t + 1, sol, f => stepConditionExpect W sol fun s => iterConditionExpect W l t s f
@[simp, scoped grind =] theorem iterConditionExpect_zero (W : V → ℝ) (l : ℕ)
    (sol : LasserreSolution V D l E) (f : LasserreSolution V D l E → ℝ) :
    iterConditionExpect W l 0 sol f = f sol := by rfl
@[simp, scoped grind =] theorem iterConditionExpect_succ (W : V → ℝ) (l t : ℕ)
    (sol : LasserreSolution V D (l + (t + 1)) E) (f : LasserreSolution V D l E → ℝ) :
    iterConditionExpect W l (t + 1) sol f =
      stepConditionExpect W sol fun s => iterConditionExpect W l t s f := by rfl
theorem iterConditionExpect_linear (W : V → ℝ) (l : ℕ) (a b : ℝ) :
    ∀ (t : ℕ) (sol : LasserreSolution V D (l + t) E) (f g : LasserreSolution V D l E → ℝ),
      iterConditionExpect W l t sol (fun s => a * f s + b * g s) =
        a * iterConditionExpect W l t sol f + b * iterConditionExpect W l t sol g
  | 0, _, _, _ => rfl
  | t + 1, _, _, _ => by
    simp only [iterConditionExpect_succ, iterConditionExpect_linear W l a b t,
      stepConditionExpect_linear]
theorem iterConditionExpect_const {W : V → ℝ} (hW1 : ∑ i, W i = 1) (l : ℕ) :
    ∀ (t : ℕ) (sol : LasserreSolution V D (l + t) E) (c : ℝ),
      iterConditionExpect W l t sol (fun _ => c) = c
  | 0, _, _ => rfl
  | t + 1, _, _ => by
    simp only [iterConditionExpect_succ, iterConditionExpect_const hW1 l t,
      stepConditionExpect_const hW1]
theorem iterConditionExpect_nonneg {W : V → ℝ} (hW0 : ∀ i, 0 ≤ W i) (l : ℕ) :
    ∀ (t : ℕ) (sol : LasserreSolution V D (l + t) E) {f : LasserreSolution V D l E → ℝ},
      (∀ s, 0 ≤ f s) → 0 ≤ iterConditionExpect W l t sol f
  | 0, sol, _, hf => hf sol
  | t + 1, sol, _, hf =>
    stepConditionExpect_nonneg hW0 sol fun s => iterConditionExpect_nonneg hW0 l t s hf
theorem iterConditionExpect_obj {k : ℕ} {W : V → ℝ} (hW1 : ∑ i, W i = 1) (l : ℕ)
    (I : WeightedGCSP V D k) (hk : k ≤ l) :
    ∀ (t : ℕ) (sol : LasserreSolution V D (l + t) E),
      iterConditionExpect W l t sol (fun s => s.obj I hk) =
        sol.obj I (hk.trans (Nat.le_add_right l t))
  | 0, _ => rfl
  | t + 1, sol => by
    simp only [iterConditionExpect_succ, iterConditionExpect_obj hW1 l I hk t]
    exact stepConditionExpect_obj hW1 sol I (hk.trans (Nat.le_add_right l t))
/-- Telescoping sum of expected conditioned global correlation across `t : Fin k`. -/
theorem sum_iterConditionExpect_globalCorrelation {W : V → ℝ} (hW1 : ∑ i, W i = 1) (l : ℕ)
    (hl2 : 2 ≤ l) :
    ∀ (k : ℕ) (sol : LasserreSolution V D (l + k) E),
      (∑ t : Fin k, iterConditionExpect W l t.val
          (sol.restrict (Nat.add_le_add_left t.isLt.le l))
          (fun s => s.globalCorrelation hl2 W)) =
        sol.avgEntropy (by omega) W -
          iterConditionExpect W l k sol (fun s => s.avgEntropy (by omega) W)
  | 0, _ => by simp
  | k + 1, sol => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    have h0 : iterConditionExpect W l 0 (sol.restrict (Nat.add_le_add_left (Nat.zero_le _) l))
        (fun s => s.globalCorrelation hl2 W) =
        sol.globalCorrelation (hl2.trans (Nat.le_add_right l (k + 1))) W := by
      simp [restrict_globalCorrelation]
    have hstep : ∑ t : Fin k, iterConditionExpect W l (t.val + 1)
          (sol.restrict (Nat.add_le_add_left (Nat.succ_le_succ t.isLt.le) l))
          (fun s => s.globalCorrelation hl2 W) =
        stepConditionExpect W sol (fun s => 1 * s.avgEntropy (show 1 ≤ l + k by omega) W +
          (-1) * iterConditionExpect W l k s (fun s' => s'.avgEntropy (by omega) W)) := by
      simp_rw [show ∀ s : LasserreSolution V D (l + k) E,
          1 * s.avgEntropy (show 1 ≤ l + k by omega) W +
            (-1) * iterConditionExpect W l k s (fun s' => s'.avgEntropy (by omega) W) =
          ∑ t : Fin k, iterConditionExpect W l t.val
            (s.restrict (Nat.add_le_add_left t.isLt.le l))
            (fun s' => s'.globalCorrelation hl2 W) from fun s => by
          rw [sum_iterConditionExpect_globalCorrelation hW1 l hl2 k s]
          ring]
      simp only [iterConditionExpect_succ, stepConditionExpect]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum]
      congr 1
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      by_cases hpos : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le (l + k))) i b
      · rw [dite_eq_left hpos, mul_sum]
        refine sum_congr rfl fun t _ => ?_
        have hpos' : 0 < (sol.restrict (Nat.add_le_add_left (Nat.succ_le_succ t.isLt.le) l)).varProb
            (Nat.succ_le_succ (Nat.zero_le (l + t.val))) i b := by rwa [restrict_varProb]
        rw [dite_eq_left hpos', restrict_conditionSucc, restrict_varProb]
      · rw [dite_eq_right hpos]
        exact sum_eq_zero fun _ _ => by rw [dite_eq_right (by rwa [restrict_varProb])]
    rw [h0, hstep, stepConditionExpect_linear, ← iterConditionExpect_succ]
    linarith [sol.avgEntropy_sub_stepConditionExpect hW1 (show 1 ≤ l + k by omega)]
/-- **Raghavendra–Tan Lemma 4.5** [RaghavendraTan2012, p. 10]: among `t ∈ {0, …, k - 1}` (`0 < k`,
`2 ≤ l`), some step `t` has expected conditioned global correlation at most `log₂ |D| / k`. -/
theorem exists_step_iterConditionExpect_globalCorrelation_le {W : V → ℝ}
    (hW0 : ∀ i, 0 ≤ W i) (hW1 : ∑ i, W i = 1) {l k : ℕ} (hl2 : 2 ≤ l) (hk : 0 < k)
    (sol : LasserreSolution V D (l + k) E) :
    ∃ (t : Fin k), iterConditionExpect W l t.val
        (sol.restrict (Nat.add_le_add_left t.isLt.le l))
        (fun s => s.globalCorrelation hl2 W) ≤ Real.logb 2 (Fintype.card D) / k := by
  have hsum : ∑ t : Fin k, iterConditionExpect W l t.val
      (sol.restrict (Nat.add_le_add_left t.isLt.le l))
      (fun s => s.globalCorrelation hl2 W) ≤ Real.logb 2 (Fintype.card D) := by
    rw [sum_iterConditionExpect_globalCorrelation hW1 l hl2 k sol]
    linarith [iterConditionExpect_nonneg hW0 l k sol fun s => s.avgEntropy_nonneg (by omega) hW0,
      sol.avgEntropy_le_log_card (by omega) hW0 hW1]
  by_contra h
  push Not at h
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hlt := sum_lt_sum_of_nonempty (univ_nonempty (α := Fin k)) fun t _ => h t
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne')] at hlt
  linarith

/-! ### Seed-set conditioning theorem (Raghavendra–Tan Theorem 4.6) -/
private theorem exists_conditionSucc_le_stepConditionExpect {W : V → ℝ} (hW0 : ∀ i, 0 ≤ W i)
    (hW1 : ∑ i, W i = 1) (sol : LasserreSolution V D (r + 1) E)
    (f : LasserreSolution V D r E → ℝ) :
    ∃ (i : V) (b : D) (hpos : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b),
      f (sol.conditionSucc i b hpos) ≤ stepConditionExpect W sol f := by
  by_contra h
  push Not at h
  have hrow (i : V) : stepConditionExpect W sol f < ∑ b : D,
      if hp : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b then
        sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b * f (sol.conditionSucc i b hp)
      else 0 := by
    have ⟨b₀, hb₀⟩ : ∃ b, 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b :=
      by_contra fun hall => by
        push Not at hall
        linarith [sum_eq_zero (s := univ) fun b _ => le_antisymm (hall b) (sol.varProb_nonneg ..),
          sol.sum_varProb_eq_one (Nat.succ_le_succ (Nat.zero_le r)) i]
    rw [show stepConditionExpect W sol f = ∑ b, sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b *
        stepConditionExpect W sol f by rw [← sum_mul, sol.sum_varProb_eq_one, one_mul]]
    refine sum_lt_sum (fun b _ => ?_) ⟨b₀, mem_univ b₀, by
      simp only [hb₀, ↓reduceDIte]
      exact mul_lt_mul_of_pos_left (h i b₀ hb₀) hb₀⟩
    split_ifs with hp
    · exact mul_le_mul_of_nonneg_left (h i b hp).le hp.le
    · rw [le_antisymm (not_lt.mp hp) (sol.varProb_nonneg ..), zero_mul]
  have ⟨i₀, hi₀⟩ : ∃ i, 0 < W i := by_contra fun hall => by
    push Not at hall
    linarith [sum_eq_zero (s := univ) fun i _ => le_antisymm (hall i) (hW0 i)]
  exact lt_irrefl (stepConditionExpect W sol f) <|
    (by rw [← sum_mul, hW1, one_mul] : stepConditionExpect W sol f = ∑ i, W i * _).trans_lt <|
      sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hrow i).le (hW0 i))
        ⟨i₀, mem_univ i₀, mul_lt_mul_of_pos_left (hrow i₀) hi₀⟩
/-- Probabilistic method over `iterConditionExpect`: any `localDist`-invariant functional `f` is
attained at or below its `t`-step expectation by conditioning on some seed set `S` with `|S| ≤ t`.
-/
theorem exists_conditionSet_le_iterConditionExpect {W : V → ℝ} (hW0 : ∀ i, 0 ≤ W i)
    (hW1 : ∑ i, W i = 1) (l : ℕ) :
    ∀ (t : ℕ) (sol : LasserreSolution V D (l + t) E) (f : LasserreSolution V D l E → ℝ),
      (∀ s₁ s₂ : LasserreSolution V D l E,
        (∀ S hS, s₁.localDist S hS = s₂.localDist S hS) → f s₁ = f s₂) →
      ∃ (S : Finset V) (hS : S.card ≤ t) (α : ↥S → D)
        (hpos : 0 < sol.assignProb S (by omega) α),
        f (sol.conditionSet S (by omega) α hpos) ≤ iterConditionExpect W l t sol f
  | 0, sol, _, hf =>
    have h0 : (∅ : Finset V).card ≤ l + 0 := by rw [card_empty]; exact Nat.zero_le _
    have hpos : 0 < sol.assignProb ∅ h0 isEmptyElim := by rw [sol.assignProb_empty h0]; norm_num
    ⟨∅, by simp, isEmptyElim, hpos, le_of_eq (hf _ sol (sol.conditionSet_empty_localDist hpos))⟩
  | t + 1, sol, f, hf => by
    obtain ⟨i, b, hposb, hstep⟩ :=
      exists_conditionSucc_le_stepConditionExpect hW0 hW1 sol fun s => iterConditionExpect W l t s f
    obtain ⟨S, hS, α, hposS, hle⟩ :=
      exists_conditionSet_le_iterConditionExpect hW0 hW1 l t (sol.conditionSucc i b hposb) f hf
    obtain ⟨_, α', hpos', hdist⟩ :=
      sol.exists_insert_conditionSet_of_conditionSucc i b hposb S (r' := l)
        ((Nat.add_le_add_right hS l).trans (Nat.add_comm t l ▸ le_rfl)) α hposS
    exact ⟨insert i S, (card_insert_le i S).trans (Nat.succ_le_succ hS), α', hpos',
      (hf _ _ hdist) ▸ hle.trans hstep⟩
/-- General nonnegative martingale seed-set conditioning [RaghavendraTan2012, Theorem 4.6,
pp. 10--11]: any `localDist`-invariant nonnegative score `score` with initial value at most `1`
and preserved in expectation by `iterConditionExpect` admits a seed `(S, xS)` with `|S| < m`
yielding an `α`-independent `l`-round solution with `score s' ≤ score (sol.restrict _) + α`. -/
theorem exists_conditionSet_alphaIndependent_of_score {l m : ℕ} {W : V → ℝ}
    (hW0 : ∀ i, 0 ≤ W i) (hW1 : ∑ i, W i = 1) (hl2 : 2 ≤ l) (hm : 0 < m)
    {α : ℝ} (hα : 0 < α) (hm_bound : Real.logb 2 (Fintype.card D) / m ≤ α ^ 2 / (1 + α))
    (sol : LasserreSolution V D (l + m) E) (score : LasserreSolution V D l E → ℝ)
    (hinv : ∀ s₁ s₂ : LasserreSolution V D l E,
      (∀ S hS, s₁.localDist S hS = s₂.localDist S hS) → score s₁ = score s₂)
    (h0 : ∀ s, 0 ≤ score s) (h1 : score (sol.restrict (Nat.le_add_right l m)) ≤ 1)
    (hmart : ∀ (t : Fin m),
      iterConditionExpect W l t.val (sol.restrict (Nat.add_le_add_left t.isLt.le l)) score =
        score (sol.restrict (Nat.le_add_right l m))) :
    ∃ (S : Finset V) (hS : S.card < m) (xS : ↥S → D)
      (hpos : 0 < sol.assignProb S (by omega) xS),
      (sol.conditionSet S (by omega) xS hpos).IsAlphaIndependent hl2 W α ∧
      score (sol.conditionSet S (by omega) xS hpos) ≤
        score (sol.restrict (Nat.le_add_right l m)) + α := by
  obtain ⟨t, hcorr⟩ :=
    exists_step_iterConditionExpect_globalCorrelation_le hW0 hW1 hl2 hm sol
  set μ := score (sol.restrict (Nat.le_add_right l m))
  have hdpos : 0 < μ + α := by linarith [h0 (sol.restrict (Nat.le_add_right l m))]
  let f (s : LasserreSolution V D l E) : ℝ :=
    (μ + α)⁻¹ * score s + α⁻¹ * s.globalCorrelation hl2 W
  have hEf : iterConditionExpect W l t.val (sol.restrict (Nat.add_le_add_left t.isLt.le l)) f ≤
      1 := by
    rw [iterConditionExpect_linear, hmart t]
    have h1' := (mul_le_mul_of_nonneg_left (hcorr.trans hm_bound) (inv_nonneg.mpr hα.le)).trans_eq
      (by field_simp : α⁻¹ * (α ^ 2 / (1 + α)) = α / (1 + α))
    have h2' := div_le_div_of_nonneg_left hα.le hdpos
      (show μ + α ≤ 1 + α by linarith [h1])
    linarith [show (μ + α)⁻¹ * μ + α / (μ + α) = 1 by
      rw [inv_mul_eq_div, ← add_div, div_self hdpos.ne']]
  obtain ⟨S, hS, xS, hpos, hle⟩ := exists_conditionSet_le_iterConditionExpect hW0 hW1 l t.val
    (sol.restrict (Nat.add_le_add_left t.isLt.le l)) f fun s₁ s₂ hd => by
      simp only [f, hinv s₁ s₂ hd, globalCorrelation_def, pairMutualInfo_def, pairDist_def, hd]
  have hpos' : 0 < sol.assignProb S (by omega) xS := by rwa [restrict_assignProb] at hpos
  rw [sol.restrict_conditionSet (r₁ := l) (Nat.add_le_add_left t.isLt.le l) S (by omega) xS hpos']
    at hle
  let s' := sol.conditionSet S (r' := l) (by omega) xS hpos'
  have hfs' : (μ + α)⁻¹ * score s' + α⁻¹ * s'.globalCorrelation hl2 W ≤ 1 := hle.trans hEf
  have ht1 : 0 ≤ (μ + α)⁻¹ * score s' := mul_nonneg (by positivity) (h0 s')
  have ht2 : 0 ≤ α⁻¹ * s'.globalCorrelation hl2 W :=
    mul_nonneg (by positivity) (s'.globalCorrelation_nonneg hl2 hW0)
  exact ⟨S, Nat.lt_of_le_of_lt hS t.isLt, xS, hpos',
    (s'.isAlphaIndependent_iff hl2 W α).mpr <| by
      linarith [(inv_mul_le_iff₀ hα).mp (show α⁻¹ * s'.globalCorrelation hl2 W ≤ 1 by linarith)],
    by linarith [(inv_mul_le_iff₀ hdpos).mp (show (μ + α)⁻¹ * score s' ≤ 1 by linarith)]⟩
section Theorem46
variable {k l m : ℕ} {W : V → ℝ} (hW0 : ∀ i, 0 ≤ W i) (hW1 : ∑ i, W i = 1) (hl2 : 2 ≤ l)
  (hk : k ≤ l) (hm : 0 < m) (I : WeightedGCSP V D k) (hw : I.NonnegWeights)
  (hb : I.PayoffBounded 0 1) (htw : I.totalWeight ≤ 1) {α : ℝ} (hα : 0 < α)
  (hm_bound : Real.logb 2 (Fintype.card D) / m ≤ α ^ 2 / (1 + α))
include hW0 hW1 hw hb htw hα hm_bound
/-- **Raghavendra–Tan Theorem 4.6 (maximization)** [RaghavendraTan2012, pp. 10--11]. -/
theorem exists_conditionSet_alphaIndependent_max (sol : LasserreSolution V D (l + m) E) :
    ∃ (S : Finset V) (hS : S.card < m) (xS : ↥S → D) (hpos : 0 < sol.assignProb S (by omega) xS),
      (sol.conditionSet S (by omega) xS hpos).IsAlphaIndependent hl2 W α ∧
      sol.obj I (by omega) - α ≤ (sol.conditionSet S (by omega) xS hpos).obj I hk := by
  obtain ⟨S, hS, xS, hpos, hind, hsc⟩ := exists_conditionSet_alphaIndependent_of_score hW0 hW1 hl2
    hm hα hm_bound sol (fun s => 1 * (1 : ℝ) + (-1) * s.obj I hk)
    (fun _ _ hd => by simp only [obj_def, constraintDist_def, hd])
    (fun s => by linarith [s.obj_le_totalWeight_mul hk hw hb])
    (by linarith [(sol.restrict (Nat.le_add_right l m)).totalWeight_mul_le_obj hk hw hb])
    (fun t => by
      rw [iterConditionExpect_linear, iterConditionExpect_const hW1,
        iterConditionExpect_obj hW1 l I hk t.val, restrict_obj, restrict_obj])
  exact ⟨S, hS, xS, hpos, hind, by rw [restrict_obj] at hsc; linarith⟩
/-- **Raghavendra–Tan Theorem 4.6 (minimization)** [RaghavendraTan2012, pp. 10--11]. -/
theorem exists_conditionSet_alphaIndependent_min (sol : LasserreSolution V D (l + m) E) :
    ∃ (S : Finset V) (hS : S.card < m) (xS : ↥S → D) (hpos : 0 < sol.assignProb S (by omega) xS),
      (sol.conditionSet S (by omega) xS hpos).IsAlphaIndependent hl2 W α ∧
      (sol.conditionSet S (by omega) xS hpos).obj I hk ≤ sol.obj I (by omega) + α := by
  obtain ⟨S, hS, xS, hpos, hind, hsc⟩ := exists_conditionSet_alphaIndependent_of_score hW0 hW1 hl2
    hm hα hm_bound sol (fun s => s.obj I hk)
    (fun _ _ hd => by simp only [obj_def, constraintDist_def, hd])
    (fun s => by simpa using s.totalWeight_mul_le_obj hk hw hb)
    (((sol.restrict (Nat.le_add_right l m)).obj_le_totalWeight_mul hk hw hb).trans (by linarith))
    (fun t => by rw [iterConditionExpect_obj hW1 l I hk t.val, restrict_obj, restrict_obj])
  exact ⟨S, hS, xS, hpos, hind, by rwa [restrict_obj] at hsc⟩
end Theorem46
private theorem logb_div_le_of_ceil_two {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {m : ℕ} (hm : Nat.ceil (2 * Real.logb 2 (Fintype.card D) / α ^ 2) + 1 ≤ m) :
    Real.logb 2 (Fintype.card D) / m ≤ α ^ 2 / (1 + α) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hceil : 2 * Real.logb 2 (Fintype.card D) / α ^ 2 ≤ m :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hm)
  have hdiv : Real.logb 2 (Fintype.card D) / m ≤ α ^ 2 / 2 := by
    rw [div_le_iff₀ hm_pos]
    linarith [(div_le_iff₀ (sq_pos_of_pos hα0)).mp hceil]
  exact hdiv.trans (div_le_div_of_nonneg_left (sq_nonneg α) (by linarith) (by linarith))
section Theorem46Ceil
variable {k l m : ℕ} (spec : CardinalitySpec V D) (hl2 : 2 ≤ l) (hk : k ≤ l)
  (I : WeightedGCSP V D k) (hw : I.NonnegWeights) (hb : I.PayoffBounded 0 1)
  (htw : I.totalWeight ≤ 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
include hw hb htw hα0 hα1
/-- Theorem 4.6 (maximization) at `m ≥ ⌈2 log₂ |D| / α²⌉ + 1`, preserving `SatisfiesCardinality`. -/
theorem exists_conditionSet_alphaIndependent_max_of_ceil
    (hm : Nat.ceil (2 * Real.logb 2 (Fintype.card D) / α ^ 2) + 1 ≤ m)
    (sol : LasserreSolution V D (l + m) E) (hcard : sol.SatisfiesCardinality spec) :
    ∃ (S : Finset V) (hS : S.card < m) (xS : ↥S → D) (hpos : 0 < sol.assignProb S (by omega) xS),
      (sol.conditionSet S (r' := l) (by omega) xS hpos).SatisfiesCardinality spec ∧
      (sol.conditionSet S (r' := l) (by omega) xS hpos).IsAlphaIndependent hl2 spec.vertexWeight α ∧
      sol.obj I (by omega) - α ≤ (sol.conditionSet S (r' := l) (by omega) xS hpos).obj I hk := by
  obtain ⟨S, hS, xS, hpos, hind, hobj⟩ := exists_conditionSet_alphaIndependent_max
    spec.vertexWeight_nonneg spec.sum_vertexWeight hl2 hk (by omega) I hw hb htw hα0
    (logb_div_le_of_ceil_two hα0 hα1 hm) sol
  exact ⟨S, hS, xS, hpos, conditionSet_satisfiesCardinality hcard S (r' := l) _ xS hpos, hind, hobj⟩
/-- Theorem 4.6 (minimization) at `m ≥ ⌈2 log₂ |D| / α²⌉ + 1`, preserving `SatisfiesCardinality`. -/
theorem exists_conditionSet_alphaIndependent_min_of_ceil
    (hm : Nat.ceil (2 * Real.logb 2 (Fintype.card D) / α ^ 2) + 1 ≤ m)
    (sol : LasserreSolution V D (l + m) E) (hcard : sol.SatisfiesCardinality spec) :
    ∃ (S : Finset V) (hS : S.card < m) (xS : ↥S → D) (hpos : 0 < sol.assignProb S (by omega) xS),
      (sol.conditionSet S (r' := l) (by omega) xS hpos).SatisfiesCardinality spec ∧
      (sol.conditionSet S (r' := l) (by omega) xS hpos).IsAlphaIndependent hl2 spec.vertexWeight α ∧
      (sol.conditionSet S (r' := l) (by omega) xS hpos).obj I hk ≤ sol.obj I (by omega) + α := by
  obtain ⟨S, hS, xS, hpos, hind, hobj⟩ := exists_conditionSet_alphaIndependent_min
    spec.vertexWeight_nonneg spec.sum_vertexWeight hl2 hk (by omega) I hw hb htw hα0
    (logb_div_le_of_ceil_two hα0 hα1 hm) sol
  exact ⟨S, hS, xS, hpos, conditionSet_satisfiesCardinality hcard S (r' := l) _ xS hpos, hind, hobj⟩
/-- Theorem 4.6 (maximization) at `m ≥ ⌈4 log₂ |D| / α²⌉ + 1`
[RaghavendraTan2012, Theorem 4.6, p. 10]. -/
theorem exists_conditionSet_alphaIndependent_max_of_ceil_four
    (hm : Nat.ceil (4 * Real.logb 2 (Fintype.card D) / α ^ 2) + 1 ≤ m)
    (sol : LasserreSolution V D (l + m) E) (hcard : sol.SatisfiesCardinality spec) :
    ∃ (S : Finset V) (hS : S.card < m) (xS : ↥S → D) (hpos : 0 < sol.assignProb S (by omega) xS),
      (sol.conditionSet S (r' := l) (by omega) xS hpos).SatisfiesCardinality spec ∧
      (sol.conditionSet S (r' := l) (by omega) xS hpos).IsAlphaIndependent hl2 spec.vertexWeight α ∧
      sol.obj I (by omega) - α ≤ (sol.conditionSet S (r' := l) (by omega) xS hpos).obj I hk := by
  have hlog : 0 ≤ Real.logb 2 (Fintype.card D) :=
    (isEmpty_or_nonempty D).elim (fun _ => by simp [Fintype.card_eq_zero])
      fun _ => Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos (α := D))
  exact exists_conditionSet_alphaIndependent_max_of_ceil spec hl2 hk I hw hb htw hα0 hα1
    ((Nat.add_le_add_right
      (Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) (sq_nonneg α))) 1).trans hm)
    sol hcard
end Theorem46Ceil
end EntropyTelescoping
end LasserreSolution

/-! ### Conditional variance and covariance lemmas (BRS11 Lemmas C.1--C.2 and 5.1--5.2) -/
section BRSVarLemmas
variable {Ω β γ : Type*} [Fintype Ω]
theorem pmf_variance_map [Fintype β] (p : PMF Ω) (f : Ω → β) (g : β → ℝ) :
    PMF.variance (p.map f) g = PMF.variance p (g ∘ f) := by
  simp only [PMF.variance_eq_expect_sq_sub_sq, PMF.expect, sum_map_mul, Function.comp_apply]
theorem pmf_variance_ind [DecidableEq Ω] (p : PMF Ω) (a : Ω) :
    PMF.variance p (fun x => if x = a then 1 else 0) = (p a).toReal * (1 - (p a).toReal) := by
  have he : PMF.expect p (fun x => if x = a then (1 : ℝ) else 0) = (p a).toReal := by
    rw [PMF.expect, sum_eq_single a (fun _ _ hx => by simp [hx]) (by simp)]; simp
  rw [PMF.variance_eq_expect_sq_sub_sq, he,
    show PMF.expect p (fun x => (if x = a then (1 : ℝ) else 0) ^ 2) = (p a).toReal from
      he ▸ sum_congr rfl fun _ _ => by dsimp only; split_ifs <;> simp]
  ring
/-- Covariance of two real-valued random variables under a finite `PMF`. -/
noncomputable def pmfCov (p : PMF Ω) (X Y : Ω → ℝ) : ℝ :=
  PMF.expect p fun ω => (X ω - PMF.expect p X) * (Y ω - PMF.expect p Y)
theorem pmfCov_def (p : PMF Ω) (X Y : Ω → ℝ) :
    pmfCov p X Y = PMF.expect p fun ω => (X ω - PMF.expect p X) * (Y ω - PMF.expect p Y) := by rfl
theorem pmfCov_eq_expect_mul_sub (p : PMF Ω) (X Y : Ω → ℝ) :
    pmfCov p X Y = PMF.expect p (fun ω => X ω * Y ω) - PMF.expect p X * PMF.expect p Y := by
  rw [pmfCov, PMF.expect]
  simp only [show ∀ ω, (p ω).toReal * ((X ω - PMF.expect p X) * (Y ω - PMF.expect p Y)) =
      (p ω).toReal * (X ω * Y ω) - PMF.expect p Y * ((p ω).toReal * X ω) -
        PMF.expect p X * ((p ω).toReal * Y ω) + (p ω).toReal * (PMF.expect p X * PMF.expect p Y)
      from fun _ => by ring,
    sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_toReal, one_mul]
  change PMF.expect p (fun ω => X ω * Y ω) - PMF.expect p Y * PMF.expect p X -
      PMF.expect p X * PMF.expect p Y + PMF.expect p X * PMF.expect p Y = _
  ring
/-- Conditional expectation `E[X | Y = y]` under `p : PMF Ω`. -/
noncomputable def condExpect (p : PMF Ω) (Y : Ω → β) (X : Ω → ℝ) (y : β) : ℝ :=
  PMF.expect (conditionalSnd (p.map fun ω => (Y ω, ω)) y) X
theorem condExpect_def (p : PMF Ω) (Y : Ω → β) (X : Ω → ℝ) (y : β) :
    condExpect p Y X y = PMF.expect (conditionalSnd (p.map fun ω => (Y ω, ω)) y) X := by rfl
variable [Fintype β]
/-- Expected conditional variance `E_Y[Var(X | Y)]` under `p : PMF Ω`. -/
noncomputable def expectedCondVar (p : PMF Ω) (Y : Ω → β) (X : Ω → ℝ) : ℝ :=
  PMF.expect (p.map Y) fun y => PMF.variance (conditionalSnd (p.map fun ω => (Y ω, ω)) y) X
theorem expectedCondVar_def (p : PMF Ω) (Y : Ω → β) (X : Ω → ℝ) :
    expectedCondVar p Y X =
      PMF.expect (p.map Y) fun y => PMF.variance (conditionalSnd (p.map fun ω => (Y ω, ω)) y) X :=
  by rfl
theorem expect_condExpect (p : PMF Ω) (Y : Ω → β) (X : Ω → ℝ) :
    PMF.expect (p.map Y) (condExpect p Y X) = PMF.expect p X := by
  rw [PMF.expect, sum_map_mul]; exact sum_conditionalSnd_map p Y fun _ ω => X ω
/-- **BRS11 Lemma C.1 (Law of total variance)** [BarakRaghavendraSteurer2011, p. 30]:
`Var(X) - E_Y[Var(X | Y)] = Var_Y(E[X | Y])`. -/
theorem variance_sub_expectedCondVar (p : PMF Ω) (Y : Ω → β) (X : Ω → ℝ) :
    PMF.variance p X - expectedCondVar p Y X = PMF.variance (p.map Y) (condExpect p Y X) := by
  rw [show expectedCondVar p Y X = PMF.expect p (fun ω => X ω ^ 2) -
      PMF.expect (p.map Y) (fun y => condExpect p Y X y ^ 2) by
      simp only [expectedCondVar, PMF.variance_eq_expect_sq_sub_sq, PMF.expect_sub]
      exact congrArg (· - _) (expect_condExpect p Y fun ω => X ω ^ 2),
    PMF.variance_eq_expect_sq_sub_sq, PMF.variance_eq_expect_sq_sub_sq, expect_condExpect]
  ring
/-- **BRS11 Lemma C.1 (Conditioning coarsening monotonicity)**
[BarakRaghavendraSteurer2011, p. 30]: `E_Y[Var(X | Y)] ≤ E_{g(Y)}[Var(X | g(Y))]`. -/
theorem expectedCondVar_le_comp [Fintype γ] (p : PMF Ω) (Y : Ω → β) (g : β → γ) (X : Ω → ℝ) :
    expectedCondVar p Y X ≤ expectedCondVar p (g ∘ Y) X := by
  let f (y : β) := PMF.expect (conditionalSnd (p.map fun ω => (Y ω, ω)) y)
    fun ω => (X ω - condExpect p (g ∘ Y) X (g y)) ^ 2
  refine (sum_le_sum (g := fun y => ((p.map Y) y).toReal * f y) fun y _ =>
    mul_le_mul_of_nonneg_left (by
      simp only [f, PMF.expect_sub_sq, ← condExpect_def]
      linarith [sq_nonneg (condExpect p Y X y - condExpect p (g ∘ Y) X (g y))])
      ENNReal.toReal_nonneg).trans_eq ?_
  rw [sum_map_mul]
  simp only [f, PMF.expect]
  rw [sum_conditionalSnd_map p Y fun y ω => (X ω - condExpect p (g ∘ Y) X (g y)) ^ 2,
    expectedCondVar, PMF.expect, sum_map_mul]
  exact (sum_conditionalSnd_map p (g ∘ Y) fun z ω => (X ω - condExpect p (g ∘ Y) X z) ^ 2).symm
/-- **BRS11 Lemma C.2** [BarakRaghavendraSteurer2011, p. 30]: for a Boolean variable `Y`,
`E_Y[Var(X | Y)] = Var(X) - Cov(X, 1_Y)² / Var(1_Y)`. -/
theorem expectedCondVar_bool (p : PMF Ω) (Y : Ω → Bool) (X : Ω → ℝ) :
    expectedCondVar p Y X =
      PMF.variance p X -
        pmfCov p X (fun ω => if Y ω then 1 else 0) ^ 2 /
          PMF.variance p (fun ω => if Y ω then 1 else 0) := by
  let indY : Ω → ℝ := fun ω => if Y ω then 1 else 0
  set q := ((p.map Y) true).toReal
  set μ := PMF.expect p X
  set μ₁ := condExpect p Y X true
  set μ₀ := condExpect p Y X false
  have hqf : ((p.map Y) false).toReal = 1 - q := by
    linarith [Fintype.sum_bool (fun b => ((p.map Y) b).toReal) ▸ sum_toReal (p.map Y)]
  have hindE : PMF.expect p indY = q := by
    have h := sum_map_mul p Y (fun b : Bool => if b then (1 : ℝ) else 0)
    rw [Fintype.sum_bool] at h
    simpa only [indY, PMF.expect, Bool.false_eq_true, ite_true, ite_false, mul_one, mul_zero,
      add_zero] using h.symm
  have hindV : PMF.variance p indY = q * (1 - q) := by
    rw [show indY = (fun b : Bool => if b = true then (1 : ℝ) else 0) ∘ Y from rfl,
      ← pmf_variance_map, pmf_variance_ind]
  have hmean : q * μ₁ + (1 - q) * μ₀ = μ := by
    have h := expect_condExpect p Y X
    rw [PMF.expect, Fintype.sum_bool, hqf] at h
    exact h
  have hcov : pmfCov p X indY = q * (μ₁ - μ) := by
    rw [pmfCov_eq_expect_mul_sub, hindE, show PMF.expect p (fun ω => X ω * indY ω) = q * μ₁ by
      have h := sum_conditionalSnd_map p Y fun b ω => X ω * if b then (1 : ℝ) else 0
      rw [← sum_map_mul p Y (fun b => ∑ y, (conditionalSnd (p.map fun a => (Y a, a)) b y).toReal *
        (X y * if b then (1 : ℝ) else 0)), Fintype.sum_bool] at h
      simpa only [indY, PMF.expect, μ₁, condExpect, Bool.false_eq_true, ite_true, ite_false,
        mul_one, mul_zero, sum_const_zero, add_zero] using h.symm]
    ring
  change expectedCondVar p Y X = PMF.variance p X - pmfCov p X indY ^ 2 / PMF.variance p indY
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', variance_sub_expectedCondVar,
    hindV, hcov, PMF.variance, expect_condExpect, Fintype.sum_bool, hqf]
  change (q * (μ₁ - μ)) ^ 2 / (q * (1 - q)) = q * (μ₁ - μ) ^ 2 + (1 - q) * (μ₀ - μ) ^ 2
  by_cases hq0 : q = 0
  · rw [hq0] at hmean ⊢
    rw [show μ₀ = μ by linarith]
    ring
  · by_cases hq1 : q = 1
    · rw [hq1] at hmean ⊢
      rw [show μ₁ = μ by linarith]
      ring
    · have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
      rw [show μ₀ - μ = -q * (μ₁ - μ) / (1 - q) by rw [eq_div_iff h1q]; linarith]
      field_simp [hq0, h1q]
      ring
end BRSVarLemmas
namespace LasserreSolution
variable {V D : Type*} [DecidableEq V] [Fintype D] {r : ℕ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- **BRS11 Lemma 5.1** [BarakRaghavendraSteurer2011, p. 11]: twice the statistical distance between
`pairDist i j` and the product of its marginals equals `∑_{a, b} |Cov(X_{ia}, X_{jb})|`. -/
theorem two_mul_dist_pairDist_prodMarginals (sol : LasserreSolution V D r E) (h2 : 2 ≤ r)
    (i j : V) :
    2 * dist (sol.pairDist h2 i j)
        ((sol.varDist (by omega) i).bind fun a => (sol.varDist (by omega) j).map (a, ·)) =
      ∑ a : D, ∑ b : D, |sol.pairCov h2 i a j b| := by
  rw [dist_eq, Fintype.sum_prod_type, mul_div_cancel₀ _ two_ne_zero]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    rw [bind_map_prodMk_apply, ENNReal.toReal_mul, pairCov_def, pairProb_def, varProb_def,
      varProb_def]
/-- Categorical variance `∑_a Pr[X_i = a] (1 - Pr[X_i = a])` of variable `X_i`
[BarakRaghavendraSteurer2011, Section 5, p. 11]. -/
noncomputable def varCatVar (sol : LasserreSolution V D r E) (h1 : 1 ≤ r) (i : V) : ℝ :=
  ∑ a : D, sol.varProb h1 i a * (1 - sol.varProb h1 i a)
theorem varCatVar_def (sol : LasserreSolution V D r E) (h1 : 1 ≤ r) (i : V) :
    sol.varCatVar h1 i = ∑ a : D, sol.varProb h1 i a * (1 - sol.varProb h1 i a) := by rfl
/-- Expected conditional categorical variance `E_{X_j}[Var(X_i | X_j)]`
[BarakRaghavendraSteurer2011, Lemma 5.2, p. 11]. -/
noncomputable def expectedCondCatVar (sol : LasserreSolution V D r E) (h2 : 2 ≤ r) (i j : V) : ℝ :=
  ∑ b : D, sol.varProb (by omega) j b *
    ∑ a : D, (conditionalSnd (sol.pairDist h2 j i) b a).toReal *
      (1 - (conditionalSnd (sol.pairDist h2 j i) b a).toReal)
theorem expectedCondCatVar_def (sol : LasserreSolution V D r E) (h2 : 2 ≤ r) (i j : V) :
    sol.expectedCondCatVar h2 i j = ∑ b : D, sol.varProb (by omega) j b *
      ∑ a : D, (conditionalSnd (sol.pairDist h2 j i) b a).toReal *
        (1 - (conditionalSnd (sol.pairDist h2 j i) b a).toReal) := by rfl
theorem pmfCov_pairDist_ind [DecidableEq D] (sol : LasserreSolution V D r E) (h2 : 2 ≤ r)
    (i : V) (a : D) (j : V) (b : D) :
    pmfCov (sol.pairDist h2 j i) (fun q => if q.2 = a then 1 else 0)
        (fun q => if q.1 = b then 1 else 0) = sol.pairCov h2 i a j b := by
  rw [pmfCov_eq_expect_mul_sub, pairCov_def, sol.pairProb_symm h2 i j a b]
  have hmarg (proj : D × D → D) (c : D) :
      PMF.expect (sol.pairDist h2 j i) (fun q => if proj q = c then (1 : ℝ) else 0) =
        ((sol.pairDist h2 j i).map proj c).toReal := by
    rw [PMF.expect, ← sum_map_mul (sol.pairDist h2 j i) proj
        (fun x => if x = c then (1 : ℝ) else 0),
      sum_eq_single c (fun _ _ hx => by simp [hx]) (by simp)]
    simp
  rw [hmarg Prod.snd a, hmarg Prod.fst b, sol.pairDist_map_snd, sol.pairDist_map_fst,
    ← varProb_def, ← varProb_def, show PMF.expect (sol.pairDist h2 j i)
      (fun q => (if q.2 = a then (1 : ℝ) else 0) * if q.1 = b then 1 else 0) =
      sol.pairProb h2 j i b a by
    rw [PMF.expect, sum_eq_single (b, a) (fun q _ hq => by
        by_cases h1 : q.1 = b
        · by_cases h2 : q.2 = a
          · exact absurd (Prod.ext h1 h2) hq
          · simp [h1, h2]
        · simp [h1]) (by simp)]
    simp [pairProb_def]]
/-- **BRS11 Lemma 5.2** [BarakRaghavendraSteurer2011, p. 11]:
`Var(X_i) - E_{X_j}[Var(X_i | X_j)] ≥ (1 / |D|) ∑_{a, b} Cov(X_{ia}, X_{jb})² / Var(X_{jb})`. -/
theorem varCatVar_sub_expectedCondCatVar_ge
    (sol : LasserreSolution V D r E) (h2 : 2 ≤ r) (i j : V) :
    (1 / (Fintype.card D : ℝ)) * ∑ a : D, ∑ b : D,
        sol.pairCov h2 i a j b ^ 2 /
          (sol.varProb (by omega) j b * (1 - sol.varProb (by omega) j b)) ≤
      sol.varCatVar (by omega) i - sol.expectedCondCatVar h2 i j := by
  classical
  let p := sol.pairDist h2 j i
  have : Nonempty D := ⟨(sol.varDist (by omega) i).support_nonempty.choose⟩
  have hcard : (0 : ℝ) < Fintype.card D := Nat.cast_pos.mpr Fintype.card_pos
  have hterm (a : D) :
      (1 / (Fintype.card D : ℝ)) * ∑ b : D, sol.pairCov h2 i a j b ^ 2 /
          (sol.varProb (by omega) j b * (1 - sol.varProb (by omega) j b)) ≤
        sol.varProb (by omega) i a * (1 - sol.varProb (by omega) i a) -
          ∑ b : D, sol.varProb (by omega) j b *
            ((conditionalSnd p b a).toReal * (1 - (conditionalSnd p b a).toReal)) := by
    let Xa : D × D → ℝ := fun q => if q.2 = a then 1 else 0
    have hVxa : PMF.variance p Xa =
        sol.varProb (by omega) i a * (1 - sol.varProb (by omega) i a) := by
      rw [show Xa = (fun x => if x = a then (1 : ℝ) else 0) ∘ Prod.snd from rfl,
        ← pmf_variance_map, sol.pairDist_map_snd h2 j i, pmf_variance_ind, ← varProb_def]
    have hEcv : expectedCondVar p Prod.fst Xa = ∑ b : D, sol.varProb (by omega) j b *
        ((conditionalSnd p b a).toReal * (1 - (conditionalSnd p b a).toReal)) := by
      rw [expectedCondVar, PMF.expect, sol.pairDist_map_fst h2 j i]
      refine sum_congr rfl fun b _ => congrArg₂ (· * ·) (varProb_def ..).symm ?_
      have hc : (conditionalSnd (p.map fun q => (q.1, q)) b).map Prod.snd = conditionalSnd p b := by
        simpa only [show (p.map fun q : D × D => (q.1, q.2)) = p from PMF.map_id p] using
          map_conditionalSnd_eq p Prod.fst Prod.snd b
      rw [show Xa = (fun x => if x = a then (1 : ℝ) else 0) ∘ Prod.snd from rfl,
        ← pmf_variance_map, hc, pmf_variance_ind]
    have hpt (b : D) : sol.pairCov h2 i a j b ^ 2 /
        (sol.varProb (by omega) j b * (1 - sol.varProb (by omega) j b)) ≤
        PMF.variance p Xa - expectedCondVar p Prod.fst Xa := by
      have hle := expectedCondVar_le_comp p Prod.fst (fun y => decide (y = b)) Xa
      rw [expectedCondVar_bool, show (fun q : D × D => if ((fun y => decide (y = b)) ∘ Prod.fst) q
          then (1 : ℝ) else 0) = (fun x => if x = b then (1 : ℝ) else 0) ∘ Prod.fst from
          funext fun _ => by simp,
        ← pmf_variance_map, sol.pairDist_map_fst h2 j i, pmf_variance_ind, ← varProb_def,
        show ((fun x => if x = b then (1 : ℝ) else 0) ∘ Prod.fst) =
          fun q => if q.1 = b then 1 else 0 from rfl, sol.pmfCov_pairDist_ind h2 i a j b] at hle
      linarith
    rw [← hVxa, ← hEcv, one_div_mul_eq_div, div_le_iff₀ hcard]
    exact (sum_le_sum fun b _ => hpt b).trans_eq (by
      rw [sum_const, card_univ, nsmul_eq_mul]
      ring)
  rw [mul_sum]
  refine (sum_le_sum fun a _ => hterm a).trans_eq ?_
  rw [sum_sub_distrib, varCatVar_def, expectedCondCatVar_def]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => (mul_sum ..).symm
end LasserreSolution

/-! ### Inline boundary and non-vacuity witness -/
private example :
    let spec := CardinalitySpec.bisection (V := Fin 2)
    let sol := LasserreSolution.ofIntegral (E := ℝ) 3 (u := (1 : ℝ)) (by simp)
      (fun i : Fin 2 => decide (i = 0))
    sol.IsAlphaIndependent (by omega) spec.vertexWeight 0 ∧
      |⟪sol.boolOrthVec (by omega) 0, sol.boolOrthVec (by omega) 1⟫| ≤
        4 * Real.sqrt (2 * sol.pairMutualInfo (by omega) 0 1) := by
  refine ⟨?_, LasserreSolution.abs_inner_boolOrthVec_le _ (by omega) 0 1⟩
  rw [LasserreSolution.isAlphaIndependent_iff, LasserreSolution.globalCorrelation_def]
  have hmi (i j : Fin 2) : (LasserreSolution.ofIntegral (E := ℝ) 3 (u := (1 : ℝ)) (by simp)
      (fun k : Fin 2 => decide (k = 0))).pairMutualInfo (by omega) i j = 0 := by
    simp [LasserreSolution.pairMutualInfo_def, mutualInfo_eq_zero_iff,
      LasserreSolution.pairDist_def, LasserreSolution.ofIntegral_localDist, PMF.map]
  simp [hmi]
end Cslib.Algorithms.Optimization.SDP.Cardinality
