/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Optimization.SDP.Cardinality.InformationConditioning
public import CslibFrontier.Algorithms.Optimization.SDP.Cardinality.LocalToGlobalSpectral
public import CslibFrontier.Probability.Product
import CslibFrontier.Foundations.Algebra.BigOperators.OneSubProd
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Probability.PMF.Chebyshev
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product.Estimator
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Propagation rounding for low threshold-rank 2-CSPs and global-cardinality CSPs

Formalizes the covariance tensor embedding, variance-drop bound, Propagation Sampling
(`Algorithm 5.5`), low threshold-rank 2-CSP rounding theorem, and `CardinalityGCSP` rounding of
[BarakRaghavendraSteurer2011, Theorem 1.1 (p. 2), Section 5 (pp. 11--15), Lemma 8.1 (p. 20)]:
**Lemma 5.3** (`exists_covTensorVectors`), **Lemma 5.4** (`sq_max_zero_edgeL1Dist_sq_div_sub_le`,
`avgExpectedCondCatVar_le_avgVarCatVar_sub`), **Algorithm 5.5 & Theorem 5.6**
(`indepMarginalPMF`, `seedPropagationPMF`, `iterSeedPropagationPMF`, `propagationSamplingPMF`,
`edge_dist_propagationSamplingPMF_le`), **Theorem 5.7 & Theorem 1.1**
(`abs_expected_eval_sub_obj_le`, `expected_eval_propagationSamplingPMF_ge`,
`exists_eval_ge_obj_sub`, `WeightedGCSP.lasserreOpt_le_integralOpt_add`), and **Lemma 8.1 &
`q`-ary `CardinalityGCSP` rounding** (`dist_localDist_seedPropagationPMF_le`,
`expected_labelWeight_indepMarginalPMF`, `variance_labelWeight_indepMarginalPMF`,
`prob_not_isEpsBalanced_indepMarginalPMF_le`, `exists_epsBalanced_eval_ge_of_indepMarginalPMF`).

Scope and deviations relative to [BarakRaghavendraSteurer2011] (`arXiv:1104.4680v1`):
- `propagationSamplingPMF` is a `noncomputable` `PMF`, formalizing the distributional and
  integrality-gap core from a caller-supplied Lasserre solution; SDP solving and polynomial-time
  sampling/rounding runtime remain open (matching `InformationConditioning.lean`).
- Theorems 5.7 and 1.1 restrict to regular 2-CSPs (`WeightedGCSP.IsRegular2CSP`) rather than
  general non-regular 2-CSPs.
- The `ε⁴ / (4 * |D|⁴ * thresholdRank)` variance drop in Lemma 5.4 and `4 * |D|⁴ * thresholdRank /
  ε⁴` round bound in Theorems 5.6, 5.7, and 1.1 reflect the corrected quadratic Lemma 4.1 factor
  from `LocalToGlobalSpectral.lean` (rather than the paper's dropped-square rate).
- `WeightedGCSP.lasserreOpt` maximizes over local-moment `LasserreSolution` (relaxing the full
  Lasserre moment hierarchy and thereby strengthening the upper bound in
  `WeightedGCSP.lasserreOpt_le_integralOpt_add`).

## References

* [B. Barak, P. Raghavendra, D. Steurer, *Rounding Semidefinite Programming Hierarchies via Global
  Correlation*][BarakRaghavendraSteurer2011], Theorem 1.1, Section 5, and Section 8.1 Lemma 8.1.

Built atop `CslibFrontier` foundations by Samuel Schlesinger (`BasicCSP`, `Lasserre`,
`InformationConditioning`, `Spectral`, `Probability.Conditioning`, `Probability.Product`,
`Probability.Product.Estimator`, `Probability.StatisticalDistance`,
`Probability.StatisticalDistance.Event`, `Probability.PMF.{Chebyshev, Expect, ToReal}`,
`Tactic.ENNRealToReal`), Abdulrahman Diaa (`Spectral`, `Probability.Product.Estimator`,
`Probability.StatisticalDistance.Event`), Brandon Weeks (`Probability.Product.Estimator`),
Christian Reitwiessner (`Probability.Conditioning`, `Probability.StatisticalDistance`,
`Probability.StatisticalDistance.Event`, `Probability.Product.Estimator`,
`Probability.PMF.Expect`), Matthew Doty (`Foundations.Algebra.BigOperators.OneSubProd`,
`Probability.StatisticalDistance`), Richard Dodson (`Foundations.Algebra.BigOperators.OneSubProd`),
Karn Seth (`Probability.Product`), Phillipp Schoppmann (`Probability.Product`,
`Probability.PMF.Expect`), Renfei Zhou (`Probability.PMF.Expect`), and Vincent Liew
(`Probability.PMF.Expect`), together with upstream `Cslib.Probability.PMF` and
`Cslib.Probability.StatisticalDistance`.
-/

public section

open Finset Cslib.Probability Cslib.Probability.PMF
open scoped RealInnerProductSpace BigOperators ENNReal

namespace Cslib.Algorithms.Optimization.SDP.Cardinality
namespace LasserreSolution
variable {V D : Type*} [DecidableEq V] {r : ℕ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Shared internal helpers -/
private theorem pairCov_symm (sol : LasserreSolution V D r E) (h2 : 2 ≤ r)
    (i : V) (a : D) (j : V) (b : D) : sol.pairCov h2 i a j b = sol.pairCov h2 j b i a := by
  rw [pairCov_def, pairCov_def, sol.pairProb_symm h2 i j a b, mul_comm]
private theorem sq_sum_mul_le_sum_mul_sq {ι : Type*} (s : Finset ι) {w x : ι → ℝ}
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, w i * x i) ^ 2 ≤ ∑ i ∈ s, w i * x i ^ 2 := by
  simpa only [hw1, one_mul] using Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (f := w) (g := fun i => w i * x i ^ 2) (r := fun i => w i * x i)
    hw0 (fun i hi => mul_nonneg (hw0 i hi) (sq_nonneg _)) fun _ _ => le_of_eq (by ring)
private theorem lasserre_ext {s₁ s₂ : LasserreSolution V D r E}
    (hu : s₁.unitVec = s₂.unitVec) (hl : ∀ S hS, s₁.localDist S hS = s₂.localDist S hS)
    (hv : ∀ S hS, s₁.vec S hS = s₂.vec S hS) : s₁ = s₂ := by
  cases s₁
  cases s₂
  simpa only [LasserreSolution.mk.injEq] using
    ⟨hu, funext fun S => funext fun hS => hl S hS, funext fun S => funext fun hS => hv S hS⟩
private theorem restrict_self (sol : LasserreSolution V D r E) :
    sol.restrict (le_refl r) = sol :=
  lasserre_ext (sol.restrict_unitVec _) (fun _ _ => sol.restrict_localDist ..)
    (fun _ _ => funext fun _ => sol.restrict_vec ..)
private theorem restrict_restrict {r₁ r₂ : ℕ} (h12 : r₁ ≤ r₂) (h2r : r₂ ≤ r)
    (sol : LasserreSolution V D r E) :
    (sol.restrict h2r).restrict h12 = sol.restrict (h12.trans h2r) :=
  lasserre_ext (by simp) (fun _ _ => by simp) (fun _ _ => funext fun _ => by simp)
private theorem stepConditionExpect_restrict [Fintype V] [Fintype D] {r' : ℕ} (W : V → ℝ)
    (sol : LasserreSolution V D (r + 1) E) (hrr' : r' ≤ r)
    (f : LasserreSolution V D r' E → ℝ) :
    stepConditionExpect W (sol.restrict (Nat.succ_le_succ hrr')) f =
      stepConditionExpect W sol fun s => f (s.restrict hrr') := by
  simp only [stepConditionExpect_def]
  refine sum_congr rfl fun i _ => congrArg _ <| sum_congr rfl fun b _ => ?_
  by_cases h : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b
  · rw [dite_eq_left h, dite_eq_left (by rwa [restrict_varProb]), restrict_conditionSucc,
      restrict_varProb]
  · rw [dite_eq_right h, dite_eq_right (by rwa [restrict_varProb])]

/-! ### BRS11 Lemma 5.3: covariance tensor vectors -/
section CovTensor
private theorem varCatVar_le_one [Fintype D] (sol : LasserreSolution V D r E) (h1 : 1 ≤ r)
    (i : V) : sol.varCatVar h1 i ≤ 1 := by
  rw [varCatVar_def]
  exact (sum_le_sum fun a _ => by
    nlinarith [sol.varProb_nonneg h1 i a, sol.varProb_le_one h1 i a]).trans_eq
    (sol.sum_varProb_eq_one h1 i)
private theorem sum_sqrt_mul_le_card {ι : Type*} [Fintype ι] {f g : ι → ℝ}
    (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) (hf1 : ∑ a, f a ≤ 1) (hg1 : ∑ b, g b ≤ 1) :
    ∑ p : ι × ι, Real.sqrt (f p.1 * g p.2) ≤ (Fintype.card ι : ℝ) := by
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (ι × ι)) (fun _ => (1 : ℝ)) fun p =>
    Real.sqrt (f p.1 * g p.2)
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, mul_one,
    Nat.cast_mul, Real.sq_sqrt (mul_nonneg (hf0 _) (hg0 _)), Fintype.sum_prod_type,
    ← sum_mul_sum] at hcs
  rw [Fintype.sum_prod_type]
  nlinarith [mul_le_mul hf1 hg1 (sum_nonneg fun _ _ => hg0 _) zero_le_one,
    Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
private theorem inner_selfTensor {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ⟪WithLp.toLp 2 fun pq : ι × ι => x pq.1 * x pq.2,
     WithLp.toLp 2 fun pq : ι × ι => y pq.1 * y pq.2⟫ = ⟪x, y⟫ ^ 2 := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, sq, PiLp.inner_apply, sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    simp only [RCLike.inner_apply, conj_trivial]
    ring
/-- **BRS11 Lemma 5.3** [BarakRaghavendraSteurer2011, p. 12]: unit-ball covariance tensor vectors
sandwiching `(1 / |D|²) (∑ |Cov|)² ≤ ⟪v_i, v_j⟫` and normalized conditional variance terms. -/
theorem exists_covTensorVectors [Fintype V] [Fintype D] (sol : LasserreSolution V D r E)
    (h2 : 2 ≤ r) : ∃ v : V → EuclideanSpace ℝ ((V × D) × (V × D)), (∀ i : V, ‖v i‖ ≤ 1) ∧
      ∀ i j : V,
        (1 / (Fintype.card D : ℝ) ^ 2) * (∑ a : D, ∑ b : D, |sol.pairCov h2 i a j b|) ^ 2 ≤
          ⟪v i, v j⟫ ∧
        ⟪v i, v j⟫ ≤ (1 / (Fintype.card D : ℝ)) * ∑ a : D, ∑ b : D, (1 / 2 : ℝ) *
          (1 / (sol.varProb (by omega) i a * (1 - sol.varProb (by omega) i a)) +
            1 / (sol.varProb (by omega) j b * (1 - sol.varProb (by omega) j b))) *
          sol.pairCov h2 i a j b ^ 2 := by
  obtain hV | hV := isEmpty_or_nonempty V
  · exact ⟨fun i => (hV.false i).elim, fun i => (hV.false i).elim, fun i => (hV.false i).elim⟩
  · have h1 : 1 ≤ r := by omega
    have : Nonempty D := ⟨(sol.varDist h1 (Classical.arbitrary V)).support_nonempty.choose⟩
    have hDpos : (0 : ℝ) < Fintype.card D := Nat.cast_pos.mpr Fintype.card_pos
    obtain ⟨u, hu⟩ := (sol.covMatrix_posSemidef h2).exists_gram_vectors (Equiv.refl (V × D))
    let s (k : V) (a : D) : ℝ := sol.varProb h1 k a * (1 - sol.varProb h1 k a)
    have hs_nn (k : V) (a : D) : 0 ≤ s k a :=
      mul_nonneg (sol.varProb_nonneg h1 k a) (sub_nonneg.mpr (sol.varProb_le_one h1 k a))
    have hnorm (k : V) (c : D) : ‖u (k, c)‖ ^ 2 = s k c := by
      rw [← real_inner_self_eq_norm_sq, hu, covMatrix_apply, pairCov_def,
        ← sol.inner_varVec_eq_pairProb h2, varVec_def, sol.inner_vec_self,
        ← sol.varProb_eq_assignProb h1 k c]
      ring
    have hcov (i j : V) (a b : D) : sol.pairCov h2 i a j b ^ 2 ≤ s i a * s j b := by
      simpa only [sq_abs, mul_pow, hnorm, hu, covMatrix_apply] using
        pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (u (i, a)) (u (j, b))) 2
    have hvc (k : V) : ∑ a : D, s k a ≤ 1 := sol.varCatVar_def h1 k ▸ sol.varCatVar_le_one h1 k
    let w (i : V) : EuclideanSpace ℝ ((V × D) × (V × D)) := (Real.sqrt (Fintype.card D : ℝ))⁻¹ •
      ∑ a : D, (Real.sqrt (s i a))⁻¹ • WithLp.toLp 2 fun pq => u (i, a) pq.1 * u (i, a) pq.2
    have hinner (i j : V) : ⟪w i, w j⟫ = (Fintype.card D : ℝ)⁻¹ *
        ∑ a : D, ∑ b : D, sol.pairCov h2 i a j b ^ 2 / Real.sqrt (s i a * s j b) := by
      dsimp only [w]
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hDpos.le, sum_inner]
      refine congrArg _ (sum_congr rfl fun a _ => (inner_sum ..).trans <|
        sum_congr rfl fun b _ => ?_)
      rw [real_inner_smul_left, real_inner_smul_right, inner_selfTensor, hu, covMatrix_apply,
        ← mul_assoc, ← mul_inv, ← Real.sqrt_mul (hs_nn i a), inv_mul_eq_div]
    refine ⟨w, fun i => ?_, fun i j => ⟨?_, ?_⟩⟩
    · suffices ‖w i‖ ^ 2 ≤ 1 by nlinarith [norm_nonneg (w i)]
      rw [← real_inner_self_eq_norm_sq, hinner i i, inv_mul_le_iff₀ hDpos, mul_one]
      refine (sum_le_sum fun a _ => sum_le_sum fun b _ => div_le_of_le_mul₀ (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _) ((hcov i i a b).trans_eq
          (Real.mul_self_sqrt (mul_nonneg (hs_nn i a) (hs_nn i b))).symm)).trans
        ((Fintype.sum_prod_type _).symm.trans_le
          (sum_sqrt_mul_le_card (hs_nn i) (hs_nn i) (hvc i) (hvc i)))
    · have hcs := (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (D × D))
        (f := fun p => Real.sqrt (s i p.1 * s j p.2))
        (g := fun p => sol.pairCov h2 i p.1 j p.2 ^ 2 / Real.sqrt (s i p.1 * s j p.2))
        (r := fun p => |sol.pairCov h2 i p.1 j p.2|) (fun _ _ => Real.sqrt_nonneg _)
        (fun _ _ => by positivity) fun p _ => by
          by_cases h0 : s i p.1 * s j p.2 = 0
          · simpa only [sq_abs, h0, Real.sqrt_zero, zero_mul] using (hcov i j p.1 p.2).trans_eq h0
          · rw [sq_abs, mul_div_cancel₀ _ (Real.sqrt_pos.mpr (lt_of_le_of_ne
              (mul_nonneg (hs_nn i p.1) (hs_nn j p.2)) (Ne.symm h0))).ne']).trans
        (mul_le_mul_of_nonneg_right (sum_sqrt_mul_le_card (hs_nn i) (hs_nn j) (hvc i) (hvc j))
          (sum_nonneg fun _ _ => by positivity))
      simp_rw [Fintype.sum_prod_type] at hcs
      rw [hinner i j, one_div_mul_eq_div, div_le_iff₀ (sq_pos_of_pos hDpos)]
      exact hcs.trans_eq (by field_simp [hDpos.ne'])
    · rw [hinner i j, one_div]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => sum_le_sum fun b _ => ?_)
        (by positivity)
      rw [div_eq_mul_inv, mul_comm (sol.pairCov h2 i a j b ^ 2), Real.sqrt_mul (hs_nn i a), mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      nlinarith [sq_nonneg ((Real.sqrt (s i a))⁻¹ - (Real.sqrt (s j b))⁻¹),
        (inv_pow _ 2).trans (by rw [Real.sq_sqrt (hs_nn i a), ← one_div]),
        (inv_pow _ 2).trans (by rw [Real.sq_sqrt (hs_nn j b), ← one_div])]
end CovTensor

/-! ### BRS11 Lemma 5.4: local statistical distance implies expected variance drop -/
section LocalVarianceDrop
variable [Fintype D] (sol : LasserreSolution V D r E)
/-- Pairwise `L¹` statistical distance `‖μ_{ij} - μ_i × μ_j‖₁ = 2 * dist(μ_{ij}, μ_i × μ_j)`. -/
noncomputable def pairL1Dist (h2 : 2 ≤ r) (i j : V) : ℝ :=
  2 * dist (sol.pairDist h2 i j)
    ((sol.varDist (by omega) i).bind fun a => (sol.varDist (by omega) j).map (a, ·))
theorem pairL1Dist_def (h2 : 2 ≤ r) (i j : V) :
    sol.pairL1Dist h2 i j = 2 * dist (sol.pairDist h2 i j)
      ((sol.varDist (by omega) i).bind fun a => (sol.varDist (by omega) j).map (a, ·)) := by rfl
theorem pairL1Dist_eq_sum_abs_pairCov (h2 : 2 ≤ r) (i j : V) :
    sol.pairL1Dist h2 i j = ∑ a : D, ∑ b : D, |sol.pairCov h2 i a j b| :=
  sol.two_mul_dist_pairDist_prodMarginals h2 i j
theorem pairL1Dist_nonneg (h2 : 2 ≤ r) (i j : V) : 0 ≤ sol.pairL1Dist h2 i j :=
  mul_nonneg zero_le_two dist_nonneg
scoped grind_pattern pairL1Dist_nonneg => sol.pairL1Dist h2 i j
@[simp, scoped grind =] theorem restrict_pairL1Dist {r' : ℕ} (hrr' : r' ≤ r) (h2 : 2 ≤ r')
    (i j : V) : (sol.restrict hrr').pairL1Dist h2 i j = sol.pairL1Dist (h2.trans hrr') i j := by
  simp only [pairL1Dist_def, restrict_pairDist, varDist_def, restrict_localDist]
variable [Fintype V]
/-- Graph-weighted average pairwise `L¹` statistical distance across edges of `A`. -/
noncomputable def edgeL1Dist (A : Matrix V V ℝ) (h2 : 2 ≤ r) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∑ j : V, A i j * sol.pairL1Dist h2 i j
theorem edgeL1Dist_def (A : Matrix V V ℝ) (h2 : 2 ≤ r) :
    sol.edgeL1Dist A h2 =
      (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∑ j : V, A i j * sol.pairL1Dist h2 i j := by rfl
theorem edgeL1Dist_nonneg {A : Matrix V V ℝ} (hA0 : ∀ i j : V, 0 ≤ A i j) (h2 : 2 ≤ r) :
    0 ≤ sol.edgeL1Dist A h2 :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (hA0 i j) (sol.pairL1Dist_nonneg h2 i j))
@[simp, scoped grind =] theorem restrict_edgeL1Dist (A : Matrix V V ℝ) {r' : ℕ} (hrr' : r' ≤ r)
    (h2 : 2 ≤ r') : (sol.restrict hrr').edgeL1Dist A h2 = sol.edgeL1Dist A (h2.trans hrr') := by
  simp only [edgeL1Dist_def, restrict_pairL1Dist]
/-- Uniform average single-variable categorical variance `E_{i ∈ V}[Var(X_i)]`. -/
noncomputable def avgVarCatVar (h1 : 1 ≤ r) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ i : V, sol.varCatVar h1 i
theorem avgVarCatVar_def (h1 : 1 ≤ r) :
    sol.avgVarCatVar h1 = (Fintype.card V : ℝ)⁻¹ * ∑ i : V, sol.varCatVar h1 i := by rfl
theorem avgVarCatVar_nonneg (h1 : 1 ≤ r) : 0 ≤ sol.avgVarCatVar h1 :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) <| sum_nonneg fun i _ => by
    rw [varCatVar_def]
    exact sum_nonneg fun a _ =>
      mul_nonneg (sol.varProb_nonneg h1 i a) (sub_nonneg.mpr (sol.varProb_le_one h1 i a))
scoped grind_pattern avgVarCatVar_nonneg => sol.avgVarCatVar h1
theorem avgVarCatVar_le_one (h1 : 1 ≤ r) : sol.avgVarCatVar h1 ≤ 1 := by
  by_cases hV : Fintype.card V = 0
  · simp [avgVarCatVar, hV]
  · rw [avgVarCatVar, inv_mul_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)), mul_one]
    exact (sum_le_sum fun i _ => sol.varCatVar_le_one h1 i).trans_eq (by simp)
scoped grind_pattern avgVarCatVar_le_one => sol.avgVarCatVar h1
@[simp, scoped grind =] theorem restrict_avgVarCatVar {r' : ℕ} (hrr' : r' ≤ r) (h1 : 1 ≤ r') :
    (sol.restrict hrr').avgVarCatVar h1 = sol.avgVarCatVar (h1.trans hrr') := by
  simp only [avgVarCatVar_def, varCatVar_def, restrict_varProb]
/-- Uniform average expected conditional categorical variance
`E_{i, j ∈ V}[E_{X_j}[Var(X_i | X_j)]]`. -/
noncomputable def avgExpectedCondCatVar (h2 : 2 ≤ r) : ℝ :=
  ((Fintype.card V : ℝ) ^ 2)⁻¹ * ∑ i : V, ∑ j : V, sol.expectedCondCatVar h2 i j
theorem avgExpectedCondCatVar_def (h2 : 2 ≤ r) :
    sol.avgExpectedCondCatVar h2 =
      ((Fintype.card V : ℝ) ^ 2)⁻¹ * ∑ i : V, ∑ j : V, sol.expectedCondCatVar h2 i j := by rfl
theorem avgExpectedCondCatVar_nonneg (h2 : 2 ≤ r) : 0 ≤ sol.avgExpectedCondCatVar h2 :=
  mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) <| sum_nonneg fun i _ => sum_nonneg fun j _ => by
    rw [expectedCondCatVar_def]
    exact sum_nonneg fun b _ => mul_nonneg (sol.varProb_nonneg ..) <| sum_nonneg fun a _ =>
      mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (toReal_apply_le_one _ _))
scoped grind_pattern avgExpectedCondCatVar_nonneg => sol.avgExpectedCondCatVar h2
private theorem avgVarCatVar_sub_avgExpectedCondCatVar (h2 : 2 ≤ r) (hV : Fintype.card V ≠ 0) :
    sol.avgVarCatVar (by omega) - sol.avgExpectedCondCatVar h2 =
      ((Fintype.card V : ℝ) ^ 2)⁻¹ * ∑ i : V, ∑ j : V,
        (sol.varCatVar (by omega) i - sol.expectedCondCatVar h2 i j) := by
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)
  rw [avgVarCatVar, avgExpectedCondCatVar]
  simp_rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  field_simp [hVpos.ne']
/-- Conditioning on a random vertex never increases average categorical variance. -/
theorem avgExpectedCondCatVar_le_avgVarCatVar (h2 : 2 ≤ r) :
    sol.avgExpectedCondCatVar h2 ≤ sol.avgVarCatVar (by omega) := by
  by_cases hV : Fintype.card V = 0
  · simp [avgVarCatVar, avgExpectedCondCatVar, hV]
  · linarith [show 0 ≤ sol.avgVarCatVar (by omega) - sol.avgExpectedCondCatVar h2 by
      rw [sol.avgVarCatVar_sub_avgExpectedCondCatVar h2 hV]
      exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) <| sum_nonneg fun i _ => sum_nonneg fun j _ =>
        (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
          div_nonneg (sq_nonneg _) (mul_nonneg (sol.varProb_nonneg ..)
            (sub_nonneg.mpr (sol.varProb_le_one ..))))).trans
          (sol.varCatVar_sub_expectedCondCatVar_ge h2 i j)]
/-- One-step uniform conditioning expectation of `avgVarCatVar` equals `avgExpectedCondCatVar`. -/
theorem stepConditionExpect_avgVarCatVar (sol : LasserreSolution V D (r + 1) E) (h1 : 1 ≤ r) :
    stepConditionExpect (fun _ : V => (Fintype.card V : ℝ)⁻¹) sol (fun s => s.avgVarCatVar h1) =
      sol.avgExpectedCondCatVar (Nat.succ_le_succ h1) := by
  rw [stepConditionExpect_def, avgExpectedCondCatVar_def]
  have hinner (j : V) : (∑ b : D, if h : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) j b
        then sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) j b *
          (sol.conditionSucc j b h).avgVarCatVar h1 else 0) =
      (Fintype.card V : ℝ)⁻¹ * ∑ i : V, sol.expectedCondCatVar (Nat.succ_le_succ h1) i j := by
    simp_rw [avgVarCatVar_def, expectedCondCatVar_def, varCatVar_def, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    by_cases hpos : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) j b
    · rw [dite_eq_left hpos]
      refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
      rw [(sol.conditionSucc j b hpos).varProb_def h1 i a, sol.conditionSucc_varDist h1 j i b hpos]
      ring
    · rw [dite_eq_right hpos, le_antisymm (not_lt.mp hpos) (sol.varProb_nonneg ..)]
      simp
  simp_rw [hinner, ← mul_sum, ← mul_assoc, ← mul_inv, ← sq]
  exact congrArg _ sum_comm
/-- Master division-free **BRS11 Lemma 5.4** inequality [BarakRaghavendraSteurer2011, p. 13]. -/
theorem sq_max_zero_edgeL1Dist_sq_div_sub_le {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (hA0 : ∀ i j : V, 0 ≤ A i j) (hA1 : ∀ i : V, ∑ j : V, A i j = 1)
    (h2 : 2 ≤ r) {τ : ℝ} (hτ0 : 0 ≤ τ) :
    max 0 (sol.edgeL1Dist A h2 ^ 2 / (Fintype.card D : ℝ) ^ 2 - τ) ^ 2 ≤
      (1 - τ) ^ 2 * (thresholdRank hA τ : ℝ) *
        (sol.avgVarCatVar (by omega) - sol.avgExpectedCondCatVar h2) := by
  by_cases hV : Fintype.card V = 0
  · simp [edgeL1Dist, avgVarCatVar, avgExpectedCondCatVar, hV, max_eq_left (neg_nonpos.mpr hτ0)]
  · have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)
    have : Nonempty V := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hV)
    have : Nonempty D := ⟨(sol.varDist (by omega) (Classical.arbitrary V)).support_nonempty.choose⟩
    set D2 : ℝ := (Fintype.card D : ℝ) ^ 2
    have hD2 : 0 < D2 := sq_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos)
    obtain ⟨w, hball, hsand⟩ := sol.exists_covTensorVectors h2
    have hedge : sol.edgeL1Dist A h2 ^ 2 / D2 ≤ edgeCorr A w := by
      have hsq : sol.edgeL1Dist A h2 ^ 2 ≤
          (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∑ j : V, A i j * sol.pairL1Dist h2 i j ^ 2 := by
        simpa only [edgeL1Dist_def, Fintype.sum_prod_type, mul_assoc, ← mul_sum] using
          sq_sum_mul_le_sum_mul_sq (univ : Finset (V × V))
            (w := fun p => (Fintype.card V : ℝ)⁻¹ * A p.1 p.2)
            (x := fun p => sol.pairL1Dist h2 p.1 p.2)
            (fun p _ => mul_nonneg (inv_nonneg.mpr hVpos.le) (hA0 p.1 p.2))
            (by simp [Fintype.sum_prod_type, ← mul_sum, hA1, hVpos.ne'])
      rw [edgeCorr_def, div_le_iff₀ hD2, mul_assoc]
      refine hsq.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hVpos.le))
      simp_rw [sum_mul, mul_assoc]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hA0 i j)
      have hlo := (hsand i j).1
      rwa [← sol.pairL1Dist_eq_sum_abs_pairCov, one_div_mul_eq_div, div_le_iff₀ hD2] at hlo
    have hglob : globalSqCorr w ≤ sol.avgVarCatVar (by omega) - sol.avgExpectedCondCatVar h2 := by
      let v (k : V) (a : D) : ℝ := sol.varProb (by omega) k a * (1 - sol.varProb (by omega) k a)
      have hsq_le : globalSqCorr w ≤ ((Fintype.card V : ℝ) ^ 2)⁻¹ * ∑ i : V, ∑ j : V, ⟪w i, w j⟫ :=
        (globalSqCorr_le_globalAbsCorr hball).trans <| (globalAbsCorr_def w).trans_le <|
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_le_sum fun j _ =>
            (abs_of_nonneg ((mul_nonneg (by positivity) (sq_nonneg _)).trans (hsand i j).1)).le)
            (inv_nonneg.mpr (sq_nonneg _))
      have hswap : ∑ i : V, ∑ j : V, ∑ a : D, ∑ b : D, sol.pairCov h2 i a j b ^ 2 / v i a =
          ∑ i : V, ∑ j : V, ∑ a : D, ∑ b : D, sol.pairCov h2 i a j b ^ 2 / v j b :=
        sum_comm.trans <| sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
          sum_comm.trans <| sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
            congrArg (· ^ 2 / _) (sol.pairCov_symm h2 ..)
      rw [sol.avgVarCatVar_sub_avgExpectedCondCatVar h2 hV]
      refine hsq_le.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg _)))
      have hsym : ∑ i : V, ∑ j : V, ⟪w i, w j⟫ ≤ (1 / (Fintype.card D : ℝ)) *
          ∑ i : V, ∑ j : V, ∑ a : D, ∑ b : D, sol.pairCov h2 i a j b ^ 2 / v j b := by
        refine (sum_le_sum fun i _ => sum_le_sum fun j _ => (hsand i j).2).trans_eq ?_
        simp_rw [← mul_sum]
        congr 1
        change ∑ i : V, ∑ j : V, ∑ a : D, ∑ b : D,
            (1 / 2 : ℝ) * (1 / v i a + 1 / v j b) * sol.pairCov h2 i a j b ^ 2 = _
        simp_rw [show ∀ i j a b, (1 / 2 : ℝ) * (1 / v i a + 1 / v j b) *
              sol.pairCov h2 i a j b ^ 2 =
            (1 / 2 : ℝ) * (sol.pairCov h2 i a j b ^ 2 / v i a) +
              (1 / 2 : ℝ) * (sol.pairCov h2 i a j b ^ 2 / v j b) from
            fun _ _ _ _ => by ring, sum_add_distrib, ← mul_sum, hswap]
        ring
      rw [mul_sum] at hsym
      exact hsym.trans (sum_le_sum fun i _ =>
        (mul_sum (s := univ) _ (a := 1 / (Fintype.card D : ℝ))).trans_le <|
          sum_le_sum fun j _ => sol.varCatVar_sub_expectedCondCatVar_ge h2 i j)
    exact (pow_le_pow_left₀ (le_max_left _ _)
      (max_le_max_left 0 (by nlinarith [avgNormSq_le_one_of_norm_le_one hball])) 2).trans
      ((sq_max_zero_edgeCorr_sub_le hA (fun i => (le_abs_self _).trans <|
        abs_eigenvalues_le_of_rowAbsSum_le hA
          (fun r => by simpa only [abs_of_nonneg (hA0 r _)] using (hA1 r).le) i) w τ).trans
        (mul_le_mul_of_nonneg_left hglob (by positivity)))
private theorem edgeL1Dist_sq_div_le_one {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (hA0 : ∀ i j : V, 0 ≤ A i j) (hA1 : ∀ i : V, ∑ j : V, A i j = 1) (h2 : 2 ≤ r) :
    sol.edgeL1Dist A h2 ^ 2 / (Fintype.card D : ℝ) ^ 2 ≤ 1 := by
  have h1 := sol.sq_max_zero_edgeL1Dist_sq_div_sub_le hA hA0 hA1 h2 (τ := 1) zero_le_one
  simp only [sub_self, zero_pow two_ne_zero, zero_mul] at h1
  linarith [sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _)),
    le_max_right 0 (sol.edgeL1Dist A h2 ^ 2 / (Fintype.card D : ℝ) ^ 2 - 1)]
/-- **BRS11 Lemma 5.4** (corrected explicit sharp form) [BarakRaghavendraSteurer2011, p. 13]:
conditioning a local-moment `LasserreSolution` on a random vertex drops average categorical
variance by at least `ε⁴ / (4 * |D|⁴ * thresholdRank hA (ε² / (2 * |D|²)))` (reflecting the
corrected quadratic Lemma 4.1 factor from `LocalToGlobalSpectral.lean` rather than the paper's
dropped-square rate). -/
theorem avgExpectedCondCatVar_le_avgVarCatVar_sub {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (hA0 : ∀ i j : V, 0 ≤ A i j) (hA1 : ∀ i : V, ∑ j : V, A i j = 1) (h2 : 2 ≤ r) :
    let ε := sol.edgeL1Dist A h2
    sol.avgExpectedCondCatVar h2 ≤ sol.avgVarCatVar (by omega) -
      ε ^ 4 / (4 * (Fintype.card D : ℝ) ^ 4 *
        (thresholdRank hA (ε ^ 2 / (2 * (Fintype.card D : ℝ) ^ 2)) : ℝ)) := by
  dsimp only
  set ε := sol.edgeL1Dist A h2
  by_cases hε : ε = 0
  · simp only [hε, zero_pow (by decide : 4 ≠ 0), zero_div, sub_zero]
    exact sol.avgExpectedCondCatVar_le_avgVarCatVar h2
  · have hεpos : 0 < ε := lt_of_le_of_ne (sol.edgeL1Dist_nonneg hA0 h2) (Ne.symm hε)
    have hVne : Fintype.card V ≠ 0 := fun h0 => hε (by simp [ε, edgeL1Dist, h0])
    have : Nonempty V := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hVne)
    have : Nonempty D := ⟨(sol.varDist (by omega) (Classical.arbitrary V)).support_nonempty.choose⟩
    have hDpos : (0 : ℝ) < Fintype.card D := Nat.cast_pos.mpr Fintype.card_pos
    set τ := ε ^ 2 / (2 * (Fintype.card D : ℝ) ^ 2)
    have hτpos : 0 < τ := by positivity
    have hτ1 : τ ≤ 1 := by
      have := sol.edgeL1Dist_sq_div_le_one hA hA0 hA1 h2
      have : 2 * τ = ε ^ 2 / (Fintype.card D : ℝ) ^ 2 := by
        dsimp only [τ]
        ring
      linarith
    have hbound : τ ^ 2 ≤ (thresholdRank hA τ : ℝ) *
        (sol.avgVarCatVar (by omega) - sol.avgExpectedCondCatVar h2) := by
      have hm := sol.sq_max_zero_edgeL1Dist_sq_div_sub_le hA hA0 hA1 h2 hτpos.le
      rw [show ε ^ 2 / (Fintype.card D : ℝ) ^ 2 - τ = τ by dsimp only [τ]; ring,
        max_eq_right hτpos.le] at hm
      nlinarith [show (1 - τ) ^ 2 ≤ 1 by nlinarith,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) (thresholdRank hA τ))
          (sub_nonneg.mpr (sol.avgExpectedCondCatVar_le_avgVarCatVar h2))]
    have hrpos : (0 : ℝ) < thresholdRank hA τ :=
      lt_of_le_of_ne (Nat.cast_nonneg _) fun h0 => by
        rw [← h0, zero_mul] at hbound
        nlinarith
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    calc ε ^ 4 = 4 * (Fintype.card D : ℝ) ^ 4 * τ ^ 2 := by
          dsimp only [τ]
          field_simp [hDpos.ne']
          ring
      _ ≤ 4 * (Fintype.card D : ℝ) ^ 4 * ((thresholdRank hA τ : ℝ) *
            (sol.avgVarCatVar (by omega) - sol.avgExpectedCondCatVar h2)) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = _ := by ring
end LocalVarianceDrop

/-! ### BRS11 Algorithm 5.5 (Propagation Sampling) and Theorem 5.6 -/
section PropagationSampling
section IndepAndSeed
variable (sol : LasserreSolution V D r E)
/-- Martingale PMF identity: `sol.localDist T` is the `localDist S`-mixture of the conditioned
local distributions `(sol.conditionSet S hSr α h).localDist T`. -/
theorem localDist_eq_bind_conditionSet (S : Finset V) {r' : ℕ} (hSr : S.card + r' ≤ r)
    (T : Finset V) (hT : T.card ≤ r') :
    sol.localDist T (hT.trans ((Nat.le_add_left r' S.card).trans hSr)) =
      (sol.localDist S ((Nat.le_add_right S.card r').trans hSr)).bind fun α =>
        if h : 0 < sol.assignProb S ((Nat.le_add_right S.card r').trans hSr) α then
          (sol.conditionSet S hSr α h).localDist T hT
        else sol.localDist T (hT.trans ((Nat.le_add_left r' S.card).trans hSr)) := by
  have hS : S.card ≤ r := (Nat.le_add_right S.card r').trans hSr
  have hT' : T.card ≤ r := hT.trans ((Nat.le_add_left r' S.card).trans hSr)
  have hST : (S ∪ T).card ≤ r :=
    (card_union_le S T).trans ((Nat.add_le_add_left hT S.card).trans hSr)
  let joint := (sol.localDist (S ∪ T) hST).map fun γ =>
    (restrictAssign subset_union_left γ, restrictAssign subset_union_right γ)
  have hfst : joint.map Prod.fst = sol.localDist S hS := by
    rw [PMF.map_comp]
    exact sol.localDist_consistent hS hST subset_union_left
  have hsnd : joint.map Prod.snd = sol.localDist T hT' := by
    rw [PMF.map_comp]
    exact sol.localDist_consistent hT' hST subset_union_right
  have hbind : sol.localDist T hT' = (sol.localDist S hS).bind (conditionalSnd joint) := by
    have h := congrArg (PMF.map Prod.snd) (bind_conditionalSnd joint)
    simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def,
      show (fun x : ↥T → D => x) = id from rfl, PMF.map_id, hfst, hsnd] using h.symm
  rw [hbind]
  ext β
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun α => ?_
  by_cases h : 0 < sol.assignProb S hS α
  · rw [dite_eq_left h]
    congr 1
    ennreal_to_real
    have ha : α ∈ (joint.map Prod.fst).support := by
      rw [hfst, PMF.mem_support_iff]
      intro h0
      linarith [show sol.assignProb S hS α = 0 by simp [assignProb_def, h0]]
    rw [conditionalSnd_apply joint α ha β, hfst, ENNReal.toReal_div,
      ← jointAssignProb_eq_map_apply, ← assignProb_def, ← assignProb_def,
      sol.conditionSet_assignProb]
  · have h0 : sol.localDist S hS α = 0 := by
      ennreal_to_real
      rw [← assignProb_def]
      exact le_antisymm (not_lt.mp h) (sol.assignProb_nonneg S hS α)
    simp [h0]
variable [Fintype D] [Fintype V]
/-- Independent marginal rounding distribution `∏_{i ∈ V} μ_i` on `V → D`. -/
noncomputable def indepMarginalPMF (h1 : 1 ≤ r) : PMF (V → D) := PMF.pi fun i => sol.varDist h1 i
theorem indepMarginalPMF_def (h1 : 1 ≤ r) :
    sol.indepMarginalPMF h1 = PMF.pi fun i => sol.varDist h1 i := by rfl
@[simp] theorem indepMarginalPMF_map_eval (h1 : 1 ≤ r) (i : V) :
    (sol.indepMarginalPMF h1).map (fun x => x i) = sol.varDist h1 i := PMF.pi_map_eval _ i
/-- For distinct vertices `i ≠ j`, the pair marginal of `indepMarginalPMF` is the independent
product of `sol.varDist i` and `sol.varDist j`. -/
theorem indepMarginalPMF_map_pair_of_ne (h1 : 1 ≤ r) {i j : V} (hij : i ≠ j) :
    (sol.indepMarginalPMF h1).map (fun x => (x i, x j)) =
      (sol.varDist h1 i).bind fun a => (sol.varDist h1 j).map (a, ·) := by
  classical
  ext ⟨a, b⟩
  ennreal_to_real
  let f : V → D → ℝ := fun k c =>
    if k = i then (if c = a then 1 else 0) else if k = j then (if c = b then 1 else 0) else 1
  rw [map_apply_toReal, bind_map_prodMk_apply, ENNReal.toReal_mul,
    show ∑ x : V → D, (if (a, b) = (x i, x j) then (sol.indepMarginalPMF h1 x).toReal else 0) =
      ∑ x : V → D, (PMF.pi (fun k => sol.varDist h1 k) x).toReal * (f i (x i) * f j (x j)) from
      sum_congr rfl fun x _ => by
        simp only [indepMarginalPMF, f, ↓reduceIte, hij.symm, Prod.mk.injEq]
        by_cases hi : x i = a <;> by_cases hj : x j = b <;> simp [hi, hj, Ne.symm],
    sum_pi_mul_pair _ f hij]
  simp only [f, ↓reduceIte, hij.symm]
  rw [sum_eq_single a (fun _ _ hc => by simp [hc]) (by simp),
    sum_eq_single b (fun _ _ hc => by simp [hc]) (by simp)]
  simp
/-- Unconditional edge `L¹` distance bound for `indepMarginalPMF` (handles `i ≠ j` and `i = j`). -/
theorem two_mul_dist_pairDist_indepMarginalPMF_le (h2 : 2 ≤ r) (i j : V) :
    2 * dist (sol.pairDist h2 i j) ((sol.indepMarginalPMF (by omega)).map fun x => (x i, x j)) ≤
      sol.pairL1Dist h2 i j := by
  by_cases hij : i = j
  · subst hij
    have h1 : sol.pairDist h2 i i = (sol.varDist (by omega) i).map fun a => (a, a) := by
      rw [pairDist_def, ← sol.map_eval_localDist_eq_varDist (card_le_two.trans h2)
        (by simp : i ∈ ({i, i} : Finset V)), PMF.map_comp]
      rfl
    have h2' : (sol.indepMarginalPMF (by omega)).map (fun x => (x i, x i)) =
        (sol.varDist (by omega) i).map fun a => (a, a) := by
      rw [← sol.indepMarginalPMF_map_eval (by omega) i, PMF.map_comp]
      rfl
    rw [h1, h2', dist_self, mul_zero]
    exact sol.pairL1Dist_nonneg h2 i i
  · rw [sol.indepMarginalPMF_map_pair_of_ne (by omega) hij, pairL1Dist_def]
/-- Fixed-seed propagation rounding `μ|_S` [BarakRaghavendraSteurer2011, Section 8.1, p. 19]. -/
noncomputable def seedPropagationPMF (S : Finset V) (hS1 : S.card + 1 ≤ r) : PMF (V → D) :=
  (sol.localDist S (Nat.le_of_succ_le hS1)).bind fun xS =>
    if h : 0 < sol.assignProb S (Nat.le_of_succ_le hS1) xS then
      (sol.conditionSet S hS1 xS h).indepMarginalPMF le_rfl
    else sol.indepMarginalPMF (Nat.one_le_iff_ne_zero.mpr (by omega))
theorem seedPropagationPMF_def (S : Finset V) (hS1 : S.card + 1 ≤ r) :
    sol.seedPropagationPMF S hS1 = (sol.localDist S (Nat.le_of_succ_le hS1)).bind fun xS =>
      if h : 0 < sol.assignProb S (Nat.le_of_succ_le hS1) xS then
        (sol.conditionSet S hS1 xS h).indepMarginalPMF le_rfl
      else sol.indepMarginalPMF (Nat.one_le_iff_ne_zero.mpr (by omega)) := by rfl
end IndepAndSeed
variable [Fintype D] [Fintype V]
/-- Sequential `m`-seed propagation rounding (BRS11 Algorithm 5.5 steps 2--4). -/
noncomputable def iterSeedPropagationPMF [Nonempty V] :
    ∀ (m : ℕ), LasserreSolution V D (1 + m) E → PMF (V → D)
  | 0, sol => sol.indepMarginalPMF le_rfl
  | m + 1, sol => (PMF.uniformOfFintype V).bind fun v =>
      (sol.varDist (Nat.succ_le_succ (Nat.zero_le _)) v).bind fun b =>
        if h : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le _)) v b then
          iterSeedPropagationPMF m (sol.conditionSucc v b h)
        else sol.indepMarginalPMF (Nat.succ_le_succ (Nat.zero_le _))
@[simp] theorem iterSeedPropagationPMF_zero [Nonempty V] (sol : LasserreSolution V D 1 E) :
    iterSeedPropagationPMF 0 sol = sol.indepMarginalPMF le_rfl := by rfl
@[simp] theorem iterSeedPropagationPMF_succ [Nonempty V] (m : ℕ)
    (sol : LasserreSolution V D (1 + (m + 1)) E) :
    iterSeedPropagationPMF (m + 1) sol = (PMF.uniformOfFintype V).bind fun v =>
      (sol.varDist (Nat.succ_le_succ (Nat.zero_le _)) v).bind fun b =>
        if h : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le _)) v b then
          iterSeedPropagationPMF m (sol.conditionSucc v b h)
        else sol.indepMarginalPMF (Nat.succ_le_succ (Nat.zero_le _)) := by rfl
/-- **BRS11 Algorithm 5.5 (Propagation Sampling)** [BarakRaghavendraSteurer2011, p. 13]:
choose `m ∈ {1, ..., t}` uniformly and run `iterSeedPropagationPMF m`. -/
noncomputable def propagationSamplingPMF [Nonempty V] (sol : LasserreSolution V D r E)
    (t : ℕ) (ht : 0 < t) (htr : t + 1 ≤ r) : PMF (V → D) :=
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  (PMF.uniformOfFintype (Fin t)).bind fun m =>
    iterSeedPropagationPMF (m.val + 1) (sol.restrict (by have := m.isLt; omega))
theorem propagationSamplingPMF_def [Nonempty V] (sol : LasserreSolution V D r E)
    (t : ℕ) (ht : 0 < t) (htr : t + 1 ≤ r) :
    sol.propagationSamplingPMF t ht htr = have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
      (PMF.uniformOfFintype (Fin t)).bind fun m =>
        iterSeedPropagationPMF (m.val + 1) (sol.restrict (by have := m.isLt; omega)) := by rfl
omit [Fintype D] [Fintype V] in
private theorem pairDist_eq_bind_conditionSucc [Finite D] {m : ℕ} (hr : 2 + (m + 1) ≤ r)
    (sol : LasserreSolution V D r E) (v i j : V) :
    sol.pairDist (by omega) i j =
      (sol.varDist (by omega) v).bind fun b =>
        if h : 0 < sol.varProb (by omega) v b then
          ((sol.restrict hr).conditionSucc v b (by rwa [restrict_varProb])).pairDist
            (Nat.le_add_right 2 m) i j
        else sol.pairDist (by omega) i j := by
  have := Fintype.ofFinite D
  ext ⟨a, c⟩
  ennreal_to_real
  have hcard : ({v} : Finset V).card + (2 + m) ≤ r := by rw [card_singleton]; omega
  rw [bind_apply_toReal]
  conv_lhs =>
    rw [pairDist_def, sol.localDist_eq_bind_conditionSet {v} hcard {i, j}
      (card_le_two.trans (Nat.le_add_right 2 m)), PMF.map_bind]
  rw [bind_apply_toReal]
  let e : D ≃ (↥({v} : Finset V) → D) :=
    ⟨fun b _ => b, fun α => α ⟨v, mem_singleton_self v⟩, fun _ => rfl,
      fun _ => funext fun ⟨_, hv⟩ => by rcases mem_singleton.mp hv with rfl; rfl⟩
  rw [← Fintype.sum_equiv e _ _ fun _ => rfl]
  refine sum_congr rfl fun b _ => ?_
  have hvb : (sol.varDist (by omega) v b).toReal =
      (sol.localDist {v} (Nat.le_add_right _ _ |>.trans hcard) (e b)).toReal :=
    congrArg ENNReal.toReal (varDist_apply ..)
  by_cases h : 0 < sol.varProb (by omega) v b
  · rw [dite_eq_left h, dite_eq_left (by simpa [e, varProb_eq_assignProb] using h), hvb]
    exact congrArg _ (by rw [pairDist_def, conditionSucc_def, restrict_conditionSet]; rfl)
  · rw [dite_eq_right h, dite_eq_right (by simpa [e, varProb_eq_assignProb] using h), hvb]
    exact congrArg _ (by rw [pairDist_def])
/-- Pairwise `L¹` statistical distance of `iterSeedPropagationPMF m` is bounded by the `m`-step
iterated conditioning expectation of `pairL1Dist`. -/
theorem two_mul_dist_pairDist_iterSeedPropagationPMF_le [Nonempty V] (i j : V) :
    ∀ (m : ℕ) {r : ℕ} (hr : 2 + m ≤ r) (sol : LasserreSolution V D r E),
      2 * dist (sol.pairDist (by omega) i j)
          ((iterSeedPropagationPMF m (sol.restrict (by omega : 1 + m ≤ r))).map
            fun x => (x i, x j)) ≤
        iterConditionExpect (fun _ : V => (Fintype.card V : ℝ)⁻¹) 2 m (sol.restrict hr)
          (fun s => s.pairL1Dist le_rfl i j)
  | 0, r, hr, sol => by
    simpa only [iterSeedPropagationPMF_zero, iterConditionExpect_zero, restrict_pairL1Dist,
      show (sol.restrict (by omega : 1 ≤ r)).indepMarginalPMF le_rfl =
        sol.indepMarginalPMF (by omega) by
          simp only [indepMarginalPMF_def, varDist_def, restrict_localDist]] using
      sol.two_mul_dist_pairDist_indepMarginalPMF_le (by omega) i j
  | m + 1, r, hr, sol => by
    have h1r : 1 ≤ r := by omega
    have hconst : sol.pairDist (by omega) i j =
        (PMF.uniformOfFintype V).bind fun v => (sol.varDist h1r v).bind fun b =>
          if h : 0 < sol.varProb h1r v b then
            ((sol.restrict hr).conditionSucc v b (by rwa [restrict_varProb])).pairDist
              (Nat.le_add_right 2 m) i j
          else sol.pairDist (by omega) i j := by
      simpa only [PMF.bind_const] using congrArg (PMF.bind (PMF.uniformOfFintype V))
        (funext fun v => pairDist_eq_bind_conditionSucc hr sol v i j)
    rw [iterSeedPropagationPMF_succ, PMF.map_bind, hconst, iterConditionExpect_succ,
      stepConditionExpect_def]
    refine (mul_le_mul_of_nonneg_left (dist_bind_right_le ..) zero_le_two).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, mul_left_comm (2 : ℝ),
      PMF.map_bind, show (sol.restrict (by omega : 1 + (m + 1) ≤ r)).varDist
        (Nat.succ_le_succ (Nat.zero_le _)) v = sol.varDist h1r v by
          simp only [varDist_def, restrict_localDist]]
    refine mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (dist_bind_right_le ..) zero_le_two).trans ?_) (by positivity)
    rw [mul_sum]
    refine sum_le_sum fun b _ => ?_
    by_cases h : 0 < sol.varProb h1r v b
    · have hr1 : 0 < (sol.restrict (by omega : 1 + (m + 1) ≤ r)).varProb
          (Nat.succ_le_succ (Nat.zero_le _)) v b := by rwa [restrict_varProb]
      have hr2 : 0 < (sol.restrict hr).varProb (Nat.succ_le_succ (Nat.zero_le _)) v b := by
        rwa [restrict_varProb]
      rw [dite_eq_left h, dite_eq_left hr1, dite_eq_left hr2, ← varProb_def, mul_left_comm (2 : ℝ)]
      refine (mul_le_mul_of_nonneg_left ?_ h.le).trans_eq
        (congrArg (· * _) (sol.restrict_varProb hr _ v b).symm)
      rw [show (sol.restrict (by omega : 1 + (m + 1) ≤ r)).conditionSucc v b hr1 =
          ((sol.restrict hr).conditionSucc v b hr2).restrict (by omega : 1 + m ≤ 2 + m) by
        simpa only [sol.restrict_restrict (by omega : 1 + (m + 1) ≤ 2 + (m + 1)) hr] using
          (sol.restrict hr).restrict_conditionSucc (by omega : 1 + m ≤ 2 + m) v b hr2]
      simpa only [restrict_self] using two_mul_dist_pairDist_iterSeedPropagationPMF_le i j m
        (le_refl (2 + m)) ((sol.restrict hr).conditionSucc v b hr2)
    · have hr2 : ¬ 0 < (sol.restrict hr).varProb (Nat.succ_le_succ (Nat.zero_le _)) v b := by
        rwa [restrict_varProb]
      rw [dite_eq_right h, dite_eq_right hr2, ← varProb_def,
        le_antisymm (not_lt.mp h) (sol.varProb_nonneg ..), zero_mul, mul_zero]
private theorem iterConditionExpect_sum {ι : Type*} (W : V → ℝ) (l k : ℕ)
    (sol : LasserreSolution V D (l + k) E) (s : Finset ι) (c : ι → ℝ)
    (f : ι → LasserreSolution V D l E → ℝ) :
    iterConditionExpect W l k sol (fun u => ∑ i ∈ s, c i * f i u) =
      ∑ i ∈ s, c i * iterConditionExpect W l k sol (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using iterConditionExpect_linear W l 0 0 k sol (fun _ => 0) (fun _ => 0)
  | @insert a s ha ih =>
    simp_rw [sum_insert ha, ← ih]
    simpa only [one_mul] using iterConditionExpect_linear W l (c a) 1 k sol (f a)
      (fun u => ∑ i ∈ s, c i * f i u)
/-- Coupling step of **BRS11 Theorem 5.6**: average edge `L¹` distance of `propagationSamplingPMF`
is bounded by the average over `m ∈ {1, ..., t}` of the `m`-step conditioned `edgeL1Dist`. -/
theorem edge_dist_propagationSamplingPMF_le_iterConditionExpect [Nonempty V]
    (sol : LasserreSolution V D r E) {A : Matrix V V ℝ} (hA0 : ∀ i j : V, 0 ≤ A i j)
    {t : ℕ} (ht : 0 < t) (htr : t + 2 ≤ r) :
    (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∑ j : V, A i j *
      (2 * dist (sol.pairDist (by omega) i j)
        ((sol.propagationSamplingPMF t ht (by omega)).map fun x => (x i, x j))) ≤
    (t : ℝ)⁻¹ * ∑ m : Fin t, iterConditionExpect (fun _ : V => (Fintype.card V : ℝ)⁻¹) 2
      (m.val + 1) (sol.restrict (by have := m.isLt; omega)) (fun s => s.edgeL1Dist A le_rfl) := by
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  let W : V → ℝ := fun _ => (Fintype.card V : ℝ)⁻¹
  have hpt (i j : V) : 2 * dist (sol.pairDist (by omega) i j)
        ((sol.propagationSamplingPMF t ht (by omega)).map fun x => (x i, x j)) ≤
      (t : ℝ)⁻¹ * ∑ m : Fin t, iterConditionExpect W 2 (m.val + 1)
        (sol.restrict (by have := m.isLt; omega)) (fun s => s.pairL1Dist le_rfl i j) := by
    rw [propagationSamplingPMF_def, PMF.map_bind, dist_comm]
    refine (mul_le_mul_of_nonneg_left (dist_bind_left_le ..) zero_le_two).trans ?_
    simp_rw [uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← mul_sum]
    rw [mul_left_comm (2 : ℝ), mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun m _ => by
      rw [dist_comm]
      exact two_mul_dist_pairDist_iterSeedPropagationPMF_le i j (m.val + 1)
        (by have := m.isLt; omega) sol) (by positivity)
  have hlin (k : ℕ) (s : LasserreSolution V D (2 + k) E) :
      iterConditionExpect W 2 k s (fun u => u.edgeL1Dist A le_rfl) =
        (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∑ j : V, A i j *
          iterConditionExpect W 2 k s (fun u => u.pairL1Dist le_rfl i j) := by
    rw [show (fun u : LasserreSolution V D 2 E => u.edgeL1Dist A le_rfl) = fun u =>
        ∑ p : V × V, ((Fintype.card V : ℝ)⁻¹ * A p.1 p.2) * u.pairL1Dist le_rfl p.1 p.2 from
        funext fun u => by simp [edgeL1Dist_def, Fintype.sum_prod_type, mul_sum, mul_assoc],
      iterConditionExpect_sum, Fintype.sum_prod_type, mul_sum]
    simp_rw [mul_sum, mul_assoc]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (hpt i j) (hA0 i j)) (by positivity)).trans_eq ?_
  dsimp only [W] at hlin
  simp_rw [hlin, mul_sum]
  exact (sum_congr rfl fun _ _ => sum_comm).trans
    (sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by ring))
private theorem iterConditionExpect_mono {W : V → ℝ} (hW0 : ∀ i, 0 ≤ W i) (l m : ℕ)
    (sol : LasserreSolution V D (l + m) E) {f g : LasserreSolution V D l E → ℝ}
    (hfg : ∀ s, f s ≤ g s) : iterConditionExpect W l m sol f ≤ iterConditionExpect W l m sol g := by
  have hlin := iterConditionExpect_linear W l 1 (-1) m sol g f
  simp only [one_mul, neg_mul, ← sub_eq_add_neg] at hlin
  linarith [iterConditionExpect_nonneg hW0 l m sol (f := fun s => g s - f s)
    fun s => sub_nonneg.mpr (hfg s)]
private theorem sq_max_zero_sq_div_sub_le_expect {ι : Type*} (s : Finset ι) {w x : ι → ℝ}
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) {d : ℝ} (hd : 0 < d) (τ : ℝ) :
    max 0 ((∑ i ∈ s, w i * x i) ^ 2 / d - τ) ^ 2 ≤ ∑ i ∈ s, w i * max 0 (x i ^ 2 / d - τ) ^ 2 :=
  (pow_le_pow_left₀ (le_max_left _ _) (max_le (sum_nonneg fun i hi => mul_nonneg (hw0 i hi)
    (le_max_left _ _)) <| ((sub_le_sub_right (div_le_div_of_nonneg_right
      (sq_sum_mul_le_sum_mul_sq s hw0 hw1) hd.le) τ).trans_eq (by
        conv_lhs => rw [sum_div, ← one_mul τ, ← hw1, sum_mul, ← sum_sub_distrib]
        exact sum_congr rfl fun _ _ => by ring)).trans (sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (le_max_right _ _) (hw0 i hi))) 2).trans
    (sq_sum_mul_le_sum_mul_sq s hw0 hw1)
private theorem sq_max_zero_iterConditionExpect_le [Nonempty V] (l : ℕ) {d : ℝ} (hd : 0 < d) (τ : ℝ)
    (f : LasserreSolution V D l E → ℝ) :
    ∀ (m : ℕ) (sol : LasserreSolution V D (l + m) E),
      max 0 (iterConditionExpect (fun _ : V => (Fintype.card V : ℝ)⁻¹) l m sol f ^ 2 / d - τ) ^ 2 ≤
        iterConditionExpect (fun _ : V => (Fintype.card V : ℝ)⁻¹) l m sol
          (fun s => max 0 (f s ^ 2 / d - τ) ^ 2)
  | 0, _ => by simp only [iterConditionExpect_zero, le_rfl]
  | m + 1, sol => by
    simp only [iterConditionExpect_succ, stepConditionExpect_def]
    refine (sq_max_zero_sq_div_sub_le_expect univ (fun _ _ => by positivity) (by simp) hd τ).trans
      (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (by positivity))
    let g (b : D) := if h : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le _)) i b then
      iterConditionExpect (fun _ => (Fintype.card V : ℝ)⁻¹) l m (sol.conditionSucc i b h) f else 0
    rw [show (∑ b : D, if h : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le _)) i b then
        sol.varProb (Nat.succ_le_succ (Nat.zero_le _)) i b *
          iterConditionExpect (fun _ => (Fintype.card V : ℝ)⁻¹) l m (sol.conditionSucc i b h) f
        else 0) = ∑ b : D, sol.varProb (Nat.succ_le_succ (Nat.zero_le _)) i b * g b from
      sum_congr rfl fun b _ => by simp only [g, mul_dite, mul_zero]]
    refine (sq_max_zero_sq_div_sub_le_expect univ (fun b _ => sol.varProb_nonneg ..)
      (sol.sum_varProb_eq_one ..) hd τ).trans (sum_le_sum fun b _ => ?_)
    by_cases h : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le _)) i b
    · simpa only [g, dite_eq_left h] using mul_le_mul_of_nonneg_left
        (sq_max_zero_iterConditionExpect_le l hd τ f m (sol.conditionSucc i b h)) h.le
    · rw [dite_eq_right h, le_antisymm (not_lt.mp h) (sol.varProb_nonneg ..), zero_mul]
/-- Telescoping potential bound for **BRS11 Theorem 5.6** [BarakRaghavendraSteurer2011, p. 14]:
the sum of expected one-step categorical-variance drops over rounds `1, ..., t` is at most `1`. -/
theorem sum_iterConditionExpect_avgVarCatVar_drop_le_one
    (sol : LasserreSolution V D r E) {t : ℕ} (htr : t + 2 ≤ r) :
    ∑ m : Fin t, iterConditionExpect (fun _ : V => (Fintype.card V : ℝ)⁻¹) 2 (m.val + 1)
      (sol.restrict (by have := m.isLt; omega))
      (fun s => s.avgVarCatVar (by omega) - s.avgExpectedCondCatVar le_rfl) ≤ 1 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [iterConditionExpect_succ, stepConditionExpect_def]
  · let W : V → ℝ := fun _ => (Fintype.card V : ℝ)⁻¹
    have hdrop : ∀ (m : ℕ) (s : LasserreSolution V D (2 + m) E),
        iterConditionExpect W 2 m s
            (fun u => u.avgVarCatVar (by omega) - u.avgExpectedCondCatVar le_rfl) =
          iterConditionExpect W 1 m (s.restrict (by omega : 1 + m ≤ 2 + m))
            (fun u => u.avgVarCatVar le_rfl) -
          iterConditionExpect W 1 (m + 1) (s.restrict (by omega : 1 + (m + 1) ≤ 2 + m))
            (fun u => u.avgVarCatVar le_rfl) := fun m => by
      induction m with
      | zero =>
        intro s
        simp only [iterConditionExpect_zero, iterConditionExpect_succ, restrict_avgVarCatVar,
          restrict_self]
        rw [← stepConditionExpect_avgVarCatVar s le_rfl]
      | succ m ih =>
        intro s
        rw [iterConditionExpect_succ, iterConditionExpect_succ, iterConditionExpect_succ]
        simp_rw [ih]
        rw [stepConditionExpect_restrict W s (by omega : 1 + m ≤ 2 + m),
          stepConditionExpect_restrict W s (by omega : 1 + (m + 1) ≤ 2 + m)]
        have hlin := stepConditionExpect_linear W s 1 (-1)
          (fun u : LasserreSolution V D (2 + m) E =>
            iterConditionExpect W 1 m (u.restrict (by omega)) (fun v => v.avgVarCatVar le_rfl))
          (fun u : LasserreSolution V D (2 + m) E =>
            iterConditionExpect W 1 (m + 1) (u.restrict (by omega))
              (fun v => v.avgVarCatVar le_rfl))
        simp only [one_mul, neg_mul, ← sub_eq_add_neg] at hlin
        exact hlin
    let Vseq (k : ℕ) : ℝ := if hk : 1 + k ≤ r then
      iterConditionExpect W 1 k (sol.restrict hk) (fun s => s.avgVarCatVar le_rfl) else 0
    have hsub (m : Fin t) :
        iterConditionExpect W 2 (m.val + 1) (sol.restrict (by have := m.isLt; omega))
            (fun s => s.avgVarCatVar (by omega) - s.avgExpectedCondCatVar le_rfl) =
          Vseq (m.val + 1) - Vseq (m.val + 2) := by
      rw [hdrop (m.val + 1), restrict_restrict, restrict_restrict]
      simp only [Vseq, show 1 + (m.val + 1) ≤ r by have := m.isLt; omega,
        show 1 + (m.val + 2) ≤ r by have := m.isLt; omega, ↓reduceDIte]
    rw [sum_congr rfl fun m _ => hsub m,
      Fin.sum_univ_eq_sum_range (fun k => Vseq (k + 1) - Vseq (k + 2)) t]
    have hsum := Finset.sum_range_sub' (fun k => Vseq (k + 1)) t
    have hV1 : Vseq 1 ≤ 1 := by
      simpa only [Vseq, show 1 + 1 ≤ r by omega, ↓reduceDIte] using
        (iterConditionExpect_mono (fun _ => by positivity) 1 1 (sol.restrict (by omega))
          fun s => s.avgVarCatVar_le_one le_rfl).trans_eq
          (iterConditionExpect_const (by simp [W]) 1 1 _ 1)
    have hVt : 0 ≤ Vseq (t + 1) := by
      simpa only [Vseq, show 1 + (t + 1) ≤ r by omega, ↓reduceDIte] using
        iterConditionExpect_nonneg (fun _ => by positivity) 1 (t + 1) (sol.restrict (by omega))
          fun s => s.avgVarCatVar_nonneg le_rfl
    linarith
/-- **BRS11 Theorem 5.6** (distributional core) [BarakRaghavendraSteurer2011, p. 14]: for symmetric
row-stochastic `A`, local-moment `LasserreSolution`, and `t ≥ 4 * |D|⁴ * thresholdRank / ε⁴`
(corrected quadratic Lemma 4.1 factor), `noncomputable` `propagationSamplingPMF` has average edge
`L¹` statistical distance `≤ ε` (sampling runtime left open). -/
theorem edge_dist_propagationSamplingPMF_le [Nonempty V] (sol : LasserreSolution V D r E)
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (hA0 : ∀ i j : V, 0 ≤ A i j)
    (hA1 : ∀ i : V, ∑ j : V, A i j = 1) {ε : ℝ} (hε : 0 < ε) {t : ℕ} (ht : 0 < t)
    (htr : t + 2 ≤ r)
    (ht_ge : 4 * (Fintype.card D : ℝ) ^ 4 *
      (thresholdRank hA (ε ^ 2 / (2 * (Fintype.card D : ℝ) ^ 2)) : ℝ) / ε ^ 4 ≤ (t : ℝ)) :
    (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∑ j : V, A i j *
      (2 * dist (sol.pairDist (by omega) i j)
        ((sol.propagationSamplingPMF t ht (by omega)).map fun x => (x i, x j))) ≤ ε := by
  refine (sol.edge_dist_propagationSamplingPMF_le_iterConditionExpect hA0 ht htr).trans ?_
  have : Nonempty D := ⟨(sol.varDist (by omega) (Classical.arbitrary V)).support_nonempty.choose⟩
  set D2 : ℝ := (Fintype.card D : ℝ) ^ 2
  have hD2 : 0 < D2 := sq_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos)
  have htpos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  let Em (m : Fin t) (h : LasserreSolution V D 2 E → ℝ) : ℝ :=
    iterConditionExpect (fun _ : V => (Fintype.card V : ℝ)⁻¹) 2 (m.val + 1)
      (sol.restrict (by have := m.isLt; omega)) h
  set avg := (t : ℝ)⁻¹ * ∑ m : Fin t, Em m (fun s => s.edgeL1Dist A le_rfl)
  set τ := ε ^ 2 / (2 * D2)
  set C := (1 - τ) ^ 2 * (thresholdRank hA τ : ℝ)
  have hC_le : C ≤ (thresholdRank hA τ : ℝ) := by
    dsimp only [C]
    by_cases hτ1 : τ ≤ 1
    · nlinarith [show (1 - τ) ^ 2 ≤ 1 by nlinarith [show 0 ≤ τ by positivity],
        Nat.cast_nonneg (α := ℝ) (thresholdRank hA τ)]
    · rw [thresholdRank_eq_zero_of_lt hA fun i =>
        ((le_abs_self _).trans <| abs_eigenvalues_le_of_rowAbsSum_le hA
          (fun r => by simpa only [abs_of_nonneg (hA0 r _)] using (hA1 r).le) i).trans_lt
          (not_le.mp hτ1)]
      simp
  have hjen : max 0 (avg ^ 2 / D2 - τ) ^ 2 ≤ (thresholdRank hA τ : ℝ) / (t : ℝ) := by
    refine (show max 0 (avg ^ 2 / D2 - τ) ^ 2 ≤ (t : ℝ)⁻¹ * ∑ m : Fin t,
      max 0 (Em m (fun s => s.edgeL1Dist A le_rfl) ^ 2 / D2 - τ) ^ 2 by
      simpa only [← mul_sum] using sq_max_zero_sq_div_sub_le_expect univ
        (w := fun _ : Fin t => (t : ℝ)⁻¹) (x := fun m => Em m (fun s => s.edgeL1Dist A le_rfl))
        (fun _ _ => by positivity) (by simp [mul_inv_cancel₀ htpos.ne']) hD2 τ).trans ?_
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun m _ =>
      (sq_max_zero_iterConditionExpect_le 2 hD2 τ (fun s => s.edgeL1Dist A le_rfl)
        (m.val + 1) _).trans ((iterConditionExpect_mono (fun _ => by positivity) 2 (m.val + 1) _
        fun s => s.sq_max_zero_edgeL1Dist_sq_div_sub_le hA hA0 hA1 le_rfl (by positivity)).trans_eq
        (by simpa only [zero_mul, add_zero] using
              iterConditionExpect_linear _ 2 C 0 (m.val + 1) _ _ (fun _ => 0))))
      (by positivity)).trans ?_
    rw [← mul_sum, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ htpos.le
    nlinarith [mul_le_mul_of_nonneg_left
      (sol.sum_iterConditionExpect_avgVarCatVar_drop_le_one htr) (by positivity : 0 ≤ C), hC_le]
  have hτsq : (thresholdRank hA τ : ℝ) / (t : ℝ) ≤ τ ^ 2 := by
    rw [div_le_iff₀ htpos, div_pow, mul_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity),
      show (Fintype.card D : ℝ) ^ 4 = D2 ^ 2 from pow_mul (Fintype.card D : ℝ) 2 2] at ht_ge
    nlinarith
  have h1 := (div_le_iff₀ hD2).mp (show avg ^ 2 / D2 ≤ 2 * τ by
    nlinarith [hjen.trans hτsq, le_max_left 0 (avg ^ 2 / D2 - τ),
      le_max_right 0 (avg ^ 2 / D2 - τ), show 0 ≤ τ by positivity])
  nlinarith [show 2 * τ * D2 = ε ^ 2 by
      rw [mul_comm (2 : ℝ), mul_assoc, div_mul_cancel₀ _ (by positivity)],
    show 0 ≤ avg from mul_nonneg (by positivity) (sum_nonneg fun m _ =>
      iterConditionExpect_nonneg (fun _ => by positivity) 2 (m.val + 1) _ fun s =>
        s.edgeL1Dist_nonneg hA0 le_rfl)]
end PropagationSampling
end LasserreSolution
end Cslib.Algorithms.Optimization.SDP.Cardinality

/-! ### BRS11 Theorem 5.7 & Theorem 1.1: rounding low threshold-rank 2-CSPs -/
namespace Cslib.Algorithms.Optimization.SDP.WeightedGCSP
open Cslib.Algorithms.Optimization.SDP.Cardinality
variable {V D : Type*} [DecidableEq V]
/-- Directed pair weight of constraints with ordered scope `(i, j)` in a 2-CSP. -/
noncomputable def pairWeight (I : WeightedGCSP V D 2) (i j : V) : ℝ :=
  ∑ c : Fin I.constraints.length,
    if (I.constraints.get c).scope 0 = i ∧ (I.constraints.get c).scope 1 = j then
      (I.constraints.get c).weight else 0
theorem pairWeight_def (I : WeightedGCSP V D 2) (i j : V) : I.pairWeight i j =
    ∑ c : Fin I.constraints.length,
      if (I.constraints.get c).scope 0 = i ∧ (I.constraints.get c).scope 1 = j then
        (I.constraints.get c).weight else 0 := by rfl
theorem pairWeight_nonneg {I : WeightedGCSP V D 2} (hw : I.NonnegWeights) (i j : V) :
    0 ≤ I.pairWeight i j :=
  sum_nonneg fun c _ => by split_ifs <;> [exact I.nonnegWeights_iff_get.mp hw c; exact le_rfl]
section Graph2CSP
variable [Fintype V]
theorem sum_pairWeight_eq_totalWeight (I : WeightedGCSP V D 2) :
    ∑ i : V, ∑ j : V, I.pairWeight i j = I.totalWeight := by
  simp_rw [pairWeight_def]
  refine ((sum_congr rfl fun _ _ => sum_comm).trans sum_comm).trans ?_
  rw [totalWeight_eq_sum_fin]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_eq_single ((I.constraints.get c).scope 0)
    (fun i _ hi => sum_eq_zero fun j _ => ite_eq_right fun h => hi h.1.symm) (by simp),
    sum_eq_single ((I.constraints.get c).scope 1)
    (fun j _ hj => ite_eq_right fun h => hj h.2.symm) (by simp), ite_eq_left ⟨rfl, rfl⟩]
/-- Symmetrized constraint-graph random-walk matrix
`A_{ij} = (|V| / 2) * (pairWeight i j + pairWeight j i)` [BarakRaghavendraSteurer2011, p. 14]. -/
noncomputable def constraintGraphMatrix (I : WeightedGCSP V D 2) : Matrix V V ℝ :=
  fun i j => ((Fintype.card V : ℝ) / 2) * (I.pairWeight i j + I.pairWeight j i)
theorem constraintGraphMatrix_def (I : WeightedGCSP V D 2) (i j : V) :
    I.constraintGraphMatrix i j =
      ((Fintype.card V : ℝ) / 2) * (I.pairWeight i j + I.pairWeight j i) := by rfl
theorem constraintGraphMatrix_isHermitian (I : WeightedGCSP V D 2) :
    I.constraintGraphMatrix.IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, constraintGraphMatrix_def, add_comm]
theorem constraintGraphMatrix_nonneg {I : WeightedGCSP V D 2} (hw : I.NonnegWeights) (i j : V) :
    0 ≤ I.constraintGraphMatrix i j :=
  mul_nonneg (by positivity) (add_nonneg (I.pairWeight_nonneg hw i j) (I.pairWeight_nonneg hw j i))
/-- Regularity of a 2-CSP constraint graph: `I.constraintGraphMatrix` is row-stochastic. -/
def IsRegular2CSP (I : WeightedGCSP V D 2) : Prop :=
  ∀ i : V, ∑ j : V, I.constraintGraphMatrix i j = 1
theorem isRegular2CSP_iff (I : WeightedGCSP V D 2) :
    I.IsRegular2CSP ↔ ∀ i : V, ∑ j : V, I.constraintGraphMatrix i j = 1 := Iff.rfl
theorem IsRegular2CSP.totalWeight_eq_one [Nonempty V] {I : WeightedGCSP V D 2}
    (hreg : I.IsRegular2CSP) : I.totalWeight = 1 := by
  have h1 : ∑ i : V, ∑ j : V, I.constraintGraphMatrix i j = (Fintype.card V : ℝ) := by
    simp [I.isRegular2CSP_iff.mp hreg]
  have h2 : ∑ i : V, ∑ j : V, I.constraintGraphMatrix i j =
      (Fintype.card V : ℝ) * I.totalWeight := by
    simp_rw [constraintGraphMatrix_def, ← mul_sum, sum_add_distrib]
    rw [sum_comm (f := fun i j => I.pairWeight j i), I.sum_pairWeight_eq_totalWeight]
    ring
  exact mul_left_cancel₀ (Nat.cast_pos.mpr Fintype.card_pos).ne' (by linarith)
end Graph2CSP
variable [Fintype D]
/-- Unconstrained `r`-round Lasserre SDP optimum for a `WeightedGCSP V D k`. -/
noncomputable def lasserreOpt {k : ℕ} (I : WeightedGCSP V D k) (r : ℕ) (hk : k ≤ r) : ℝ :=
  sSup {v : ℝ | ∃ (n : ℕ) (sol : LasserreSolution V D r (EuclideanSpace ℝ (Fin n))),
    sol.obj I hk = v}
theorem lasserreOpt_def {k : ℕ} (I : WeightedGCSP V D k) (r : ℕ) (hk : k ≤ r) : I.lasserreOpt r hk =
    sSup {v : ℝ | ∃ (n : ℕ) (sol : LasserreSolution V D r (EuclideanSpace ℝ (Fin n))),
      sol.obj I hk = v} := by rfl
private theorem bddAbove_lasserreObj {k r : ℕ} (I : WeightedGCSP V D k) (hk : k ≤ r) :
    BddAbove {v : ℝ | ∃ (n : ℕ) (s : LasserreSolution V D r (EuclideanSpace ℝ (Fin n))),
      s.obj I hk = v} :=
  ⟨∑ c : Fin I.constraints.length, |(I.constraints.get c).weight| *
      ∑ x : Fin k → D, |(I.constraints.get c).payoff x|, by
    rintro _ ⟨_, s, rfl⟩
    rw [LasserreSolution.obj_def]
    refine (le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_))
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => by
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_of_le_one_left (abs_nonneg _) (toReal_apply_le_one _ _))) (abs_nonneg _)⟩
theorem obj_le_lasserreOpt [Finite V] {k r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (I : WeightedGCSP V D k) (hk : k ≤ r)
    (sol : LasserreSolution V D r E) : sol.obj I hk ≤ I.lasserreOpt r hk := by
  have := Fintype.ofFinite V
  obtain ⟨n, sol', hdist⟩ := sol.exists_euclidean_same_localDist
  exact le_csSup (bddAbove_lasserreObj I hk) ⟨n, sol', by
    simp only [LasserreSolution.obj_def, LasserreSolution.constraintDist_def, hdist]⟩
theorem integralOpt_le_lasserreOpt [Nonempty D] {k : ℕ} (I : WeightedGCSP V D k) (r : ℕ)
    (hk : k ≤ r) : I.integralOpt ≤ I.lasserreOpt r hk :=
  I.integralOpt_le_of_forall fun σ =>
    le_csSup (bddAbove_lasserreObj I hk) ⟨1,
      LasserreSolution.ofIntegral r (u := (WithLp.toLp 2 fun _ : Fin 1 => (1 : ℝ)))
        (by simp [EuclideanSpace.norm_eq]) σ,
      LasserreSolution.ofIntegral_obj r _ σ I hk⟩
end Cslib.Algorithms.Optimization.SDP.WeightedGCSP

namespace Cslib.Algorithms.Optimization.SDP.Cardinality
namespace LasserreSolution
section Rounding2CSP
variable {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D] {r : ℕ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
omit [Fintype D] in
private theorem sum_pairWeight_mul_eq_constraintGraphMatrix (I : WeightedGCSP V D 2)
    {f : V → V → ℝ} (hf : ∀ i j, f j i = f i j) :
    ∑ i : V, ∑ j : V, I.pairWeight i j * f i j =
      (1 / 2 : ℝ) * ((Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∑ j : V,
        I.constraintGraphMatrix i j * (2 * f i j)) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · have hV : (Fintype.card V : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    simp_rw [WeightedGCSP.constraintGraphMatrix_def, mul_sum, ← mul_assoc]
    rw [show ∑ i : V, ∑ j : V, (1 / 2 : ℝ) * (Fintype.card V : ℝ)⁻¹ * ((Fintype.card V : ℝ) / 2) *
          (I.pairWeight i j + I.pairWeight j i) * 2 * f i j =
        (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, I.pairWeight i j * f i j) +
        (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, I.pairWeight j i * f i j) by
        simp_rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by field_simp [hV],
      sum_comm (f := fun i j => I.pairWeight j i * f i j)]
    simp_rw [hf]
    ring
variable (sol : LasserreSolution V D r E) (I : WeightedGCSP V D 2)
/-- General 2-CSP objective perturbation bound: `|E_μ[I.eval] - sol.obj I|` is at most half the
`constraintGraphMatrix`-weighted average edge `L¹` statistical distance. -/
theorem abs_expected_eval_sub_obj_le (h2 : 2 ≤ r) (hw : I.NonnegWeights)
    (hb : I.PayoffBounded 0 1) (μ : PMF (V → D)) :
    |(∑ σ : V → D, (μ σ).toReal * I.eval σ) - sol.obj I h2| ≤
      (1 / 2 : ℝ) * ((Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∑ j : V,
        I.constraintGraphMatrix i j *
          (2 * dist (sol.pairDist h2 i j) (μ.map fun x => (x i, x j)))) := by
  let sc (c : Fin I.constraints.length) : (V → D) → (Fin 2 → D) :=
    fun σ t => σ ((I.constraints.get c).scope t)
  let d (i j : V) : ℝ := dist (sol.pairDist h2 i j) (μ.map fun x => (x i, x j))
  let e : (Fin 2 → D) ≃ D × D :=
    ⟨fun x => (x 0, x 1), fun p t => if t = 0 then p.1 else p.2,
      fun x => funext fun t => by fin_cases t <;> rfl, fun ⟨_, _⟩ => rfl⟩
  have heval : ∑ σ : V → D, (μ σ).toReal * I.eval σ = ∑ c : Fin I.constraints.length,
      (I.constraints.get c).weight *
        ∑ x : Fin 2 → D, ((μ.map (sc c)) x).toReal * (I.constraints.get c).payoff x := by
    simp_rw [WeightedGCSP.eval_eq_sum_fin, WeightedPayoffConstraint.eval, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun c _ => by
      rw [← mul_sum, sum_map_mul μ (sc c) (I.constraints.get c).payoff, mul_sum]
      exact sum_congr rfl fun σ _ => by ring
  have hper (c : Fin I.constraints.length) :
      let cj := I.constraints.get c
      |(∑ x : Fin 2 → D, ((μ.map (sc c)) x).toReal * cj.payoff x) -
        ∑ x : Fin 2 → D, (sol.constraintDist I h2 c x).toReal * cj.payoff x| ≤
      d (cj.scope 0) (cj.scope 1) := by
    intro cj
    have h1 : (sol.constraintDist I h2 c).map e = sol.pairDist h2 (cj.scope 0) (cj.scope 1) := by
      rw [constraintDist_def, PMF.map_comp]
      exact sol.map_pair_localDist_eq_pairDist ((card_image_le.trans (by simp)).trans h2) h2
        (mem_image_of_mem _ (mem_univ 0)) (mem_image_of_mem _ (mem_univ 1))
    have h2' : (μ.map fun x => (x (cj.scope 0), x (cj.scope 1))) = (μ.map (sc c)).map e := by
      rw [PMF.map_comp]
      rfl
    have hbc := (I.payoffBounded_iff_get 0 1).mp hb c
    refine (abs_sum_mul_sub_le_of_nonneg _ _ cj.payoff (bound := 1)
      (fun x => (hbc x).1) (fun x => (hbc x).2)).trans_eq ?_
    dsimp only [d]
    rw [one_mul, ← h1, h2', dist_map_of_injective _ _ e.injective, dist_comm]
  have hsym (i j : V) : d j i = d i j := by
    dsimp only [d]
    have hsw : (μ.map fun x => (x j, x i)) = (μ.map fun x => (x i, x j)).map Prod.swap := by
      rw [PMF.map_comp]
      rfl
    rw [← sol.pairDist_swap h2 i j, hsw]
    exact dist_map_of_injective _ _ (Equiv.prodComm D D).injective
  rw [← sum_pairWeight_mul_eq_constraintGraphMatrix I hsym, heval, obj_def, ← sum_sub_distrib]
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (g := fun c => (I.constraints.get c).weight *
      d ((I.constraints.get c).scope 0) ((I.constraints.get c).scope 1)) fun c _ => by
    rw [← mul_sub, abs_mul, abs_of_nonneg (I.nonnegWeights_iff_get.mp hw c)]
    exact mul_le_mul_of_nonneg_left (hper c) (I.nonnegWeights_iff_get.mp hw c))).trans_eq ?_
  simp_rw [WeightedGCSP.pairWeight_def, sum_mul]
  refine (sum_congr rfl fun c _ => ?_).trans (sum_comm.trans (sum_congr rfl fun _ _ => sum_comm))
  symm
  rw [sum_eq_single ((I.constraints.get c).scope 0)
    (fun i _ hi => sum_eq_zero fun j _ => by rw [ite_eq_right fun h => hi h.1.symm, zero_mul])
    (by simp), sum_eq_single ((I.constraints.get c).scope 1)
    (fun j _ hj => by rw [ite_eq_right fun h => hj h.2.symm, zero_mul]) (by simp),
    ite_eq_left ⟨rfl, rfl⟩]
/-- **BRS11 Theorem 5.7** (distributional core on regular 2-CSPs)
[BarakRaghavendraSteurer2011, p. 14]: for a regular `[0, 1]`-payoff 2-CSP (`IsRegular2CSP`) and a
local-moment `LasserreSolution` with `t ≥ 4 * |D|⁴ * thresholdRank / ε⁴` (reflecting the corrected
quadratic Lemma 4.1 factor from `LocalToGlobalSpectral.lean`), the `noncomputable` `PMF`
`propagationSamplingPMF` achieves expected value at least `sol.obj I - ε / 2` (general non-regular
2-CSPs, SDP solving, and polynomial-time sampling/rounding remain open). -/
theorem expected_eval_propagationSamplingPMF_ge [Nonempty V] (hw : I.NonnegWeights)
    (hb : I.PayoffBounded 0 1) (hreg : I.IsRegular2CSP) {ε : ℝ} (hε : 0 < ε) {t : ℕ} (ht : 0 < t)
    (htr : t + 2 ≤ r)
    (ht_ge : 4 * (Fintype.card D : ℝ) ^ 4 *
      (thresholdRank I.constraintGraphMatrix_isHermitian
        (ε ^ 2 / (2 * (Fintype.card D : ℝ) ^ 2)) : ℝ) / ε ^ 4 ≤ (t : ℝ)) :
    sol.obj I (by omega) - ε / 2 ≤
      ∑ σ : V → D, (sol.propagationSamplingPMF t ht (by omega) σ).toReal * I.eval σ := by
  linarith [(abs_le.mp (sol.abs_expected_eval_sub_obj_le I (by omega) hw hb
      (sol.propagationSamplingPMF t ht (by omega)))).1,
    sol.edge_dist_propagationSamplingPMF_le I.constraintGraphMatrix_isHermitian
      (I.constraintGraphMatrix_nonneg hw) hreg hε ht htr ht_ge]
/-- **BRS11 Theorem 1.1** (existential rounding core on regular 2-CSPs)
[BarakRaghavendraSteurer2011, p. 2]: every `(t + 2)`-round local-moment `LasserreSolution` on a
regular `[0, 1]`-payoff 2-CSP (`IsRegular2CSP`) with `t ≥ 4 * |D|⁴ * thresholdRank / ε⁴`
(corrected quadratic Lemma 4.1 factor from `LocalToGlobalSpectral.lean`) rounds via `noncomputable`
`PMF` averaging within additive error `ε / 2` (general non-regular 2-CSPs, SDP solving, and
polynomial-time rounding remain open). -/
theorem exists_eval_ge_obj_sub (hw : I.NonnegWeights) (hb : I.PayoffBounded 0 1)
    (hreg : I.IsRegular2CSP) {ε : ℝ} (hε : 0 < ε) {t : ℕ} (htr : t + 2 ≤ r)
    (ht_ge : 4 * (Fintype.card D : ℝ) ^ 4 *
      (thresholdRank I.constraintGraphMatrix_isHermitian
        (ε ^ 2 / (2 * (Fintype.card D : ℝ) ^ 2)) : ℝ) / ε ^ 4 ≤ (t : ℝ)) :
    ∃ σ : V → D, sol.obj I (by omega) - ε / 2 ≤ I.eval σ := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty (Fin I.constraints.length) :=
      ⟨fun c => hV.false ((I.constraints.get c).scope 0)⟩
    refine ⟨isEmptyElim, ?_⟩
    simp only [WeightedGCSP.eval_eq_sum_fin, obj_def, univ_eq_empty, sum_empty]
    linarith
  · obtain ⟨μ, hexp⟩ : ∃ μ : PMF (V → D),
        sol.obj I (by omega) - ε / 2 ≤ ∑ σ : V → D, (μ σ).toReal * I.eval σ := by
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · refine ⟨sol.indepMarginalPMF (by omega), ?_⟩
        have : Nonempty D :=
          ⟨(sol.varDist (by omega) (Classical.arbitrary V)).support_nonempty.choose⟩
        have hDpos : (0 : ℝ) < Fintype.card D := Nat.cast_pos.mpr Fintype.card_pos
        set τ := ε ^ 2 / (2 * (Fintype.card D : ℝ) ^ 2)
        have hrank0 : (thresholdRank I.constraintGraphMatrix_isHermitian τ : ℝ) = 0 := by
          have hpos : (0 : ℝ) < 4 * (Fintype.card D : ℝ) ^ 4 / ε ^ 4 := by positivity
          have hnn : (0 : ℝ) ≤ thresholdRank I.constraintGraphMatrix_isHermitian τ :=
            Nat.cast_nonneg _
          nlinarith [show 4 * (Fintype.card D : ℝ) ^ 4 *
              (thresholdRank I.constraintGraphMatrix_isHermitian τ : ℝ) / ε ^ 4 =
              (4 * (Fintype.card D : ℝ) ^ 4 / ε ^ 4) *
              (thresholdRank I.constraintGraphMatrix_isHermitian τ : ℝ) by ring]
        have hsq := sol.sq_max_zero_edgeL1Dist_sq_div_sub_le I.constraintGraphMatrix_isHermitian
          (I.constraintGraphMatrix_nonneg hw) hreg (by omega) (τ := τ) (by positivity)
        rw [hrank0, mul_zero, zero_mul] at hsq
        have hdiv : sol.edgeL1Dist I.constraintGraphMatrix (by omega) ^ 2 /
            (Fintype.card D : ℝ) ^ 2 ≤ τ := by
          linarith [sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)),
            le_max_right 0 (sol.edgeL1Dist I.constraintGraphMatrix (by omega) ^ 2 /
              (Fintype.card D : ℝ) ^ 2 - τ)]
        have hedge : sol.edgeL1Dist I.constraintGraphMatrix (by omega) ≤ ε := by
          have hle := (div_le_iff₀ (sq_pos_of_pos hDpos)).mp hdiv
          have hτeq : τ * (Fintype.card D : ℝ) ^ 2 = ε ^ 2 / 2 := by
            dsimp only [τ]
            field_simp [hDpos.ne']
          nlinarith [sq_nonneg ε]
        have hdist : (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∑ j : V, I.constraintGraphMatrix i j *
              (2 * dist (sol.pairDist (by omega) i j)
                ((sol.indepMarginalPMF (by omega)).map fun x => (x i, x j))) ≤
            sol.edgeL1Dist I.constraintGraphMatrix (by omega) := by
          rw [edgeL1Dist_def]
          exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (sol.two_mul_dist_pairDist_indepMarginalPMF_le (by omega) i j)
              (I.constraintGraphMatrix_nonneg hw i j)) (by positivity)
        linarith [(abs_le.mp (sol.abs_expected_eval_sub_obj_le I (by omega) hw hb
          (sol.indepMarginalPMF (by omega)))).1]
      · exact ⟨sol.propagationSamplingPMF t ht (by omega),
          sol.expected_eval_propagationSamplingPMF_ge I hw hb hreg hε ht htr ht_ge⟩
    by_contra h
    push Not at h
    obtain ⟨σ₀, hσ₀⟩ := μ.support_nonempty
    have hlt := (sum_lt_sum (fun σ _ => mul_le_mul_of_nonneg_left (h σ).le ENNReal.toReal_nonneg)
      ⟨σ₀, mem_univ σ₀, mul_lt_mul_of_pos_left (h σ₀)
        (ENNReal.toReal_pos ((PMF.mem_support_iff ..).mp hσ₀) (PMF.apply_ne_top _ _))⟩).trans_eq
      (by rw [← sum_mul, sum_toReal, one_mul])
    linarith
end Rounding2CSP
end LasserreSolution
end Cslib.Algorithms.Optimization.SDP.Cardinality

namespace Cslib.Algorithms.Optimization.SDP.WeightedGCSP
open Cslib.Algorithms.Optimization.SDP.Cardinality
/-- **BRS11 Theorem 1.1** (integrality-gap core on regular 2-CSPs)
[BarakRaghavendraSteurer2011, p. 2]: `I.lasserreOpt r ≤ I.integralOpt + ε / 2` on regular
`[0, 1]`-payoff 2-CSPs (`IsRegular2CSP`) with `t ≥ 4 * |D|⁴ * thresholdRank / ε⁴` (corrected
quadratic Lemma 4.1 factor from `LocalToGlobalSpectral.lean`), proved via the `noncomputable`
`PMF` rounding core over local-moment `LasserreSolution` (strengthening the upper bound; general
non-regular 2-CSPs, SDP solving, and polynomial-time rounding remain open). -/
theorem lasserreOpt_le_integralOpt_add
    {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D] [Nonempty D]
    (I : WeightedGCSP V D 2) (hw : I.NonnegWeights) (hb : I.PayoffBounded 0 1)
    (hreg : I.IsRegular2CSP) {ε : ℝ} (hε : 0 < ε) {r t : ℕ} (htr : t + 2 ≤ r)
    (ht_ge : 4 * (Fintype.card D : ℝ) ^ 4 *
      (thresholdRank I.constraintGraphMatrix_isHermitian
        (ε ^ 2 / (2 * (Fintype.card D : ℝ) ^ 2)) : ℝ) / ε ^ 4 ≤ (t : ℝ)) :
    I.lasserreOpt r (by omega) ≤ I.integralOpt + ε / 2 := by
  refine csSup_le ⟨_, 1, LasserreSolution.ofIntegral r
      (u := (WithLp.toLp 2 fun _ : Fin 1 => (1 : ℝ))) (by simp [EuclideanSpace.norm_eq])
      (fun _ => Classical.arbitrary D), rfl⟩ ?_
  rintro _ ⟨_, sol, rfl⟩
  obtain ⟨σ, hσ⟩ := sol.exists_eval_ge_obj_sub I hw hb hreg hε htr ht_ge
  linarith [I.eval_le_integralOpt σ]
end Cslib.Algorithms.Optimization.SDP.WeightedGCSP

/-! ### BRS11 Lemma 8.1 and general `q`-ary `CardinalityGCSP` rounding -/
namespace Cslib.Algorithms.Optimization.SDP.Cardinality
namespace LasserreSolution
section SeedVarianceAndCardinality
variable {V D : Type*} [DecidableEq V] [Fintype D] {r : ℕ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (sol : LasserreSolution V D r E)
/-- Expected conditional categorical variance `E_{X_S}[Var(X_i | X_S)]` after conditioning on `S`
[BarakRaghavendraSteurer2011, Section 8.1, p. 20]. -/
noncomputable def expectedCondSetCatVar (S : Finset V) (hS1 : S.card + 1 ≤ r) (i : V) : ℝ :=
  ∑ α : ↥S → D,
    if h : 0 < sol.assignProb S (Nat.le_of_succ_le hS1) α then
      sol.assignProb S (Nat.le_of_succ_le hS1) α *
        (sol.conditionSet S hS1 α h).varCatVar le_rfl i
    else 0
theorem expectedCondSetCatVar_def (S : Finset V) (hS1 : S.card + 1 ≤ r) (i : V) :
    sol.expectedCondSetCatVar S hS1 i = ∑ α : ↥S → D,
      if h : 0 < sol.assignProb S (Nat.le_of_succ_le hS1) α then
        sol.assignProb S (Nat.le_of_succ_le hS1) α *
          (sol.conditionSet S hS1 α h).varCatVar le_rfl i
      else 0 := by rfl
theorem expectedCondSetCatVar_nonneg (S : Finset V) (hS1 : S.card + 1 ≤ r) (i : V) :
    0 ≤ sol.expectedCondSetCatVar S hS1 i :=
  sum_nonneg fun α _ => by
    split_ifs with h
    · rw [varCatVar_def]
      exact mul_nonneg h.le <| sum_nonneg fun a _ =>
        mul_nonneg (LasserreSolution.varProb_nonneg ..)
          (sub_nonneg.mpr (LasserreSolution.varProb_le_one ..))
    · exact le_rfl
scoped grind_pattern expectedCondSetCatVar_nonneg => sol.expectedCondSetCatVar S hS1 i
variable [Fintype V]
/-- Unconditional **BRS11 Lemma 8.1** [BarakRaghavendraSteurer2011, p. 20]:
`dist(μ_T, indepMarginalPMF_T) ≤ ∑ v ∈ T, Var(X_v)`. -/
theorem dist_localDist_indepMarginalPMF_le (h1 : 1 ≤ r) (T : Finset V) (hT : T.card ≤ r) :
    dist (sol.localDist T hT) ((sol.indepMarginalPMF h1).map fun x (v : ↥T) => x v.val) ≤
      ∑ v ∈ T, sol.varCatVar h1 v := by
  classical
  have hprod (β : ↥T → D) :
      (((sol.indepMarginalPMF h1).map fun x (v : ↥T) => x v.val) β).toReal =
        ∏ v : ↥T, sol.varProb h1 v.val (β v) := by
    let f : V → D → ℝ := fun i a => if h : i ∈ T then (if a = β ⟨i, h⟩ then 1 else 0) else 1
    rw [map_apply_toReal, show ∑ x : V → D, (if β = (fun v : ↥T => x v.val) then
          (sol.indepMarginalPMF h1 x).toReal else 0) =
        ∑ x : V → D, (PMF.pi (fun i => sol.varDist h1 i) x).toReal * ∏ i : V, f i (x i) from
      sum_congr rfl fun x _ => by
        by_cases hβ : β = fun v : ↥T => x v.val
        · rw [ite_eq_left hβ, indepMarginalPMF, prod_eq_one fun i _ => by
            by_cases hi : i ∈ T <;> simp [f, hi, hβ], mul_one]
        · obtain ⟨v, hne⟩ : ∃ v : ↥T, x v.val ≠ β v :=
            not_forall.mp fun hall => hβ (funext fun v => (hall v).symm)
          rw [ite_eq_right hβ, prod_eq_zero (mem_univ v.val) (by simp [f, v.property, hne]),
            mul_zero],
      sum_pi_mul_prod, ← prod_mul_prod_compl T, prod_eq_one (s := Tᶜ) fun i hi => by
        simp only [f, mem_compl.mp hi, ↓reduceDIte, mul_one, sum_toReal],
      mul_one, ← prod_coe_sort T]
    refine prod_congr rfl fun v _ => ?_
    simp only [f, v.property, ↓reduceDIte]
    rw [sum_eq_single (β v) (fun _ _ ha => by simp [ha]) (by simp)]
    simp [varProb_def]
  rw [dist_eq_sum_max_sub_zero]
  refine (sum_le_sum (g := fun β =>
      (sol.localDist T hT β).toReal * ∑ v : ↥T, (1 - sol.varProb h1 v.val (β v)))
      fun β _ => ?_).trans_eq ?_
  · rw [hprod β]
    have hpr_nn : 0 ≤ ∏ v : ↥T, sol.varProb h1 v.val (β v) :=
      prod_nonneg fun v _ => sol.varProb_nonneg h1 v.val (β v)
    have hpr_le : ∏ v : ↥T, sol.varProb h1 v.val (β v) ≤ 1 :=
      Finset.prod_le_one₀ (fun v _ => sol.varProb_nonneg ..) (fun v _ => sol.varProb_le_one ..)
    exact (max_le (by nlinarith [toReal_apply_le_one (sol.localDist T hT) β])
      (mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr hpr_le))).trans
      (mul_le_mul_of_nonneg_left
        (Finset.one_sub_prod_le_sum_one_sub univ
          (fun v _ => sol.varProb_nonneg ..) (fun v _ => sol.varProb_le_one ..))
        ENNReal.toReal_nonneg)
  · simp_rw [mul_sum]
    rw [sum_comm, ← sum_coe_sort T]
    refine sum_congr rfl fun v _ => ?_
    have hm := sum_map_mul (sol.localDist T hT) (fun β => β v) (fun a => 1 - sol.varProb h1 v.val a)
    rw [sol.map_eval_localDist_eq_varDist hT v.property] at hm
    simpa only [varCatVar_def, varProb_def] using hm.symm
/-- **BRS11 Lemma 8.1** [BarakRaghavendraSteurer2011, p. 20]: for seed set `S` and target set `T`
(`|S| + r' ≤ r`, `|T| ≤ r'`, `1 ≤ r'`), `dist(μ_T, μ|_S_T) ≤ ∑ v ∈ T, E_{X_S}[Var(X_v | X_S)]`. -/
theorem dist_localDist_seedPropagationPMF_le (S : Finset V) {r' : ℕ} (hSr : S.card + r' ≤ r)
    (h1 : 1 ≤ r') (T : Finset V) (hT : T.card ≤ r') :
    dist (sol.localDist T (hT.trans ((Nat.le_add_left r' S.card).trans hSr)))
        ((sol.seedPropagationPMF S ((Nat.add_le_add_left h1 S.card).trans hSr)).map
          fun x (v : ↥T) => x v.val) ≤
      ∑ v ∈ T, sol.expectedCondSetCatVar S ((Nat.add_le_add_left h1 S.card).trans hSr) v := by
  rw [sol.localDist_eq_bind_conditionSet S hSr T hT, seedPropagationPMF_def, PMF.map_bind]
  refine (dist_bind_right_le ..).trans ?_
  simp_rw [expectedCondSetCatVar_def]
  rw [sum_comm]
  refine sum_le_sum fun α _ => ?_
  by_cases h : 0 < sol.assignProb S ((Nat.le_add_right S.card r').trans hSr) α
  · rw [dite_eq_left h, dite_eq_left h, ← assignProb_def]
    simp_rw [dite_eq_left h, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ h.le
    rw [← sol.conditionSet_restrict h1 S hSr α h]
    simpa only [indepMarginalPMF_def, varDist_def, restrict_localDist, varCatVar_def,
      restrict_varProb] using
      (sol.conditionSet S hSr α h).dist_localDist_indepMarginalPMF_le h1 T hT
  · simp [← assignProb_def, le_antisymm (not_lt.mp h) (sol.assignProb_nonneg ..)]
/-- Expected label weight under `indepMarginalPMF` matches `spec.target a`. -/
theorem expected_labelWeight_indepMarginalPMF {spec : CardinalitySpec V D}
    (hcard : sol.SatisfiesCardinality spec) (h1 : 1 ≤ r) (a : D) :
    ∑ σ : V → D, (sol.indepMarginalPMF h1 σ).toReal * spec.labelWeight σ a = spec.target a := by
  classical
  simp_rw [CardinalitySpec.labelWeight_def, indepMarginalPMF]
  rw [sum_pi_mul_sum (fun j => sol.varDist h1 j)
      (fun i b => if b = a then spec.vertexWeight i else 0),
    ← hcard.sum_vertexWeight_mul_varProb h1 a]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single a (fun _ _ hb => by simp [hb]) (by simp)]
  simp [varProb_def, mul_comm]
/-- Exact label-weight variance under `indepMarginalPMF` when `sol.SatisfiesCardinality spec`. -/
theorem variance_labelWeight_indepMarginalPMF {spec : CardinalitySpec V D}
    (hcard : sol.SatisfiesCardinality spec) (h1 : 1 ≤ r) (a : D) :
    ∑ σ : V → D, (sol.indepMarginalPMF h1 σ).toReal * (spec.labelWeight σ a - spec.target a) ^ 2 =
      ∑ i : V, spec.vertexWeight i ^ 2 * (sol.varProb h1 i a * (1 - sol.varProb h1 i a)) := by
  classical
  let f : V → D → ℝ := fun i b =>
    spec.vertexWeight i * ((if b = a then 1 else 0) - sol.varProb h1 i a)
  have h1s (i : V) : ∑ b : D, (sol.varDist h1 i b).toReal * (if b = a then (1 : ℝ) else 0) =
      sol.varProb h1 i a := by
    rw [sum_eq_single a (fun _ _ hb => by simp [hb]) (by simp)]
    simp [varProb_def]
  have hmean (i : V) : ∑ b : D, (sol.varDist h1 i b).toReal * f i b = 0 := by
    simp_rw [f, mul_left_comm ((sol.varDist h1 i _).toReal), ← mul_sum, mul_sub, sum_sub_distrib,
      ← sum_mul, sum_toReal, one_mul, h1s, sub_self, mul_zero]
  simp_rw [show ∀ σ, spec.labelWeight σ a - spec.target a = ∑ i : V, f i (σ i) from fun σ => by
      rw [CardinalitySpec.labelWeight_def, ← hcard.sum_vertexWeight_mul_varProb h1 a,
        ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by dsimp only [f]; split_ifs <;> ring,
    indepMarginalPMF]
  rw [sum_pi_mul_sum_sq_of_mean_zero _ f hmean]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [f, mul_pow, mul_left_comm ((sol.varDist h1 i _).toReal), ← mul_sum]
  congr 1
  rw [show ∑ b : D, (sol.varDist h1 i b).toReal *
        ((if b = a then (1 : ℝ) else 0) - sol.varProb h1 i a) ^ 2 =
      (1 - 2 * sol.varProb h1 i a) *
          (∑ b : D, (sol.varDist h1 i b).toReal * (if b = a then 1 else 0)) +
        sol.varProb h1 i a ^ 2 * ∑ b : D, (sol.varDist h1 i b).toReal by
      simp_rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun b _ => by split_ifs <;> ring, sum_toReal, h1s]
  ring
/-- Alphabet-size-independent Chebyshev union bound for `IsEpsBalanced` under `indepMarginalPMF`. -/
theorem prob_not_isEpsBalanced_indepMarginalPMF_le {spec : CardinalitySpec V D}
    (hcard : sol.SatisfiesCardinality spec) (h1 : 1 ≤ r) {δ : ℝ} (hδ : 0 < δ) :
    open Classical in
    ∑ σ : V → D, (sol.indepMarginalPMF h1 σ).toReal * (if ¬ spec.IsEpsBalanced δ σ then 1 else 0) ≤
      (∑ i : V, spec.vertexWeight i ^ 2) / δ ^ 2 := by
  classical
  have hunion (σ : V → D) :
      (if ¬ spec.IsEpsBalanced δ σ then (1 : ℝ) else 0) ≤
        ∑ a : D, if δ < |spec.labelWeight σ a - spec.target a| then 1 else 0 := by
    split_ifs with h
    · exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
    · obtain ⟨a, ha⟩ : ∃ a : D, δ < |spec.labelWeight σ a - spec.target a| := by
        simpa only [CardinalitySpec.isEpsBalanced_iff, not_forall, not_le] using h
      exact (ite_eq_left ha).symm.trans_le (single_le_sum
        (f := fun b : D => if δ < |spec.labelWeight σ b - spec.target b| then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) (mem_univ a))
  calc ∑ σ : V → D, (sol.indepMarginalPMF h1 σ).toReal *
          (if ¬ spec.IsEpsBalanced δ σ then 1 else 0)
      ≤ ∑ a : D, ∑ σ : V → D, (sol.indepMarginalPMF h1 σ).toReal *
          (if δ < |spec.labelWeight σ a - spec.target a| then 1 else 0) := by
        rw [sum_comm]
        exact sum_le_sum fun σ _ =>
          (mul_le_mul_of_nonneg_left (hunion σ) ENNReal.toReal_nonneg).trans_eq (mul_sum ..)
    _ ≤ ∑ a : D, (∑ σ : V → D, (sol.indepMarginalPMF h1 σ).toReal *
          (spec.labelWeight σ a - spec.target a) ^ 2) / δ ^ 2 :=
        sum_le_sum fun a _ => sum_mul_ite_le_sum_mul_sq_div (sol.indepMarginalPMF h1)
          (fun σ => spec.labelWeight σ a) (spec.target a) hδ _ fun _ h => h.le
    _ = (∑ i : V, spec.vertexWeight i ^ 2 * sol.varCatVar h1 i) / δ ^ 2 := by
        simp_rw [sol.variance_labelWeight_indepMarginalPMF hcard h1, ← sum_div]
        rw [sum_comm]
        exact congrArg (· / δ ^ 2) (sum_congr rfl fun i _ => by rw [← mul_sum, varCatVar_def])
    _ ≤ (∑ i : V, spec.vertexWeight i ^ 2) / δ ^ 2 :=
        div_le_div_of_nonneg_right (sum_le_sum fun i _ => by
          nlinarith [sol.varCatVar_le_one h1 i, sq_nonneg (spec.vertexWeight i)]) (sq_nonneg δ)
/-- General `q`-ary `CardinalityGCSP` rounding via `indepMarginalPMF`: if `∑ w_i² < δ²` and
`indepMarginalPMF` achieves expected payoff `≥ L`, there exists a `δ`-balanced integral assignment
with payoff at least `L - ((∑ w_i²) / δ²) * I.gcsp.totalWeight`. -/
theorem exists_epsBalanced_eval_ge_of_indepMarginalPMF {k : ℕ}
    (I : CardinalityGCSP V D k) (hw : I.gcsp.NonnegWeights) (hb : I.gcsp.PayoffBounded 0 1)
    (hcard : sol.SatisfiesCardinality I.cardSpec) (h1 : 1 ≤ r) {L δ : ℝ} (hδ : 0 < δ)
    (hL : L ≤ ∑ σ : V → D, (sol.indepMarginalPMF h1 σ).toReal * I.gcsp.eval σ)
    (hsmall : ∑ i : V, I.cardSpec.vertexWeight i ^ 2 < δ ^ 2) :
    ∃ σ : V → D, I.cardSpec.IsEpsBalanced δ σ ∧
      L - ((∑ i : V, I.cardSpec.vertexWeight i ^ 2) / δ ^ 2) * I.gcsp.totalWeight ≤
        I.gcsp.eval σ := by
  classical
  set μ := sol.indepMarginalPMF h1
  set η := (∑ i : V, I.cardSpec.vertexWeight i ^ 2) / δ ^ 2
  let Bal (σ : V → D) : Prop := I.cardSpec.IsEpsBalanced δ σ
  have hfail := sol.prob_not_isEpsBalanced_indepMarginalPMF_le hcard h1 hδ
  have hη : η < 1 := (div_lt_one (by positivity)).mpr hsmall
  have hsum : (∑ σ : V → D, (μ σ).toReal * (if Bal σ then 1 else 0)) +
      (∑ σ : V → D, (μ σ).toReal * (if ¬ Bal σ then 1 else 0)) = 1 := by
    simpa only [← sum_add_distrib, ← mul_add, show ∀ σ, (if Bal σ then (1 : ℝ) else 0) +
        (if ¬ Bal σ then 1 else 0) = 1 from fun σ => by split_ifs <;> norm_num, mul_one] using
      sum_toReal μ
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀, 0 < (μ σ₀).toReal ∧ Bal σ₀ := by
    by_contra hall
    push Not at hall
    linarith [sum_eq_zero (s := (univ : Finset (V → D)))
      (f := fun σ => (μ σ).toReal * (if Bal σ then 1 else 0)) fun σ _ => by
        split_ifs with h
        · rw [le_antisymm (not_lt.mp fun hgt => hall σ hgt h) ENNReal.toReal_nonneg, zero_mul]
        · exact mul_zero _]
  by_contra hcontra
  push Not at hcontra
  by_cases hpos : L - η * I.gcsp.totalWeight ≤ 0
  · linarith [hcontra σ₀ hσ₀.2, show 0 ≤ I.gcsp.eval σ₀ by
      simpa only [mul_zero] using I.gcsp.totalWeight_mul_le_eval hw hb σ₀]
  · have hsplit : ∑ σ : V → D, (μ σ).toReal * I.gcsp.eval σ <
        (∑ σ : V → D, (μ σ).toReal * (if Bal σ then 1 else 0)) * (L - η * I.gcsp.totalWeight) +
        (∑ σ : V → D, (μ σ).toReal * (if ¬ Bal σ then 1 else 0)) * I.gcsp.totalWeight := by
      simp_rw [sum_mul, ← sum_add_distrib]
      refine sum_lt_sum (fun σ _ => ?_) ⟨σ₀, mem_univ σ₀, ?_⟩
      · by_cases h : Bal σ
        · simpa only [h, not_true_eq_false, ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero] using
            mul_le_mul_of_nonneg_left (hcontra σ h).le ENNReal.toReal_nonneg
        · simpa only [h, not_false_eq_true, ↓reduceIte, mul_zero, zero_mul, zero_add, mul_one] using
            mul_le_mul_of_nonneg_left (by simpa using I.gcsp.eval_le_totalWeight_mul hw hb σ)
              ENNReal.toReal_nonneg
      · simpa only [hσ₀.2, not_true_eq_false, ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero]
          using mul_lt_mul_of_pos_left (hcontra σ₀ hσ₀.2) hσ₀.1
    have hfail_nn : 0 ≤ ∑ σ : V → D, (μ σ).toReal * (if ¬ Bal σ then 1 else 0) :=
      sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
    nlinarith [I.gcsp.totalWeight_nonneg hw]
end SeedVarianceAndCardinality
end LasserreSolution

/-! ### Non-vacuity witness -/
private example :
    ∃ (I : CardinalityGCSP (Fin 2) Bool 2) (sol : LasserreSolution (Fin 2) Bool 130 ℝ),
    I.gcsp.IsRegular2CSP ∧ I.gcsp.lasserreOpt 130 (by omega) ≤ I.gcsp.integralOpt + (1 : ℝ) / 2 ∧
    sol.SatisfiesCardinality I.cardSpec ∧
    ∃ σ : Fin 2 → Bool, I.cardSpec.IsEpsBalanced (3 / 4) σ := by
  let spec := CardinalitySpec.bisection (V := Fin 2)
  let I : CardinalityGCSP (Fin 2) Bool 2 :=
    ⟨⟨[{ scope := ![0, 1], payoff := fun x => if x 0 ≠ x 1 then 1 else 0, weight := 1 }]⟩, spec⟩
  let σ₀ : Fin 2 → Bool := fun i => decide (i.val = 0)
  let sol := LasserreSolution.ofIntegral 130 (u := (1 : ℝ)) (by simp) σ₀
  have hw : I.gcsp.NonnegWeights := by simp [WeightedGCSP.nonnegWeights_iff, I]
  have hb : I.gcsp.PayoffBounded 0 1 := (I.gcsp.payoffBounded_iff 0 1).mpr fun _ hc x => by
    rcases List.mem_singleton.mp hc
    dsimp only
    split_ifs <;> norm_num
  have hreg : I.gcsp.IsRegular2CSP := fun i => by
    fin_cases i <;> simp [I, WeightedGCSP.constraintGraphMatrix_def, WeightedGCSP.pairWeight_def]
  have hcard : sol.SatisfiesCardinality spec :=
    LasserreSolution.ofIntegral_satisfiesCardinality 130 (by simp)
      ((CardinalitySpec.isBalanced_iff spec σ₀).mpr fun a => by
        cases a <;> simp [spec, CardinalitySpec.bisection_target,
          CardinalitySpec.bisection_vertexWeight, CardinalitySpec.labelWeight_def, σ₀])
  have ht_ge : 4 * (Fintype.card Bool : ℝ) ^ 4 *
      (thresholdRank I.gcsp.constraintGraphMatrix_isHermitian
        ((1 : ℝ) ^ 2 / (2 * (Fintype.card Bool : ℝ) ^ 2)) : ℝ) / (1 : ℝ) ^ 4 ≤ (128 : ℕ) := by
    simp only [Fintype.card_bool, Nat.cast_ofNat]
    linarith [show (thresholdRank I.gcsp.constraintGraphMatrix_isHermitian
        ((1 : ℝ) ^ 2 / (2 * 2 ^ 2)) : ℝ) ≤ 2 by
      exact_mod_cast (thresholdRank_le_card I.gcsp.constraintGraphMatrix_isHermitian _).trans_eq
        (Fintype.card_fin 2)]
  obtain ⟨σ, hbal, _⟩ := sol.exists_epsBalanced_eval_ge_of_indepMarginalPMF I hw hb hcard (by omega)
    (δ := 3 / 4) (by norm_num) le_rfl
    (by norm_num [I, spec, CardinalitySpec.bisection_vertexWeight])
  exact ⟨I, sol, hreg, I.gcsp.lasserreOpt_le_integralOpt_add hw hb hreg (ε := 1) zero_lt_one
    (r := 130) (t := 128) (by omega) ht_ge, hcard, σ, hbal⟩
end Cslib.Algorithms.Optimization.SDP.Cardinality
