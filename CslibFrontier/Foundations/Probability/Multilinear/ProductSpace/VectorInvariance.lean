/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.Multilinear.ProductSpace.Hypercontractivity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import CslibFrontier.Foundations.Analysis.Calculus.Taylor
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import CslibFrontier.Foundations.Probability.FinDistMeasure
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries -- shake: keep
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic -- shake: keep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multivariate Vector-Valued Invariance Principle on Finite Product Spaces
Vector-valued multilinear invariance on finite product spaces with non-zero third moments
([Mossel2010], Theorem 4.1; together with a preceding smooth `C^3` correlated matching-Gaussian
step toward [Mossel2010], Corollary 4.3 and [Raghavendra2009Thesis], Theorem 3.2, Section 7.4),
via second-order Lindeberg replacement and `(2, 3, η)`-hypercontractivity (`Hypercontractivity`).
Whereas Mossel's Hypothesis H3 ([Mossel2010], Section 4.1, p. 20) makes all comparison variables
independent, the `MeasureEnsemble` formulation under product measure `Measure.pi` requires only
that the blocks are independent across coordinates `i`, allowing dependence within each block `i`.
## Main definitions
* `Cslib.Probability.ProductSpace.vecPolyVar`, `vecPolyInf`: formal variance and coordinate
  influence of a vector multilinear polynomial.
* `Cslib.Probability.ProductSpace.MeasureEnsemble.castDim`, `comap`: dimension reindexing and
  measure-preserving pullback for `MeasureEnsemble`.
* `Cslib.Probability.ProductSpace.MatchingGaussianFamily`: finite random-variable family on a
  `FiniteProbSpace` paired with a matching jointly-Gaussian family.
## Main results
* `Cslib.Probability.ProductSpace.abs_sub_taylorTwo_le`: second-order `C^3` Taylor remainder.
* `Cslib.Probability.ProductSpace.abs_integral_sub_integral_ensemble_le`: one-coordinate
  multivariate Lindeberg replacement step for matching-second-moment `MeasureEnsemble`s.
* `Cslib.Probability.ProductSpace.abs_integral_evalVecPoly_sub_le`,
  `abs_integral_evalVecPoly_sub_le_of_vecPolyInf_le`: `(2, 3, η)`-hypercontractive invariance
  for block-independent `MeasureEnsemble`s under `Measure.pi` (allowing within-block dependence).
* `Cslib.Probability.ProductSpace.abs_expect_sub_integral_hypercontractive_le`,
  `abs_expect_sub_integral_matchingGaussian_le`, `mossel_vector_invariance`: **[Mossel2010],
  Theorem 4.1** (generalized to block-independent `MeasureEnsemble`s under `Measure.pi`, allowing
  dependence within each block `i`, unlike Mossel's H3 which makes all comparison variables
  independent).
* `Cslib.Probability.ProductSpace.MatchingGaussianFamily.map_gauss_eq_matchingGaussian`,
  `integral_comp_evalVecPoly_eq`, `abs_expect_sub_integral_le`: law uniqueness and degree-bounded
  smooth `C^3` correlated matching-Gaussian invariance (a preceding smooth step toward
  [Mossel2010], Corollary 4.3 and [Raghavendra2009Thesis], Theorem 3.2, Section 7.4; nonsmooth
  functionals, noise-tail truncation, and CSP specialization remain open).
## References
* [E. Mossel, *Gaussian Bounds for Noise Correlation of Functions*][Mossel2010], Section 4
  (Theorem 4.1; background context: Corollary 4.3).
* [E. Mossel, R. O'Donnell, and K. Oleszkiewicz, *Noise stability of functions with low
  influences: invariance and optimality*][MosselODonnellOleszkiewicz2010], Section 3.
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Chapter 11 (Remark 11.66).
* [P. Raghavendra, *Approximating NP-hard Problems: Efficient Algorithms and their
  Limits*][Raghavendra2009Thesis], background context: Chapter 3 (Theorem 3.2), Chapter 7
  (Section 7.4).
-/

public section
open Finset MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped BigOperators ENNReal Nat RealInnerProductSpace

namespace Cslib.Probability.ProductSpace

/-! ### 1. Formal vector-valued polynomial variance and influences -/

section VecPolyStats
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ} {d : ℕ}
variable (coeff : (∀ i, Fin (m i + 1)) → Fin d → ℝ)

/-- Total formal variance `∑ r, ∑_{σ ≠ 0} coeff σ r ^ 2` of a vector multilinear polynomial. -/
def vecPolyVar : ℝ := ∑ r : Fin d, ∑ σ with σ ≠ 0, coeff σ r ^ 2
theorem vecPolyVar_eq :
    vecPolyVar coeff = ∑ r : Fin d, ∑ σ with σ ≠ 0, coeff σ r ^ 2 := by rw [vecPolyVar]
/-- Formal coordinate influence `∑ r, ∑_{σ i ≠ 0} coeff σ r ^ 2`. -/
def vecPolyInf (i : ι) : ℝ := ∑ r : Fin d, ∑ σ with σ i ≠ 0, coeff σ r ^ 2
theorem vecPolyInf_eq (i : ι) :
    vecPolyInf coeff i = ∑ r : Fin d, ∑ σ with σ i ≠ 0, coeff σ r ^ 2 := by rw [vecPolyInf]
theorem vecPolyVar_nonneg : 0 ≤ vecPolyVar coeff :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
theorem vecPolyInf_nonneg (i : ι) : 0 ≤ vecPolyInf coeff i :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
scoped grind_pattern vecPolyVar_nonneg => vecPolyVar coeff
scoped grind_pattern vecPolyInf_nonneg => vecPolyInf coeff i
@[simp, scoped grind =] theorem vecPolyVar_zero :
    vecPolyVar (0 : (∀ i, Fin (m i + 1)) → Fin d → ℝ) = 0 := by simp [vecPolyVar]
@[simp, scoped grind =] theorem vecPolyInf_zero (i : ι) :
    vecPolyInf (0 : (∀ i, Fin (m i + 1)) → Fin d → ℝ) i = 0 := by simp [vecPolyInf]

section FourierBridge
variable {Ω : ι → Type*} [∀ i, Fintype (Ω i)] {P : ∀ i, FiniteProbSpace (Ω i)}
@[simp] theorem vecPolyVar_fourierCoeff (E : ∀ i, OrthonormalBasisEnsemble (P i))
    (F : (∀ i, Ω i) → Fin d → ℝ) :
    vecPolyVar (fun σ r => fourierCoeff E (fun x => F x r) σ) =
      vecVariance (fun i => (P i).dist) F :=
  sum_congr rfl fun r _ => (variance_eq_sum_fourierCoeff_sq E (fun x => F x r)).symm
@[simp] theorem vecPolyInf_fourierCoeff (E : ∀ i, OrthonormalBasisEnsemble (P i))
    (F : (∀ i, Ω i) → Fin d → ℝ) (i : ι) :
    vecPolyInf (fun σ r => fourierCoeff E (fun x => F x r) σ) i =
      vecInfluence (fun j => (P j).dist) i F :=
  sum_congr rfl fun r _ => (influence_eq_sum_fourierCoeff E i (fun x => F x r)).symm
end FourierBridge
theorem sum_vecPolyInf (coeff : (∀ i, Fin (m i + 1)) → Fin d → ℝ) :
    ∑ i, vecPolyInf coeff i = ∑ r : Fin d, ∑ σ, (multiDeg σ : ℝ) * coeff σ r ^ 2 := by
  simp only [vecPolyInf]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  simp only [sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun σ _ => by simp only [← sum_filter, sum_const, nsmul_eq_mul, multiDeg,
    multiSupport]
theorem sum_vecPolyInf_le {k : ℕ} {coeff : (∀ i, Fin (m i + 1)) → Fin d → ℝ}
    (hdeg : ∀ σ r, k < multiDeg σ → coeff σ r = 0) :
    ∑ i, vecPolyInf coeff i ≤ (k : ℝ) * vecPolyVar coeff := by
  rw [sum_vecPolyInf, vecPolyVar, mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [mul_sum, sum_filter]
  refine sum_le_sum fun σ _ => ?_
  by_cases h0 : σ = 0
  · simp [h0]
  · rw [ite_eq_left h0]
    by_cases hk : multiDeg σ ≤ k
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (sq_nonneg _)
    · simp [hdeg σ r (not_le.mp hk)]
theorem sum_vecPolyInf_rpow_three_halves_le {k : ℕ} {coeff : (∀ i, Fin (m i + 1)) → Fin d → ℝ}
    (hdeg : ∀ σ r, k < multiDeg σ → coeff σ r = 0) {τ : ℝ}
    (hinf : ∀ i, vecPolyInf coeff i ≤ τ) :
    ∑ i, vecPolyInf coeff i ^ ((3 : ℝ) / 2) ≤ (k : ℝ) * vecPolyVar coeff * √τ := by
  have hterm (i : ι) : vecPolyInf coeff i ^ ((3 : ℝ) / 2) ≤ √τ * vecPolyInf coeff i := by
    have hnn := vecPolyInf_nonneg coeff i
    rw [show ((3 : ℝ) / 2) = 1 / 2 + 1 by norm_num, Real.rpow_add' hnn (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hinf i)) hnn
  exact (((sum_le_sum fun i _ => hterm i).trans_eq (mul_sum univ _ _).symm).trans
    (mul_le_mul_of_nonneg_left (sum_vecPolyInf_le hdeg) (Real.sqrt_nonneg τ))).trans_eq (by ring)

/-- Cauchy-Schwarz inequality `∑ r, |v r| ≤ √d * √(∑ r, v r ^ 2)` on `Fin d → ℝ`. -/
theorem sum_abs_le_sqrt_sum_sq {d : ℕ} (v : Fin d → ℝ) :
    ∑ r : Fin d, |v r| ≤ √(d : ℝ) * √(∑ r : Fin d, v r ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin d)) (fun _ => (1 : ℝ)) (|v ·|)
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    sq_abs] at hcs
  exact (Real.le_sqrt_of_sq_le hcs).trans_eq (Real.sqrt_mul (Nat.cast_nonneg d) _)
end VecPolyStats

/-! ### 2. Multivariate `C^3` Taylor remainder and cubic growth on `Fin d → ℝ` -/

section MultivariateTaylor
private theorem mul_three_le_sum_cube {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    3 * (a * b * c) ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  nlinarith [mul_nonneg (add_nonneg (add_nonneg ha hb) hc)
    (add_nonneg (add_nonneg (sq_nonneg (a - b)) (sq_nonneg (b - c))) (sq_nonneg (c - a)))]
private theorem nonneg_of_abs_iteratedFDeriv_three_le {d : ℕ} (hd : 0 < d) {ψ : (Fin d → ℝ) → ℝ}
    {B : ℝ} (hB : ∀ z r₁ r₂ r₃,
      |iteratedFDeriv ℝ 3 ψ z ![Pi.single r₁ 1, Pi.single r₂ 1, Pi.single r₃ 1]| ≤ B) :
    0 ≤ B :=
  (abs_nonneg _).trans (hB 0 ⟨0, hd⟩ ⟨0, hd⟩ ⟨0, hd⟩)

/-- The `k`-th derivative of `t ↦ ψ (x + t • y)` equals
`iteratedFDeriv ℝ k ψ (x + t • y) (fun _ => y)`. -/
theorem iteratedDeriv_comp_add_smul {d : ℕ} {ψ : (Fin d → ℝ) → ℝ} {n k : ℕ}
    (hψ : ContDiff ℝ n ψ) (hk : k ≤ n) (x y : Fin d → ℝ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ => ψ (x + s • y)) t =
      iteratedFDeriv ℝ k ψ (x + t • y) fun _ => y := by
  let g : ℝ →ᴬ[ℝ] (Fin d → ℝ) :=
    { toFun := fun s => x + s • y
      linear := (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) y).toLinearMap
      map_vadd' := fun p v => (add_smul v p y).symm ▸ (add_left_comm (v • y) x (p • y)).symm
      cont := by fun_prop }
  have h1 := ((contDiffOn_univ.mpr hψ).ftaylorSeriesWithin uniqueDiffOn_univ
    |>.comp_continuousAffineMap g).mono (t := Set.univ) (fun _ _ => Set.mem_univ _)
    |>.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := k) (by exact_mod_cast hk)
    uniqueDiffOn_univ (Set.mem_univ t)
  rw [iteratedFDerivWithin_univ, ftaylorSeriesWithin_univ] at h1
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change (iteratedFDeriv ℝ k (ψ ∘ g) t) (fun _ => 1) = _
  rw [← h1]
  simp [g, ftaylorSeries]
theorem abs_iteratedFDeriv_three_single_le_norm {d : ℕ} {ψ : (Fin d → ℝ) → ℝ} {B : ℝ}
    (z : Fin d → ℝ) (hB : ‖iteratedFDeriv ℝ 3 ψ z‖ ≤ B) (r₁ r₂ r₃ : Fin d) :
    |iteratedFDeriv ℝ 3 ψ z ![Pi.single r₁ 1, Pi.single r₂ 1, Pi.single r₃ 1]| ≤ B := by
  have h1 := (iteratedFDeriv ℝ 3 ψ z).le_opNorm ![Pi.single r₁ 1, Pi.single r₂ 1, Pi.single r₃ 1]
  simp only [Real.norm_eq_abs, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.norm_single, norm_one, mul_one] at h1
  exact h1.trans hB
private theorem multilinear_map_update_sum_smul {k d : ℕ} {κ : Type*}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin d → ℝ) ℝ)
    (v : Fin k → Fin d → ℝ) (j : Fin k) (s : Finset κ) (c : κ → ℝ) (u : κ → Fin d → ℝ) :
    M (Function.update v j (∑ a ∈ s, c a • u a)) =
      ∑ a ∈ s, c a * M (Function.update v j (u a)) := by
  change M.toMultilinearMap (Function.update v j (∑ a ∈ s, c a • u a)) = _
  rw [M.toMultilinearMap.map_update_sum]
  exact sum_congr rfl fun a _ =>
    (M.toMultilinearMap.map_update_smul _ _ _ _).trans (smul_eq_mul _ _)
private theorem trilinear_apply_diag {d : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => Fin d → ℝ) ℝ) (y : Fin d → ℝ) :
    M (fun _ => y) = ∑ r₁ : Fin d, ∑ r₂ : Fin d, ∑ r₃ : Fin d,
      y r₁ * y r₂ * y r₃ * M ![Pi.single r₁ 1, Pi.single r₂ 1, Pi.single r₃ 1] := by
  have hexp (v : Fin 3 → Fin d → ℝ) (j : Fin 3) :
      M v = ∑ r : Fin d, v j r * M (Function.update v j (Pi.single r 1)) := by
    conv_lhs => rw [← Function.update_eq_self j v, show v j = ∑ r : Fin d, v j r • Pi.single r 1
      from funext fun r => by simp [Pi.single_apply]]
    exact multilinear_map_update_sum_smul M v j univ (fun r => v j r) (fun r => Pi.single r 1)
  rw [hexp (fun _ => y) 0]
  refine sum_congr rfl fun r₁ _ => ?_
  rw [hexp _ 1, mul_sum]
  refine sum_congr rfl fun r₂ _ => ?_
  rw [hexp _ 2, mul_sum, mul_sum]
  refine sum_congr rfl fun r₃ _ => ?_
  have hvec : Function.update (Function.update (Function.update (fun _ : Fin 3 => y) 0
      (Pi.single r₁ 1)) 1 (Pi.single r₂ 1)) 2 (Pi.single r₃ 1) =
      ![Pi.single r₁ 1, Pi.single r₂ 1, Pi.single r₃ 1] := funext fun i => by fin_cases i <;> rfl
  rw [show Function.update (fun _ : Fin 3 => y) 0 (Pi.single r₁ 1) 1 = y from rfl,
    show Function.update (Function.update (fun _ : Fin 3 => y) 0 (Pi.single r₁ 1)) 1
      (Pi.single r₂ 1) 2 = y from rfl, hvec]
  ring

/-- **Second-order multivariate Taylor remainder bound on `Fin d → ℝ`**:
`|ψ (x + y) - (ψ x + Dψ x [y] + (1 / 2) * D²ψ x [y, y])| ≤ (B / 6) * ∑ |y r₁ y r₂ y r₃|`. -/
theorem abs_sub_taylorTwo_le {d : ℕ} {ψ : (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ 3 ψ) {B : ℝ}
    (hB : ∀ z r₁ r₂ r₃,
      |iteratedFDeriv ℝ 3 ψ z ![Pi.single r₁ 1, Pi.single r₂ 1, Pi.single r₃ 1]| ≤ B)
    (x y : Fin d → ℝ) :
    |ψ (x + y) - (ψ x + iteratedFDeriv ℝ 1 ψ x (fun _ => y) +
        (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 ψ x (fun _ => y))| ≤
      B / 6 * ∑ r₁ : Fin d, ∑ r₂ : Fin d, ∑ r₃ : Fin d, |y r₁| * |y r₂| * |y r₃| := by
  let g : ℝ → ℝ := fun s => ψ (x + s • y)
  have hg3 (s : ℝ) : |iteratedDeriv (2 + 1) g s| ≤
      B * ∑ r₁ : Fin d, ∑ r₂ : Fin d, ∑ r₃ : Fin d, |y r₁| * |y r₂| * |y r₃| := by
    rw [iteratedDeriv_comp_add_smul hψ le_rfl x y s, trilinear_apply_diag, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r₁ _ => ?_)
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r₂ _ => ?_)
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r₃ _ => ?_)
    rw [abs_mul, abs_mul, abs_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB (x + s • y) r₁ r₂ r₃) (by positivity)
  have hg : ContDiff ℝ (2 + 1 : ℕ) g :=
    hψ.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have htay := Cslib.ForMathlib.abs_sub_sum_iteratedDeriv_le hg hg3 0 1
  have hsum : ∑ j ∈ range 3, iteratedDeriv j g 0 * (1 : ℝ) ^ j / (j ! : ℝ) =
      ψ x + iteratedFDeriv ℝ 1 ψ x (fun _ => y) +
        (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 ψ x (fun _ => y) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, one_pow, mul_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      div_one, show iteratedDeriv 0 g 0 = ψ x by simp [g],
      show iteratedDeriv 1 g 0 = iteratedFDeriv ℝ 1 ψ x (fun _ => y) by
        simpa using iteratedDeriv_comp_add_smul hψ (by decide : 1 ≤ 3) x y 0,
      show iteratedDeriv 2 g 0 = iteratedFDeriv ℝ 2 ψ x (fun _ => y) by
        simpa using iteratedDeriv_comp_add_smul hψ (by decide : 2 ≤ 3) x y 0]
    ring
  rw [show g (0 + 1) = ψ (x + y) by simp [g], show ((2 + 1)! : ℝ) = 6 by norm_num, abs_one,
    one_pow, mul_one, hsum] at htay
  exact htay.trans_eq (by ring)
private theorem norm_pow_three_le_sum_cube {d : ℕ} (y : Fin d → ℝ) :
    ‖y‖ ^ 3 ≤ ∑ r : Fin d, |y r| ^ 3 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Subsingleton.elim y 0, norm_zero]
    simp
  · have hne : (univ : Finset (Fin d)).Nonempty :=
      univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)
    obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_sup' hne fun r => ‖y r‖₊
    rw [Pi.norm_def, ← Finset.sup'_eq_sup hne, hr₀]
    exact single_le_sum (f := fun r => |y r| ^ 3) (fun _ _ => by positivity) (mem_univ r₀)
private theorem sum_abs_triple_le {d : ℕ} (y : Fin d → ℝ) :
    ∑ r₁ : Fin d, ∑ r₂ : Fin d, ∑ r₃ : Fin d, |y r₁| * |y r₂| * |y r₃| ≤
      (d : ℝ) ^ 2 * ∑ r : Fin d, |y r| ^ 3 := by
  have hle : ∑ r₁ : Fin d, ∑ r₂ : Fin d, ∑ r₃ : Fin d, 3 * (|y r₁| * |y r₂| * |y r₃|) ≤
      ∑ r₁ : Fin d, ∑ r₂ : Fin d, ∑ r₃ : Fin d, (|y r₁| ^ 3 + |y r₂| ^ 3 + |y r₃| ^ 3) :=
    sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
      mul_three_le_sum_cube (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
  have h3 : 3 * ∑ r₁ : Fin d, ∑ r₂ : Fin d, ∑ r₃ : Fin d, |y r₁| * |y r₂| * |y r₃| ≤
      3 * ((d : ℝ) ^ 2 * ∑ r : Fin d, |y r| ^ 3) := by
    rw [show 3 * ∑ r₁, ∑ r₂, ∑ r₃, |y r₁| * |y r₂| * |y r₃| =
      ∑ r₁, ∑ r₂, ∑ r₃, 3 * (|y r₁| * |y r₂| * |y r₃|) by simp only [mul_sum]]
    exact hle.trans_eq (by
      simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
      ring)
  linarith

/-- Cubic growth bound for `C^3` functions on `Fin d → ℝ` with bounded third partial derivatives. -/
theorem exists_abs_le_mul_one_add_sum_cube {d : ℕ} {ψ : (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ 3 ψ)
    {B : ℝ}
    (hB : ∀ z r₁ r₂ r₃,
      |iteratedFDeriv ℝ 3 ψ z ![Pi.single r₁ 1, Pi.single r₂ 1, Pi.single r₃ 1]| ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : Fin d → ℝ, |ψ y| ≤ K * (1 + ∑ r : Fin d, |y r| ^ 3) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨|ψ 0|, abs_nonneg _, fun y => by simp [Subsingleton.elim y 0]⟩
  have hB0 : 0 ≤ B := nonneg_of_abs_iteratedFDeriv_three_le hd hB
  let L₁ := iteratedFDeriv ℝ 1 ψ 0
  let L₂ := iteratedFDeriv ℝ 2 ψ 0
  refine ⟨|ψ 0| + ‖L₁‖ + ‖L₂‖ + B / 6 * (d : ℝ) ^ 2 + 1, by positivity, fun y => ?_⟩
  let S := 1 + ∑ r : Fin d, |y r| ^ 3
  have hS : 1 ≤ S := le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)
  have hnorm_le : ‖y‖ ^ 3 ≤ S := (norm_pow_three_le_sum_cube y).trans (by linarith)
  have hpow1 : ‖y‖ ≤ S := by
    rcases le_total ‖y‖ 1 with h | h <;>
      nlinarith [norm_nonneg y, sq_nonneg ‖y‖, mul_le_mul_of_nonneg_left h (norm_nonneg y)]
  have hpow2 : ‖y‖ ^ 2 ≤ S := by
    rcases le_total ‖y‖ 1 with h | h <;> nlinarith [norm_nonneg y, sq_nonneg ‖y‖]
  have h1 : |L₁ (fun _ => y)| ≤ ‖L₁‖ * S := by
    have h := L₁.le_opNorm (fun _ => y)
    simp only [Real.norm_eq_abs, Fin.prod_univ_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left hpow1 (norm_nonneg _))
  have h2 : |(1 / 2 : ℝ) * L₂ (fun _ => y)| ≤ ‖L₂‖ * S := by
    have h := L₂.le_opNorm (fun _ => y)
    simp only [Real.norm_eq_abs, Fin.prod_univ_two, ← sq] at h
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith [mul_le_mul_of_nonneg_left hpow2 (norm_nonneg L₂),
      mul_nonneg (norm_nonneg L₂) (sq_nonneg ‖y‖)]
  let T := ψ 0 + L₁ (fun _ => y) + (1 / 2 : ℝ) * L₂ fun _ => y
  nlinarith [mul_le_mul_of_nonneg_left (sum_abs_triple_le y) (by positivity : 0 ≤ B / 6),
    show |ψ y - T| ≤ B / 6 * ∑ r₁, ∑ r₂, ∑ r₃, |y r₁| * |y r₂| * |y r₃| by
      simpa only [zero_add] using abs_sub_taylorTwo_le hψ hB 0 y,
    show |ψ y| ≤ |ψ y - T| + |T| by simpa only [sub_add_cancel] using abs_add_le (ψ y - T) T,
    abs_nonneg (ψ 0), mul_nonneg (by positivity : 0 ≤ B / 6) (sq_nonneg (d : ℝ)),
    abs_add_le (ψ 0 + L₁ (fun _ => y)) ((1 / 2 : ℝ) * L₂ (fun _ => y)),
    abs_add_le (ψ 0) (L₁ (fun _ => y))]
end MultivariateTaylor

/-! ### 3. Dimension reindexing and coupled-product Lindeberg invariance -/

section MeasureEnsembleOps
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (E : MeasureEnsemble Ω μ)

/-- Reindex a `MeasureEnsemble` along a dimension equality `h : E.dim = m`. -/
@[expose] def MeasureEnsemble.castDim {m : ℕ} (h : E.dim = m) : MeasureEnsemble Ω μ where
  dim := m
  basis := fun j ω => E.basis (j.cast (congrArg (· + 1) h.symm)) ω
  basis_zero ω := E.basis_zero ω
  measurable j := E.measurable _
  memLp_two j := E.memLp_two _
  orthonormal j k := by
    rw [E.orthonormal]
    exact if_congr (by simp [Fin.ext_iff]) rfl rfl
@[simp, scoped grind =] theorem MeasureEnsemble.castDim_dim {m : ℕ} (h : E.dim = m) :
    (E.castDim h).dim = m := rfl
@[simp, scoped grind =] theorem MeasureEnsemble.castDim_basis {m : ℕ} (h : E.dim = m)
    (j : Fin (m + 1)) (ω : Ω) :
    (E.castDim h).basis j ω = E.basis (j.cast (congrArg (· + 1) h.symm)) ω := rfl
theorem MeasureEnsemble.isHypercontractive_castDim {m : ℕ} (h : E.dim = m) {p q η : ℝ}
    (hhyp : E.IsHypercontractive p q η) : (E.castDim h).IsHypercontractive p q η := by
  subst h
  simpa [MeasureEnsemble.castDim] using hhyp

/-- Pull back a `MeasureEnsemble` along a measure-preserving map `f`. -/
@[expose] def MeasureEnsemble.comap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ρ₁ : Measure X} {ρ₂ : Measure Y} (F : MeasureEnsemble Y ρ₂) (f : X → Y)
    (hf : MeasurePreserving f ρ₁ ρ₂) : MeasureEnsemble X ρ₁ where
  dim := F.dim
  basis j x := F.basis j (f x)
  basis_zero x := F.basis_zero (f x)
  measurable j := (F.measurable j).comp hf.measurable
  memLp_two j := (F.memLp_two j).comp_measurePreserving hf
  orthonormal j k := by
    have h := integral_map (μ := ρ₁) hf.measurable.aemeasurable
      (f := fun y => F.basis j y * F.basis k y)
      ((F.measurable j).mul (F.measurable k)).aestronglyMeasurable
    rw [hf.map_eq] at h
    exact h.symm.trans (F.orthonormal j k)
@[simp, scoped grind =] theorem MeasureEnsemble.comap_dim {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {ρ₁ : Measure X} {ρ₂ : Measure Y} (F : MeasureEnsemble Y ρ₂)
    (f : X → Y) (hf : MeasurePreserving f ρ₁ ρ₂) : (F.comap f hf).dim = F.dim := rfl
@[simp, scoped grind =] theorem MeasureEnsemble.comap_basis {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {ρ₁ : Measure X} {ρ₂ : Measure Y} (F : MeasureEnsemble Y ρ₂)
    (f : X → Y) (hf : MeasurePreserving f ρ₁ ρ₂) (j : Fin (F.dim + 1)) (x : X) :
    (F.comap f hf).basis j x = F.basis j (f x) := rfl
theorem MeasureEnsemble.isHypercontractive_comap {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {ρ₁ : Measure X} {ρ₂ : Measure Y} (F : MeasureEnsemble Y ρ₂) (f : X → Y)
    (hf : MeasurePreserving f ρ₁ ρ₂) {p q η : ℝ} (hhyp : F.IsHypercontractive p q η) :
    (F.comap f hf).IsHypercontractive p q η := by
  intro c
  have hq := hf.lintegral_comp (f := fun y => ENNReal.ofReal |c 0 + η * ∑ j : Fin F.dim,
      c j.succ * F.basis j.succ y| ^ q) ((ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp (measurable_const.add (measurable_const.mul
          (Finset.measurable_sum _ fun _ _ =>
            measurable_const.mul (F.measurable _)))))).pow_const q)
  have hp := hf.lintegral_comp (f := fun y => ENNReal.ofReal |∑ j : Fin (F.dim + 1),
      c j * F.basis j y| ^ p) ((ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
        (Finset.measurable_sum _ fun _ _ => measurable_const.mul (F.measurable _)))).pow_const p)
  exact (congrArg (· ^ q⁻¹) hq).trans_le ((hhyp c).trans_eq (congrArg (· ^ p⁻¹) hp.symm))

/-- Any non-trivial `(2, 3, η)`-hypercontractive `MeasureEnsemble` on a probability space satisfies
`η ≤ 1`. -/
theorem MeasureEnsemble.le_one_of_isHypercontractive [IsProbabilityMeasure μ] (hd : 0 < E.dim)
    {η : ℝ} (hhyp : E.IsHypercontractive 2 3 η) : η ≤ 1 := by
  let j₀ : Fin E.dim := ⟨0, hd⟩
  have hmeas : AEStronglyMeasurable (E.basis j₀.succ) μ :=
    (E.measurable j₀.succ).aestronglyMeasurable
  have hL : (∫⁻ ω, ENNReal.ofReal |η * E.basis j₀.succ ω| ^ (3 : ℝ) ∂μ) ^ (3 : ℝ)⁻¹ =
      ENNReal.ofReal |η| * eLpNorm (E.basis j₀.succ) 3 μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas,
      ENNReal.toReal_ofNat, one_div,
      show (fun ω => ENNReal.ofReal |η * E.basis j₀.succ ω| ^ (3 : ℝ)) =
        fun ω => ENNReal.ofReal |η| ^ (3 : ℝ) * ENNReal.ofReal |E.basis j₀.succ ω| ^ (3 : ℝ) from
          funext fun _ => by rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg η),
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)],
      lintegral_const_mul' (ENNReal.ofReal |η| ^ (3 : ℝ)) _ (ENNReal.rpow_ne_top_of_nonneg
        (by norm_num) ENNReal.ofReal_ne_top), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, mul_inv_cancel₀ three_ne_zero, ENNReal.rpow_one]
    simp_rw [Real.eNorm_eq_ofReal_abs]
  have hR : (∫⁻ ω, ENNReal.ofReal |E.basis j₀.succ ω| ^ (2 : ℝ) ∂μ) ^ (2 : ℝ)⁻¹ =
      eLpNorm (E.basis j₀.succ) 2 μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas,
      ENNReal.toReal_ofNat, one_div]
    simp_rw [Real.eNorm_eq_ofReal_abs]
  have h2eq : eLpNorm (E.basis j₀.succ) 2 μ = 1 := hR ▸ (congrArg (· ^ (2 : ℝ)⁻¹) <| by
    rw [show (fun ω => ENNReal.ofReal |E.basis j₀.succ ω| ^ (2 : ℝ)) =
        fun ω => ENNReal.ofReal (E.basis j₀.succ ω * E.basis j₀.succ ω) from funext fun _ => by
          rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs, sq],
      ← ofReal_integral_eq_lintegral_ofReal (f := fun ω => E.basis j₀.succ ω * E.basis j₀.succ ω)
        ((E.memLp_two _).integrable_mul (E.memLp_two _)) (ae_of_all _ fun _ => mul_self_nonneg _),
      E.orthonormal]
    simp).trans (ENNReal.one_rpow _)
  have hc := hhyp (Pi.single j₀.succ 1)
  simp only [Pi.single_eq_of_ne (Fin.succ_ne_zero j₀).symm, zero_add, Pi.single_apply, ite_mul,
    one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte, Fin.succ_inj] at hc
  rw [hL, hR, h2eq] at hc
  have h1 := (mul_le_mul' le_rfl (h2eq ▸ eLpNorm_le_eLpNorm_of_exponent_le
    (by norm_num : (2 : ℝ≥0∞) ≤ 3))).trans hc
  exact (le_abs_self η).trans <| (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp (by
    simpa only [mul_one, ENNReal.ofReal_one] using h1)
end MeasureEnsembleOps

section Lindeberg
private theorem integral_triple_sum {α : Type*} [MeasurableSpace α] {μ : Measure α} {d : ℕ}
    (F : Fin d → Fin d → Fin d → α → ℝ) (hF : ∀ r₁ r₂ r₃, Integrable (F r₁ r₂ r₃) μ) :
    ∫ x, ∑ r₁ : Fin d, ∑ r₂ : Fin d, ∑ r₃ : Fin d, F r₁ r₂ r₃ x ∂μ =
      ∑ r₁ : Fin d, ∑ r₂ : Fin d, ∑ r₃ : Fin d, ∫ x, F r₁ r₂ r₃ x ∂μ :=
  (integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    integrable_finsetSum _ fun _ _ => hF _ _ _).trans (sum_congr rfl fun r₁ _ =>
      (integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => hF r₁ _ _).trans
        (sum_congr rfl fun r₂ _ => integral_finsetSum _ fun _ _ => hF r₁ r₂ _))
private theorem integral_taylorTwo_ensemble {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (E : MeasureEnsemble Ω μ) {d : ℕ} (ψ : (Fin d → ℝ) → ℝ)
    (x₀ : Fin d → ℝ) (dvec : Fin E.dim → Fin d → ℝ) :
    let y : Ω → Fin d → ℝ := fun ω => ∑ a : Fin E.dim, E.basis a.succ ω • dvec a
    Integrable (fun ω => ψ x₀ + iteratedFDeriv ℝ 1 ψ x₀ (fun _ => y ω) +
        (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 ψ x₀ (fun _ => y ω)) μ ∧
    ∫ ω, (ψ x₀ + iteratedFDeriv ℝ 1 ψ x₀ (fun _ => y ω) +
        (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 ψ x₀ (fun _ => y ω)) ∂μ =
      ψ x₀ + (1 / 2 : ℝ) * ∑ a : Fin E.dim, iteratedFDeriv ℝ 2 ψ x₀ ![dvec a, dvec a] := by
  intro y
  let L₁ := iteratedFDeriv ℝ 1 ψ x₀
  let L₂ := iteratedFDeriv ℝ 2 ψ x₀
  have h1 ω : L₁ (fun _ => y ω) = ∑ a, E.basis a.succ ω * L₁ ![dvec a] :=
    (show (fun _ : Fin 1 => y ω) = Function.update (fun _ : Fin 1 => y ω) 0 (y ω) from
      funext fun i => (Fin.eq_zero i).symm ▸ rfl) ▸ (multilinear_map_update_sum_smul ..).trans
      (sum_congr rfl fun _ _ => congrArg (_ * L₁ ·) (funext fun i => (Fin.eq_zero i).symm ▸ rfl))
  have h2 ω : L₂ (fun _ => y ω) = ∑ a, ∑ b, (E.basis a.succ ω * E.basis b.succ ω) *
      L₂ ![dvec a, dvec b] := by
    rw [show (fun _ : Fin 2 => y ω) = Function.update (fun _ : Fin 2 => y ω) 0 (y ω) from
      funext fun i => by fin_cases i <;> rfl, multilinear_map_update_sum_smul]
    refine sum_congr rfl fun a _ => ?_
    rw [show Function.update (fun _ : Fin 2 => y ω) 0 (dvec a) =
        Function.update ![dvec a, y ω] 1 (y ω) from funext fun i => by fin_cases i <;> rfl,
      multilinear_map_update_sum_smul, mul_sum]
    exact sum_congr rfl fun b _ => (mul_assoc (E.basis a.succ ω) (E.basis b.succ ω) _).symm.trans
      (congrArg (fun v => E.basis a.succ ω * E.basis b.succ ω * L₂ v)
        (funext fun i => by fin_cases i <;> rfl))
  have hi1 a := ((E.memLp_two a.succ).integrable one_le_two).mul_const (L₁ ![dvec a])
  have hi2 a b : Integrable (fun x => E.basis a.succ x * E.basis b.succ x * L₂ ![dvec a, dvec b])
      μ := ((E.memLp_two a.succ).integrable_mul (E.memLp_two b.succ)).mul_const _
  have hint1 : Integrable (fun ω => L₁ (fun _ => y ω)) μ :=
    (funext h1).symm ▸ integrable_finsetSum _ fun a _ => hi1 a
  have hint2 : Integrable (fun ω => (1 / 2 : ℝ) * L₂ (fun _ => y ω)) μ :=
    (funext fun ω => congrArg _ (h2 ω)).symm ▸ (integrable_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun b _ => hi2 a b).const_mul _
  refine ⟨((integrable_const _).add hint1).add hint2, ?_⟩
  change ∫ ω, (ψ x₀ + L₁ (fun _ => y ω) + (1 / 2 : ℝ) * L₂ (fun _ => y ω)) ∂μ = _
  rw [integral_add (f := fun ω => ψ x₀ + L₁ (fun _ => y ω)) ((integrable_const _).add hint1) hint2,
    integral_add (f := fun _ => ψ x₀) (integrable_const _) hint1, integral_const,
    integral_const_mul]
  simp_rw [h1, h2]
  rw [integral_finsetSum _ fun a _ => hi1 a, integral_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun b _ => hi2 a b,
    sum_eq_zero fun a _ => by rw [integral_mul_const, show ∫ ω, E.basis a.succ ω ∂μ = 0 by
      simpa [E.basis_zero, Fin.succ_ne_zero] using E.orthonormal a.succ 0, zero_mul],
    sum_congr rfl fun a _ => show (∫ ω, ∑ b, E.basis a.succ ω * E.basis b.succ ω *
        L₂ ![dvec a, dvec b] ∂μ) = L₂ ![dvec a, dvec a] by
      rw [integral_finsetSum _ fun b _ => hi2 a b]
      simp_rw [integral_mul_const, E.orthonormal, Fin.succ_inj]
      simp]
  simp [L₂]
private theorem abs_integral_sub_taylorTwo_ensemble_le {X : Type*} [MeasurableSpace X]
    {ρ : Measure X} [IsProbabilityMeasure ρ] {m d : ℕ} (H : MeasureEnsemble X ρ) (hH : H.dim = m)
    {ψ : (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ 3 ψ) {B : ℝ}
    (hB : ∀ z r₁ r₂ r₃,
      |iteratedFDeriv ℝ 3 ψ z ![Pi.single r₁ 1, Pi.single r₂ 1, Pi.single r₃ 1]| ≤ B)
    (x₀ : Fin d → ℝ) (dvec : Fin m → Fin d → ℝ)
    (ht3 : ∀ r₁ r₂ r₃, Integrable (fun ω =>
      |∑ a : Fin m, (H.castDim hH).basis a.succ ω * dvec a r₁| *
      |∑ a : Fin m, (H.castDim hH).basis a.succ ω * dvec a r₂| *
      |∑ a : Fin m, (H.castDim hH).basis a.succ ω * dvec a r₃|) ρ) :
    |∫ ω, ψ (x₀ + ∑ a : Fin m, (H.castDim hH).basis a.succ ω • dvec a) ∂ρ -
      (ψ x₀ + (1 / 2 : ℝ) * ∑ a : Fin m, iteratedFDeriv ℝ 2 ψ x₀ ![dvec a, dvec a])| ≤
      B / 6 * ∑ r₁ : Fin d, ∑ r₂ : Fin d, ∑ r₃ : Fin d,
        ∫ ω, |∑ a : Fin m, (H.castDim hH).basis a.succ ω * dvec a r₁| *
          |∑ a : Fin m, (H.castDim hH).basis a.succ ω * dvec a r₂| *
          |∑ a : Fin m, (H.castDim hH).basis a.succ ω * dvec a r₃| ∂ρ := by
  let y ω := ∑ a : Fin m, (H.castDim hH).basis a.succ ω • dvec a
  let T ω := ψ x₀ + iteratedFDeriv ℝ 1 ψ x₀ (fun _ => y ω) +
    (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 ψ x₀ (fun _ => y ω)
  have hT := integral_taylorTwo_ensemble (H.castDim hH) ψ x₀ dvec
  have hT1 : Integrable T ρ := hT.1
  have hT2 : ∫ ω, T ω ∂ρ = ψ x₀ + (1 / 2 : ℝ) * ∑ a : Fin m,
      iteratedFDeriv ℝ 2 ψ x₀ ![dvec a, dvec a] := hT.2
  have hy_m : Measurable y := Finset.measurable_sum _ fun a _ =>
    ((H.castDim hH).measurable a.succ).smul_const (dvec a)
  have hyt r₁ r₂ r₃ : Integrable (fun ω => |y ω r₁| * |y ω r₂| * |y ω r₃|) ρ := by
    simpa only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using ht3 r₁ r₂ r₃
  have hdom : Integrable (fun ω => B / 6 * ∑ r₁ : Fin d, ∑ r₂ : Fin d, ∑ r₃ : Fin d,
      |y ω r₁| * |y ω r₂| * |y ω r₃|) ρ :=
    (integrable_finsetSum univ fun r₁ _ => integrable_finsetSum univ fun r₂ _ =>
      integrable_finsetSum univ fun r₃ _ => hyt r₁ r₂ r₃).const_mul (B / 6)
  have hRint : Integrable (fun ω => ψ (x₀ + y ω) - T ω) ρ := hdom.mono'
    ((hψ.continuous.measurable.comp (measurable_const.add hy_m)).sub
      ((measurable_const.add ((iteratedFDeriv ℝ 1 ψ x₀).cont.measurable.comp
        (measurable_pi_iff.mpr fun _ => hy_m))).add (measurable_const.mul
        ((iteratedFDeriv ℝ 2 ψ x₀).cont.measurable.comp
          (measurable_pi_iff.mpr fun _ => hy_m))))).aestronglyMeasurable
    (ae_of_all _ fun ω => by simpa [T, Real.norm_eq_abs] using abs_sub_taylorTwo_le hψ hB x₀ (y ω))
  have hsub : ∫ ω, ψ (x₀ + y ω) ∂ρ - (ψ x₀ + (1 / 2 : ℝ) * ∑ a : Fin m,
      iteratedFDeriv ℝ 2 ψ x₀ ![dvec a, dvec a]) = ∫ ω, (ψ (x₀ + y ω) - T ω) ∂ρ := by
    rw [← hT2, ← integral_sub (hT1.add hRint |>.congr (ae_of_all _ fun _ => by
      simp only [Pi.add_apply, add_sub_cancel])) hT1]
  refine hsub ▸ abs_integral_le_integral_abs.trans ((integral_mono hRint.abs hdom fun ω =>
    abs_sub_taylorTwo_le hψ hB x₀ (y ω)).trans_eq ?_)
  rw [integral_const_mul, integral_triple_sum _ hyt]
  simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- **One-coordinate multivariate Lindeberg replacement step**: for any two `MeasureEnsemble`s
of the same dimension `m` and `C^3` test function `ψ` with third partials bounded by `B`, the
expectation difference along `x₀ + ∑ a, χ_a • dvec a` is bounded by the sum of third moments. -/
theorem abs_integral_sub_integral_ensemble_le {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {m d : ℕ} (E : MeasureEnsemble Ω μ) (G : MeasureEnsemble Ω' ν)
    (hE : E.dim = m) (hG : G.dim = m) {ψ : (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ 3 ψ) {B : ℝ}
    (hB : ∀ z r₁ r₂ r₃,
      |iteratedFDeriv ℝ 3 ψ z ![Pi.single r₁ 1, Pi.single r₂ 1, Pi.single r₃ 1]| ≤ B)
    (x₀ : Fin d → ℝ) (dvec : Fin m → Fin d → ℝ)
    (htE : ∀ r₁ r₂ r₃, Integrable (fun ω =>
      |∑ a : Fin m, (E.castDim hE).basis a.succ ω * dvec a r₁| *
      |∑ a : Fin m, (E.castDim hE).basis a.succ ω * dvec a r₂| *
      |∑ a : Fin m, (E.castDim hE).basis a.succ ω * dvec a r₃|) μ)
    (htG : ∀ r₁ r₂ r₃, Integrable (fun ω =>
      |∑ a : Fin m, (G.castDim hG).basis a.succ ω * dvec a r₁| *
      |∑ a : Fin m, (G.castDim hG).basis a.succ ω * dvec a r₂| *
      |∑ a : Fin m, (G.castDim hG).basis a.succ ω * dvec a r₃|) ν) :
    |∫ ω, ψ (x₀ + ∑ a : Fin m, (G.castDim hG).basis a.succ ω • dvec a) ∂ν -
      ∫ ω, ψ (x₀ + ∑ a : Fin m, (E.castDim hE).basis a.succ ω • dvec a) ∂μ| ≤
      B / 6 * ∑ r₁ : Fin d, ∑ r₂ : Fin d, ∑ r₃ : Fin d,
        ((∫ ω, |∑ a : Fin m, (G.castDim hG).basis a.succ ω * dvec a r₁| *
          |∑ a : Fin m, (G.castDim hG).basis a.succ ω * dvec a r₂| *
          |∑ a : Fin m, (G.castDim hG).basis a.succ ω * dvec a r₃| ∂ν) +
        ∫ ω, |∑ a : Fin m, (E.castDim hE).basis a.succ ω * dvec a r₁| *
          |∑ a : Fin m, (E.castDim hE).basis a.succ ω * dvec a r₂| *
          |∑ a : Fin m, (E.castDim hE).basis a.succ ω * dvec a r₃| ∂μ) := by
  have h1 := abs_integral_sub_taylorTwo_ensemble_le G hG hψ hB x₀ dvec htG
  have h2 := abs_integral_sub_taylorTwo_ensemble_le E hE hψ hB x₀ dvec htE
  rw [abs_sub_comm] at h2
  simpa only [← mul_add, ← sum_add_distrib] using (abs_sub_le _ _ _).trans (add_le_add h1 h2)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private theorem measurable_evalVecPoly {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {ρ : ∀ i, Measure (X i)} (H : ∀ i, MeasureEnsemble (X i) (ρ i)) {d : ℕ}
    (coeff : (∀ i, Fin ((H i).dim + 1)) → Fin d → ℝ) :
    Measurable fun p : ∀ i, X i => evalVecPoly coeff fun i j => (H i).basis j (p i) :=
  measurable_pi_iff.mpr fun _ => Finset.measurable_sum _ fun _ _ => measurable_const.mul
    (Finset.measurable_prod _ fun i _ => ((H i).measurable _).comp (measurable_pi_apply i))

/-- Composition of a `C^3` function with bounded third partials and a multilinear polynomial over
`(2, 3, η)`-hypercontractive independent `MeasureEnsemble`s is integrable. -/
theorem integrable_comp_evalVecPoly {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {ρ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (ρ i)]
    (H : ∀ i, MeasureEnsemble (X i) (ρ i)) {d : ℕ} {η : ℝ} (hη0 : 0 < η)
    (hhyp : ∀ i, (H i).IsHypercontractive 2 3 η)
    (coeff : (∀ i, Fin ((H i).dim + 1)) → Fin d → ℝ) {ψ : (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ 3 ψ)
    {B : ℝ} (hB : ∀ z r₁ r₂ r₃,
      |iteratedFDeriv ℝ 3 ψ z ![Pi.single r₁ 1, Pi.single r₂ 1, Pi.single r₃ 1]| ≤ B) :
    Integrable (fun p : ∀ i, X i =>
      ψ (evalVecPoly coeff fun i j => (H i).basis j (p i))) (Measure.pi ρ) := by
  obtain ⟨K, _, hK⟩ := exists_abs_le_mul_one_add_sum_cube hψ hB
  refine (((integrable_const 1).add (integrable_finsetSum univ fun r _ => by
    have h := (integrable_and_integral_abs_evalPoly_rpow_le H (q := 3) (by norm_num) hη0 hhyp
      (coeff · r)).1
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num] at h
    simpa only [Real.rpow_natCast] using h)).const_mul K).mono'
    (hψ.continuous.measurable.comp (measurable_evalVecPoly H coeff)).aestronglyMeasurable
    (ae_of_all _ fun p => by
      simp only [Real.norm_eq_abs, Pi.add_apply]
      exact hK _)
private def evalPolyOff {m : ι → ℕ} (t : ι) (c : (∀ i, Fin (m i + 1)) → ℝ)
    (v : ∀ i, Fin (m i + 1) → ℝ) : ℝ :=
  ∑ σ with σ t = 0, c σ * ∏ i ∈ univ.erase t, v i (σ i)
private def evalPolyCoordCoeff {m : ι → ℕ} (t : ι) (c : (∀ i, Fin (m i + 1)) → ℝ)
    (v : ∀ i, Fin (m i + 1) → ℝ) (a : Fin (m t)) : ℝ :=
  ∑ σ with σ t = a.succ, c σ * ∏ i ∈ univ.erase t, v i (σ i)
private theorem evalPoly_update {m : ι → ℕ} (t : ι) (c : (∀ i, Fin (m i + 1)) → ℝ)
    (v : ∀ i, Fin (m i + 1) → ℝ) (w : Fin (m t + 1) → ℝ) (hw0 : w 0 = 1) :
    evalPoly c (Function.update v t w) =
      evalPolyOff t c v + ∑ a : Fin (m t), w a.succ * evalPolyCoordCoeff t c v a ∧
    evalPoly (fun σ => if σ t ≠ 0 then c σ else 0) (Function.update v t w) =
      ∑ a : Fin (m t), w a.succ * evalPolyCoordCoeff t c v a :=
  have hbase (g : (∀ i, Fin (m i + 1)) → ℝ) : evalPoly g (Function.update v t w) =
      evalPolyOff t g v + ∑ a : Fin (m t), w a.succ * evalPolyCoordCoeff t g v a := by
    have hprod (σ : ∀ i, Fin (m i + 1)) : ∏ i, Function.update v t w i (σ i) = w (σ t) *
        ∏ i ∈ univ.erase t, v i (σ i) := (mul_prod_erase univ _ (mem_univ t)).symm.trans
      (congrArg₂ (· * ·) (by simp) (prod_congr rfl fun _ h => by simp [(mem_erase.mp h).1]))
    rw [evalPoly, ← sum_fiberwise_of_maps_to (g := (· t)) fun _ _ => mem_univ _, Fin.sum_univ_succ]
    exact congrArg₂ (· + ·) (sum_congr rfl fun _ h => by rw [hprod, (mem_filter.mp h).2, hw0,
        one_mul]) (sum_congr rfl fun _ _ => (sum_congr rfl fun _ h => (congrArg (g _ * ·) (hprod _
          |>.trans (congrArg (· * _) (congrArg w (mem_filter.mp h).2)))).trans (by ring)).trans
        (mul_sum ..).symm)
  ⟨hbase c, (hbase _).trans <| (congrArg₂ (· + ·) (sum_eq_zero fun _ h => by
      simp only [(mem_filter.mp h).2, ne_eq, not_true_eq_false, ↓reduceIte, zero_mul])
    (sum_congr rfl fun _ _ => congrArg (_ * ·) (sum_congr rfl fun _ h => by
      simp only [(mem_filter.mp h).2, Fin.succ_ne_zero, ne_eq, not_false_eq_true, ↓reduceIte]))
    ).trans (zero_add _)⟩
omit [DecidableEq ι] in
private theorem integral_comp_pi_map {X Y : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSpace (Y i)] {ρ₁ : ∀ i, Measure (X i)} {ρ₂ : ∀ i, Measure (Y i)}
    [∀ i, IsProbabilityMeasure (ρ₂ i)]
    {f : ∀ i, X i → Y i} (hf : ∀ i, MeasurePreserving (f i) (ρ₁ i) (ρ₂ i))
    {g : (∀ i, Y i) → ℝ} (hg : AEStronglyMeasurable g (Measure.pi ρ₂)) :
    ∫ x, g (fun i => f i (x i)) ∂Measure.pi ρ₁ = ∫ y, g y ∂Measure.pi ρ₂ := by
  have hmp := measurePreserving_pi ρ₁ ρ₂ hf
  exact (integral_map hmp.measurable.aemeasurable (hmp.map_eq ▸ hg)).symm.trans
    (by rw [hmp.map_eq])
private theorem evalVecPoly_eq_const_of_dim_zero {m : ι → ℕ} {d : ℕ}
    (hm : ∀ i, m i = 0) (coeff : (∀ i, Fin (m i + 1)) → Fin d → ℝ)
    (v : ∀ i, Fin (m i + 1) → ℝ) (hv0 : ∀ i, v i 0 = 1) :
    evalVecPoly coeff v = coeff 0 := by
  have hzero (σ : ∀ i, Fin (m i + 1)) : σ = 0 := funext fun i => by
    have hmi := hm i
    exact Fin.ext (by omega : (σ i).val = (0 : Fin (m i + 1)).val)
  refine funext fun r => ?_
  rw [evalVecPoly, evalPoly, sum_eq_single 0 (fun σ _ hσ => absurd (hzero σ) hσ)
    (fun h => absurd (mem_univ 0) h)]
  simp [hv0]
private theorem integral_comp_evalVecPoly_of_dim_zero {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {ρ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (ρ i)]
    (H : ∀ i, MeasureEnsemble (X i) (ρ i)) {m : ι → ℕ} (hdim : ∀ i, (H i).dim = m i)
    (hm : ∀ i, m i = 0) {d : ℕ} (coeff : (∀ i, Fin (m i + 1)) → Fin d → ℝ)
    (ψ : (Fin d → ℝ) → ℝ) :
    ∫ x, ψ (evalVecPoly coeff fun i j => ((H i).castDim (hdim i)).basis j (x i)) ∂Measure.pi ρ =
      ψ (coeff 0) := by
  have h : ∀ x : ∀ i, X i, ψ (evalVecPoly coeff fun i j =>
      ((H i).castDim (hdim i)).basis j (x i)) = ψ (coeff 0) := fun x =>
    congrArg ψ (evalVecPoly_eq_const_of_dim_zero hm coeff
      (fun i j => ((H i).castDim (hdim i)).basis j (x i))
      fun i => ((H i).castDim (hdim i)).basis_zero (x i))
  exact (integral_congr_ae (ae_of_all _ h)).trans (by simp)

/-- For any degree-`≤ k` vector-valued multilinear polynomial over `(2, 3, η)`-hypercontractive
`MeasureEnsemble`s, the sum of triple absolute moments across all coordinate triples is bounded by
`d ^ (3 / 2) * η ^ (-(3 * k)) * (∑ r, ∑ σ, coeff σ r ^ 2) ^ (3 / 2)`. -/
theorem sum_integral_triple_abs_evalVecPoly_le {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {ρ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (ρ i)]
    (H : ∀ i, MeasureEnsemble (X i) (ρ i)) {d k : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hhyp : ∀ i, (H i).IsHypercontractive 2 3 η)
    (coeff : (∀ i, Fin ((H i).dim + 1)) → Fin d → ℝ)
    (hdeg : ∀ σ r, k < multiDeg σ → coeff σ r = 0) :
    (∀ r₁ r₂ r₃, Integrable (fun p : ∀ i, X i =>
      |evalVecPoly coeff (fun i j => (H i).basis j (p i)) r₁| *
      |evalVecPoly coeff (fun i j => (H i).basis j (p i)) r₂| *
      |evalVecPoly coeff (fun i j => (H i).basis j (p i)) r₃|) (Measure.pi ρ)) ∧
    ∑ r₁ : Fin d, ∑ r₂ : Fin d, ∑ r₃ : Fin d, ∫ p,
        |evalVecPoly coeff (fun i j => (H i).basis j (p i)) r₁| *
        |evalVecPoly coeff (fun i j => (H i).basis j (p i)) r₂| *
        |evalVecPoly coeff (fun i j => (H i).basis j (p i)) r₃| ∂Measure.pi ρ ≤
      (d : ℝ) ^ ((3 : ℝ) / 2) * η ^ (-((3 * k : ℕ) : ℝ)) *
        (∑ r : Fin d, ∑ σ, coeff σ r ^ 2) ^ ((3 : ℝ) / 2) := by
  let f r (p : ∀ i, X i) := |evalVecPoly coeff (fun i j => (H i).basis j (p i)) r|
  have hcube r : Integrable (fun p => f r p ^ 3) (Measure.pi ρ) := by
    have h := (integrable_and_integral_abs_evalPoly_rpow_le H (q := 3) (by norm_num) hη0 hhyp
      (coeff · r)).1
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num] at h
    simpa only [f, evalVecPoly, Real.rpow_natCast] using h
  have hmeas r : Measurable (f r) :=
    continuous_abs.measurable.comp ((measurable_pi_apply r).comp (measurable_evalVecPoly H coeff))
  refine ⟨fun r₁ r₂ r₃ => (((hcube r₁).add (hcube r₂)).add (hcube r₃)).mono'
      (((hmeas r₁).mul (hmeas r₂)).mul (hmeas r₃)).aestronglyMeasurable (ae_of_all _ fun p => by
        rw [Real.norm_of_nonneg (by positivity)]
        dsimp only [Pi.add_apply]
        linarith [mul_three_le_sum_cube (abs_nonneg (evalVecPoly coeff
            (fun i j => (H i).basis j (p i)) r₁)) (abs_nonneg (evalVecPoly coeff
            (fun i j => (H i).basis j (p i)) r₂)) (abs_nonneg (evalVecPoly coeff
            (fun i j => (H i).basis j (p i)) r₃)),
          show (0 : ℝ) ≤ f r₁ p * f r₂ p * f r₃ p by positivity]), ?_⟩
  let a (r : Fin d) : ℝ := ∑ σ, coeff σ r ^ 2
  have hterm r₁ r₂ r₃ : ∫ p, f r₁ p * f r₂ p * f r₃ p ∂Measure.pi ρ ≤
      η ^ (-((3 * k : ℕ) : ℝ)) * (√(a r₁) * √(a r₂) * √(a r₃)) := by
    have h319 := integral_prod_abs_evalPoly_pow_le H (k := 3) (q := 3) (d := k) (by decide) hη0
      hη1 hhyp ![fun σ => coeff σ r₁, fun σ => coeff σ r₂, fun σ => coeff σ r₃]
      (fun j σ hσ => by fin_cases j <;> exact hdeg σ _ hσ) (fun _ => 1) (by simp)
    simpa only [f, evalVecPoly, a, Fin.prod_univ_three, pow_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Nat.cast_one, mul_comm k 3,
      ← Real.sqrt_eq_rpow] using h319
  have hcs0 : ∑ r : Fin d, √(a r) ≤ √(d : ℝ) * √(∑ r : Fin d, a r) := by
    have h := sum_abs_le_sqrt_sum_sq fun r : Fin d => √(a r)
    have ha r : 0 ≤ a r := sum_nonneg fun _ _ => sq_nonneg _
    simp_rw [abs_of_nonneg (Real.sqrt_nonneg _), fun r => Real.sq_sqrt (ha r)] at h
    exact h
  have hcs := pow_le_pow_left₀ (sum_nonneg fun _ _ => Real.sqrt_nonneg _) hcs0 3
  rw [mul_pow, ← Real.rpow_natCast (√(d : ℝ)) 3, ← Real.rpow_natCast (√(∑ r, a r)) 3,
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg d),
    ← Real.rpow_mul (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _),
    show (1 / 2 : ℝ) * (3 : ℕ) = 3 / 2 by norm_num] at hcs
  exact (sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => hterm ..).trans
    ((show (∑ r₁, ∑ r₂, ∑ r₃, η ^ (-((3 * k : ℕ) : ℝ)) * (√(a r₁) * √(a r₂) * √(a r₃))) =
      η ^ (-((3 * k : ℕ) : ℝ)) * (∑ r : Fin d, √(a r)) ^ 3 by
        simp_rw [← mul_sum]
        rw [pow_three]
        simp_rw [sum_mul, mul_sum, mul_assoc]) ▸ (mul_le_mul_of_nonneg_left hcs
      (Real.rpow_nonneg hη0.le _)).trans_eq (by ring))

section EnsembleLindeberg
variable {m : ι → ℕ} {d k : ℕ}
variable {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
variable {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
variable {Ω' : ι → Type*} [∀ i, MeasurableSpace (Ω' i)]
variable {ν : ∀ i, Measure (Ω' i)} [∀ i, IsProbabilityMeasure (ν i)]
variable (E : ∀ i, MeasureEnsemble (Ω i) (μ i)) (G : ∀ i, MeasureEnsemble (Ω' i) (ν i))
variable (hdimE : ∀ i, (E i).dim = m i) (hdimG : ∀ i, (G i).dim = m i)
variable {η : ℝ} {coeff : (∀ i, Fin (m i + 1)) → Fin d → ℝ} {ψ : (Fin d → ℝ) → ℝ} {B : ℝ}
private noncomputable abbrev hybridEnsemble (u : Finset ι) (i : ι) :
    MeasureEnsemble (Ω i × Ω' i) ((μ i).prod (ν i)) :=
  let g := ((G i).castDim (hdimG i)).comap Prod.snd measurePreserving_snd
  let e := ((E i).castDim (hdimE i)).comap Prod.fst measurePreserving_fst
  { dim := m i
    basis j p := if i ∈ u then g.basis j p else e.basis j p
    basis_zero p := by split_ifs <;> exact MeasureEnsemble.basis_zero _ _
    measurable j := if h : i ∈ u then by simpa [h] using g.measurable j
      else by simpa [h] using e.measurable j
    memLp_two j := if h : i ∈ u then by simpa [h] using g.memLp_two j
      else by simpa [h] using e.memLp_two j
    orthonormal j k := by
      by_cases h : i ∈ u
      · simp only [h, ↓reduceIte]
        exact g.orthonormal j k
      · simp only [h, ↓reduceIte]
        exact e.orthonormal j k }
private theorem abs_integral_hybrid_step_le (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hhypE : ∀ i, (E i).IsHypercontractive 2 3 η) (hhypG : ∀ i, (G i).IsHypercontractive 2 3 η)
    (hdeg : ∀ σ r, k < multiDeg σ → coeff σ r = 0) (hψ : ContDiff ℝ 3 ψ) (hB0 : 0 ≤ B)
    (hB : ∀ z r₁ r₂ r₃,
      |iteratedFDeriv ℝ 3 ψ z ![Pi.single r₁ 1, Pi.single r₂ 1, Pi.single r₃ 1]| ≤ B)
    (s : Finset ι) {t : ι} :
    let H u := hybridEnsemble E G hdimE hdimG u
    |∫ p, ψ (evalVecPoly coeff fun i j => (H (insert t s) i).basis j (p i))
        ∂Measure.pi (fun i => (μ i).prod (ν i)) -
      ∫ p, ψ (evalVecPoly coeff fun i j => (H s i).basis j (p i))
        ∂Measure.pi (fun i => (μ i).prod (ν i))| ≤
      B / 3 * (d : ℝ) ^ ((3 : ℝ) / 2) * η ^ (-((3 * k : ℕ) : ℝ)) *
        vecPolyInf coeff t ^ ((3 : ℝ) / 2) := by
  intro H
  let ρ i := (μ i).prod (ν i)
  have hhypH u i : (H u i).IsHypercontractive 2 3 η := fun c => by
    by_cases h : i ∈ u <;> simp only [H, hybridEnsemble, h, ↓reduceIte]
    · exact ((G i).castDim _).isHypercontractive_comap Prod.snd measurePreserving_snd
        ((G i).isHypercontractive_castDim (hdimG i) (hhypG i)) c
    · exact ((E i).castDim _).isHypercontractive_comap Prod.fst measurePreserving_fst
        ((E i).isHypercontractive_castDim (hdimE i) (hhypE i)) c
  let ct : (∀ i, Fin (m i + 1)) → Fin d → ℝ := fun σ r => if σ t ≠ 0 then coeff σ r else 0
  have hct_sum : ∑ r : Fin d, ∑ σ, ct σ r ^ 2 = vecPolyInf coeff t :=
    (vecPolyInf_eq coeff t).symm ▸ sum_congr rfl fun r _ =>
      (sum_congr rfl fun σ _ => by by_cases h : σ t ≠ 0 <;> simp [ct, h]).trans (sum_filter ..).symm
  have htri u := sum_integral_triple_abs_evalVecPoly_le (H u) (k := k) hη0 hη1 (hhypH u) ct
    fun σ r hσ => by simp [ct, hdeg σ r hσ]
  let v (p : ∀ i, Ω i × Ω' i) i j := (H s i).basis j (p i)
  let s' := insert t s
  have hv_upd u (hu : u = s' ∨ u = s) p z : (fun i j => (H u i).basis j (Function.update p t z i)) =
      Function.update (v p) t (fun j => (H u t).basis j z) := funext fun i => by
    rcases eq_or_ne i t with rfl | hi
    · exact (congrArg (fun x => fun j => (H u i).basis j x) (Function.update_self i z p)).trans
        (Function.update_self i (fun j => (H u i).basis j z) (v p)).symm
    · rcases hu with rfl | rfl <;> simp [v, H, hybridEnsemble, hi, s']
  let iu {g : (∀ i, Ω i × Ω' i) → ℝ} (h : Integrable g (Measure.pi ρ)) :=
    integrable_integral_update_measure ρ t (ρ t) (F := g) ((Function.update_eq_self t ρ).symm ▸ h)
  have hint_ψ u := integrable_comp_evalVecPoly (H u) hη0 (hhypH u) coeff hψ hB
  change |∫ p, _ ∂Measure.pi ρ - ∫ p, _ ∂Measure.pi ρ| ≤ _
  rw [← integral_integral_update ρ (hint_ψ s') t, ← integral_integral_update ρ (hint_ψ s) t,
    ← integral_sub (iu (hint_ψ s')) (iu (hint_ψ s))]
  let tr u := (htri u).1
  have hae := ae_all_iff.mpr fun r₁ => ae_all_iff.mpr fun r₂ => ae_all_iff.mpr fun r₃ =>
    (ae_integrable_update ρ (tr s' r₁ r₂ r₃) t).and (ae_integrable_update ρ (tr s r₁ r₂ r₃) t)
  have hf r₁ r₂ r₃ := (iu (tr s' r₁ r₂ r₃)).add (iu (tr s r₁ r₂ r₃))
  refine (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (ae_of_all _ fun _ =>
    abs_nonneg _) ((integrable_finsetSum univ fun _ _ => integrable_finsetSum univ fun _ _ =>
      integrable_finsetSum univ fun _ _ => hf ..).const_mul (B / 6)) (hae.mono fun p hp => by
    let off r := evalPolyOff t (coeff · r) (v p)
    let dv a r := evalPolyCoordCoeff t (coeff · r) (v p) a
    have hrew1 u (h : u = s' ∨ u = s) z : evalVecPoly (m := fun i => (H u i).dim) coeff (fun i j =>
        (H u i).basis j (Function.update p t z i)) = off + ∑ a : Fin (m t),
        (H u t).basis a.succ z • dv a := funext fun r => (congrArg (evalPoly (coeff · r))
      (hv_upd u h p z)).trans ((evalPoly_update t (coeff · r) (v p) (fun j => (H u t).basis j z)
        ((H u t).basis_zero z)).1.trans (by simp [off, dv]))
    have h2 u (h : u = s' ∨ u = s) r z := (congrArg (evalPoly (m := fun i => (H u i).dim) (ct · r))
      (hv_upd u h p z)).trans (evalPoly_update t (coeff · r) (v p) (fun j => (H u t).basis j z)
        ((H u t).basis_zero z)).2
    simp_rw [hrew1 _ (Or.inl rfl), hrew1 _ (Or.inr rfl), Pi.add_apply, evalVecPoly,
      h2 _ (Or.inl rfl), h2 _ (Or.inr rfl)]
    exact abs_integral_sub_integral_ensemble_le (H s t) (H s' t) rfl rfl hψ hB off dv
      (fun a b c => by simpa [evalVecPoly, h2 _ (Or.inr rfl), dv, ρ] using (hp a b c).2)
      (fun a b c => by simpa [evalVecPoly, h2 _ (Or.inl rfl), dv, ρ] using (hp a b c).1)))).trans ?_
  rw [integral_const_mul, integral_triple_sum _ hf]
  simp_rw [Pi.add_apply, fun r₁ r₂ r₃ => (integral_add (iu (tr s' r₁ r₂ r₃))
      (iu (tr s r₁ r₂ r₃))).trans (congrArg₂ (· + ·) (integral_integral_update ρ (tr s' r₁ r₂ r₃) t)
      (integral_integral_update ρ (tr s r₁ r₂ r₃) t)), sum_add_distrib]
  have hb u := (htri u).2.trans_eq (congrArg _ (congrArg (· ^ _) hct_sum))
  exact (mul_le_mul_of_nonneg_left (add_le_add (hb _) (hb _)) (by positivity)).trans_eq (by ring)

/-- **General `(2, 3, η)`-hypercontractive vector-valued invariance principle**
([Mossel2010], Theorem 4.1, per-coordinate influence form). Under `Measure.pi`, the comparison
ensembles `E i` and `G i` are block-independent across `i` while allowing dependence among basis
variables within each block `i` (unlike Mossel's Hypothesis H3, which makes all comparison
variables independent). -/
theorem abs_integral_evalVecPoly_sub_le (hη0 : 0 < η)
    (hhypE : ∀ i, (E i).IsHypercontractive 2 3 η) (hhypG : ∀ i, (G i).IsHypercontractive 2 3 η)
    (hdeg : ∀ σ r, k < multiDeg σ → coeff σ r = 0) (hψ : ContDiff ℝ 3 ψ)
    (hB : ∀ z r₁ r₂ r₃,
      |iteratedFDeriv ℝ 3 ψ z ![Pi.single r₁ 1, Pi.single r₂ 1, Pi.single r₃ 1]| ≤ B) :
    |∫ x, ψ (evalVecPoly coeff fun i j => ((E i).castDim (hdimE i)).basis j (x i)) ∂Measure.pi μ -
      ∫ y, ψ (evalVecPoly coeff fun i j => ((G i).castDim (hdimG i)).basis j (y i)) ∂Measure.pi ν| ≤
      B / 3 * (d : ℝ) ^ ((3 : ℝ) / 2) * η ^ (-((3 * k : ℕ) : ℝ)) *
        ∑ i, vecPolyInf coeff i ^ ((3 : ℝ) / 2) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Subsingleton.elim (evalVecPoly coeff _) (0 : Fin 0 → ℝ)]
  have hB0 : 0 ≤ B := nonneg_of_abs_iteratedFDeriv_three_le hd hB
  let E' i := (E i).castDim (hdimE i)
  let G' i := (G i).castDim (hdimG i)
  by_cases hm : ∃ i, 0 < m i
  · obtain ⟨i₀, hi₀⟩ := hm
    have hη1 : η ≤ 1 := (E i₀).le_one_of_isHypercontractive (hdimE i₀ ▸ hi₀) (hhypE i₀)
    let I (u : Finset ι) : ℝ := ∫ p, ψ (evalVecPoly coeff fun i j =>
      (hybridEnsemble E G hdimE hdimG u i).basis j (p i)) ∂Measure.pi fun i => (μ i).prod (ν i)
    have hI0 : I ∅ = ∫ x, ψ (evalVecPoly coeff fun i j => (E' i).basis j (x i)) ∂Measure.pi μ := by
      simpa [I, E', hybridEnsemble, MeasureEnsemble.comap] using integral_comp_pi_map
        (ρ₁ := fun i => (μ i).prod (ν i)) (fun _ => measurePreserving_fst)
        (hψ.continuous.measurable.comp (measurable_evalVecPoly E' coeff)).aestronglyMeasurable
    have hI1 : I univ = ∫ y, ψ (evalVecPoly coeff fun i j => (G' i).basis j (y i)) ∂Measure.pi ν :=
      by simpa [I, G', hybridEnsemble, MeasureEnsemble.comap] using integral_comp_pi_map
          (ρ₁ := fun i => (μ i).prod (ν i)) (fun _ => measurePreserving_snd)
          (hψ.continuous.measurable.comp (measurable_evalVecPoly G' coeff)).aestronglyMeasurable
    rw [← hI0, ← hI1, abs_sub_comm, mul_sum]
    refine Finset.induction_on (univ : Finset ι) (by simp) fun t s ht ih => by
      rw [Finset.sum_insert ht]
      exact (abs_sub_le (I (insert t s)) (I s) (I ∅)).trans (add_le_add
        (abs_integral_hybrid_step_le E G hdimE hdimG hη0 hη1 hhypE hhypG hdeg hψ hB0 hB s) ih)
  · have hm0 : ∀ i, m i = 0 := fun i => Nat.eq_zero_of_le_zero (not_lt.mp fun h => hm ⟨i, h⟩)
    rw [integral_comp_evalVecPoly_of_dim_zero E hdimE hm0 coeff ψ,
      integral_comp_evalVecPoly_of_dim_zero G hdimG hm0 coeff ψ, sub_self, abs_zero]
    exact mul_nonneg (by positivity)
      (sum_nonneg fun _ _ => Real.rpow_nonneg (vecPolyInf_nonneg ..) _)

/-- **General `(2, 3, η)`-hypercontractive vector invariance with max influence `≤ τ`**:
`|E[ψ(F(E · x))] - E[ψ(F(G · y))]| ≤ (B / 3) * k * d^(3/2) * V * η^(-3k) * √τ`. -/
theorem abs_integral_evalVecPoly_sub_le_of_vecPolyInf_le (hη0 : 0 < η)
    (hhypE : ∀ i, (E i).IsHypercontractive 2 3 η) (hhypG : ∀ i, (G i).IsHypercontractive 2 3 η)
    (hdeg : ∀ σ r, k < multiDeg σ → coeff σ r = 0)
    {V τ : ℝ} (hvar : vecPolyVar coeff ≤ V) (hinf : ∀ i, vecPolyInf coeff i ≤ τ)
    (hψ : ContDiff ℝ 3 ψ)
    (hB : ∀ z r₁ r₂ r₃,
      |iteratedFDeriv ℝ 3 ψ z ![Pi.single r₁ 1, Pi.single r₂ 1, Pi.single r₃ 1]| ≤ B) :
    |∫ x, ψ (evalVecPoly coeff fun i j => ((E i).castDim (hdimE i)).basis j (x i)) ∂Measure.pi μ -
      ∫ y, ψ (evalVecPoly coeff fun i j => ((G i).castDim (hdimG i)).basis j (y i)) ∂Measure.pi ν| ≤
      B / 3 * (k : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) * V * η ^ (-((3 * k : ℕ) : ℝ)) * √τ := by
  have hfac : 0 ≤ B / 3 * (d : ℝ) ^ ((3 : ℝ) / 2) * η ^ (-((3 * k : ℕ) : ℝ)) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have hB0 := nonneg_of_abs_iteratedFDeriv_three_le hd hB
      positivity
  exact ((abs_integral_evalVecPoly_sub_le E G hdimE hdimG hη0 hhypE hhypG hdeg hψ hB).trans
    (mul_le_mul_of_nonneg_left ((sum_vecPolyInf_rpow_three_halves_le hdeg hinf).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvar (Nat.cast_nonneg k))
        (Real.sqrt_nonneg τ))) hfac)).trans_eq (by ring)
end EnsembleLindeberg
end Lindeberg

/-! ### 4. Finite-domain product-space specialization ([Mossel2010], Theorem 4.1) -/

section MosselTheorem41
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Ω : ι → Type*} [∀ i, Fintype (Ω i)]

/-- `((1 / 2) * α ^ (1 / 6)) ^ (-(3 * k)) = (8 * α ^ (-1 / 2)) ^ k` for `0 < α`. -/
theorem half_rpow_sixth_neg_three_mul {α : ℝ} (hα0 : 0 < α) (k : ℕ) :
    ((1 / 2 : ℝ) * α ^ (1 / 6 : ℝ)) ^ (-((3 * k : ℕ) : ℝ)) = (8 * α ^ (-(1 / 2 : ℝ))) ^ k := by
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hα0.le _), ← Real.rpow_mul hα0.le, mul_pow,
    ← Real.rpow_natCast (α ^ (-(1 / 2 : ℝ))) k, ← Real.rpow_mul hα0.le]
  refine congrArg₂ (· * ·) ?_ (congrArg (α ^ ·) (by
    push_cast
    ring))
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow, inv_inv, pow_mul]
  norm_num

/-- Hypercontractivity bounds for `η = (1 / 2) * α ^ (1 / 6)` when `0 < α ≤ 1 / 2`. -/
theorem mossel_eta_bounds {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 2) :
    let η : ℝ := (1 / 2 : ℝ) * α ^ (1 / 6 : ℝ)
    0 < η ∧ |η| ≤ wolffEta 3 α ∧ |η| ≤ (√((3 : ℝ) - 1))⁻¹ ∧ η ≤ 1 := by
  intro η
  have hη0 : 0 < η := by positivity
  have hw : |η| ≤ wolffEta 3 α := (abs_of_pos hη0).symm ▸ wolffEta_three_lower_bound hα0 hα
  have hg : |η| ≤ (√((3 : ℝ) - 1))⁻¹ := hw.trans (wolffEta_le_inv_sqrt (by norm_num) hα0)
  exact ⟨hη0, hw, hg, (abs_of_pos hη0 ▸ hg).trans
    (inv_le_one_iff₀.mpr (Or.inr (Real.one_le_sqrt.mpr (by norm_num))))⟩

/-- Bridge from product-measure Bochner integral to `(prodDist P).expect`. -/
theorem integral_measurePi_toMeasure [∀ i, MeasurableSpace (Ω i)]
    [∀ i, DiscreteMeasurableSpace (Ω i)] (P : ∀ i, FiniteProbSpace (Ω i)) (g : (∀ i, Ω i) → ℝ) :
    ∫ x, g x ∂Measure.pi (fun i => (P i).dist.toPMF.toMeasure) = (prodDist P).expect g := by
  rw [← prodDist_toPMF_toMeasure P, FinDist.integral_toPMF_toMeasure]

section MosselMain
variable (P : ∀ i, FiniteProbSpace (Ω i)) (E : ∀ i, OrthonormalBasisEnsemble (P i))
variable {Ω' : ι → Type*} [∀ i, MeasurableSpace (Ω' i)]
variable {ν : ∀ i, Measure (Ω' i)} [∀ i, IsProbabilityMeasure (ν i)]
variable {α : ℝ} {d k : ℕ} (F : (∀ i, Ω i) → Fin d → ℝ) {ψ : (Fin d → ℝ) → ℝ} {B : ℝ}
private theorem expect_sub_integral_eq_zero_of_half_lt_minAtom
    (G : ∀ i, MeasureEnsemble (Ω' i) (ν i)) (hdimG : ∀ i, (G i).dim = (E i).dim)
    (hα : 1 / 2 < α) (hmin : ∀ i, α ≤ (P i).minAtom) :
    (prodDist P).expect (fun x => ψ (F x)) -
      ∫ y, ψ (evalVecPoly (fun σ r => fourierCoeff E (fun x => F x r) σ)
          (fun i j => ((G i).castDim (hdimG i)).basis j (y i))) ∂Measure.pi ν = 0 := by
  have hdim0 (i : ι) : (E i).dim = 0 := by
    have hlt : Fintype.card (Ω i) < 2 := not_le.mp fun h2 =>
      (hα.trans_le ((hmin i).trans ((P i).minAtom_le_half h2))).false
    have := (E i).card_eq
    omega
  let c := fun σ r => fourierCoeff E (fun x => F x r) σ
  have hF (x : ∀ i, Ω i) : F x = c 0 := (funext fun r => (evalVecPoly_fourierCoeff E F x r).symm
    ).trans (evalVecPoly_eq_const_of_dim_zero hdim0 c _ fun i => (E i).basis_zero _)
  have h1 : (prodDist P).expect (fun x => ψ (F x)) = ψ (c 0) :=
    (congrArg _ (funext fun x => congrArg ψ (hF x))).trans (FinDist.expect_const ..)
  exact (congrArg₂ (· - ·) h1 (integral_comp_evalVecPoly_of_dim_zero G hdimG hdim0 c ψ)).trans
    (sub_self _)

/-- **[Mossel2010], Theorem 4.1 (sharp form for arbitrary `(2, 3, (1/2) α^(1/6))`-hypercontractive
`MeasureEnsemble`s under `Measure.pi`)**:
`|E[ψ(F(X))] - E[ψ(F(G))]| ≤ (B / 3) * k * d^(3/2) * V * (8 * α^(-1/2))^k * √τ`.
Unlike Mossel's Hypothesis H3 (printed p. 20), which makes all comparison variables independent,
`MeasureEnsemble` with product measure `Measure.pi ν` makes the blocks independent across `i`
while allowing dependence within each block `i`. -/
theorem abs_expect_sub_integral_hypercontractive_le
    (G : ∀ i, MeasureEnsemble (Ω' i) (ν i)) (hdimG : ∀ i, (G i).dim = (E i).dim)
    (hα0 : 0 < α) (hmin : ∀ i, α ≤ (P i).minAtom)
    (hhypG : ∀ i, (G i).IsHypercontractive 2 3 ((1 / 2 : ℝ) * α ^ (1 / 6 : ℝ)))
    (hdeg : ∀ σ r, k < multiDeg σ → fourierCoeff E (fun x => F x r) σ = 0)
    {V τ : ℝ} (hvar : vecVariance (fun i => (P i).dist) F ≤ V)
    (hinf : ∀ i, vecInfluence (fun j => (P j).dist) i F ≤ τ)
    (hψ : ContDiff ℝ 3 ψ)
    (hB : ∀ z r₁ r₂ r₃,
      |iteratedFDeriv ℝ 3 ψ z ![Pi.single r₁ 1, Pi.single r₂ 1, Pi.single r₃ 1]| ≤ B) :
    |(prodDist P).expect (fun x => ψ (F x)) -
      ∫ y, ψ (evalVecPoly (fun σ r => fourierCoeff E (fun x => F x r) σ)
          (fun i j => ((G i).castDim (hdimG i)).basis j (y i))) ∂Measure.pi ν| ≤
      B / 3 * (k : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) * V * (8 * α ^ (-(1 / 2 : ℝ))) ^ k * √τ := by
  by_cases hα : α ≤ 1 / 2
  · let _ : ∀ i, MeasurableSpace (Ω i) := fun _ => ⊤
    have _ : ∀ i, DiscreteMeasurableSpace (Ω i) := fun _ => ⟨fun _ => trivial⟩
    obtain ⟨hη0, hηw, _, _⟩ := mossel_eta_bounds hα0 hα
    have hmain := abs_integral_evalVecPoly_sub_le_of_vecPolyInf_le
      (fun i => (E i).toMeasureEnsemble) G (fun _ => rfl) hdimG hη0
      (fun i => (E i).isHypercontractive_toMeasureEnsemble (by norm_num) hα0 (hmin i) hηw)
      hhypG hdeg (V := V) (τ := τ) (vecPolyVar_fourierCoeff E F ▸ hvar)
      (fun i => vecPolyInf_fourierCoeff E F i ▸ hinf i) hψ hB
    rw [integral_measurePi_toMeasure P, half_rpow_sixth_neg_three_mul hα0 k] at hmain
    rwa [show (prodDist P).expect (fun x => ψ (F x)) = (prodDist P).expect (fun x => ψ (evalVecPoly
        (m := fun i => (E i).dim) (fun σ r => fourierCoeff E (fun x => F x r) σ)
        fun i j => ((E i).toMeasureEnsemble.castDim rfl).basis j (x i))) from
      congrArg (prodDist P).expect (funext fun x => congrArg ψ (funext fun r =>
        (evalVecPoly_fourierCoeff E F x r).symm))]
  · rw [expect_sub_integral_eq_zero_of_half_lt_minAtom P E F G hdimG (not_le.mp hα) hmin, abs_zero]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have hB0 := nonneg_of_abs_iteratedFDeriv_three_le hd hB
      have hV0 := (vecVariance_nonneg (fun i => (P i).dist) F).trans hvar
      positivity

/-- **[Mossel2010], Theorem 4.1 (sharp form for matching Gaussian ensembles)**. -/
theorem abs_expect_sub_integral_matchingGaussian_le
    (hα0 : 0 < α) (hmin : ∀ i, α ≤ (P i).minAtom)
    (hdeg : ∀ σ r, k < multiDeg σ → fourierCoeff E (fun x => F x r) σ = 0)
    {V τ : ℝ} (hvar : vecVariance (fun i => (P i).dist) F ≤ V)
    (hinf : ∀ i, vecInfluence (fun j => (P j).dist) i F ≤ τ)
    (hψ : ContDiff ℝ 3 ψ)
    (hB : ∀ z r₁ r₂ r₃,
      |iteratedFDeriv ℝ 3 ψ z ![Pi.single r₁ 1, Pi.single r₂ 1, Pi.single r₃ 1]| ≤ B) :
    |(prodDist P).expect (fun x => ψ (F x)) -
      ∫ z, ψ (evalVecPoly (fun σ r => fourierCoeff E (fun x => F x r) σ)
          (fun i j => (E i).toMatchingGaussianEnsemble.basis j (z i)))
        ∂Measure.pi fun i => stdGaussian (EuclideanSpace ℝ (Ω i))| ≤
      B / 3 * (k : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) * V * (8 * α ^ (-(1 / 2 : ℝ))) ^ k * √τ := by
  by_cases hα : α ≤ 1 / 2
  · obtain ⟨_, _, hηg, _⟩ := mossel_eta_bounds hα0 hα
    exact abs_expect_sub_integral_hypercontractive_le P E F
      (fun i => (E i).toMatchingGaussianEnsemble) (fun _ => rfl) hα0 hmin
      (fun i => (E i).isHypercontractive_toMatchingGaussianEnsemble (by norm_num) hηg)
      hdeg hvar hinf hψ hB
  · have h0 : (prodDist P).expect (fun x => ψ (F x)) -
        ∫ z, ψ (evalVecPoly (fun σ r => fourierCoeff E (fun x => F x r) σ)
            (fun i j => (E i).toMatchingGaussianEnsemble.basis j (z i)))
          ∂Measure.pi (fun i => stdGaussian (EuclideanSpace ℝ (Ω i))) = 0 :=
      expect_sub_integral_eq_zero_of_half_lt_minAtom (ψ := ψ) P E F
        (fun i => (E i).toMatchingGaussianEnsemble) (fun _ => rfl) (not_le.mp hα) hmin
    rw [h0, abs_zero]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have hB0 := nonneg_of_abs_iteratedFDeriv_three_le hd hB
      have hV0 := (vecVariance_nonneg (fun i => (P i).dist) F).trans hvar
      positivity

/-- **[Mossel2010], Theorem 4.1 (per-coordinate variance and influence form, arXiv:math/0703683v6,
p. 20)**: under per-coordinate `Var[F_r] ≤ 1` and `Inf_i(F_r) ≤ τ`,
`|E[ψ(F(X))] - E[ψ(F(G))]| ≤ (B / 3) * k * d ^ 3 * (8 * α ^ (-1/2)) ^ k * √τ`.
Unlike Mossel's Hypothesis H3 (which makes all comparison variables independent), `MeasureEnsemble`
under `Measure.pi ν` requires independence only across blocks `i` and allows dependence within
each block `i`. -/
theorem mossel_vector_invariance
    (G : ∀ i, MeasureEnsemble (Ω' i) (ν i)) (hdimG : ∀ i, (G i).dim = (E i).dim)
    (hα0 : 0 < α) (hmin : ∀ i, α ≤ (P i).minAtom)
    (hhypG : ∀ i, (G i).IsHypercontractive 2 3 ((1 / 2 : ℝ) * α ^ (1 / 6 : ℝ)))
    (hdeg : ∀ σ r, k < multiDeg σ → fourierCoeff E (fun x => F x r) σ = 0)
    (hvar : ∀ r : Fin d, (prodDist P).variance (fun x => F x r) ≤ 1)
    {τ : ℝ} (hinf : ∀ (i : ι) (r : Fin d),
      influence (fun j => (P j).dist) i (fun x => F x r) ≤ τ)
    (hψ : ContDiff ℝ 3 ψ)
    (hB : ∀ z r₁ r₂ r₃,
      |iteratedFDeriv ℝ 3 ψ z ![Pi.single r₁ 1, Pi.single r₂ 1, Pi.single r₃ 1]| ≤ B) :
    |(prodDist P).expect (fun x => ψ (F x)) -
      ∫ y, ψ (evalVecPoly (fun σ r => fourierCoeff E (fun x => F x r) σ)
          (fun i j => ((G i).castDim (hdimG i)).basis j (y i))) ∂Measure.pi ν| ≤
      B / 3 * (k : ℝ) * (d : ℝ) ^ 3 * (8 * α ^ (-(1 / 2 : ℝ))) ^ k * √τ := by
  have hV : vecVariance (fun i => (P i).dist) F ≤ (d : ℝ) :=
    (sum_le_sum fun r _ => hvar r).trans_eq (by simp)
  have hI (i : ι) : vecInfluence (fun j => (P j).dist) i F ≤ (d : ℝ) * τ :=
    (sum_le_sum fun r _ => hinf i r).trans_eq (by simp)
  have hmain := abs_expect_sub_integral_hypercontractive_le P E F G hdimG hα0 hmin hhypG hdeg
    hV hI hψ hB
  rw [Real.sqrt_mul (Nat.cast_nonneg d) τ] at hmain
  refine hmain.trans_eq ?_
  have hd3 : (d : ℝ) ^ ((3 : ℝ) / 2) * (d : ℝ) * √(d : ℝ) = (d : ℝ) ^ 3 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      rw [Real.sqrt_eq_rpow, mul_right_comm, ← Real.rpow_add hdp,
        show (3 : ℝ) / 2 + 1 / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
      ring
  calc B / 3 * (k : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) * (d : ℝ) * (8 * α ^ (-(1 / 2 : ℝ))) ^ k *
        (√(d : ℝ) * √τ)
      = B / 3 * (k : ℝ) * ((d : ℝ) ^ ((3 : ℝ) / 2) * (d : ℝ) * √(d : ℝ)) *
          (8 * α ^ (-(1 / 2 : ℝ))) ^ k * √τ := by ring
    _ = B / 3 * (k : ℝ) * (d : ℝ) ^ 3 * (8 * α ^ (-(1 / 2 : ℝ))) ^ k * √τ := by rw [hd3]
end MosselMain
end MosselTheorem41

/-! ### 5. Correlated and non-orthonormal matching Gaussian families -/

section CorrelatedEnsembles

/-- An arbitrary finite family of random variables on a `FiniteProbSpace` paired with a jointly
Gaussian family matching all first and second moments (background context: [Mossel2010],
Corollary 4.3; [Raghavendra2009Thesis], Theorem 3.2 and Observation 7.4.1). -/
structure MatchingGaussianFamily {Ω Ω' : Type*} [Fintype Ω] [MeasurableSpace Ω']
    (P : FiniteProbSpace Ω) (ν : Measure Ω') where
  /-- Number of random variables in the family. -/
  size : ℕ
  /-- Random variables on the finite probability space `Ω`. -/
  vars : Fin size → Ω → ℝ
  /-- Matching jointly Gaussian random variables on `(Ω', ν)`. -/
  gauss : Fin size → Ω' → ℝ
  /-- Every Gaussian variable is measurable. -/
  measurable_gauss : ∀ r, Measurable (gauss r)
  /-- Joint Gaussianity of `gauss` under `ν`. -/
  hasGaussianLaw : HasGaussianLaw (fun z r => gauss r z) ν
  /-- First-moment match: `E[gauss r] = E_P[vars r]`. -/
  expect_eq : ∀ r, ∫ z, gauss r z ∂ν = P.dist.expect (vars r)
  /-- Second-moment match: `E[gauss r * gauss s] = E_P[vars r * vars s]`. -/
  expect_mul_eq : ∀ r s, ∫ z, gauss r z * gauss s z ∂ν = P.dist.expect fun ω => vars r ω * vars s ω

namespace MatchingGaussianFamily
variable {Ω Ω' : Type*} [Fintype Ω] [MeasurableSpace Ω'] {P : FiniteProbSpace Ω} {ν : Measure Ω'}

section OfMatchingGaussian
variable {s : ℕ} (P : FiniteProbSpace Ω) (L : Fin s → Ω → ℝ)

/-- Canonical `MatchingGaussianFamily` built from any finite family `L : Fin s → Ω → ℝ`. -/
@[expose] noncomputable def ofMatchingGaussian :
    MatchingGaussianFamily P (stdGaussian (EuclideanSpace ℝ Ω)) where
  size := s
  vars := L
  gauss r := matchingGaussian P.dist (L r)
  measurable_gauss r := by
    change Measurable fun z => P.dist.expect (L r) + ⟪matchingGaussianVec P.dist (L r), z⟫
    fun_prop
  hasGaussianLaw := hasGaussianLaw_matchingGaussian P.dist L
  expect_eq r := integral_matchingGaussian P.dist (L r)
  expect_mul_eq r t := integral_matchingGaussian_mul P.dist (L r) (L t)
@[simp, scoped grind =] theorem ofMatchingGaussian_size : (ofMatchingGaussian P L).size = s := rfl
@[simp, scoped grind =] theorem ofMatchingGaussian_vars (r : Fin s) :
    (ofMatchingGaussian P L).vars r = L r := rfl
@[simp, scoped grind =] theorem ofMatchingGaussian_gauss (r : Fin s) :
    (ofMatchingGaussian P L).gauss r = matchingGaussian P.dist (L r) := rfl
end OfMatchingGaussian

/-- Linearity of `matchingGaussian` in finite weighted sums of functions on `Ω`. -/
theorem matchingGaussian_sum {κ : Type*} (D : FinDist ℝ Ω) (s : Finset κ) (c : κ → ℝ)
    (f : κ → Ω → ℝ) (z : EuclideanSpace ℝ Ω) :
    matchingGaussian D (fun ω => ∑ k ∈ s, c k * f k ω) z =
      ∑ k ∈ s, c k * matchingGaussian D (f k) z := by
  have hvec : matchingGaussianVec D (fun ω => ∑ k ∈ s, c k * f k ω) =
      ∑ k ∈ s, c k • matchingGaussianVec D (f k) := by
    ext ω
    simp only [matchingGaussianVec, WithLp.ofLp_toLp, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, FinDist.expect_sum, FinDist.expect_const_mul,
      ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [matchingGaussian, FinDist.expect_sum, FinDist.expect_const_mul, hvec, sum_inner,
    real_inner_smul_left, mul_add, sum_add_distrib]
private theorem mean_and_variance_linear_gaussian {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ρ : Measure Ω₀} [IsProbabilityMeasure ρ] {s : ℕ} (P : FiniteProbSpace Ω)
    (V : Fin s → Ω → ℝ) (G : Fin s → Ω₀ → ℝ)
    (hGL : HasGaussianLaw (fun z r => G r z) ρ)
    (h1 : ∀ r, ∫ z, G r z ∂ρ = P.dist.expect (V r))
    (h2 : ∀ r t, ∫ z, G r z * G t z ∂ρ = P.dist.expect fun ω => V r ω * V t ω)
    (L : StrongDual ℝ (Fin s → ℝ)) :
    (∫ z, L (fun r => G r z) ∂ρ) = ∑ r, L (Pi.single r 1) * P.dist.expect (V r) ∧
    Var[fun z => L (fun r => G r z); ρ] =
      (∑ r, ∑ t, L (Pi.single r 1) * L (Pi.single t 1) *
          P.dist.expect fun ω => V r ω * V t ω) -
        (∑ r, L (Pi.single r 1) * P.dist.expect (V r)) ^ 2 := by
  let c (r : Fin s) : ℝ := L (Pi.single r 1)
  have hL (v : Fin s → ℝ) : L v = ∑ r, c r * v r := by
    conv_lhs => rw [show v = ∑ r, v r • Pi.single r (1 : ℝ) from funext fun r => by
      simp [Pi.single_apply]]
    rw [map_sum]
    exact sum_congr rfl fun r _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hmean : ∫ z, L (fun r => G r z) ∂ρ = ∑ r, c r * P.dist.expect (V r) :=
    (show (fun z => L (fun r => G r z)) = fun z => ∑ r, c r * G r z from funext fun _ => hL _) ▸
      (integral_finsetSum _ fun r _ => (((hGL.eval r).memLp_two.integrable one_le_two).const_mul _))
        |>.trans (sum_congr rfl fun r _ => (integral_const_mul ..).trans (congrArg _ (h1 r)))
  have hi r t : Integrable (fun z => (c r * c t) * (G r z * G t z)) ρ :=
    ((hGL.eval r).memLp_two.integrable_mul (hGL.eval t).memLp_two).const_mul _
  have hsq : ∫ z, L (fun r => G r z) ^ 2 ∂ρ =
      ∑ r, ∑ t, c r * c t * P.dist.expect fun ω => V r ω * V t ω := by
    rw [show (fun z => L (fun r => G r z) ^ 2) = fun z => ∑ r, ∑ t, (c r * c t) * (G r z * G t z)
        from funext fun _ => by
          rw [hL, sq, sum_mul]
          exact sum_congr rfl fun _ _ => (mul_sum ..).trans (sum_congr rfl fun _ _ => by ring),
      integral_finsetSum _ fun r _ => integrable_finsetSum _ fun t _ => hi r t]
    exact sum_congr rfl fun r _ => (integral_finsetSum _ fun t _ => hi r t).trans
      (sum_congr rfl fun t _ => by rw [integral_const_mul, h2 r t])
  exact ⟨hmean, (variance_eq_sub (hGL.map_fun L).memLp_two).trans (hmean ▸ congrArg (· - _) hsq)⟩

/-- **Law uniqueness of matching jointly-Gaussian families** (via `Measure.ext_of_charFunDual`). -/
theorem map_gauss_eq_matchingGaussian (M : MatchingGaussianFamily P ν) :
    ν.map (fun z r => M.gauss r z) =
      (stdGaussian (EuclideanSpace ℝ Ω)).map fun z r => matchingGaussian P.dist (M.vars r) z := by
  have := M.hasGaussianLaw.isProbabilityMeasure
  have hcan := hasGaussianLaw_matchingGaussian P.dist M.vars
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  have ha := mean_and_variance_linear_gaussian P M.vars M.gauss M.hasGaussianLaw
    M.expect_eq M.expect_mul_eq L
  have hb := mean_and_variance_linear_gaussian P M.vars
    (fun r => matchingGaussian P.dist (M.vars r)) hcan
    (fun r => integral_matchingGaussian P.dist (M.vars r))
    (fun r s => integral_matchingGaussian_mul P.dist (M.vars r) (M.vars s)) L
  rw [M.hasGaussianLaw.charFunDual_map_eq_fun L, hcan.charFunDual_map_eq_fun L, ha.1, ha.2, hb.1,
    hb.2]

/-- Expanding `matchingGaussian P.dist f` in an `OrthonormalBasisEnsemble P`. -/
theorem matchingGaussian_eq_sum_basis (E : OrthonormalBasisEnsemble P) (f : Ω → ℝ)
    (z : EuclideanSpace ℝ Ω) :
    matchingGaussian P.dist f z =
      ∑ a : Fin (E.dim + 1), P.dist.expect (fun ω => f ω * E.basis a ω) *
        E.toMatchingGaussianEnsemble.basis a z := by
  let _ := Classical.decEq Ω
  have hf : f = fun ω => ∑ a : Fin (E.dim + 1),
      P.dist.expect (fun y => f y * E.basis a y) * E.basis a ω := funext fun ω => by
    simp only [FinDist.expect, sum_mul]
    have hrew (y : Ω) : ∑ a : Fin (E.dim + 1), P.dist.pmf y * (f y * E.basis a y) * E.basis a ω =
        P.dist.pmf y * f y * (if ω = y then (P.dist.pmf y)⁻¹ else 0) := by
      rw [← E.sum_basis_mul_basis ω y, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [sum_comm, sum_congr rfl fun y _ => hrew y,
      sum_eq_single ω (fun y _ hyω => by simp [Ne.symm hyω]) (fun h => absurd (mem_univ ω) h)]
    simp only [↓reduceIte]
    rw [mul_comm (P.dist.pmf ω) (f ω), mul_assoc, mul_inv_cancel₀ (P.pmf_pos ω).ne', mul_one]
  conv_lhs => rw [hf]
  exact matchingGaussian_sum P.dist univ _ _ z

section ProductFamily
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
variable {Ω' : ι → Type*} [∀ i, MeasurableSpace (Ω' i)]
variable {P : ∀ i, FiniteProbSpace (Ω i)} {ν : ∀ i, Measure (Ω' i)} {d : ℕ}

/-- Fourier coefficients of a multilinear polynomial evaluated on `{1} ∪ (M i).vars` expressed
as products of per-coordinate inner products with `E i`. -/
theorem fourierCoeff_evalVecPoly_vars (E : ∀ i, OrthonormalBasisEnsemble (P i))
    (M : ∀ i, MatchingGaussianFamily (P i) (ν i))
    (Q : (∀ i, Fin ((M i).size + 1)) → Fin d → ℝ) (r : Fin d) (τ : ∀ i, Fin ((E i).dim + 1)) :
    fourierCoeff E (fun x => evalVecPoly Q
        (fun i t => Fin.cases (fun _ => 1) (M i).vars t (x i)) r) τ =
      ∑ σ : ∀ i, Fin ((M i).size + 1), Q σ r * ∏ i,
        (P i).dist.expect fun ω => Fin.cases (fun _ => 1) (M i).vars (σ i) ω *
          (E i).basis (τ i) ω := by
  simp only [fourierCoeff, evalVecPoly, evalPoly, sum_mul, mul_assoc, FinDist.expect_sum,
    FinDist.expect_const_mul]
  refine sum_congr rfl fun σ _ => congrArg (Q σ r * ·) ?_
  rw [show (fun x : ∀ i, Ω i => (∏ i, Fin.cases (fun _ => 1) (M i).vars (σ i) (x i)) *
      prodBasis E τ x) = fun x => ∏ i, (Fin.cases (fun _ => 1) (M i).vars (σ i) (x i) *
      (E i).basis (τ i) (x i)) from funext fun _ => prod_mul_distrib.symm, prodDist]
  exact FinDist.expect_pi_prod (fun i => (P i).dist)
    (fun i ω => Fin.cases (fun _ => 1) (M i).vars (σ i) ω * (E i).basis (τ i) ω)

/-- Pointwise identity relating a multilinear polynomial on `{1} ∪ matchingGaussian(M.vars)` to
its Fourier expansion in `E` evaluated on `E.toMatchingGaussianEnsemble`. -/
theorem evalVecPoly_matchingGaussian_eq_fourier (E : ∀ i, OrthonormalBasisEnsemble (P i))
    (M : ∀ i, MatchingGaussianFamily (P i) (ν i))
    (Q : (∀ i, Fin ((M i).size + 1)) → Fin d → ℝ) (z : ∀ i, EuclideanSpace ℝ (Ω i)) (r : Fin d) :
    let F : (∀ i, Ω i) → Fin d → ℝ :=
      fun x => evalVecPoly Q fun i t => Fin.cases (fun _ => 1) (M i).vars t (x i)
    evalVecPoly Q (fun i t => Fin.cases (fun _ => 1)
        (fun s => matchingGaussian (P i).dist ((M i).vars s)) t (z i)) r =
      evalVecPoly (fun τ r => fourierCoeff E (fun x => F x r) τ)
        (fun i a => (E i).toMatchingGaussianEnsemble.basis a (z i)) r := by
  intro F
  let A (i : ι) (t : Fin ((M i).size + 1)) (a : Fin ((E i).dim + 1)) : ℝ :=
    (P i).dist.expect fun ω => Fin.cases (fun _ => 1) (M i).vars t ω * (E i).basis a ω
  let B (i : ι) (a : Fin ((E i).dim + 1)) : ℝ := (E i).toMatchingGaussianEnsemble.basis a (z i)
  have hcoord (i : ι) (t : Fin ((M i).size + 1)) :
      Fin.cases (fun _ => 1) (fun s => matchingGaussian (P i).dist ((M i).vars s)) t (z i) =
        ∑ a : Fin ((E i).dim + 1), A i t a * B i a := by
    obtain ⟨v, hv⟩ := t
    cases v with
    | zero =>
      rw [show (⟨0, hv⟩ : Fin ((M i).size + 1)) = 0 from rfl, Fin.cases_zero, sum_eq_single 0
        (fun a _ ha0 => by
          rw [show A i 0 a = 0 by simpa [A] using (E i).expect_basis_of_ne_zero ha0, zero_mul])
        (fun h => absurd (mem_univ 0) h),
        show B i 0 = 1 from (E i).toMatchingGaussianEnsemble.basis_zero (z i), mul_one]
      simp only [A, Fin.cases_zero, (E i).basis_zero, mul_one, (P i).dist.expect_const]
    | succ s =>
      rw [show (⟨s + 1, hv⟩ : Fin ((M i).size + 1)) =
        (⟨s, Nat.lt_of_succ_lt_succ hv⟩ : Fin (M i).size).succ from rfl, Fin.cases_succ]
      simpa only [A, B, Fin.cases_succ] using matchingGaussian_eq_sum_basis (E i) _ _
  change evalVecPoly Q _ r = evalVecPoly (fun τ r => fourierCoeff E (fun x => F x r) τ) B r
  rw [evalVecPoly, evalVecPoly, evalPoly, evalPoly, show ∑ τ : ∀ i, Fin ((E i).dim + 1),
      fourierCoeff E (fun x => F x r) τ * ∏ i, B i (τ i) =
      ∑ σ : ∀ i, Fin ((M i).size + 1), Q σ r *
        ∑ τ : ∀ i, Fin ((E i).dim + 1), (∏ i, A i (σ i) (τ i)) * ∏ i, B i (τ i) by
    simp_rw [F, fourierCoeff_evalVecPoly_vars E M Q r, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun σ _ => by
      simp_rw [mul_assoc, ← mul_sum]
      rfl]
  refine sum_congr rfl fun σ _ => congrArg (Q σ r * ·) ?_
  rw [prod_congr rfl fun i _ => hcoord i (σ i), Fintype.prod_sum]
  exact sum_congr rfl fun _ _ => prod_mul_distrib

/-- **Canonical Gaussian integral transfer for arbitrary correlated `MatchingGaussianFamily`s**. -/
theorem integral_comp_evalVecPoly_eq
    (E : ∀ i, OrthonormalBasisEnsemble (P i)) (M : ∀ i, MatchingGaussianFamily (P i) (ν i))
    (Q : (∀ i, Fin ((M i).size + 1)) → Fin d → ℝ) {ψ : (Fin d → ℝ) → ℝ} (hψ : Continuous ψ) :
    let F : (∀ i, Ω i) → Fin d → ℝ :=
      fun x => evalVecPoly Q fun i t => Fin.cases (fun _ => 1) (M i).vars t (x i)
    ∫ y, ψ (evalVecPoly Q fun i t => Fin.cases (fun _ => 1) (M i).gauss t (y i)) ∂Measure.pi ν =
      ∫ z, ψ (evalVecPoly (fun τ r => fourierCoeff E (fun x => F x r) τ)
          (fun i a => (E i).toMatchingGaussianEnsemble.basis a (z i)))
        ∂Measure.pi fun i => stdGaussian (EuclideanSpace ℝ (Ω i)) := by
  intro F
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i => (M i).hasGaussianLaw.isProbabilityMeasure
  let Φ (u : ∀ i, Fin (M i).size → ℝ) : ℝ :=
    ψ (evalVecPoly Q fun i t => Fin.cases (motive := fun _ => ℝ) 1 (u i) t)
  have hΦ : Continuous Φ := hψ.comp (continuous_pi fun _ => by
    have hc (σ : ∀ i, Fin ((M i).size + 1)) i : Continuous (fun u : ∀ j, Fin (M j).size → ℝ =>
        Fin.cases (motive := fun _ => ℝ) (1 : ℝ) (u i) (σ i)) := by
      cases σ i using Fin.cases with
      | zero => exact continuous_const
      | succ s =>
        simp only [Fin.cases_succ]
        fun_prop
    unfold evalVecPoly evalPoly
    fun_prop)
  let mg (i : ι) (r : Fin (M i).size) := matchingGaussian (P i).dist ((M i).vars r)
  have h1 := integral_comp_pi_map (fun i =>
      (⟨measurable_pi_iff.mpr (M i).measurable_gauss, rfl⟩ :
        MeasurePreserving _ (ν i) ((ν i).map fun z r => (M i).gauss r z)))
    (g := Φ) hΦ.aestronglyMeasurable
  have h2 := integral_comp_pi_map (fun i =>
      (⟨measurable_pi_iff.mpr fun r =>
          (show Measurable (mg i r) from (ofMatchingGaussian (P i) (M i).vars).measurable_gauss r),
        rfl⟩ : MeasurePreserving _ (stdGaussian (EuclideanSpace ℝ (Ω i)))
          ((stdGaussian (EuclideanSpace ℝ (Ω i))).map fun z r => mg i r z)))
    (g := Φ) hΦ.aestronglyMeasurable
  have hLHS : (fun y : ∀ i, Ω' i => Φ fun i r => (M i).gauss r (y i)) =
      fun y => ψ (evalVecPoly Q fun i t => Fin.cases (fun _ => 1) (M i).gauss t (y i)) :=
    funext fun y => congrArg ψ (funext fun r => congrArg (evalPoly _) (funext fun i =>
      funext fun ⟨v, _⟩ => by cases v <;> rfl))
  have hRHS : (fun z : ∀ i, EuclideanSpace ℝ (Ω i) => Φ fun i r => mg i r (z i)) =
      fun z => ψ (evalVecPoly Q fun i t => Fin.cases (fun _ => 1) (mg i) t (z i)) :=
    funext fun z => congrArg ψ (funext fun r => congrArg (evalPoly _) (funext fun i =>
      funext fun ⟨v, _⟩ => by cases v <;> rfl))
  rw [← hLHS, h1, congrArg Measure.pi (funext fun i => (M i).map_gauss_eq_matchingGaussian),
    ← h2, hRHS]
  exact integral_congr_ae (ae_of_all _ fun z => congrArg ψ (funext fun r =>
    evalVecPoly_matchingGaussian_eq_fourier E M Q z r))

/-- **Correlated / non-orthonormal matching Gaussian `C^3` invariance** for degree-bounded
multilinear polynomials: a preceding smooth step toward [Mossel2010], Corollary 4.3 and
[Raghavendra2009Thesis], Theorem 3.2 and Lemma 7.4.4 (leaving nonsmooth functionals, noise-tail
truncation, and CSP payoff specialization open). -/
theorem abs_expect_sub_integral_le
    (M : ∀ i, MatchingGaussianFamily (P i) (ν i))
    {α : ℝ} (hα0 : 0 < α) (hmin : ∀ i, α ≤ (P i).minAtom)
    {k : ℕ} (Q : (∀ i, Fin ((M i).size + 1)) → Fin d → ℝ)
    (hdeg : ∀ σ r, k < multiDeg σ → Q σ r = 0)
    {V τ : ℝ}
    (hvar : vecVariance (fun i => (P i).dist) (fun x => evalVecPoly Q fun i t =>
      Fin.cases (fun _ => 1) (M i).vars t (x i)) ≤ V)
    (hinf : ∀ i, vecInfluence (fun j => (P j).dist) i (fun x => evalVecPoly Q fun j t =>
      Fin.cases (fun _ => 1) (M j).vars t (x j)) ≤ τ)
    {ψ : (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ 3 ψ) {B : ℝ}
    (hB : ∀ z r₁ r₂ r₃,
      |iteratedFDeriv ℝ 3 ψ z ![Pi.single r₁ 1, Pi.single r₂ 1, Pi.single r₃ 1]| ≤ B) :
    |(prodDist P).expect (fun x => ψ (evalVecPoly Q fun i t =>
        Fin.cases (fun _ => 1) (M i).vars t (x i))) -
      ∫ y, ψ (evalVecPoly Q fun i t =>
        Fin.cases (fun _ => 1) (M i).gauss t (y i)) ∂Measure.pi ν| ≤
      B / 3 * (k : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) * V * (8 * α ^ (-(1 / 2 : ℝ))) ^ k * √τ := by
  let E := fun i => OrthonormalBasisEnsemble.ofGramSchmidt (P i)
  let F : (∀ i, Ω i) → Fin d → ℝ :=
    fun x => evalVecPoly Q fun i t => Fin.cases (fun _ => 1) (M i).vars t (x i)
  have hF_deg : ∀ τ r, k < multiDeg τ → fourierCoeff E (fun x => F x r) τ = 0 := fun τ r hτk => by
    rw [fourierCoeff_evalVecPoly_vars E M Q r τ]
    refine sum_eq_zero fun σ _ => ?_
    by_cases hσk : k < multiDeg σ
    · simp [hdeg σ r hσk]
    · obtain ⟨i₀, hσ0, hτ0⟩ : ∃ i, σ i = 0 ∧ τ i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hτk.not_ge ((card_le_card fun i hi => by
          by_contra hni
          exact mem_multiSupport.mp hi (hall i (not_not.mp (mt mem_multiSupport.mpr hni)))).trans
          (not_lt.mp hσk))
      rw [prod_eq_zero (mem_univ i₀) (by simpa [hσ0] using (E i₀).expect_basis_of_ne_zero hτ0),
        mul_zero]
  rw [integral_comp_evalVecPoly_eq E M Q hψ.continuous]
  exact abs_expect_sub_integral_matchingGaussian_le P E F hα0 hmin hF_deg hvar hinf hψ hB
end ProductFamily
end MatchingGaussianFamily
end CorrelatedEnsembles

/-! ### 6. Concrete non-vacuity and boundary witnesses -/

section Witnesses
/-- Biased Bernoulli `p = 1 / 3` has `E[χ₁³] = 1 / √2 ≠ 0`, witnessing non-zero third moments. -/
private example :
    let P := FiniteProbSpace.bernoulli (1 / 3 : ℝ) (by norm_num) (by norm_num)
    let χ : Bool → ℝ := fun b => if b then √2 else -(1 / √2)
    P.dist.expect χ = 0 ∧ P.dist.expect (fun b => χ b ^ 2) = 1 ∧
      P.dist.expect (fun b => χ b ^ 3) ≠ 0 := by
  intro P χ
  have hsq : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hpos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hval (k : ℕ) : P.dist.expect (fun b => χ b ^ k) =
      (1 / 3 : ℝ) * √2 ^ k + (2 / 3 : ℝ) * (-(1 / √2)) ^ k := by
    simp only [FinDist.expect, Fintype.sum_bool, P, FiniteProbSpace.bernoulli_pmf_true,
      FiniteProbSpace.bernoulli_pmf_false, χ, ↓reduceIte, Bool.false_eq_true]
    ring
  refine ⟨by
      simpa only [pow_one] using (hval 1).trans (by
        field_simp [hpos.ne']
        nlinarith [hsq]),
    (hval 2).trans (by
      field_simp [hpos.ne']
      nlinarith [hsq]),
    ((hval 3).trans (by
      field_simp [hpos.ne']
      have h6 : √(2 : ℝ) ^ 6 = 8 := (by ring : √(2 : ℝ) ^ 6 = (√(2 : ℝ) ^ 2) ^ 3).trans (by
        rw [hsq]
        norm_num)
      nlinarith [hsq, h6] : _ = 1 / √2)).symm ▸ (div_pos one_pos hpos).ne'⟩
/-- Non-constant `d = 2, k = 1, B = 1, τ = 1 / 4` witness for `mossel_vector_invariance`. -/
private example :
    let P : Fin 2 → FiniteProbSpace Bool :=
      fun _ => FiniteProbSpace.bernoulli (1 / 3 : ℝ) (by norm_num) (by norm_num)
    let E := fun i => OrthonormalBasisEnsemble.ofGramSchmidt (P i)
    let s : ∀ j : Fin 2, Fin ((E j).dim + 1) := Pi.single 0 1
    let F : (Fin 2 → Bool) → Fin 2 → ℝ := fun x _ => (1 / 2 : ℝ) * prodBasis E s x
    let ψ : (Fin 2 → ℝ) → ℝ := fun z => Real.sin (z 0)
    |(prodDist P).expect (fun x => ψ (F x)) -
      ∫ z, ψ (evalVecPoly (fun σ r => fourierCoeff E (fun x => F x r) σ)
          (fun i j => (E i).toMatchingGaussianEnsemble.basis j (z i)))
        ∂Measure.pi fun _ : Fin 2 => stdGaussian (EuclideanSpace ℝ Bool)| ≤
      1 / 3 * (1 : ℝ) * (2 : ℝ) ^ 3 * (8 * (1 / 3 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 1 * √(1 / 4 : ℝ) := by
  intro P E s F ψ
  have hcoeff r σ : fourierCoeff E (fun x => F x r) σ = if s = σ then (1 / 2 : ℝ) else 0 := by
    rw [show (fun x => F x r) = fun x => (1 / 2 : ℝ) * prodBasis E s x from rfl,
      fourierCoeff_const_mul, fourierCoeff_prodBasis]
    split_ifs <;> ring
  have hle : multiDeg s ≤ 1 := (card_le_card (t := {0}) fun j hj => by
    by_contra hji
    exact mem_multiSupport.mp hj (by simp [s, Pi.single_eq_of_ne (by simpa using hji)])).trans_eq
    (card_singleton 0)
  have hdeg : ∀ σ r, 1 < multiDeg σ → fourierCoeff E (fun x => F x r) σ = 0 := fun σ r hσ => by
    rw [hcoeff r, ite_eq_right_iff.mpr fun (h : s = σ) => absurd (h ▸ hle) hσ.not_ge]
  have hsq r σ : fourierCoeff E (fun x => F x r) σ ^ 2 = if s = σ then (1 / 4 : ℝ) else 0 := by
    rw [hcoeff r]
    split_ifs <;> norm_num
  have hvar (r : Fin 2) : (prodDist P).variance (fun x => F x r) ≤ 1 := by
    rw [variance_eq_sum_fourierCoeff_sq E]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => sq_nonneg _).trans
      ((by simp [hsq] : (∑ σ, fourierCoeff E (fun x => F x r) σ ^ 2) = 1 / 4).trans_le
        (by norm_num))
  have hinf (i r : Fin 2) : influence (fun j => (P j).dist) i (fun x => F x r) ≤ 1 / 4 := by
    rw [influence_eq_sum_fourierCoeff E i]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => sq_nonneg _).trans_eq
      (by simp [hsq])
  have hψ : ContDiff ℝ 3 ψ := Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0)
  have hB z r₁ r₂ r₃ :
      |iteratedFDeriv ℝ 3 ψ z ![Pi.single r₁ 1, Pi.single r₂ 1, Pi.single r₃ 1]| ≤ 1 := by
    let L : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
    rw [show ψ = Real.sin ∘ L from rfl, L.iteratedFDeriv_comp_right (n := 3) Real.contDiff_sin z
      le_rfl]
    have h1 := (iteratedFDeriv ℝ 3 Real.sin (L z)).le_opNorm
      (fun j => L (![Pi.single r₁ 1, Pi.single r₂ 1, Pi.single r₃ 1] j))
    rw [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      show iteratedDeriv 3 Real.sin (L z) = -Real.cos (L z) by
        simp [iteratedDeriv_succ, Real.deriv_sin],
      Real.norm_eq_abs, abs_neg] at h1
    refine h1.trans ((mul_le_mul (Real.abs_cos_le_one _) (Finset.prod_le_one₀ (fun _ _ =>
      norm_nonneg _) fun j _ => by
        fin_cases j <;> simp [L, Pi.single_apply] <;> split_ifs <;> norm_num)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one).trans_eq (mul_one _))
  have hη := (mossel_eta_bounds (α := 1 / 3) (by norm_num) (by norm_num)).2.2.1
  have hmin : ∀ i, (1 / 3 : ℝ) ≤ (P i).minAtom := fun _ =>
    (FiniteProbSpace.bernoulli_minAtom _ _).symm ▸ (by norm_num)
  exact (mossel_vector_invariance P E F (fun i => (E i).toMatchingGaussianEnsemble) (fun _ => rfl)
    (by norm_num) hmin
    (fun i => (E i).isHypercontractive_toMatchingGaussianEnsemble (by norm_num) hη)
    hdeg hvar hinf hψ hB).trans_eq (by norm_num)
end Witnesses

end Cslib.Probability.ProductSpace
