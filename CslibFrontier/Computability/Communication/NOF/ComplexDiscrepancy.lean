/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.NOF.Discrepancy
public import CslibFrontier.Computability.Communication.NOF.GeneralizedInnerProduct
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import CslibFrontier.Probability.PMF.UniformBridge
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex multiparty NOF discrepancy, cylinder-intersection norm, and phase-product tensors

Extends `CslibFrontier.Computability.Communication.NOF.Discrepancy` [BabaiNisanSzegedy1992;
Jukna2012] with complex multiparty NOF discrepancy (`NOF.complexDiscrepancy`,
`NOF.complexDiscrepancyUnif`) and the primal complex cylinder-intersection `ℓ¹` norm
(`NOF.complexCylinderNorm`). For `k ≥ 2`, `m : ℕ`, and `β : Fin m → ℝ` in `[0, 2π]` with
`β̃ t = min (β t) (2π - β t)` (`NOF.foldedAngle`), an elementary PSD Kronecker-kernel iteration
with explicit 2×2 Hadamard diagonalization and telescoping cylinder shares (`NOF.telescopingShare`)
proves the exact identities `disc_unif^ℂ(T_β^(k)) = ∏ t, cos (β̃ t / 2 ^ k)` and
`μ_NOF^ℂ(T_β^(k)) = ∏ t, cos ((π - β̃ t) / 2 ^ k) / cos (π / 2 ^ k)`, sharpening the uniform
discrepancy bound on `NOF.gip` to `cos (π / 2 ^ k) ^ m`.

## Main definitions

* `Cslib.Communication.NOF.complexDiscrepancy`, `Cslib.Communication.NOF.complexDiscrepancyUnif`:
  complex NOF discrepancy under `ν` and under the uniform distribution.
* `Cslib.Communication.NOF.HasComplexCylinderDecomp`,
  `Cslib.Communication.NOF.complexCylinderNorm`: cylinder-intersection decompositions and `μ_NOF^ℂ`.
* `Cslib.Communication.NOF.foldedAngle`, `Cslib.Communication.NOF.phaseProductTensor`,
  `Cslib.Communication.NOF.telescopingShare`, `Cslib.Communication.NOF.paritySign`: phase-product
  tensors `T_β^(k)` and telescoping cylinder shares.

## Main results

* `Cslib.Communication.NOF.discrepancy_le_complexDiscrepancy`,
  `Cslib.Communication.NOF.norm_expect_conj_mul_le_complexCylinderNorm_mul`: Boolean comparison and
  primal–dual norm inequality.
* `Cslib.Communication.NOF.complexDiscrepancyUnif_phaseProductTensor`,
  `Cslib.Communication.NOF.complexCylinderNorm_phaseProductTensor`: exact discrepancy and `μ_NOF^ℂ`
  of `phaseProductTensor k m β`.
* `Cslib.Communication.NOF.discrepancy_gip_le_cos_pow`: `cos (π / 2 ^ k) ^ m` uniform discrepancy
  bound for `NOF.gip`.

## References

* [L. Babai, N. Nisan and M. Szegedy, *Multiparty protocols, pseudorandom generators for logspace,
  and time-space trade-offs*][BabaiNisanSzegedy1992]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

public section

namespace Cslib.Communication.NOF

open Finset Function BitString Probability Complex
open scoped BigOperators ENNReal

/-! ### Analytic helpers -/

section Helpers

private theorem norm_exp_I_mul_real (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I r

private theorem mul_star_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp

private theorem norm_expect_complex_le {α : Type*} [Fintype α] (f : α → ℂ) :
    ‖𝔼 a : α, f a‖ ≤ 𝔼 a : α, ‖f a‖ := by
  rcases isEmpty_or_nonempty α with _ | _
  · simp
  · rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, norm_div,
      Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)

private theorem star_expect_complex {α : Type*} [Fintype α] (f : α → ℂ) :
    star (𝔼 a : α, f a) = 𝔼 a : α, star (f a) := by
  simp only [Fintype.expect_eq_sum_div_card, star_div₀, star_sum, star_natCast]

private theorem re_expect_complex {α : Type*} [Fintype α] (f : α → ℂ) :
    (𝔼 a : α, f a).re = 𝔼 a : α, (f a).re := by
  simp only [Fintype.expect_eq_sum_div_card, Complex.div_natCast_re, Complex.re_sum]

private theorem bitVal_complex_prod {α : Type*} (s : Finset α) (f : α → Bool) :
    bitVal ℂ (∏ a ∈ s, f a) = ∏ a ∈ s, bitVal ℂ (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, prod_empty]; rfl
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, ← ih, Bool.mul_eq_and]; cases f a <;> simp

private theorem ofReal_prod_bitVal {α : Type*} (s : Finset α) (f : α → Bool) :
    ((∏ a ∈ s, bitVal ℝ (f a) : ℝ) : ℂ) = ∏ a ∈ s, bitVal ℂ (f a) := by
  rw [Complex.ofReal_prod]; exact prod_congr rfl fun a _ => by cases f a <;> simp

private theorem card_bitString_eq (m : ℕ) : (Fintype.card (BitString m) : ℝ) = (2 : ℝ) ^ m := by
  simp [BitString]

private theorem four_le_two_pow {k : ℕ} (hk : 2 ≤ k) : (4 : ℝ) ≤ (2 : ℝ) ^ k :=
  Nat.cast_le.mpr ((show 4 = 2 ^ 2 by norm_num).trans_le (Nat.pow_le_pow_right (by norm_num) hk))
    |>.trans_eq (by norm_num)

private theorem cos_div_two_pow_nonneg {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx0 : 0 ≤ x)
    (hxpi : x ≤ Real.pi) : 0 ≤ Real.cos (x / (2 : ℝ) ^ k) :=
  Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [div_nonneg hx0 (by positivity : (0 : ℝ) ≤ 2 ^ k)],
     (div_le_div_of_nonneg_right hxpi (by positivity)).trans
       ((div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (four_le_two_pow hk)).trans
         (by linarith [Real.pi_pos]))⟩

/-- Positivity of `cos (π / 2 ^ k)` for `k ≥ 2`. -/
theorem cos_pi_div_two_pow_pos {k : ℕ} (hk : 2 ≤ k) : 0 < Real.cos (Real.pi / (2 : ℝ) ^ k) :=
  Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)],
     (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (four_le_two_pow hk)).trans_lt
       (by linarith [Real.pi_pos])⟩

private theorem exp_I_mul_two_pi_int_bitVal (n : ℤ) (b : Bool) :
    Complex.exp (Complex.I * ((n * (2 * Real.pi) : ℝ) : ℂ) * bitVal ℂ b) = 1 := by
  cases b
  · simp [bitVal_false]
  · simp only [bitVal_true, mul_one]
    rw [show Complex.I * ((n * (2 * Real.pi) : ℝ) : ℂ) = n * (2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]

private theorem exp_I_signed_pi_bitVal {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (b : Bool) :
    Complex.exp (Complex.I * ((σ * Real.pi : ℝ) : ℂ) * bitVal ℂ b) =
      Complex.exp (Complex.I * (Real.pi : ℂ) * bitVal ℂ b) := by
  cases b
  · simp [bitVal_false]
  · rcases hσ with rfl | rfl
    · simp
    · simp only [bitVal_true, mul_one, neg_mul, one_mul, Complex.ofReal_neg, mul_neg,
        Complex.exp_neg, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I, inv_neg, inv_one]

end Helpers

/-! ### Complex NOF discrepancy and cylinder-intersection norm -/

section ComplexNorms

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {X : ι → Type*} [∀ i, Fintype (X i)]

/-- Complex multiparty NOF discrepancy of `T : (∀ i, X i) → ℂ` under a distribution `ν`:
`sup_{‖g_i‖_∞ ≤ 1} ‖∑ x, ν(x) * T x * ∏ i, g i (view i x)‖`. -/
@[expose] noncomputable def complexDiscrepancy (ν : PMF (∀ i, X i))
    (T : (∀ i, X i) → ℂ) : ℝ :=
  ⨆ g : {g : ∀ i, View X i → ℂ // ∀ i v, ‖g i v‖ ≤ 1},
    ‖∑ x, ((ν x).toReal : ℂ) * T x * ∏ i, g.val i (view i x)‖

/-- Uniform complex multiparty NOF discrepancy of `T : (∀ i, X i) → ℂ`. -/
@[expose] noncomputable def complexDiscrepancyUnif [∀ i, Nonempty (X i)]
    (T : (∀ i, X i) → ℂ) : ℝ :=
  complexDiscrepancy (PMF.uniformOfFintype (∀ i, X i)) T

private theorem norm_sum_pmf_mul_prod_le (ν : PMF (∀ i, X i)) (T : (∀ i, X i) → ℂ)
    (g : ∀ i, View X i → ℂ) (hg : ∀ i v, ‖g i v‖ ≤ 1) :
    ‖∑ x, ((ν x).toReal : ℂ) * T x * ∏ i, g i (view i x)‖ ≤ ∑ x, (ν x).toReal * ‖T x‖ := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, norm_prod]
  exact mul_le_of_le_one_right (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hg i (view i x))

theorem norm_sum_mul_prod_le_complexDiscrepancy (ν : PMF (∀ i, X i)) (T : (∀ i, X i) → ℂ)
    (g : ∀ i, View X i → ℂ) (hg : ∀ i v, ‖g i v‖ ≤ 1) :
    ‖∑ x, ((ν x).toReal : ℂ) * T x * ∏ i, g i (view i x)‖ ≤ complexDiscrepancy ν T :=
  le_ciSup (f := fun g : {g : ∀ i, View X i → ℂ // ∀ i v, ‖g i v‖ ≤ 1} =>
      ‖∑ x, ((ν x).toReal : ℂ) * T x * ∏ i, g.val i (view i x)‖)
    ⟨∑ x, (ν x).toReal * ‖T x‖,
      by rintro _ ⟨h, rfl⟩; exact norm_sum_pmf_mul_prod_le ν T h.val h.property⟩
    ⟨g, hg⟩

theorem complexDiscrepancy_le {ν : PMF (∀ i, X i)} {T : (∀ i, X i) → ℂ} {B : ℝ}
    (hB : ∀ g : ∀ i, View X i → ℂ, (∀ i v, ‖g i v‖ ≤ 1) →
      ‖∑ x, ((ν x).toReal : ℂ) * T x * ∏ i, g i (view i x)‖ ≤ B) :
    complexDiscrepancy ν T ≤ B := by
  have : Nonempty {g : ∀ i, View X i → ℂ // ∀ i v, ‖g i v‖ ≤ 1} :=
    ⟨⟨fun _ _ => 0, fun _ _ => by simp⟩⟩
  exact ciSup_le fun g => hB g.val g.property

theorem complexDiscrepancy_nonneg (ν : PMF (∀ i, X i)) (T : (∀ i, X i) → ℂ) :
    0 ≤ complexDiscrepancy ν T :=
  (norm_nonneg _).trans
    (norm_sum_mul_prod_le_complexDiscrepancy ν T (fun _ _ => 0) (fun _ _ => by simp))

/-- Uniform sum rewrite for `complexDiscrepancyUnif`. -/
theorem sum_uniform_eq_expect [∀ i, Nonempty (X i)] (f : (∀ i, X i) → ℂ) :
    ∑ x : ∀ i, X i, ((PMF.uniformOfFintype (∀ i, X i) x).toReal : ℂ) * f x = 𝔼 x, f x := by
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_div]
  refine sum_congr rfl fun x _ => ?_
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_inv_mul]

private theorem sum_uniform_mul_prod [∀ i, Nonempty (X i)] (T : (∀ i, X i) → ℂ)
    (g : ∀ i, View X i → ℂ) :
    ∑ x, ((PMF.uniformOfFintype (∀ i, X i) x).toReal : ℂ) * T x * ∏ i, g i (view i x) =
      𝔼 x, T x * ∏ i, g i (view i x) := by
  rw [← sum_uniform_eq_expect]; exact sum_congr rfl fun _ _ => by ring

theorem norm_expect_mul_prod_le_complexDiscrepancyUnif [∀ i, Nonempty (X i)]
    (T : (∀ i, X i) → ℂ) (g : ∀ i, View X i → ℂ) (hg : ∀ i v, ‖g i v‖ ≤ 1) :
    ‖𝔼 x, T x * ∏ i, g i (view i x)‖ ≤ complexDiscrepancyUnif T := by
  rw [← sum_uniform_mul_prod]; exact norm_sum_mul_prod_le_complexDiscrepancy _ T g hg

theorem complexDiscrepancyUnif_le [∀ i, Nonempty (X i)] {T : (∀ i, X i) → ℂ} {B : ℝ}
    (hB : ∀ g : ∀ i, View X i → ℂ, (∀ i v, ‖g i v‖ ≤ 1) →
      ‖𝔼 x, T x * ∏ i, g i (view i x)‖ ≤ B) :
    complexDiscrepancyUnif T ≤ B :=
  complexDiscrepancy_le fun g hg => by rw [sum_uniform_mul_prod]; exact hB g hg

theorem complexDiscrepancyUnif_nonneg [∀ i, Nonempty (X i)] (T : (∀ i, X i) → ℂ) :
    0 ≤ complexDiscrepancyUnif T := complexDiscrepancy_nonneg _ T

/-- Boolean NOF discrepancy is bounded above by complex NOF discrepancy. -/
theorem discrepancy_le_complexDiscrepancy (ν : PMF (∀ i, X i)) (f : (∀ i, X i) → Bool) :
    discrepancy ν f ≤ complexDiscrepancy ν (fun x => (signVal (f x) : ℂ)) := by
  obtain ⟨φ, hφ⟩ := ViewProtocol.exists_abs_sum_eq_discrepancy view ν f; rw [discrepancy, ← hφ]
  let g : ∀ i, View X i → ℂ := fun i v => if φ i v = true then 1 else 0
  have hcast : ∑ x, ((ν x).toReal : ℂ) * (signVal (f x) : ℂ) * ∏ i, g i (view i x) =
      ((∑ x with x ∈ cylinderIntersection φ, (ν x).toReal * signVal (f x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ cylinderIntersection φ
    · rw [ite_eq_left hx,
        prod_eq_one fun i _ => by simp [g, ViewProtocol.mem_viewCylinder.mp hx i],
        mul_one, Complex.ofReal_mul]
    · obtain ⟨i, hi⟩ := not_forall.mp (ViewProtocol.mem_viewCylinder.not.mp hx)
      rw [ite_eq_right hx, prod_eq_zero (mem_univ i) (by simp [g, hi]), mul_zero]
  have hle := norm_sum_mul_prod_le_complexDiscrepancy ν (fun x => (signVal (f x) : ℂ)) g
    fun i v => by dsimp [g]; split_ifs <;> simp
  rwa [hcast, Complex.norm_real, Real.norm_eq_abs] at hle

/-- Unit-modulus cylinder gauge transformations preserve `complexDiscrepancyUnif`. -/
theorem complexDiscrepancyUnif_mul_unitCylinder [∀ i, Nonempty (X i)] (T : (∀ i, X i) → ℂ)
    (u : ∀ i, View X i → ℂ) (hu : ∀ i v, ‖u i v‖ = 1) :
    complexDiscrepancyUnif (fun x => T x * ∏ i, u i (view i x)) = complexDiscrepancyUnif T := by
  refine le_antisymm ?_ ?_
  · refine complexDiscrepancyUnif_le fun g hg => ?_
    simp_rw [mul_assoc, ← prod_mul_distrib]
    exact norm_expect_mul_prod_le_complexDiscrepancyUnif T (fun i v => u i v * g i v)
      fun i v => by rw [norm_mul, hu i v, one_mul]; exact hg i v
  · refine complexDiscrepancyUnif_le fun g hg => ?_
    simp_rw [show ∀ x, T x * ∏ i, g i (view i x) =
      (T x * ∏ i, u i (view i x)) * ∏ i, (star (u i (view i x)) * g i (view i x)) from fun x => by
        rw [mul_assoc, ← prod_mul_distrib]; congr 1
        exact prod_congr rfl fun i _ => by
          rw [← mul_assoc, mul_star_eq_one_of_norm_eq_one (hu i (view i x)), one_mul]]
    exact norm_expect_mul_prod_le_complexDiscrepancyUnif
      (fun x => T x * ∏ i, u i (view i x)) (fun i v => star (u i v) * g i v)
      fun i v => by rw [norm_mul, norm_star, hu i v, one_mul]; exact hg i v

/-- A finite complex cylinder-intersection decomposition of `T` with total `ℓ¹` weight `≤ B`. -/
@[expose] def HasComplexCylinderDecomp (B : ℝ) (T : (∀ i, X i) → ℂ) : Prop :=
  ∃ (R : ℕ) (c : Fin R → ℂ) (g : Fin R → ∀ i, View X i → ℂ),
    (∀ ℓ i v, ‖g ℓ i v‖ ≤ 1) ∧ (∑ ℓ, ‖c ℓ‖ ≤ B) ∧ (∀ x, T x = ∑ ℓ, c ℓ * ∏ i, g ℓ i (view i x))

/-- The primal complex cylinder-intersection norm `μ_NOF^ℂ(T)` in `ℝ≥0∞` (taking value `⊤` when no
finite cylinder-intersection decomposition exists, e.g. for non-constant `1`-party tensors). -/
@[expose] noncomputable def complexCylinderNorm (T : (∀ i, X i) → ℂ) : ℝ≥0∞ :=
  ⨅ (B : ℝ) (_ : HasComplexCylinderDecomp B T), ENNReal.ofReal B

omit [DecidableEq ι] [∀ i, Fintype (X i)] in
theorem hasComplexCylinderDecomp_nonneg {B : ℝ} {T : (∀ i, X i) → ℂ}
    (h : HasComplexCylinderDecomp B T) : 0 ≤ B := by
  rcases h with ⟨_, _, _, _, hB, _⟩; exact (sum_nonneg fun _ _ => norm_nonneg _).trans hB

omit [DecidableEq ι] [∀ i, Fintype (X i)] in
theorem complexCylinderNorm_le {B : ℝ} {T : (∀ i, X i) → ℂ}
    (h : HasComplexCylinderDecomp B T) : complexCylinderNorm T ≤ ENNReal.ofReal B :=
  iInf₂_le B h

omit [DecidableEq ι] [∀ i, Fintype (X i)] in
theorem le_complexCylinderNorm {L : ℝ≥0∞} {T : (∀ i, X i) → ℂ}
    (hL : ∀ B, HasComplexCylinderDecomp B T → L ≤ ENNReal.ofReal B) : L ≤ complexCylinderNorm T :=
  le_iInf₂ hL

omit [DecidableEq ι] [∀ i, Fintype (X i)] in
theorem complexCylinderNorm_eq_top_of_not_decomp {T : (∀ i, X i) → ℂ}
    (h : ∀ B, ¬ HasComplexCylinderDecomp B T) : complexCylinderNorm T = ⊤ :=
  eq_top_iff.mpr (le_complexCylinderNorm fun B hB => (h B hB).elim)

omit [DecidableEq ι] [∀ i, Fintype (X i)] in
/-- Every complex `k`-party tensor with `k ≥ 2` admits a finite cylinder-intersection
decomposition. -/
theorem exists_hasComplexCylinderDecomp_of_two_le [∀ i, Finite (X i)] (hk : 2 ≤ Fintype.card ι)
    (T : (∀ i, X i) → ℂ) : ∃ B, HasComplexCylinderDecomp B T := by
  classical
  let _ : ∀ i, Fintype (X i) := fun i => Fintype.ofFinite (X i)
  let e : Fin (Fintype.card (∀ i, X i)) ≃ (∀ i, X i) := (Fintype.equivFin (∀ i, X i)).symm
  refine ⟨∑ a, ‖T a‖, Fintype.card (∀ i, X i), fun ℓ => T (e ℓ),
    fun ℓ i v => if ∀ j : {j // j ≠ i}, v j = e ℓ j.val then 1 else 0, ?_,
    le_of_eq (Equiv.sum_comp e fun a => ‖T a‖), ?_⟩
  · intro ℓ i v; dsimp only; split_ifs <;> simp
  · intro x
    rw [Equiv.sum_comp e (fun a => T a * ∏ i,
      if ∀ j : {j // j ≠ i}, view i x j = a j.val then 1 else 0), Finset.sum_eq_single x]
    · have hprod : ∏ i, (if ∀ j : {j // j ≠ i}, view i x j = x j.val then (1 : ℂ) else 0) = 1 :=
        prod_eq_one fun i _ => ite_eq_left fun _ => rfl
      rw [hprod, mul_one]
    · intro a _ hax
      obtain ⟨j₀, hj₀⟩ : ∃ j₀, x j₀ ≠ a j₀ := Function.ne_iff.mp (Ne.symm hax)
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, i₀ ≠ j₀ := by
        by_contra h; push Not at h
        have hle1 := Fintype.card_le_one_iff_subsingleton.mpr ⟨fun u v => (h u).trans (h v).symm⟩
        omega
      rw [prod_eq_zero (mem_univ i₀) (ite_eq_right fun hall => hj₀ (hall ⟨j₀, hi₀.symm⟩)), mul_zero]
    · intro hx; exact absurd (mem_univ x) hx

theorem norm_expect_conj_mul_le_of_decomp [∀ i, Nonempty (X i)] {B : ℝ}
    {T : (∀ i, X i) → ℂ} (hT : HasComplexCylinderDecomp B T) (A : (∀ i, X i) → ℂ) :
    ‖𝔼 x, star (T x) * A x‖ ≤ B * complexDiscrepancyUnif A := by
  rcases hT with ⟨R, c, g, hg, hB, hTeq⟩
  have hrewrite : 𝔼 x, star (T x) * A x =
      ∑ ℓ : Fin R, star (c ℓ) * 𝔼 x, A x * ∏ i, star (g ℓ i (view i x)) := by
    sum_ring [Fintype.expect_eq_sum_div_card, hTeq, star_sum, star_mul', star_prod, div_eq_mul_inv]
  rw [hrewrite]
  calc ‖∑ ℓ : Fin R, star (c ℓ) * 𝔼 x, A x * ∏ i, star (g ℓ i (view i x))‖
      ≤ ∑ ℓ : Fin R, ‖c ℓ‖ * complexDiscrepancyUnif A :=
        (norm_sum_le _ _).trans (sum_le_sum fun ℓ _ => by
          rw [norm_mul, norm_star]
          exact mul_le_mul_of_nonneg_left (norm_expect_mul_prod_le_complexDiscrepancyUnif A
            (fun i v => star (g ℓ i v)) fun i v => by rw [norm_star]; exact hg ℓ i v)
            (norm_nonneg _))
    _ ≤ B * complexDiscrepancyUnif A := by
        rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hB (complexDiscrepancyUnif_nonneg A)

/-- Duality lower bound: `‖𝔼 x, star (T x) * A x‖ ≤ μ_NOF^ℂ(T) * disc_unif^ℂ(A)` for `k ≥ 2`. -/
theorem norm_expect_conj_mul_le_complexCylinderNorm_mul [∀ i, Nonempty (X i)]
    (hk : 2 ≤ Fintype.card ι) (T A : (∀ i, X i) → ℂ) :
    ENNReal.ofReal ‖𝔼 x, star (T x) * A x‖ ≤
      complexCylinderNorm T * ENNReal.ofReal (complexDiscrepancyUnif A) := by
  by_cases hA : complexDiscrepancyUnif A = 0
  · obtain ⟨B, hB⟩ := exists_hasComplexCylinderDecomp_of_two_le hk T
    have hle := norm_expect_conj_mul_le_of_decomp hB A
    rw [hA, mul_zero] at hle
    have h0 : ‖𝔼 x, star (T x) * A x‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0, hA, ENNReal.ofReal_zero, mul_zero]
  · have hApos : 0 < complexDiscrepancyUnif A :=
      lt_of_le_of_ne (complexDiscrepancyUnif_nonneg A) (Ne.symm hA)
    have hA_ne0 : ENNReal.ofReal (complexDiscrepancyUnif A) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hApos).ne'
    rw [← ENNReal.div_le_iff hA_ne0 ENNReal.ofReal_ne_top]
    refine le_complexCylinderNorm fun B hB =>
      (ENNReal.div_le_iff hA_ne0 ENNReal.ofReal_ne_top).mpr ?_
    rw [← ENNReal.ofReal_mul (hasComplexCylinderDecomp_nonneg hB)]
    exact ENNReal.ofReal_le_ofReal (norm_expect_conj_mul_le_of_decomp hB A)

end ComplexNorms

/-! ### Phase-product tensors and telescoping cylinder shares -/

section PhaseProductDefs

/-- The folded phase angle `β̃ = min β (2π - β)` in `[0, π]` for `β ∈ [0, 2π]`. -/
@[expose] noncomputable def foldedAngle (β : ℝ) : ℝ := min β (2 * Real.pi - β)

theorem foldedAngle_nonneg {β : ℝ} (h0 : 0 ≤ β) (h2 : β ≤ 2 * Real.pi) : 0 ≤ foldedAngle β :=
  le_min h0 (by linarith)

theorem foldedAngle_le_pi (β : ℝ) : foldedAngle β ≤ Real.pi := by
  unfold foldedAngle; by_cases h : β ≤ Real.pi
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

@[simp] theorem foldedAngle_pi : foldedAngle Real.pi = Real.pi := by
  unfold foldedAngle; simp [two_mul]

@[simp] theorem foldedAngle_zero : foldedAngle 0 = 0 := by
  unfold foldedAngle; exact min_eq_left (by linarith [Real.pi_pos])

private noncomputable def signedAngle (β : ℝ) : ℝ := if β ≤ Real.pi then β else β - 2 * Real.pi

private theorem abs_signedAngle_eq {β : ℝ} (h0 : 0 ≤ β) (h2 : β ≤ 2 * Real.pi) :
    |signedAngle β| = foldedAngle β := by
  unfold signedAngle foldedAngle; split_ifs with h
  · rw [abs_of_nonneg h0, min_eq_left (by linarith)]
  · rw [abs_of_nonpos (by linarith), min_eq_right (by linarith)]; ring

private theorem abs_signedAngle_le_pi {β : ℝ} (h0 : 0 ≤ β) (h2 : β ≤ 2 * Real.pi) :
    |signedAngle β| ≤ Real.pi := by rw [abs_signedAngle_eq h0 h2]; exact foldedAngle_le_pi β

private theorem exp_I_mul_signedAngle_mul_bitVal (β : ℝ) (b : Bool) :
    Complex.exp (Complex.I * (signedAngle β : ℂ) * bitVal ℂ b) =
      Complex.exp (Complex.I * (β : ℂ) * bitVal ℂ b) := by
  unfold signedAngle; split_ifs
  · rfl
  · rw [show Complex.I * ((β - 2 * Real.pi : ℝ) : ℂ) * bitVal ℂ b =
        Complex.I * (β : ℂ) * bitVal ℂ b +
          Complex.I * (((-1 : ℤ) * (2 * Real.pi) : ℝ) : ℂ) * bitVal ℂ b by push_cast; ring,
      Complex.exp_add, exp_I_mul_two_pi_int_bitVal, mul_one]

/-- The mixed `k`-party phase-product tensor on `Fin k → BitString m`:
`T_β^(k)(x) = ∏ t : Fin m, exp (i * β t * ∏ j : Fin k, bitVal (x j t))`. -/
@[expose] noncomputable def phaseProductTensor (k m : ℕ) (β : Fin m → ℝ)
    (x : Fin k → BitString m) : ℂ :=
  ∏ t : Fin m, Complex.exp (Complex.I * (β t : ℂ) * ∏ j : Fin k, bitVal ℂ (x j t))

private theorem phaseProductTensor_eq_signed (k m : ℕ) (β : Fin m → ℝ) (x : Fin k → BitString m) :
    phaseProductTensor k m β x = phaseProductTensor k m (fun t => signedAngle (β t)) x :=
  prod_congr rfl fun t _ => by rw [← bitVal_complex_prod, exp_I_mul_signedAngle_mul_bitVal]

/-- At `β ≡ π`, `phaseProductTensor k m (fun _ => π)` is the `±1` sign tensor of `NOF.gip`. -/
theorem phaseProductTensor_pi_eq_signVal_gip (k m : ℕ) (x : Fin k → BitString m) :
    phaseProductTensor k m (fun _ => Real.pi) x = (signVal (gip x) : ℂ) := by
  unfold phaseProductTensor gip
  rw [signVal_sum, Complex.ofReal_prod]
  refine prod_congr rfl fun t _ => ?_
  rw [← bitVal_complex_prod]
  cases (∏ j : Fin k, x j t)
  · simp [bitVal_false, signVal_false]
  · simp only [bitVal_true, mul_one, signVal_true, Complex.ofReal_neg, Complex.ofReal_one]
    rw [mul_comm, Complex.exp_pi_mul_I]

/-- Canonical real cylinder shares `α̃_i` on `{0, 1}^k`: assign each proper subset `S ⊊ Fin k` to
its minimal omitted player `i = min (univ \ S)`. -/
@[expose] noncomputable def telescopingShare (k : ℕ) (i : Fin k)
    (v : View (fun _ : Fin k => Bool) i) : ℝ :=
  (1 / (2 : ℝ) ^ k) *
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter
        (fun S => i ∉ S ∧ ∀ j : Fin k, j ∉ S → i ≤ j),
      (-1 : ℝ) ^ S.card * ∏ j : {j : Fin k // j ≠ i}, if j.val ∈ S then signVal (v j) else 1

/-- Parity sign `s(x) = (-1)^k * ∏ j, signVal (x j) ∈ {-1, +1}`. -/
@[expose] def paritySign (k : ℕ) (x : Fin k → Bool) : ℝ :=
  (-1 : ℝ) ^ k * ∏ j : Fin k, signVal (x j)

theorem paritySign_mem (k : ℕ) (x : Fin k → Bool) : paritySign k x = 1 ∨ paritySign k x = -1 := by
  refine sq_eq_one_iff.mp ?_
  unfold paritySign
  rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow, one_mul, ← Finset.prod_pow]
  exact prod_eq_one fun j _ => by rw [sq, signVal_mul_self]

private theorem expect_exp_I_mul_paritySign {k : ℕ} (hk : 1 ≤ k) (r : ℝ) :
    𝔼 x : Fin k → Bool, Complex.exp (Complex.I * (r : ℂ) * (paritySign k x : ℂ)) =
      (Real.cos r : ℂ) := by
  have hpt : ∀ x : Fin k → Bool, Complex.exp (Complex.I * (r : ℂ) * (paritySign k x : ℂ)) =
      (Real.cos r : ℂ) + Complex.I * (Real.sin r : ℂ) * (paritySign k x : ℂ) := fun x => by
    rcases paritySign_mem k x with h | h <;> rw [h]
    · simp only [Complex.ofReal_one, mul_one, mul_comm Complex.I (r : ℂ), Complex.exp_mul_I]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
    · rw [show Complex.I * (r : ℂ) * ((-1 : ℝ) : ℂ) = ((-r : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]; push_cast; ring
  have hpar0 : 𝔼 x : Fin k → Bool, paritySign k x = 0 := by
    unfold paritySign
    rw [← Finset.mul_expect, ← Fintype.prod_expect (fun (_ : Fin k) (b : Bool) => signVal b),
      show 𝔼 b : Bool, signVal b = 0 by rw [Fintype.expect_bool]; norm_num, prod_const, card_univ,
      Fintype.card_fin, zero_pow (by omega : k ≠ 0), mul_zero]
  simp_rw [hpt]
  rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect,
    Fintype.expect_eq_sum_div_card, ← Complex.ofReal_sum, ← Complex.ofReal_natCast,
    ← Complex.ofReal_div, ← Fintype.expect_eq_sum_div_card, hpar0, Complex.ofReal_zero, mul_zero,
    add_zero]

/-- **Telescoping cylinder-share identity** on `{0, 1}^k`:
`∏ j, bitVal (x j) = ∑ i, telescopingShare k i (view i x) + paritySign k x / 2 ^ k`. -/
theorem prod_bitVal_eq_sum_telescopingShare_add (k : ℕ) (x : Fin k → Bool) :
    ∏ j : Fin k, bitVal ℝ (x j) =
      (∑ i : Fin k, telescopingShare k i (view i x)) + paritySign k x / (2 : ℝ) ^ k := by
  have hbit : ∀ j : Fin k, bitVal ℝ (x j) = (1 / 2 : ℝ) * ((-1 : ℝ) * signVal (x j) + 1) :=
    fun j => by rw [signVal_eq_one_sub_two_mul_bitVal]; ring
  let ownerFilt (i : Fin k) : Finset (Finset (Fin k)) :=
    Finset.univ.filter fun S => i ∉ S ∧ ∀ j : Fin k, j ∉ S → i ≤ j
  have hpart :
      ∑ i : Fin k, ∑ S ∈ ownerFilt i, (-1 : ℝ) ^ S.card *
          ∏ j : {j : Fin k // j ≠ i}, (if j.val ∈ S then signVal (view i x j) else 1) =
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).erase Finset.univ,
          (-1 : ℝ) ^ S.card * ∏ j ∈ S, signVal (x j) := by
    simp_rw [show ∀ i : Fin k, ∑ S ∈ ownerFilt i, (-1 : ℝ) ^ S.card *
        ∏ j : {j : Fin k // j ≠ i}, (if j.val ∈ S then signVal (view i x j) else 1) =
        ∑ S ∈ ownerFilt i, (-1 : ℝ) ^ S.card * ∏ j ∈ S, signVal (x j) from fun i =>
      sum_congr rfl fun S hS => congrArg _ <| by
        have hiS : i ∉ S := (mem_filter.mp hS).2.1
        rw [← Finset.prod_filter]
        exact Finset.prod_nbij (fun j => j.val) (fun _ hj => (mem_filter.mp hj).2)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun j hj => ⟨⟨j, fun hji => hiS (hji ▸ hj)⟩, mem_filter.mpr ⟨mem_univ _, hj⟩, rfl⟩)
          fun _ _ => rfl]
    rw [← Finset.sum_biUnion]
    · refine sum_congr ?_ fun _ _ => rfl
      ext S; simp only [ownerFilt, mem_biUnion, mem_univ, true_and, mem_filter, mem_erase, ne_eq,
        and_true]
      refine ⟨fun ⟨i, hiS, _⟩ hSu => hiS (hSu ▸ mem_univ i), fun hSne => ?_⟩
      have hne : (Finset.univ \ S).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset,
          Finset.univ_subset_iff] at h
        exact hSne h
      exact ⟨(Finset.univ \ S).min' hne, (Finset.mem_sdiff.mp (Finset.min'_mem _ hne)).2,
        fun j hjS => Finset.min'_le _ _ (Finset.mem_sdiff.mpr ⟨mem_univ j, hjS⟩)⟩
    · intro i₁ _ i₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro S hS₁ hS₂
      exact hne (le_antisymm ((mem_filter.mp hS₁).2.2 i₂ (mem_filter.mp hS₂).2.1)
        ((mem_filter.mp hS₂).2.2 i₁ (mem_filter.mp hS₁).2.1))
  calc ∏ j : Fin k, bitVal ℝ (x j)
      = (1 / (2 : ℝ) ^ k) * ∏ j : Fin k, ((-1 : ℝ) * signVal (x j) + 1) := by
          simp_rw [hbit, Finset.prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
            one_div_pow]
    _ = (1 / (2 : ℝ) ^ k) * ∑ S : Finset (Fin k), (-1 : ℝ) ^ S.card * ∏ j ∈ S, signVal (x j) := by
          congr 1; rw [Fintype.prod_add]
          exact sum_congr rfl fun _ _ => by
            rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, prod_const]
    _ = (∑ i : Fin k, telescopingShare k i (view i x)) + paritySign k x / (2 : ℝ) ^ k := by
          rw [← Finset.add_sum_erase _ _ (mem_univ Finset.univ), add_comm, card_univ,
            Fintype.card_fin]
          unfold telescopingShare paritySign
          rw [← Finset.mul_sum, hpart, mul_add, one_div_mul_eq_div, one_div_mul_eq_div]

/-- Exponential form of the telescoping cylinder-share identity:
`∏ i, exp (i * c * α̃_i(view i y))` equals
`exp (i * c * ∏ j, bitVal (y j)) * exp (-i * c * s(y) / 2^k)`. -/
theorem prod_exp_I_telescopingShare (k : ℕ) (c : ℝ) (y : Fin k → Bool) :
    ∏ i : Fin k, Complex.exp (Complex.I * ((c * telescopingShare k i (view i y) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (c : ℂ) * ∏ j : Fin k, bitVal ℂ (y j)) *
        Complex.exp (-Complex.I * (c : ℂ) * ((paritySign k y / (2 : ℝ) ^ k : ℝ) : ℂ)) := by
  rw [← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  have hsum : ∑ i : Fin k, Complex.I * ((c * telescopingShare k i (view i y) : ℝ) : ℂ) =
      Complex.I * (c : ℂ) * ((∑ i : Fin k, telescopingShare k i (view i y) : ℝ) : ℂ) := by
    sum_ring [Complex.ofReal_sum, Complex.ofReal_mul]
  have hsub : ∑ i : Fin k, telescopingShare k i (view i y) =
      (∏ j : Fin k, bitVal ℝ (y j)) - paritySign k y / (2 : ℝ) ^ k := by
    linarith [prod_bitVal_eq_sum_telescopingShare_add k y]
  rw [hsum, hsub, Complex.ofReal_sub, ofReal_prod_bitVal]; ring

end PhaseProductDefs

/-! ### Core PSD-kernel operator-norm iteration (0 external axioms) -/

section PSDKernelIteration

/-- Combine a 4-way sum over `BitString (m + 1) × BitString (m + 1)` with a 2-branch linear
combination of double sums over `BitString m`. -/
private theorem sum_cons_bool_pair_eq {R : Type*} [CommRing R] {m : ℕ}
    (F : BitString (m + 1) → BitString (m + 1) → R) (a b : R)
    (G H : BitString m → BitString m → R)
    (hpt : ∀ x y : BitString m,
      (F (Fin.cons false x) (Fin.cons false y) + F (Fin.cons false x) (Fin.cons true y)) +
        (F (Fin.cons true x) (Fin.cons false y) + F (Fin.cons true x) (Fin.cons true y)) =
      a * G x y + b * H x y) :
    ∑ x : BitString (m + 1), ∑ y : BitString (m + 1), F x y =
      a * (∑ x : BitString m, ∑ y : BitString m, G x y) +
      b * (∑ x : BitString m, ∑ y : BitString m, H x y) := by
  simp_rw [Fin.sum_univ_cons_bool]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact sum_congr rfl fun y _ => hpt x y

private theorem two_term_cs {a b c d U V : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V)
    (ha : a ^ 2 + c ^ 2 = 2 * U ^ 2) (hb : b ^ 2 + d ^ 2 = 2 * V ^ 2) :
    a * b + c * d ≤ 2 * U * V := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have hid : (a * b + c * d) ^ 2 + (a * d - c * b) ^ 2 = (a ^ 2 + c ^ 2) * (b ^ 2 + d ^ 2) := by
    ring
  rw [ha, hb] at hid
  linarith [sq_nonneg (a * d - c * b), show 2 * U ^ 2 * (2 * V ^ 2) = (2 * U * V) ^ 2 by ring]

/-- Explicit 2×2 Hadamard/phase-rotation bilinear bound for `k = 2` on `BitString m`. -/
private theorem norm_sum_phaseProductTensor_two_le (m : ℕ) (θ : Fin m → ℝ)
    (hθ : ∀ t, |θ t| ≤ Real.pi) (u v : BitString m → ℂ) :
    ‖∑ x : BitString m, ∑ y : BitString m,
        phaseProductTensor 2 m θ (Fin.cons x (Fin.cons y Fin.elim0)) * u x * v y‖ ≤
      (∏ t : Fin m, 2 * Real.cos (|θ t| / 4)) *
        Real.sqrt (∑ x : BitString m, ‖u x‖ ^ 2) * Real.sqrt (∑ y : BitString m, ‖v y‖ ^ 2) := by
  induction m with
  | zero =>
    simp only [phaseProductTensor, Fin.prod_univ_zero, one_mul, Finset.univ_unique,
      Finset.sum_singleton, norm_mul, Real.sqrt_sq (norm_nonneg _)]; exact le_rfl
  | succ m ih =>
    let φ : ℝ := θ 0; let θ' : Fin m → ℝ := Fin.tail θ
    have hφ : |φ| ≤ Real.pi := hθ 0; have hθ' : ∀ t, |θ' t| ≤ Real.pi := fun t => hθ t.succ
    let w : ℂ := Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ))
    let wInv : ℂ := Complex.exp (Complex.I * ((-(φ / 2) : ℝ) : ℂ))
    have hw_norm : ‖w‖ = 1 := norm_exp_I_mul_real (φ / 2)
    have hww : w * wInv = 1 := by
      dsimp only [w, wInv]; rw [← Complex.exp_add, show Complex.I * ((φ / 2 : ℝ) : ℂ) +
        Complex.I * ((-(φ / 2) : ℝ) : ℂ) = 0 by push_cast; ring, Complex.exp_zero]
    have hww_sq : w * w = Complex.exp (Complex.I * (φ : ℂ)) := by
      dsimp only [w]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    let up : BitString m → ℂ := fun x => u (Fin.cons false x) + w * u (Fin.cons true x)
    let um : BitString m → ℂ := fun x => u (Fin.cons false x) - w * u (Fin.cons true x)
    let vp : BitString m → ℂ := fun y => v (Fin.cons false y) + w * v (Fin.cons true y)
    let vm : BitString m → ℂ := fun y => v (Fin.cons false y) - w * v (Fin.cons true y)
    let Sp : ℂ := ∑ x, ∑ y,
      phaseProductTensor 2 m θ' (Fin.cons x (Fin.cons y Fin.elim0)) * up x * vp y
    let Sm : ℂ := ∑ x, ∑ y,
      phaseProductTensor 2 m θ' (Fin.cons x (Fin.cons y Fin.elim0)) * um x * vm y
    have hdecomp :
        ∑ x : BitString (m + 1), ∑ y : BitString (m + 1),
            phaseProductTensor 2 (m + 1) θ (Fin.cons x (Fin.cons y Fin.elim0)) * u x * v y =
          ((1 + wInv) / 2) * Sp + ((1 - wInv) / 2) * Sm := by
      have hfactor : ∀ (b c : Bool) (x y : BitString m),
          phaseProductTensor 2 (m + 1) θ
              (Fin.cons (Fin.cons b x) (Fin.cons (Fin.cons c y) Fin.elim0)) =
            (if b && c then Complex.exp (Complex.I * (φ : ℂ)) else 1) *
              phaseProductTensor 2 m θ' (Fin.cons x (Fin.cons y Fin.elim0)) := fun b c x y => by
        unfold phaseProductTensor; rw [Fin.prod_univ_succ]
        refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun t _ => ?_)
        · simp only [Fin.prod_univ_two, Fin.cons_zero, Fin.cons_one, φ]
          cases b <;> cases c <;> simp [bitVal_false, bitVal_true]
        · simp only [Fin.prod_univ_two, Fin.cons_zero, Fin.cons_one, Fin.cons_succ, θ', Fin.tail]
      refine sum_cons_bool_pair_eq _ _ _ _ _ fun x y => ?_
      simp only [hfactor, Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, one_mul,
        up, um, vp, vm]
      rw [← hww_sq]
      linear_combination
        phaseProductTensor 2 m θ' (Fin.cons x (Fin.cons y Fin.elim0)) *
          (u (Fin.cons true x) * v (Fin.cons false y) +
            u (Fin.cons false x) * v (Fin.cons true y)) * hww.symm
    have hcos0_nn : 0 ≤ Real.cos (|φ| / 4) := by
      simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using
        cos_div_two_pow_nonneg (k := 2) le_rfl (abs_nonneg φ) hφ
    have hcos_dbl : Real.cos (φ / 2) = 2 * Real.cos (|φ| / 4) ^ 2 - 1 := by
      have habs : Real.cos (φ / 4) = Real.cos (|φ| / 4) := by
        rcases le_or_gt 0 φ with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, neg_div, Real.cos_neg]
      rw [← habs, show φ / 2 = 2 * (φ / 4) by ring, Real.cos_two_mul]
    have hnorm_pm : ‖(1 + wInv) / 2‖ ≤ Real.cos (|φ| / 4) ∧
        ‖(1 - wInv) / 2‖ ≤ Real.cos (|φ| / 4) := by
      have hwInv_eq : wInv = Complex.exp (((-(φ / 2) : ℝ) : ℂ) * Complex.I) := by
        dsimp only [wInv]; congr 1; ring
      have hre : wInv.re = Real.cos (φ / 2) := by
        rw [hwInv_eq, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      have him : wInv.im = -Real.sin (φ / 2) := by
        rw [hwInv_eq, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      have hcos_half_nn : 0 ≤ Real.cos (φ / 2) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp hφ).1], by linarith [(abs_le.mp hφ).2]⟩
      have hsq : ∀ s : ℝ, s = 1 ∨ s = -1 →
          ‖(1 + (s : ℂ) * wInv) / 2‖ ^ 2 = (1 + s * Real.cos (φ / 2)) / 2 := fun s hs => by
        rw [norm_div, Complex.norm_ofNat, div_pow, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply]
        simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, hre, him, zero_mul, sub_zero, Complex.add_im, Complex.one_im,
          Complex.mul_im, zero_add]
        rcases hs with rfl | rfl <;>
          linear_combination (1 / 4 : ℝ) * Real.sin_sq_add_cos_sq (φ / 2)
      refine ⟨le_of_sq_le_sq ?_ hcos0_nn, le_of_sq_le_sq ?_ hcos0_nn⟩
      · have h1 := hsq 1 (Or.inl rfl); simp only [Complex.ofReal_one, one_mul] at h1
        rw [h1, hcos_dbl]; linarith
      · have h1 := hsq (-1) (Or.inr rfl)
        simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, ← sub_eq_add_neg] at h1
        rw [h1, hcos_dbl]; linarith
    have hpar_sum : ∀ f : BitString (m + 1) → ℂ,
        (∑ x, ‖f (Fin.cons false x) + w * f (Fin.cons true x)‖ ^ 2) +
          (∑ x, ‖f (Fin.cons false x) - w * f (Fin.cons true x)‖ ^ 2) = 2 * ∑ x, ‖f x‖ ^ 2 :=
      fun f => by
        rw [← Finset.sum_add_distrib, Fin.sum_univ_cons_bool, mul_add, Finset.mul_sum,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        have h := parallelogram_law_with_norm (𝕜 := ℝ) (f (Fin.cons false x))
          (w * f (Fin.cons true x))
        rw [norm_mul, hw_norm, one_mul] at h; linarith
    set C : ℝ := ∏ t : Fin m, 2 * Real.cos (|θ' t| / 4)
    have hC_nn : 0 ≤ C := prod_nonneg fun t _ => mul_nonneg (by norm_num) (by
      simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using
        cos_div_two_pow_nonneg (k := 2) le_rfl (abs_nonneg _) (hθ' t))
    have hcs2 : Real.sqrt (∑ x, ‖up x‖ ^ 2) * Real.sqrt (∑ y, ‖vp y‖ ^ 2) +
          Real.sqrt (∑ x, ‖um x‖ ^ 2) * Real.sqrt (∑ y, ‖vm y‖ ^ 2) ≤
        2 * Real.sqrt (∑ x, ‖u x‖ ^ 2) * Real.sqrt (∑ y, ‖v y‖ ^ 2) := by
      have hsq : ∀ {α : Type} [Fintype α] (f : α → ℂ),
          Real.sqrt (∑ x, ‖f x‖ ^ 2) ^ 2 = ∑ x, ‖f x‖ ^ 2 :=
        fun f => Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
      exact two_term_cs (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        (by simpa only [hsq] using hpar_sum u) (by simpa only [hsq] using hpar_sum v)
    rw [hdecomp, Fin.prod_univ_succ]
    calc ‖((1 + wInv) / 2) * Sp + ((1 - wInv) / 2) * Sm‖
        ≤ ‖(1 + wInv) / 2‖ * ‖Sp‖ + ‖(1 - wInv) / 2‖ * ‖Sm‖ := by
            rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
      _ ≤ Real.cos (|φ| / 4) * C * (Real.sqrt (∑ x, ‖up x‖ ^ 2) * Real.sqrt (∑ y, ‖vp y‖ ^ 2) +
            Real.sqrt (∑ x, ‖um x‖ ^ 2) * Real.sqrt (∑ y, ‖vm y‖ ^ 2)) := by
          have hp := mul_le_mul hnorm_pm.1 (ih θ' hθ' up vp) (norm_nonneg _) hcos0_nn
          have hm := mul_le_mul hnorm_pm.2 (ih θ' hθ' um vm) (norm_nonneg _) hcos0_nn
          linarith
      _ ≤ (2 * Real.cos (|φ| / 4) * C) *
            Real.sqrt (∑ x, ‖u x‖ ^ 2) * Real.sqrt (∑ y, ‖v y‖ ^ 2) := by
          have := mul_le_mul_of_nonneg_left hcs2 (mul_nonneg hcos0_nn hC_nn); linarith

private theorem norm_expect_phaseProductTensor_two_le (m : ℕ) (θ : Fin m → ℝ)
    (hθ : ∀ t, |θ t| ≤ Real.pi) (u v : BitString m → ℂ) :
    ‖𝔼 x : BitString m, 𝔼 y : BitString m,
        phaseProductTensor 2 m θ (Fin.cons x (Fin.cons y Fin.elim0)) * u x * v y‖ ≤
      (∏ t : Fin m, Real.cos (|θ t| / 4)) *
        Real.sqrt (𝔼 x : BitString m, ‖u x‖ ^ 2) * Real.sqrt (𝔼 y : BitString m, ‖v y‖ ^ 2) := by
  have hcard_c : (Fintype.card (BitString m) : ℂ) = ((2 : ℝ) ^ m : ℂ) := by simp [BitString]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [show 𝔼 x : BitString m, 𝔼 y : BitString m,
        phaseProductTensor 2 m θ (Fin.cons x (Fin.cons y Fin.elim0)) * u x * v y =
      (∑ x, ∑ y, phaseProductTensor 2 m θ (Fin.cons x (Fin.cons y Fin.elim0)) * u x * v y) /
        (((2 : ℝ) ^ m * (2 : ℝ) ^ m : ℝ) : ℂ) by
      simp only [Fintype.expect_eq_sum_div_card, hcard_c, ← Finset.sum_div, div_div,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat],
    norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsum := norm_sum_phaseProductTensor_two_le m θ hθ u v
  rw [Finset.prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at hsum
  have hsqrt : ∀ f : BitString m → ℂ,
      Real.sqrt (𝔼 x, ‖f x‖ ^ 2) = Real.sqrt (∑ x, ‖f x‖ ^ 2) / Real.sqrt ((2 : ℝ) ^ m) :=
    fun f => by
      rw [Fintype.expect_eq_sum_div_card, card_bitString_eq,
        Real.sqrt_div (sum_nonneg fun _ _ => sq_nonneg _)]
  rw [hsqrt u, hsqrt v, div_le_iff₀ (by positivity)]
  refine hsum.trans_eq ?_
  field_simp; rw [show Real.sqrt ((2 : ℝ) ^ m) ^ 2 = (2 : ℝ) ^ m from Real.sq_sqrt hpos.le]; ring

/-- PSD Kronecker kernel on `BitString m`: `K_c(x, y) = ∏ t, if x t = y t then 1 else c t`. -/
private def psdKernel (m : ℕ) (c : Fin m → ℝ) (x y : BitString m) : ℝ :=
  ∏ t : Fin m, if x t = y t then 1 else c t

private theorem sum_psdKernel_bounds (m : ℕ) (c : Fin m → ℝ)
    (hc : ∀ t, 0 ≤ c t ∧ c t ≤ 1) (w : BitString m → ℝ) :
    0 ≤ (∑ x, ∑ y, psdKernel m c x y * w x * w y) ∧
      (∑ x, ∑ y, psdKernel m c x y * w x * w y) ≤ (∏ t, (1 + c t)) * ∑ x, w x ^ 2 := by
  induction m with
  | zero =>
    simp only [psdKernel, Fin.prod_univ_zero, one_mul, Finset.univ_unique, Finset.sum_singleton, sq]
    exact ⟨mul_self_nonneg _, le_rfl⟩
  | succ m ih =>
    let c₀ : ℝ := c 0; let c' : Fin m → ℝ := Fin.tail c; have hc₀ := hc 0
    let wp : BitString m → ℝ := fun x => w (Fin.cons false x) + w (Fin.cons true x)
    let wm : BitString m → ℝ := fun x => w (Fin.cons false x) - w (Fin.cons true x)
    have hsplit : ∑ x, ∑ y, psdKernel (m + 1) c x y * w x * w y =
        ((1 + c₀) / 2) * (∑ x, ∑ y, psdKernel m c' x y * wp x * wp y) +
        ((1 - c₀) / 2) * (∑ x, ∑ y, psdKernel m c' x y * wm x * wm y) := by
      have hk : ∀ (a b : Bool) (x y : BitString m), psdKernel (m + 1) c (Fin.cons a x)
          (Fin.cons b y) = (if a = b then 1 else c₀) * psdKernel m c' x y := fun a b x y => by
        unfold psdKernel; rw [Fin.prod_univ_succ]; simp [c₀, c', Fin.tail]
      refine sum_cons_bool_pair_eq _ _ _ _ _ fun x y => ?_
      simp only [hk, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false, one_mul, wp, wm]
      ring
    have hpar : (∑ x, wp x ^ 2) + (∑ x, wm x ^ 2) = 2 * ∑ x, w x ^ 2 := by
      sum_ring [Fin.sum_univ_cons_bool, wp, wm, add_sq, sub_sq]
    obtain ⟨hp_nn, hp_le⟩ := ih c' (fun t => hc t.succ) wp
    obtain ⟨hm_nn, hm_le⟩ := ih c' (fun t => hc t.succ) wm
    have h1p : 0 ≤ (1 + c₀) / 2 := by linarith [hc₀.1]
    have h1m : 0 ≤ (1 - c₀) / 2 := by linarith [hc₀.2]
    have h1mle : (1 - c₀) / 2 ≤ (1 + c₀) / 2 := by linarith [hc₀.1]
    rw [hsplit]; refine ⟨add_nonneg (mul_nonneg h1p hp_nn) (mul_nonneg h1m hm_nn), ?_⟩
    rw [Fin.prod_univ_succ]
    have h1 := mul_le_mul_of_nonneg_left hp_le h1p
    have h2 := (mul_le_mul_of_nonneg_right h1mle hm_nn).trans (mul_le_mul_of_nonneg_left hm_le h1p)
    have hsum_eq : ((1 + c₀) / 2) * ((∏ t, (1 + c' t)) * ∑ x, wp x ^ 2) +
        ((1 + c₀) / 2) * ((∏ t, (1 + c' t)) * ∑ x, wm x ^ 2) =
        ((1 + c 0) * ∏ i : Fin m, (1 + c i.succ)) * ∑ x, w x ^ 2 := by
      have : ((1 + c₀) / 2) * (∏ t, (1 + c' t)) * ((∑ x, wp x ^ 2) + ∑ x, wm x ^ 2) =
          ((1 + c₀) * ∏ t, (1 + c' t)) * ∑ x, w x ^ 2 := by rw [hpar]; ring
      change _ = ((1 + c₀) * ∏ t, (1 + c' t)) * ∑ x, w x ^ 2
      linarith
    linarith

private theorem expect_psdKernel_mul_le (m : ℕ) (c : Fin m → ℝ)
    (hc : ∀ t, 0 ≤ c t ∧ c t ≤ 1) (w : BitString m → ℝ) :
    𝔼 x : BitString m, 𝔼 y : BitString m, psdKernel m c x y * w x * w y ≤
      (∏ t : Fin m, ((1 + c t) / 2)) * 𝔼 x : BitString m, w x ^ 2 := by
  rw [show 𝔼 x : BitString m, 𝔼 y : BitString m, psdKernel m c x y * w x * w y =
      (∑ x, ∑ y, psdKernel m c x y * w x * w y) / ((2 : ℝ) ^ m * (2 : ℝ) ^ m) by
      simp only [Fintype.expect_eq_sum_div_card, card_bitString_eq, ← Finset.sum_div, div_div],
    show (∏ t : Fin m, ((1 + c t) / 2)) * 𝔼 x : BitString m, w x ^ 2 =
      ((∏ t : Fin m, (1 + c t)) * ∑ x, w x ^ 2) / ((2 : ℝ) ^ m * (2 : ℝ) ^ m) by
      rw [Finset.prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
        Fintype.expect_eq_sum_div_card, card_bitString_eq]; ring]
  exact div_le_div_of_nonneg_right (sum_psdKernel_bounds m c hc w).2 (by positivity)

private def dyadicExp (k : ℕ) (i : Fin k) : ℕ :=
  if i.val = 0 then 2 ^ (k - 1) else 2 ^ (k - i.val)

private theorem dyadicExp_pos {k : ℕ} (i : Fin k) : 0 < dyadicExp k i := by
  unfold dyadicExp; split_ifs <;> positivity

private theorem dyadicExp_castSucc {k : ℕ} (hk : 2 ≤ k) (i : Fin k) :
    dyadicExp (k + 1) i.castSucc = 2 * dyadicExp k i := by
  unfold dyadicExp; simp only [Fin.val_castSucc]; split_ifs
  · rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ']
  · rw [show k + 1 - i.val = (k - i.val) + 1 by omega, pow_succ']

/-- Dyadic `k`-way Hölder inequality with exponents `dyadicExp k`, via iterated Cauchy–Schwarz. -/
private theorem expect_prod_le_dyadic_lp {α : Type*} [Fintype α] :
    ∀ {k : ℕ}, 2 ≤ k →
      ∀ (f : Fin k → α → ℝ), (∀ i a, 0 ≤ f i a) →
        𝔼 a : α, ∏ i : Fin k, f i a ≤
          ∏ i : Fin k, (𝔼 a : α, f i a ^ dyadicExp k i) ^ (1 / (dyadicExp k i : ℝ))
  | 0, hk, _, _ => by omega
  | 1, hk, _, _ => by omega
  | 2, _, f, _ => by
    simp only [Fin.prod_univ_two, show dyadicExp 2 0 = 2 from rfl,
      show dyadicExp 2 1 = 2 from rfl, Nat.cast_ofNat, ← Real.sqrt_eq_rpow]
    exact Real.expect_mul_le_sqrt_mul_sqrt Finset.univ (f 0) (f 1)
  | k + 3, _, f, _ => by
    have hk2 : 2 ≤ k + 2 := by omega
    have hlast : dyadicExp (k + 3) (Fin.last (k + 2)) = 2 := by unfold dyadicExp; simp [Fin.last]
    have hsplit : ∀ a : α, ∏ i : Fin (k + 3), f i a =
        (∏ i : Fin (k + 2), f i.castSucc a) * f (Fin.last (k + 2)) a := fun a =>
      Fin.prod_univ_castSucc (fun i : Fin (k + 3) => f i a)
    simp_rw [hsplit]; rw [Fin.prod_univ_castSucc]
    have hcs := Real.expect_mul_le_sqrt_mul_sqrt Finset.univ
      (fun a => ∏ i : Fin (k + 2), f i.castSucc a) (fun a => f (Fin.last (k + 2)) a)
    have hpow2 : ∀ a : α, (∏ i : Fin (k + 2), f i.castSucc a) ^ 2 =
        ∏ i : Fin (k + 2), f i.castSucc a ^ 2 := fun a => by rw [Finset.prod_pow]
    simp_rw [hpow2] at hcs
    have hih := expect_prod_le_dyadic_lp hk2 (fun i a => f i.castSucc a ^ 2)
      (fun _ _ => sq_nonneg _)
    refine (hcs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hih)
      (Real.sqrt_nonneg _))).trans_eq ?_
    rw [hlast, Nat.cast_ofNat, ← Real.sqrt_eq_rpow]; congr 1
    have hsqrt_prod : ∀ (s : Finset (Fin (k + 2))) (F : Fin (k + 2) → ℝ),
        (∀ i ∈ s, 0 ≤ F i) → Real.sqrt (∏ i ∈ s, F i) = ∏ i ∈ s, Real.sqrt (F i) := fun s F hF => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [prod_insert ha, prod_insert ha, Real.sqrt_mul (hF a (mem_insert_self a s)),
          ih fun i hi => hF i (mem_insert_of_mem hi)]
    rw [hsqrt_prod _ _ fun _ _ => Real.rpow_nonneg
      (Finset.expect_nonneg fun _ _ => pow_nonneg (sq_nonneg _) _) _]
    refine prod_congr rfl fun i _ => ?_
    rw [Real.sqrt_eq_rpow,
      ← Real.rpow_mul (Finset.expect_nonneg fun _ _ => pow_nonneg (sq_nonneg _) _),
      dyadicExp_castSucc hk2 i]
    simp_rw [← pow_mul]; congr 1; push_cast; ring

private theorem norm_expect_mul_sq_le {α : Type*} [Fintype α] (a b : α → ℂ) :
    ‖𝔼 x : α, a x * b x‖ ^ 2 ≤ (𝔼 x : α, ‖a x‖ ^ 2) * (𝔼 x : α, ‖b x‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_expect_complex_le _).trans_eq (Finset.expect_congr rfl fun _ _ => norm_mul _ _)) 2).trans
    (Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun x => ‖a x‖) (fun x => ‖b x‖))

private def viewCastSuccEquiv {k : ℕ} {α : Type*} (i : Fin k) :
    View (fun _ : Fin (k + 1) => α) i.castSucc ≃ View (fun _ : Fin k => α) i × α where
  toFun v :=
    (fun j => v ⟨j.val.castSucc, fun h => j.property (Fin.castSucc_injective k h)⟩,
     v ⟨Fin.last k, Fin.ne_of_gt i.isLt⟩)
  invFun p j :=
    if h : j.val = Fin.last k then p.2
    else p.1 ⟨⟨j.val.val, lt_of_le_of_ne (Nat.lt_succ_iff.mp j.val.isLt)
        (fun heq => h (Fin.ext heq))⟩,
      fun hr => j.property (Fin.ext (by simpa using congrArg Fin.val hr))⟩
  left_inv v := funext fun ⟨j, hj⟩ => by
    by_cases h : j = Fin.last k
    · subst h; simp
    · simp only [h, ↓reduceDIte]; exact congrArg v (Subtype.ext (Fin.ext rfl))
  right_inv p := by
    ext ⟨r, hr⟩
    · simp [Fin.castSucc_ne_last r]
    · simp

private def viewLastEquiv {k : ℕ} {α : Type*} :
    View (fun _ : Fin (k + 1) => α) (Fin.last k) ≃ (Fin k → α) where
  toFun v j := v ⟨j.castSucc, Fin.ne_of_lt j.isLt⟩
  invFun y j := y ⟨j.val.val, lt_of_le_of_ne (Nat.lt_succ_iff.mp j.val.isLt)
    (fun h => j.property (Fin.ext h))⟩
  left_inv v := funext fun _ => congrArg v (Subtype.ext (Fin.ext rfl))
  right_inv _ := rfl

/-- **Core PSD-kernel endpoint inequality**: for all `k ≥ 2`, `m : ℕ`, `θ : Fin m → ℝ` with
`|θ t| ≤ π`, and all complex cylinder functions `g`,
`‖𝔼 x, T_θ^(k)(x) * ∏ i, g i (view i x)‖ ≤ (∏ t, cos (|θ t| / 2 ^ k)) * ∏ i, ‖g i‖_{L_{q_k(i)}}`. -/
private theorem norm_expect_phaseProductTensor_le :
    ∀ {k : ℕ}, 2 ≤ k →
      ∀ (m : ℕ) (θ : Fin m → ℝ), (∀ t, |θ t| ≤ Real.pi) →
        ∀ (g : ∀ i : Fin k, View (fun _ : Fin k => BitString m) i → ℂ),
          ‖𝔼 x : Fin k → BitString m,
              phaseProductTensor k m θ x * ∏ i : Fin k, g i (view i x)‖ ≤
            (∏ t : Fin m, Real.cos (|θ t| / (2 : ℝ) ^ k)) *
              ∏ i : Fin k, (𝔼 v, ‖g i v‖ ^ dyadicExp k i) ^ (1 / (dyadicExp k i : ℝ))
  | 0, hk, _, _, _, _ => by omega
  | 1, hk, _, _, _, _ => by omega
  | 2, _, m, θ, hθ, g => by
    let e0 : View (fun _ : Fin 2 => BitString m) 0 ≃ BitString m :=
      { toFun := fun v => v ⟨1, Fin.zero_ne_one.symm⟩
        invFun := fun y j =>
          (Fin.ext (by have := j.val.isLt; have := Fin.val_ne_of_ne j.property; omega) :
            j.val = 1) ▸ y
        left_inv := fun _ => funext fun ⟨j, hj⟩ => by
          have : j = 1 := Fin.ext (by have := j.isLt; have := Fin.val_ne_of_ne hj; omega)
          subst this; rfl
        right_inv := fun _ => rfl }
    let e1 : View (fun _ : Fin 2 => BitString m) 1 ≃ BitString m :=
      { toFun := fun v => v ⟨0, Fin.zero_ne_one⟩
        invFun := fun x j =>
          (Fin.ext (by have := j.val.isLt; have := Fin.val_ne_of_ne j.property; omega) :
            j.val = 0) ▸ x
        left_inv := fun _ => funext fun ⟨j, hj⟩ => by
          have : j = 0 := Fin.ext (by have := j.isLt; have := Fin.val_ne_of_ne hj; omega)
          subst this; rfl
        right_inv := fun _ => rfl }
    have hexp : 𝔼 z : Fin 2 → BitString m,
          phaseProductTensor 2 m θ z * ∏ i : Fin 2, g i (view i z) =
        𝔼 x, 𝔼 y, phaseProductTensor 2 m θ (Fin.cons x (Fin.cons y Fin.elim0)) *
          g 1 (e1.symm x) * g 0 (e0.symm y) := by
      rw [← Fintype.expect_prod_type (fun p : BitString m × BitString m =>
        phaseProductTensor 2 m θ (Fin.cons p.1 (Fin.cons p.2 Fin.elim0)) *
          g 1 (e1.symm p.1) * g 0 (e0.symm p.2))]
      refine Fintype.expect_equiv (piFinTwoEquiv fun _ : Fin 2 => BitString m) _ _ fun z => ?_
      have hz : Fin.cons (z 0) (Fin.cons (z 1) Fin.elim0) = z := by funext i; fin_cases i <;> rfl
      have h0 : g 0 (view 0 z) = g 0 (e0.symm (z 1)) :=
        congrArg (g 0) (e0.injective (by simp [e0, view]))
      have h1 : g 1 (view 1 z) = g 1 (e1.symm (z 0)) :=
        congrArg (g 1) (e1.injective (by simp [e1, view]))
      simp only [piFinTwoEquiv_apply, hz, Fin.prod_univ_two, h0, h1]; ring
    rw [hexp]
    have h2 := norm_expect_phaseProductTensor_two_le m θ hθ
      (fun x => g 1 (e1.symm x)) (fun y => g 0 (e0.symm y))
    rw [Fintype.expect_equiv e1.symm _ (fun w => ‖g 1 w‖ ^ 2) (fun _ => rfl),
      Fintype.expect_equiv e0.symm _ (fun w => ‖g 0 w‖ ^ 2) (fun _ => rfl)] at h2
    simp only [Fin.prod_univ_two, show dyadicExp 2 0 = 2 from rfl,
      show dyadicExp 2 1 = 2 from rfl, Nat.cast_ofNat, ← Real.sqrt_eq_rpow]
    norm_num at h2 ⊢; exact h2.trans_eq (by ring)
  | k + 3, _, m, θ, hθ, g => by
    have hk2 : 2 ≤ k + 2 := by omega
    have hlast_exp : dyadicExp (k + 3) (Fin.last (k + 2)) = 2 := by
      unfold dyadicExp; simp [Fin.last]
    let hLast : (Fin (k + 2) → BitString m) → ℂ := fun y =>
      g (Fin.last (k + 2)) (viewLastEquiv.symm y)
    let hSide : ∀ i : Fin (k + 2), View (fun _ : Fin (k + 2) => BitString m) i → BitString m → ℂ :=
      fun i u z => g i.castSucc ((viewCastSuccEquiv i).symm (u, z))
    let F : (Fin (k + 2) → BitString m) → BitString m → ℂ := fun y z =>
      phaseProductTensor (k + 3) m θ (Fin.snoc y z) * ∏ i : Fin (k + 2), hSide i (view i y) z
    have hLHS_eq :
        𝔼 x : Fin (k + 3) → BitString m,
            phaseProductTensor (k + 3) m θ x * ∏ i : Fin (k + 3), g i (view i x) =
          𝔼 y : Fin (k + 2) → BitString m, hLast y * 𝔼 z : BitString m, F y z := by
      rw [← Fintype.expect_fin_snoc]
      refine Finset.expect_congr rfl fun y _ => by
        rw [Finset.mul_expect]
        refine Finset.expect_congr rfl fun z _ => ?_
        have hL : g (Fin.last (k + 2)) (view (Fin.last (k + 2)) (Fin.snoc y z)) = hLast y :=
          congrArg _ (viewLastEquiv.injective (by
            rw [Equiv.apply_symm_apply]; funext j; simp [viewLastEquiv, view, Fin.snoc_castSucc]))
        have hS : ∀ i : Fin (k + 2),
            g i.castSucc (view i.castSucc (Fin.snoc y z)) = hSide i (view i y) z := fun i =>
          congrArg _ ((viewCastSuccEquiv i).injective (by
            rw [Equiv.apply_symm_apply]; ext ⟨r, hr⟩
            · simp [viewCastSuccEquiv, view, Fin.snoc_castSucc]
            · simp [viewCastSuccEquiv, view, Fin.snoc_last]))
        rw [Fin.prod_univ_castSucc, hL, prod_congr rfl fun i _ => hS i]; dsimp only [F]; ring
    have hcs := norm_expect_mul_sq_le hLast (fun y => 𝔼 z : BitString m, F y z)
    rw [← hLHS_eq] at hcs
    have hexpand :
        𝔼 y : Fin (k + 2) → BitString m, ‖𝔼 z : BitString m, F y z‖ ^ 2 ≤
          𝔼 z : BitString m, 𝔼 z' : BitString m,
            ‖𝔼 y : Fin (k + 2) → BitString m, F y z * star (F y z')‖ := by
      have hre : ∀ y, ‖𝔼 z : BitString m, F y z‖ ^ 2 =
          (𝔼 z : BitString m, 𝔼 z' : BitString m, F y z * star (F y z')).re := fun y => by
        rw [← Complex.ofReal_re (‖𝔼 z : BitString m, F y z‖ ^ 2),
          show ((‖𝔼 z : BitString m, F y z‖ ^ 2 : ℝ) : ℂ) =
            (𝔼 z : BitString m, F y z) * star (𝔼 z : BitString m, F y z) by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq],
          star_expect_complex, Fintype.expect_mul_expect]
      simp_rw [hre]
      rw [← re_expect_complex, Finset.expect_comm, re_expect_complex]
      refine Finset.expect_le_expect fun z _ => ?_
      rw [Finset.expect_comm, re_expect_complex]
      exact Finset.expect_le_expect fun _ _ => Complex.re_le_norm _
    let c : Fin m → ℝ := fun t => Real.cos (|θ t| / (2 : ℝ) ^ (k + 2))
    have hc : ∀ t, 0 ≤ c t ∧ c t ≤ 1 := fun t =>
      ⟨cos_div_two_pow_nonneg hk2 (abs_nonneg _) (hθ t), Real.cos_le_one _⟩
    let uSide : Fin (k + 2) → BitString m → ℝ := fun i z =>
      (𝔼 u : View (fun _ : Fin (k + 2) => BitString m) i,
        ‖hSide i u z‖ ^ (2 * dyadicExp (k + 2) i)) ^ (1 / ((2 * dyadicExp (k + 2) i : ℕ) : ℝ))
    have hinner : ∀ z z' : BitString m,
        ‖𝔼 y : Fin (k + 2) → BitString m, F y z * star (F y z')‖ ≤
          psdKernel m c z z' * (∏ i : Fin (k + 2), uSide i z) *
            (∏ i : Fin (k + 2), uSide i z') := fun z z' => by
      let θ' : Fin m → ℝ := fun t => θ t * (bitVal ℝ (z t) - bitVal ℝ (z' t))
      have hθ'_abs : ∀ t, |θ' t| = if z t = z' t then 0 else |θ t| := fun t => by
        dsimp only [θ']; cases z t <;> cases z' t <;> simp
      have hθ'_le : ∀ t, |θ' t| ≤ Real.pi := fun t => by
        rw [hθ'_abs t]; split_ifs
        · exact Real.pi_pos.le
        · exact hθ t
      have hF_eq : ∀ y : Fin (k + 2) → BitString m,
          F y z * star (F y z') = phaseProductTensor (k + 2) m θ' y *
            ∏ i : Fin (k + 2), (hSide i (view i y) z * star (hSide i (view i y) z')) := fun y => by
        have hT_eq : phaseProductTensor (k + 3) m θ (Fin.snoc y z) *
            star (phaseProductTensor (k + 3) m θ (Fin.snoc y z')) =
            phaseProductTensor (k + 2) m θ' y := by
          unfold phaseProductTensor; rw [star_prod, ← Finset.prod_mul_distrib]
          refine prod_congr rfl fun t _ => ?_
          rw [Complex.star_def, ← Complex.exp_conj]; simp_rw [← ofReal_prod_bitVal]
          rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal,
            ← Complex.exp_add]
          congr 1; simp_rw [ofReal_prod_bitVal]
          have hsnoc : ∀ w : BitString m,
              ∏ j : Fin (k + 3), bitVal ℂ (Fin.snoc (α := fun _ => BitString m) y w j t) =
                (∏ j : Fin (k + 2), bitVal ℂ (y j t)) * bitVal ℂ (w t) := fun w => by
            rw [Fin.prod_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]
          rw [hsnoc z, hsnoc z']; dsimp only [θ']
          have hcast : ∀ b : Bool, (bitVal ℝ b : ℂ) = bitVal ℂ b := fun b => by cases b <;> simp
          push_cast [hcast]; ring
        dsimp only [F]; rw [star_mul', star_prod, ← hT_eq, Finset.prod_mul_distrib]; ring
      simp_rw [hF_eq]
      have hih := norm_expect_phaseProductTensor_le hk2 m θ' hθ'_le
        (fun i u => hSide i u z * star (hSide i u z'))
      rw [show ∏ t : Fin m, Real.cos (|θ' t| / (2 : ℝ) ^ (k + 2)) = psdKernel m c z z' from
        prod_congr rfl fun t _ => by rw [hθ'_abs t]; split_ifs <;> simp [c]] at hih
      have hfac : ∀ i : Fin (k + 2),
          (𝔼 u, ‖hSide i u z * star (hSide i u z')‖ ^ dyadicExp (k + 2) i) ^
              (1 / (dyadicExp (k + 2) i : ℝ)) ≤ uSide i z * uSide i z' := fun i => by
        set p : ℕ := dyadicExp (k + 2) i
        have hcs_u := Real.expect_mul_le_sqrt_mul_sqrt Finset.univ
          (fun u => ‖hSide i u z‖ ^ p) (fun u => ‖hSide i u z'‖ ^ p)
        simp_rw [norm_mul, norm_star, mul_pow]
        simp_rw [← pow_mul, mul_comm p 2] at hcs_u
        refine (Real.rpow_le_rpow (Finset.expect_nonneg fun _ _ => mul_nonneg
          (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))
          hcs_u (by positivity)).trans_eq ?_
        rw [Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
        dsimp only [uSide]
        congr 1 <;>
        · rw [Real.sqrt_eq_rpow,
            ← Real.rpow_mul (Finset.expect_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _)]
          congr 1; push_cast; ring
      have hpsd_nn : 0 ≤ psdKernel m c z z' := prod_nonneg fun t _ => by
        split_ifs
        · exact zero_le_one
        · exact (hc t).1
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      exact hih.trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
        (fun _ _ => Real.rpow_nonneg
          (Finset.expect_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _) _)
        fun i _ => hfac i) hpsd_nn)
    let w : BitString m → ℝ := fun z => ∏ i : Fin (k + 2), uSide i z
    have hhalf : ∏ t : Fin m, ((1 + c t) / 2) =
        (∏ t : Fin m, Real.cos (|θ t| / (2 : ℝ) ^ (k + 3))) ^ 2 := by
      rw [← Finset.prod_pow]; refine prod_congr rfl fun t _ => ?_; dsimp only [c]
      rw [show |θ t| / (2 : ℝ) ^ (k + 2) = 2 * (|θ t| / (2 : ℝ) ^ (k + 3)) by rw [pow_succ']; ring,
        Real.cos_two_mul]; ring
    have hSide_lp : ∀ i : Fin (k + 2),
        (𝔼 z : BitString m, (uSide i z ^ 2) ^ dyadicExp (k + 2) i) ^
            (1 / (dyadicExp (k + 2) i : ℝ)) =
          ((𝔼 v, ‖g i.castSucc v‖ ^ dyadicExp (k + 3) i.castSucc) ^
            (1 / (dyadicExp (k + 3) i.castSucc : ℝ))) ^ 2 := fun i => by
      set p : ℕ := dyadicExp (k + 2) i; have hp_nat : 0 < p := dyadicExp_pos i
      have hpt : ∀ z, (uSide i z ^ 2) ^ p = 𝔼 u, ‖hSide i u z‖ ^ (2 * p) := fun z => by
        dsimp only [uSide]
        rw [← pow_mul, mul_comm 2 p, ← Real.rpow_natCast,
          ← Real.rpow_mul (Finset.expect_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _),
          show p * 2 = 2 * p by ring, one_div_mul_cancel (by positivity : ((2 * p : ℕ) : ℝ) ≠ 0),
          Real.rpow_one]
      simp_rw [hpt]
      have hexp_eq : (𝔼 z : BitString m, 𝔼 u, ‖hSide i u z‖ ^ (2 * p)) =
          𝔼 v : View (fun _ : Fin (k + 3) => BitString m) i.castSucc,
            ‖g i.castSucc v‖ ^ (2 * p) := by
        rw [Finset.expect_comm,
          ← Fintype.expect_prod_type (fun q : View (fun _ : Fin (k + 2) => BitString m) i ×
            BitString m => ‖hSide i q.1 q.2‖ ^ (2 * p))]
        exact Fintype.expect_equiv (viewCastSuccEquiv i).symm _ _ fun _ => rfl
      rw [hexp_eq, dyadicExp_castSucc hk2 i, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (Finset.expect_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _)]
      congr 1; push_cast; ring
    have hLast_lp : 𝔼 y : Fin (k + 2) → BitString m, ‖hLast y‖ ^ 2 =
        ((𝔼 v, ‖g (Fin.last (k + 2)) v‖ ^ dyadicExp (k + 3) (Fin.last (k + 2))) ^
          (1 / (dyadicExp (k + 3) (Fin.last (k + 2)) : ℝ))) ^ 2 := by
      rw [Fintype.expect_equiv viewLastEquiv.symm _ (fun v => ‖g (Fin.last (k + 2)) v‖ ^ 2)
        (fun _ => rfl), hlast_exp, Nat.cast_ofNat, ← Real.sqrt_eq_rpow,
        Real.sq_sqrt (Finset.expect_nonneg fun _ _ => sq_nonneg _)]
    have hcos_nn : 0 ≤ ∏ t : Fin m, Real.cos (|θ t| / (2 : ℝ) ^ (k + 3)) :=
      prod_nonneg fun t _ => cos_div_two_pow_nonneg (by omega) (abs_nonneg _) (hθ t)
    have hprod_nn : 0 ≤ ∏ i : Fin (k + 3),
        (𝔼 v, ‖g i v‖ ^ dyadicExp (k + 3) i) ^ (1 / (dyadicExp (k + 3) i : ℝ)) :=
      prod_nonneg fun _ _ =>
        Real.rpow_nonneg (Finset.expect_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _) _
    refine le_of_sq_le_sq ?_ (mul_nonneg hcos_nn hprod_nn)
    have hmid : 𝔼 y : Fin (k + 2) → BitString m, ‖𝔼 z : BitString m, F y z‖ ^ 2 ≤
        (∏ t : Fin m, Real.cos (|θ t| / (2 : ℝ) ^ (k + 3))) ^ 2 *
          (∏ i : Fin (k + 2), (𝔼 v, ‖g i.castSucc v‖ ^ dyadicExp (k + 3) i.castSucc) ^
            (1 / (dyadicExp (k + 3) i.castSucc : ℝ))) ^ 2 :=
      calc 𝔼 y, ‖𝔼 z, F y z‖ ^ 2
          ≤ 𝔼 z, 𝔼 z', ‖𝔼 y, F y z * star (F y z')‖ := hexpand
        _ ≤ 𝔼 z, 𝔼 z', psdKernel m c z z' * w z * w z' :=
            Finset.expect_le_expect fun z _ => Finset.expect_le_expect fun z' _ => hinner z z'
        _ ≤ (∏ t, (1 + c t) / 2) * 𝔼 z, w z ^ 2 := expect_psdKernel_mul_le m c hc w
        _ = (∏ t, Real.cos (|θ t| / (2 : ℝ) ^ (k + 3))) ^ 2 * 𝔼 z, ∏ i, uSide i z ^ 2 := by
            rw [hhalf]; congr 1
            exact Finset.expect_congr rfl fun z _ => by dsimp only [w]; rw [Finset.prod_pow]
        _ ≤ (∏ t, Real.cos (|θ t| / (2 : ℝ) ^ (k + 3))) ^ 2 *
              ∏ i, (𝔼 z, (uSide i z ^ 2) ^ dyadicExp (k + 2) i) ^
                (1 / (dyadicExp (k + 2) i : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (expect_prod_le_dyadic_lp hk2 (fun i z => uSide i z ^ 2) (fun _ _ => sq_nonneg _))
              (sq_nonneg _)
        _ = _ := by congr 1; simp_rw [hSide_lp]; rw [Finset.prod_pow]
    refine (hcs.trans (mul_le_mul_of_nonneg_left hmid
      (Finset.expect_nonneg fun _ _ => sq_nonneg _))).trans_eq ?_
    rw [hLast_lp]; conv_rhs => rw [Fin.prod_univ_castSucc, mul_pow, mul_pow]
    ring

end PSDKernelIteration

/-! ### Exact uniform complex discrepancy and `μ_NOF^ℂ` of mixed phase-product tensors -/

section ExactPhaseProduct

private theorem expect_prod_exp_I_paritySign {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (r : Fin m → ℝ) :
    𝔼 x : Fin k → BitString m,
        ∏ t : Fin m, Complex.exp (Complex.I * (r t : ℂ) * (paritySign k (fun j => x j t) : ℂ)) =
      ((∏ t : Fin m, Real.cos (r t) : ℝ) : ℂ) := by
  rw [Fintype.expect_equiv (Equiv.piComm fun (_ : Fin k) (_ : Fin m) => Bool)
      (fun x : Fin k → Fin m → Bool =>
        ∏ t, Complex.exp (Complex.I * (r t : ℂ) * (paritySign k (fun j => x j t) : ℂ)))
      (fun x' : Fin m → Fin k → Bool =>
        ∏ t, Complex.exp (Complex.I * (r t : ℂ) * (paritySign k (x' t) : ℂ))) fun _ => rfl,
    ← Fintype.prod_expect (fun (t : Fin m) (y : Fin k → Bool) =>
      Complex.exp (Complex.I * (r t : ℂ) * (paritySign k y : ℂ))),
    Complex.ofReal_prod]
  exact prod_congr rfl fun t _ => expect_exp_I_mul_paritySign hk (r t)

/-- **Exact uniform complex NOF discrepancy of mixed phase-product tensors**:
for every `k ≥ 2`, `m : ℕ`, and `β : Fin m → ℝ` with `β t ∈ [0, 2π]`,
`disc_unif^ℂ(T_β^(k)) = ∏ t, cos (min (β t) (2π - β t) / 2 ^ k)`. -/
theorem complexDiscrepancyUnif_phaseProductTensor {k : ℕ} (hk : 2 ≤ k) (m : ℕ)
    (β : Fin m → ℝ) (hβ : ∀ t, 0 ≤ β t ∧ β t ≤ 2 * Real.pi) :
    complexDiscrepancyUnif (phaseProductTensor k m β) =
      ∏ t : Fin m, Real.cos (foldedAngle (β t) / (2 : ℝ) ^ k) := by
  let θ : Fin m → ℝ := fun t => signedAngle (β t)
  have hθ_abs : ∀ t, |θ t| = foldedAngle (β t) := fun t => abs_signedAngle_eq (hβ t).1 (hβ t).2
  have hθ_le : ∀ t, |θ t| ≤ Real.pi := fun t => abs_signedAngle_le_pi (hβ t).1 (hβ t).2
  have hcos_nn : 0 ≤ ∏ t : Fin m, Real.cos (foldedAngle (β t) / (2 : ℝ) ^ k) :=
    prod_nonneg fun t _ =>
      cos_div_two_pow_nonneg hk (foldedAngle_nonneg (hβ t).1 (hβ t).2) (foldedAngle_le_pi _)
  have hTsigned : phaseProductTensor k m β = phaseProductTensor k m θ :=
    funext fun x => phaseProductTensor_eq_signed k m β x
  refine le_antisymm ?_ ?_
  · refine complexDiscrepancyUnif_le fun g hg => ?_
    rw [hTsigned]
    have hlp : ∀ i : Fin k,
        (𝔼 v, ‖g i v‖ ^ dyadicExp k i) ^ (1 / (dyadicExp k i : ℝ)) ≤ 1 := fun i =>
      (Real.rpow_le_rpow (Finset.expect_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _)
        ((Finset.expect_le_expect fun v _ => pow_le_one₀ (norm_nonneg _) (hg i v)).trans_eq
          (Fintype.expect_const _)) (by positivity)).trans_eq (Real.one_rpow _)
    have hmain := norm_expect_phaseProductTensor_le hk m θ hθ_le g
    simp_rw [hθ_abs] at hmain
    exact hmain.trans (mul_le_of_le_one_right hcos_nn
      (Finset.prod_le_one₀ (fun _ _ => Real.rpow_nonneg
        (Finset.expect_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _) _) fun i _ => hlp i))
  · let g : ∀ i : Fin k, View (fun _ : Fin k => BitString m) i → ℂ := fun i v =>
      ∏ t : Fin m,
        Complex.exp (Complex.I * ((-(θ t) * telescopingShare k i (fun j => v j t) : ℝ) : ℂ))
    have hval : 𝔼 x : Fin k → BitString m,
          phaseProductTensor k m β x * ∏ i : Fin k, g i (view i x) =
        ((∏ t : Fin m, Real.cos (foldedAngle (β t) / (2 : ℝ) ^ k) : ℝ) : ℂ) := by
      rw [hTsigned]
      have hpt : ∀ x : Fin k → BitString m, phaseProductTensor k m θ x * ∏ i, g i (view i x) =
          ∏ t : Fin m, Complex.exp (Complex.I * ((θ t / (2 : ℝ) ^ k : ℝ) : ℂ) *
            (paritySign k (fun j => x j t) : ℂ)) := fun x => by
        unfold phaseProductTensor; dsimp only [g]
        rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
        refine prod_congr rfl fun t _ => ?_
        have hview : ∏ i : Fin k, Complex.exp (Complex.I *
            ((-(θ t) * telescopingShare k i (fun j => view i x j t) : ℝ) : ℂ)) =
            ∏ i : Fin k, Complex.exp (Complex.I *
              ((-(θ t) * telescopingShare k i (view i fun j => x j t) : ℝ) : ℂ)) := rfl
        rw [hview, prod_exp_I_telescopingShare, ← mul_assoc, ← Complex.exp_add,
          show Complex.I * (θ t : ℂ) * ∏ j, bitVal ℂ (x j t) +
            Complex.I * ((-θ t : ℝ) : ℂ) * ∏ j, bitVal ℂ (x j t) = 0 by push_cast; ring,
          Complex.exp_zero, one_mul]
        congr 1; push_cast; ring
      simp_rw [hpt, expect_prod_exp_I_paritySign (by omega : 1 ≤ k)]
      exact congrArg _ (prod_congr rfl fun t _ => by
        rw [← hθ_abs t]
        rcases le_or_gt 0 (θ t) with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, neg_div, Real.cos_neg])
    have hle := norm_expect_mul_prod_le_complexDiscrepancyUnif (phaseProductTensor k m β) g
      fun i v => by
        dsimp only [g]; rw [norm_prod]
        exact le_of_eq (prod_eq_one fun _ _ => norm_exp_I_mul_real _)
    rwa [hval, Complex.norm_real, Real.norm_of_nonneg hcos_nn] at hle

/-- **Sharp complex discrepancy bound for `NOF.gip`**: for every `k ≥ 2` and `m : ℕ`,
`disc_unif(GIP_{k,m}) ≤ cos (π / 2 ^ k) ^ m`. -/
theorem discrepancy_gip_le_cos_pow {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    discrepancy (PMF.uniformOfFintype (Fin k → BitString m)) gip ≤
      Real.cos (Real.pi / (2 : ℝ) ^ k) ^ m := by
  have h1 := discrepancy_le_complexDiscrepancy (PMF.uniformOfFintype (Fin k → BitString m))
    (gip : (Fin k → BitString m) → Bool)
  rw [show (fun x : Fin k → BitString m => (signVal (gip x) : ℂ)) =
      phaseProductTensor k m (fun _ => Real.pi) from
    funext fun x => (phaseProductTensor_pi_eq_signVal_gip k m x).symm] at h1
  refine h1.trans_eq ?_
  change complexDiscrepancyUnif (phaseProductTensor k m (fun _ => Real.pi)) = _
  rw [complexDiscrepancyUnif_phaseProductTensor hk m (fun _ => Real.pi)
    fun _ => ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩]
  simp [foldedAngle_pi]

private theorem sin_comb_exp_eq_one {u v ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hsin : Real.sin (u + v) ≠ 0) :
    ((Real.sin v / Real.sin (u + v) : ℝ) : ℂ) * Complex.exp (-Complex.I * (ε : ℂ) * (u : ℂ)) +
      ((Real.sin u / Real.sin (u + v) : ℝ) : ℂ) * Complex.exp (Complex.I * (ε : ℂ) * (v : ℂ)) =
      1 := by
  have hre : ∀ r : ℝ, Complex.exp (Complex.I * (r : ℂ)) =
      (Real.cos r : ℂ) + Complex.I * (Real.sin r : ℂ) := fun r => by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  rw [show -Complex.I * (ε : ℂ) * (u : ℂ) = Complex.I * ((-(ε * u) : ℝ) : ℂ) by push_cast; ring,
    show Complex.I * (ε : ℂ) * (v : ℂ) = Complex.I * ((ε * v : ℝ) : ℂ) by push_cast; ring,
    hre, hre, Real.cos_neg, Real.sin_neg]
  have hsin_c : Complex.sin ((u : ℂ) + (v : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_add, ← Complex.ofReal_sin]; exact Complex.ofReal_ne_zero.mpr hsin
  have hadd := Complex.sin_add (u : ℂ) (v : ℂ)
  push_cast
  rcases hε with rfl | rfl
  · simp only [one_mul, Complex.ofReal_one]; field_simp; linear_combination -hadd
  · simp only [neg_mul, one_mul, Complex.ofReal_neg, Complex.ofReal_one, neg_neg,
      Complex.cos_neg, Complex.sin_neg]
    field_simp; linear_combination -hadd

/-- **Exact complex cylinder-intersection norm `μ_NOF^ℂ` of mixed phase-product tensors**:
for every `k ≥ 2`, `m : ℕ`, and `β : Fin m → ℝ` with `β t ∈ [0, 2π]`,
`μ_NOF^ℂ(T_β^(k)) = ∏ t, cos ((π - min (β t) (2π - β t)) / 2 ^ k) / cos (π / 2 ^ k)`. -/
theorem complexCylinderNorm_phaseProductTensor {k : ℕ} (hk : 2 ≤ k) (m : ℕ)
    (β : Fin m → ℝ) (hβ : ∀ t, 0 ≤ β t ∧ β t ≤ 2 * Real.pi) :
    complexCylinderNorm (phaseProductTensor k m β) =
      ENNReal.ofReal (∏ t : Fin m,
        Real.cos ((Real.pi - foldedAngle (β t)) / (2 : ℝ) ^ k) /
          Real.cos (Real.pi / (2 : ℝ) ^ k)) := by
  have hM4 : (4 : ℝ) ≤ (2 : ℝ) ^ k := four_le_two_pow hk
  set M : ℝ := (2 : ℝ) ^ k
  have hMpos : 0 < M := by linarith
  have hpiM_le : Real.pi / M ≤ Real.pi / 4 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hM4
  have h2piM_le : 2 * Real.pi / M ≤ Real.pi / 2 := by rw [mul_div_assoc]; linarith
  have hcos_pi_M_pos : 0 < Real.cos (Real.pi / M) := cos_pi_div_two_pow_pos hk
  have hsin_pi_M_pos : 0 < Real.sin (Real.pi / M) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hMpos) (by linarith [Real.pi_pos])
  have hsin_2pi_M_pos : 0 < Real.sin (2 * Real.pi / M) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos (by linarith [Real.pi_pos]) hMpos)
      (by linarith [Real.pi_pos])
  let σ : Fin m → ℝ := fun t => if β t ≤ Real.pi then 1 else -1
  have hσ_mem : ∀ t, σ t = 1 ∨ σ t = -1 := fun t => by dsimp only [σ]; split_ifs <;> simp
  have hσ_signed : ∀ t, σ t * foldedAngle (β t) = signedAngle (β t) := fun t => by
    dsimp only [σ, foldedAngle, signedAngle]; split_ifs with h
    · rw [min_eq_left (by linarith), one_mul]
    · rw [min_eq_right (by linarith)]; ring
  -- Part 1: Explicit `2^m`-term decomposition achieving the upper bound.
  have hdecomp :
      HasComplexCylinderDecomp
        (∏ t : Fin m, Real.cos ((Real.pi - foldedAngle (β t)) / M) / Real.cos (Real.pi / M))
        (phaseProductTensor k m β) := by
    let a (t : Fin m) : ℝ :=
      Real.sin ((2 * Real.pi - foldedAngle (β t)) / M) / Real.sin (2 * Real.pi / M)
    let b (t : Fin m) : ℝ := Real.sin (foldedAngle (β t) / M) / Real.sin (2 * Real.pi / M)
    have ha_nn : ∀ t, 0 ≤ a t := fun t => by
      have hle : (2 * Real.pi - foldedAngle (β t)) / M ≤ 2 * Real.pi / M :=
        div_le_div_of_nonneg_right (by linarith [foldedAngle_nonneg (hβ t).1 (hβ t).2]) hMpos.le
      exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (div_nonneg (by linarith [foldedAngle_le_pi (β t), Real.pi_pos]) hMpos.le)
        (hle.trans (by linarith [h2piM_le, Real.pi_pos]))) hsin_2pi_M_pos.le
    have hb_nn : ∀ t, 0 ≤ b t := fun t =>
      div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (div_nonneg (foldedAngle_nonneg (hβ t).1 (hβ t).2) hMpos.le)
        ((div_le_div_of_nonneg_right (foldedAngle_le_pi (β t)) hMpos.le).trans
          (by linarith [hpiM_le, Real.pi_pos]))) hsin_2pi_M_pos.le
    have hab_sum : ∀ t, a t + b t =
        Real.cos ((Real.pi - foldedAngle (β t)) / M) / Real.cos (Real.pi / M) := fun t => by
      dsimp only [a, b]
      rw [← add_div, Real.sin_add_sin,
        show (2 * Real.pi - foldedAngle (β t)) / M + foldedAngle (β t) / M =
          2 * (Real.pi / M) by ring,
        show ((2 * Real.pi - foldedAngle (β t)) / M - foldedAngle (β t) / M) / 2 =
          (Real.pi - foldedAngle (β t)) / M by ring,
        show 2 * (Real.pi / M) / 2 = Real.pi / M by ring,
        show 2 * Real.pi / M = 2 * (Real.pi / M) by ring, Real.sin_two_mul]
      exact mul_div_mul_left _ _ (by positivity : 2 * Real.sin (Real.pi / M) ≠ 0)
    let w (t : Fin m) (bit : Bool) : ℝ := if bit then b t else a t
    let phi (t : Fin m) (bit : Bool) : ℝ :=
      if bit then σ t * (foldedAngle (β t) - 2 * Real.pi) else σ t * foldedAngle (β t)
    let e : Fin (Fintype.card (BitString m)) ≃ BitString m := (Fintype.equivFin (BitString m)).symm
    refine ⟨Fintype.card (BitString m), fun ℓ => ((∏ t : Fin m, w t (e ℓ t) : ℝ) : ℂ),
      fun ℓ i v => ∏ t : Fin m, Complex.exp
        (Complex.I * ((phi t (e ℓ t) * telescopingShare k i (fun j => v j t) : ℝ) : ℂ)),
      fun _ _ _ => by rw [norm_prod]; exact le_of_eq (prod_eq_one fun _ _ => norm_exp_I_mul_real _),
      ?_, ?_⟩
    · rw [Equiv.sum_comp e (fun s : BitString m => ‖((∏ t : Fin m, w t (s t) : ℝ) : ℂ)‖)]
      have hnw : ∀ s : BitString m,
          ‖((∏ t : Fin m, w t (s t) : ℝ) : ℂ)‖ = ∏ t : Fin m, w t (s t) := fun s => by
        rw [Complex.norm_real, Real.norm_of_nonneg]
        exact prod_nonneg fun t _ => by cases s t <;> simp [w, ha_nn t, hb_nn t]
      simp_rw [hnw, ← Fintype.prod_sum (fun (t : Fin m) (bit : Bool) => w t bit)]
      exact le_of_eq (prod_congr rfl fun t _ => by rw [Fintype.sum_bool, add_comm]; exact hab_sum t)
    · intro x
      rw [Equiv.sum_comp e (fun s : BitString m => ((∏ t : Fin m, w t (s t) : ℝ) : ℂ) *
        ∏ i : Fin k, ∏ t : Fin m, Complex.exp
          (Complex.I * ((phi t (s t) * telescopingShare k i (fun j => view i x j t) : ℝ) : ℂ))),
        sum_congr rfl fun _ _ => by
          rw [Complex.ofReal_prod, Finset.prod_comm, ← Finset.prod_mul_distrib],
        ← Fintype.prod_sum (fun (t : Fin m) (bit : Bool) => (w t bit : ℂ) *
          ∏ i : Fin k, Complex.exp
            (Complex.I * ((phi t bit * telescopingShare k i (fun j => view i x j t) : ℝ) : ℂ))),
        phaseProductTensor_eq_signed]
      unfold phaseProductTensor; refine prod_congr rfl fun t _ => ?_
      rw [Fintype.sum_bool, add_comm]
      let y : Fin k → Bool := fun j => x j t
      change _ = (a t : ℂ) * (∏ i, Complex.exp (Complex.I *
          ((phi t false * telescopingShare k i (view i y) : ℝ) : ℂ))) +
        (b t : ℂ) * (∏ i, Complex.exp (Complex.I *
          ((phi t true * telescopingShare k i (view i y) : ℝ) : ℂ)))
      rw [prod_exp_I_telescopingShare, prod_exp_I_telescopingShare,
        show phi t false = signedAngle (β t) from hσ_signed t,
        show Complex.exp (Complex.I * (phi t true : ℂ) * ∏ j : Fin k, bitVal ℂ (y j)) =
          Complex.exp (Complex.I * (signedAngle (β t) : ℂ) * ∏ j : Fin k, bitVal ℂ (y j)) by
        rw [← bitVal_complex_prod,
          show Complex.I * (phi t true : ℂ) * bitVal ℂ (∏ j, y j) =
            Complex.I * (signedAngle (β t) : ℂ) * bitVal ℂ (∏ j, y j) +
              Complex.I * (((if β t ≤ Real.pi then (-1 : ℤ) else 1) * (2 * Real.pi) : ℝ) : ℂ) *
                bitVal ℂ (∏ j, y j) by
            dsimp only [phi, σ, foldedAngle, signedAngle]; simp only [ite_true]; split_ifs with h
            · rw [min_eq_left (by linarith)]; push_cast; ring
            · rw [min_eq_right (by linarith)]; push_cast; ring,
          Complex.exp_add, exp_I_mul_two_pi_int_bitVal, mul_one]]
      set T0 := Complex.exp (Complex.I * (signedAngle (β t) : ℂ) * ∏ j : Fin k, bitVal ℂ (y j))
      have hε : σ t * paritySign k y = 1 ∨ σ t * paritySign k y = -1 := by
        rcases hσ_mem t with h1 | h1 <;> rcases paritySign_mem k y with h2 | h2 <;> simp [h1, h2]
      have hsum_uv : foldedAngle (β t) / M + (2 * Real.pi - foldedAngle (β t)) / M =
          2 * Real.pi / M := by ring
      have hone := sin_comb_exp_eq_one hε (u := foldedAngle (β t) / M)
        (v := (2 * Real.pi - foldedAngle (β t)) / M) (by rw [hsum_uv]; exact hsin_2pi_M_pos.ne')
      rw [hsum_uv] at hone
      symm
      rw [show -Complex.I * (signedAngle (β t) : ℂ) * ((paritySign k y / M : ℝ) : ℂ) =
          -Complex.I * ((σ t * paritySign k y : ℝ) : ℂ) * ((foldedAngle (β t) / M : ℝ) : ℂ) by
          rw [← hσ_signed t]; push_cast; ring,
        show -Complex.I * (phi t true : ℂ) * ((paritySign k y / M : ℝ) : ℂ) =
          Complex.I * ((σ t * paritySign k y : ℝ) : ℂ) *
            (((2 * Real.pi - foldedAngle (β t)) / M : ℝ) : ℂ) by
          dsimp only [phi]; simp only [ite_true]; push_cast; ring]
      calc (a t : ℂ) * (T0 * _) + (b t : ℂ) * (T0 * _)
          = T0 * (((Real.sin ((2 * Real.pi - foldedAngle (β t)) / M) /
              Real.sin (2 * Real.pi / M) : ℝ) : ℂ) *
                Complex.exp (-Complex.I * ((σ t * paritySign k y : ℝ) : ℂ) *
                  ((foldedAngle (β t) / M : ℝ) : ℂ)) +
              ((Real.sin (foldedAngle (β t) / M) / Real.sin (2 * Real.pi / M) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((σ t * paritySign k y : ℝ) : ℂ) *
                  (((2 * Real.pi - foldedAngle (β t)) / M : ℝ) : ℂ))) := by
              dsimp only [a, b]; ring
        _ = T0 := by rw [hone, mul_one]
  -- Part 2: Matching lower bound via duality against the gauge-equivalent witness `A`.
  refine le_antisymm (complexCylinderNorm_le hdecomp) ?_
  let A (x : Fin k → BitString m) : ℂ := ∏ t : Fin m,
    Complex.exp (Complex.I * (signedAngle (β t) : ℂ) * ∏ j : Fin k, bitVal ℂ (x j t)) *
      Complex.exp (Complex.I * ((σ t * (Real.pi - foldedAngle (β t)) / M : ℝ) : ℂ) *
        (paritySign k (fun j => x j t) : ℂ))
  let uGauge (i : Fin k) (v : View (fun _ : Fin k => BitString m) i) : ℂ := ∏ t : Fin m,
    Complex.exp (Complex.I * ((σ t * (foldedAngle (β t) - Real.pi) *
      telescopingShare k i (fun j => v j t) : ℝ) : ℂ))
  have hA_gauge : A = fun x => phaseProductTensor k m (fun _ => Real.pi) x *
      ∏ i : Fin k, uGauge i (view i x) := funext fun x => by
    dsimp only [A, uGauge]; unfold phaseProductTensor
    rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
    refine prod_congr rfl fun t _ => ?_
    let y : Fin k → Bool := fun j => x j t
    change _ = Complex.exp (Complex.I * (Real.pi : ℂ) * ∏ j, bitVal ℂ (y j)) *
      ∏ i, Complex.exp (Complex.I *
        ((σ t * (foldedAngle (β t) - Real.pi) * telescopingShare k i (view i y) : ℝ) : ℂ))
    rw [prod_exp_I_telescopingShare, ← mul_assoc, ← bitVal_complex_prod,
      ← exp_I_signed_pi_bitVal (hσ_mem t), bitVal_complex_prod, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1; rw [← hσ_signed t]; dsimp only [M, y]; push_cast; ring
  have hdiscA : complexDiscrepancyUnif A = Real.cos (Real.pi / M) ^ m := by
    rw [hA_gauge, complexDiscrepancyUnif_mul_unitCylinder _ uGauge (fun _ _ => by
        dsimp only [uGauge]; rw [norm_prod]; exact prod_eq_one fun _ _ => norm_exp_I_mul_real _),
      complexDiscrepancyUnif_phaseProductTensor hk m (fun _ => Real.pi)
        fun _ => ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩]
    simp [foldedAngle_pi, M]
  have hinner : 𝔼 x : Fin k → BitString m, star (phaseProductTensor k m β x) * A x =
      ((∏ t : Fin m, Real.cos ((Real.pi - foldedAngle (β t)) / M) : ℝ) : ℂ) := by
    rw [show phaseProductTensor k m β = phaseProductTensor k m (fun t => signedAngle (β t)) from
      funext fun x => phaseProductTensor_eq_signed k m β x]
    have hpt : ∀ x : Fin k → BitString m,
        star (phaseProductTensor k m (fun t => signedAngle (β t)) x) * A x =
          ∏ t : Fin m, Complex.exp
            (Complex.I * ((σ t * (Real.pi - foldedAngle (β t)) / M : ℝ) : ℂ) *
              (paritySign k (fun j => x j t) : ℂ)) := fun x => by
      unfold phaseProductTensor; dsimp only [A]
      rw [star_prod, ← Finset.prod_mul_distrib]
      refine prod_congr rfl fun t _ => ?_
      have hnorm : ‖Complex.exp (Complex.I * (signedAngle (β t) : ℂ) *
          ∏ j, bitVal ℂ (x j t))‖ = 1 := by
        rw [← ofReal_prod_bitVal, show Complex.I * (signedAngle (β t) : ℂ) *
            ((∏ j, bitVal ℝ (x j t) : ℝ) : ℂ) =
            Complex.I * ((signedAngle (β t) * ∏ j, bitVal ℝ (x j t) : ℝ) : ℂ) by push_cast; ring]
        exact norm_exp_I_mul_real _
      rw [← mul_assoc, mul_comm (star _), mul_star_eq_one_of_norm_eq_one hnorm, one_mul]
    simp_rw [hpt, expect_prod_exp_I_paritySign (by omega : 1 ≤ k)]
    exact congrArg _ (prod_congr rfl fun t _ => by
      rcases hσ_mem t with h | h <;> rw [h]
      · simp
      · simp only [neg_mul, one_mul, neg_div, Real.cos_neg])
  have hnum_nn : 0 ≤ ∏ t : Fin m, Real.cos ((Real.pi - foldedAngle (β t)) / M) :=
    prod_nonneg fun t _ => cos_div_two_pow_nonneg hk (by linarith [foldedAngle_le_pi (β t)])
      (by linarith [foldedAngle_nonneg (hβ t).1 (hβ t).2])
  have hdual := norm_expect_conj_mul_le_complexCylinderNorm_mul
    (by rw [Fintype.card_fin]; exact hk) (phaseProductTensor k m β) A
  rw [hinner, hdiscA, Complex.norm_real, Real.norm_of_nonneg hnum_nn] at hdual
  rw [Finset.prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  have hpos : (0 : ℝ) < Real.cos (Real.pi / M) ^ m := pow_pos hcos_pi_M_pos m
  rw [ENNReal.ofReal_div_of_pos hpos,
    ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]
  exact hdual

end ExactPhaseProduct

end Cslib.Communication.NOF
