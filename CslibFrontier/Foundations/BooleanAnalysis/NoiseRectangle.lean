/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Hypercontractive Noise Correlation of Boolean Rectangles and Rectangle Partitions

This module builds the reusable Boolean-cube rectangle noise-correlation engine underlying the
independent-mask correlation step (Section 4, p. 7) and protocol-leaf noise-stability estimates of
[DahiyaGoosHarmsHatamiHatamiLovettYuan2026], reusing `Cslib.BitString.noiseOp`,
`Cslib.BitString.noiseStability_le_lpNorm_sq`, and `Cslib.BitString.bernoulliAverage` from
`CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity`.

For subsets `A, B : Finset (ι → Bool)` with uniform densities `setDens A = |A| / 2^|ι|` and
`setDens B = |B| / 2^|ι|`, the `ρ`-correlated rectangle probability is
`rectNoiseCorr ρ A B = 𝔼 x, indFun A x * noiseOp ρ (indFun B) x`, while the independent uniform
rectangle mass is `rectUnifProd A B = setDens A * setDens B`.

## Main definitions

* `Cslib.BooleanAnalysis.NoiseRectangle.indFun`: real `{0, 1}`-valued indicator of a `Finset` on
  the Boolean cube.
* `Cslib.BooleanAnalysis.NoiseRectangle.setDens`: uniform density `|A| / 2^|ι|` of `A`.
* `Cslib.BooleanAnalysis.NoiseRectangle.rectNoiseCorr`: `ρ`-correlated expectation
  `𝔼 x, indFun A x * noiseOp ρ (indFun B) x`.
* `Cslib.BooleanAnalysis.NoiseRectangle.rectUnifProd`: independent uniform product
  `setDens A * setDens B`.
* `Cslib.BooleanAnalysis.NoiseRectangle.noisePairExpect`: `ρ`-correlated pair expectation
  `𝔼 x, noiseOp ρ (fun y => F x y) x` for any two-input observable `F`.
* `Cslib.BooleanAnalysis.NoiseRectangle.maskSet`,
  `Cslib.BooleanAnalysis.NoiseRectangle.combineMask`: coordinate-subset mask and splicing helper
  for the independent-mask representation of `ρ`-correlated pairs.

## Main results

* `Cslib.BooleanAnalysis.NoiseRectangle.noisePairExpect_eq_bernoulliAverage_combine`,
  `Cslib.BooleanAnalysis.NoiseRectangle.rectNoiseCorr_eq_bernoulliAverage_combine`:
  **Independent-Mask Coupling Identity** [DahiyaGoosHarmsHatamiHatamiLovettYuan2026, Section 4,
  p. 7] expressing the `ρ`-correlated pair `(X, Y)` as sampling `I ∼ Ber(ρ)^|ι|`, uniform shared
  bits `w` on `I`, and independent uniform bits `x', y'` on `Iᶜ`.
* `Cslib.BooleanAnalysis.NoiseRectangle.abs_rectNoiseCorr_sub_rectUnifProd_le_abs`,
  `Cslib.BooleanAnalysis.NoiseRectangle.abs_rectNoiseCorr_sub_rectUnifProd_le`:
  **Single-Rectangle Hypercontractive Noise-Correlation Bound** for all `|ρ| ≤ 1`:
  `|rectNoiseCorr ρ A B - p * q| ≤ √(p^(2/(1+|ρ|)) - p^2) * √(q^(2/(1+|ρ|)) - q^2)`.
* `Cslib.BooleanAnalysis.NoiseRectangle.rectPartitionNoiseCorr_bound`:
  **General Rectangle-Partition Noise-Correlation Theorem**: for any pairwise-disjoint family of
  `L ≤ 2 ^ d` rectangles `A_j × B_j`, any subfamily `S`, and any `ρ ∈ [-1, 1]`,
  `|∑ j ∈ S, rectNoiseCorr ρ (A j) (B j) - ∑ j ∈ S, rectUnifProd (A j) (B j)| ≤ 16 * |ρ| * (d + 1)`.

## References

* [Y. Dahiya, M. Göös, N. Harms, H. Hatami, P. Hatami, S. Lovett, and W. Yuan, *Communication
  Complexity of Disambiguations of Gap Hamming Distance*, Section 4, p. 7
  ][DahiyaGoosHarmsHatamiHatamiLovettYuan2026]
* [R. O'Donnell, *Analysis of Boolean Functions*, Chapter 9][ODonnell2014]
-/

public section

namespace Cslib.BooleanAnalysis.NoiseRectangle

open Finset Cslib.BitString
open scoped BigOperators

section Definitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real `{0, 1}`-valued indicator function of a finite set of bit strings. -/
@[expose] def indFun (A : Finset (ι → Bool)) (x : ι → Bool) : ℝ :=
  if x ∈ A then 1 else 0

/-- Uniform density `|A| / 2 ^ |ι|` of a set of bit strings on `ι → Bool`. -/
@[expose] noncomputable def setDens (A : Finset (ι → Bool)) : ℝ :=
  (A.card : ℝ) / (2 : ℝ) ^ Fintype.card ι

/-- `ρ`-correlated rectangle expectation `𝔼 x, indFun A x * noiseOp ρ (indFun B) x`. -/
@[expose] noncomputable def rectNoiseCorr (ρ : ℝ) (A B : Finset (ι → Bool)) : ℝ :=
  𝔼 x, indFun A x * noiseOp ρ (indFun B) x

/-- Uniform independent product mass `setDens A * setDens B` of a rectangle `A × B`. -/
@[expose] noncomputable def rectUnifProd (A B : Finset (ι → Bool)) : ℝ :=
  setDens A * setDens B

/-- Expectation of a two-input observable `F` over a `ρ`-correlated pair `(X, Y)`. -/
@[expose] noncomputable def noisePairExpect (ρ : ℝ) (F : (ι → Bool) → (ι → Bool) → ℝ) : ℝ :=
  𝔼 x, noiseOp ρ (fun y => F x y) x

/-- Coordinate subset selected by a Boolean mask `M : ι → Bool`. -/
@[expose] def maskSet (M : ι → Bool) : Finset ι :=
  Finset.univ.filter fun i => M i = true

/-- Combine shared coordinates `w` on `I` with independent coordinates `z` on `Iᶜ`. -/
@[expose] def combineMask (I : Finset ι) (w : {i : ι // i ∈ I} → Bool)
    (z : {i : ι // i ∉ I} → Bool) : ι → Bool :=
  fun i => if h : i ∈ I then w ⟨i, h⟩ else z ⟨i, h⟩

/-! ### Basic normalization and algebraic API -/

omit [DecidableEq ι] in
/-- The indicator of the empty set is identically `0`. -/
@[simp, scoped grind =]
theorem indFun_empty (x : ι → Bool) : indFun (∅ : Finset (ι → Bool)) x = 0 := by
  simp only [indFun, notMem_empty, ite_false]

/-- The indicator of `univ` is identically `1`. -/
@[simp, scoped grind =]
theorem indFun_univ (x : ι → Bool) : indFun (Finset.univ : Finset (ι → Bool)) x = 1 := by
  simp only [indFun, mem_univ, ite_true]

omit [DecidableEq ι] in
/-- The empty set has density `0`. -/
@[simp, scoped grind =]
theorem setDens_empty : setDens (∅ : Finset (ι → Bool)) = 0 := by
  simp only [setDens, card_empty, Nat.cast_zero, zero_div]

/-- The full cube has density `1`. -/
@[simp, scoped grind =]
theorem setDens_univ : setDens (Finset.univ : Finset (ι → Bool)) = 1 := by
  simp only [setDens, card_univ, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  exact div_self (pow_ne_zero _ two_ne_zero)

omit [DecidableEq ι] in
/-- Membership characterization for `maskSet`. -/
@[simp, scoped grind =]
theorem mem_maskSet (M : ι → Bool) (i : ι) : i ∈ maskSet M ↔ M i = true := by
  simp only [maskSet, mem_filter, mem_univ, true_and]

omit [DecidableEq ι] in
/-- `setDens A` is nonnegative. -/
theorem setDens_nonneg (A : Finset (ι → Bool)) : 0 ≤ setDens A :=
  div_nonneg (Nat.cast_nonneg _) (by positivity)

scoped grind_pattern setDens_nonneg => setDens A

omit [DecidableEq ι] in
/-- `setDens A` is at most `1`. -/
theorem setDens_le_one (A : Finset (ι → Bool)) : setDens A ≤ 1 := by
  classical
  rw [setDens, div_le_one (by positivity)]
  have hle : A.card ≤ Fintype.card (ι → Bool) := Finset.card_le_univ A
  simpa only [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat] using
    (Nat.cast_le (α := ℝ)).mpr hle

scoped grind_pattern setDens_le_one => setDens A

/-- Uniform expectation of `indFun A` equals `setDens A`. -/
theorem expect_indFun (A : Finset (ι → Bool)) : 𝔼 x, indFun A x = setDens A := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow,
    Nat.cast_ofNat, setDens]
  congr 1
  simp only [indFun, sum_boole, filter_mem_eq_inter, univ_inter]

omit [DecidableEq ι] in
/-- `indFun A` agrees with the `Set.indicator` of `(A : Set (ι → Bool))`. -/
theorem indFun_eq_set_indicator (A : Finset (ι → Bool)) :
    indFun A = (A : Set (ι → Bool)).indicator 1 := by
  funext x
  by_cases hx : x ∈ A
  · simp only [indFun, hx, ite_true, Set.indicator_of_mem (Finset.mem_coe.mpr hx), Pi.one_apply]
  · simp only [indFun, hx, ite_false, Set.indicator_of_notMem (Finset.mem_coe.not.mpr hx)]

/-- Empty-set Fourier coefficient of `indFun A` equals `setDens A`. -/
theorem fourierCoeff_indFun_empty (A : Finset (ι → Bool)) :
    fourierCoeff (indFun A) ∅ = setDens A := by
  rw [fourierCoeff_empty, expect_indFun]

omit [DecidableEq ι] in
/-- `rectUnifProd` is commutative. -/
@[scoped grind =]
theorem rectUnifProd_comm (A B : Finset (ι → Bool)) :
    rectUnifProd A B = rectUnifProd B A :=
  mul_comm _ _

omit [DecidableEq ι] in
/-- `rectUnifProd` vanishes when the left set is empty. -/
@[simp, scoped grind =]
theorem rectUnifProd_empty_left (B : Finset (ι → Bool)) : rectUnifProd ∅ B = 0 := by
  simp only [rectUnifProd, setDens_empty, zero_mul]

omit [DecidableEq ι] in
/-- `rectUnifProd` vanishes when the right set is empty. -/
@[simp, scoped grind =]
theorem rectUnifProd_empty_right (A : Finset (ι → Bool)) : rectUnifProd A ∅ = 0 := by
  simp only [rectUnifProd, setDens_empty, mul_zero]

/-- `rectUnifProd` with `univ` on the left reduces to `setDens B`. -/
@[simp, scoped grind =]
theorem rectUnifProd_univ_left (B : Finset (ι → Bool)) :
    rectUnifProd Finset.univ B = setDens B := by
  simp only [rectUnifProd, setDens_univ, one_mul]

/-- `rectUnifProd` with `univ` on the right reduces to `setDens A`. -/
@[simp, scoped grind =]
theorem rectUnifProd_univ_right (A : Finset (ι → Bool)) :
    rectUnifProd A Finset.univ = setDens A := by
  simp only [rectUnifProd, setDens_univ, mul_one]

/-- `rectNoiseCorr` is symmetric in `A` and `B`. -/
@[scoped grind =]
theorem rectNoiseCorr_comm (ρ : ℝ) (A B : Finset (ι → Bool)) :
    rectNoiseCorr ρ A B = rectNoiseCorr ρ B A := by
  unfold rectNoiseCorr
  rw [expect_mul_noiseOp_comm]
  exact expect_congr rfl fun x _ => mul_comm _ _

/-- At `ρ = 0`, `rectNoiseCorr` reduces to `rectUnifProd`. -/
@[simp, scoped grind =]
theorem rectNoiseCorr_zero (A B : Finset (ι → Bool)) :
    rectNoiseCorr 0 A B = rectUnifProd A B := by
  simp only [rectNoiseCorr, noiseOp_zero, expect_indFun, ← expect_mul, rectUnifProd]

/-- At `ρ = 1`, `rectNoiseCorr` reduces to `setDens (A ∩ B)`. -/
@[simp, scoped grind =]
theorem rectNoiseCorr_one (A B : Finset (ι → Bool)) :
    rectNoiseCorr 1 A B = setDens (A ∩ B) := by
  have hmul (x : ι → Bool) : indFun A x * indFun B x = indFun (A ∩ B) x := by
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
      simp only [indFun, mem_inter, ha, hb, and_true, and_false, ite_true, ite_false,
        mul_one, mul_zero]
  simp only [rectNoiseCorr, noiseOp_one, hmul, expect_indFun]

/-- `rectNoiseCorr` vanishes when `A = ∅`. -/
@[simp, scoped grind =]
theorem rectNoiseCorr_empty_left (ρ : ℝ) (B : Finset (ι → Bool)) :
    rectNoiseCorr ρ ∅ B = 0 := by
  simp only [rectNoiseCorr, indFun_empty, zero_mul, Fintype.expect_const]

/-- `rectNoiseCorr` vanishes when `B = ∅`. -/
@[simp, scoped grind =]
theorem rectNoiseCorr_empty_right (ρ : ℝ) (A : Finset (ι → Bool)) :
    rectNoiseCorr ρ A ∅ = 0 := by
  rw [rectNoiseCorr_comm, rectNoiseCorr_empty_left]

/-- `rectNoiseCorr` with `A = univ` reduces to `setDens B`. -/
@[simp, scoped grind =]
theorem rectNoiseCorr_univ_left (ρ : ℝ) (B : Finset (ι → Bool)) :
    rectNoiseCorr ρ Finset.univ B = setDens B := by
  simp only [rectNoiseCorr, indFun_univ, one_mul, expect_noiseOp, expect_indFun]

/-- `rectNoiseCorr` with `B = univ` reduces to `setDens A`. -/
@[simp, scoped grind =]
theorem rectNoiseCorr_univ_right (ρ : ℝ) (A : Finset (ι → Bool)) :
    rectNoiseCorr ρ A Finset.univ = setDens A := by
  rw [rectNoiseCorr_comm, rectNoiseCorr_univ_left]

/-- `noisePairExpect` of a product indicator equals `rectNoiseCorr`. -/
theorem noisePairExpect_rect (ρ : ℝ) (A B : Finset (ι → Bool)) :
    noisePairExpect ρ (fun x y => indFun A x * indFun B y) = rectNoiseCorr ρ A B := by
  unfold noisePairExpect rectNoiseCorr
  refine expect_congr rfl fun x _ => ?_
  exact noiseOp_const_mul ρ (indFun A x) (indFun B) x

/-! ### Independent-mask coupling identity (Section 4, p. 7) -/

/-- Equivalence splitting `ι → Bool` into coordinates in `I` and outside `I`. -/
private def combineMaskEquiv (I : Finset ι) :
    ({i : ι // i ∈ I} → Bool) × ({i : ι // i ∉ I} → Bool) ≃ (ι → Bool) where
  toFun p := combineMask I p.1 p.2
  invFun z := (fun i => z i.val, fun i => z i.val)
  left_inv p := by
    ext ⟨i, hi⟩
    · exact dite_eq_left hi
    · exact dite_eq_right hi
  right_inv z := by
    funext i
    by_cases hi : i ∈ I
    · simp only [combineMask, hi, dite_true]
    · simp only [combineMask, hi, dite_false]

/-- Pointwise pair-weight expansion of `noisePairExpect ρ F`. -/
private theorem noisePairExpect_eq_sum_prod (ρ : ℝ) (F : (ι → Bool) → (ι → Bool) → ℝ) :
    noisePairExpect ρ F =
      ∑ x : ι → Bool, ∑ y : ι → Bool,
        (∏ i : ι, if x i = y i then (1 + ρ) / 4 else (1 - ρ) / 4) * F x y := by
  unfold noisePairExpect noiseOp bernoulliAverage
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow,
    Nat.cast_ofNat, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y => ?_).symm
  have hxy : x + (x + y) = y := by
    funext i
    simp only [Pi.add_apply, Bool.add_eq_xor]
    cases x i <;> cases y i <;> rfl
  simp only [Equiv.coe_addLeft, hxy, ← mul_assoc]
  congr 1
  have hhalf : ((2 : ℝ) ^ Fintype.card ι)⁻¹ = ∏ _ : ι, (1 / 2 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, one_div, inv_pow]
  rw [hhalf, bernoulliWeight, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hadd : (x + y) i = (x i ^^ y i) := rfl
  rw [hadd]
  cases hx : x i <;> cases hy : y i <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false] <;> ring

/-- Summing `F (combineMask I w x') (combineMask I w y')` over shared `w` on `I` and independent
`x', y'` on `Iᶜ` equals summing `F x y` over all pairs `(x, y)` agreeing on `I`. -/
theorem sum_combineMask_eq_sum_agree (I : Finset ι) (F : (ι → Bool) → (ι → Bool) → ℝ) :
    (∑ w : {i : ι // i ∈ I} → Bool, ∑ x' : {i : ι // i ∉ I} → Bool,
      ∑ y' : {i : ι // i ∉ I} → Bool, F (combineMask I w x') (combineMask I w y')) =
      ∑ x : ι → Bool, ∑ y : ι → Bool, (if ∀ i ∈ I, x i = y i then (1 : ℝ) else 0) * F x y := by
  have houter :
      (∑ x : ι → Bool, ∑ y : ι → Bool, (if ∀ i ∈ I, x i = y i then (1 : ℝ) else 0) * F x y) =
      ∑ w : {i : ι // i ∈ I} → Bool, ∑ x' : {i : ι // i ∉ I} → Bool,
        ∑ y : ι → Bool,
          (if ∀ i ∈ I, combineMask I w x' i = y i then (1 : ℝ) else 0) *
            F (combineMask I w x') y := by
    rw [← Fintype.sum_prod_type
      (f := fun p : ({i : ι // i ∈ I} → Bool) × ({i : ι // i ∉ I} → Bool) =>
        ∑ y : ι → Bool,
          (if ∀ i ∈ I, combineMask I p.1 p.2 i = y i then (1 : ℝ) else 0) *
            F (combineMask I p.1 p.2) y)]
    exact (Fintype.sum_equiv (combineMaskEquiv I) _ _ fun _ => rfl).symm
  rw [houter]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x' _ => ?_
  have hinner :
      (∑ y : ι → Bool,
        (if ∀ i ∈ I, combineMask I w x' i = y i then (1 : ℝ) else 0) *
          F (combineMask I w x') y) =
      ∑ w₂ : {i : ι // i ∈ I} → Bool, ∑ y' : {i : ι // i ∉ I} → Bool,
        (if ∀ i ∈ I, combineMask I w x' i = combineMask I w₂ y' i then (1 : ℝ) else 0) *
          F (combineMask I w x') (combineMask I w₂ y') := by
    rw [← Fintype.sum_prod_type
      (f := fun p : ({i : ι // i ∈ I} → Bool) × ({i : ι // i ∉ I} → Bool) =>
        (if ∀ i ∈ I, combineMask I w x' i = combineMask I p.1 p.2 i then (1 : ℝ) else 0) *
          F (combineMask I w x') (combineMask I p.1 p.2))]
    exact (Fintype.sum_equiv (combineMaskEquiv I) _ _ fun _ => rfl).symm
  rw [hinner]
  have hcond (w₂ : {i : ι // i ∈ I} → Bool) (y' : {i : ι // i ∉ I} → Bool) :
      (∀ i ∈ I, combineMask I w x' i = combineMask I w₂ y' i) ↔ w = w₂ := by
    constructor
    · intro h
      funext ⟨i, hi⟩
      have hi' := h i hi
      unfold combineMask at hi'
      rwa [dite_eq_left hi, dite_eq_left hi] at hi'
    · rintro rfl i hi
      unfold combineMask
      rw [dite_eq_left hi, dite_eq_left hi]
  have hterm (w₂ : {i : ι // i ∈ I} → Bool) (y' : {i : ι // i ∉ I} → Bool) :
      (if ∀ i ∈ I, combineMask I w x' i = combineMask I w₂ y' i then (1 : ℝ) else 0) *
        F (combineMask I w x') (combineMask I w₂ y') =
      if w = w₂ then F (combineMask I w x') (combineMask I w y') else 0 := by
    by_cases hw : w = w₂
    · subst hw
      rw [ite_eq_left ((hcond w y').mpr rfl), ite_eq_left rfl, one_mul]
    · rw [ite_eq_right (fun h => hw ((hcond w₂ y').mp h)), ite_eq_right hw, zero_mul]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Finset.sum_ite_eq Finset.univ w, ite_eq_left (Finset.mem_univ w)]

/-- Fixed-mask triple expectation expressed as a weighted sum over pairs `(x, y)`. -/
private theorem tripleExpect_combineMask_eq_sum (M : ι → Bool)
    (F : (ι → Bool) → (ι → Bool) → ℝ) :
    (𝔼 w : {i : ι // i ∈ maskSet M} → Bool,
      𝔼 x' : {i : ι // i ∉ maskSet M} → Bool,
        𝔼 y' : {i : ι // i ∉ maskSet M} → Bool,
          F (combineMask (maskSet M) w x') (combineMask (maskSet M) w y')) =
      ∑ x : ι → Bool, ∑ y : ι → Bool,
        (∏ i : ι, if M i then (if x i = y i then (1 / 2 : ℝ) else 0) else 1 / 4) * F x y := by
  set I := maskSet M
  have hcardI : Fintype.card ({i : ι // i ∈ I} → Bool) = 2 ^ I.card := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  have hcardIc : Fintype.card ({i : ι // i ∉ I} → Bool) = 2 ^ (Fintype.card ι - I.card) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_subtype,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hnorm :
      (((2 : ℝ) ^ I.card)⁻¹ * (((2 : ℝ) ^ (Fintype.card ι - I.card))⁻¹ *
        ((2 : ℝ) ^ (Fintype.card ι - I.card))⁻¹)) =
      ∏ i : ι, if M i then (1 / 2 : ℝ) else 1 / 4 := by
    have hIeq : Finset.univ.filter (fun i : ι => M i = true) = I := rfl
    have hsplit := (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : ι => M i = true)
      (fun i => if M i then (1 / 2 : ℝ) else 1 / 4)).symm
    have hp1 : ∏ i ∈ I, (if M i then (1 / 2 : ℝ) else 1 / 4) = ((2 : ℝ) ^ I.card)⁻¹ := by
      calc ∏ i ∈ I, (if M i then (1 / 2 : ℝ) else 1 / 4)
          = ∏ _i ∈ I, (1 / 2 : ℝ) :=
            Finset.prod_congr rfl fun i hi => ite_eq_left ((mem_maskSet M i).mp hi)
        _ = ((2 : ℝ) ^ I.card)⁻¹ := by rw [Finset.prod_const, one_div, inv_pow]
    have hp2 : ∏ i ∈ Finset.univ.filter (fun i : ι => ¬ M i = true),
        (if M i then (1 / 2 : ℝ) else 1 / 4) =
        ((2 : ℝ) ^ (Fintype.card ι - I.card))⁻¹ * ((2 : ℝ) ^ (Fintype.card ι - I.card))⁻¹ := by
      have hcard_not : (Finset.univ.filter fun i : ι => ¬ M i = true).card =
          Fintype.card ι - I.card := by
        have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun i : ι => M i = true)
        rw [Finset.card_univ, hIeq] at hsum
        omega
      calc ∏ i ∈ Finset.univ.filter (fun i : ι => ¬ M i = true),
              (if M i then (1 / 2 : ℝ) else 1 / 4)
          = ∏ _i ∈ Finset.univ.filter (fun i : ι => ¬ M i = true), (1 / 4 : ℝ) :=
            Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.mem_filter.mp hi).2
        _ = (1 / 4 : ℝ) ^ (Fintype.card ι - I.card) := by rw [Finset.prod_const, hcard_not]
        _ = ((2 : ℝ) ^ (Fintype.card ι - I.card))⁻¹ * ((2 : ℝ) ^ (Fintype.card ι - I.card))⁻¹ := by
            rw [← mul_inv, ← mul_pow, show (1 / 4 : ℝ) = ((2 : ℝ) * 2)⁻¹ by norm_num, inv_pow]
    rw [hsplit, hIeq, hp1, hp2]
  simp only [Fintype.expect_eq_sum_div_card, hcardI, hcardIc, Nat.cast_pow, Nat.cast_ofNat,
    div_eq_inv_mul, ← Finset.mul_sum, ← mul_assoc]
  rw [mul_assoc (((2 : ℝ) ^ I.card)⁻¹), hnorm, sum_combineMask_eq_sum_agree I F, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_assoc]
  congr 1
  by_cases hagree : ∀ i ∈ I, x i = y i
  · rw [ite_eq_left hagree, mul_one]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hMi : M i
    · simp only [Bool.false_eq_true, ite_false, one_div, mul_one]
    · simp only [ite_true, hagree i ((mem_maskSet M i).mpr hMi), one_div, mul_one]
  · rw [ite_eq_right hagree, mul_zero]
    push Not at hagree
    obtain ⟨i, hiI, hne⟩ := hagree
    exact (Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp only [(mem_maskSet M i).mp hiI, hne, ite_true, ite_false])).symm

/-- **Independent-Mask Coupling Identity**
[DahiyaGoosHarmsHatamiHatamiLovettYuan2026, Section 4, p. 7]:
the `ρ`-correlated pair expectation `noisePairExpect ρ F` equals the Bernoulli-weighted average
over coordinate masks `M`, uniform shared bits `w` on `maskSet M`, and independent uniform bits
`x', y'` outside `maskSet M`. The identity is algebraic and holds for all `ρ : ℝ`; when
`0 ≤ ρ ≤ 1`, it admits the probabilistic interpretation of sampling `I ∼ Ber(ρ)^|ι|`, shared
uniform `w` on `I`, and independent uniform `x', y'` on `Iᶜ`. -/
theorem noisePairExpect_eq_bernoulliAverage_combine (ρ : ℝ)
    (F : (ι → Bool) → (ι → Bool) → ℝ) :
    noisePairExpect ρ F =
      bernoulliAverage ρ fun M : ι → Bool =>
        𝔼 w : {i : ι // i ∈ maskSet M} → Bool,
          𝔼 x' : {i : ι // i ∉ maskSet M} → Bool,
            𝔼 y' : {i : ι // i ∉ maskSet M} → Bool,
              F (combineMask (maskSet M) w x') (combineMask (maskSet M) w y') := by
  simp_rw [tripleExpect_combineMask_eq_sum]
  rw [noisePairExpect_eq_sum_prod, bernoulliAverage_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [bernoulliAverage_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [show (fun M : ι → Bool =>
      (∏ i : ι, if M i then (if x i = y i then (1 / 2 : ℝ) else 0) else 1 / 4) * F x y) =
      fun M => F x y * ∏ i : ι, if M i then (if x i = y i then (1 / 2 : ℝ) else 0) else 1 / 4 from
    funext fun M => mul_comm _ _, bernoulliAverage_const_mul, mul_comm (F x y)]
  congr 1
  rw [bernoulliAverage_prod ρ
    (fun i b => if b then (if x i = y i then (1 / 2 : ℝ) else 0) else 1 / 4)]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hxy : x i = y i
  · simp only [hxy, Bool.false_eq_true, ite_false, ite_true]
    ring
  · simp only [hxy, Bool.false_eq_true, ite_false, ite_true]
    ring

/-- **Independent-Mask Coupling Identity for a rectangle `A × B`**. -/
theorem rectNoiseCorr_eq_bernoulliAverage_combine (ρ : ℝ) (A B : Finset (ι → Bool)) :
    rectNoiseCorr ρ A B =
      bernoulliAverage ρ fun M : ι → Bool =>
        𝔼 w : {i : ι // i ∈ maskSet M} → Bool,
          𝔼 x' : {i : ι // i ∉ maskSet M} → Bool,
            𝔼 y' : {i : ι // i ∉ maskSet M} → Bool,
              indFun A (combineMask (maskSet M) w x') *
                indFun B (combineMask (maskSet M) w y') := by
  rw [← noisePairExpect_rect, noisePairExpect_eq_bernoulliAverage_combine]

/-! ### Single-rectangle hypercontractive noise-correlation bound -/

/-- Exact `L^{1 + r}` squared norm of `indFun A` equals `setDens A ^ (2 / (1 + r))`. -/
private theorem lpNorm_indFun_sq {r : ℝ} (hr : 0 ≤ r) (A : Finset (ι → Bool)) :
    Cslib.lpNorm (1 + r) (indFun A) ^ 2 = setDens A ^ (2 / (1 + r)) := by
  have h1r : (1 + r : ℝ) ≠ 0 := by linarith
  rw [indFun_eq_set_indicator, Cslib.lpNorm_indicator_one h1r]
  have hE : (𝔼 x, (A : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x) = setDens A := by
    rw [← indFun_eq_set_indicator, expect_indFun]
  rw [hE, ← Real.rpow_natCast, ← Real.rpow_mul (setDens_nonneg A), Nat.cast_ofNat,
    inv_mul_eq_div]

/-- Non-empty Fourier tail of `noiseStability |ρ| (indFun A)` is bounded by
`setDens A ^ (2 / (1 + |ρ|)) - setDens A ^ 2`. -/
private theorem sum_erase_empty_fourier_sq_le {ρ : ℝ} (hρ : |ρ| ≤ 1) (A : Finset (ι → Bool)) :
    ∑ S ∈ Finset.univ.erase (∅ : Finset ι), |ρ| ^ #S * fourierCoeff (indFun A) S ^ 2 ≤
      setDens A ^ (2 / (1 + |ρ|)) - setDens A ^ 2 := by
  have hstab := noiseStability_eq_sum |ρ| (indFun A)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset ι)),
    Finset.card_empty, pow_zero, one_mul, fourierCoeff_indFun_empty] at hstab
  have hhc := noiseStability_le_lpNorm_sq (abs_nonneg ρ) hρ (indFun A)
  rw [lpNorm_indFun_sq (abs_nonneg ρ)] at hhc
  linarith

/-- **Single-Rectangle Hypercontractive Noise-Correlation Bound** (for all `|ρ| ≤ 1`):
`|rectNoiseCorr ρ A B - rectUnifProd A B| ≤ √(p^(2/(1+|ρ|)) - p^2) * √(q^(2/(1+|ρ|)) - q^2)`. -/
theorem abs_rectNoiseCorr_sub_rectUnifProd_le_abs {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (A B : Finset (ι → Bool)) :
    |rectNoiseCorr ρ A B - rectUnifProd A B| ≤
      Real.sqrt (setDens A ^ (2 / (1 + |ρ|)) - setDens A ^ 2) *
        Real.sqrt (setDens B ^ (2 / (1 + |ρ|)) - setDens B ^ 2) := by
  have hfour : rectNoiseCorr ρ A B - rectUnifProd A B =
      ∑ S ∈ Finset.univ.erase (∅ : Finset ι),
        ρ ^ #S * (fourierCoeff (indFun A) S * fourierCoeff (indFun B) S) := by
    have heq := expect_mul_noiseOp_eq_sum ρ (indFun A) (indFun B)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset ι)),
      Finset.card_empty, pow_zero, one_mul, fourierCoeff_indFun_empty,
      fourierCoeff_indFun_empty] at heq
    unfold rectNoiseCorr rectUnifProd
    linarith
  let a : Finset ι → ℝ := fun S => Real.sqrt (|ρ| ^ #S) * |fourierCoeff (indFun A) S|
  let b : Finset ι → ℝ := fun S => Real.sqrt (|ρ| ^ #S) * |fourierCoeff (indFun B) S|
  have hab (S : Finset ι) :
      |ρ ^ #S * (fourierCoeff (indFun A) S * fourierCoeff (indFun B) S)| = a S * b S := by
    rw [abs_mul, abs_mul, abs_pow]
    have hsq : Real.sqrt (|ρ| ^ #S) * Real.sqrt (|ρ| ^ #S) = |ρ| ^ #S :=
      Real.mul_self_sqrt (pow_nonneg (abs_nonneg ρ) _)
    calc |ρ| ^ #S * (|fourierCoeff (indFun A) S| * |fourierCoeff (indFun B) S|)
        = (Real.sqrt (|ρ| ^ #S) * Real.sqrt (|ρ| ^ #S)) *
            (|fourierCoeff (indFun A) S| * |fourierCoeff (indFun B) S|) := by rw [hsq]
      _ = a S * b S := by simp only [a, b]; ring
  have ha_sq (S : Finset ι) : a S ^ 2 = |ρ| ^ #S * fourierCoeff (indFun A) S ^ 2 := by
    simp only [a, mul_pow, Real.sq_sqrt (pow_nonneg (abs_nonneg ρ) _), sq_abs]
  have hb_sq (S : Finset ι) : b S ^ 2 = |ρ| ^ #S * fourierCoeff (indFun B) S ^ 2 := by
    simp only [b, mul_pow, Real.sq_sqrt (pow_nonneg (abs_nonneg ρ) _), sq_abs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase (∅ : Finset ι)) a b
  have hsum_nonneg : 0 ≤ ∑ S ∈ Finset.univ.erase (∅ : Finset ι), a S * b S :=
    Finset.sum_nonneg fun S _ => mul_nonneg (by positivity) (by positivity)
  have hA_le := sum_erase_empty_fourier_sq_le hρ A
  have hB_le := sum_erase_empty_fourier_sq_le hρ B
  have hA_nonneg : 0 ≤ ∑ S ∈ Finset.univ.erase (∅ : Finset ι), a S ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB_nonneg : 0 ≤ ∑ S ∈ Finset.univ.erase (∅ : Finset ι), b S ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc |rectNoiseCorr ρ A B - rectUnifProd A B|
      ≤ ∑ S ∈ Finset.univ.erase (∅ : Finset ι), a S * b S := by
        rw [hfour]
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun S _ => hab S)
    _ ≤ Real.sqrt ((∑ S ∈ Finset.univ.erase (∅ : Finset ι), a S ^ 2) *
          (∑ S ∈ Finset.univ.erase (∅ : Finset ι), b S ^ 2)) :=
        Real.le_sqrt_of_sq_le hcs
    _ = Real.sqrt (∑ S ∈ Finset.univ.erase (∅ : Finset ι), a S ^ 2) *
          Real.sqrt (∑ S ∈ Finset.univ.erase (∅ : Finset ι), b S ^ 2) :=
        Real.sqrt_mul hA_nonneg _
    _ ≤ Real.sqrt (setDens A ^ (2 / (1 + |ρ|)) - setDens A ^ 2) *
          Real.sqrt (setDens B ^ (2 / (1 + |ρ|)) - setDens B ^ 2) := by
        refine mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        · exact Real.sqrt_le_sqrt (by simpa only [ha_sq] using hA_le)
        · exact Real.sqrt_le_sqrt (by simpa only [hb_sq] using hB_le)

/-- **Single-Rectangle Hypercontractive Noise-Correlation Bound** (for `0 ≤ ρ ≤ 1`):
`|rectNoiseCorr ρ A B - setDens A * setDens B| ≤ √(p^(2/(1+ρ)) - p^2) * √(q^(2/(1+ρ)) - q^2)`. -/
theorem abs_rectNoiseCorr_sub_rectUnifProd_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (A B : Finset (ι → Bool)) :
    |rectNoiseCorr ρ A B - rectUnifProd A B| ≤
      Real.sqrt (setDens A ^ (2 / (1 + ρ)) - setDens A ^ 2) *
        Real.sqrt (setDens B ^ (2 / (1 + ρ)) - setDens B ^ 2) := by
  have h := abs_rectNoiseCorr_sub_rectUnifProd_le_abs (abs_le.mpr ⟨by linarith, hρ1⟩) A B
  rwa [abs_of_nonneg hρ0] at h

/-- Coarse power bound for any rectangle:
`|rectNoiseCorr ρ A B - rectUnifProd A B| ≤ (setDens A * setDens B) ^ (1 / (1 + |ρ|))`. -/
theorem rectNoiseCorr_dev_le_rpow {ρ : ℝ} (hρ : |ρ| ≤ 1) (A B : Finset (ι → Bool)) :
    |rectNoiseCorr ρ A B - rectUnifProd A B| ≤
      (setDens A * setDens B) ^ (1 / (1 + |ρ|)) := by
  have h1r : 0 < 1 + |ρ| := by linarith [abs_nonneg ρ]
  have hsqrt_pow (p : ℝ) (hp : 0 ≤ p) :
      Real.sqrt (p ^ (2 / (1 + |ρ|)) - p ^ 2) ≤ p ^ (1 / (1 + |ρ|)) := by
    calc Real.sqrt (p ^ (2 / (1 + |ρ|)) - p ^ 2)
        ≤ Real.sqrt (p ^ (2 / (1 + |ρ|))) :=
          Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg p))
      _ = p ^ (1 / (1 + |ρ|)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp]
          congr 1
          field_simp [h1r.ne']
  calc |rectNoiseCorr ρ A B - rectUnifProd A B|
      ≤ Real.sqrt (setDens A ^ (2 / (1 + |ρ|)) - setDens A ^ 2) *
          Real.sqrt (setDens B ^ (2 / (1 + |ρ|)) - setDens B ^ 2) :=
        abs_rectNoiseCorr_sub_rectUnifProd_le_abs hρ A B
    _ ≤ setDens A ^ (1 / (1 + |ρ|)) * setDens B ^ (1 / (1 + |ρ|)) :=
        mul_le_mul (hsqrt_pow _ (setDens_nonneg A)) (hsqrt_pow _ (setDens_nonneg B))
          (Real.sqrt_nonneg _) (Real.rpow_nonneg (setDens_nonneg A) _)
    _ = (setDens A * setDens B) ^ (1 / (1 + |ρ|)) :=
        (Real.mul_rpow (setDens_nonneg A) (setDens_nonneg B)).symm

/-! ### General rectangle-partition noise-correlation theorem -/

/-- Sum of `rectNoiseCorr` over any subfamily of pairwise-disjoint rectangles lies in `[0, 1]`. -/
theorem sum_rectNoiseCorr_mem_Icc_of_pairwise_disjoint {L : ℕ}
    {A B : Fin L → Finset (ι → Bool)}
    (hdisj : Pairwise fun i j => Disjoint (A i ×ˢ B i) (A j ×ˢ B j))
    (S : Finset (Fin L)) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ j ∈ S, rectNoiseCorr ρ (A j) (B j) ∈ Set.Icc (0 : ℝ) 1 := by
  have hpt (x y : ι → Bool) :
      0 ≤ ∑ j ∈ S, indFun (A j) x * indFun (B j) y ∧
        ∑ j ∈ S, indFun (A j) x * indFun (B j) y ≤ 1 := by
    have hnonneg : 0 ≤ ∑ j ∈ S, indFun (A j) x * indFun (B j) y :=
      Finset.sum_nonneg fun j _ => by
        unfold indFun
        split_ifs <;> norm_num
    refine ⟨hnonneg, ?_⟩
    by_cases hex : ∃ j ∈ S, x ∈ A j ∧ y ∈ B j
    · obtain ⟨j₀, hj₀S, hx₀, hy₀⟩ := hex
      have huniq : ∀ j ∈ S, j ≠ j₀ → indFun (A j) x * indFun (B j) y = 0 := by
        intro j _ hne
        have hnot : ¬ (x ∈ A j ∧ y ∈ B j) := fun ⟨hx, hy⟩ =>
          Finset.disjoint_left.mp (hdisj hne)
            (show (x, y) ∈ A j ×ˢ B j from Finset.mem_product.mpr ⟨hx, hy⟩)
            (show (x, y) ∈ A j₀ ×ˢ B j₀ from Finset.mem_product.mpr ⟨hx₀, hy₀⟩)
        unfold indFun
        by_cases hx : x ∈ A j <;> by_cases hy : y ∈ B j
        · exact (hnot ⟨hx, hy⟩).elim
        · simp only [hx, hy, ite_true, ite_false, mul_zero]
        · simp only [hx, hy, ite_true, ite_false, zero_mul]
        · simp only [hx, hy, ite_false, mul_zero]
      rw [Finset.sum_eq_single j₀ huniq (fun h => (h hj₀S).elim)]
      simp only [indFun, hx₀, hy₀, ite_true, mul_one, le_rfl]
    · push Not at hex
      have hzero : ∑ j ∈ S, indFun (A j) x * indFun (B j) y = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        unfold indFun
        by_cases hx : x ∈ A j
        · simp only [hx, hex j hj hx, ite_true, ite_false, mul_zero]
        · simp only [hx, ite_false, zero_mul]
      linarith
  have heq : ∑ j ∈ S, rectNoiseCorr ρ (A j) (B j) =
      𝔼 x, noiseOp ρ (fun y => ∑ j ∈ S, indFun (A j) x * indFun (B j) y) x := by
    simp only [rectNoiseCorr]
    rw [← expect_sum_comm]
    refine expect_congr rfl fun x _ => ?_
    simp_rw [← noiseOp_const_mul]
    exact (bernoulliAverage_sum S ((1 - ρ) / 2)
      (fun j P => indFun (A j) x * indFun (B j) (x + P))).symm
  rw [heq]
  constructor
  · exact expect_nonneg fun x _ =>
      noiseOp_nonneg hρ.1 hρ.2 (fun y => (hpt x y).1) x
  · refine expect_le univ_nonempty fun x _ => ?_
    have hle := bernoulliAverage_mono (p := (1 - ρ) / 2) (by linarith [hρ.2]) (by linarith [hρ.1])
      (f := fun P => ∑ j ∈ S, indFun (A j) x * indFun (B j) (x + P)) (g := fun _ => 1)
      (fun P => (hpt x (x + P)).2)
    simpa only [noiseOp, bernoulliAverage_const] using hle

omit [DecidableEq ι] in
/-- Sum of `rectUnifProd` over any subfamily of pairwise-disjoint rectangles lies in `[0, 1]`. -/
theorem sum_rectUnifProd_mem_Icc_of_pairwise_disjoint {L : ℕ}
    {A B : Fin L → Finset (ι → Bool)}
    (hdisj : Pairwise fun i j => Disjoint (A i ×ˢ B i) (A j ×ˢ B j))
    (S : Finset (Fin L)) :
    ∑ j ∈ S, rectUnifProd (A j) (B j) ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  have h := sum_rectNoiseCorr_mem_Icc_of_pairwise_disjoint hdisj S
    (ρ := 0) ⟨by norm_num, by norm_num⟩
  simpa only [rectNoiseCorr_zero] using h

/-- Elementary exponential bound: `exp u - 1 ≤ 2 * u` for `u ∈ [0, 1]`. -/
private theorem exp_sub_one_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u - 1 ≤ 2 * u := by
  have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (abs_le.mpr ⟨by linarith, hu1⟩))).2
  nlinarith

/-- Elementary upper bound `Real.negMulLog W ≤ 1` for `W ∈ [0, 1]`. -/
private theorem negMulLog_le_one {W : ℝ} (hW0 : 0 ≤ W) (hW1 : W ≤ 1) :
    Real.negMulLog W ≤ 1 := by
  rcases eq_or_lt_of_le hW0 with rfl | hWpos
  · simp only [Real.negMulLog_zero, zero_le_one]
  · have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hWpos)
    rw [Real.log_inv] at hlog
    rw [Real.negMulLog, neg_mul, ← mul_neg]
    have hmul := mul_le_mul_of_nonneg_left hlog hWpos.le
    rw [mul_sub, mul_inv_cancel₀ hWpos.ne', mul_one] at hmul
    linarith

/-- Entropy-sum bound via Jensen on concave `Real.negMulLog`:
for `S.card ≤ 2 ^ d` and nonnegative weights `w` with `∑ j ∈ S, w j ≤ 1`,
`∑ j ∈ S, Real.negMulLog (w j) ≤ d + 1`. -/
theorem sum_negMulLog_le_of_sum_le_one {α : Type*} (S : Finset α) {d : ℕ}
    (hcard : S.card ≤ 2 ^ d) {w : α → ℝ} (hw0 : ∀ j ∈ S, 0 ≤ w j)
    (hwsum : ∑ j ∈ S, w j ≤ 1) :
    ∑ j ∈ S, Real.negMulLog (w j) ≤ (d : ℝ) + 1 := by
  by_cases hS : S.Nonempty
  · set k : ℝ := (S.card : ℝ)
    have hkpos : 0 < k := Nat.cast_pos.mpr hS.card_pos
    set W : ℝ := ∑ j ∈ S, w j
    have hW0 : 0 ≤ W := Finset.sum_nonneg hw0
    have hjensen := Real.concaveOn_negMulLog.le_map_sum
      (t := S) (w := fun _ => k⁻¹) (p := w)
      (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hkpos.ne'])
      (fun j hj => hw0 j hj)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
    have hmul : ∑ j ∈ S, Real.negMulLog (w j) ≤ k * Real.negMulLog (k⁻¹ * W) := by
      have h := mul_le_mul_of_nonneg_left hjensen hkpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hkpos.ne', one_mul] at h
    have hexpand : k * Real.negMulLog (k⁻¹ * W) = Real.negMulLog W + W * Real.log k := by
      rw [Real.negMulLog_mul, Real.negMulLog, Real.log_inv]
      field_simp [hkpos.ne']
      ring
    have hk_le : k ≤ (2 : ℝ) ^ d := by
      change (S.card : ℝ) ≤ (2 : ℝ) ^ d
      exact_mod_cast hcard
    have hlogk : Real.log k ≤ (d : ℝ) := by
      calc Real.log k ≤ Real.log ((2 : ℝ) ^ d) := Real.log_le_log hkpos hk_le
        _ = (d : ℝ) * Real.log 2 := Real.log_pow 2 d
        _ ≤ (d : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg d)
        _ = (d : ℝ) := mul_one _
    have hWlogk : W * Real.log k ≤ (d : ℝ) :=
      (mul_le_mul_of_nonneg_left hlogk hW0).trans
        ((mul_le_mul_of_nonneg_right hwsum (Nat.cast_nonneg d)).trans_eq (one_mul _))
    linarith [hmul, hexpand, negMulLog_le_one hW0 hwsum]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
    positivity

/-- Log-power difference bound for a density `x ∈ [(r / 2^d)^2, 1]` under `r * (d + 1) ≤ 1 / 16`. -/
private theorem rpow_sub_sq_le_four_mul {r x : ℝ} {d : ℕ}
    (hr0 : 0 < r) (hrd : r * ((d : ℝ) + 1) ≤ 1 / 16)
    (hx_lo : (r / (2 : ℝ) ^ d) ^ 2 ≤ x) (hx_hi : x ≤ 1) :
    x ^ (2 / (1 + r)) - x ^ 2 ≤ 4 * r * x ^ 2 * Real.log x⁻¹ := by
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx_lo
  have h1r : 0 < 1 + r := by linarith
  have hr_le : r ≤ 1 / 16 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
  set u : ℝ := (2 * r / (1 + r)) * Real.log x⁻¹
  have hlog_inv_nonneg : 0 ≤ Real.log x⁻¹ :=
    Real.log_nonneg ((one_le_inv₀ hxpos).mpr hx_hi)
  have hu0 : 0 ≤ u := mul_nonneg (by positivity) hlog_inv_nonneg
  -- Upper bound `u ≤ 1` using `log (1/r) ≤ log 8 + 1/(8r) - 1`
  have hlog_inv_le : Real.log x⁻¹ ≤ 2 * ((d : ℝ) * Real.log 2 + Real.log r⁻¹) := by
    have hinv_le : x⁻¹ ≤ ((2 : ℝ) ^ d / r) ^ 2 := by
      rw [inv_le_comm₀ hxpos (by positivity), ← inv_pow, inv_div]
      exact hx_lo
    calc Real.log x⁻¹
        ≤ Real.log (((2 : ℝ) ^ d / r) ^ 2) := Real.log_le_log (inv_pos.mpr hxpos) hinv_le
      _ = 2 * Real.log ((2 : ℝ) ^ d * r⁻¹) := by
          rw [Real.log_pow, div_eq_mul_inv]; push_cast; rfl
      _ = 2 * ((d : ℝ) * Real.log 2 + Real.log r⁻¹) := by
          rw [Real.log_mul (by positivity) (inv_ne_zero hr0.ne'), Real.log_pow]
  have hr_log_inv : r * Real.log r⁻¹ ≤ r * (3 * Real.log 2 - 1) + 1 / 8 := by
    have hsplit : Real.log r⁻¹ = Real.log 8 + Real.log (1 / (8 * r)) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      congr 1
      field_simp [hr0.ne']
    have hlog8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
      push_cast
      rfl
    have hle := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (8 * r) by positivity)
    have hmul := mul_le_mul_of_nonneg_left (by linarith [hsplit, hlog8, hle]) hr0.le
    have hcancel : r * (1 / (8 * r)) = 1 / 8 := by field_simp [hr0.ne']
    nlinarith
  have hu1 : u ≤ 1 := by
    have hfrac : 2 * r / (1 + r) ≤ 2 * r := by
      rw [div_le_iff₀ h1r]
      nlinarith
    have hlog2 : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : u ≤ 2 * r * (2 * ((d : ℝ) * Real.log 2 + Real.log r⁻¹)) :=
      (mul_le_mul_of_nonneg_right hfrac hlog_inv_nonneg).trans
        (mul_le_mul_of_nonneg_left hlog_inv_le (by positivity))
    have h1' : u ≤ 4 * (r * (d : ℝ)) * Real.log 2 + 4 * (r * Real.log r⁻¹) := by linarith
    have hrd' : r * (d : ℝ) ≤ 1 / 16 - r := by linarith
    nlinarith [h1', hr_log_inv, hlog2, hlog2_pos, hrd', hr_le, hr0, Nat.cast_nonneg (α := ℝ) d]
  have hexp_eq : x ^ (2 / (1 + r)) - x ^ 2 = x ^ 2 * (Real.exp u - 1) := by
    have hrpow : x ^ (2 / (1 + r)) = x ^ 2 * Real.exp u := by
      rw [Real.rpow_def_of_pos hxpos, ← Real.rpow_natCast x 2, Real.rpow_def_of_pos hxpos,
        ← Real.exp_add]
      congr 1
      simp only [u, Real.log_inv, Nat.cast_ofNat]
      field_simp [h1r.ne']
      ring
    rw [hrpow]
    ring
  rw [hexp_eq]
  have h2u : Real.exp u - 1 ≤ 4 * r * Real.log x⁻¹ := by
    have hfrac : 2 * r / (1 + r) ≤ 2 * r := by
      rw [div_le_iff₀ h1r]
      nlinarith
    calc Real.exp u - 1 ≤ 2 * u := exp_sub_one_le_two_mul hu0 hu1
      _ = 2 * ((2 * r / (1 + r)) * Real.log x⁻¹) := rfl
      _ ≤ 2 * ((2 * r) * Real.log x⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfrac hlog_inv_nonneg) (by norm_num)
      _ = 4 * r * Real.log x⁻¹ := by ring
  calc x ^ 2 * (Real.exp u - 1)
      ≤ x ^ 2 * (4 * r * Real.log x⁻¹) := mul_le_mul_of_nonneg_left h2u (sq_nonneg x)
    _ = 4 * r * x ^ 2 * Real.log x⁻¹ := by ring

/-- Entropy-weighted deviation bound for a large rectangle (`p * q ≥ (|ρ| / 2^d)^2`)
under `|ρ| * (d + 1) ≤ 1 / 16`. -/
theorem rectNoiseCorr_dev_le_negMulLog {ρ : ℝ} {d : ℕ}
    (hρ0 : 0 < |ρ|) (hρd : |ρ| * ((d : ℝ) + 1) ≤ 1 / 16)
    (A B : Finset (ι → Bool))
    (hlarge : (|ρ| / (2 : ℝ) ^ d) ^ 2 ≤ setDens A * setDens B) :
    |rectNoiseCorr ρ A B - rectUnifProd A B| ≤
      2 * |ρ| * Real.negMulLog (setDens A * setDens B) := by
  set r := |ρ|
  set p := setDens A
  set q := setDens B
  have hp0 : 0 ≤ p := setDens_nonneg A
  have hp1 : p ≤ 1 := setDens_le_one A
  have hq0 : 0 ≤ q := setDens_nonneg B
  have hq1 : q ≤ 1 := setDens_le_one B
  have hr1 : r ≤ 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hp_lo : (r / (2 : ℝ) ^ d) ^ 2 ≤ p := hlarge.trans (mul_le_of_le_one_right hp0 hq1)
  have hq_lo : (r / (2 : ℝ) ^ d) ^ 2 ≤ q := hlarge.trans (mul_le_of_le_one_left hq0 hp1)
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp_lo
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hq_lo
  have hlp : 0 ≤ Real.log p⁻¹ := Real.log_nonneg ((one_le_inv₀ hp_pos).mpr hp1)
  have hlq : 0 ≤ Real.log q⁻¹ := Real.log_nonneg ((one_le_inv₀ hq_pos).mpr hq1)
  have hsqrt_side (x : ℝ) (hx0 : 0 ≤ x) (hx_lo : (r / (2 : ℝ) ^ d) ^ 2 ≤ x) (hx_hi : x ≤ 1) :
      Real.sqrt (x ^ (2 / (1 + r)) - x ^ 2) ≤
        Real.sqrt (4 * r) * x * Real.sqrt (Real.log x⁻¹) := by
    calc Real.sqrt (x ^ (2 / (1 + r)) - x ^ 2)
        ≤ Real.sqrt ((4 * r * x ^ 2) * Real.log x⁻¹) :=
          Real.sqrt_le_sqrt (rpow_sub_sq_le_four_mul hρ0 hρd hx_lo hx_hi)
      _ = Real.sqrt (4 * r) * Real.sqrt (x ^ 2) * Real.sqrt (Real.log x⁻¹) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      _ = Real.sqrt (4 * r) * x * Real.sqrt (Real.log x⁻¹) := by
          rw [Real.sqrt_sq hx0]
  have hsqrt_p := hsqrt_side p hp0 hp_lo hp1
  have hsqrt_q := hsqrt_side q hq0 hq_lo hq1
  have hamgm : 2 * (Real.sqrt (Real.log p⁻¹) * Real.sqrt (Real.log q⁻¹)) ≤
      Real.log p⁻¹ + Real.log q⁻¹ := by
    have hsq := sq_nonneg (Real.sqrt (Real.log p⁻¹) - Real.sqrt (Real.log q⁻¹))
    rw [sub_sq, Real.sq_sqrt hlp, Real.sq_sqrt hlq] at hsq
    linarith
  have hlog_prod : Real.log p⁻¹ + Real.log q⁻¹ = -Real.log (p * q) := by
    rw [Real.log_inv, Real.log_inv, Real.log_mul hp_pos.ne' hq_pos.ne']
    ring
  calc |rectNoiseCorr ρ A B - rectUnifProd A B|
      ≤ Real.sqrt (p ^ (2 / (1 + r)) - p ^ 2) * Real.sqrt (q ^ (2 / (1 + r)) - q ^ 2) :=
        abs_rectNoiseCorr_sub_rectUnifProd_le_abs hr1 A B
    _ ≤ (Real.sqrt (4 * r) * p * Real.sqrt (Real.log p⁻¹)) *
          (Real.sqrt (4 * r) * q * Real.sqrt (Real.log q⁻¹)) :=
        mul_le_mul hsqrt_p hsqrt_q (Real.sqrt_nonneg _) (by positivity)
    _ = 2 * r * (p * q) * (2 * (Real.sqrt (Real.log p⁻¹) * Real.sqrt (Real.log q⁻¹))) := by
        have h4 : Real.sqrt (4 * r) * Real.sqrt (4 * r) = 4 * r :=
          Real.mul_self_sqrt (by positivity)
        calc (Real.sqrt (4 * r) * p * Real.sqrt (Real.log p⁻¹)) *
              (Real.sqrt (4 * r) * q * Real.sqrt (Real.log q⁻¹))
            = (Real.sqrt (4 * r) * Real.sqrt (4 * r)) * (p * q) *
                (Real.sqrt (Real.log p⁻¹) * Real.sqrt (Real.log q⁻¹)) := by ring
          _ = (4 * r) * (p * q) * (Real.sqrt (Real.log p⁻¹) * Real.sqrt (Real.log q⁻¹)) := by
              rw [h4]
          _ = 2 * r * (p * q) * (2 * (Real.sqrt (Real.log p⁻¹) * Real.sqrt (Real.log q⁻¹))) := by
              ring
    _ ≤ 2 * r * (p * q) * (Real.log p⁻¹ + Real.log q⁻¹) :=
        mul_le_mul_of_nonneg_left hamgm (by positivity)
    _ = 2 * r * Real.negMulLog (p * q) := by
        rw [hlog_prod, Real.negMulLog]
        ring

/-- **General Rectangle-Partition Noise-Correlation Theorem**:
for any pairwise-disjoint family of `L ≤ 2 ^ d` rectangles `A_j × B_j`, any subfamily
`S : Finset (Fin L)`, and any `ρ ∈ [-1, 1]`,
`|∑ j ∈ S, rectNoiseCorr ρ (A j) (B j) - ∑ j ∈ S, rectUnifProd (A j) (B j)|`
is at most `16 * |ρ| * (d + 1)`. -/
theorem rectPartitionNoiseCorr_bound {L d : ℕ} (hL : L ≤ 2 ^ d)
    (A B : Fin L → Finset (ι → Bool))
    (hdisj : Pairwise fun i j => Disjoint (A i ×ˢ B i) (A j ×ˢ B j))
    (S : Finset (Fin L)) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    |∑ j ∈ S, rectNoiseCorr ρ (A j) (B j) - ∑ j ∈ S, rectUnifProd (A j) (B j)| ≤
      16 * |ρ| * ((d : ℝ) + 1) := by
  set r := |ρ|
  have hr0 : 0 ≤ r := abs_nonneg ρ
  have hr1 : r ≤ 1 := abs_le.mpr hρ
  rcases eq_or_lt_of_le hr0 with hr_eq | hr_pos
  · have hρz : ρ = 0 := abs_eq_zero.mp hr_eq.symm
    subst hρz
    simp only [rectNoiseCorr_zero, sub_self, abs_zero, r, mul_zero, zero_mul, le_rfl]
  by_cases hbig : 1 / 16 ≤ r * ((d : ℝ) + 1)
  · have h1 := sum_rectNoiseCorr_mem_Icc_of_pairwise_disjoint hdisj S hρ
    have h2 := sum_rectUnifProd_mem_Icc_of_pairwise_disjoint hdisj S
    have habs : |∑ j ∈ S, rectNoiseCorr ρ (A j) (B j) - ∑ j ∈ S, rectUnifProd (A j) (B j)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    linarith
  · push Not at hbig
    set τ : ℝ := (r / (2 : ℝ) ^ d) ^ 2
    set S_tiny := S.filter fun j => setDens (A j) * setDens (B j) < τ
    set S_large := S.filter fun j => ¬ (setDens (A j) * setDens (B j) < τ)
    have hsplit :
        ∑ j ∈ S, |rectNoiseCorr ρ (A j) (B j) - rectUnifProd (A j) (B j)| =
          (∑ j ∈ S_tiny, |rectNoiseCorr ρ (A j) (B j) - rectUnifProd (A j) (B j)|) +
            ∑ j ∈ S_large, |rectNoiseCorr ρ (A j) (B j) - rectUnifProd (A j) (B j)| :=
      (Finset.sum_filter_add_sum_filter_not S (fun j => setDens (A j) * setDens (B j) < τ) _).symm
    have htiny :
        ∑ j ∈ S_tiny, |rectNoiseCorr ρ (A j) (B j) - rectUnifProd (A j) (B j)| ≤ r := by
      have hterm (j : Fin L) (hj : j ∈ S_tiny) :
          |rectNoiseCorr ρ (A j) (B j) - rectUnifProd (A j) (B j)| ≤ r / (2 : ℝ) ^ d := by
        have hlt : setDens (A j) * setDens (B j) < τ := (Finset.mem_filter.mp hj).2
        have hpq0 : 0 ≤ setDens (A j) * setDens (B j) :=
          mul_nonneg (setDens_nonneg _) (setDens_nonneg _)
        have hpq1 : setDens (A j) * setDens (B j) ≤ 1 :=
          (mul_le_mul (setDens_le_one _) (setDens_le_one _) (setDens_nonneg _) zero_le_one).trans_eq
            (mul_one 1)
        have hexp : (1 / 2 : ℝ) ≤ 1 / (1 + r) := by
          rw [one_div, one_div]
          exact inv_anti₀ (by linarith) (by linarith)
        calc |rectNoiseCorr ρ (A j) (B j) - rectUnifProd (A j) (B j)|
            ≤ (setDens (A j) * setDens (B j)) ^ (1 / (1 + r)) :=
              rectNoiseCorr_dev_le_rpow hr1 (A j) (B j)
          _ ≤ (setDens (A j) * setDens (B j)) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge' hpq0 hpq1 (by norm_num) hexp
          _ = Real.sqrt (setDens (A j) * setDens (B j)) := (Real.sqrt_eq_rpow _).symm
          _ ≤ Real.sqrt τ := Real.sqrt_le_sqrt hlt.le
          _ = r / (2 : ℝ) ^ d := Real.sqrt_sq (by positivity)
      have hcard_tiny : (S_tiny.card : ℝ) ≤ (2 : ℝ) ^ d := by
        have hc : S_tiny.card ≤ 2 ^ d :=
          (Finset.card_le_univ S_tiny).trans (by simpa only [Fintype.card_fin] using hL)
        exact_mod_cast hc
      calc ∑ j ∈ S_tiny, |rectNoiseCorr ρ (A j) (B j) - rectUnifProd (A j) (B j)|
          ≤ ∑ _j ∈ S_tiny, (r / (2 : ℝ) ^ d) := Finset.sum_le_sum hterm
        _ = (S_tiny.card : ℝ) * (r / (2 : ℝ) ^ d) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ d * (r / (2 : ℝ) ^ d) :=
            mul_le_mul_of_nonneg_right hcard_tiny (by positivity)
        _ = r := mul_div_cancel₀ r (by positivity)
    have hlarge :
        ∑ j ∈ S_large, |rectNoiseCorr ρ (A j) (B j) - rectUnifProd (A j) (B j)| ≤
          2 * r * ((d : ℝ) + 1) := by
      have hcard_large : S_large.card ≤ 2 ^ d :=
        (Finset.card_le_univ S_large).trans (by simpa only [Fintype.card_fin] using hL)
      have hsum_le_one : ∑ j ∈ S_large, setDens (A j) * setDens (B j) ≤ 1 :=
        (sum_rectUnifProd_mem_Icc_of_pairwise_disjoint hdisj S_large).2
      calc ∑ j ∈ S_large, |rectNoiseCorr ρ (A j) (B j) - rectUnifProd (A j) (B j)|
          ≤ ∑ j ∈ S_large, 2 * r * Real.negMulLog (setDens (A j) * setDens (B j)) :=
            Finset.sum_le_sum fun j hj =>
              rectNoiseCorr_dev_le_negMulLog hr_pos hbig.le (A j) (B j)
                (not_lt.mp (Finset.mem_filter.mp hj).2)
        _ = 2 * r * ∑ j ∈ S_large, Real.negMulLog (setDens (A j) * setDens (B j)) := by
            rw [← Finset.mul_sum]
        _ ≤ 2 * r * ((d : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left
              (sum_negMulLog_le_of_sum_le_one S_large hcard_large
                (fun j _ => mul_nonneg (setDens_nonneg _) (setDens_nonneg _)) hsum_le_one)
              (by positivity)
    have htri :
        |∑ j ∈ S, rectNoiseCorr ρ (A j) (B j) - ∑ j ∈ S, rectUnifProd (A j) (B j)| ≤
          ∑ j ∈ S, |rectNoiseCorr ρ (A j) (B j) - rectUnifProd (A j) (B j)| := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    have hcomb : r + 2 * r * ((d : ℝ) + 1) ≤ 16 * r * ((d : ℝ) + 1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    linarith [htri, hsplit, htiny, hlarge, hcomb]

end Definitions

end Cslib.BooleanAnalysis.NoiseRectangle
