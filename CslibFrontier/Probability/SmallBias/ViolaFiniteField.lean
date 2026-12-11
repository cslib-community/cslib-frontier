/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Fooling.ModCompositePolyPRG.Generator
public import CslibFrontier.Probability.PMF
public import CslibFrontier.Probability.StatisticalDistance
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Algebra.Group.AddChar
import CslibFrontier.Foundations.Data.MvPolynomial.ShiftDerivatives
import CslibFrontier.Probability.HoeffdingStep
import CslibFrontier.Probability.PMF.ComplexExpect
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.SmallBias.Powering
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Viola's Sum of Small-Bias Generators Over Arbitrary Finite Fields

This module extends small-bias distributions and Viola's degree-`d` polynomial fooling theorem
from `ZMod 2` (`CslibFrontier.Probability.SmallBias.ViolaLowDegree`, [Viola2009, §1.1, Theorem 2])
and prime `ZMod p` to every finite field `F` (original clean-room extension to arbitrary finite
fields `𝔽_{p^s}`):

1. **Finite-field small-bias distributions and AGHP powering:** defines `IsFieldSmallBias` across
   all nontrivial `AddChar F ℂ`, proves single-character sufficiency
   (`isFieldSmallBias_of_single_addChar`), equivalence with `IsModSmallBias` on `ZMod p`
   (`isFieldSmallBias_iff_isModSmallBias`), and the `((n - 1) / |E|)` bias bound for extension-field
   powering `poweringField` [AlonGoldreichHastadPeralta1992].
2. **All-finite-field Viola polynomial fooling and TV bounds:** transporting `(ι → F)` along a
   `ZMod (ringChar F)`-linear basis and delegating to `ModCompositePolyPRG.viola_iter_foolsPhase`
   proves that the sum of `d ≥ 1` independent `ε`-biased distributions fools `ψ ∘ P` within
   `16 * ε ^ ((1 / 2) ^ (d - 1))` for every `P : MvPolynomial ι F` of total degree `≤ d` and every
   `ψ : AddChar F ℂ` (`viola_sum_fools_mvPolynomial_addChar`, `viola_sum_fools_zmod_mvPolynomial`),
   yielding pointwise residue (`16 * (1 - 1 / |F|) * ε ^ ((1 / 2) ^ (d - 1))`) and Plancherel
   total-variation (`8 * √(|F| - 1) * ε ^ ((1 / 2) ^ (d - 1))`) bounds (`viola_sum_dist_eval_le`).
3. **Sharpness and `(d - 1)`-summand impossibility:** analyzes the uniform law `innerProdZeroPMF`
   on the quadratic cone `{∑ x_i y_i = 0} ⊆ F ^ (2 * m)` (exponentially small bias
   `(q - 1) / (q ^ m + q - 1)` vs `1 - 1 / q ^ m` quadratic failure,
   `isFieldSmallBias_and_quad_fail_innerProdZero`) and proves Bogdanov–Viola (2010) / Lovett (2008)
   impossibility for sums of `d - 1` `ε`-biased distributions over every finite field `F`, `d ≥ 2`,
   and `ε > 0` (`exists_fieldSmallBias_sum_pred_not_fools`).

## Main definitions

* `Cslib.Probability.ViolaFiniteField.IsFieldSmallBias`
* `Cslib.Probability.ViolaFiniteField.poweringField`
* `Cslib.Probability.ViolaFiniteField.innerProdZeroPMF`

## Main results

* `Cslib.Probability.ViolaFiniteField.isFieldSmallBias_iff_isModSmallBias`
* `Cslib.Probability.ViolaFiniteField.isFieldSmallBias_of_single_addChar`
* `Cslib.Probability.ViolaFiniteField.isFieldSmallBias_poweringField`
* `Cslib.Probability.ViolaFiniteField.viola_sum_fools_mvPolynomial_addChar`
* `Cslib.Probability.ViolaFiniteField.viola_sum_fools_zmod_mvPolynomial`
* `Cslib.Probability.ViolaFiniteField.viola_sum_dist_eval_le`
* `Cslib.Probability.ViolaFiniteField.isFieldSmallBias_and_quad_fail_innerProdZero`
* `Cslib.Probability.ViolaFiniteField.exists_fieldSmallBias_sum_pred_not_fools`

## References

* [N. Alon, O. Goldreich, J. Håstad, and R. Peralta, *Simple constructions of almost `k`-wise
  independent random variables*][AlonGoldreichHastadPeralta1992]
* A. Bogdanov and E. Viola, *Pseudorandom bits for polynomials*, SIAM J. Comput. 39(6), 2010.
* S. Lovett, *Unconditional pseudorandom generators for low degree polynomials*, Theory Comput.
  5, 2009 (STOC 2008).
* [E. Viola, *The sum of `d` small-bias generators fools polynomials of degree `d`*,
  Computational Complexity 18(2), 209–217, 2009][Viola2009] (§1.1, Theorem 2 for `𝔽₂`).
-/

public section

namespace Cslib.Probability.ViolaFiniteField

open Cslib.Probability Cslib.Probability.PMF Cslib.Probability.ModCompositePolyPRG Cslib.Fourier
open Finset
open scoped BigOperators Cslib.Probability.PMF ComplexConjugate

/-! ### Section 1: Finite-Field Small-Bias Spaces and Additive Character Theory -/

/-- All-finite-field `ε`-biased law over `ι → F` across all nontrivial `ψ : AddChar F ℂ`. -/
@[expose] def IsFieldSmallBias {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Type*) [Field F] [Fintype F] (ε : ℝ) (D : PMF (ι → F)) : Prop :=
  ∀ ψ : AddChar F ℂ, ψ ≠ 1 → ∀ α : ι → F, α ≠ 0 →
    ‖∑ x : ι → F, ((D x).toReal : ℂ) * ψ (∑ i : ι, α i * x i)‖ ≤ ε

/-- Extension-field AGHP powering map `(x, y) ↦ (⟨x ^ i, y⟩_F)_{i < n}`
[AlonGoldreichHastadPeralta1992], generalizing `Cslib.BitString.powering` (`ZMod 2`) and
`ModCompositePolyPRG.poweringMod` (`ZMod p`) to arbitrary finite base fields `F`. -/
@[expose] def poweringField {F E : Type*} [Field F] [Field E] [Algebra F E] {s : ℕ}
    (coords : E ≃ₗ[F] (Fin s → F)) (n : ℕ) (seed : E × E) : Fin n → F :=
  fun i => ∑ j : Fin s, coords (seed.fst ^ i.val) j * coords seed.snd j

private theorem exists_addChar_eq_mulShift {F : Type*} [Field F] [Finite F]
    {ψ₀ : AddChar F ℂ} (hψ₀ : ψ₀ ≠ 1) (ψ : AddChar F ℂ) :
    ∃ c : F, ψ = ψ₀.mulShift c := by
  cases nonempty_fintype F
  have hbij : Function.Bijective (fun c : F => ψ₀.mulShift c) :=
    (Fintype.bijective_iff_injective_and_card _).2
      ⟨AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one hψ₀),
        (AddChar.card_eq (α := F)).symm⟩
  obtain ⟨c, hc⟩ := hbij.surjective ψ
  exact ⟨c, hc.symm⟩

private theorem sum_addChar_mul_eq_ite {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (a : F) :
    ∑ c : F, ψ (c * a) = if a = 0 then (Fintype.card F : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp
  · simp only [ha, ↓reduceIte]
    have hmul (c : F) : ψ (c * a) = ψ.mulShift a c := by
      rw [AddChar.mulShift_apply, mul_comm]
    simp_rw [hmul]
    exact AddChar.sum_eq_zero_of_ne_one ((AddChar.IsPrimitive.of_ne_one hψ) ha)

private theorem ite_eq_zero_eq_inv_card_mul_sum_addChar {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (a : F) :
    (if a = 0 then (1 : ℂ) else 0) = (Fintype.card F : ℂ)⁻¹ * ∑ c : F, ψ (c * a) := by
  rw [sum_addChar_mul_eq_ite hψ a]
  split_ifs
  · exact (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).symm
  · simp

private theorem sum_addChar_dotProduct_eq_zero {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {α : ι → F} (hα : α ≠ 0) :
    ∑ x : ι → F, ψ (∑ i : ι, α i * x i) = 0 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hα
  have hprod : ∑ x : ι → F, ψ (∑ i : ι, α i * x i) = ∏ i : ι, ∑ t : F, ψ (α i * t) := by
    simp_rw [AddChar.map_sum_eq_prod]
    exact (Fintype.prod_sum fun i t => ψ (α i * t)).symm
  rw [hprod]
  exact Finset.prod_eq_zero (mem_univ i₀)
    (AddChar.sum_eq_zero_of_ne_one ((AddChar.IsPrimitive.of_ne_one hψ) hi₀))

private theorem zmod_stdAddChar_ne_one (p : ℕ) [Fact p.Prime] :
    (ZMod.stdAddChar : AddChar (ZMod p) ℂ) ≠ 1 := fun h =>
  one_ne_zero (ZMod.injective_stdAddChar (N := p)
    (by simpa [one_apply] using congrArg (fun χ : AddChar (ZMod p) ℂ => χ 1) h))

/-- Single-character sufficiency for `IsFieldSmallBias F ε D` (`ψ₀ ≠ 1`). -/
theorem isFieldSmallBias_of_single_addChar {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] {ψ₀ : AddChar F ℂ} (hψ₀ : ψ₀ ≠ 1) {ε : ℝ} {D : PMF (ι → F)}
    (h : ∀ α : ι → F, α ≠ 0 → ‖∑ x : ι → F, ((D x).toReal : ℂ) * ψ₀ (∑ i, α i * x i)‖ ≤ ε) :
    IsFieldSmallBias F ε D := by
  intro ψ hψ α hα
  obtain ⟨c, rfl⟩ := exists_addChar_eq_mulShift hψ₀ ψ
  have hc : c ≠ 0 := by
    rintro rfl
    exact hψ (AddChar.mulShift_zero ψ₀)
  have hcα : (fun i => c * α i) ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hα
    exact fun h0 => mul_ne_zero hc hi₀ (congrFun h0 i₀)
  have heq (x : ι → F) :
      ψ₀.mulShift c (∑ i : ι, α i * x i) = ψ₀ (∑ i : ι, (c * α i) * x i) := by
    rw [AddChar.mulShift_apply, Finset.mul_sum]
    exact congrArg ψ₀ (sum_congr rfl fun i _ => by ring)
  simp_rw [heq]
  exact h (fun i => c * α i) hcα

/-- Prime-field equivalence `IsFieldSmallBias (ZMod p) ε D ↔ IsModSmallBias p ε D`. -/
theorem isFieldSmallBias_iff_isModSmallBias {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℕ) [Fact p.Prime] (ε : ℝ) (D : PMF (ι → ZMod p)) :
    IsFieldSmallBias (ZMod p) ε D ↔ IsModSmallBias p ε D := by
  constructor
  · intro h α hα
    simpa only [zmodPiChar_apply] using h ZMod.stdAddChar (zmod_stdAddChar_ne_one p) α hα
  · intro h
    refine isFieldSmallBias_of_single_addChar (zmod_stdAddChar_ne_one p) fun α hα => ?_
    simpa only [zmodPiChar_apply] using h α hα

/-- Small-bias bound `(n - 1) / |E|` for `poweringField`. -/
theorem isFieldSmallBias_poweringField {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {s : ℕ} (coords : E ≃ₗ[F] (Fin s → F)) (n : ℕ) :
    IsFieldSmallBias F (((n - 1 : ℕ) : ℝ) / (Fintype.card E : ℝ))
      ((PMF.uniformOfFintype (E × E)).map (poweringField coords n)) := by
  classical
  intro ψ hψ α hα
  have hE_pos : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
  have hE_ne : (Fintype.card E : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sum_map_mul_complex, sum_uniformOfFintype_mul_complex, Fintype.sum_prod_type,
    Fintype.card_prod, Nat.cast_mul, mul_inv]
  let β : Fin n → E := fun i => algebraMap F E (α i)
  have hdot (x y : E) :
      ∑ i : Fin n, α i * poweringField coords n (x, y) i =
        ∑ j : Fin s, coords (∑ i : Fin n, β i * x ^ i.val) j * coords y j := by
    have hpoly : (∑ i : Fin n, β i * x ^ i.val) = ∑ i : Fin n, α i • x ^ i.val :=
      sum_congr rfl fun i _ => (Algebra.smul_def (α i) (x ^ i.val)).symm
    rw [hpoly, map_sum]
    simp_rw [poweringField, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hinner (x : E) :
      ∑ y : E, ψ (∑ i : Fin n, α i * poweringField coords n (x, y) i) =
        if ∑ i : Fin n, β i * x ^ i.val = 0 then (Fintype.card E : ℂ) else 0 := by
    simp_rw [hdot x]
    rw [Fintype.sum_equiv coords.toEquiv
      (fun y => ψ (∑ j : Fin s, coords (∑ i : Fin n, β i * x ^ i.val) j * coords y j))
      (fun w => ψ (∑ j : Fin s, coords (∑ i : Fin n, β i * x ^ i.val) j * w j)) (fun _ => rfl)]
    by_cases hx : ∑ i : Fin n, β i * x ^ i.val = 0
    · simp only [hx, ↓reduceIte, map_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact_mod_cast (Fintype.card_congr coords.toEquiv).symm
    · simp only [hx, ↓reduceIte]
      exact sum_addChar_dotProduct_eq_zero hψ
        (by rwa [ne_eq, map_eq_zero_iff coords coords.injective])
  simp_rw [hinner]
  have hsum_roots :
      (Fintype.card E : ℂ)⁻¹ * (Fintype.card E : ℂ)⁻¹ *
        ∑ x : E, (if ∑ i : Fin n, β i * x ^ i.val = 0 then (Fintype.card E : ℂ) else 0) =
      (#(univ.filter fun x : E => ∑ i : Fin n, β i * x ^ i.val = 0) : ℂ) /
        (Fintype.card E : ℂ) := by
    have hite (x : E) :
        (if ∑ i : Fin n, β i * x ^ i.val = 0 then (Fintype.card E : ℂ) else 0) =
          (Fintype.card E : ℂ) * if ∑ i : Fin n, β i * x ^ i.val = 0 then 1 else 0 := by
      split_ifs <;> simp
    simp_rw [hite, ← Finset.mul_sum, Finset.sum_boole]
    field_simp
  rw [hsum_roots, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ hE_pos.le
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hα
  have hβ_ne : β ≠ 0 := fun h0 =>
    hi₀ ((algebraMap F E).injective ((congrFun h0 i₀).trans (map_zero _).symm))
  exact_mod_cast Cslib.BitString.card_filter_sum_mul_pow_eq_zero_le (F := E) hβ_ne

/-! ### Section 2: All-Finite-Field Viola Polynomial Fooling and Plancherel TV Bounds -/

private theorem totalDegree_shift_sub_le {ι F : Type*} [CommRing F]
    (w : ι → F) (Q : MvPolynomial ι F) :
    (MvPolynomial.shift w Q - Q).totalDegree ≤ Q.totalDegree - 1 := by
  classical
  have hpow (i : ι) (e : ℕ) :
      ((MvPolynomial.X i + MvPolynomial.C (w i)) ^ e - MvPolynomial.X i ^ e).totalDegree ≤
        e - 1 := by
    induction e with
    | zero => simp
    | succ k ihk =>
      have hstep : (MvPolynomial.X i + MvPolynomial.C (w i)) ^ (k + 1) -
          MvPolynomial.X i ^ (k + 1) =
          ((MvPolynomial.X i + MvPolynomial.C (w i)) ^ k - MvPolynomial.X i ^ k) *
            (MvPolynomial.X i + MvPolynomial.C (w i)) +
          MvPolynomial.X i ^ k * MvPolynomial.C (w i) := by
        rw [pow_succ, pow_succ]
        ring
      rw [hstep]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by total_degree))
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · have hlin : (MvPolynomial.X i + MvPolynomial.C (w i) : MvPolynomial ι F).totalDegree ≤ 1 :=
          by total_degree
        exact (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add ihk hlin).trans (by omega))
  have hmon (s : ι →₀ ℕ) :
      (MvPolynomial.shift w (MvPolynomial.monomial s (1 : F)) -
          MvPolynomial.monomial s 1).totalDegree ≤ (s.sum fun _ e => e) - 1 := by
    induction s using Finsupp.induction with
    | zero => simp
    | single_add i e s _ he ih =>
      have hsum_eq : (Finsupp.single i e + s).sum (fun _ k => k) = e + s.sum (fun _ k => k) := by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl]
      rw [hsum_eq, show MvPolynomial.monomial (Finsupp.single i e + s) (1 : F) =
          MvPolynomial.X i ^ e * MvPolynomial.monomial s 1 by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul],
        map_mul, map_pow, MvPolynomial.shift_X]
      set A : MvPolynomial ι F := (MvPolynomial.X i + MvPolynomial.C (w i)) ^ e
      set B : MvPolynomial ι F := MvPolynomial.X i ^ e
      set C₁ : MvPolynomial ι F := MvPolynomial.shift w (MvPolynomial.monomial s (1 : F))
      set D₁ : MvPolynomial ι F := MvPolynomial.monomial s (1 : F)
      rw [show A * C₁ - B * D₁ = (A - B) * C₁ + B * (C₁ - D₁) by ring]
      have hC₁ : C₁.totalDegree ≤ s.sum fun _ k => k :=
        (MvPolynomial.totalDegree_shift_le w _).trans (MvPolynomial.totalDegree_monomial_le s 1)
      have hB : B.totalDegree ≤ e := by
        dsimp only [B]
        total_degree
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_mul _ _).trans
          ((Nat.add_le_add (hpow i e) hC₁).trans (by omega))
      · rcases eq_or_ne s 0 with rfl | hs0
        · simp [C₁, D₁]
        · obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hs0
          have hspos : 1 ≤ s.sum fun _ k => k :=
            (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)).trans_le
              (Finset.single_le_sum (f := fun j => s j) (fun _ _ => Nat.zero_le _) hj)
          exact (MvPolynomial.totalDegree_mul _ _).trans
            ((Nat.add_le_add hB ih).trans (by omega))
  conv_lhs => rw [Q.as_sum, map_sum, ← Finset.sum_sub_distrib]
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs => ?_
  rw [← mul_one (Q.coeff s), ← MvPolynomial.C_mul_monomial, map_mul, MvPolynomial.shift,
    MvPolynomial.aeval_C, show algebraMap F (MvPolynomial ι F) (Q.coeff s) =
      MvPolynomial.C (Q.coeff s) from rfl, ← mul_sub]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (hmon s).trans (Nat.sub_le_sub_right (MvPolynomial.le_totalDegree hs) 1)

private theorem eval_degree_le_one_eq_affine {ι F : Type*} [Fintype ι] [CommRing F]
    {Q : MvPolynomial ι F} (hQ : Q.totalDegree ≤ 1) :
    ∃ (c₀ : F) (α : ι → F), ∀ x : ι → F, MvPolynomial.eval x Q = c₀ + ∑ i : ι, α i * x i := by
  classical
  refine ⟨Q.coeff 0, fun i => Q.coeff (Finsupp.single i 1), fun x => ?_⟩
  conv_lhs => rw [Q.as_sum, map_sum]
  have hsub : Q.support ⊆ insert 0 (univ.image fun i : ι => Finsupp.single i 1) := by
    intro s hs
    have hsum : (s.sum fun _ e => e) ≤ 1 := (MvPolynomial.le_totalDegree hs).trans hQ
    rcases eq_or_ne s 0 with rfl | hs0
    · exact mem_insert_self 0 _
    · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hs0
      refine mem_insert_of_mem (mem_image.mpr ⟨i, mem_univ i, ?_⟩)
      ext j
      by_cases hij : j = i
      · subst hij
        have hpos : 1 ≤ s j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        have hle : s j ≤ 1 := (single_le_sum (f := fun k => s k)
          (fun _ _ => Nat.zero_le _) hi).trans hsum
        rw [Finsupp.single_eq_same]
        omega
      · rw [Finsupp.single_eq_of_ne hij]
        by_contra hne
        have h2 : s i + s j ≤ s.sum fun _ e => e := by
          rw [← sum_pair (Ne.symm hij)]
          refine sum_le_sum_of_subset fun k hk => ?_
          rcases mem_insert.1 hk with rfl | hk'
          · exact hi
          · rw [mem_singleton.1 hk']
            exact Finsupp.mem_support_iff.mpr (Ne.symm hne)
        have hi_pos : 1 ≤ s i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        have hj_pos : 1 ≤ s j := Nat.pos_of_ne_zero (Ne.symm hne)
        omega
  rw [sum_subset hsub fun s _ hns => by
        rw [MvPolynomial.notMem_support_iff.mp hns, map_zero, map_zero],
      sum_insert (by
        intro h0
        rcases mem_image.mp h0 with ⟨i, _, hi⟩
        simpa using congrArg (fun f : ι →₀ ℕ => f i) hi)]
  simp only [MvPolynomial.eval_monomial, Finsupp.prod_zero_index, mul_one]
  congr 1
  rw [sum_image fun a _ b _ hab => by
    by_contra hne
    simpa [Finsupp.single_eq_of_ne hne] using congrArg (fun f : ι →₀ ℕ => f a) hab]
  exact sum_congr rfl fun i _ => by simp

private theorem sum_modSumDist_peel_last_complex {G H : Type*} [Fintype G] [Fintype H]
    [AddCommMonoid G] [AddCommMonoid H] (e : G ≃+ H) :
    ∀ {k : ℕ} (X : Fin (k + 1) → PMF G) (f : H → ℂ),
      ∑ x : G, ((modSumDist X x).toReal : ℂ) * f (e x) =
        ∑ y : H, ((modBindAdd (modSumDist fun j : Fin k => (X j.castSucc).map e)
          ((X (Fin.last k)).map e) y).toReal : ℂ) * f y
  | 0, X, f => by
    rw [modSumDist_succ, modSumDist_zero, modSumDist_zero, sum_modBindAdd_mul_complex,
      sum_modBindAdd_mul_complex]
    simp_rw [sum_pure_mul_complex, add_zero, zero_add, sum_map_mul_complex]
    rfl
  | k + 1, X, f => by
    conv_lhs => rw [modSumDist_succ, sum_modBindAdd_mul_complex]
    conv_rhs =>
      rw [sum_modBindAdd_mul_complex, modSumDist_succ, sum_modBindAdd_mul_complex,
        sum_map_mul_complex]
    refine sum_congr rfl fun x _ => congrArg _ ?_
    have ih := sum_modSumDist_peel_last_complex e (fun j : Fin (k + 1) => X j.succ)
      (fun y => f (e x + y))
    simp_rw [e.map_add]
    rw [ih, sum_modBindAdd_mul_complex]
    exact sum_congr rfl fun u _ => congrArg _ (sum_congr rfl fun v _ => by
      rw [add_assoc, Fin.succ_last])

/-- All-finite-field sum-of-`d`-small-bias PRG fooling degree-`≤ d` polynomials, extending
[Viola2009, §1.1, Theorem 2] from `𝔽₂` to arbitrary finite fields. -/
theorem viola_sum_fools_mvPolynomial_addChar {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] {d : ℕ} (hd : 1 ≤ d) (X : Fin d → PMF (ι → F)) {ε : ℝ} (hε : 0 ≤ ε)
    (hX : ∀ j : Fin d, IsFieldSmallBias F ε (X j))
    {P : MvPolynomial ι F} (hP : P.totalDegree ≤ d) (ψ : AddChar F ℂ) :
    ‖(∑ x : ι → F, ((modSumDist X x).toReal : ℂ) * ψ (MvPolynomial.eval x P)) -
        (Fintype.card (ι → F) : ℂ)⁻¹ * ∑ u : ι → F, ψ (MvPolynomial.eval u P)‖ ≤
      16 * ε ^ ((1 / 2 : ℝ) ^ (d - 1)) := by
  classical
  by_cases hε1 : 1 < ε
  · have h1 : ‖∑ x : ι → F, ((modSumDist X x).toReal : ℂ) * ψ (MvPolynomial.eval x P)‖ ≤ 1 :=
      (norm_sum_le _ _).trans_eq (by
        simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ENNReal.toReal_nonneg, AddChar.norm_apply, mul_one]
        exact sum_toReal _)
    have h2 : ‖(Fintype.card (ι → F) : ℂ)⁻¹ * ∑ u : ι → F, ψ (MvPolynomial.eval u P)‖ ≤ 1 := by
      have hcard_pos : (0 : ℝ) < Fintype.card (ι → F) := Nat.cast_pos.mpr Fintype.card_pos
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq (by
        simp [AddChar.norm_apply])) (by positivity)).trans_eq (inv_mul_cancel₀ hcard_pos.ne')
    have hrpow : (1 : ℝ) ≤ ε ^ ((1 / 2 : ℝ) ^ (d - 1)) :=
      Real.one_le_rpow hε1.le (by positivity)
    linarith [norm_sub_le
      (∑ x : ι → F, ((modSumDist X x).toReal : ℂ) * ψ (MvPolynomial.eval x P))
      ((Fintype.card (ι → F) : ℂ)⁻¹ * ∑ u : ι → F, ψ (MvPolynomial.eval u P))]
  push Not at hε1
  let p := ringChar F
  have : CharP F p := ringChar.charP F
  have hp_ne : p ≠ 0 := CharP.ringChar_ne_zero_of_finite F
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero F p).resolve_right hp_ne⟩
  have : NeZero p := ⟨hp_ne⟩
  let : Algebra (ZMod p) F := ZMod.algebra F p
  let s := Module.finrank (ZMod p) F
  let eF : F ≃ₗ[ZMod p] (Fin s → ZMod p) := (Module.finBasis (ZMod p) F).equivFun
  let eProd : (ι → F) ≃+ (ι × Fin s → ZMod p) :=
    { toFun := fun x ij => eF (x ij.fst) ij.snd
      invFun := fun y i => eF.symm fun j => y (i, j)
      left_inv := fun x => funext fun i => eF.symm_apply_apply (x i)
      right_inv := fun y => funext fun ⟨i, j⟩ => congrFun (eF.apply_symm_apply _) j
      map_add' := fun _ _ => funext fun ⟨_, _⟩ => by simp }
  obtain ⟨ψ₀, hψ₀⟩ := exists_addChar_ne_one F
  have hsmall_map (D : PMF (ι → F)) (hD : IsFieldSmallBias F ε D) :
      IsModSmallBias p ε (D.map eProd) := by
    intro β hβ
    have hchar_i (i : ι) : ∃ a : F,
        ∀ u : F, ZMod.stdAddChar (∑ j : Fin s, β (i, j) * eF u j) = ψ₀ (a * u) := by
      let χi : AddChar F ℂ :=
        { toFun := fun u => ZMod.stdAddChar (∑ j : Fin s, β (i, j) * eF u j)
          map_zero_eq_one' := by simp
          map_add_eq_mul' := fun _ _ => by
            rw [← AddChar.map_add_eq_mul]
            exact congrArg _ (by
              rw [← sum_add_distrib]
              exact sum_congr rfl fun _ _ => by simp [mul_add]) }
      obtain ⟨a, ha⟩ := exists_addChar_eq_mulShift hψ₀ χi
      exact ⟨a, fun u => congrArg (fun f : AddChar F ℂ => f u) ha⟩
    choose α hα_eq using hchar_i
    have hα_ne : α ≠ 0 := by
      obtain ⟨⟨i₀, j₀⟩, hij⟩ := Function.ne_iff.mp hβ
      intro h0
      have hval := hα_eq i₀ (eF.symm (Pi.single j₀ 1))
      rw [congrFun h0 i₀, Pi.zero_apply, zero_mul, AddChar.map_zero_eq_one] at hval
      simp only [eF.apply_symm_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
        sum_ite_eq', mem_univ, ↓reduceIte] at hval
      exact hij (ZMod.injective_stdAddChar (by simpa using hval))
    rw [sum_map_mul_complex]
    have hchi (x : ι → F) : zmodPiChar β (eProd x) = ψ₀ (∑ i : ι, α i * x i) := by
      simp only [zmodPiChar_apply, eProd, AddEquiv.coe_mk, Equiv.coe_fn_mk, Fintype.sum_prod_type]
      rw [AddChar.map_sum_eq_prod, AddChar.map_sum_eq_prod]
      exact prod_congr rfl fun i _ => hα_eq i (x i)
    simp_rw [hchi]
    exact hD ψ₀ hψ₀ α hα_ne
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  let ℱ : Fin (k + 1) → Set ((ι × Fin s → ZMod p) → ℂ) := fun t =>
    {F_fn | ∃ Q : MvPolynomial ι F, Q.totalDegree ≤ t.val + 1 ∧
      ∀ y, F_fn y = ψ (MvPolynomial.eval (eProd.symm y) Q)}
  have hY : ∀ F_fn ∈ ℱ 0, FoolsPhase ((X (Fin.last k)).map eProd) (16 * ε) F_fn := by
    rintro F_fn ⟨Q, hQdeg, hQ⟩
    obtain ⟨c₀, α, haff⟩ := eval_degree_le_one_eq_affine hQdeg
    rw [FoolsPhase, sum_map_mul_complex]
    have hfun (x : ι → F) : F_fn (eProd x) = ψ c₀ * ψ (∑ i : ι, α i * x i) := by
      rw [hQ (eProd x), eProd.symm_apply_apply, haff x, AddChar.map_add_eq_mul]
    rw [← Fintype.sum_equiv eProd.toEquiv (fun x => F_fn (eProd x)) F_fn (fun _ => rfl),
      (Fintype.card_congr eProd.toEquiv).symm]
    simp_rw [hfun, ← Finset.mul_sum]
    by_cases htriv : ψ = 1 ∨ α = 0
    · have h1 (x : ι → F) : ψ (∑ i : ι, α i * x i) = 1 := by
        rcases htriv with rfl | rfl
        · rfl
        · simp
      simp_rw [h1, mul_one]
      rw [← Finset.sum_mul, sum_toReal_complex, one_mul, sum_const, card_univ, nsmul_eq_mul,
        mul_one, mul_comm (ψ c₀), ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul, sub_self, norm_zero]
      linarith
    · push Not at htriv
      rw [sum_addChar_dotProduct_eq_zero htriv.1 htriv.2, mul_zero, mul_zero, sub_zero,
        show ∑ x : ι → F, ((X (Fin.last k) x).toReal : ℂ) * (ψ c₀ * ψ (∑ i, α i * x i)) =
          ψ c₀ * ∑ x, ((X (Fin.last k) x).toReal : ℂ) * ψ (∑ i, α i * x i) by
          rw [Finset.mul_sum]
          exact sum_congr rfl fun _ _ => by ring,
        norm_mul, AddChar.norm_apply, one_mul]
      exact (hX (Fin.last k) ψ htriv.1 α htriv.2).trans (by linarith)
  have hmain := viola_iter_foolsPhase k ℱ
    (fun _ _ ⟨_, _, hQ⟩ y => by rw [hQ y]; exact AddChar.norm_apply ψ _)
    (fun _ _ ⟨Q, hQdeg, hQ⟩ z => ⟨MvPolynomial.shift (eProd.symm z) Q,
      (MvPolynomial.totalDegree_shift_le _ Q).trans hQdeg, fun y => by
        dsimp only
        rw [hQ (z + y), eProd.symm.map_add, add_comm (eProd.symm z), MvPolynomial.eval_shift]
        rfl⟩)
    (fun t _ ⟨Q, hQdeg, hQ⟩ z => ⟨MvPolynomial.shift (eProd.symm z) Q - Q,
      (totalDegree_shift_sub_le _ Q).trans (by dsimp at hQdeg ⊢; omega), fun y => by
        dsimp only
        rw [hQ (y + z), hQ y, Complex.star_def, ← AddChar.map_neg_eq_conj,
          ← AddChar.map_add_eq_mul, eProd.symm.map_add, map_sub, MvPolynomial.eval_shift,
          sub_eq_add_neg]
        rfl⟩)
    ((X (Fin.last k)).map eProd) (fun j : Fin k => (X j.castSucc).map eProd) hε hε1 hY
    (fun j => hsmall_map (X j.castSucc) (hX j.castSucc))
    (fun y => ψ (MvPolynomial.eval (eProd.symm y) P)) ⟨P, by simpa using hP, fun _ => rfl⟩
  rw [FoolsPhase] at hmain
  have hpeel := sum_modSumDist_peel_last_complex eProd X
    (fun y => ψ (MvPolynomial.eval (eProd.symm y) P))
  simp_rw [eProd.symm_apply_apply] at hpeel
  rw [← hpeel, (Fintype.card_congr eProd.toEquiv).symm,
    Fintype.sum_equiv eProd.symm.toEquiv (fun y => ψ (MvPolynomial.eval (eProd.symm y) P))
      (fun u => ψ (MvPolynomial.eval u P)) (fun _ => rfl)]
    at hmain
  simpa only [Nat.add_sub_cancel] using hmain

/-- Prime `ZMod p` corollary giving both `(1 / 2) ^ (d - 1)` and `(1 / 2) ^ d` exponents. -/
theorem viola_sum_fools_zmod_mvPolynomial (p : ℕ) [Fact p.Prime] {n d : ℕ} (hd : 1 ≤ d)
    (X : Fin d → PMF (Fin n → ZMod p)) {ε : ℝ} (hε : 0 ≤ ε)
    (hX : ∀ j : Fin d, IsModSmallBias p ε (X j))
    {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ d) :
    FoolsPhase (modSumDist X) (16 * ε ^ ((1 / 2 : ℝ) ^ (d - 1)))
      (fun x => ZMod.stdAddChar (MvPolynomial.eval x P)) ∧
    (ε ≤ 1 → FoolsPhase (modSumDist X) (16 * ε ^ ((1 / 2 : ℝ) ^ d))
      (fun x => ZMod.stdAddChar (MvPolynomial.eval x P))) := by
  have h1 : FoolsPhase (modSumDist X) (16 * ε ^ ((1 / 2 : ℝ) ^ (d - 1)))
      (fun x => ZMod.stdAddChar (MvPolynomial.eval x P)) :=
    viola_sum_fools_mvPolynomial_addChar hd X hε
      (fun j => (isFieldSmallBias_iff_isModSmallBias p ε (X j)).mpr (hX j)) hP ZMod.stdAddChar
  refine ⟨h1, fun hε1 => h1.mono (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  exact Real.rpow_le_rpow_of_exponent_ge' hε hε1 (by positivity)
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le d 1))

/-- Residue indicator (`16 * (1 - 1 / |F|)`) and Plancherel TV (`8 * √(|F| - 1)`) bounds. -/
theorem viola_sum_dist_eval_le {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [DecidableEq F] {d : ℕ} (hd : 1 ≤ d)
    (X : Fin d → PMF (ι → F)) {ε : ℝ} (hε : 0 ≤ ε) (hX : ∀ j, IsFieldSmallBias F ε (X j))
    {P : MvPolynomial ι F} (hP : P.totalDegree ≤ d) :
    (∀ a : F,
      |(∑ x : ι → F, (modSumDist X x).toReal * (if MvPolynomial.eval x P = a then 1 else 0)) -
        (Fintype.card (ι → F) : ℝ)⁻¹ *
          ∑ u : ι → F, (if MvPolynomial.eval u P = a then (1 : ℝ) else 0)| ≤
        16 * (1 - 1 / (Fintype.card F : ℝ)) * ε ^ ((1 / 2 : ℝ) ^ (d - 1))) ∧
    dist ((modSumDist X).map fun x => MvPolynomial.eval x P)
      ((PMF.uniformOfFintype (ι → F)).map fun u => MvPolynomial.eval u P) ≤
      8 * Real.sqrt ((Fintype.card F - 1 : ℕ) : ℝ) * ε ^ ((1 / 2 : ℝ) ^ (d - 1)) := by
  classical
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set E : ℝ := 16 * ε ^ ((1 / 2 : ℝ) ^ (d - 1))
  let p₁ : PMF F := (modSumDist X).map fun x => MvPolynomial.eval x P
  let p₂ : PMF F := (PMF.uniformOfFintype (ι → F)).map fun u => MvPolynomial.eval u P
  let f : F → ℂ := fun a => (((p₁ a).toReal - (p₂ a).toReal : ℝ) : ℂ)
  have hf_zero : fourierCoeff f 0 = 0 := by
    rw [fourierCoeff_zero_char, Fintype.expect_eq_sum_div_card]
    simp only [f, Complex.ofReal_sub, sum_sub_distrib, sum_toReal_complex, sub_self, zero_div]
  have hf_bound (χ : AddChar F ℂ) : ‖fourierCoeff f χ‖ ≤ (q : ℝ)⁻¹ * E := by
    rw [fourierCoeff_eq_inv_mul_sum, norm_mul, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsum : ∑ a : F, f a * conj (χ a) =
        (∑ x : ι → F, ((modSumDist X x).toReal : ℂ) * (-χ) (MvPolynomial.eval x P)) -
          (Fintype.card (ι → F) : ℂ)⁻¹ * ∑ u : ι → F, (-χ) (MvPolynomial.eval u P) := by
      simp only [f, Complex.ofReal_sub, sub_mul, sum_sub_distrib, ← AddChar.map_neg_eq_conj]
      change (∑ a : F, ((p₁ a).toReal : ℂ) * (-χ) a) - ∑ a : F, ((p₂ a).toReal : ℂ) * (-χ) a = _
      rw [sum_map_mul_complex, sum_map_mul_complex, sum_uniformOfFintype_mul_complex]
    rw [hsum]
    exact viola_sum_fools_mvPolynomial_addChar hd X hε hX hP (-χ)
  have hcard_erase : #(univ.erase (0 : AddChar F ℂ)) = q - 1 := by
    rw [card_erase_of_mem (mem_univ 0), card_univ, AddChar.card_eq]
  have hcard_erase_R : (#(univ.erase (0 : AddChar F ℂ)) : ℝ) = (q : ℝ) - 1 := by
    rw [hcard_erase, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  constructor
  · intro a
    have hp₁ : (p₁ a).toReal =
        ∑ x : ι → F, (modSumDist X x).toReal * (if MvPolynomial.eval x P = a then 1 else 0) := by
      simpa only [p₁, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte] using
        sum_map_mul (modSumDist X) (fun x => MvPolynomial.eval x P)
          (fun y => if y = a then 1 else 0)
    have hp₂ : (p₂ a).toReal = (Fintype.card (ι → F) : ℝ)⁻¹ *
        ∑ u : ι → F, (if MvPolynomial.eval u P = a then (1 : ℝ) else 0) := by
      have h := sum_map_mul (PMF.uniformOfFintype (ι → F))
        (fun u => MvPolynomial.eval u P) (fun y => if y = a then (1 : ℝ) else 0)
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte] at h
      have hp₂_def : p₂ a =
          ((PMF.uniformOfFintype (ι → F)).map fun u => MvPolynomial.eval u P) a := rfl
      rw [hp₂_def, h]
      simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by split_ifs <;> simp
    rw [← hp₁, ← hp₂, ← Real.norm_eq_abs, ← Complex.norm_real]
    change ‖f a‖ ≤ _
    rw [← sum_fourierCoeff_mul_char f a, ← Finset.add_sum_erase univ _ (mem_univ 0), hf_zero,
      zero_mul, zero_add]
    calc ‖∑ χ ∈ univ.erase (0 : AddChar F ℂ), fourierCoeff f χ * χ a‖
        ≤ ∑ χ ∈ univ.erase (0 : AddChar F ℂ), ((q : ℝ)⁻¹ * E) :=
          (norm_sum_le _ _).trans (sum_le_sum fun χ _ => by
            rw [norm_mul, AddChar.norm_apply, mul_one]
            exact hf_bound χ)
      _ = ((q : ℝ) - 1) * ((q : ℝ)⁻¹ * E) := by rw [sum_const, nsmul_eq_mul, hcard_erase_R]
      _ = 16 * (1 - 1 / (q : ℝ)) * ε ^ ((1 / 2 : ℝ) ^ (d - 1)) := by
          dsimp only [E]
          field_simp [hq_pos.ne']
  · rw [dist_eq]
    have hparseval : (q : ℝ)⁻¹ * ∑ a : F, ((p₁ a).toReal - (p₂ a).toReal) ^ 2 ≤
        ((q - 1 : ℕ) : ℝ) * ((q : ℝ)⁻¹ * E) ^ 2 := by
      have hp := sum_norm_sq_fourierCoeff f
      rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul,
        ← Finset.add_sum_erase univ _ (mem_univ 0), hf_zero, norm_zero, zero_pow two_ne_zero,
        zero_add] at hp
      have hnorm_f (a : F) : ‖f a‖ ^ 2 = ((p₁ a).toReal - (p₂ a).toReal) ^ 2 := by
        simp only [f, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp_rw [hnorm_f] at hp
      rw [← hp]
      calc ∑ χ ∈ univ.erase (0 : AddChar F ℂ), ‖fourierCoeff f χ‖ ^ 2
          ≤ ∑ _χ ∈ univ.erase (0 : AddChar F ℂ), ((q : ℝ)⁻¹ * E) ^ 2 :=
            sum_le_sum fun χ _ => pow_le_pow_left₀ (norm_nonneg _) (hf_bound χ) 2
        _ = ((q - 1 : ℕ) : ℝ) * ((q : ℝ)⁻¹ * E) ^ 2 := by
            rw [sum_const, nsmul_eq_mul, hcard_erase]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset F)
      (fun _ => (1 : ℝ)) (fun a => |(p₁ a).toReal - (p₂ a).toReal|)
    simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, sq_abs] at hcs
    have hsq_le : (∑ a : F, |(p₁ a).toReal - (p₂ a).toReal|) ^ 2 ≤
        ((q - 1 : ℕ) : ℝ) * E ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hparseval (sq_nonneg (q : ℝ))
      have hL : (q : ℝ) ^ 2 * ((q : ℝ)⁻¹ * ∑ a : F, ((p₁ a).toReal - (p₂ a).toReal) ^ 2) =
          (q : ℝ) * ∑ a : F, ((p₁ a).toReal - (p₂ a).toReal) ^ 2 := by field_simp [hq_pos.ne']
      have hR : (q : ℝ) ^ 2 * (((q - 1 : ℕ) : ℝ) * ((q : ℝ)⁻¹ * E) ^ 2) =
          ((q - 1 : ℕ) : ℝ) * E ^ 2 := by field_simp [hq_pos.ne']
      linarith
    have hsum_le := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (sum_nonneg fun _ _ => abs_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq (show 0 ≤ E by positivity)] at hsum_le
    dsimp only [E] at hsum_le
    linarith

/-! ### Section 3: Quadratic Cone Witness and `(d - 1)`-Summand Impossibility -/

open scoped Classical in
/-- Uniform law on the quadratic cone `{∑ i, x_i * y_i = 0} ⊆ F ^ (2 * m)`. -/
@[expose] noncomputable def innerProdZeroPMF (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    PMF (Fin m ⊕ Fin m → F) :=
  PMF.uniformOfFinset
    (univ.filter fun z : Fin m ⊕ Fin m → F => ∑ i : Fin m, z (.inl i) * z (.inr i) = 0)
    ⟨0, by simp⟩

private theorem sum_addChar_innerProd {F : Type*} [Field F] [Fintype F] (m : ℕ)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    ∑ x : Fin m → F, ∑ y : Fin m → F, ψ (∑ i : Fin m, x i * y i) =
      (Fintype.card F : ℂ) ^ m := by
  classical
  have hinner (x : Fin m → F) :
      ∑ y : Fin m → F, ψ (∑ i : Fin m, x i * y i) =
        if x = 0 then (Fintype.card F : ℂ) ^ m else 0 := by
    by_cases hx : x = 0
    · subst hx
      simp
    · simp only [hx, ↓reduceIte]
      exact sum_addChar_dotProduct_eq_zero hψ hx
  simp_rw [hinner]
  simp

/-- Exponentially small bias `(q - 1) / (q ^ m + q - 1)` vs `1 - q ^ (-m)` quadratic failure. -/
theorem isFieldSmallBias_and_quad_fail_innerProdZero (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    let q := (Fintype.card F : ℝ)
    let Q : MvPolynomial (Fin m ⊕ Fin m) F :=
      ∑ i : Fin m, MvPolynomial.X (.inl i) * MvPolynomial.X (.inr i)
    IsFieldSmallBias F ((q - 1) / (q ^ m + q - 1)) (innerProdZeroPMF F m) ∧ Q.totalDegree ≤ 2 ∧
    (∀ ψ : AddChar F ℂ, ψ ≠ 1 →
      ‖(∑ x, ((innerProdZeroPMF F m x).toReal : ℂ) * ψ (MvPolynomial.eval x Q)) -
        (Fintype.card (Fin m ⊕ Fin m → F) : ℂ)⁻¹ * ∑ u, ψ (MvPolynomial.eval u Q)‖ =
        1 - 1 / q ^ m) := by
  classical
  dsimp only
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨fun _ _ α hα => False.elim (hα (Subsingleton.elim _ _)), by simp, fun ψ _ => ?_⟩
    have h1 : ∀ z : Fin 0 ⊕ Fin 0 → F,
        ψ (MvPolynomial.eval z
          (∑ i : Fin 0, MvPolynomial.X (.inl i) * MvPolynomial.X (.inr i))) = 1 :=
      fun _ => by simp
    simp only [h1, mul_one, sum_toReal_complex, sum_const, card_univ, nsmul_eq_mul,
      Fintype.card_unique, Nat.cast_one, inv_one, sub_self, norm_zero, pow_zero, div_one]
  set qN := Fintype.card F
  have hq2 : 2 ≤ qN := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (qN : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ge1 : (1 : ℝ) ≤ (qN : ℝ) := by exact_mod_cast (by omega : 1 ≤ qN)
  have hq_neC : (qN : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let S : Finset (Fin m ⊕ Fin m → F) :=
    univ.filter fun z : Fin m ⊕ Fin m → F => ∑ i : Fin m, z (.inl i) * z (.inr i) = 0
  let eSum : (Fin m ⊕ Fin m → F) ≃ (Fin m → F) × (Fin m → F) :=
    Equiv.sumArrowEquivProdArrow (Fin m) (Fin m) F
  obtain ⟨ψ₀, hψ₀⟩ := exists_addChar_ne_one F
  have hcard_S_R : (#S : ℝ) = (qN : ℝ) ^ (m - 1) * ((qN : ℝ) ^ m + (qN : ℝ) - 1) := by
    apply Complex.ofReal_injective
    have hC : (#S : ℂ) = (qN : ℂ) ^ (m - 1) * ((qN : ℂ) ^ m + (qN : ℂ) - 1) := by
      have hfilt : (#S : ℂ) = ∑ z : Fin m ⊕ Fin m → F,
          if ∑ i : Fin m, z (.inl i) * z (.inr i) = 0 then (1 : ℂ) else 0 := by simp [S]
      rw [hfilt]
      simp_rw [ite_eq_zero_eq_inv_card_mul_sum_addChar hψ₀, ← Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (mem_univ (0 : F))]
      have h0 : ∑ z : Fin m ⊕ Fin m → F, ψ₀ (0 * ∑ i : Fin m, z (.inl i) * z (.inr i)) =
          (qN : ℂ) ^ (2 * m) := by simp [two_mul, pow_add, qN]
      have hne (c : F) (hc : c ∈ univ.erase (0 : F)) :
          ∑ z : Fin m ⊕ Fin m → F, ψ₀ (c * ∑ i : Fin m, z (.inl i) * z (.inr i)) =
            (qN : ℂ) ^ m := by
        rw [Fintype.sum_equiv eSum (fun z => ψ₀ (c * ∑ i : Fin m, z (.inl i) * z (.inr i)))
            (fun xy => ψ₀.mulShift c (∑ i : Fin m, xy.1 i * xy.2 i))
            (fun _ => rfl), Fintype.sum_prod_type]
        exact sum_addChar_innerProd m ((AddChar.IsPrimitive.of_ne_one hψ₀) (mem_erase.1 hc).1)
      rw [h0, sum_congr rfl hne, sum_const, card_erase_of_mem (mem_univ (0 : F)), card_univ,
        nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ qN), Nat.cast_one,
        show (qN : ℂ) ^ (2 * m) = (qN : ℂ) ^ m * (qN : ℂ) ^ m by rw [two_mul, pow_add],
        show (qN : ℂ) ^ m = (qN : ℂ) * (qN : ℂ) ^ (m - 1) by
          rw [← pow_succ', Nat.sub_add_cancel hm]]
      field_simp [hq_neC]
      ring
    simpa using hC
  have hden_pos : (0 : ℝ) < (qN : ℝ) ^ m + (qN : ℝ) - 1 := by linarith [one_le_pow₀ hq_ge1 (n := m)]
  have hpmf_apply (z : Fin m ⊕ Fin m → F) :
      ((innerProdZeroPMF F m z).toReal : ℂ) = if z ∈ S then (#S : ℂ)⁻¹ else 0 := by
    have h : innerProdZeroPMF F m z = if z ∈ S then (#S : ENNReal)⁻¹ else 0 := by
      unfold innerProdZeroPMF
      convert PMF.uniformOfFinset_apply S ⟨0, by simp [S]⟩ z using 2
    rw [h]
    split_ifs <;> simp
  let Q : MvPolynomial (Fin m ⊕ Fin m) F :=
    ∑ i : Fin m, MvPolynomial.X (.inl i) * MvPolynomial.X (.inr i)
  refine ⟨?_, by total_degree, ?_⟩
  · intro ψ hψ α hα
    simp_rw [hpmf_apply, ite_mul, zero_mul, sum_ite_mem, univ_inter, ← Finset.mul_sum,
      norm_mul, norm_inv, Complex.norm_natCast]
    have hsum_S : ∑ z ∈ S, ψ (∑ i : Fin m ⊕ Fin m, α i * z i) =
        (qN : ℂ)⁻¹ * (qN : ℂ) ^ m * ∑ c ∈ univ.erase (0 : F),
          ψ (-(c⁻¹ * ∑ i : Fin m, α (.inl i) * α (.inr i))) := by
      rw [show ∑ z ∈ S, ψ (∑ i, α i * z i) = ∑ z : Fin m ⊕ Fin m → F,
          (if ∑ i : Fin m, z (.inl i) * z (.inr i) = 0 then (1 : ℂ) else 0) *
            ψ (∑ i, α i * z i) by simp [S, sum_filter]]
      simp_rw [ite_eq_zero_eq_inv_card_mul_sum_addChar hψ, mul_assoc, ← Finset.mul_sum,
        Finset.sum_mul, ← AddChar.map_add_eq_mul]
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (mem_univ (0 : F)),
        show ∑ z : Fin m ⊕ Fin m → F, ψ (0 * _ + ∑ i, α i * z i) = 0 by
          simp only [zero_mul, zero_add]
          exact sum_addChar_dotProduct_eq_zero hψ hα, zero_add]
      have hc_term (c : F) (hc : c ∈ univ.erase (0 : F)) :
          ∑ z : Fin m ⊕ Fin m → F, ψ (c * (∑ i, z (.inl i) * z (.inr i)) + ∑ i, α i * z i) =
            (qN : ℂ) ^ m * ψ (-(c⁻¹ * ∑ i : Fin m, α (.inl i) * α (.inr i))) := by
        have hc0 : c ≠ 0 := (mem_erase.1 hc).1
        rw [Fintype.sum_equiv eSum _ (fun xy => ψ (c * (∑ i, xy.1 i * xy.2 i) +
            ((∑ i, α (.inl i) * xy.1 i) + ∑ i, α (.inr i) * xy.2 i)))
            (fun z => by rw [Fintype.sum_sum_type]; rfl), Fintype.sum_prod_type]
        have hcomp (x y : Fin m → F) :
            c * (∑ i, x i * y i) + ((∑ i, α (.inl i) * x i) + ∑ i, α (.inr i) * y i) =
              -(c⁻¹ * ∑ i, α (.inl i) * α (.inr i)) +
                c * ∑ i, (x i + c⁻¹ * α (.inr i)) * (y i + c⁻¹ * α (.inl i)) := by
          simp only [Finset.mul_sum, ← sum_add_distrib, ← sum_neg_distrib]
          exact sum_congr rfl fun i _ => by field_simp [hc0]; ring
        simp_rw [hcomp, AddChar.map_add_eq_mul, ← Finset.mul_sum]
        have hshift :
            (∑ x : Fin m → F, ∑ y : Fin m → F,
              ψ (c * ∑ i, (x i + c⁻¹ * α (.inr i)) * (y i + c⁻¹ * α (.inl i)))) =
              ∑ x' : Fin m → F, ∑ y' : Fin m → F, ψ.mulShift c (∑ i, x' i * y' i) := by
          refine Fintype.sum_equiv (Equiv.addRight fun i => c⁻¹ * α (.inr i)) _ _ fun x => ?_
          refine Fintype.sum_equiv (Equiv.addRight fun i => c⁻¹ * α (.inl i)) _ _ fun y => ?_
          simp only [Equiv.coe_addRight, Pi.add_apply, AddChar.mulShift_apply, mul_comm]
        rw [hshift, sum_addChar_innerProd m ((AddChar.IsPrimitive.of_ne_one hψ) hc0), mul_comm]
      rw [sum_congr rfl hc_term, ← Finset.mul_sum]
    rw [hsum_S, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, Complex.norm_natCast]
    have htail : ‖∑ c ∈ univ.erase (0 : F), ψ (-(c⁻¹ * ∑ i, α (.inl i) * α (.inr i)))‖ ≤
        (qN : ℝ) - 1 :=
      (norm_sum_le _ _).trans_eq (by
        simp_rw [AddChar.norm_apply]
        rw [sum_const, card_erase_of_mem (mem_univ 0), card_univ, nsmul_eq_mul, mul_one,
          Nat.cast_sub (by omega : 1 ≤ qN), Nat.cast_one])
    calc (#S : ℝ)⁻¹ * ((qN : ℝ)⁻¹ * (qN : ℝ) ^ m * _)
        ≤ (#S : ℝ)⁻¹ * ((qN : ℝ)⁻¹ * (qN : ℝ) ^ m * ((qN : ℝ) - 1)) := by gcongr
      _ = ((qN : ℝ) - 1) / ((qN : ℝ) ^ m + (qN : ℝ) - 1) := by
          rw [hcard_S_R, show (qN : ℝ) ^ m = (qN : ℝ) * (qN : ℝ) ^ (m - 1) by
            rw [← pow_succ', Nat.sub_add_cancel hm]]
          field_simp [hq_pos.ne', hden_pos.ne', (pow_pos hq_pos (m - 1)).ne']
  · intro ψ hψ
    have hleft : ∑ x, ((innerProdZeroPMF F m x).toReal : ℂ) * ψ (MvPolynomial.eval x Q) = 1 := by
      have hterm (x : Fin m ⊕ Fin m → F) :
          ((innerProdZeroPMF F m x).toReal : ℂ) * ψ (MvPolynomial.eval x Q) =
            ((innerProdZeroPMF F m x).toReal : ℂ) := by
        rw [hpmf_apply x]
        by_cases hx : x ∈ S
        · simp only [hx, ↓reduceIte, Q, map_sum, map_mul, MvPolynomial.eval_X,
            (mem_filter.1 hx).2, AddChar.map_zero_eq_one, mul_one]
        · simp [hx]
      simp_rw [hterm]
      exact sum_toReal_complex (innerProdZeroPMF F m)
    have hright : (Fintype.card (Fin m ⊕ Fin m → F) : ℂ)⁻¹ * ∑ u, ψ (MvPolynomial.eval u Q) =
        ((1 / (qN : ℝ) ^ m : ℝ) : ℂ) := by
      rw [Fintype.sum_equiv eSum (fun u => ψ (MvPolynomial.eval u Q))
          (fun xy => ψ (∑ i, xy.1 i * xy.2 i)) (fun u => by simp [Q, eSum]),
        Fintype.sum_prod_type, sum_addChar_innerProd m hψ,
        show Fintype.card (Fin m ⊕ Fin m → F) = qN ^ (2 * m) by simp [qN, two_mul, pow_add]]
      push_cast
      rw [two_mul, pow_add]
      field_simp [hq_neC]
      ring
    rw [hleft, hright, show (1 : ℂ) - ((1 / (qN : ℝ) ^ m : ℝ) : ℂ) =
        ((1 - 1 / (qN : ℝ) ^ m : ℝ) : ℂ) by simp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 (div_le_one_of_le₀ (one_le_pow₀ hq_ge1) (by positivity)))]

/-! #### Private helpers for `(d - 1)`-summand impossibility -/

private theorem card_filter_sum_gt_le_exp {F : Type*} [Field F] [Fintype F]
    {n M : ℕ} {ε : ℝ} (hε : 0 < ε) (h : (Fin n → F) → ℝ)
    (hh_bnd : ∀ x, h x ∈ Set.Icc (-1 : ℝ) 1)
    (hh_mean : ∑ x : Fin n → F, ((PMF.uniformOfFintype (Fin n → F) x).toReal) * h x = 0) :
    (Fintype.card (Fin M → Fin n → F) : ℝ)⁻¹ *
      (#(univ.filter fun s : Fin M → Fin n → F =>
        (M : ℝ) * (ε / 2) < ∑ j : Fin M, h (s j)) : ℝ) ≤
      Real.exp (-(M : ℝ) * ε ^ 2 / 8) := by
  classical
  set t : ℝ := ε / 2
  have h1_mgf : (Fintype.card (Fin n → F) : ℝ)⁻¹ * ∑ x : Fin n → F, Real.exp (t * h x) ≤
      Real.exp (t ^ 2 / 2) := by
    have hstep := sum_mul_exp_sub_mean_le (PMF.uniformOfFintype (Fin n → F)) h
      (fun x _ => hh_bnd x) t
    rw [hh_mean] at hstep
    simp only [sub_zero, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← Finset.mul_sum] at hstep
    exact hstep.trans_eq (congrArg Real.exp (by ring))
  have hM_mgf : (Fintype.card (Fin M → Fin n → F) : ℝ)⁻¹ *
      ∑ s : Fin M → Fin n → F, Real.exp (t * ∑ j : Fin M, h (s j)) ≤
      Real.exp ((M : ℝ) * t ^ 2 / 2) := by
    have hprod : ∑ s : Fin M → Fin n → F, Real.exp (t * ∑ j : Fin M, h (s j)) =
        (∑ x : Fin n → F, Real.exp (t * h x)) ^ M := by
      simp_rw [Finset.mul_sum, Real.exp_sum]
      rw [← Fintype.prod_sum fun (_ : Fin M) (x : Fin n → F) => Real.exp (t * h x)]
      simp
    rw [hprod, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← inv_pow, ← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) h1_mgf M).trans_eq
      (by rw [← Real.exp_natCast_mul]; exact congrArg Real.exp (by ring))
  have hmarkov : Real.exp (t * ((M : ℝ) * (ε / 2))) *
      ((Fintype.card (Fin M → Fin n → F) : ℝ)⁻¹ *
        (#(univ.filter fun s : Fin M → Fin n → F =>
          (M : ℝ) * (ε / 2) < ∑ j : Fin M, h (s j)) : ℝ)) ≤
      Real.exp ((M : ℝ) * t ^ 2 / 2) := by
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans hM_mgf
    calc Real.exp (t * ((M : ℝ) * (ε / 2))) * _
        = ∑ _s ∈ univ.filter (fun s : Fin M → Fin n → F =>
            (M : ℝ) * (ε / 2) < ∑ j : Fin M, h (s j)), Real.exp (t * ((M : ℝ) * (ε / 2))) := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ s ∈ univ.filter (fun s : Fin M → Fin n → F =>
            (M : ℝ) * (ε / 2) < ∑ j : Fin M, h (s j)), Real.exp (t * ∑ j : Fin M, h (s j)) :=
          sum_le_sum fun s hs => Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (mem_filter.mp hs).2.le (by positivity))
      _ ≤ ∑ s : Fin M → Fin n → F, Real.exp (t * ∑ j : Fin M, h (s j)) :=
          sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
  rw [← le_div_iff₀' (Real.exp_pos _), ← Real.exp_sub] at hmarkov
  exact hmarkov.trans_eq (congrArg Real.exp (by dsimp only [t]; ring))

private theorem exists_smallBias_list {F : Type*} [Field F] [Fintype F]
    {n M : ℕ} [NeZero M] {ε : ℝ} (hε : 0 < ε)
    (hbound : 4 * (Fintype.card F : ℝ) ^ n * Real.exp (-(M : ℝ) * ε ^ 2 / 8) < 1) :
    ∃ s : Fin M → Fin n → F,
      IsFieldSmallBias F ε ((PMF.uniformOfFintype (Fin M)).map s) := by
  classical
  obtain ⟨ψ₀, hψ₀⟩ := exists_addChar_ne_one F
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have htail_real (g : (Fin n → F) → ℝ) (hg_bnd : ∀ x, g x ∈ Set.Icc (-1 : ℝ) 1)
      (hg_mean : ∑ x : Fin n → F, (PMF.uniformOfFintype (Fin n → F) x).toReal * g x = 0) :
      (Fintype.card (Fin M → Fin n → F) : ℝ)⁻¹ *
        (#(univ.filter fun s : Fin M → Fin n → F =>
          (M : ℝ) * (ε / 2) < |∑ j : Fin M, g (s j)|) : ℝ) ≤
        2 * Real.exp (-(M : ℝ) * ε ^ 2 / 8) := by
    have hpos := card_filter_sum_gt_le_exp (M := M) hε g hg_bnd hg_mean
    have hneg := card_filter_sum_gt_le_exp (M := M) hε (fun x => -g x)
      (fun x => ⟨by linarith [(hg_bnd x).2], by linarith [(hg_bnd x).1]⟩)
      (by simp only [mul_neg, sum_neg_distrib, hg_mean, neg_zero])
    have hsub : (univ.filter fun s : Fin M → Fin n → F =>
        (M : ℝ) * (ε / 2) < |∑ j : Fin M, g (s j)|) ⊆
        (univ.filter fun s => (M : ℝ) * (ε / 2) < ∑ j, g (s j)) ∪
        (univ.filter fun s => (M : ℝ) * (ε / 2) < ∑ j, (-g (s j))) := fun s hs => by
      simp only [mem_union, mem_filter, mem_univ, true_and, sum_neg_distrib] at hs ⊢
      exact lt_abs.mp hs
    have hcard : (#(univ.filter fun s : Fin M → Fin n → F =>
        (M : ℝ) * (ε / 2) < |∑ j : Fin M, g (s j)|) : ℝ) ≤
        (#(univ.filter fun s : Fin M → Fin n → F => (M : ℝ) * (ε / 2) < ∑ j, g (s j)) : ℝ) +
        (#(univ.filter fun s : Fin M → Fin n → F => (M : ℝ) * (ε / 2) < ∑ j, (-g (s j))) : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    have hmul := mul_le_mul_of_nonneg_left hcard
      (inv_nonneg.2 (Nat.cast_nonneg (Fintype.card (Fin M → Fin n → F))))
    rw [mul_add] at hmul
    linarith
  let Bad (α : Fin n → F) : Finset (Fin M → Fin n → F) :=
    univ.filter fun s => ε < ‖(M : ℂ)⁻¹ * ∑ j : Fin M, ψ₀ (∑ i : Fin n, α i * s j i)‖
  have hBad_le (α : Fin n → F) (hα : α ∈ univ.erase (0 : Fin n → F)) :
      (Fintype.card (Fin M → Fin n → F) : ℝ)⁻¹ * (#(Bad α) : ℝ) ≤
        4 * Real.exp (-(M : ℝ) * ε ^ 2 / 8) := by
    let gR (x : Fin n → F) : ℝ := (ψ₀ (∑ i : Fin n, α i * x i)).re
    let gI (x : Fin n → F) : ℝ := (ψ₀ (∑ i : Fin n, α i * x i)).im
    have hmeanC : ∑ x : Fin n → F, ((PMF.uniformOfFintype (Fin n → F) x).toReal : ℂ) *
        ψ₀ (∑ i : Fin n, α i * x i) = 0 := by
      rw [sum_uniformOfFintype_mul_complex, sum_addChar_dotProduct_eq_zero hψ₀ (mem_erase.1 hα).1,
        mul_zero]
    have hgR_mean : ∑ x, (PMF.uniformOfFintype (Fin n → F) x).toReal * gR x = 0 := by
      have hre := congrArg Complex.re hmeanC
      simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.zero_re] at hre
      exact hre
    have hgI_mean : ∑ x, (PMF.uniformOfFintype (Fin n → F) x).toReal * gI x = 0 := by
      have him := congrArg Complex.im hmeanC
      simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, Complex.zero_im] at him
      exact him
    have hsub : Bad α ⊆
        (univ.filter fun s : Fin M → Fin n → F => (M : ℝ) * (ε / 2) < |∑ j, gR (s j)|) ∪
        (univ.filter fun s : Fin M → Fin n → F => (M : ℝ) * (ε / 2) < |∑ j, gI (s j)|) := by
      intro s hs
      simp only [Bad, mem_union, mem_filter, mem_univ, true_and] at hs ⊢
      rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div, lt_div_iff₀' hM_pos] at hs
      have htri : ‖∑ j : Fin M, ψ₀ (∑ i : Fin n, α i * s j i)‖ ≤
          |∑ j : Fin M, gR (s j)| + |∑ j : Fin M, gI (s j)| := by
        simpa [gR, gI] using Complex.norm_le_abs_re_add_abs_im
          (∑ j : Fin M, ψ₀ (∑ i : Fin n, α i * s j i))
      by_contra hnot
      push Not at hnot
      linarith
    have hcard : (#(Bad α) : ℝ) ≤
        (#(univ.filter fun s : Fin M → Fin n → F => (M : ℝ) * (ε / 2) < |∑ j, gR (s j)|) : ℝ) +
        (#(univ.filter fun s : Fin M → Fin n → F => (M : ℝ) * (ε / 2) < |∑ j, gI (s j)|) : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    have hmul := mul_le_mul_of_nonneg_left hcard
      (inv_nonneg.2 (Nat.cast_nonneg (Fintype.card (Fin M → Fin n → F))))
    rw [mul_add] at hmul
    have h1 := htail_real gR
      (fun x => abs_le.mp ((Complex.abs_re_le_norm _).trans_eq (AddChar.norm_apply ψ₀ _))) hgR_mean
    have h2 := htail_real gI
      (fun x => abs_le.mp ((Complex.abs_im_le_norm _).trans_eq (AddChar.norm_apply ψ₀ _))) hgI_mean
    linarith
  let AllBad := (univ.erase (0 : Fin n → F)).biUnion Bad
  have hAllBad_lt : #AllBad < Fintype.card (Fin M → Fin n → F) := by
    have htot_pos : (0 : ℝ) < Fintype.card (Fin M → Fin n → F) := Nat.cast_pos.mpr Fintype.card_pos
    have hfrac : (Fintype.card (Fin M → Fin n → F) : ℝ)⁻¹ * (#AllBad : ℝ) < 1 :=
      calc _ ≤ ∑ α ∈ univ.erase (0 : Fin n → F),
              (Fintype.card (Fin M → Fin n → F) : ℝ)⁻¹ * (#(Bad α) : ℝ) := by
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact_mod_cast card_biUnion_le
        _ ≤ ∑ _α ∈ univ.erase (0 : Fin n → F), (4 * Real.exp (-(M : ℝ) * ε ^ 2 / 8)) :=
            sum_le_sum hBad_le
        _ ≤ (Fintype.card F : ℝ) ^ n * (4 * Real.exp (-(M : ℝ) * ε ^ 2 / 8)) := by
            rw [sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (card_erase_le.trans_eq (by simp : Fintype.card (Fin n → F) = _))
        _ = 4 * (Fintype.card F : ℝ) ^ n * Real.exp (-(M : ℝ) * ε ^ 2 / 8) := by ring
        _ < 1 := hbound
    rw [inv_mul_eq_div, div_lt_one htot_pos] at hfrac
    exact_mod_cast hfrac
  obtain ⟨s, _, hs⟩ : ∃ s ∈ (univ : Finset (Fin M → Fin n → F)), s ∉ AllBad :=
    exists_mem_notMem_of_card_lt_card (by simpa using hAllBad_lt)
  refine ⟨s, isFieldSmallBias_of_single_addChar hψ₀ fun α hα => ?_⟩
  rw [sum_map_mul_complex, sum_uniformOfFintype_mul_complex, Fintype.card_fin]
  have hnot : s ∉ Bad α := fun h => hs (mem_biUnion.mpr ⟨α, mem_erase.mpr ⟨hα, mem_univ α⟩, h⟩)
  simpa [Bad] using hnot

private theorem sum_modSumDist_map_eq_one_of_eq_one {α G : Type*} [Fintype α] [Nonempty α]
    [Fintype G] [AddCommMonoid G] (s : α → G) :
    ∀ {k : ℕ} (f : G → ℂ),
      (∀ t : Fin k → α, f (∑ j : Fin k, s (t j)) = 1) →
      ∑ x : G, ((modSumDist (fun _ : Fin k => (PMF.uniformOfFintype α).map s) x).toReal : ℂ) *
        f x = 1
  | 0, f, hf => by
    rw [modSumDist_zero, sum_pure_mul_complex]
    simpa using hf Fin.elim0
  | k + 1, f, hf => by
    rw [modSumDist_succ, sum_modBindAdd_mul_complex, sum_map_mul_complex,
      sum_uniformOfFintype_mul_complex]
    have hinner (a : α) :
        ∑ y : G, ((modSumDist (fun _ : Fin k => (PMF.uniformOfFintype α).map s) y).toReal : ℂ) *
          f (s a + y) = 1 :=
      sum_modSumDist_map_eq_one_of_eq_one s (fun y => f (s a + y)) fun t => by
        simpa [Fin.sum_univ_succ] using hf (Fin.cons a t)
    simp_rw [hinner, sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private theorem multilinear_split_coord {F : Type*} [Field F] {m k : ℕ}
    (P : MvPolynomial (Fin (m + 1)) F) (S : Finset (Fin (m + 1))) (hS : #S = k + 1)
    (hml : ∀ s ∈ P.support, ∀ i, s i ≤ 1)
    (hdeg : ∀ s ∈ P.support, (s.sum fun _ e => e) ≤ k + 1)
    (hcoeff : P.coeff (∑ i ∈ S, Finsupp.single i 1) ≠ 0) :
    ∃ (eVar : (Fin (m + 1) → F) ≃ F × (Fin m → F))
      (Q R : MvPolynomial (Fin m) F) (S' : Finset (Fin m)),
      (∀ a v, MvPolynomial.eval (eVar.symm (a, v)) P =
        a * MvPolynomial.eval v Q + MvPolynomial.eval v R) ∧
      #S' = k ∧
      (∀ t ∈ Q.support, ∀ j, t j ≤ 1) ∧
      (∀ t ∈ Q.support, (t.sum fun _ e => e) ≤ k) ∧
      Q.coeff (∑ j ∈ S', Finsupp.single j 1) ≠ 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ := card_pos.mp (by omega : 0 < #S)
  let e₀ : Option (Fin m) ≃ Fin (m + 1) := (finSuccEquiv' i₀).symm
  have he₀_none : e₀ none = i₀ := by simp [e₀]
  let eVar : (Fin (m + 1) → F) ≃ F × (Fin m → F) :=
    { toFun := fun u => (u i₀, fun j => u (e₀ (some j)))
      invFun := fun av i => Option.elim (e₀.symm i) av.1 av.2
      left_inv := fun u => funext fun i => by
        dsimp only
        cases h : e₀.symm i with
        | none => rw [Option.elim_none, ← he₀_none, ← h, e₀.apply_symm_apply]
        | some j => rw [Option.elim_some, ← h, e₀.apply_symm_apply]
      right_inv := fun av => Prod.ext (by simp [← he₀_none]) (funext fun j => by simp) }
  let proj (s : Fin (m + 1) →₀ ℕ) : Fin m →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun j => s (e₀ (some j))
  let Q : MvPolynomial (Fin m) F :=
    ∑ s ∈ P.support.filter (fun s => s i₀ = 1), MvPolynomial.monomial (proj s) (P.coeff s)
  let R : MvPolynomial (Fin m) F :=
    ∑ s ∈ P.support.filter (fun s => s i₀ = 0), MvPolynomial.monomial (proj s) (P.coeff s)
  let S' : Finset (Fin m) := (S.erase i₀).preimage (fun j => e₀ (some j))
    (fun _ _ _ _ h => Option.some.inj (e₀.injective h))
  have hQ_supp (t : Fin m →₀ ℕ) (ht : t ∈ Q.support) :
      ∃ s ∈ P.support.filter (fun s => s i₀ = 1), t = proj s := by
    by_contra hall
    push Not at hall
    apply MvPolynomial.mem_support_iff.mp ht
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    exact sum_eq_zero fun s hs => ite_eq_right fun heq => hall s hs heq.symm
  refine ⟨eVar, Q, R, S', ?_, ?_, ?_, ?_, ?_⟩
  · intro a v
    have hpart : P.support =
        P.support.filter (fun s => s i₀ = 1) ∪ P.support.filter (fun s => s i₀ = 0) := by
      ext s
      simp only [mem_union, mem_filter]
      exact ⟨fun hs => (Nat.le_one_iff_eq_zero_or_eq_one.mp (hml s hs i₀)).elim
        (fun h0 => Or.inr ⟨hs, h0⟩) (fun h1 => Or.inl ⟨hs, h1⟩),
        fun h => h.elim And.left And.left⟩
    have hdisj : Disjoint (P.support.filter fun s => s i₀ = 1)
        (P.support.filter fun s => s i₀ = 0) :=
      disjoint_filter.2 fun _ _ h1 h0 => by omega
    conv_lhs => rw [P.as_sum, hpart, sum_union hdisj, map_add, map_sum, map_sum]
    simp only [Q, R, map_sum, Finset.mul_sum]
    have hmon_prod (s : Fin (m + 1) →₀ ℕ) :
        (s.prod fun i e => (eVar.symm (a, v) i) ^ e) =
          a ^ s i₀ * ((proj s).prod fun j e => v j ^ e) := by
      rw [Finsupp.prod_of_support_subset s (subset_univ _) _ (fun _ _ => pow_zero _),
        Finsupp.prod_of_support_subset _ (subset_univ _) _ (fun _ _ => pow_zero _),
        Fintype.prod_equiv e₀.symm _ (fun o => Option.elim o a v ^ s (e₀ o))
          (fun i => by
            have : e₀ (e₀.symm i) = i := e₀.apply_symm_apply i
            simp only [eVar, Equiv.coe_fn_symm_mk, this]),
        Fintype.prod_option, he₀_none]
      rfl
    refine congrArg₂ (· + ·) (sum_congr rfl fun s hs => ?_) (sum_congr rfl fun s hs => ?_)
    · rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, hmon_prod, (mem_filter.1 hs).2,
        pow_one]
      ring
    · rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, hmon_prod, (mem_filter.1 hs).2,
        pow_zero, one_mul]
  · have hmemS' (j : Fin m) : j ∈ S' ↔ e₀ (some j) ∈ S.erase i₀ := Finset.mem_preimage
    have himg : S'.image (fun j => e₀ (some j)) = S.erase i₀ := by
      ext i
      simp only [mem_image, hmemS']
      refine ⟨fun ⟨_, hj, h⟩ => h ▸ hj, fun hi => ?_⟩
      cases h : e₀.symm i with
      | none =>
        exact absurd (by rw [← he₀_none, ← h, e₀.apply_symm_apply]) (mem_erase.1 hi).1.symm
      | some j =>
        have hj : e₀ (some j) = i := by rw [← h, e₀.apply_symm_apply]
        exact ⟨j, hj.symm ▸ hi, hj⟩
    have hcard := card_image_of_injective S' (fun _ _ h => Option.some.inj (e₀.injective h))
    rw [himg, card_erase_of_mem hi₀, hS] at hcard
    omega
  · intro t ht j
    obtain ⟨s, hs, rfl⟩ := hQ_supp t ht
    simpa [proj] using hml s (mem_filter.1 hs).1 (e₀ (some j))
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := hQ_supp t ht
    have hsum_s : (s.sum fun _ e => e) = s i₀ + ((proj s).sum fun _ e => e) := by
      rw [Finsupp.sum_of_support_subset s (subset_univ _) _ (fun _ _ => rfl),
        Finsupp.sum_of_support_subset _ (subset_univ _) _ (fun _ _ => rfl),
        Fintype.sum_equiv e₀.symm _ (fun o => s (e₀ o)) (fun _ => by simp),
        Fintype.sum_option, he₀_none]
      rfl
    have := hdeg s (mem_filter.1 hs).1
    have := (mem_filter.1 hs).2
    omega
  · let s₀ : Fin (m + 1) →₀ ℕ := ∑ i ∈ S, Finsupp.single i 1
    have hs₀_mem : s₀ ∈ P.support.filter (fun s => s i₀ = 1) :=
      mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hcoeff, by
        simp [s₀, Finsupp.single_apply, sum_ite_eq', hi₀]⟩
    have hs₀_proj : proj s₀ = ∑ j ∈ S', Finsupp.single j 1 := by
      ext j
      change s₀ (e₀ (some j)) = (∑ j' ∈ S', Finsupp.single j' (1 : ℕ)) j
      have hne : e₀ (some j) ≠ i₀ := fun h => by cases e₀.injective (h.trans he₀_none.symm)
      have hmemS' : j ∈ S' ↔ e₀ (some j) ∈ S := by
        rw [show (j ∈ S' ↔ e₀ (some j) ∈ S.erase i₀) from Finset.mem_preimage, mem_erase]
        exact ⟨And.right, fun hj => ⟨hne, hj⟩⟩
      simp only [s₀, Finset.sum_apply', Finsupp.single_apply, sum_ite_eq', hmemS']
    rw [show Q.coeff (∑ j ∈ S', Finsupp.single j 1) = P.coeff s₀ by
      simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [sum_eq_single s₀]
      · exact ite_eq_left hs₀_proj
      · intro s hs hne
        exact ite_eq_right fun heq => hne <| by
          ext i
          cases h : e₀.symm i with
          | none =>
            rw [show i = i₀ by rw [← he₀_none, ← h, e₀.apply_symm_apply],
              (mem_filter.1 hs).2, (mem_filter.1 hs₀_mem).2]
          | some j =>
            have hi : e₀ (some j) = i := by rw [← h, e₀.apply_symm_apply]
            simpa [proj, hi] using congrArg (fun f : Fin m →₀ ℕ => f j) (heq.trans hs₀_proj.symm)
      · exact fun h => absurd hs₀_mem h]
    exact hcoeff

private theorem multilinear_nonzero_card_ge {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    ∀ {n k : ℕ} (P : MvPolynomial (Fin n) F) (S : Finset (Fin n)),
      #S = k →
      (∀ s ∈ P.support, ∀ i, s i ≤ 1) →
      (∀ s ∈ P.support, (s.sum fun _ e => e) ≤ k) →
      P.coeff (∑ i ∈ S, Finsupp.single i 1) ≠ 0 →
      (Fintype.card F - 1) ^ k * Fintype.card F ^ (n - k) ≤
        #(univ.filter fun u : Fin n → F => MvPolynomial.eval u P ≠ 0) := by
  intro n k
  induction k generalizing n with
  | zero =>
    intro P S hS _ hdeg hcoeff
    obtain rfl : S = ∅ := card_eq_zero.mp hS
    simp only [sum_empty] at hcoeff
    have hP_const : P = MvPolynomial.C (P.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (Finset.sup_le hdeg))
    rw [show (univ.filter fun u : Fin n → F => MvPolynomial.eval u P ≠ 0) = univ by
      ext u
      simp only [mem_filter, mem_univ, true_and, iff_true]
      rw [hP_const, MvPolynomial.eval_C]
      exact hcoeff]
    simp
  | succ k ih =>
    intro P S hS hml hdeg hcoeff
    obtain ⟨i₀, _⟩ := card_pos.mp (by omega : 0 < #S)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt (Fin.pos i₀))
    obtain ⟨eVar, Q, R, S', heval_split, hS'_card, hQ_ml, hQ_deg, hQ_coeff⟩ :=
      multilinear_split_coord P S hS hml hdeg hcoeff
    have hIH := ih Q S' hS'_card hQ_ml hQ_deg hQ_coeff
    have hbij : #(univ.filter fun u : Fin (m + 1) → F => MvPolynomial.eval u P ≠ 0) =
        ∑ v : Fin m → F,
          #(univ.filter fun a : F => a * MvPolynomial.eval v Q + MvPolynomial.eval v R ≠ 0) := by
      rw [card_equiv eVar (t := univ.filter fun av : F × (Fin m → F) =>
          av.1 * MvPolynomial.eval av.2 Q + MvPolynomial.eval av.2 R ≠ 0) fun u => by
          simp only [mem_filter, mem_univ, true_and]
          have hev := heval_split (eVar u).1 (eVar u).2
          rw [eVar.symm_apply_apply] at hev
          rw [hev],
        card_filter, Fintype.sum_prod_type_right]
      exact sum_congr rfl fun _ _ => (card_filter _ _).symm
    rw [hbij]
    have hgood_ge (v : Fin m → F) (hv : v ∈ univ.filter fun v => MvPolynomial.eval v Q ≠ 0) :
        Fintype.card F - 1 ≤
          #(univ.filter fun a : F => a * MvPolynomial.eval v Q + MvPolynomial.eval v R ≠ 0) := by
      have hQv : MvPolynomial.eval v Q ≠ 0 := (mem_filter.1 hv).2
      let a₀ : F := -(MvPolynomial.eval v R) * (MvPolynomial.eval v Q)⁻¹
      have hsub : univ.erase a₀ ⊆
          univ.filter fun a : F => a * MvPolynomial.eval v Q + MvPolynomial.eval v R ≠ 0 :=
        fun a ha => mem_filter.2 ⟨mem_univ _, fun h0 => (mem_erase.1 ha).1 (by
          calc a = (a * MvPolynomial.eval v Q) * (MvPolynomial.eval v Q)⁻¹ := by
                rw [mul_assoc, mul_inv_cancel₀ hQv, mul_one]
            _ = a₀ := by rw [eq_neg_of_add_eq_zero_left h0])⟩
      simpa [card_erase_of_mem (mem_univ a₀)] using card_le_card hsub
    calc (Fintype.card F - 1) ^ (k + 1) * Fintype.card F ^ (m + 1 - (k + 1))
        = (Fintype.card F - 1) * ((Fintype.card F - 1) ^ k * Fintype.card F ^ (m - k)) := by
          rw [pow_succ', mul_assoc, show m + 1 - (k + 1) = m - k by omega]
      _ ≤ (Fintype.card F - 1) * #(univ.filter fun v : Fin m → F => MvPolynomial.eval v Q ≠ 0) :=
          Nat.mul_le_mul_left _ hIH
      _ = ∑ _v ∈ univ.filter fun v : Fin m → F => MvPolynomial.eval v Q ≠ 0,
            (Fintype.card F - 1) := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ univ.filter fun v : Fin m → F => MvPolynomial.eval v Q ≠ 0,
            #(univ.filter fun a : F => a * MvPolynomial.eval v Q + MvPolynomial.eval v R ≠ 0) :=
          sum_le_sum hgood_ge
      _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

private theorem norm_uniform_multilinear_le {F : Type*} [Field F] [Fintype F]
    {n d : ℕ} (hd : 1 ≤ d) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (P : MvPolynomial (Fin n) F) (S : Finset (Fin n)) (hS : #S = d)
    (hml : ∀ s ∈ P.support, ∀ i, s i ≤ 1)
    (hdeg : ∀ s ∈ P.support, (s.sum fun _ e => e) ≤ d)
    (hcoeff : P.coeff (∑ i ∈ S, Finsupp.single i 1) ≠ 0) :
    ‖(Fintype.card (Fin n → F) : ℂ)⁻¹ * ∑ u : Fin n → F, ψ (MvPolynomial.eval u P)‖ ≤
      1 - (((Fintype.card F - 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ^ (d - 1) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨i₀, _⟩ := card_pos.mp (by omega : 0 < #S)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt (Fin.pos i₀))
  obtain ⟨eVar, Q, R, S', heval_split, hS'_card, hQ_ml, hQ_deg, hQ_coeff⟩ :=
    multilinear_split_coord P S hS hml hdeg hcoeff
  have hQ_nz := multilinear_nonzero_card_ge Q S' hS'_card hQ_ml hQ_deg hQ_coeff
  have hsum_split : ∑ u : Fin (m + 1) → F, ψ (MvPolynomial.eval u P) =
      ∑ v : Fin m → F,
        if MvPolynomial.eval v Q = 0 then (Fintype.card F : ℂ) * ψ (MvPolynomial.eval v R)
        else 0 := by
    rw [Fintype.sum_equiv eVar _ (fun av =>
        ψ (av.1 * MvPolynomial.eval av.2 Q + MvPolynomial.eval av.2 R))
      (fun u => by
        have := heval_split (eVar u).1 (eVar u).2
        rw [eVar.symm_apply_apply] at this
        rw [this]), Fintype.sum_prod_type_right]
    refine sum_congr rfl fun v _ => ?_
    by_cases hQv : MvPolynomial.eval v Q = 0
    · simp [hQv]
    · simp only [hQv, ↓reduceIte, AddChar.map_add_eq_mul, ← Finset.sum_mul,
        sum_addChar_mul_eq_ite hψ, zero_mul]
  set qN := Fintype.card F
  have hq_pos : (0 : ℝ) < (qN : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let ZeroV : Finset (Fin m → F) := univ.filter fun v => MvPolynomial.eval v Q = 0
  have hnorm_sum : ‖∑ v : Fin m → F,
      if MvPolynomial.eval v Q = 0 then (qN : ℂ) * ψ (MvPolynomial.eval v R) else 0‖ ≤
      (qN : ℝ) * (#ZeroV : ℝ) := by
    have hpt (v : Fin m → F) :
        ‖if MvPolynomial.eval v Q = 0 then (qN : ℂ) * ψ (MvPolynomial.eval v R) else 0‖ =
          if MvPolynomial.eval v Q = 0 then (qN : ℝ) else 0 := by
      split_ifs <;> simp [AddChar.norm_apply]
    refine (norm_sum_le _ _).trans_eq ?_
    simp_rw [hpt, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
    rfl
  have hcomp_card : #ZeroV + #(univ.filter fun v : Fin m → F => MvPolynomial.eval v Q ≠ 0) =
      qN ^ m := by
    simpa [qN, ZeroV] using card_filter_add_card_filter_not (s := (univ : Finset (Fin m → F)))
      (p := fun v => MvPolynomial.eval v Q = 0)
  have hzero_le : (#ZeroV : ℝ) ≤ (qN : ℝ) ^ m - ((qN - 1 : ℕ) : ℝ) ^ k * (qN : ℝ) ^ (m - k) := by
    have hR : (#ZeroV : ℝ) + ((qN - 1 : ℕ) : ℝ) ^ k * (qN : ℝ) ^ (m - k) ≤ (qN : ℝ) ^ m := by
      exact_mod_cast (by omega : #ZeroV + (qN - 1) ^ k * qN ^ (m - k) ≤ qN ^ m)
    linarith
  have hk_le_m : k ≤ m := by
    have := card_le_univ S
    simp only [Fintype.card_fin] at this
    omega
  rw [hsum_split, norm_mul, norm_inv, Complex.norm_natCast, Nat.add_sub_cancel]
  calc (Fintype.card (Fin (m + 1) → F) : ℝ)⁻¹ * _
      ≤ ((qN : ℝ) * (qN : ℝ) ^ m)⁻¹ * ((qN : ℝ) * (#ZeroV : ℝ)) := by
        rw [Fintype.card_fun, Fintype.card_fin, pow_succ', Nat.cast_mul, Nat.cast_pow]
        exact mul_le_mul_of_nonneg_left hnorm_sum (by positivity)
    _ = ((qN : ℝ) ^ m)⁻¹ * (#ZeroV : ℝ) := by field_simp [hq_pos.ne']
    _ ≤ ((qN : ℝ) ^ m)⁻¹ * ((qN : ℝ) ^ m - ((qN - 1 : ℕ) : ℝ) ^ k * (qN : ℝ) ^ (m - k)) :=
        mul_le_mul_of_nonneg_left hzero_le (by positivity)
    _ = 1 - (((qN - 1 : ℕ) : ℝ) / (qN : ℝ)) ^ k := by
        rw [div_pow, mul_sub, inv_mul_cancel₀ (pow_pos hq_pos _).ne',
          show (qN : ℝ) ^ m = (qN : ℝ) ^ k * (qN : ℝ) ^ (m - k) by
            rw [← pow_add, Nat.add_sub_of_le hk_le_m]]
        field_simp [(pow_pos hq_pos _).ne']

/-- All-`(F, d ≥ 2, ε > 0)` `(d - 1)`-summand impossibility (Bogdanov–Viola 2010; Lovett 2008). -/
theorem exists_fieldSmallBias_sum_pred_not_fools (F : Type*) [Field F] [Fintype F]
    {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 < ε) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    ∃ (n : ℕ) (D : PMF (Fin n → F)) (P : MvPolynomial (Fin n) F),
      IsFieldSmallBias F ε D ∧ P.totalDegree ≤ d ∧
      (((Fintype.card F - 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ^ (d - 1) ≤
        ‖(∑ x : Fin n → F,
            ((modSumDist (fun _ : Fin (d - 1) => D) x).toReal : ℂ) * ψ (MvPolynomial.eval x P)) -
          (Fintype.card (Fin n → F) : ℂ)⁻¹ * ∑ u : Fin n → F, ψ (MvPolynomial.eval u P)‖ := by
  classical
  set qN := Fintype.card F
  have hq2 : 2 ≤ qN := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (qN : ℝ) := Nat.cast_pos.mpr (by omega)
  let C : ℕ := ⌈8 * (Real.log (qN : ℝ) + Real.log 5) / ε ^ 2⌉₊ + 1
  let n : ℕ := max (2 * d) ((2 * C) ^ (d - 1) * Nat.factorial d * 2 ^ d + 1)
  have hn_2d : 2 * d ≤ n := le_max_left _ _
  have hn_big : (2 * C) ^ (d - 1) * Nat.factorial d * 2 ^ d < n :=
    Nat.lt_of_succ_le (le_max_right _ _)
  let M : ℕ := C * (n + 1)
  have : NeZero M := ⟨(Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)).ne'⟩
  have hhoeff : 4 * (qN : ℝ) ^ n * Real.exp (-(M : ℝ) * ε ^ 2 / 8) < 1 := by
    have hlogq : 0 ≤ Real.log (qN : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ qN))
    have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
    have hC_ge : 8 * (Real.log (qN : ℝ) + Real.log 5) ≤ (C : ℝ) * ε ^ 2 :=
      (div_le_iff₀ (pow_pos hε0 2)).mp
        ((Nat.le_ceil _).trans (by simp [C]))
    have hM_ge : (n : ℝ) * Real.log (qN : ℝ) + Real.log 5 ≤ (M : ℝ) * ε ^ 2 / 8 := by
      have hM_cast : (M : ℝ) = (C : ℝ) * ((n : ℝ) + 1) := by simp [M]
      rw [hM_cast]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have h45 : 4 * (qN : ℝ) ^ n < Real.exp ((M : ℝ) * ε ^ 2 / 8) :=
      (by linarith [pow_pos hq_pos n] : 4 * (qN : ℝ) ^ n < 5 * (qN : ℝ) ^ n).trans_le (by
        rw [show (5 : ℝ) * (qN : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log (qN : ℝ) + Real.log 5) by
          rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 5), Real.exp_natCast_mul,
            Real.exp_log hq_pos, mul_comm]]
        exact Real.exp_le_exp.mpr hM_ge)
    rw [show -(M : ℝ) * ε ^ 2 / 8 = -((M : ℝ) * ε ^ 2 / 8) by ring, Real.exp_neg,
      ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact h45
  obtain ⟨s, hs_bias⟩ := exists_smallBias_list (M := M) hε0 hhoeff
  let D : PMF (Fin n → F) := (PMF.uniformOfFintype (Fin M)).map s
  let Supp : Finset (Fin n → F) :=
    (univ : Finset (Fin (d - 1) → Fin M)).image fun t => ∑ j : Fin (d - 1), s (t j)
  have hSupp_lt : #Supp < n.choose d := by
    have hSupp_le : #Supp ≤ M ^ (d - 1) := card_image_le.trans_eq (by simp)
    have hM_le : M ≤ 2 * C * n := by
      have : 1 ≤ n := by omega
      dsimp only [M]
      nlinarith
    have hhalf (k : ℕ) (hk : k ≤ d) : n ^ k ≤ 2 ^ k * n.descFactorial k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.descFactorial_succ, pow_succ, pow_succ]
        exact (Nat.mul_le_mul (ih (by omega)) (by omega : n ≤ 2 * (n - k))).trans_eq (by ring)
    have hchoose_ge : n ^ d ≤ n.choose d * Nat.factorial d * 2 ^ d :=
      (hhalf d le_rfl).trans_eq (by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring)
    have hpow_lt : M ^ (d - 1) * Nat.factorial d * 2 ^ d < n ^ d := by
      have h1 : M ^ (d - 1) ≤ (2 * C) ^ (d - 1) * n ^ (d - 1) := by
        rw [← mul_pow]
        exact Nat.pow_le_pow_left hM_le _
      calc M ^ (d - 1) * Nat.factorial d * 2 ^ d
          ≤ ((2 * C) ^ (d - 1) * Nat.factorial d * 2 ^ d) * n ^ (d - 1) :=
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)).trans_eq (by ring)
        _ < n * n ^ (d - 1) := Nat.mul_lt_mul_of_pos_right hn_big (pow_pos (by omega) _)
        _ = n ^ d := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
    exact Nat.lt_of_mul_lt_mul_right (a := Nat.factorial d * 2 ^ d) (by
      calc #Supp * (Nat.factorial d * 2 ^ d)
          ≤ M ^ (d - 1) * Nat.factorial d * 2 ^ d := by
            rw [← mul_assoc]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hSupp_le)
        _ < n ^ d := hpow_lt
        _ ≤ n.choose d * (Nat.factorial d * 2 ^ d) := by
            rw [← mul_assoc]
            exact hchoose_ge)
  let Dom := {S : Finset (Fin n) // #S = d}
  have hDom_card : Fintype.card Dom = n.choose d := by
    rw [Fintype.card_subtype, show (univ.filter fun S : Finset (Fin n) => #S = d) =
      (univ : Finset (Fin n)).powersetCard d by ext S; simp [mem_powersetCard],
      card_powersetCard, card_univ, Fintype.card_fin]
  let ev : (Dom → F) →ₗ[F] (Supp → F) :=
    { toFun := fun c x => ∑ S : Dom, c S * ∏ i ∈ S.val, x.val i
      map_add' := fun _ _ => funext fun _ => by simp only [Pi.add_apply, add_mul, sum_add_distrib]
      map_smul' := fun _ _ => funext fun _ => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hker_ne : LinearMap.ker ev ≠ ⊥ := fun hbot => by
    have hrn := LinearMap.finrank_range_add_finrank_ker ev
    rw [hbot, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, hDom_card] at hrn
    have hle : Module.finrank F (LinearMap.range ev) ≤ #Supp :=
      (Submodule.finrank_le _).trans_eq (by
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe])
    omega
  obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  obtain ⟨S₀, hS₀_ne⟩ := Function.ne_iff.mp hc_ne
  let P : MvPolynomial (Fin n) F :=
    ∑ S : Dom, MvPolynomial.monomial (∑ i ∈ S.val, Finsupp.single i 1) (c S)
  have hP_supp (t : Fin n →₀ ℕ) (ht : t ∈ P.support) :
      ∃ S : Dom, t = ∑ i ∈ S.val, Finsupp.single i 1 := by
    by_contra hall
    push Not at hall
    apply MvPolynomial.mem_support_iff.mp ht
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    exact sum_eq_zero fun S _ => ite_eq_right fun heq => hall S heq.symm
  have hP_ml (t : Fin n →₀ ℕ) (ht : t ∈ P.support) (i : Fin n) : t i ≤ 1 := by
    obtain ⟨S, rfl⟩ := hP_supp t ht
    simp only [Finset.sum_apply', Finsupp.single_apply, sum_ite_eq']
    split_ifs <;> omega
  have hP_deg_s (t : Fin n →₀ ℕ) (ht : t ∈ P.support) : (t.sum fun _ e => e) ≤ d := by
    obtain ⟨S, rfl⟩ := hP_supp t ht
    rw [Finsupp.sum_of_support_subset _ (subset_univ _) _ (fun _ _ => rfl)]
    simp [Finset.sum_apply', Finsupp.single_apply, sum_ite_eq', S.property]
  have hP_coeff : P.coeff (∑ i ∈ S₀.val, Finsupp.single i 1) ≠ 0 := by
    have hmon_inj : Function.Injective (fun S : Dom => ∑ i ∈ S.val, Finsupp.single i (1 : ℕ)) :=
      fun S₁ S₂ heq => Subtype.ext (Finset.ext fun i => by
        have hi := congrArg (fun f : Fin n →₀ ℕ => f i) heq
        simp only [Finset.sum_apply', Finsupp.single_apply, sum_ite_eq'] at hi
        by_cases h1 : i ∈ S₁.val <;> by_cases h2 : i ∈ S₂.val <;> simp [h1, h2] at hi ⊢)
    rw [show P.coeff (∑ i ∈ S₀.val, Finsupp.single i 1) = c S₀ by
      simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [sum_eq_single S₀ (fun S _ hne => ite_eq_right fun h => hne (hmon_inj h))
        (fun h => absurd (mem_univ S₀) h)]
      simp]
    exact hS₀_ne
  have hP_vanish (x : Fin n → F) (hx : x ∈ Supp) : MvPolynomial.eval x P = 0 := by
    have heval : MvPolynomial.eval x P = ∑ S : Dom, c S * ∏ i ∈ S.val, x i := by
      simp only [P, map_sum, MvPolynomial.eval_monomial]
      refine sum_congr rfl fun S _ => congrArg _ ?_
      rw [Finsupp.prod_of_support_subset _ (subset_univ _) _ (fun _ _ => pow_zero _)]
      simp [Finset.sum_apply', Finsupp.single_apply, sum_ite_eq']
    rw [heval]
    exact congrFun (LinearMap.mem_ker.mp hc_ker) ⟨x, hx⟩
  have hleft_one := sum_modSumDist_map_eq_one_of_eq_one s (k := d - 1)
    (fun x => ψ (MvPolynomial.eval x P)) fun t => by
      rw [hP_vanish _ (mem_image.mpr ⟨t, mem_univ t, rfl⟩), AddChar.map_zero_eq_one]
  have hright_le := norm_uniform_multilinear_le (by omega : 1 ≤ d) hψ P S₀.val S₀.property
    hP_ml hP_deg_s hP_coeff
  refine ⟨n, D, P, hs_bias, Finset.sup_le hP_deg_s, ?_⟩
  rw [hleft_one]
  have hrev := norm_sub_norm_le (1 : ℂ)
    ((Fintype.card (Fin n → F) : ℂ)⁻¹ * ∑ u : Fin n → F, ψ (MvPolynomial.eval u P))
  rw [norm_one] at hrev
  linarith

end Cslib.Probability.ViolaFiniteField
