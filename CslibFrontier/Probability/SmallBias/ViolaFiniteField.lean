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
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Probability.HoeffdingStep
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.SmallBias.Powering
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Viola's Sum of Small-Bias Generators Over Arbitrary Finite Fields

This module extends small-bias distributions and Viola's degree-`d` polynomial fooling theorem
from `ZMod 2` (`CslibFrontier.Probability.SmallBias.ViolaLowDegree`, [Viola2009, §1.1, Theorem 2])
and prime `ZMod p` to every finite field `F` (including non-prime extensions `𝔽_{p^s}`; arbitrary-
field extension locator not verified against primary PDF):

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
   and `ε ∈ (0, 1]` (`exists_fieldSmallBias_sum_pred_not_fools`).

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
  Computational Complexity 18(2), 209–217, 2009][Viola2009] (§1.1, Theorem 2 in the April 15,
  2009 manuscript for `𝔽₂`; arbitrary-field extension locator not verified against primary PDF).
-/

public section

namespace Cslib.Probability.ViolaFiniteField

open Cslib.Probability Cslib.Probability.ModCompositePolyPRG Finset
open scoped BigOperators Cslib.Probability.PMF

/-! ### Section 1: Finite-Field Small-Bias Spaces and Additive Character Theory -/

/-- All-finite-field `ε`-biased law over `ι → F` across all nontrivial `ψ : AddChar F ℂ`. -/
@[expose] def IsFieldSmallBias {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Type*) [Field F] [Fintype F] (ε : ℝ) (D : PMF (ι → F)) : Prop :=
  ∀ ψ : AddChar F ℂ, ψ ≠ 1 → ∀ α : ι → F, α ≠ 0 →
    ‖∑ x : ι → F, ((D x).toReal : ℂ) * ψ (∑ i : ι, α i * x i)‖ ≤ ε

/-- Extension-field AGHP powering map `(x, y) ↦ (⟨x ^ i, y⟩_F)_{i < n}`
[AlonGoldreichHastadPeralta1992, §5, Construction 3], generalizing `Cslib.BitString.powering`
(`ZMod 2`) and `ModCompositePolyPRG.poweringMod` (`ZMod p`) to arbitrary finite base fields `F`. -/
@[expose] def poweringField {F E : Type*} [Field F] [Field E] [Algebra F E] {s : ℕ}
    (coords : E ≃ₗ[F] (Fin s → F)) (n : ℕ) (seed : E × E) : Fin n → F :=
  fun i => ∑ j : Fin s, coords (seed.fst ^ i.val) j * coords seed.snd j

/-! #### Private additive-character helpers over finite fields -/

private theorem addChar_map_sum {α F : Type*} [AddCommMonoid F]
    (ψ : AddChar F ℂ) (s : Finset α) (f : α → F) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

private theorem addChar_ne_one_iff {F : Type*} [AddCommGroup F] {ψ : AddChar F ℂ} :
    ψ ≠ 1 ↔ ∃ a : F, ψ a ≠ 1 := by
  constructor
  · intro h
    by_contra hall
    push Not at hall
    apply h
    ext a
    exact hall a
  · rintro ⟨a, ha⟩ h
    apply ha
    rw [h]
    rfl

private theorem sum_addChar_eq_zero {F : Type*} [AddCommGroup F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    ∑ a : F, ψ a = 0 := by
  obtain ⟨b, hb⟩ := addChar_ne_one_iff.mp hψ
  have hshift : ∑ a : F, ψ a = ψ b * ∑ a : F, ψ a := by
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.addLeft b) _ _ fun a => ?_).symm
    exact (AddChar.map_add_eq_mul ψ b a).symm
  have hsub : (ψ b - 1) * ∑ a : F, ψ a = 0 := by
    linear_combination -hshift
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hb)

private theorem norm_addChar_eq_one {F : Type*} [AddCommGroup F] [Finite F]
    (ψ : AddChar F ℂ) (a : F) :
    ‖ψ a‖ = 1 := by
  cases nonempty_fintype F
  have hpow : ψ a ^ Fintype.card F = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]
  have hnorm_pow : ‖ψ a‖ ^ Fintype.card F = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hpos : 0 < Fintype.card F := Fintype.card_pos
  have hge : 0 ≤ ‖ψ a‖ := norm_nonneg _
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ‖ψ a‖ ^ Fintype.card F < 1 ^ Fintype.card F :=
      pow_lt_pow_left₀ hlt hge hpos.ne'
    rw [one_pow] at this
    linarith
  · have : 1 ^ Fintype.card F < ‖ψ a‖ ^ Fintype.card F :=
      pow_lt_pow_left₀ hgt zero_le_one hpos.ne'
    rw [one_pow] at this
    linarith

private theorem star_addChar_eq_neg {F : Type*} [AddCommGroup F] [Finite F]
    (ψ : AddChar F ℂ) (a : F) :
    star (ψ a) = ψ (-a) := by
  have h1 : ψ a * star (ψ a) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_addChar_eq_one]
    simp
  have h2 : ψ a * ψ (-a) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hne : ψ a ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private def mulShiftAddChar {F : Type*} [Field F] (ψ₀ : AddChar F ℂ) (c : F) : AddChar F ℂ where
  toFun a := ψ₀ (c * a)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by rw [mul_add, AddChar.map_add_eq_mul]

private theorem mulShiftAddChar_ne_one {F : Type*} [Field F] {ψ₀ : AddChar F ℂ}
    (hψ₀ : ψ₀ ≠ 1) {c : F} (hc : c ≠ 0) :
    mulShiftAddChar ψ₀ c ≠ 1 := by
  obtain ⟨y, hy⟩ := addChar_ne_one_iff.mp hψ₀
  rw [addChar_ne_one_iff]
  refine ⟨c⁻¹ * y, ?_⟩
  change ψ₀ (c * (c⁻¹ * y)) ≠ 1
  rwa [← mul_assoc, mul_inv_cancel₀ hc, one_mul]

private theorem exists_addChar_eq_mulShift {F : Type*} [Field F] [Finite F]
    {ψ₀ : AddChar F ℂ} (hψ₀ : ψ₀ ≠ 1) (ψ : AddChar F ℂ) :
    ∃ c : F, ψ = mulShiftAddChar ψ₀ c := by
  cases nonempty_fintype F
  by_contra hall
  push Not at hall
  have hzero_c : ∀ c : F, ∑ a : F, ψ a * star (ψ₀ (c * a)) = 0 := by
    intro c
    let χ : AddChar F ℂ :=
      { toFun := fun a => ψ a * ψ₀ (-(c * a))
        map_zero_eq_one' := by simp
        map_add_eq_mul' := fun a b => by
          rw [mul_add, neg_add, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]; ring }
    have hχ_ne : χ ≠ 1 := by
      intro h1
      apply hall c
      ext a
      have ha : ψ a * ψ₀ (-(c * a)) = 1 := congrArg (fun f : AddChar F ℂ => f a) h1
      have hmul : ψ₀ (c * a) * ψ₀ (-(c * a)) = 1 := by
        rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
      have hne : ψ₀ (-(c * a)) ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hmul
        exact zero_ne_one hmul
      exact mul_right_cancel₀ hne (ha.trans hmul.symm)
    have hsum := sum_addChar_eq_zero hχ_ne
    refine (Finset.sum_congr rfl fun a _ => ?_).trans hsum
    rw [star_addChar_eq_neg]
    rfl
  have hlhs : ∑ c : F, ∑ a : F, ψ a * star (ψ₀ (c * a)) = 0 :=
    Finset.sum_eq_zero fun c _ => hzero_c c
  have hrhs : ∑ c : F, ∑ a : F, ψ a * star (ψ₀ (c * a)) = (Fintype.card F : ℂ) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single (0 : F)]
    · simp [AddChar.map_zero_eq_one]
    · intro a _ ha
      rw [← Finset.mul_sum]
      have hsum_c : ∑ c : F, star (ψ₀ (c * a)) = 0 := by
        have hneg : ∀ c : F, star (ψ₀ (c * a)) = mulShiftAddChar ψ₀ (-a) c := fun c => by
          rw [star_addChar_eq_neg]
          change ψ₀ (-(c * a)) = ψ₀ (-a * c)
          ring_nf
        simp_rw [hneg]
        exact sum_addChar_eq_zero (mulShiftAddChar_ne_one hψ₀ (neg_ne_zero.mpr ha))
      rw [hsum_c, mul_zero]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  rw [hlhs] at hrhs
  exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hrhs.symm

private theorem sum_mulShiftAddChar_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ψ₀ : AddChar F ℂ} (hψ₀ : ψ₀ ≠ 1) (a : F) :
    ∑ c : F, ψ₀ (c * a) = if a = 0 then (Fintype.card F : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [AddChar.map_zero_eq_one]
  · simp only [ha, ↓reduceIte]
    have heq : ∀ c : F, ψ₀ (c * a) = mulShiftAddChar ψ₀ a c := fun c => by
      change ψ₀ (c * a) = ψ₀ (a * c); rw [mul_comm]
    simp_rw [heq]
    exact sum_addChar_eq_zero (mulShiftAddChar_ne_one hψ₀ ha)

private theorem ite_eq_zero_eq_inv_card_mul_sum_addChar {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (a : F) :
    (if a = 0 then (1 : ℂ) else 0) = (Fintype.card F : ℂ)⁻¹ * ∑ c : F, ψ (c * a) := by
  rw [sum_mulShiftAddChar_eq hψ a]
  by_cases ha : a = 0
  · subst ha
    simp only [↓reduceIte]
    exact (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).symm
  · simp [ha]

private theorem sum_addChar_dotProduct_eq_zero {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {α : ι → F} (hα : α ≠ 0) :
    ∑ x : ι → F, ψ (∑ i : ι, α i * x i) = 0 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hα
  have hprod : ∑ x : ι → F, ψ (∑ i : ι, α i * x i) =
      ∏ i : ι, ∑ t : F, ψ (α i * t) := by
    have hterm : ∀ x : ι → F, ψ (∑ i : ι, α i * x i) = ∏ i : ι, ψ (α i * x i) := fun x =>
      addChar_map_sum ψ Finset.univ (fun i => α i * x i)
    simp_rw [hterm]
    exact (Fintype.prod_sum fun i t => ψ (α i * t)).symm
  rw [hprod]
  refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
  exact sum_addChar_eq_zero (mulShiftAddChar_ne_one hψ hi₀)

private theorem zmod_stdAddChar_ne_one (p : ℕ) [Fact p.Prime] :
    (ZMod.stdAddChar : AddChar (ZMod p) ℂ) ≠ 1 := by
  rw [addChar_ne_one_iff]
  refine ⟨1, ?_⟩
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h1ne : (1 : ZMod p) ≠ 0 := one_ne_zero
  intro h1
  have hsum : ∑ a : ZMod p, (ZMod.stdAddChar : AddChar (ZMod p) ℂ) a = (p : ℂ) := by
    have hall : ∀ a : ZMod p, (ZMod.stdAddChar : AddChar (ZMod p) ℂ) a = 1 := fun a => by
      have ha : a = a.val • (1 : ZMod p) := by simp
      rw [ha, AddChar.map_nsmul_eq_pow, h1, one_pow]
    simp [hall, ZMod.card]
  have hsum0 : ∑ a : ZMod p, (ZMod.stdAddChar : AddChar (ZMod p) ℂ) a = 0 := by
    have h := Cslib.Fourier.sum_zmodPiChar (ι := Unit) (r := p) (fun _ => 1)
    have hne : (fun _ : Unit => (1 : ZMod p)) ≠ 0 := fun h0 =>
      h1ne (congrFun h0 ())
    rw [ite_eq_right hne] at h
    let heqv : (Unit → ZMod p) ≃ ZMod p := Equiv.funUnique Unit (ZMod p)
    rw [← h]
    refine (Fintype.sum_equiv heqv _ _ fun f => ?_).symm
    simp only [Cslib.Fourier.zmodPiChar_apply, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, one_mul]
    rfl
  rw [hsum0] at hsum
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact hp0 hsum.symm

private theorem exists_nontrivial_addChar (F : Type*) [Field F] [Finite F] :
    ∃ ψ₀ : AddChar F ℂ, ψ₀ ≠ 1 := by
  cases nonempty_fintype F
  let p := ringChar F
  have : CharP F p := ringChar.charP F
  have hp_ne : p ≠ 0 := CharP.ringChar_ne_zero_of_finite F
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero F p).resolve_right hp_ne⟩
  let : Algebra (ZMod p) F := ZMod.algebra F p
  let b := Module.finBasis (ZMod p) F
  have hpos : 0 < Module.finrank (ZMod p) F := Module.finrank_pos
  let i₀ : Fin (Module.finrank (ZMod p) F) := ⟨0, hpos⟩
  let ψ₀ : AddChar F ℂ :=
    { toFun := fun a => ZMod.stdAddChar (b.repr a i₀)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by rw [map_add, Finsupp.add_apply, AddChar.map_add_eq_mul] }
  refine ⟨ψ₀, ?_⟩
  obtain ⟨t, ht⟩ := addChar_ne_one_iff.mp (zmod_stdAddChar_ne_one p)
  rw [addChar_ne_one_iff]
  refine ⟨t • b i₀, ?_⟩
  change ZMod.stdAddChar (b.repr (t • b i₀) i₀) ≠ 1
  simpa using ht

/-- Single-character sufficiency for `IsFieldSmallBias F ε D` (`ψ₀ ≠ 1`). -/
theorem isFieldSmallBias_of_single_addChar {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] {ψ₀ : AddChar F ℂ} (hψ₀ : ψ₀ ≠ 1) {ε : ℝ} {D : PMF (ι → F)}
    (h : ∀ α : ι → F, α ≠ 0 → ‖∑ x : ι → F, ((D x).toReal : ℂ) * ψ₀ (∑ i, α i * x i)‖ ≤ ε) :
    IsFieldSmallBias F ε D := by
  intro ψ hψ α hα
  obtain ⟨c, rfl⟩ := exists_addChar_eq_mulShift hψ₀ ψ
  have hc : c ≠ 0 := by
    intro h0
    subst h0
    apply hψ
    ext a
    simp [mulShiftAddChar]
  have hcα : (fun i => c * α i) ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hα
    intro h0
    exact mul_ne_zero hc hi₀ (congrFun h0 i₀)
  have heq : ∀ x : ι → F, mulShiftAddChar ψ₀ c (∑ i : ι, α i * x i) =
      ψ₀ (∑ i : ι, (c * α i) * x i) := fun x => by
    change ψ₀ (c * ∑ i : ι, α i * x i) = _
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [heq]
  exact h (fun i => c * α i) hcα

/-- Prime-field equivalence `IsFieldSmallBias (ZMod p) ε D ↔ IsModSmallBias p ε D`. -/
theorem isFieldSmallBias_iff_isModSmallBias {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℕ) [Fact p.Prime] (ε : ℝ) (D : PMF (ι → ZMod p)) :
    IsFieldSmallBias (ZMod p) ε D ↔ IsModSmallBias p ε D := by
  have hzmod : ∀ (α x : ι → ZMod p),
      Cslib.Fourier.zmodPiChar α x = (ZMod.stdAddChar : AddChar (ZMod p) ℂ) (∑ i : ι, α i * x i) :=
    Cslib.Fourier.zmodPiChar_apply
  constructor
  · intro h α hα
    simpa only [hzmod] using h ZMod.stdAddChar (zmod_stdAddChar_ne_one p) α hα
  · intro h
    refine isFieldSmallBias_of_single_addChar (zmod_stdAddChar_ne_one p) fun α hα => ?_
    simpa only [hzmod] using h α hα

/-- Small-bias bound `(n - 1) / |E|` for `poweringField`. -/
theorem isFieldSmallBias_poweringField {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {s : ℕ} (coords : E ≃ₗ[F] (Fin s → F)) (n : ℕ) :
    IsFieldSmallBias F (((n - 1 : ℕ) : ℝ) / (Fintype.card E : ℝ))
      ((PMF.uniformOfFintype (E × E)).map (poweringField coords n)) := by
  classical
  intro ψ hψ α hα
  have hE_pos : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
  have hE_ne : (Fintype.card E : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sum_map_mul_complex]
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Complex.ofReal_inv, Complex.ofReal_natCast, ← Finset.mul_sum]
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mul_inv]
  let β : Fin n → E := fun i => algebraMap F E (α i)
  have hdot (x y : E) :
      ∑ i : Fin n, α i * poweringField coords n (x, y) i =
        ∑ j : Fin s, coords (∑ i : Fin n, β i * x ^ i.val) j * coords y j := by
    have hpoly : (∑ i : Fin n, β i * x ^ i.val) = ∑ i : Fin n, α i • x ^ i.val :=
      Finset.sum_congr rfl fun i _ => (Algebra.smul_def (α i) (x ^ i.val)).symm
    rw [hpoly, map_sum]
    simp_rw [poweringField, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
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
      have hne : coords (∑ i : Fin n, β i * x ^ i.val) ≠ 0 := by
        rwa [ne_eq, map_eq_zero_iff coords coords.injective]
      exact sum_addChar_dotProduct_eq_zero hψ hne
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

private theorem totalDegree_X_le {ι F : Type*} [CommRing F] (i : ι) :
    (MvPolynomial.X i : MvPolynomial ι F).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)

private theorem totalDegree_aeval_X_add_C_le {ι F : Type*} [CommRing F]
    (w : ι → F) (Q : MvPolynomial ι F) :
    (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (w i)) Q).totalDegree ≤
      Q.totalDegree := by
  classical
  have hmon : ∀ (s : ι →₀ ℕ),
      (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (w i))
        (MvPolynomial.monomial s (1 : F))).totalDegree ≤ s.sum fun _ e => e := by
    intro s
    induction s using Finsupp.induction with
    | zero => simp
    | single_add i e s hi he ih =>
      have hmul : MvPolynomial.monomial (Finsupp.single i e + s) (1 : F) =
          MvPolynomial.X i ^ e * MvPolynomial.monomial s 1 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hmul, map_mul, map_pow, MvPolynomial.aeval_X]
      have hlin :
          (MvPolynomial.X i + MvPolynomial.C (w i) : MvPolynomial ι F).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_add _ _).trans (max_le (totalDegree_X_le i) (by simp))
      have hpow : ((MvPolynomial.X i + MvPolynomial.C (w i)) ^ e).totalDegree ≤ e :=
        (MvPolynomial.totalDegree_pow _ e).trans (by
          calc e * (MvPolynomial.X i + MvPolynomial.C (w i)).totalDegree ≤ e * 1 :=
                Nat.mul_le_mul_left e hlin
            _ = e := mul_one e)
      refine (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add hpow ih).trans ?_)
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl]
  conv_lhs => rw [Q.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs => ?_
  rw [← mul_one (Q.coeff s), ← MvPolynomial.C_mul_monomial, map_mul, MvPolynomial.aeval_C]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hC : (algebraMap F (MvPolynomial ι F) (Q.coeff s)).totalDegree = 0 :=
    MvPolynomial.totalDegree_C _
  rw [hC, zero_add]
  exact (hmon s).trans (MvPolynomial.le_totalDegree hs)

private theorem totalDegree_shift_sub_le {ι F : Type*} [CommRing F]
    (w : ι → F) (Q : MvPolynomial ι F) :
    (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (w i)) Q - Q).totalDegree ≤
      Q.totalDegree - 1 := by
  classical
  have hmon : ∀ (s : ι →₀ ℕ),
      (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (w i))
        (MvPolynomial.monomial s (1 : F)) - MvPolynomial.monomial s 1).totalDegree ≤
        (s.sum fun _ e => e) - 1 := by
    intro s
    induction s using Finsupp.induction with
    | zero => simp
    | single_add i e s hi he ih =>
      have hsum_eq : (Finsupp.single i e + s).sum (fun _ k => k) = e + s.sum (fun _ k => k) := by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl]
      rw [hsum_eq]
      have hmul : MvPolynomial.monomial (Finsupp.single i e + s) (1 : F) =
          MvPolynomial.X i ^ e * MvPolynomial.monomial s 1 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hmul, map_mul, map_pow, MvPolynomial.aeval_X]
      let A : MvPolynomial ι F := (MvPolynomial.X i + MvPolynomial.C (w i)) ^ e
      let B : MvPolynomial ι F := MvPolynomial.X i ^ e
      let C₁ : MvPolynomial ι F :=
        MvPolynomial.aeval (fun j => MvPolynomial.X j + MvPolynomial.C (w j))
          (MvPolynomial.monomial s (1 : F))
      let D₁ : MvPolynomial ι F := MvPolynomial.monomial s (1 : F)
      have hdecomp : A * C₁ - B * D₁ = (A - B) * C₁ + B * (C₁ - D₁) := by ring
      change (A * C₁ - B * D₁).totalDegree ≤ e + (s.sum fun _ k => k) - 1
      rw [hdecomp]
      have hAB : (A - B).totalDegree ≤ e - 1 := by
        change ((MvPolynomial.X i + MvPolynomial.C (w i)) ^ e - MvPolynomial.X i ^ e).totalDegree
          ≤ e - 1
        clear hdecomp A B C₁ D₁ ih hmul hsum_eq hi s he
        induction e with
        | zero => simp
        | succ k ihk =>
          have hstep : (MvPolynomial.X i + MvPolynomial.C (w i)) ^ (k + 1) -
              MvPolynomial.X i ^ (k + 1) =
              ((MvPolynomial.X i + MvPolynomial.C (w i)) ^ k - MvPolynomial.X i ^ k) *
                (MvPolynomial.X i + MvPolynomial.C (w i)) +
              MvPolynomial.X i ^ k * MvPolynomial.C (w i) := by
            rw [pow_succ, pow_succ]; ring
          rw [hstep]
          refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
          · by_cases hk0 : k = 0
            · subst hk0; simp
            · have hlin :
                  (MvPolynomial.X i + MvPolynomial.C (w i) : MvPolynomial ι F).totalDegree ≤ 1 :=
                (MvPolynomial.totalDegree_add _ _).trans (max_le (totalDegree_X_le i) (by simp))
              exact (MvPolynomial.totalDegree_mul _ _).trans
                ((Nat.add_le_add ihk hlin).trans (by omega))
          · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            rw [MvPolynomial.totalDegree_C, add_zero]
            exact (MvPolynomial.totalDegree_pow _ k).trans
              ((Nat.mul_le_mul_left k (totalDegree_X_le i)).trans (by omega))
      have hC₁ : C₁.totalDegree ≤ s.sum fun _ k => k :=
        (totalDegree_aeval_X_add_C_le w _).trans (MvPolynomial.totalDegree_monomial_le s 1)
      have hB : B.totalDegree ≤ e :=
        (MvPolynomial.totalDegree_pow _ e).trans
          ((Nat.mul_le_mul_left e (totalDegree_X_le i)).trans (by omega))
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have := Nat.add_le_add hAB hC₁
        have he1 : 1 ≤ e := Nat.pos_of_ne_zero he
        omega
      · by_cases hs0 : s = 0
        · subst hs0
          simp [C₁, D₁]
        · have hspos : 1 ≤ s.sum fun _ k => k := by
            obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hs0
            have hge : s j ≤ s.sum fun _ k => k :=
              Finset.single_le_sum (f := fun j => s j) (fun _ _ => Nat.zero_le _) hj
            have hpos : 0 < s j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
            omega
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have hCD : (C₁ - D₁).totalDegree ≤ (s.sum fun _ k => k) - 1 := ih
          have := Nat.add_le_add hB hCD
          omega
  conv_lhs => rw [Q.as_sum, map_sum, ← Finset.sum_sub_distrib]
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs => ?_
  rw [← mul_one (Q.coeff s), ← MvPolynomial.C_mul_monomial, map_mul, MvPolynomial.aeval_C,
    show algebraMap F (MvPolynomial ι F) (Q.coeff s) = MvPolynomial.C (Q.coeff s) from rfl,
    ← mul_sub]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (hmon s).trans (Nat.sub_le_sub_right (MvPolynomial.le_totalDegree hs) 1)

private theorem eval_degree_le_one_eq_affine {ι F : Type*} [Fintype ι] [CommRing F]
    {Q : MvPolynomial ι F} (hQ : Q.totalDegree ≤ 1) :
    ∃ (c₀ : F) (α : ι → F), ∀ x : ι → F, MvPolynomial.eval x Q = c₀ + ∑ i : ι, α i * x i := by
  classical
  refine ⟨Q.coeff 0, fun i => Q.coeff (Finsupp.single i 1), fun x => ?_⟩
  conv_lhs => rw [Q.as_sum, map_sum]
  have hsub : Q.support ⊆ insert 0 (Finset.univ.image fun i : ι => Finsupp.single i 1) := by
    intro s hs
    have hsum : (s.sum fun _ e => e) ≤ 1 := (MvPolynomial.le_totalDegree hs).trans hQ
    by_cases hs0 : s = 0
    · exact Finset.mem_insert.mpr (Or.inl hs0)
    · refine Finset.mem_insert.mpr (Or.inr ?_)
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hs0
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
      ext j
      by_cases hij : j = i
      · subst hij
        have hpos : 1 ≤ s j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        have hle : s j ≤ 1 := (Finset.single_le_sum (f := fun k => s k)
          (fun _ _ => Nat.zero_le _) hi).trans hsum
        rw [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne hij]
        by_contra hne
        have hj : j ∈ s.support := Finsupp.mem_support_iff.mpr (Ne.symm hne)
        have hpair : ({i, j} : Finset ι) ⊆ s.support := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> assumption
        have h2 : s i + s j ≤ s.sum fun _ e => e := by
          rw [← Finset.sum_pair (Ne.symm hij)]
          exact Finset.sum_le_sum_of_subset hpair
        have hi_pos : 1 ≤ s i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        have hj_pos : 1 ≤ s j := Nat.pos_of_ne_zero (Ne.symm hne)
        omega
  have hsum_eq : ∑ s ∈ Q.support, MvPolynomial.eval x (MvPolynomial.monomial s (Q.coeff s)) =
      ∑ s ∈ insert 0 (Finset.univ.image fun i : ι => Finsupp.single i 1),
        MvPolynomial.eval x (MvPolynomial.monomial s (Q.coeff s)) := by
    refine Finset.sum_subset hsub fun s _ hns => ?_
    rw [MvPolynomial.notMem_support_iff.mp hns, map_zero, map_zero]
  rw [hsum_eq, Finset.sum_insert]
  · simp only [MvPolynomial.eval_monomial, Finsupp.prod_zero_index, mul_one]
    congr 1
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun i _ => by simp
    · intro a _ b _ hab
      by_contra hne
      have := congrArg (fun f : ι →₀ ℕ => f a) hab
      simp [Finsupp.single_eq_of_ne hne] at this
  · intro h0
    rcases Finset.mem_image.mp h0 with ⟨i, _, hi⟩
    have := congrArg (fun f : ι →₀ ℕ => f i) hi
    simp at this

private theorem sum_pure_mul_complex {α : Type*} [Fintype α] (a : α) (g : α → ℂ) :
    ∑ u : α, (((PMF.pure a) u).toReal : ℂ) * g u = g a := by
  classical
  rw [Finset.sum_eq_single a]
  · simp [PMF.pure_apply]
  · intro u _ hua
    simp [PMF.pure_apply, hua]
  · intro h; exact absurd (Finset.mem_univ a) h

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
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    have ih := sum_modSumDist_peel_last_complex e (fun j : Fin (k + 1) => X j.succ)
      (fun y => f (e x + y))
    have hlhs : ∑ y : G, ((modSumDist (fun j : Fin (k + 1) => X j.succ) y).toReal : ℂ) *
        f (e (x + y)) =
        ∑ y : G, ((modSumDist (fun j : Fin (k + 1) => X j.succ) y).toReal : ℂ) *
          f (e x + e y) := by
      refine Finset.sum_congr rfl fun y _ => by rw [e.map_add]
    rw [hlhs, ih, sum_modBindAdd_mul_complex]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun v _ => by rw [add_assoc, Fin.succ_last]

private theorem eval_aeval_X_add_C {ι F : Type*} [CommRing F] (y z : ι → F)
    (Q : MvPolynomial ι F) :
    MvPolynomial.eval y
        (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (z i)) Q) =
      MvPolynomial.eval (y + z) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, map_add, MvPolynomial.eval_X,
      MvPolynomial.eval_C, hp, Pi.add_apply]

/-- All-finite-field sum-of-`d`-small-bias PRG fooling degree-`≤ d` polynomials, extending
[Viola2009, §1.1, Theorem 2] from `𝔽₂` to arbitrary finite fields (arbitrary-field extension
locator not verified against primary PDF). -/
theorem viola_sum_fools_mvPolynomial_addChar {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] {d : ℕ} (hd : 1 ≤ d) (X : Fin d → PMF (ι → F)) {ε : ℝ} (hε : 0 ≤ ε)
    (hX : ∀ j : Fin d, IsFieldSmallBias F ε (X j))
    {P : MvPolynomial ι F} (hP : P.totalDegree ≤ d) (ψ : AddChar F ℂ) :
    ‖(∑ x : ι → F, ((modSumDist X x).toReal : ℂ) * ψ (MvPolynomial.eval x P)) -
        (Fintype.card (ι → F) : ℂ)⁻¹ * ∑ u : ι → F, ψ (MvPolynomial.eval u P)‖ ≤
      16 * ε ^ ((1 / 2 : ℝ) ^ (d - 1)) := by
  classical
  by_cases hε1 : 1 < ε
  · have h1 : ‖∑ x : ι → F, ((modSumDist X x).toReal : ℂ) * ψ (MvPolynomial.eval x P)‖ ≤ 1 := by
      calc ‖∑ x : ι → F, ((modSumDist X x).toReal : ℂ) * ψ (MvPolynomial.eval x P)‖
          ≤ ∑ x : ι → F, ‖((modSumDist X x).toReal : ℂ) * ψ (MvPolynomial.eval x P)‖ :=
            norm_sum_le _ _
        _ = ∑ x : ι → F, (modSumDist X x).toReal := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
              norm_addChar_eq_one, mul_one]
        _ = 1 := Cslib.Probability.PMF.sum_toReal _
    have h2 : ‖(Fintype.card (ι → F) : ℂ)⁻¹ * ∑ u : ι → F, ψ (MvPolynomial.eval u P)‖ ≤ 1 := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hcard_pos : (0 : ℝ) < Fintype.card (ι → F) := Nat.cast_pos.mpr Fintype.card_pos
      calc (Fintype.card (ι → F) : ℝ)⁻¹ * ‖∑ u : ι → F, ψ (MvPolynomial.eval u P)‖
          ≤ (Fintype.card (ι → F) : ℝ)⁻¹ * ∑ u : ι → F, ‖ψ (MvPolynomial.eval u P)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ = (Fintype.card (ι → F) : ℝ)⁻¹ * (Fintype.card (ι → F) : ℝ) := by
            simp_rw [norm_addChar_eq_one]
            simp
        _ = 1 := inv_mul_cancel₀ hcard_pos.ne'
    have hrpow : (1 : ℝ) ≤ ε ^ ((1 / 2 : ℝ) ^ (d - 1)) :=
      Real.one_le_rpow hε1.le (by positivity)
    have htri := norm_sub_le
      (∑ x : ι → F, ((modSumDist X x).toReal : ℂ) * ψ (MvPolynomial.eval x P))
      ((Fintype.card (ι → F) : ℂ)⁻¹ * ∑ u : ι → F, ψ (MvPolynomial.eval u P))
    linarith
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
      map_add' := fun x₁ x₂ => funext fun ⟨i, j⟩ => by simp }
  obtain ⟨ψ₀, hψ₀⟩ := exists_nontrivial_addChar F
  have hsmall_map : ∀ (D : PMF (ι → F)), IsFieldSmallBias F ε D →
      IsModSmallBias p ε (D.map eProd) := by
    intro D hD β hβ
    have hchar_i : ∀ i : ι, ∃ a : F,
        ∀ u : F, ZMod.stdAddChar (∑ j : Fin s, β (i, j) * eF u j) = ψ₀ (a * u) := by
      intro i
      let χi : AddChar F ℂ :=
        { toFun := fun u => ZMod.stdAddChar (∑ j : Fin s, β (i, j) * eF u j)
          map_zero_eq_one' := by simp
          map_add_eq_mul' := fun u₁ u₂ => by
            rw [← AddChar.map_add_eq_mul]
            congr 1
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by simp [mul_add] }
      obtain ⟨a, ha⟩ := exists_addChar_eq_mulShift hψ₀ χi
      exact ⟨a, fun u => congrArg (fun f : AddChar F ℂ => f u) ha⟩
    choose α hα_eq using hchar_i
    have hα_ne : α ≠ 0 := by
      obtain ⟨⟨i₀, j₀⟩, hij⟩ := Function.ne_iff.mp hβ
      intro h0
      have hi₀ : α i₀ = 0 := congrFun h0 i₀
      have hstd_ne : (ZMod.stdAddChar : AddChar (ZMod p) ℂ) (β (i₀, j₀)) ≠ 1 := by
        obtain ⟨t, ht⟩ := addChar_ne_one_iff.mp (zmod_stdAddChar_ne_one p)
        intro h1
        apply ht
        have hmul : ((β (i₀, j₀))⁻¹ * t).val • β (i₀, j₀) = t := by
          rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm, ← mul_assoc, mul_inv_cancel₀ hij,
            one_mul]
        rw [← hmul, AddChar.map_nsmul_eq_pow, h1, one_pow]
      have hval := hα_eq i₀ (eF.symm (Pi.single j₀ 1))
      rw [hi₀, zero_mul, AddChar.map_zero_eq_one] at hval
      have heval : ∑ j : Fin s, β (i₀, j) * eF (eF.symm (Pi.single j₀ 1)) j = β (i₀, j₀) := by
        simp [Pi.single_apply]
      rw [heval] at hval
      exact hstd_ne hval
    rw [sum_map_mul_complex]
    have hchi : ∀ x : ι → F, Cslib.Fourier.zmodPiChar β (eProd x) = ψ₀ (∑ i : ι, α i * x i) :=
      fun x => by
        simp only [Cslib.Fourier.zmodPiChar_apply, eProd, AddEquiv.coe_mk, Equiv.coe_fn_mk,
          Fintype.sum_prod_type]
        rw [addChar_map_sum, addChar_map_sum]
        refine Finset.prod_congr rfl fun i _ => hα_eq i (x i)
    simp_rw [hchi]
    exact hD ψ₀ hψ₀ α hα_ne
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  let ℱ : Fin (k + 1) → Set ((ι × Fin s → ZMod p) → ℂ) := fun t =>
    {F_fn | ∃ Q : MvPolynomial ι F, Q.totalDegree ≤ t.val + 1 ∧
      ∀ y, F_fn y = ψ (MvPolynomial.eval (eProd.symm y) Q)}
  have hnorm : ∀ t F_fn, F_fn ∈ ℱ t → ∀ y, ‖F_fn y‖ = 1 := by
    rintro t F_fn ⟨Q, _, hQ⟩ y
    rw [hQ y]
    exact norm_addChar_eq_one ψ _
  have hshift : ∀ t F_fn, F_fn ∈ ℱ t → ∀ z, (fun y => F_fn (z + y)) ∈ ℱ t := by
    rintro t F_fn ⟨Q, hQdeg, hQ⟩ z
    refine ⟨MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (eProd.symm z i)) Q,
      (totalDegree_aeval_X_add_C_le _ Q).trans hQdeg, fun y => ?_⟩
    dsimp only
    rw [hQ (z + y), eProd.symm.map_add, add_comm (eProd.symm z), eval_aeval_X_add_C]
  have hderiv : ∀ (t : Fin k) F_fn, F_fn ∈ ℱ t.succ → ∀ z,
      (fun y => F_fn (y + z) * star (F_fn y)) ∈ ℱ t.castSucc := by
    rintro t F_fn ⟨Q, hQdeg, hQ⟩ z
    refine ⟨MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (eProd.symm z i)) Q - Q,
      (totalDegree_shift_sub_le _ Q).trans (by dsimp at hQdeg ⊢; omega), fun y => ?_⟩
    dsimp only
    rw [hQ (y + z), hQ y, star_addChar_eq_neg, ← AddChar.map_add_eq_mul, eProd.symm.map_add,
      map_sub, eval_aeval_X_add_C, sub_eq_add_neg]
  have hY : ∀ F_fn ∈ ℱ 0, FoolsPhase ((X (Fin.last k)).map eProd) (16 * ε) F_fn := by
    rintro F_fn ⟨Q, hQdeg, hQ⟩
    obtain ⟨c₀, α, haff⟩ := eval_degree_le_one_eq_affine hQdeg
    rw [FoolsPhase, sum_map_mul_complex]
    have hfun : ∀ x : ι → F, F_fn (eProd x) = ψ c₀ * ψ (∑ i : ι, α i * x i) := fun x => by
      rw [hQ (eProd x), eProd.symm_apply_apply, haff x, AddChar.map_add_eq_mul]
    simp_rw [hfun]
    have hcard_eq : Fintype.card (ι × Fin s → ZMod p) = Fintype.card (ι → F) :=
      (Fintype.card_congr eProd.toEquiv).symm
    have hsum_u : ∑ u : ι × Fin s → ZMod p, F_fn u =
        ψ c₀ * ∑ x : ι → F, ψ (∑ i : ι, α i * x i) := by
      rw [← Fintype.sum_equiv eProd.toEquiv (fun x => F_fn (eProd x)) F_fn (fun _ => rfl)]
      simp_rw [hfun, ← Finset.mul_sum]
    rw [hcard_eq, hsum_u]
    by_cases htriv : ψ = 1 ∨ α = 0
    · have h1 : ∀ x : ι → F, ψ (∑ i : ι, α i * x i) = 1 := fun x => by
        rcases htriv with rfl | rfl
        · rfl
        · simp [AddChar.map_zero_eq_one]
      simp_rw [h1, mul_one]
      rw [← Finset.sum_mul, show ∑ x : ι → F, ((X (Fin.last k) x).toReal : ℂ) = 1 by
          exact_mod_cast Cslib.Probability.PMF.sum_toReal _, one_mul, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, mul_comm (ψ c₀), ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul, sub_self, norm_zero]
      linarith
    · push Not at htriv
      rw [sum_addChar_dotProduct_eq_zero htriv.left htriv.right, mul_zero, mul_zero, sub_zero]
      have hpull : ∑ x : ι → F, ((X (Fin.last k) x).toReal : ℂ) *
          (ψ c₀ * ψ (∑ i : ι, α i * x i)) =
          ψ c₀ * ∑ x : ι → F, ((X (Fin.last k) x).toReal : ℂ) * ψ (∑ i : ι, α i * x i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hpull, norm_mul, norm_addChar_eq_one, one_mul]
      exact (hX (Fin.last k) ψ htriv.left α htriv.right).trans (by linarith)
  have hmain := viola_iter_foolsPhase k ℱ hnorm hshift hderiv
    ((X (Fin.last k)).map eProd) (fun j : Fin k => (X j.castSucc).map eProd) hε hε1 hY
    (fun j => hsmall_map (X j.castSucc) (hX j.castSucc))
    (fun y => ψ (MvPolynomial.eval (eProd.symm y) P))
    ⟨P, by simpa using hP, fun _ => rfl⟩
  rw [FoolsPhase] at hmain
  have hpeel := sum_modSumDist_peel_last_complex eProd X
    (fun y => ψ (MvPolynomial.eval (eProd.symm y) P))
  have hsimp_x : ∀ x : ι → F, eProd.symm (eProd x) = x := fun x =>
    eProd.symm_apply_apply x
  simp only [hsimp_x] at hpeel
  have hcard_eq : Fintype.card (ι × Fin s → ZMod p) = Fintype.card (ι → F) :=
    (Fintype.card_congr eProd.toEquiv).symm
  have hsum_u : ∑ y : ι × Fin s → ZMod p, ψ (MvPolynomial.eval (eProd.symm y) P) =
      ∑ u : ι → F, ψ (MvPolynomial.eval u P) :=
    Fintype.sum_equiv eProd.symm.toEquiv _ _ fun _ => rfl
  rw [← hpeel, hcard_eq, hsum_u] at hmain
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
  refine ⟨h1, fun hε1 => h1.mono ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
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
  obtain ⟨ψ₀, hψ₀⟩ := exists_nontrivial_addChar F
  set q := Fintype.card F
  have hq_ge : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_neC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let p₁ : PMF F := (modSumDist X).map fun x => MvPolynomial.eval x P
  let p₂ : PMF F := (PMF.uniformOfFintype (ι → F)).map fun u => MvPolynomial.eval u P
  let Δ : F → ℂ := fun c =>
    (∑ x : ι → F, ((modSumDist X x).toReal : ℂ) * mulShiftAddChar ψ₀ c (MvPolynomial.eval x P)) -
      (Fintype.card (ι → F) : ℂ)⁻¹ *
        ∑ u : ι → F, mulShiftAddChar ψ₀ c (MvPolynomial.eval u P)
  have hΔ_le : ∀ c : F, ‖Δ c‖ ≤ 16 * ε ^ ((1 / 2 : ℝ) ^ (d - 1)) := fun c =>
    viola_sum_fools_mvPolynomial_addChar hd X hε hX hP (mulShiftAddChar ψ₀ c)
  have hΔ_zero : Δ 0 = 0 := by
    have h1 : ∀ y : F, mulShiftAddChar ψ₀ 0 y = 1 := fun y => by
      change ψ₀ (0 * y) = 1; simp
    simp only [Δ, h1, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [show ∑ x : ι → F, ((modSumDist X x).toReal : ℂ) = 1 by
        exact_mod_cast Cslib.Probability.PMF.sum_toReal _,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), sub_self]
  have hp₁_apply (a : F) : (p₁ a).toReal =
      ∑ x : ι → F, (modSumDist X x).toReal * (if MvPolynomial.eval x P = a then 1 else 0) := by
    have h := Cslib.Probability.PMF.sum_map_mul (modSumDist X) (fun x => MvPolynomial.eval x P)
      (fun y => if y = a then (1 : ℝ) else 0)
    simpa only [p₁, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] using h
  have hp₂_apply (a : F) : (p₂ a).toReal =
      (Fintype.card (ι → F) : ℝ)⁻¹ *
        ∑ u : ι → F, (if MvPolynomial.eval u P = a then (1 : ℝ) else 0) := by
    have h := Cslib.Probability.PMF.sum_map_mul (PMF.uniformOfFintype (ι → F))
      (fun u => MvPolynomial.eval u P) (fun y => if y = a then (1 : ℝ) else 0)
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    rw [show p₂ a = ((PMF.uniformOfFintype (ι → F)).map fun u => MvPolynomial.eval u P) a from rfl,
      h]
    simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
  have hf_inv (a : F) : (((p₁ a).toReal - (p₂ a).toReal : ℝ) : ℂ) =
      (q : ℂ)⁻¹ * ∑ c ∈ Finset.univ.erase (0 : F), ψ₀ (-(c * a)) * Δ c := by
    have hind : ∀ y : F, (if y = a then (1 : ℂ) else 0) =
        (q : ℂ)⁻¹ * ∑ c : F, ψ₀ (-(c * a)) * mulShiftAddChar ψ₀ c y := fun y => by
      have hterm : ∀ c : F, ψ₀ (-(c * a)) * mulShiftAddChar ψ₀ c y = ψ₀ (c * (y - a)) := fun c => by
        change ψ₀ (-(c * a)) * ψ₀ (c * y) = ψ₀ (c * (y - a))
        rw [← AddChar.map_add_eq_mul]
        congr 1; ring
      simp_rw [hterm]
      simpa only [sub_eq_zero] using ite_eq_zero_eq_inv_card_mul_sum_addChar hψ₀ (y - a)
    have hsum_ind (w : (ι → F) → ℂ) :
        ∑ x : ι → F, w x * (if MvPolynomial.eval x P = a then (1 : ℂ) else 0) =
          (q : ℂ)⁻¹ * ∑ c : F, ψ₀ (-(c * a)) *
            ∑ x : ι → F, w x * mulShiftAddChar ψ₀ c (MvPolynomial.eval x P) := by
      simp_rw [hind (MvPolynomial.eval _ P), Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => by ring
    have h1 : ((p₁ a).toReal : ℂ) =
        (q : ℂ)⁻¹ * ∑ c : F, ψ₀ (-(c * a)) *
          ∑ x : ι → F, ((modSumDist X x).toReal : ℂ) *
            mulShiftAddChar ψ₀ c (MvPolynomial.eval x P) := by
      rw [hp₁_apply a]
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite ((↑) : ℝ → ℂ),
        Complex.ofReal_one, Complex.ofReal_zero]
      exact hsum_ind fun x => ((modSumDist X x).toReal : ℂ)
    have h2 : ((p₂ a).toReal : ℂ) =
        (q : ℂ)⁻¹ * ∑ c : F, ψ₀ (-(c * a)) *
          ((Fintype.card (ι → F) : ℂ)⁻¹ *
            ∑ u : ι → F, mulShiftAddChar ψ₀ c (MvPolynomial.eval u P)) := by
      rw [hp₂_apply a]
      simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
        Complex.ofReal_sum, apply_ite ((↑) : ℝ → ℂ), Complex.ofReal_one, Complex.ofReal_zero,
        Finset.mul_sum]
      simpa only [Finset.mul_sum] using hsum_ind fun _ => (Fintype.card (ι → F) : ℂ)⁻¹
    rw [Complex.ofReal_sub, h1, h2, ← mul_sub, ← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
    have hsub_term : ∀ c : F,
        ψ₀ (-(c * a)) * (∑ x : ι → F, ((modSumDist X x).toReal : ℂ) *
            mulShiftAddChar ψ₀ c (MvPolynomial.eval x P)) -
          ψ₀ (-(c * a)) * ((Fintype.card (ι → F) : ℂ)⁻¹ *
            ∑ u : ι → F, mulShiftAddChar ψ₀ c (MvPolynomial.eval u P)) =
          ψ₀ (-(c * a)) * Δ c := fun c => by simp only [Δ, mul_sub]
    simp_rw [hsub_term, hΔ_zero, mul_zero, zero_add]
  have hcard_erase : ((Finset.univ.erase (0 : F)).card : ℝ) = (q : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
    change ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  constructor
  · intro a
    rw [← hp₁_apply a, ← hp₂_apply a]
    have hnorm : |(p₁ a).toReal - (p₂ a).toReal| =
        ‖(((p₁ a).toReal - (p₂ a).toReal : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, hf_inv a, norm_mul, norm_inv, Complex.norm_natCast]
    calc (q : ℝ)⁻¹ * ‖∑ c ∈ Finset.univ.erase (0 : F), ψ₀ (-(c * a)) * Δ c‖
        ≤ (q : ℝ)⁻¹ * ∑ c ∈ Finset.univ.erase (0 : F), ‖ψ₀ (-(c * a)) * Δ c‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (q : ℝ)⁻¹ * ∑ _c ∈ Finset.univ.erase (0 : F), (16 * ε ^ ((1 / 2 : ℝ) ^ (d - 1))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) (by positivity)
          rw [norm_mul, norm_addChar_eq_one, one_mul]
          exact hΔ_le c
      _ = (q : ℝ)⁻¹ * (((q : ℝ) - 1) * (16 * ε ^ ((1 / 2 : ℝ) ^ (d - 1)))) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_erase]
      _ = 16 * (1 - 1 / (q : ℝ)) * ε ^ ((1 / 2 : ℝ) ^ (d - 1)) := by
          field_simp [hq_pos.ne']
  · rw [Cslib.Probability.PMF.dist_eq]
    have hparseval : ∑ a : F, ((p₁ a).toReal - (p₂ a).toReal) ^ 2 =
        (q : ℝ)⁻¹ * ∑ c ∈ Finset.univ.erase (0 : F), ‖Δ c‖ ^ 2 := by
      have hC : ((∑ a : F, ((p₁ a).toReal - (p₂ a).toReal) ^ 2 : ℝ) : ℂ) =
          (((q : ℝ)⁻¹ * ∑ c ∈ Finset.univ.erase (0 : F), ‖Δ c‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_inv,
          Complex.ofReal_natCast]
        have hterm (a : F) : (((p₁ a).toReal - (p₂ a).toReal : ℝ) : ℂ) ^ 2 =
            (((p₁ a).toReal - (p₂ a).toReal : ℝ) : ℂ) *
              star (((p₁ a).toReal - (p₂ a).toReal : ℝ) : ℂ) := by
          simp [sq]
        simp_rw [hterm, hf_inv]
        have hstar (a : F) :
            star ((q : ℂ)⁻¹ * ∑ c ∈ Finset.univ.erase (0 : F), ψ₀ (-(c * a)) * Δ c) =
              (q : ℂ)⁻¹ * ∑ c ∈ Finset.univ.erase (0 : F), ψ₀ (c * a) * star (Δ c) := by
          rw [star_mul, star_inv₀, star_natCast, star_sum, mul_comm]
          congr 1
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [star_mul, star_addChar_eq_neg, neg_neg, mul_comm]
        simp_rw [hstar]
        have hexp :
            ∑ a : F, ((q : ℂ)⁻¹ * ∑ c ∈ Finset.univ.erase (0 : F), ψ₀ (-(c * a)) * Δ c) *
              ((q : ℂ)⁻¹ * ∑ c' ∈ Finset.univ.erase (0 : F), ψ₀ (c' * a) * star (Δ c')) =
            (q : ℂ)⁻¹ * (q : ℂ)⁻¹ * ∑ c ∈ Finset.univ.erase (0 : F),
              ∑ c' ∈ Finset.univ.erase (0 : F),
                (Δ c * star (Δ c')) * ∑ a : F, ψ₀ (a * (c' - c)) := by
          have h1 (a : F) :
              ((q : ℂ)⁻¹ * ∑ c ∈ Finset.univ.erase (0 : F), ψ₀ (-(c * a)) * Δ c) *
                ((q : ℂ)⁻¹ * ∑ c' ∈ Finset.univ.erase (0 : F), ψ₀ (c' * a) * star (Δ c')) =
              (q : ℂ)⁻¹ * (q : ℂ)⁻¹ * ∑ c ∈ Finset.univ.erase (0 : F),
                ∑ c' ∈ Finset.univ.erase (0 : F),
                  (Δ c * star (Δ c')) * ψ₀ (a * (c' - c)) := by
            rw [show ((q : ℂ)⁻¹ * ∑ c ∈ Finset.univ.erase (0 : F), ψ₀ (-(c * a)) * Δ c) *
                ((q : ℂ)⁻¹ * ∑ c' ∈ Finset.univ.erase (0 : F), ψ₀ (c' * a) * star (Δ c')) =
                (q : ℂ)⁻¹ * (q : ℂ)⁻¹ *
                  ((∑ c ∈ Finset.univ.erase (0 : F), ψ₀ (-(c * a)) * Δ c) *
                    (∑ c' ∈ Finset.univ.erase (0 : F), ψ₀ (c' * a) * star (Δ c'))) by ring,
              Finset.sum_mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
            have hmul : ψ₀ (-(c * a)) * ψ₀ (c' * a) = ψ₀ (a * (c' - c)) := by
              rw [← AddChar.map_add_eq_mul]; congr 1; ring
            calc ψ₀ (-(c * a)) * Δ c * (ψ₀ (c' * a) * star (Δ c'))
                = Δ c * star (Δ c') * (ψ₀ (-(c * a)) * ψ₀ (c' * a)) := by ring
              _ = Δ c * star (Δ c') * ψ₀ (a * (c' - c)) := by rw [hmul]
          simp_rw [h1, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c' _ => by rw [← Finset.mul_sum]
        rw [hexp]
        have horth (c c' : F) :
            ∑ a : F, ψ₀ (a * (c' - c)) = if c' = c then (q : ℂ) else 0 := by
          rw [sum_mulShiftAddChar_eq hψ₀ (c' - c)]
          simp only [sub_eq_zero]
          rfl
        simp_rw [horth, mul_ite, mul_zero]
        have hdiag : ∀ c ∈ Finset.univ.erase (0 : F),
            ∑ c' ∈ Finset.univ.erase (0 : F), (if c' = c then Δ c * star (Δ c') * (q : ℂ) else 0) =
              (q : ℂ) * ((‖Δ c‖ : ℂ) ^ 2) := fun c hc => by
          rw [Finset.sum_ite_eq' _ c, ite_eq_left hc]
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          ring
        rw [Finset.sum_congr rfl hdiag, ← Finset.mul_sum]
        field_simp [hq_neC]
      exact Complex.ofReal_inj.mp hC
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset F)
      (fun _ => (1 : ℝ)) (fun a => |(p₁ a).toReal - (p₂ a).toReal|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      sq_abs] at hcs
    have hsq_le : (∑ a : F, |(p₁ a).toReal - (p₂ a).toReal|) ^ 2 ≤
        ((q - 1 : ℕ) : ℝ) * (16 * ε ^ ((1 / 2 : ℝ) ^ (d - 1))) ^ 2 := by
      calc (∑ a : F, |(p₁ a).toReal - (p₂ a).toReal|) ^ 2
          ≤ (q : ℝ) * ∑ a : F, ((p₁ a).toReal - (p₂ a).toReal) ^ 2 := hcs
        _ = ∑ c ∈ Finset.univ.erase (0 : F), ‖Δ c‖ ^ 2 := by
            rw [hparseval, ← mul_assoc, mul_inv_cancel₀ hq_pos.ne', one_mul]
        _ ≤ ∑ _c ∈ Finset.univ.erase (0 : F), (16 * ε ^ ((1 / 2 : ℝ) ^ (d - 1))) ^ 2 :=
            Finset.sum_le_sum fun c _ => pow_le_pow_left₀ (norm_nonneg _) (hΔ_le c) 2
        _ = ((q - 1 : ℕ) : ℝ) * (16 * ε ^ ((1 / 2 : ℝ) ^ (d - 1))) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)),
              Finset.card_univ]
    have hE_nonneg : 0 ≤ 16 * ε ^ ((1 / 2 : ℝ) ^ (d - 1)) := by positivity
    have hsum_le : ∑ a : F, |(p₁ a).toReal - (p₂ a).toReal| ≤
        Real.sqrt ((q - 1 : ℕ) : ℝ) * (16 * ε ^ ((1 / 2 : ℝ) ^ (d - 1))) := by
      have h1 := Real.sqrt_le_sqrt hsq_le
      rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _),
        Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hE_nonneg] at h1
      exact h1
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
      simp [AddChar.map_zero_eq_one]
    · simp only [hx, ↓reduceIte]
      exact sum_addChar_dotProduct_eq_zero hψ hx
  simp_rw [hinner]
  simp

/-- Exponentially small bias `(q - 1) / (q ^ m + q - 1)` vs `1 - q ^ (-m)` quadratic failure. -/
theorem isFieldSmallBias_and_quad_fail_innerProdZero (F : Type*) [Field F] [Fintype F]
    {m : ℕ} (hm : 1 ≤ m) :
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
  set qN := Fintype.card F
  have hq2 : 2 ≤ qN := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (qN : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ge1 : (1 : ℝ) ≤ (qN : ℝ) := by exact_mod_cast (by omega : 1 ≤ qN)
  have hq_neC : (qN : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let S : Finset (Fin m ⊕ Fin m → F) :=
    univ.filter fun z : Fin m ⊕ Fin m → F => ∑ i : Fin m, z (.inl i) * z (.inr i) = 0
  let eSum : (Fin m ⊕ Fin m → F) ≃ (Fin m → F) × (Fin m → F) :=
    { toFun := fun z => (fun i => z (.inl i), fun i => z (.inr i))
      invFun := fun xy => Sum.elim xy.fst xy.snd
      left_inv := fun z => funext fun s => by cases s <;> rfl
      right_inv := fun _ => rfl }
  obtain ⟨ψ₀, hψ₀⟩ := exists_nontrivial_addChar F
  have hcard_S_C : (#S : ℂ) = (qN : ℂ) ^ (m - 1) * ((qN : ℂ) ^ m + (qN : ℂ) - 1) := by
    have hfilt : (#S : ℂ) = ∑ z : Fin m ⊕ Fin m → F,
        (if ∑ i : Fin m, z (.inl i) * z (.inr i) = 0 then (1 : ℂ) else 0) := by
      simp [S]
    rw [hfilt]
    simp_rw [ite_eq_zero_eq_inv_card_mul_sum_addChar hψ₀, ← Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
    have h0 : ∑ z : Fin m ⊕ Fin m → F, ψ₀ (0 * ∑ i : Fin m, z (.inl i) * z (.inr i)) =
        (qN : ℂ) ^ (2 * m) := by
      simp [AddChar.map_zero_eq_one, two_mul, pow_add, qN]
    have hne : ∀ c ∈ Finset.univ.erase (0 : F),
        ∑ z : Fin m ⊕ Fin m → F, ψ₀ (c * ∑ i : Fin m, z (.inl i) * z (.inr i)) =
          (qN : ℂ) ^ m := fun c hc => by
      have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).left
      rw [Fintype.sum_equiv eSum (fun z => ψ₀ (c * ∑ i : Fin m, z (.inl i) * z (.inr i)))
          (fun xy => mulShiftAddChar ψ₀ c (∑ i : Fin m, xy.fst i * xy.snd i)) (fun _ => rfl),
        Fintype.sum_prod_type]
      exact sum_addChar_innerProd m (mulShiftAddChar_ne_one hψ₀ hc0)
    rw [h0, Finset.sum_congr rfl hne, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ qN), Nat.cast_one]
    have hpow2 : (qN : ℂ) ^ (2 * m) = (qN : ℂ) ^ m * (qN : ℂ) ^ m := by rw [two_mul, pow_add]
    have hpowm : (qN : ℂ) ^ m = (qN : ℂ) * (qN : ℂ) ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    rw [hpow2, hpowm]
    field_simp [hq_neC]
    ring
  have hcard_S_R : (#S : ℝ) = (qN : ℝ) ^ (m - 1) * ((qN : ℝ) ^ m + (qN : ℝ) - 1) := by
    have hC : ((#S : ℝ) : ℂ) = (((qN : ℝ) ^ (m - 1) * ((qN : ℝ) ^ m + (qN : ℝ) - 1) : ℝ) : ℂ) := by
      push_cast
      exact hcard_S_C
    exact Complex.ofReal_inj.mp hC
  have hden_pos : (0 : ℝ) < (qN : ℝ) ^ m + (qN : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ (qN : ℝ) ^ m := one_le_pow₀ hq_ge1
    linarith
  have hpmf_apply (z : Fin m ⊕ Fin m → F) :
      ((innerProdZeroPMF F m z).toReal : ℂ) = if z ∈ S then (#S : ℂ)⁻¹ else 0 := by
    have h : innerProdZeroPMF F m z = if z ∈ S then (#S : ENNReal)⁻¹ else 0 := by
      unfold innerProdZeroPMF
      convert PMF.uniformOfFinset_apply S ⟨0, by simp [S]⟩ z using 2
    rw [h]
    split_ifs <;> simp
  let Q : MvPolynomial (Fin m ⊕ Fin m) F :=
    ∑ i : Fin m, MvPolynomial.X (.inl i) * MvPolynomial.X (.inr i)
  have hQ_eval (z : Fin m ⊕ Fin m → F) :
      MvPolynomial.eval z Q = ∑ i : Fin m, z (.inl i) * z (.inr i) := by
    simp [Q]
  refine ⟨?_, ?_, ?_⟩
  · intro ψ hψ α hα
    simp_rw [hpmf_apply, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter,
      ← Finset.mul_sum, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum_S : ∑ z ∈ S, ψ (∑ i : Fin m ⊕ Fin m, α i * z i) =
        (qN : ℂ)⁻¹ * (qN : ℂ) ^ m *
          ∑ c ∈ Finset.univ.erase (0 : F),
            ψ (-(c⁻¹ * ∑ i : Fin m, α (.inl i) * α (.inr i))) := by
      have hfilt : ∑ z ∈ S, ψ (∑ i : Fin m ⊕ Fin m, α i * z i) =
          ∑ z : Fin m ⊕ Fin m → F,
            (if ∑ i : Fin m, z (.inl i) * z (.inr i) = 0 then (1 : ℂ) else 0) *
              ψ (∑ i : Fin m ⊕ Fin m, α i * z i) := by
        simp only [S, Finset.sum_filter, ite_mul, one_mul, zero_mul]
      rw [hfilt]
      simp_rw [ite_eq_zero_eq_inv_card_mul_sum_addChar hψ, mul_assoc, ← Finset.mul_sum]
      have hswap : ∑ z : Fin m ⊕ Fin m → F,
          (∑ c : F, ψ (c * ∑ i : Fin m, z (.inl i) * z (.inr i))) *
            ψ (∑ i : Fin m ⊕ Fin m, α i * z i) =
          ∑ c : F, ∑ z : Fin m ⊕ Fin m → F,
            ψ (c * (∑ i : Fin m, z (.inl i) * z (.inr i)) +
              ∑ i : Fin m ⊕ Fin m, α i * z i) := by
        simp_rw [Finset.sum_mul, ← AddChar.map_add_eq_mul]
        exact Finset.sum_comm
      rw [hswap, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
      have h0 : ∑ z : Fin m ⊕ Fin m → F,
          ψ (0 * (∑ i : Fin m, z (.inl i) * z (.inr i)) +
            ∑ i : Fin m ⊕ Fin m, α i * z i) = 0 := by
        simp only [zero_mul, zero_add]
        exact sum_addChar_dotProduct_eq_zero hψ hα
      rw [h0, zero_add]
      have hc_term : ∀ c ∈ Finset.univ.erase (0 : F),
          ∑ z : Fin m ⊕ Fin m → F,
            ψ (c * (∑ i : Fin m, z (.inl i) * z (.inr i)) +
              ∑ i : Fin m ⊕ Fin m, α i * z i) =
          (qN : ℂ) ^ m * ψ (-(c⁻¹ * ∑ i : Fin m, α (.inl i) * α (.inr i))) := fun c hc => by
        have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).left
        let a : Fin m → F := fun i => α (.inl i)
        let b : Fin m → F := fun i => α (.inr i)
        rw [Fintype.sum_equiv eSum _ (fun xy =>
            ψ (c * (∑ i : Fin m, xy.fst i * xy.snd i) +
              ((∑ i : Fin m, a i * xy.fst i) + ∑ i : Fin m, b i * xy.snd i)))
          (fun z => by rw [Fintype.sum_sum_type]; rfl), Fintype.sum_prod_type]
        have hcomp (x y : Fin m → F) :
            c * (∑ i : Fin m, x i * y i) + ((∑ i : Fin m, a i * x i) + ∑ i : Fin m, b i * y i) =
              -(c⁻¹ * ∑ i : Fin m, a i * b i) +
                c * ∑ i : Fin m, (x i + c⁻¹ * b i) * (y i + c⁻¹ * a i) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          field_simp [hc0]
          ring
        simp_rw [hcomp, AddChar.map_add_eq_mul, ← Finset.mul_sum]
        have hshift_x : ∑ x : Fin m → F, ∑ y : Fin m → F,
              ψ (c * ∑ i : Fin m, (x i + c⁻¹ * b i) * (y i + c⁻¹ * a i)) =
            ∑ x' : Fin m → F, ∑ y : Fin m → F,
              ψ (c * ∑ i : Fin m, x' i * (y i + c⁻¹ * a i)) :=
          Fintype.sum_equiv (Equiv.addRight fun i => c⁻¹ * b i) _ _ fun _ => rfl
        rw [hshift_x]
        have hshift_y (x' : Fin m → F) :
            ∑ y : Fin m → F, ψ (c * ∑ i : Fin m, x' i * (y i + c⁻¹ * a i)) =
              ∑ y' : Fin m → F, mulShiftAddChar ψ c (∑ i : Fin m, x' i * y' i) :=
          Fintype.sum_equiv (Equiv.addRight (fun i => c⁻¹ * a i)) _ _ (fun _ => rfl)
        simp_rw [hshift_y]
        rw [sum_addChar_innerProd m (mulShiftAddChar_ne_one hψ hc0), mul_comm]
      rw [Finset.sum_congr rfl hc_term, ← Finset.mul_sum]
    rw [hsum_S, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, Complex.norm_natCast]
    have htail : ‖∑ c ∈ Finset.univ.erase (0 : F),
        ψ (-(c⁻¹ * ∑ i : Fin m, α (.inl i) * α (.inr i)))‖ ≤ (qN : ℝ) - 1 := by
      calc ‖∑ c ∈ Finset.univ.erase (0 : F),
            ψ (-(c⁻¹ * ∑ i : Fin m, α (.inl i) * α (.inr i)))‖
          ≤ ∑ c ∈ Finset.univ.erase (0 : F),
              ‖ψ (-(c⁻¹ * ∑ i : Fin m, α (.inl i) * α (.inr i)))‖ := norm_sum_le _ _
        _ = ((Finset.univ.erase (0 : F)).card : ℝ) := by
            simp_rw [norm_addChar_eq_one]
            simp
        _ = (qN : ℝ) - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
            change ((qN - 1 : ℕ) : ℝ) = (qN : ℝ) - 1
            rw [Nat.cast_sub (by omega : 1 ≤ qN), Nat.cast_one]
    have hpowm : (qN : ℝ) ^ m = (qN : ℝ) * (qN : ℝ) ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    calc (#S : ℝ)⁻¹ * ((qN : ℝ)⁻¹ * (qN : ℝ) ^ m *
            ‖∑ c ∈ Finset.univ.erase (0 : F),
              ψ (-(c⁻¹ * ∑ i : Fin m, α (.inl i) * α (.inr i)))‖)
        ≤ (#S : ℝ)⁻¹ * ((qN : ℝ)⁻¹ * (qN : ℝ) ^ m * ((qN : ℝ) - 1)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left htail (by positivity)) (by positivity)
      _ = ((qN : ℝ) - 1) / ((qN : ℝ) ^ m + (qN : ℝ) - 1) := by
          rw [hcard_S_R, hpowm]
          field_simp [hq_pos.ne', hden_pos.ne', (pow_pos hq_pos (m - 1)).ne']
  · refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_X_le _) (totalDegree_X_le _))
  · intro ψ hψ
    have hleft : ∑ x : Fin m ⊕ Fin m → F,
        ((innerProdZeroPMF F m x).toReal : ℂ) * ψ (MvPolynomial.eval x Q) = 1 := by
      have hterm (x : Fin m ⊕ Fin m → F) :
          ((innerProdZeroPMF F m x).toReal : ℂ) * ψ (MvPolynomial.eval x Q) =
            ((innerProdZeroPMF F m x).toReal : ℂ) := by
        rw [hpmf_apply x]
        by_cases hx : x ∈ S
        · simp only [hx, ↓reduceIte]
          have h0 : MvPolynomial.eval x Q = 0 := by
            rw [hQ_eval]
            exact (Finset.mem_filter.mp hx).right
          rw [h0, AddChar.map_zero_eq_one, mul_one]
        · simp [hx]
      simp_rw [hterm]
      exact_mod_cast Cslib.Probability.PMF.sum_toReal (innerProdZeroPMF F m)
    have hright : (Fintype.card (Fin m ⊕ Fin m → F) : ℂ)⁻¹ *
        ∑ u : Fin m ⊕ Fin m → F, ψ (MvPolynomial.eval u Q) = ((1 / (qN : ℝ) ^ m : ℝ) : ℂ) := by
      rw [Fintype.sum_equiv eSum (fun u => ψ (MvPolynomial.eval u Q))
          (fun xy => ψ (∑ i : Fin m, xy.fst i * xy.snd i))
          (fun u => congrArg ψ (hQ_eval u)),
        Fintype.sum_prod_type, sum_addChar_innerProd m hψ]
      have hcard : Fintype.card (Fin m ⊕ Fin m → F) = qN ^ (2 * m) := by
        simp [qN, two_mul, pow_add]
      rw [hcard, Nat.cast_pow, two_mul, pow_add]
      push_cast
      change ((qN : ℂ) ^ m * (qN : ℂ) ^ m)⁻¹ * (qN : ℂ) ^ m = 1 / (qN : ℂ) ^ m
      field_simp [hq_neC]
    rw [hleft, hright,
      show (1 : ℂ) - ((1 / (qN : ℝ) ^ m : ℝ) : ℂ) = ((1 - 1 / (qN : ℝ) ^ m : ℝ) : ℂ) by simp,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    have h1 : (1 : ℝ) ≤ (qN : ℝ) ^ m := one_le_pow₀ hq_ge1
    have hdiv : 1 / (qN : ℝ) ^ m ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
    linarith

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
  set N_dom := Fintype.card (Fin n → F)
  set t : ℝ := ε / 2
  have ht_pos : 0 < t := by positivity
  have h1_mgf : (N_dom : ℝ)⁻¹ * ∑ x : Fin n → F, Real.exp (t * h x) ≤
      Real.exp (t ^ 2 / 2) := by
    have hstep := Cslib.Probability.PMF.sum_mul_exp_sub_mean_le
      (PMF.uniformOfFintype (Fin n → F)) h (fun x _ => hh_bnd x) t
    rw [hh_mean] at hstep
    simp only [sub_zero, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ← Finset.mul_sum] at hstep
    refine hstep.trans_eq (congrArg Real.exp ?_)
    ring
  have hM_mgf : (Fintype.card (Fin M → Fin n → F) : ℝ)⁻¹ *
      ∑ s : Fin M → Fin n → F, Real.exp (t * ∑ j : Fin M, h (s j)) ≤
      Real.exp ((M : ℝ) * t ^ 2 / 2) := by
    have hprod : ∑ s : Fin M → Fin n → F, Real.exp (t * ∑ j : Fin M, h (s j)) =
        (∑ x : Fin n → F, Real.exp (t * h x)) ^ M := by
      have hterm : ∀ s : Fin M → Fin n → F,
          Real.exp (t * ∑ j : Fin M, h (s j)) = ∏ j : Fin M, Real.exp (t * h (s j)) := by
        intro s
        rw [Finset.mul_sum, Real.exp_sum]
      simp_rw [hterm]
      rw [← Fintype.prod_sum fun (_ : Fin M) (x : Fin n → F) => Real.exp (t * h x)]
      simp
    rw [hprod, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← inv_pow, ← mul_pow]
    calc ((N_dom : ℝ)⁻¹ * ∑ x : Fin n → F, Real.exp (t * h x)) ^ M
        ≤ (Real.exp (t ^ 2 / 2)) ^ M :=
          pow_le_pow_left₀ (by positivity) h1_mgf M
      _ = Real.exp ((M : ℝ) * t ^ 2 / 2) := by
          rw [← Real.exp_natCast_mul]; congr 1; ring
  have hmarkov : Real.exp (t * ((M : ℝ) * (ε / 2))) *
      ((Fintype.card (Fin M → Fin n → F) : ℝ)⁻¹ *
        (#(univ.filter fun s : Fin M → Fin n → F =>
          (M : ℝ) * (ε / 2) < ∑ j : Fin M, h (s j)) : ℝ)) ≤
      Real.exp ((M : ℝ) * t ^ 2 / 2) := by
    refine (?_ : _ ≤ (Fintype.card (Fin M → Fin n → F) : ℝ)⁻¹ *
      ∑ s : Fin M → Fin n → F, Real.exp (t * ∑ j : Fin M, h (s j))).trans hM_mgf
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc Real.exp (t * ((M : ℝ) * (ε / 2))) *
          (#(univ.filter fun s : Fin M → Fin n → F =>
            (M : ℝ) * (ε / 2) < ∑ j : Fin M, h (s j)) : ℝ)
        = ∑ _s ∈ univ.filter (fun s : Fin M → Fin n → F =>
            (M : ℝ) * (ε / 2) < ∑ j : Fin M, h (s j)),
            Real.exp (t * ((M : ℝ) * (ε / 2))) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ s ∈ univ.filter (fun s : Fin M → Fin n → F =>
            (M : ℝ) * (ε / 2) < ∑ j : Fin M, h (s j)),
            Real.exp (t * ∑ j : Fin M, h (s j)) := by
          refine Finset.sum_le_sum fun s hs => Real.exp_le_exp.mpr ?_
          exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hs).right.le ht_pos.le
      _ ≤ ∑ s : Fin M → Fin n → F, Real.exp (t * ∑ j : Fin M, h (s j)) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
  have hexp_pos : 0 < Real.exp (t * ((M : ℝ) * (ε / 2))) := Real.exp_pos _
  rw [← le_div_iff₀' hexp_pos, ← Real.exp_sub] at hmarkov
  refine hmarkov.trans_eq (congrArg Real.exp ?_)
  simp only [t]; ring

private theorem exists_smallBias_list {F : Type*} [Field F] [Fintype F]
    {n M : ℕ} [NeZero M] {ε : ℝ} (hε : 0 < ε)
    (hbound : 4 * (Fintype.card F : ℝ) ^ n * Real.exp (-(M : ℝ) * ε ^ 2 / 8) < 1) :
    ∃ s : Fin M → Fin n → F,
      IsFieldSmallBias F ε ((PMF.uniformOfFintype (Fin M)).map s) := by
  classical
  obtain ⟨ψ₀, hψ₀⟩ := exists_nontrivial_addChar F
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have htail_real : ∀ (g : (Fin n → F) → ℝ),
      (∀ x, g x ∈ Set.Icc (-1 : ℝ) 1) →
      (∑ x : Fin n → F, ((PMF.uniformOfFintype (Fin n → F) x).toReal) * g x = 0) →
      (Fintype.card (Fin M → Fin n → F) : ℝ)⁻¹ *
        (#(univ.filter fun s : Fin M → Fin n → F =>
          (M : ℝ) * (ε / 2) < |∑ j : Fin M, g (s j)|) : ℝ) ≤
        2 * Real.exp (-(M : ℝ) * ε ^ 2 / 8) := by
    intro g hg_bnd hg_mean
    have hpos_side := card_filter_sum_gt_le_exp (M := M) hε g hg_bnd hg_mean
    have hneg_side := card_filter_sum_gt_le_exp (M := M) hε (fun x => -g x)
      (fun x => ⟨by linarith [(hg_bnd x).right], by linarith [(hg_bnd x).left]⟩)
      (by simp only [mul_neg, Finset.sum_neg_distrib, hg_mean, neg_zero])
    have hsub : (univ.filter fun s : Fin M → Fin n → F =>
        (M : ℝ) * (ε / 2) < |∑ j : Fin M, g (s j)|) ⊆
        (univ.filter fun s : Fin M → Fin n → F =>
          (M : ℝ) * (ε / 2) < ∑ j : Fin M, g (s j)) ∪
        (univ.filter fun s : Fin M → Fin n → F =>
          (M : ℝ) * (ε / 2) < ∑ j : Fin M, (-g (s j))) := by
      intro s hs
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.sum_neg_distrib] at hs ⊢
      exact lt_abs.mp hs
    have hcard_le : (#(univ.filter fun s : Fin M → Fin n → F =>
        (M : ℝ) * (ε / 2) < |∑ j : Fin M, g (s j)|) : ℝ) ≤
        (#(univ.filter fun s : Fin M → Fin n → F =>
          (M : ℝ) * (ε / 2) < ∑ j : Fin M, g (s j)) : ℝ) +
        (#(univ.filter fun s : Fin M → Fin n → F =>
          (M : ℝ) * (ε / 2) < ∑ j : Fin M, (-g (s j))) : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    calc (Fintype.card (Fin M → Fin n → F) : ℝ)⁻¹ *
          (#(univ.filter fun s : Fin M → Fin n → F =>
            (M : ℝ) * (ε / 2) < |∑ j : Fin M, g (s j)|) : ℝ)
        ≤ (Fintype.card (Fin M → Fin n → F) : ℝ)⁻¹ *
            (#(univ.filter fun s : Fin M → Fin n → F =>
              (M : ℝ) * (ε / 2) < ∑ j : Fin M, g (s j)) : ℝ) +
          (Fintype.card (Fin M → Fin n → F) : ℝ)⁻¹ *
            (#(univ.filter fun s : Fin M → Fin n → F =>
              (M : ℝ) * (ε / 2) < ∑ j : Fin M, (-g (s j))) : ℝ) := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left hcard_le (by positivity)
      _ ≤ Real.exp (-(M : ℝ) * ε ^ 2 / 8) + Real.exp (-(M : ℝ) * ε ^ 2 / 8) :=
          add_le_add hpos_side hneg_side
      _ = 2 * Real.exp (-(M : ℝ) * ε ^ 2 / 8) := by ring
  let Bad (α : Fin n → F) : Finset (Fin M → Fin n → F) :=
    univ.filter fun s => ε < ‖(M : ℂ)⁻¹ * ∑ j : Fin M, ψ₀ (∑ i : Fin n, α i * s j i)‖
  have hBad_le : ∀ α ∈ Finset.univ.erase (0 : Fin n → F),
      (Fintype.card (Fin M → Fin n → F) : ℝ)⁻¹ * (#(Bad α) : ℝ) ≤
        4 * Real.exp (-(M : ℝ) * ε ^ 2 / 8) := by
    intro α hα
    have hα0 : α ≠ 0 := (Finset.mem_erase.mp hα).left
    let gR : (Fin n → F) → ℝ := fun x => (ψ₀ (∑ i : Fin n, α i * x i)).re
    let gI : (Fin n → F) → ℝ := fun x => (ψ₀ (∑ i : Fin n, α i * x i)).im
    have hmeanC : ∑ x : Fin n → F, ((PMF.uniformOfFintype (Fin n → F) x).toReal : ℂ) *
        ψ₀ (∑ i : Fin n, α i * x i) = 0 := by
      simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Complex.ofReal_inv, Complex.ofReal_natCast, ← Finset.mul_sum,
        sum_addChar_dotProduct_eq_zero hψ₀ hα0, mul_zero]
    have hgR_mean : ∑ x : Fin n → F, (PMF.uniformOfFintype (Fin n → F) x).toReal * gR x = 0 := by
      have hre := congrArg Complex.re hmeanC
      simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.zero_re] at hre
      exact hre
    have hgI_mean : ∑ x : Fin n → F, (PMF.uniformOfFintype (Fin n → F) x).toReal * gI x = 0 := by
      have him := congrArg Complex.im hmeanC
      simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, Complex.zero_im] at him
      exact him
    have hgR_bnd : ∀ x, gR x ∈ Set.Icc (-1 : ℝ) 1 := fun x =>
      abs_le.mp ((Complex.abs_re_le_norm _).trans_eq (norm_addChar_eq_one ψ₀ _))
    have hgI_bnd : ∀ x, gI x ∈ Set.Icc (-1 : ℝ) 1 := fun x =>
      abs_le.mp ((Complex.abs_im_le_norm _).trans_eq (norm_addChar_eq_one ψ₀ _))
    have hsub : Bad α ⊆
        (univ.filter fun s : Fin M → Fin n → F => (M : ℝ) * (ε / 2) < |∑ j : Fin M, gR (s j)|) ∪
        (univ.filter fun s : Fin M → Fin n → F => (M : ℝ) * (ε / 2) < |∑ j : Fin M, gI (s j)|) := by
      intro s hs
      simp only [Bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      rw [norm_mul, norm_inv, Complex.norm_natCast] at hs
      have hgt : (M : ℝ) * ε < ‖∑ j : Fin M, ψ₀ (∑ i : Fin n, α i * s j i)‖ := by
        rwa [inv_mul_eq_div, lt_div_iff₀' hM_pos] at hs
      have htri : ‖∑ j : Fin M, ψ₀ (∑ i : Fin n, α i * s j i)‖ ≤
          |∑ j : Fin M, gR (s j)| + |∑ j : Fin M, gI (s j)| := by
        have hre : (∑ j : Fin M, ψ₀ (∑ i : Fin n, α i * s j i)).re = ∑ j : Fin M, gR (s j) := by
          simp [gR]
        have him : (∑ j : Fin M, ψ₀ (∑ i : Fin n, α i * s j i)).im = ∑ j : Fin M, gI (s j) := by
          simp [gI]
        rw [← hre, ← him]
        exact Complex.norm_le_abs_re_add_abs_im _
      by_contra hnot
      push Not at hnot
      linarith
    have hcard_le : (#(Bad α) : ℝ) ≤
        (#(univ.filter fun s : Fin M → Fin n → F =>
          (M : ℝ) * (ε / 2) < |∑ j : Fin M, gR (s j)|) : ℝ) +
        (#(univ.filter fun s : Fin M → Fin n → F =>
          (M : ℝ) * (ε / 2) < |∑ j : Fin M, gI (s j)|) : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    calc (Fintype.card (Fin M → Fin n → F) : ℝ)⁻¹ * (#(Bad α) : ℝ)
        ≤ (Fintype.card (Fin M → Fin n → F) : ℝ)⁻¹ *
            (#(univ.filter fun s : Fin M → Fin n → F =>
              (M : ℝ) * (ε / 2) < |∑ j : Fin M, gR (s j)|) : ℝ) +
          (Fintype.card (Fin M → Fin n → F) : ℝ)⁻¹ *
            (#(univ.filter fun s : Fin M → Fin n → F =>
              (M : ℝ) * (ε / 2) < |∑ j : Fin M, gI (s j)|) : ℝ) := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left hcard_le (by positivity)
      _ ≤ 2 * Real.exp (-(M : ℝ) * ε ^ 2 / 8) + 2 * Real.exp (-(M : ℝ) * ε ^ 2 / 8) :=
          add_le_add (htail_real gR hgR_bnd hgR_mean) (htail_real gI hgI_bnd hgI_mean)
      _ = 4 * Real.exp (-(M : ℝ) * ε ^ 2 / 8) := by ring
  let AllBad := (Finset.univ.erase (0 : Fin n → F)).biUnion Bad
  have hAllBad_lt : (#AllBad : ℝ) < (Fintype.card (Fin M → Fin n → F) : ℝ) := by
    have htot_pos : (0 : ℝ) < (Fintype.card (Fin M → Fin n → F) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hfrac : (Fintype.card (Fin M → Fin n → F) : ℝ)⁻¹ * (#AllBad : ℝ) < 1 := by
      calc (Fintype.card (Fin M → Fin n → F) : ℝ)⁻¹ * (#AllBad : ℝ)
          ≤ (Fintype.card (Fin M → Fin n → F) : ℝ)⁻¹ *
              ∑ α ∈ Finset.univ.erase (0 : Fin n → F), (#(Bad α) : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact_mod_cast Finset.card_biUnion_le
        _ = ∑ α ∈ Finset.univ.erase (0 : Fin n → F),
              (Fintype.card (Fin M → Fin n → F) : ℝ)⁻¹ * (#(Bad α) : ℝ) := Finset.mul_sum _ _ _
        _ ≤ ∑ _α ∈ Finset.univ.erase (0 : Fin n → F), (4 * Real.exp (-(M : ℝ) * ε ^ 2 / 8)) :=
            Finset.sum_le_sum hBad_le
        _ = ((Finset.univ.erase (0 : Fin n → F)).card : ℝ) *
              (4 * Real.exp (-(M : ℝ) * ε ^ 2 / 8)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card F : ℝ) ^ n * (4 * Real.exp (-(M : ℝ) * ε ^ 2 / 8)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hle : (Finset.univ.erase (0 : Fin n → F)).card ≤ Fintype.card F ^ n := by
              calc (Finset.univ.erase (0 : Fin n → F)).card ≤ Fintype.card (Fin n → F) :=
                    Finset.card_erase_le
                _ = Fintype.card F ^ n := by simp
            exact_mod_cast hle
        _ = 4 * (Fintype.card F : ℝ) ^ n * Real.exp (-(M : ℝ) * ε ^ 2 / 8) := by ring
        _ < 1 := hbound
    rw [inv_mul_eq_div, div_lt_one htot_pos] at hfrac
    exact hfrac
  have hex : ∃ s : Fin M → Fin n → F, s ∉ AllBad := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin M → Fin n → F)) ⊆ AllBad := fun s _ => hall s
    have hle : (Fintype.card (Fin M → Fin n → F) : ℝ) ≤ (#AllBad : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans_eq rfl
    linarith
  obtain ⟨s, hs⟩ := hex
  refine ⟨s, isFieldSmallBias_of_single_addChar hψ₀ fun α hα => ?_⟩
  rw [sum_map_mul_complex]
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Complex.ofReal_inv, Complex.ofReal_natCast, ← Finset.mul_sum, Fintype.card_fin]
  have hnot : s ∉ Bad α := fun h => hs (Finset.mem_biUnion.mpr ⟨α,
    Finset.mem_erase.mpr ⟨hα, Finset.mem_univ α⟩, h⟩)
  simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
  exact hnot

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
    rw [modSumDist_succ, sum_modBindAdd_mul_complex, sum_map_mul_complex]
    simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Complex.ofReal_inv, Complex.ofReal_natCast, ← Finset.mul_sum]
    have hinner : ∀ a : α,
        ∑ y : G, ((modSumDist (fun _ : Fin k => (PMF.uniformOfFintype α).map s) y).toReal : ℂ) *
          f (s a + y) = 1 := fun a =>
      sum_modSumDist_map_eq_one_of_eq_one s (fun y => f (s a + y)) fun t => by
        have h := hf (Fin.cons a t)
        rwa [Fin.sum_univ_succ, Fin.cons_zero] at h
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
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
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i₀, hi₀⟩ := hSne
  let e₀ : Option (Fin m) ≃ Fin (m + 1) := (finSuccEquiv' i₀).symm
  have he₀_none : e₀ none = i₀ := by simp [e₀]
  let eVar : (Fin (m + 1) → F) ≃ F × (Fin m → F) :=
    { toFun := fun u => (u i₀, fun j => u (e₀ (some j)))
      invFun := fun ax i => match e₀.symm i with
        | none => ax.fst
        | some j => ax.snd j
      left_inv := fun u => funext fun i => by
        dsimp only
        cases h : e₀.symm i with
        | none =>
          have hi : i = i₀ := by rw [← he₀_none, ← h, Equiv.apply_symm_apply]
          exact congrArg u hi.symm
        | some j =>
          have hi : e₀ (some j) = i := by rw [← h, Equiv.apply_symm_apply]
          exact congrArg u hi
      right_inv := fun ax => Prod.ext (by simp [← he₀_none]) (funext fun j => by simp) }
  let Q : MvPolynomial (Fin m) F :=
    ∑ s ∈ P.support.filter (fun s => s i₀ = 1),
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j => s (e₀ (some j))) (P.coeff s)
  let R : MvPolynomial (Fin m) F :=
    ∑ s ∈ P.support.filter (fun s => s i₀ = 0),
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j => s (e₀ (some j))) (P.coeff s)
  let S' : Finset (Fin m) := (S.erase i₀).preimage (fun j => e₀ (some j))
    (fun a _ b _ h => Option.some.inj (e₀.injective h))
  have hQ_supp : ∀ t ∈ Q.support, ∃ s ∈ P.support.filter (fun s => s i₀ = 1),
      t = Finsupp.equivFunOnFinite.symm fun j => s (e₀ (some j)) := by
    intro t ht
    have ht' := MvPolynomial.mem_support_iff.mp ht
    by_contra hall; push Not at hall; apply ht'
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    exact Finset.sum_eq_zero fun s hs => ite_eq_right fun heq => hall s hs heq.symm
  refine ⟨eVar, Q, R, S', ?_, ?_, ?_, ?_, ?_⟩
  · intro a v
    have hpart : P.support =
        P.support.filter (fun s => s i₀ = 1) ∪ P.support.filter (fun s => s i₀ = 0) := by
      ext s
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hs
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hml s hs i₀) with h0 | h1
        · exact Or.inr ⟨hs, h0⟩
        · exact Or.inl ⟨hs, h1⟩
      · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
    have hdisj : Disjoint (P.support.filter fun s => s i₀ = 1)
        (P.support.filter fun s => s i₀ = 0) := by
      rw [Finset.disjoint_left]
      intro s h1 h2
      simp only [Finset.mem_filter] at h1 h2
      omega
    conv_lhs => rw [P.as_sum, hpart, Finset.sum_union hdisj, map_add, map_sum, map_sum]
    simp only [Q, R, map_sum, Finset.mul_sum]
    have hmon_prod (s : Fin (m + 1) →₀ ℕ) :
        (s.prod fun i e => (eVar.symm (a, v) i) ^ e) =
          a ^ s i₀ *
            ((Finsupp.equivFunOnFinite.symm fun j => s (e₀ (some j))).prod fun j e =>
              v j ^ e) := by
      rw [Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
      rw [Fintype.prod_equiv e₀.symm _ (fun o =>
        (match o with | none => a | some j => v j) ^ s (e₀ o))
        (fun i => by
          have : e₀ (e₀.symm i) = i := Equiv.apply_symm_apply e₀ i
          simp only [eVar, Equiv.coe_fn_symm_mk, this])]
      rw [Fintype.prod_option, he₀_none]
      rfl
    congr 1
    · refine Finset.sum_congr rfl fun s hs => ?_
      have hs1 : s i₀ = 1 := (Finset.mem_filter.mp hs).right
      rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, hmon_prod s, hs1, pow_one]
      ring
    · refine Finset.sum_congr rfl fun s hs => ?_
      have hs0 : s i₀ = 0 := (Finset.mem_filter.mp hs).right
      rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, hmon_prod s, hs0, pow_zero,
        one_mul]
  · have hmemS' (j : Fin m) : j ∈ S' ↔ e₀ (some j) ∈ S.erase i₀ := Finset.mem_preimage
    have himg : S'.image (fun j => e₀ (some j)) = S.erase i₀ := by
      ext i
      simp only [Finset.mem_image, hmemS']
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hi
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).left
        cases h : e₀.symm i with
        | none =>
          exfalso; apply hne
          rw [← he₀_none, ← h, Equiv.apply_symm_apply]
        | some j =>
          have hj : e₀ (some j) = i := by rw [← h, Equiv.apply_symm_apply]
          exact ⟨j, hj.symm ▸ hi, hj⟩
    have hcard := Finset.card_image_of_injective S'
      (fun a b h => Option.some.inj (e₀.injective h))
    rw [himg, Finset.card_erase_of_mem hi₀, hS] at hcard
    omega
  · intro t ht j
    obtain ⟨s, hs, rfl⟩ := hQ_supp t ht
    simpa using hml s (Finset.mem_filter.mp hs).left (e₀ (some j))
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := hQ_supp t ht
    have hsP : s ∈ P.support := (Finset.mem_filter.mp hs).left
    have hs1 : s i₀ = 1 := (Finset.mem_filter.mp hs).right
    have hsum_s : (s.sum fun _ e => e) = s i₀ +
        ((Finsupp.equivFunOnFinite.symm fun j => s (e₀ (some j))).sum fun _ e => e) := by
      rw [Finsupp.sum_of_support_subset s (Finset.subset_univ _) _ (fun _ _ => rfl),
        Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => rfl)]
      rw [Fintype.sum_equiv e₀.symm _ (fun o => s (e₀ o)) (fun i => by simp),
        Fintype.sum_option, he₀_none]
      rfl
    have hle := hdeg s hsP
    omega
  · let s₀ : Fin (m + 1) →₀ ℕ := ∑ i ∈ S, Finsupp.single i 1
    have hs₀_mem : s₀ ∈ P.support.filter (fun s => s i₀ = 1) := by
      refine Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hcoeff, ?_⟩
      simp only [s₀, Finset.sum_apply', Finsupp.single_apply, Finset.sum_ite_eq', hi₀, ↓reduceIte]
    have hs₀_proj : (Finsupp.equivFunOnFinite.symm fun j => s₀ (e₀ (some j))) =
        ∑ j ∈ S', Finsupp.single j 1 := by
      ext j
      change s₀ (e₀ (some j)) = (∑ j' ∈ S', Finsupp.single j' (1 : ℕ)) j
      simp only [s₀, Finset.sum_apply', Finsupp.single_apply, Finset.sum_ite_eq']
      have hne : e₀ (some j) ≠ i₀ := fun h => by
        have := e₀.injective (h.trans he₀_none.symm); cases this
      have hmemS' (j : Fin m) : j ∈ S' ↔ e₀ (some j) ∈ S.erase i₀ := Finset.mem_preimage
      by_cases hj : e₀ (some j) ∈ S
      · have hj' : j ∈ S' := (hmemS' j).mpr (Finset.mem_erase.mpr ⟨hne, hj⟩)
        simp [hj, hj']
      · have hj' : j ∉ S' := fun h => hj (Finset.mem_of_mem_erase ((hmemS' j).mp h))
        simp [hj, hj']
    have hcoeff_eq : Q.coeff (∑ j ∈ S', Finsupp.single j 1) = P.coeff s₀ := by
      simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single s₀]
      · exact ite_eq_left hs₀_proj
      · intro s hs hne
        exact ite_eq_right fun heq => hne <| by
          ext i
          cases h : e₀.symm i with
          | none =>
            have hi : i = i₀ := by rw [← he₀_none, ← h, Equiv.apply_symm_apply]
            rw [hi, (Finset.mem_filter.mp hs).right, (Finset.mem_filter.mp hs₀_mem).right]
          | some j =>
            have hi : e₀ (some j) = i := by rw [← h, Equiv.apply_symm_apply]
            have := congrArg (fun f : Fin m →₀ ℕ => f j) (heq.trans hs₀_proj.symm)
            simpa [hi] using this
      · intro h; exact absurd hs₀_mem h
    rw [hcoeff_eq]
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
    have hS0 : S = ∅ := Finset.card_eq_zero.mp hS
    subst hS0
    simp only [Finset.sum_empty] at hcoeff
    have hdeg0 : P.totalDegree = 0 := Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs => hdeg s hs)
    have hP_const : P = MvPolynomial.C (P.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
    have hfilt : (univ.filter fun u : Fin n → F => MvPolynomial.eval u P ≠ 0) = univ := by
      ext u
      rw [hP_const]
      simp [hcoeff]
    rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, one_mul,
      Nat.sub_zero]
  | succ k ih =>
    intro P S hS hml hdeg hcoeff
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i₀, _⟩ := hSne
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by have := i₀.isLt; omega)
    obtain ⟨eVar, Q, R, S', heval_split, hS'_card, hQ_ml, hQ_deg, hQ_coeff⟩ :=
      multilinear_split_coord P S hS hml hdeg hcoeff
    have hIH := ih Q S' hS'_card hQ_ml hQ_deg hQ_coeff
    let GoodV : Finset (Fin m → F) := univ.filter fun v => MvPolynomial.eval v Q ≠ 0
    have hbij : #(univ.filter fun u : Fin (m + 1) → F => MvPolynomial.eval u P ≠ 0) =
        #(univ.filter fun av : F × (Fin m → F) =>
          av.fst * MvPolynomial.eval av.snd Q + MvPolynomial.eval av.snd R ≠ 0) := by
      refine Finset.card_equiv eVar fun u => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hev := heval_split (eVar u).fst (eVar u).snd
      rw [eVar.symm_apply_apply] at hev
      rw [hev]
    rw [hbij]
    have hsum_v : #(univ.filter fun av : F × (Fin m → F) =>
        av.fst * MvPolynomial.eval av.snd Q + MvPolynomial.eval av.snd R ≠ 0) =
        ∑ v : Fin m → F,
          #(univ.filter fun a : F => a * MvPolynomial.eval v Q + MvPolynomial.eval v R ≠ 0) := by
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
    rw [hsum_v]
    have hgood_ge : ∀ v ∈ GoodV, Fintype.card F - 1 ≤
        #(univ.filter fun a : F => a * MvPolynomial.eval v Q + MvPolynomial.eval v R ≠ 0) := by
      intro v hv
      have hQv : MvPolynomial.eval v Q ≠ 0 := (Finset.mem_filter.mp hv).right
      let a₀ : F := -(MvPolynomial.eval v R) * (MvPolynomial.eval v Q)⁻¹
      have hsub : Finset.univ.erase a₀ ⊆
          univ.filter fun a : F => a * MvPolynomial.eval v Q + MvPolynomial.eval v R ≠ 0 := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hne : a ≠ a₀ := (Finset.mem_erase.mp ha).left
        intro h0
        apply hne
        have h1 : a * MvPolynomial.eval v Q = -MvPolynomial.eval v R :=
          eq_neg_of_add_eq_zero_left h0
        calc a = (a * MvPolynomial.eval v Q) * (MvPolynomial.eval v Q)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hQv, mul_one]
          _ = a₀ := by rw [h1]
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ] at hcard
      exact hcard
    have htot_ge : (Fintype.card F - 1) * #GoodV ≤
        ∑ v : Fin m → F,
          #(univ.filter fun a : F => a * MvPolynomial.eval v Q + MvPolynomial.eval v R ≠ 0) := by
      calc (Fintype.card F - 1) * #GoodV
          = ∑ _v ∈ GoodV, (Fintype.card F - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ GoodV,
              #(univ.filter fun a : F => a * MvPolynomial.eval v Q + MvPolynomial.eval v R ≠ 0) :=
            Finset.sum_le_sum hgood_ge
        _ ≤ ∑ v : Fin m → F,
              #(univ.filter fun a : F => a * MvPolynomial.eval v Q + MvPolynomial.eval v R ≠ 0) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    calc (Fintype.card F - 1) ^ (k + 1) * Fintype.card F ^ (m + 1 - (k + 1))
        = (Fintype.card F - 1) * ((Fintype.card F - 1) ^ k * Fintype.card F ^ (m - k)) := by
          rw [pow_succ', mul_assoc, show m + 1 - (k + 1) = m - k by omega]
      _ ≤ (Fintype.card F - 1) * #GoodV := Nat.mul_le_mul_left _ hIH
      _ ≤ _ := htot_ge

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
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i₀, _⟩ := hSne
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by have := i₀.isLt; omega)
  obtain ⟨eVar, Q, R, S', heval_split, hS'_card, hQ_ml, hQ_deg, hQ_coeff⟩ :=
    multilinear_split_coord P S hS hml hdeg hcoeff
  have hQ_nz := multilinear_nonzero_card_ge Q S' hS'_card hQ_ml hQ_deg hQ_coeff
  have hsum_split : ∑ u : Fin (m + 1) → F, ψ (MvPolynomial.eval u P) =
      ∑ v : Fin m → F,
        if MvPolynomial.eval v Q = 0 then (Fintype.card F : ℂ) * ψ (MvPolynomial.eval v R)
        else 0 := by
    rw [Fintype.sum_equiv eVar _ (fun av =>
        ψ (av.fst * MvPolynomial.eval av.snd Q + MvPolynomial.eval av.snd R))
      (fun u => by
        have := heval_split (eVar u).fst (eVar u).snd
        rw [eVar.symm_apply_apply] at this
        rw [this]), Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hQv : MvPolynomial.eval v Q = 0
    · simp [hQv]
    · simp only [hQv, ↓reduceIte]
      simp_rw [AddChar.map_add_eq_mul, ← Finset.sum_mul]
      have h0 : ∑ a : F, ψ (a * MvPolynomial.eval v Q) = 0 := by
        rw [sum_mulShiftAddChar_eq hψ (MvPolynomial.eval v Q), ite_eq_right hQv]
      rw [h0, zero_mul]
  rw [hsum_split, norm_mul, norm_inv, Complex.norm_natCast]
  set qN := Fintype.card F
  have hq_pos : (0 : ℝ) < (qN : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_fn : Fintype.card (Fin (m + 1) → F) = qN * qN ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin, pow_succ']
  let ZeroV : Finset (Fin m → F) := univ.filter fun v => MvPolynomial.eval v Q = 0
  have hnorm_sum : ‖∑ v : Fin m → F,
      if MvPolynomial.eval v Q = 0 then (qN : ℂ) * ψ (MvPolynomial.eval v R) else 0‖ ≤
      (qN : ℝ) * (#ZeroV : ℝ) := by
    calc ‖∑ v : Fin m → F,
          if MvPolynomial.eval v Q = 0 then (qN : ℂ) * ψ (MvPolynomial.eval v R) else 0‖
        ≤ ∑ v : Fin m → F,
            ‖if MvPolynomial.eval v Q = 0 then (qN : ℂ) * ψ (MvPolynomial.eval v R) else 0‖ :=
          norm_sum_le _ _
      _ = ∑ v : Fin m → F,
            if MvPolynomial.eval v Q = 0 then (qN : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          split_ifs
          · rw [norm_mul, Complex.norm_natCast, norm_addChar_eq_one, mul_one]
          · simp
      _ = (qN : ℝ) * (#ZeroV : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            mul_comm]
  have hcomp_card : #ZeroV +
      #(univ.filter fun v : Fin m → F => MvPolynomial.eval v Q ≠ 0) = qN ^ m := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m → F)))
      (p := fun v => MvPolynomial.eval v Q = 0)
    simpa [qN, ZeroV] using this
  have hzero_le : (#ZeroV : ℝ) ≤
      (qN : ℝ) ^ m - ((qN - 1 : ℕ) : ℝ) ^ k * (qN : ℝ) ^ (m - k) := by
    have hle_nat : #ZeroV + (qN - 1) ^ k * qN ^ (m - k) ≤ qN ^ m := by omega
    have hle_R : (#ZeroV : ℝ) + ((qN - 1 : ℕ) : ℝ) ^ k * (qN : ℝ) ^ (m - k) ≤ (qN : ℝ) ^ m := by
      exact_mod_cast hle_nat
    linarith
  have hk_le_m : k ≤ m := by
    have := Finset.card_le_univ S
    simp only [Fintype.card_fin] at this
    omega
  rw [Nat.add_sub_cancel]
  calc (Fintype.card (Fin (m + 1) → F) : ℝ)⁻¹ *
        ‖∑ v : Fin m → F,
          if MvPolynomial.eval v Q = 0 then (qN : ℂ) * ψ (MvPolynomial.eval v R) else 0‖
      ≤ ((qN : ℝ) * (qN : ℝ) ^ m)⁻¹ * ((qN : ℝ) * (#ZeroV : ℝ)) := by
        rw [hcard_fn, Nat.cast_mul, Nat.cast_pow]
        exact mul_le_mul_of_nonneg_left hnorm_sum (by positivity)
    _ = ((qN : ℝ) ^ m)⁻¹ * (#ZeroV : ℝ) := by field_simp [hq_pos.ne']
    _ ≤ ((qN : ℝ) ^ m)⁻¹ * ((qN : ℝ) ^ m - ((qN - 1 : ℕ) : ℝ) ^ k * (qN : ℝ) ^ (m - k)) :=
        mul_le_mul_of_nonneg_left hzero_le (by positivity)
    _ = 1 - (((qN - 1 : ℕ) : ℝ) / (qN : ℝ)) ^ k := by
        have hpow_split : (qN : ℝ) ^ m = (qN : ℝ) ^ k * (qN : ℝ) ^ (m - k) := by
          rw [← pow_add, Nat.add_sub_of_le hk_le_m]
        rw [div_pow, mul_sub, inv_mul_cancel₀ (pow_pos hq_pos _).ne', hpow_split]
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
  have hε_sq_pos : 0 < ε ^ 2 := pow_pos hε0 2
  let C : ℕ := ⌈8 * (Real.log (qN : ℝ) + Real.log 5) / ε ^ 2⌉₊ + 1
  have hC_pos : 1 ≤ C := Nat.succ_le_succ (Nat.zero_le _)
  let n : ℕ := max (2 * d) ((2 * C) ^ (d - 1) * Nat.factorial d * 2 ^ d + 1)
  have hn_2d : 2 * d ≤ n := le_max_left _ _
  have hn_big : (2 * C) ^ (d - 1) * Nat.factorial d * 2 ^ d < n :=
    Nat.lt_of_succ_le (le_max_right _ _)
  let M : ℕ := C * (n + 1)
  have hM_pos : 1 ≤ M := Nat.mul_pos hC_pos (Nat.succ_le_succ (Nat.zero_le _))
  have : NeZero M := ⟨by omega⟩
  have hhoeff : 4 * (qN : ℝ) ^ n * Real.exp (-(M : ℝ) * ε ^ 2 / 8) < 1 := by
    have hlogq : 0 ≤ Real.log (qN : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ qN))
    have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
    have hC_ge : 8 * (Real.log (qN : ℝ) + Real.log 5) / ε ^ 2 ≤ (C : ℝ) := by
      have hceil := Nat.le_ceil (8 * (Real.log (qN : ℝ) + Real.log 5) / ε ^ 2)
      have hcast : (C : ℝ) = (⌈8 * (Real.log (qN : ℝ) + Real.log 5) / ε ^ 2⌉₊ : ℝ) + 1 := by
        simp [C]
      linarith
    have hM_ge : (n : ℝ) * Real.log (qN : ℝ) + Real.log 5 ≤ (M : ℝ) * ε ^ 2 / 8 := by
      have h1 : 8 * (Real.log (qN : ℝ) + Real.log 5) ≤ (C : ℝ) * ε ^ 2 :=
        (div_le_iff₀ hε_sq_pos).mp hC_ge
      have hM_cast : (M : ℝ) = (C : ℝ) * ((n : ℝ) + 1) := by simp [M]
      rw [hM_cast]
      have h2 : (n : ℝ) * Real.log (qN : ℝ) + Real.log 5 ≤
          ((n : ℝ) + 1) * (Real.log (qN : ℝ) + Real.log 5) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith
    have hexp_lt : 4 * (qN : ℝ) ^ n < Real.exp ((M : ℝ) * ε ^ 2 / 8) := by
      have h45 : (4 : ℝ) * (qN : ℝ) ^ n < 5 * (qN : ℝ) ^ n := by
        have : 0 < (qN : ℝ) ^ n := pow_pos hq_pos n
        linarith
      refine h45.trans_le ?_
      have h5q : (5 : ℝ) * (qN : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log (qN : ℝ) + Real.log 5) := by
        rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 5), Real.exp_natCast_mul,
          Real.exp_log hq_pos, mul_comm]
      rw [h5q]
      exact Real.exp_le_exp.mpr hM_ge
    have hexp_neg : Real.exp (-(M : ℝ) * ε ^ 2 / 8) = (Real.exp ((M : ℝ) * ε ^ 2 / 8))⁻¹ := by
      rw [show -(M : ℝ) * ε ^ 2 / 8 = -((M : ℝ) * ε ^ 2 / 8) by ring, Real.exp_neg]
    rw [hexp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact hexp_lt
  obtain ⟨s, hs_bias⟩ := exists_smallBias_list (M := M) hε0 hhoeff
  let D : PMF (Fin n → F) := (PMF.uniformOfFintype (Fin M)).map s
  let Supp : Finset (Fin n → F) :=
    (Finset.univ : Finset (Fin (d - 1) → Fin M)).image fun t => ∑ j : Fin (d - 1), s (t j)
  have hSupp_lt : #Supp < n.choose d := by
    have hSupp_le : #Supp ≤ M ^ (d - 1) := by
      calc #Supp ≤ (Finset.univ : Finset (Fin (d - 1) → Fin M)).card := Finset.card_image_le
        _ = M ^ (d - 1) := by simp
    have hM_le : M ≤ 2 * C * n := by
      have hn1 : 1 ≤ n := by omega
      dsimp only [M]
      nlinarith
    have hchoose_ge : n ^ d ≤ n.choose d * Nat.factorial d * 2 ^ d := by
      have hdesc : n.descFactorial d = n.choose d * Nat.factorial d := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
      have hhalf : ∀ k ≤ d, n ^ k ≤ (2 ^ k) * n.descFactorial k := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          rw [Nat.descFactorial_succ, pow_succ, pow_succ]
          have hstep : n ≤ 2 * (n - k) := by omega
          calc n ^ k * n ≤ (2 ^ k * n.descFactorial k) * (2 * (n - k)) :=
                Nat.mul_le_mul (ih (by omega)) hstep
            _ = 2 ^ k * 2 * ((n - k) * n.descFactorial k) := by ring
      calc n ^ d ≤ 2 ^ d * n.descFactorial d := hhalf d le_rfl
        _ = n.choose d * Nat.factorial d * 2 ^ d := by rw [hdesc]; ring
    have hpow_lt : M ^ (d - 1) * Nat.factorial d * 2 ^ d < n ^ d := by
      have h1 : M ^ (d - 1) ≤ (2 * C) ^ (d - 1) * n ^ (d - 1) := by
        rw [← mul_pow]
        exact Nat.pow_le_pow_left hM_le (d - 1)
      have hnd : n ^ (d - 1) * n = n ^ d := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
      have hpos : 0 < n ^ (d - 1) := pow_pos (by omega) _
      calc M ^ (d - 1) * Nat.factorial d * 2 ^ d
          ≤ (2 * C) ^ (d - 1) * n ^ (d - 1) * Nat.factorial d * 2 ^ d :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
        _ = ((2 * C) ^ (d - 1) * Nat.factorial d * 2 ^ d) * n ^ (d - 1) := by ring
        _ < n * n ^ (d - 1) := Nat.mul_lt_mul_of_pos_right hn_big hpos
        _ = n ^ d := by rw [mul_comm, hnd]
    have hlt_prod : #Supp * (Nat.factorial d * 2 ^ d) < n.choose d * (Nat.factorial d * 2 ^ d) := by
      calc #Supp * (Nat.factorial d * 2 ^ d)
          ≤ M ^ (d - 1) * Nat.factorial d * 2 ^ d := by
            rw [← mul_assoc]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hSupp_le)
        _ < n ^ d := hpow_lt
        _ ≤ n.choose d * (Nat.factorial d * 2 ^ d) := by rw [← mul_assoc]; exact hchoose_ge
    exact Nat.lt_of_mul_lt_mul_right hlt_prod
  let Dom := {S : Finset (Fin n) // #S = d}
  have hDom_card : Fintype.card Dom = n.choose d := by
    have hfilt : (univ.filter fun S : Finset (Fin n) => #S = d) =
        (univ : Finset (Fin n)).powersetCard d := by
      ext S
      simp [Finset.mem_powersetCard]
    rw [Fintype.card_subtype, hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let ev : (Dom → F) →ₗ[F] (Supp → F) :=
    { toFun := fun c x => ∑ S : Dom, c S * ∏ i ∈ S.val, x.val i
      map_add' := fun c₁ c₂ => funext fun x => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => funext fun x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hker_ne : LinearMap.ker ev ≠ ⊥ := by
    intro hbot
    have hrn := LinearMap.finrank_range_add_finrank_ker ev
    rw [hbot, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, hDom_card] at hrn
    have hle : Module.finrank F (LinearMap.range ev) ≤ #Supp := by
      calc Module.finrank F (LinearMap.range ev) ≤ Module.finrank F (Supp → F) :=
            Submodule.finrank_le _
        _ = #Supp := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    omega
  obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  obtain ⟨S₀, hS₀_ne⟩ := Function.ne_iff.mp hc_ne
  let P : MvPolynomial (Fin n) F :=
    ∑ S : Dom, MvPolynomial.monomial (∑ i ∈ S.val, Finsupp.single i 1) (c S)
  have hmon_inj : Function.Injective (fun S : Dom => ∑ i ∈ S.val, Finsupp.single i (1 : ℕ)) := by
    intro S₁ S₂ heq
    refine Subtype.ext (Finset.ext fun i => ?_)
    have hi := congrArg (fun f : Fin n →₀ ℕ => f i) heq
    simp only [Finset.sum_apply', Finsupp.single_apply, Finset.sum_ite_eq'] at hi
    by_cases h1 : i ∈ S₁.val <;> by_cases h2 : i ∈ S₂.val <;> simp [h1, h2] at hi ⊢
  have hP_supp : ∀ t ∈ P.support, ∃ S : Dom, t = ∑ i ∈ S.val, Finsupp.single i 1 := by
    intro t ht
    have ht' := MvPolynomial.mem_support_iff.mp ht
    by_contra hall
    push Not at hall
    apply ht'
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    exact Finset.sum_eq_zero fun S _ => ite_eq_right fun heq => hall S heq.symm
  have hP_ml : ∀ t ∈ P.support, ∀ i, t i ≤ 1 := by
    intro t ht i
    obtain ⟨S, rfl⟩ := hP_supp t ht
    simp only [Finset.sum_apply', Finsupp.single_apply, Finset.sum_ite_eq']
    by_cases hi : i ∈ S.val <;> simp [hi]
  have hP_deg_s : ∀ t ∈ P.support, (t.sum fun _ e => e) ≤ d := by
    intro t ht
    obtain ⟨S, rfl⟩ := hP_supp t ht
    rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => rfl)]
    have hterm : ∀ i : Fin n, (∑ j ∈ S.val, Finsupp.single j (1 : ℕ)) i =
        if i ∈ S.val then 1 else 0 := fun i => by
      simp only [Finset.sum_apply', Finsupp.single_apply, Finset.sum_ite_eq']
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one,
      S.property]
    exact le_rfl
  have hP_deg : P.totalDegree ≤ d := Finset.sup_le hP_deg_s
  have hP_coeff : P.coeff (∑ i ∈ S₀.val, Finsupp.single i 1) ≠ 0 := by
    have heq : P.coeff (∑ i ∈ S₀.val, Finsupp.single i 1) = c S₀ := by
      simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single S₀]
      · simp
      · intro S _ hne
        exact ite_eq_right fun h => hne (hmon_inj h)
      · intro h; exact absurd (Finset.mem_univ S₀) h
    rw [heq]
    exact hS₀_ne
  have hP_eval (x : Fin n → F) :
      MvPolynomial.eval x P = ∑ S : Dom, c S * ∏ i ∈ S.val, x i := by
    simp only [P, map_sum, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun S _ => ?_
    congr 1
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    have hterm (i : Fin n) : x i ^ (∑ j ∈ S.val, Finsupp.single j (1 : ℕ)) i =
        if i ∈ S.val then x i else 1 := by
      simp only [Finset.sum_apply', Finsupp.single_apply, Finset.sum_ite_eq']
      by_cases hi : i ∈ S.val <;> simp [hi]
    simp_rw [hterm, Finset.prod_ite_mem, Finset.univ_inter]
  have hP_vanish : ∀ x ∈ Supp, MvPolynomial.eval x P = 0 := fun x hx => by
    have h0 := congrFun (LinearMap.mem_ker.mp hc_ker) ⟨x, hx⟩
    simpa only [ev, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, hP_eval] using h0
  have hleft_one : ∑ x : Fin n → F,
      ((modSumDist (fun _ : Fin (d - 1) => D) x).toReal : ℂ) * ψ (MvPolynomial.eval x P) = 1 :=
    sum_modSumDist_map_eq_one_of_eq_one s (fun x => ψ (MvPolynomial.eval x P)) fun t => by
      have hxS : (∑ j : Fin (d - 1), s (t j)) ∈ Supp :=
        Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩
      rw [hP_vanish _ hxS, AddChar.map_zero_eq_one]
  have hright_le := norm_uniform_multilinear_le (by omega : 1 ≤ d) hψ P S₀.val S₀.property
    hP_ml hP_deg_s hP_coeff
  refine ⟨n, D, P, hs_bias, hP_deg, ?_⟩
  rw [hleft_one]
  have hrev := norm_sub_norm_le (1 : ℂ)
    ((Fintype.card (Fin n → F) : ℂ)⁻¹ * ∑ u : Fin n → F, ψ (MvPolynomial.eval u P))
  rw [norm_one] at hrev
  linarith

end Cslib.Probability.ViolaFiniteField
