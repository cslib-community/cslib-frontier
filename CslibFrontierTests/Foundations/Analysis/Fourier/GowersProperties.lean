/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Fourier.GowersProperties
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ordinary-Import Tests for Gowers Uniformity Norm Algebra and `U^2` Inverse Theory

Exercises the public module interface of
`CslibFrontier.Foundations.Analysis.Fourier.GowersProperties` under ordinary `module` imports
(without `import all`) on concrete non-vacuous and boundary instances:

* Quadratic phase `P(x) = x^2` on `ZMod 3`: vanishing 3-fold `iterAddDeriv`, `gowersNorm 3 = 1`
  via `gowersNorm_mul_phase`, exact `gowersNormPow 2 = 1 / 3`, and strict `U^2 < U^3` separation.
* Concrete `U^2` = Fourier `L^4` identity and `U^2` inverse theorem on characters over `ZMod 5`
  and `Fin 2 → ZMod 3` (including `U^1 = 0 < 1 = U^2` sharpness for non-degeneracy at `d ≥ 2`),
  and on the point indicator `δ₀` over `ZMod 3` (exact `1 / 27` fourth moment and sharp inverse
  equality `1 / 3 = 1 / 3`).
* Cauchy–Schwarz–Gowers inequality, triangle inequality, norm-algebra invariances, and
  monotonicity `‖𝔼 f‖ ≤ ‖f‖_{U^1} ≤ ‖f‖_{U^2} ≤ ‖f‖_{U^3}`.
* Zero-function and singleton-group (`PUnit`) boundary witnesses.
* Standard-axiom `#guard_msgs (whitespace := lax) in #print axioms` guards on all headline
  theorems.
-/

@[expose] public section

namespace Cslib.Fourier.Tests

open Cslib.Fourier
open scoped BigOperators

section QuadraticPhaseSeparation

/-- Quadratic phase `x ↦ exp(2πi x^2 / 3)` on `ZMod 3`. -/
noncomputable def quadPhaseZMod3 (x : ZMod 3) : ℂ :=
  ZMod.stdAddChar (x ^ 2)

private theorem mulDeriv_quadPhaseZMod3_sum (h : ZMod 3) :
    ∑ x : ZMod 3, mulDeriv h quadPhaseZMod3 x = if h = 0 then (3 : ℂ) else 0 := by
  have hpt (x : ZMod 3) :
      mulDeriv h quadPhaseZMod3 x =
        ZMod.stdAddChar (h ^ 2) * ZMod.stdAddChar (x * (2 * h)) := by
    rw [mulDeriv_apply, quadPhaseZMod3, quadPhaseZMod3,
      ← AddChar.map_neg_eq_conj (ZMod.stdAddChar (N := 3)),
      ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [hpt, ← Finset.mul_sum]
  by_cases hh : h = 0
  · subst hh
    simp
  · rw [ite_eq_right hh]
    have h2h : (2 : ZMod 3) * h ≠ 0 := by
      have hall : ∀ a : ZMod 3, a ≠ 0 → 2 * a ≠ 0 := by decide
      exact hall h hh
    have hsum0 : ∑ x : ZMod 3, ZMod.stdAddChar (x * (2 * h)) = 0 := by
      have hs := AddChar.sum_mulShift (2 * h) (ZMod.isPrimitive_stdAddChar 3)
      simpa only [h2h, ite_false, Nat.cast_zero] using hs
    rw [hsum0, mul_zero]

/-- On `ZMod 3`, the quadratic phase `x ↦ stdAddChar (x^2)` has vanishing 3-fold `iterAddDeriv`,
so `‖f‖_{U^3} = 1`, while `‖f‖_{U^2}^4 = 1 / 3 < 1`, giving strict `U^2 < U^3` separation. -/
theorem quadPhaseZMod3_phase_invariance_and_strict_u2_lt_u3 :
    gowersNorm 3 quadPhaseZMod3 = 1 ∧
      gowersNormPow 2 quadPhaseZMod3 = (1 / 3 : ℂ) ∧
      gowersNorm 2 quadPhaseZMod3 < gowersNorm 3 quadPhaseZMod3 ∧
      gowersNorm 2 quadPhaseZMod3 < 1 := by
  have hdeg3 : ∀ (h : Fin 3 → ZMod 3) (x : ZMod 3),
      iterAddDeriv h (fun y : ZMod 3 => y ^ 2) x = 0 := fun h x => by
    rw [iterAddDeriv_pow_eq_zero (by decide : 2 < 3) h, Pi.zero_apply]
  have hu3 : gowersNorm 3 quadPhaseZMod3 = 1 := by
    have hmul : quadPhaseZMod3 = fun x => (1 : ℂ) * ZMod.stdAddChar (x ^ 2) := by
      funext x
      simp [quadPhaseZMod3]
    rw [hmul,
      gowersNorm_mul_phase (ZMod.stdAddChar (N := 3)) (ZMod.stdAddChar (N := 3)).norm_apply _ _
        hdeg3,
      gowersNorm_const, norm_one]
  have hu2_pow : gowersNormPow 2 quadPhaseZMod3 = (1 / 3 : ℂ) := by
    rw [gowersNormPow_succ_eq_expect_norm_sq 1 quadPhaseZMod3]
    have hsum : ∑ h : Fin 1 → ZMod 3,
        ‖(∑ x : ZMod 3, iterMulDeriv h quadPhaseZMod3 x) / (Fintype.card (ZMod 3) : ℂ)‖ ^ 2 =
          (1 : ℝ) := by
      rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod 3)) _
        (fun h : ZMod 3 =>
          ‖(∑ x : ZMod 3, mulDeriv h quadPhaseZMod3 x) / (3 : ℂ)‖ ^ 2)
        (fun h => by
          have hdef : (default : Fin 1) = 0 := Fin.eq_zero default
          simp only [iterMulDeriv_succ, iterMulDeriv_zero, Equiv.funUnique_apply, hdef,
            ZMod.card, Nat.cast_ofNat])]
      simp_rw [mulDeriv_quadPhaseZMod3_sum]
      rw [Finset.sum_eq_single (0 : ZMod 3)]
      · simp
      · intro h _ hh
        simp [hh]
      · intro h0
        exact absurd (Finset.mem_univ 0) h0
    rw [hsum, pow_one, ZMod.card]
    push_cast
    ring
  have hu2_lt_one : gowersNorm 2 quadPhaseZMod3 < 1 := by
    have hpow4 : gowersNorm 2 quadPhaseZMod3 ^ 4 = (1 / 3 : ℝ) := by
      have h := gowersNorm_pow_two_pow 2 quadPhaseZMod3
      rw [hu2_pow] at h
      simpa only [show (2 : ℕ) ^ 2 = 4 by decide, one_div, norm_inv, Complex.norm_ofNat] using h
    by_contra hge
    push Not at hge
    have h1 : (1 : ℝ) ≤ gowersNorm 2 quadPhaseZMod3 ^ 4 := by
      have := pow_le_pow_left₀ zero_le_one hge 4
      simpa using this
    linarith
  exact ⟨hu3, hu2_pow, hu3.symm ▸ hu2_lt_one, hu2_lt_one⟩

theorem quadPhaseZMod3_correlation_bound :
    ‖𝔼 x : ZMod 3, quadPhaseZMod3 x * starRingEnd ℂ (ZMod.stdAddChar (x ^ 2))‖ ≤
      gowersNorm 3 quadPhaseZMod3 :=
  norm_expect_mul_phase_le_gowersNorm (ZMod.stdAddChar (N := 3))
    (ZMod.stdAddChar (N := 3)).norm_apply quadPhaseZMod3 (fun x : ZMod 3 => x ^ 2) fun h x => by
      rw [iterAddDeriv_pow_eq_zero (by decide : 2 < 3) h, Pi.zero_apply]

end QuadraticPhaseSeparation

section FourierU2AndInverseTests

/-- Character `U^2` norm, Fourier `L^4` identity, and `U^2` inverse theorem on `ZMod 5`. -/
theorem zmod5_character_u2_and_inverse :
    let χ : AddChar (ZMod 5) ℂ := ZMod.stdAddChar
    gowersNorm 2 (fun x => χ x) = 1 ∧
      gowersNormPow 2 (fun x => χ x) = 1 ∧
      (∃ ψ : AddChar (ZMod 5) ℂ, 1 ≤ ‖addCharFourierCoeff (fun x => χ x) ψ‖) ∧
      ‖addCharFourierCoeff (fun x => χ x) χ‖ ≤ gowersNorm 2 (fun x => χ x) := by
  intro χ
  have hu2 : gowersNorm 2 (fun x => χ x) = 1 := gowersNorm_two_addChar χ
  have hpow : gowersNormPow 2 (fun x => χ x) = 1 := by
    rw [gowersNormPow_two_eq_sum_fourier_pow_four]
    simp only [addCharFourierCoeff_char, apply_ite norm, norm_one, norm_zero,
      apply_ite (· ^ 4), one_pow, zero_pow (by decide : 4 ≠ 0), Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Complex.ofReal_one]
  have hL2 : 𝔼 x : ZMod 5, ‖χ x‖ ^ 2 ≤ 1 := by
    simp only [χ.norm_apply, one_pow, Finset.expect_const, Finset.univ_nonempty, le_refl]
  obtain ⟨ψ, hψ⟩ := exists_fourierCoeff_ge_of_gowersNorm_two_of_l2_le_one hL2
  rw [hu2, one_pow] at hψ
  exact ⟨hu2, hpow, ⟨ψ, hψ⟩, norm_addCharFourierCoeff_le_gowersNorm le_rfl (fun x => χ x) χ⟩

/-- Nontrivial character on `Fin 2 → ZMod 3` sending `x ↦ stdAddChar (x 0 + 2 * x 1)`. -/
noncomputable def linearCharFin2ZMod3 : AddChar (Fin 2 → ZMod 3) ℂ where
  toFun x := ZMod.stdAddChar (x 0 + 2 * x 1)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    simp only [Pi.add_apply]
    ring

/-- On `Fin 2 → ZMod 3`, `linearCharFin2ZMod3` witnesses `‖χ‖_{U^1} = 0 < 1 = ‖χ‖_{U^2}`
(showing `d ≥ 2` is sharp in `gowersNorm_eq_zero_iff`) and linear phase invariance. -/
theorem fin2_zmod3_character_sharpness_and_invariance :
    gowersNorm 1 (fun x => linearCharFin2ZMod3 x) = 0 ∧
      gowersNorm 2 (fun x => linearCharFin2ZMod3 x) = 1 ∧
      (fun x => linearCharFin2ZMod3 x) ≠ 0 ∧
      gowersNorm 2 (fun x => (1 : ℂ) * linearCharFin2ZMod3 x) = 1 := by
  have hne_char : linearCharFin2ZMod3 ≠ 0 := by
    intro h0
    have hv := congrArg (fun χ : AddChar (Fin 2 → ZMod 3) ℂ => χ ![1, 0]) h0
    have h1 : ZMod.stdAddChar (1 : ZMod 3) = ZMod.stdAddChar (0 : ZMod 3) := by
      simpa [linearCharFin2ZMod3] using hv
    exact (by decide : (1 : ZMod 3) ≠ 0) (ZMod.injective_stdAddChar h1)
  have hu1 : gowersNorm 1 (fun x => linearCharFin2ZMod3 x) = 0 := by
    rw [gowersNorm_one_eq, ← Fintype.expect_eq_sum_div_card, AddChar.expect_eq_ite,
      ite_eq_right hne_char, norm_zero]
  have hu2 : gowersNorm 2 (fun x => linearCharFin2ZMod3 x) = 1 :=
    gowersNorm_two_addChar linearCharFin2ZMod3
  have hne_fun : (fun x => linearCharFin2ZMod3 x) ≠ 0 := by
    intro h0
    have := (gowersNorm_eq_zero_iff (by decide : 2 ≤ 2) _).mpr h0
    linarith
  have hmul : gowersNorm 2 (fun x => (1 : ℂ) * linearCharFin2ZMod3 x) = 1 := by
    rw [gowersNorm_mul_addChar le_rfl (fun _ => (1 : ℂ)) linearCharFin2ZMod3, gowersNorm_const,
      norm_one]
  exact ⟨hu1, hu2, hne_fun, hmul⟩

/-- Point indicator `δ₀` on `ZMod 3`. -/
def deltaZeroZMod3 (x : ZMod 3) : ℂ :=
  if x = 0 then 1 else 0

/-- Exact Fourier coefficients, Parseval identity, `U^2` fourth moment (`1 / 27`), and sharp
`L^2`-normalized `U^2` inverse theorem on the point indicator `δ₀` over `ZMod 3`. -/
theorem deltaZeroZMod3_fourier_parseval_and_inverse :
    (∀ χ : AddChar (ZMod 3) ℂ, addCharFourierCoeff deltaZeroZMod3 χ = (1 / 3 : ℂ)) ∧
      (∑ χ : AddChar (ZMod 3) ℂ, ‖addCharFourierCoeff deltaZeroZMod3 χ‖ ^ 2 = (1 / 3 : ℝ)) ∧
      gowersNorm 2 deltaZeroZMod3 ^ 4 = (1 / 27 : ℝ) ∧
      (∃ χ : AddChar (ZMod 3) ℂ,
        gowersNorm 2 deltaZeroZMod3 ^ 2 / Real.sqrt (𝔼 x : ZMod 3, ‖deltaZeroZMod3 x‖ ^ 2) ≤
          ‖addCharFourierCoeff deltaZeroZMod3 χ‖) := by
  have hcoeff : ∀ χ : AddChar (ZMod 3) ℂ, addCharFourierCoeff deltaZeroZMod3 χ = (1 / 3 : ℂ) := by
    intro χ
    rw [addCharFourierCoeff_eq_inv_mul_sum, Finset.sum_eq_single (0 : ZMod 3)]
    · simp [deltaZeroZMod3, ZMod.card]
    · intro x _ hx
      simp [deltaZeroZMod3, hx]
    · intro h0
      exact absurd (Finset.mem_univ 0) h0
  have hnorm (χ : AddChar (ZMod 3) ℂ) : ‖addCharFourierCoeff deltaZeroZMod3 χ‖ = (1 / 3 : ℝ) := by
    rw [hcoeff χ]
    norm_num
  have hparseval :
      ∑ χ : AddChar (ZMod 3) ℂ, ‖addCharFourierCoeff deltaZeroZMod3 χ‖ ^ 2 = (1 / 3 : ℝ) := by
    simp_rw [hnorm]
    simp only [Finset.sum_const, Finset.card_univ, AddChar.card_eq, ZMod.card, nsmul_eq_mul]
    norm_num
  have hu2 : gowersNorm 2 deltaZeroZMod3 ^ 4 = (1 / 27 : ℝ) := by
    rw [gowersNorm_two_pow_four_eq_sum_fourier_pow_four]
    simp_rw [hnorm]
    simp only [Finset.sum_const, Finset.card_univ, AddChar.card_eq, ZMod.card, nsmul_eq_mul]
    norm_num
  have hne : deltaZeroZMod3 ≠ 0 := by
    intro h0
    have := congrFun h0 (0 : ZMod 3)
    simp [deltaZeroZMod3] at this
  exact ⟨hcoeff, hparseval, hu2, exists_fourierCoeff_ge_of_gowersNorm_two hne⟩

end FourierU2AndInverseTests

section AlgebraTriangleAndBoundaryTests

/-- Concrete Cauchy–Schwarz–Gowers, triangle inequality, monotonicity chain, and norm-algebra
invariances on `ZMod 3`. -/
theorem zmod3_csg_triangle_mono_and_invariances :
    ‖gowersInner 2 (fun ω => if ω 0 then deltaZeroZMod3 else fun _ => (1 : ℂ))‖ ≤
        ∏ ω : Fin 2 → Bool, gowersNorm 2 (if ω 0 then deltaZeroZMod3 else fun _ => (1 : ℂ)) ∧
      gowersNorm 2 (deltaZeroZMod3 + fun _ => (1 : ℂ)) ≤
        gowersNorm 2 deltaZeroZMod3 + 1 ∧
      ‖𝔼 x : ZMod 3, deltaZeroZMod3 x‖ ≤ gowersNorm 1 deltaZeroZMod3 ∧
      gowersNorm 1 deltaZeroZMod3 ≤ gowersNorm 2 deltaZeroZMod3 ∧
      gowersNorm 2 deltaZeroZMod3 ≤ gowersNorm 3 deltaZeroZMod3 ∧
      gowersNorm 2 ((2 : ℂ) • deltaZeroZMod3) = 2 * gowersNorm 2 deltaZeroZMod3 ∧
      gowersNorm 2 (-deltaZeroZMod3) = gowersNorm 2 deltaZeroZMod3 ∧
      gowersNorm 2 (fun x => starRingEnd ℂ (deltaZeroZMod3 x)) = gowersNorm 2 deltaZeroZMod3 ∧
      gowersNorm 2 (fun x => deltaZeroZMod3 (x + 1)) = gowersNorm 2 deltaZeroZMod3 ∧
      gowersNorm 2 deltaZeroZMod3 ≤ 1 := by
  have htri : gowersNorm 2 (deltaZeroZMod3 + fun _ => (1 : ℂ)) ≤
      gowersNorm 2 deltaZeroZMod3 + 1 := by
    have h := gowersNorm_add_le 2 deltaZeroZMod3 (fun _ => (1 : ℂ))
    rwa [gowersNorm_const, norm_one] at h
  have hsmul : gowersNorm 2 ((2 : ℂ) • deltaZeroZMod3) = 2 * gowersNorm 2 deltaZeroZMod3 := by
    rw [gowersNorm_const_smul]
    norm_num
  have hbd : gowersNorm 2 deltaZeroZMod3 ≤ 1 :=
    gowersNorm_le_one_of_norm_le_one 2 fun x => by
      unfold deltaZeroZMod3
      split_ifs <;> norm_num
  exact ⟨norm_gowersInner_le_prod_gowersNorm 2 _, htri, norm_expect_le_gowersNorm 1 _,
    gowersNorm_le_succ 1 _, gowersNorm_le_succ 2 _, hsmul, gowersNorm_neg 2 _,
    gowersNorm_conj 2 _, gowersNorm_translate 2 _ 1, hbd⟩

/-- Zero-function and singleton-group (`PUnit`) boundary witnesses. -/
theorem punit_and_zero_boundary (d : ℕ) (c : ℂ) :
    gowersNorm d (0 : PUnit.{1} → ℂ) = 0 ∧
      gowersNorm d (fun _ : PUnit.{1} => c) = ‖c‖ ∧
      gowersInner d (fun _ => (fun _ : PUnit.{1} => c)) =
        gowersNormPow d (fun _ : PUnit.{1} => c) ∧
      (gowersNorm 2 (fun _ : PUnit.{1} => c) = 0 ↔ c = 0) := by
  have hzero_iff : gowersNorm 2 (fun _ : PUnit.{1} => c) = 0 ↔ c = 0 := by
    rw [gowersNorm_eq_zero_iff le_rfl]
    constructor
    · intro h
      exact congrFun h PUnit.unit
    · rintro rfl
      rfl
  exact ⟨gowersNorm_zero d, gowersNorm_const d c, gowersInner_const d (fun _ : PUnit.{1} => c),
    hzero_iff⟩

end AlgebraTriangleAndBoundaryTests

section AxiomGuards

/--
info: 'Cslib.Fourier.gowersInner_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Fourier.gowersInner_const

/--
info: 'Cslib.Fourier.norm_gowersInner_le_prod_gowersNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Fourier.norm_gowersInner_le_prod_gowersNorm

/--
info: 'Cslib.Fourier.gowersNorm_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Fourier.gowersNorm_add_le

/--
info: 'Cslib.Fourier.gowersNorm_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Fourier.gowersNorm_eq_zero_iff

/--
info: 'Cslib.Fourier.gowersNorm_mul_phase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Fourier.gowersNorm_mul_phase

/--
info: 'Cslib.Fourier.norm_expect_mul_phase_le_gowersNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Fourier.norm_expect_mul_phase_le_gowersNorm

/--
info: 'Cslib.Fourier.sum_norm_sq_addCharFourierCoeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Fourier.sum_norm_sq_addCharFourierCoeff

/--
info: 'Cslib.Fourier.gowersNormPow_two_eq_sum_fourier_pow_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Fourier.gowersNormPow_two_eq_sum_fourier_pow_four

/--
info: 'Cslib.Fourier.exists_fourierCoeff_ge_of_gowersNorm_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Fourier.exists_fourierCoeff_ge_of_gowersNorm_two

/--
info: 'Cslib.Fourier.exists_fourierCoeff_ge_of_gowersNorm_two_of_l2_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Fourier.exists_fourierCoeff_ge_of_gowersNorm_two_of_l2_le_one

end AxiomGuards

end Cslib.Fourier.Tests
