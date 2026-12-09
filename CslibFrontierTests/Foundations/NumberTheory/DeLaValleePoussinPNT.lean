/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Foundations.NumberTheory.DeLaValleePoussinPNT

/-!
# Non-Vacuous Witnesses and Axiom Audit for `DeLaValleePoussinPNT`

Verifies concrete numerical evaluations of `chebyshevPsi1`, concrete vertical-strip and
zero-free-region instantiations of `riemannZeta` and `deriv riemannZeta` at `s = 1 + 4i`,
exact Euler–Maclaurin and Perron/Mellin identities, quantitative de la Vallée Poussin and
arbitrary-inverse-polylogarithmic `ψ`/`θ` PNT bounds, and standard axioms for all 16 public
declarations.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.NumberTheory.DeLaValleePoussinPNT

open Complex MeasureTheory Set Finset
open Cslib.NumberTheory.DeLaValleePoussinPNT

/-! ### 1. Concrete `chebyshevPsi1` and Zero-Free Region Witnesses -/

/-- Concrete nontrivial evaluations `chebyshevPsi1 3 = log 2` and
`chebyshevPsi1 4 = 2 * log 2 + log 3`. -/
example : chebyshevPsi1 3 = Real.log 2 ∧ chebyshevPsi1 4 = 2 * Real.log 2 + Real.log 3 := by
  have hfl3 : ⌊(3 : ℝ)⌋₊ = 3 := by norm_num
  have hfl4 : ⌊(4 : ℝ)⌋₊ = 4 := by norm_num
  have hL2 : ArithmeticFunction.vonMangoldt 2 = Real.log 2 := by
    rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two, Nat.cast_ofNat]
  have hL3 : ArithmeticFunction.vonMangoldt 3 = Real.log 3 := by
    rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three, Nat.cast_ofNat]
  constructor
  · unfold chebyshevPsi1
    rw [hfl3, show Finset.Ioc 0 3 = {1, 2, 3} by decide]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton,
      Nat.cast_one, Nat.cast_ofNat, ArithmeticFunction.vonMangoldt_apply_one, hL2]
    ring
  · unfold chebyshevPsi1
    rw [hfl4, show Finset.Ioc 0 4 = {1, 2, 3, 4} by decide]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)), Finset.sum_singleton,
      Nat.cast_one, Nat.cast_ofNat, ArithmeticFunction.vonMangoldt_apply_one, hL2, hL3]
    ring

/-- Concrete instantiation of the strip bounds, 3-4-1 inequality, and zero-free region lower bound
at `s = 1 + 4i`. -/
example :
    0 < dlvpZeroFreeConst ∧
      ‖riemannZeta (1 + 4 * I)‖ ≤ 15 * Real.log 4 ∧
      ‖deriv riemannZeta (1 + 4 * I)‖ ≤ 68 * (Real.log 4) ^ 2 ∧
      1 ≤ ‖riemannZeta (1 + (1 : ℝ))‖ ^ 3 * ‖riemannZeta (1 + (1 : ℝ) + (4 : ℝ) * I)‖ ^ 4 *
        ‖riemannZeta (1 + (1 : ℝ) + (2 * (4 : ℝ)) * I)‖ ∧
      riemannZeta (1 + 4 * I) ≠ 0 ∧
      (1 / 2) * (810 : ℝ) ^ (-(1 / 4 : ℝ)) * dlvpZeroFreeConst ^ ((3 : ℝ) / 4) /
        (Real.log 4) ^ 7 ≤ ‖riemannZeta (1 + 4 * I)‖ := by
  have hre : (1 + 4 * I : ℂ).re = 1 := by simp only [add_re, one_re, mul_re, re_ofNat, I_re,
    im_ofNat, I_im, mul_zero, mul_one, sub_self, add_zero]
  have him : |(1 + 4 * I : ℂ).im| = 4 := by simp only [add_im, one_im, mul_im, re_ofNat, I_im,
    im_ofNat, I_re, mul_one, mul_zero, add_zero, zero_add]; norm_num
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlo1 : 1 - 1 / (2 * Real.log |(1 + 4 * I : ℂ).im|) ≤ (1 + 4 * I : ℂ).re := by
    rw [hre, him]; linarith [div_pos zero_lt_one (mul_pos two_pos hlog4)]
  have hlo2 : 1 - dlvpZeroFreeConst / (Real.log |(1 + 4 * I : ℂ).im|) ^ 9 ≤
      (1 + 4 * I : ℂ).re := by
    rw [hre, him]; linarith [div_pos dlvpZeroFreeConst_pos (pow_pos hlog4 9)]
  have hhi2 : (1 + 4 * I : ℂ).re ≤
      1 + dlvpZeroFreeConst / (Real.log |(1 + 4 * I : ℂ).im|) ^ 9 := by
    rw [hre, him]; linarith [div_pos dlvpZeroFreeConst_pos (pow_pos hlog4 9)]
  have hzf := riemannZeta_ne_zero_of_dlvp_region (s := 1 + 4 * I) (by rw [him]; norm_num) hlo2
  refine ⟨dlvpZeroFreeConst_pos, ?_, ?_,
    norm_riemannZeta_three_four_one zero_lt_one 4, hzf.left, ?_⟩
  · simpa only [him] using norm_riemannZeta_le_of_re_ge (s := 1 + 4 * I)
      (by rw [him]; norm_num) hlo1 (by rw [hre]; norm_num)
  · simpa only [him] using norm_deriv_riemannZeta_le_of_re_ge (s := 1 + 4 * I)
      (by rw [him]; norm_num) hlo1 (by rw [hre]; norm_num)
  · simpa only [him] using hzf.right hhi2

/-- Concrete Euler–Maclaurin and Perron/Mellin identities plus quantitative PNT outputs (including
degree-`20` inverse-polylogarithmic `Chebyshev.theta` error). -/
example :
    (riemannZeta 2 =
      ∑ n ∈ Finset.Icc (1 : ℕ) 1, (n : ℂ) ^ (-(2 : ℂ)) + (1 : ℂ) ^ (1 - (2 : ℂ)) / (2 - 1) -
        2 * ∫ u in Ioi (1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(2 : ℂ) - 1)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 3 ≤ |s.im| →
      1 - dlvpZeroFreeConst / (Real.log |s.im|) ^ 9 ≤ s.re → s.re ≤ 2 →
      ‖-deriv riemannZeta s / riemannZeta s‖ ≤ C * (Real.log |s.im|) ^ 9) ∧
    (((chebyshevPsi1 3 - (3 - 1) ^ 2 / 2 : ℝ) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, (-deriv riemannZeta ((2 : ℂ) + (t : ℂ) * I) /
            riemannZeta ((2 : ℂ) + (t : ℂ) * I) - 1 / (((2 : ℂ) + (t : ℂ) * I) - 1)) *
          ((3 : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I + 1) /
            (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I + 1)))) ∧
    (∃ C c x₀ : ℝ, 0 < C ∧ 0 < c ∧ 2 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        |chebyshevPsi1 x - x ^ 2 / 2| ≤
          C * x ^ 2 * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10))) ∧
    (∃ C x₀ : ℝ, 0 < C ∧ 2 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → |Chebyshev.psi x - x| ≤ C * x / (Real.log x) ^ 20) ∧
    (∃ C x₀ : ℝ, 0 < C ∧ 2 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → |Chebyshev.theta x - x| ≤ C * x / (Real.log x) ^ 20) :=
  ⟨by simpa only [Nat.cast_one] using
      riemannZeta_eq_eulerMaclaurin (N := 1) le_rfl (s := 2) (by norm_num) (by norm_num),
    norm_neg_logDeriv_riemannZeta_le_of_dlvp,
    by simpa only [Complex.ofReal_ofNat] using
      chebyshevPsi1_sub_eq_vertical_integral (x := 3) (c := 2) (by norm_num) (by norm_num),
    exists_chebyshevPsi1_dlvp_bound,
    exists_chebyshevPsi_sub_le_div_log_pow 20,
    exists_chebyshevTheta_sub_le_div_log_pow 20⟩

/-! ### 2. Axiom Audit (All 16 Public Declarations) -/

/--
info: 'Cslib.NumberTheory.DeLaValleePoussinPNT.chebyshevPsi1'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chebyshevPsi1
/--
info: 'Cslib.NumberTheory.DeLaValleePoussinPNT.riemannZeta_eq_eulerMaclaurin'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms riemannZeta_eq_eulerMaclaurin
/--
info: 'Cslib.NumberTheory.DeLaValleePoussinPNT.deriv_riemannZeta_eq_eulerMaclaurin'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms deriv_riemannZeta_eq_eulerMaclaurin
/--
info: 'Cslib.NumberTheory.DeLaValleePoussinPNT.norm_riemannZeta_le_of_re_ge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_riemannZeta_le_of_re_ge
/--
info: 'Cslib.NumberTheory.DeLaValleePoussinPNT.norm_deriv_riemannZeta_le_of_re_ge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_deriv_riemannZeta_le_of_re_ge
/--
info: 'Cslib.NumberTheory.DeLaValleePoussinPNT.norm_riemannZeta_three_four_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_riemannZeta_three_four_one
/--
info: 'Cslib.NumberTheory.DeLaValleePoussinPNT.dlvpZeroFreeConst'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dlvpZeroFreeConst
/--
info: 'Cslib.NumberTheory.DeLaValleePoussinPNT.dlvpZeroFreeConst_pos'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dlvpZeroFreeConst_pos
/--
info: 'Cslib.NumberTheory.DeLaValleePoussinPNT.riemannZeta_ne_zero_of_dlvp_region'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms riemannZeta_ne_zero_of_dlvp_region
/--
info: 'Cslib.NumberTheory.DeLaValleePoussinPNT.norm_neg_logDeriv_riemannZeta_le_of_dlvp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_neg_logDeriv_riemannZeta_le_of_dlvp
/--
info: 'Cslib.NumberTheory.DeLaValleePoussinPNT.chebyshevPsi1_sub_eq_vertical_integral'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chebyshevPsi1_sub_eq_vertical_integral
/--
info: 'Cslib.NumberTheory.DeLaValleePoussinPNT.exists_chebyshevPsi1_dlvp_bound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_chebyshevPsi1_dlvp_bound
/--
info: 'Cslib.NumberTheory.DeLaValleePoussinPNT.exists_chebyshevPsi_dlvp_bound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_chebyshevPsi_dlvp_bound
/--
info: 'Cslib.NumberTheory.DeLaValleePoussinPNT.exists_chebyshevTheta_dlvp_bound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_chebyshevTheta_dlvp_bound
/--
info: 'Cslib.NumberTheory.DeLaValleePoussinPNT.exists_chebyshevPsi_sub_le_div_log_pow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_chebyshevPsi_sub_le_div_log_pow
/--
info: 'Cslib.NumberTheory.DeLaValleePoussinPNT.exists_chebyshevTheta_sub_le_div_log_pow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_chebyshevTheta_sub_le_div_log_pow

end CslibFrontierTests.Foundations.NumberTheory.DeLaValleePoussinPNT
