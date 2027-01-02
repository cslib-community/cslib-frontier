/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# The logarithmic integral and primes in arithmetic progressions

Integration by parts shows that `∫ t in 2..x, 1 / log t` is asymptotic to `x / log x`. Therefore
Mathlib's prime number theorem for arithmetic progressions, which is stated with `x / log x`, also
holds with the logarithmic integral.

## Main results

* `Cslib.ForMathlib.Real.isEquivalent_integral_one_div_log`: the asymptotics of the logarithmic
  integral.
* `Cslib.ForMathlib.Nat.tendsto_card_prime_modEq_div_integral_one_div_log`: [Roth2006],
  Theorem 13.34.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006]
-/

public section

open Filter Asymptotics Finset MeasureTheory Topology

namespace Cslib.ForMathlib

private theorem integral_one_div_log_eq {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in (2 : ℝ)..x, 1 / Real.log t =
      x / Real.log x - 2 / Real.log 2 + ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2 := by
  have hpos {t : ℝ} (ht : t ∈ Set.uIcc 2 x) : 1 < t := by
    rw [Set.uIcc_of_le hx] at ht; linarith [ht.1]
  have hint₂ := Chebyshev.intervalIntegrable_one_div_log_sq (a := 2) (b := x) (by norm_num)
    (by linarith)
  have hint₁ : IntervalIntegrable (fun t => 1 / Real.log t) volume 2 x := by
    refine ContinuousOn.intervalIntegrable fun t ht => ContinuousAt.continuousWithinAt ?_
    have h₁ := hpos ht
    have h₂ : Real.log t ≠ 0 := (Real.log_pos h₁).ne'
    have h₃ : t ≠ 0 := by linarith
    fun_prop
  have hderiv : ∀ t ∈ Set.uIcc 2 x, HasDerivAt (fun t => t / Real.log t)
      (1 / Real.log t - 1 / Real.log t ^ 2) t := fun t ht => by
    have h₁ := hpos ht
    have h₂ : Real.log t ≠ 0 := (Real.log_pos h₁).ne'
    have h₃ : t ≠ 0 := by linarith
    have h := (hasDerivAt_id' t).fun_div (Real.hasDerivAt_log h₃) h₂
    have e : (1 * Real.log t - t * t⁻¹) / Real.log t ^ 2 =
        1 / Real.log t - 1 / Real.log t ^ 2 := by field_simp
    exact e ▸ h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint₁.sub hint₂)
  rw [intervalIntegral.integral_sub hint₁ hint₂] at h
  linarith

/-- The logarithmic integral `∫ t in 2..x, 1 / log t` is asymptotic to `x / log x`. -/
theorem Real.isEquivalent_integral_one_div_log :
    (fun x : ℝ => ∫ t in (2 : ℝ)..x, 1 / Real.log t) ~[atTop] fun x => x / Real.log x := by
  have hlog := Real.tendsto_log_atTop
  have hbig : Tendsto (fun x : ℝ => x / Real.log x) atTop atTop := by
    have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h' : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨h, by
        filter_upwards [eventually_gt_atTop 1] with x hx
        exact div_pos (Real.log_pos hx) (by linarith)⟩
    exact h'.inv_tendsto_nhdsGT_zero.congr fun x => by simp
  have h₁ : (fun x : ℝ => x / Real.log x ^ 2) =o[atTop] fun x => x / Real.log x := by
    refine isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [hbig.eventually_gt_atTop 0] with x hx h
      exact absurd h hx.ne'
    · refine (hlog.inv_tendsto_atTop).congr' ?_
      filter_upwards [eventually_gt_atTop 1] with x hx
      have := (Real.log_pos hx).ne'
      have : x ≠ 0 := by linarith
      simp only [Pi.inv_apply]
      field_simp
  have h₂ : (fun _ : ℝ => 2 / Real.log 2) =o[atTop] fun x : ℝ => x / Real.log x :=
    isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp hbig))
  refine ((Chebyshev.integral_one_div_log_sq_isBigO.trans_isLittleO h₁).sub h₂).congr' ?_ .rfl
  filter_upwards [eventually_ge_atTop 2] with x hx
  rw [Pi.sub_apply, integral_one_div_log_eq hx]
  ring

/-- **Prime number theorem for arithmetic progressions, with the logarithmic integral**
([Roth2006], Theorem 13.34): for coprime integers `a > 0` and `b`, the number of primes `p ≤ x` with
`p ≡ b [ZMOD a]` divided by `∫ t in 2..x, 1 / log t` tends to `1 / φ a`. -/
theorem Nat.tendsto_card_prime_modEq_div_integral_one_div_log {a : ℕ} {b : ℤ} (ha : 0 < a)
    (hab : IsCoprime (a : ℤ) b) :
    Tendsto (fun x : ℝ => (#{p ∈ Icc 0 ⌊x⌋₊ | Nat.Prime p ∧ ((p : ℕ) : ℤ) ≡ b [ZMOD a]} : ℝ) /
      ∫ t in (2 : ℝ)..x, 1 / Real.log t) atTop (𝓝 (1 / a.totient)) := by
  have : NeZero a := ⟨ha.ne'⟩
  have ha' : (0 : ℤ) < a := mod_cast ha
  let c := (b % a).toNat
  have hc : (c : ℤ) = b % a := Int.toNat_of_nonneg (Int.emod_nonneg _ ha'.ne')
  have hcop : c.Coprime a := by
    have h : Int.gcd (b % a) a = 1 := by
      rw [Int.gcd_emod, Int.gcd_comm]; exact Int.isCoprime_iff_gcd_eq_one.1 hab
    rwa [← hc, Int.gcd_natCast_natCast] at h
  have h₁ := Nat.tendsto_card_prime_modEq_mul_log_div_atTop hcop
  have h₂ := (isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact (div_pos (by linarith) (Real.log_pos hx)).ne')).1 Real.isEquivalent_integral_one_div_log
  have h := h₁.mul (h₂.inv₀ one_ne_zero)
  rw [inv_one, mul_one, ← one_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hlog := (Real.log_pos hx).ne'
  have hx0 : x ≠ 0 := by linarith
  have hset : {p ∈ Icc 0 ⌊x⌋₊ | Nat.Prime p ∧ ((p : ℕ) : ℤ) ≡ b [ZMOD a]} =
      {p ∈ Ioc 0 ⌊x⌋₊ | Nat.Prime p ∧ p ≡ c [MOD a]} := by
    ext p
    have hmod : (p : ℤ) ≡ b [ZMOD a] ↔ p ≡ c [MOD a] := by
      rw [← Int.natCast_modEq_iff, hc]
      exact ⟨fun h => h.trans (Int.mod_modEq _ _).symm, fun h => h.trans (Int.mod_modEq _ _)⟩
    simp only [mem_filter, mem_Icc, mem_Ioc, hmod]
    constructor
    · exact fun h => ⟨⟨h.2.1.pos, h.1.2⟩, h.2⟩
    · exact fun h => ⟨⟨Nat.zero_le _, h.1.2⟩, h.2⟩
  rw [hset]
  simp only [Pi.div_apply, inv_div]
  field_simp

end Cslib.ForMathlib
