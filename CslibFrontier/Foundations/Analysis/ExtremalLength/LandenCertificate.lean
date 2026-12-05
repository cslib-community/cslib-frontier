/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/
module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.ExtremalLength.Landen
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Rational certificates for the Landen bounds

The Landen bounds of `Landen.lean` end in a real inequality with `log` and `π`
(`Complex.le_mul_of_twoSlitCap_le_mul`). This file puts those transcendental pieces behind
rational enclosures with proved soundness, so that a whole comparison of two two-slit rings is a
single Boolean check on `ℚ` that the kernel can decide.

* `Real.expUpper D r y` is a rational upper bound on `exp y` for `0 ≤ y < 2 ^ r`: the bound
  `exp x ≤ 1 / (1 - x)` at `x = y / 2 ^ r`, squared `r` times, rounding up to the grid `1 / D`
  after each squaring (`Real.exp_le_expUpper`).
* `Real.logLowerOk D r x ℓ` checks `exp ℓ ≤ expUpper D r ℓ ≤ x`, hence `ℓ ≤ log x`
  (`Real.le_log_of_logLowerOk`).
* `Complex.landenCertOk` bundles an up-chain for `s`, a down-chain for `s'`, two `log` lower
  bounds and an upper bound `p` on `π` (checked against Mathlib's `Real.pi_lt_d6`), and checks
  `d * 2 ^ (n + m) * p ^ 2 < ℓA * ℓB`. If it holds, then `twoSlitCap s ≤ d * twoSlitCap s'` is
  false (`Complex.not_twoSlitCap_le_mul`): no rational map of degree `d` can map the first ring
  into the second.

The last statement is the one a minimum-order checker calls: the filter theorem gives
`twoSlitCap s ≤ d * twoSlitCap s'` for a filter of degree `d`, and the certificate refutes it.

## Implementation notes

The comparison `(2 / π) log A / 2 ^ n ≤ d * 2 ^ m * (2 π / log B)` of
`Complex.le_mul_of_twoSlitCap_le_mul` is equivalent to `log A * log B ≤ d * 2 ^ (n + m) * π ^ 2`,
so only lower bounds on the two logarithms and an upper bound on `π` are needed. The relative
error of `expUpper` is about `y ^ 2 / 2 ^ (r + 1)` plus `r` roundings of size `1 / D`.
-/

@[expose] public section

open Real

namespace Real

/-- Round a rational up to the grid `1 / D`: `⌈q * D⌉ / D`. -/
def roundUp (D : ℕ) (q : ℚ) : ℚ := ⌈q * D⌉ / D

/-- `roundUp` rounds up. -/
theorem le_roundUp {D : ℕ} (hD : 0 < D) (q : ℚ) : q ≤ roundUp D q := by
  rw [roundUp, le_div_iff₀ (by exact_mod_cast hD)]
  exact Int.le_ceil _

/-- A rational upper bound on `exp y` for `0 ≤ y < 2 ^ r`: `1 / (1 - y / 2 ^ r)`, squared `r`
times with rounding up to the grid `1 / D` after each squaring. -/
def expUpper (D : ℕ) : ℕ → ℚ → ℚ
  | 0, y => 1 / (1 - y)
  | r + 1, y => roundUp D (expUpper D r (y / 2) ^ 2)

/-- **Soundness of `expUpper`.** For `0 ≤ y < 2 ^ r`, `exp y ≤ expUpper D r y`. -/
theorem exp_le_expUpper {D : ℕ} (hD : 0 < D) (r : ℕ) {y : ℚ} (hy0 : 0 ≤ y) (hy : y < 2 ^ r) :
    exp y ≤ expUpper D r y := by
  induction r generalizing y with
  | zero =>
    rw [pow_zero] at hy
    simp only [expUpper]
    push_cast
    exact exp_bound_div_one_sub_of_interval (by exact_mod_cast hy0) (by exact_mod_cast hy)
  | succ r ih =>
    have h2 := ih (y := y / 2) (by positivity) (by rw [pow_succ] at hy; linarith)
    simp only [expUpper]
    calc exp y = exp ((y / 2 : ℚ) : ℝ) ^ 2 := by
          rw [← exp_natCast_mul]; push_cast; ring_nf
      _ ≤ ((expUpper D r (y / 2) : ℚ) : ℝ) ^ 2 := by gcongr
      _ ≤ _ := by exact_mod_cast le_roundUp hD _

/-- The check that `ℓ` is a lower bound on `log x`: `0 ≤ ℓ < 2 ^ r` and
`expUpper D r ℓ ≤ x`. -/
def logLowerOk (D r : ℕ) (x ℓ : ℚ) : Bool :=
  decide (0 < D) && decide (0 ≤ ℓ) && decide (ℓ < 2 ^ r) && decide (expUpper D r ℓ ≤ x)

/-- **Soundness of `logLowerOk`.** -/
theorem le_log_of_logLowerOk {D r : ℕ} {x ℓ : ℚ} (h : logLowerOk D r x ℓ = true) :
    (ℓ : ℝ) ≤ log x := by
  simp only [logLowerOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hD, h0⟩, hr⟩, hx⟩ := h
  have he := (exp_le_expUpper hD r h0 hr).trans (by exact_mod_cast hx : (expUpper D r ℓ : ℝ) ≤ x)
  rw [← exp_le_exp, exp_log ((exp_pos _).trans_le he)]
  exact he

end Real

namespace Complex

/-- The final `log` argument `(1 + e) / (1 - e)` of an up-chain, as a rational. -/
def upLogArg (s : ℚ) (ts : List ℚ) : ℚ := (1 + upEnd s ts) / (1 - upEnd s ts)

/-- **The Landen certificate check.** The certificate consists of an up-chain `ts` for the inner
plate `s`, a down-chain `us` with annulus parameter `b` for the inner plate `s'`, lower bounds
`ℓA` on `log ((1 + e) / (1 - e))` and `ℓB` on `log (1 / b)` (each checked by `logLowerOk` with
grid `D` and `r` squarings), and an upper bound `p ≥ 3.141593 > π`. It checks
`d * 2 ^ (n + m) * p ^ 2 < ℓA * ℓB`, where `n = ts.length` and `m = us.length`. -/
def landenCertOk (s s' : ℚ) (d : ℕ) (ts us : List ℚ) (b : ℚ) (D r : ℕ) (ℓA ℓB p : ℚ) :
    Bool :=
  upChainOk s ts && downChainOk s' us b && logLowerOk D r (upLogArg s ts) ℓA &&
    logLowerOk D r (1 / b) ℓB && decide ((3141593 : ℚ) / 1000000 ≤ p) &&
    decide (d * 2 ^ (ts.length + us.length) * p ^ 2 < ℓA * ℓB)

/-- **Soundness of the Landen certificate.** If `landenCertOk` holds, then
`twoSlitCap s ≤ d * twoSlitCap s'` is false: no rational map of degree at most `d` sends the
two-slit ring with inner plate `[0, s]` into the one with inner plate `[0, s']` in the sense of
the pull-back lemma `condenserCap_le_mul_of_rational`. -/
theorem not_twoSlitCap_le_mul {s s' : ℚ} {d : ℕ} {ts us : List ℚ} {b : ℚ} {D r : ℕ}
    {ℓA ℓB p : ℚ} (h : landenCertOk s s' d ts us b D r ℓA ℓB p = true) :
    ¬ twoSlitCap s ≤ d * twoSlitCap s' := by
  intro hcap
  simp only [landenCertOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hup, hdown⟩, hA⟩, hB⟩, hp⟩, hlt⟩ := h
  have key := le_mul_of_twoSlitCap_le_mul (ENNReal.natCast_ne_top d) hcap ts us b hup hdown
  rw [ENNReal.toReal_natCast] at key
  have hA' := le_log_of_logLowerOk hA
  have hB' := le_log_of_logLowerOk hB
  have hA0 : (0 : ℝ) ≤ ℓA := by
    simp only [logLowerOk, Bool.and_eq_true, decide_eq_true_eq] at hA
    exact_mod_cast hA.1.1.2
  have hB0 : (0 : ℝ) ≤ ℓB := by
    simp only [logLowerOk, Bool.and_eq_true, decide_eq_true_eq] at hB
    exact_mod_cast hB.1.1.2
  simp only [upLogArg] at hA'
  push_cast at hA' hB'
  set LA := Real.log ((1 + (upEnd s ts : ℝ)) / (1 - upEnd s ts))
  set LB := Real.log (1 / (b : ℝ))
  have hLB : 0 < LB := by
    by_contra hneg
    have : (ℓA : ℝ) * ℓB ≤ 0 := by
      have : (ℓB : ℝ) ≤ 0 := hB'.trans (not_lt.mp hneg)
      nlinarith
    have hlt' : ((d * 2 ^ (ts.length + us.length) * p ^ 2 : ℚ) : ℝ) < ℓA * ℓB := by
      exact_mod_cast hlt
    have : (0 : ℝ) ≤ ((d * 2 ^ (ts.length + us.length) * p ^ 2 : ℚ) : ℝ) := by positivity
    linarith
  have hpi : π ≤ p := by
    have : ((3141593 : ℚ) / 1000000 : ℝ) ≤ p := by exact_mod_cast hp
    have h6 := Real.pi_lt_d6
    norm_num at this h6 ⊢
    linarith
  have hpos : 0 < π := Real.pi_pos
  -- `(2 / π) LA / 2 ^ n ≤ d 2 ^ m (2 π / LB)` gives `LA * LB ≤ d 2 ^ (n + m) π ^ 2`
  have hprod : LA * LB ≤ d * 2 ^ (ts.length + us.length) * π ^ 2 := by
    have hc : 0 ≤ π * 2 ^ ts.length * LB / 2 := by positivity
    have k2 := mul_le_mul_of_nonneg_right key hc
    have e1 : 2 / π * LA / 2 ^ ts.length * (π * 2 ^ ts.length * LB / 2) = LA * LB := by
      field_simp
    have e2 : (d : ℝ) * (2 ^ us.length * (2 * π / LB)) * (π * 2 ^ ts.length * LB / 2) =
        d * 2 ^ (ts.length + us.length) * π ^ 2 := by
      field_simp
      ring
    rw [e1, e2] at k2
    exact k2
  have hlt' : ((d * 2 ^ (ts.length + us.length) * p ^ 2 : ℚ) : ℝ) < ℓA * ℓB := by
    exact_mod_cast hlt
  push_cast at hlt'
  have h1 : (ℓA : ℝ) * ℓB ≤ LA * LB :=
    mul_le_mul hA' hB' hB0 (hA0.trans hA')
  have h2 : (d : ℝ) * 2 ^ (ts.length + us.length) * π ^ 2 ≤
      d * 2 ^ (ts.length + us.length) * (p : ℝ) ^ 2 := by
    gcongr
  linarith

end Complex
