/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.Dichotomy
public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.NoPorts
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The exponential bound for the incidence-graph 2-CNF from the bounds of its two cases

This file does not prove Theorem 1 of the manuscript of #8623
[Anonymous, Theorem 1][Anonymous2026MonotoneCNF]. It proves the last step of its proof in every
characteristic: the `2 ^ (N ^ δ)` bound follows from the bound of the ports case
(`Cslib.Circuits.IncidenceCNF.PortsHCBound`) or from the bound of the no-ports case, both taken as
hypotheses. In a characteristic without ports, the proof of Theorem 1 bounds the dictionaries of
small factors that a syntactically multilinear circuit provides for every Vandermonde minor table
[Anonymous, Section 9][Anonymous2026MonotoneCNF]; here that bound is
`Cslib.Circuits.NoPortsDictionaryBound`, proved from the sources of
`Cslib.Circuits.DictionarySources` by `Cslib.Circuits.noPortsDictionaryBound_of_dictionarySources`.

With `d ≈ √n / 4` sites of `a ≈ d ^ (α / 2)` columns and factors of `t = ⌊d ^ α⌋` columns, a
circuit with `s` gates and `log s < d ^ (α / 3)` gives, through the dictionary lemma and
Corollary 8 (`Cslib.Circuits.IncidenceCNF.exists_vandermondeDictionaryRepresentable`), a dictionary
whose bound fails for every large `d`. So `log s ≥ d ^ (α / 3) = Ω(n ^ (α / 6))`, and circuits need
`2 ^ (N ^ δ)` gates for some `δ > 0` (`Cslib.Circuits.IncidenceCNF.exists_rpow_le_size_of_bounds`).
The exponent is not optimized: the manuscript chooses `d ≈ n / (2 a)` and gets
`log s = Ω(N ^ (α / (6 + 3 α)))`.

This is not Theorem 1: the bounds of the two cases are steps of its proof taken as hypotheses (see
`Cslib.Circuits.IncidenceCNF.PortsHCBound` and `Cslib.Circuits.DictionarySources`), whose proofs
remain open under #8623, and the case split on ports is left to the layer that proves them.

## Main results

* `Cslib.Circuits.IncidenceCNF.exists_rpow_le_size_of_bounds`: the `2 ^ (N ^ δ)` bound from the
  ports bound or the dictionary bound (a step of Theorem 1, not Theorem 1).
* `Cslib.Circuits.IncidenceCNF.exists_rpow_le_size_of_isDeterministicDecomposable_of_bounds`: the
  same step for deterministic decomposable circuits (a step of Corollary 2, not Corollary 2).

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Theorem 1 and Section 9][Anonymous2026MonotoneCNF]
-/

public section

namespace Cslib.Circuits.IncidenceCNF

open Filter Real

/-! ### Asymptotics -/

/-- `C log x ^ k ≤ x ^ β` for every large `x`, when `β > 0`. -/
private theorem eventually_mul_log_pow_le (C : ℝ) (k : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ x : ℝ in atTop, C * log x ^ k ≤ x ^ β := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hβ).def
    (by positivity : (0 : ℝ) < 1 / (|C| + 1))
  filter_upwards [h, eventually_ge_atTop 1] with x hx hx1
  have hl : 0 ≤ log x := log_nonneg hx1
  rw [Real.norm_of_nonneg (rpow_nonneg hl _), Real.norm_of_nonneg (by positivity),
    rpow_natCast] at hx
  have hk : 0 ≤ log x ^ k := pow_nonneg hl k
  calc C * log x ^ k ≤ (|C| + 1) * log x ^ k :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) hk
    _ ≤ (|C| + 1) * (1 / (|C| + 1) * x ^ β) := by gcongr
    _ = x ^ β := by field_simp

/-- `√(log (2 x)) ≤ 2 + log x` for `x ≥ 1`. -/
private theorem sqrt_log_two_mul_le {x : ℝ} (hx : 1 ≤ x) : √(log (2 * x)) ≤ 2 + log x := by
  have hl : 0 ≤ log x := log_nonneg hx
  have h2 : log 2 ≤ 1 := by
    have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hy : log (2 * x) = log 2 + log x := log_mul (by norm_num) (by positivity)
  have hy0 : 0 ≤ log (2 * x) := by rw [hy]; linarith [log_pos (by norm_num : (1 : ℝ) < 2)]
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith

/-- `log (x a) ≤ 2 log x` for `0 < a ≤ x`. -/
private theorem log_mul_le_two_mul_log {x a : ℝ} (ha : 0 < a) (hax : a ≤ x) :
    log (x * a) ≤ 2 * log x := by
  have hx0 : 0 < x := ha.trans_le hax
  have h : log (x * a) ≤ log (x * x) :=
    log_le_log (by positivity) (mul_le_mul_of_nonneg_left hax hx0.le)
  rw [log_mul hx0.ne' hx0.ne'] at h
  linarith

/-- **The comparison fails for small circuits.** For `α, c > 0` and every large `x`: if
`x ^ (α / 2) ≤ a ≤ x`, `0 ≤ σ < x ^ (α / 3)`, `0 ≤ Q ≤ 3 σ` and
`ℓ ≤ log 2 + 4 x a σ / x ^ α`, then `Q (x + (1 + x / a) log (x a)² + √(log (2 x)) ℓ) < c x a`. -/
private theorem eventually_lt_bound {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, ∀ a σ Q ℓ : ℝ, x ^ (α / 2) ≤ a → a ≤ x → 0 ≤ σ → σ < x ^ (α / 3) →
      0 ≤ Q → Q ≤ 3 * σ → ℓ ≤ log 2 + 4 * x * a * σ / x ^ α →
        Q * (x + (1 + x / a) * log (x * a) ^ 2 + √(log (2 * x)) * ℓ) < c * x * a := by
  have hY := tendsto_rpow_atTop (by positivity : 0 < α / 6)
  filter_upwards [hY.eventually_ge_atTop (12 / c + 1),
    eventually_mul_log_pow_le (96 / c) 2 (by positivity : 0 < 4 * (α / 6)),
    eventually_mul_log_pow_le (192 / c) 0 (by positivity : 0 < 2 * (α / 6)),
    eventually_mul_log_pow_le (96 / c) 1 (by positivity : 0 < 2 * (α / 6)),
    eventually_mul_log_pow_le (48 / c) 0 one_pos, eventually_mul_log_pow_le (24 / c) 1 one_pos,
    eventually_ge_atTop 1]
    with x hC1 hC2 hC3a hC3b hC4a hC4b hx1 a σ Q ℓ ha hax hσ0 hσ hQ0 hQ hℓ
  have hx0 : 0 < x := by linarith
  set Y := x ^ (α / 6) with hYdef
  have hY1 : 1 ≤ Y := by
    have : 0 < 12 / c := by positivity
    linarith
  have hY0 : 0 < Y := by linarith
  have hpow (k : ℕ) : x ^ ((k : ℝ) * (α / 6)) = Y ^ k := by
    rw [hYdef, ← rpow_natCast, ← rpow_mul hx0.le]; ring_nf
  have h2 : x ^ (α / 2) = Y ^ 3 := by rw [← hpow 3]; push_cast; ring_nf
  have h3 : x ^ (α / 3) = Y ^ 2 := by rw [← hpow 2]; push_cast; ring_nf
  have h6 : x ^ α = Y ^ 6 := by rw [← hpow 6]; push_cast; ring_nf
  have h4 : x ^ (4 * (α / 6)) = Y ^ 4 := by rw [← hpow 4]; push_cast; ring_nf
  have h2' : x ^ (2 * (α / 6)) = Y ^ 2 := by rw [← hpow 2]; push_cast; ring_nf
  rw [h2] at ha
  rw [h3] at hσ
  rw [h6] at hℓ
  rw [h4] at hC2
  rw [h2'] at hC3a hC3b
  rw [rpow_one] at hC4a hC4b
  simp only [pow_zero, mul_one, pow_one] at hC3a hC3b hC4a hC4b
  have hY3 : 0 < Y ^ 3 := by positivity
  have ha0 : 0 < a := hY3.trans_le ha
  have hlx : 0 ≤ log x := log_nonneg hx1
  have hxa : 1 ≤ x / a := by rw [le_div_iff₀ ha0]; linarith
  -- The conditions, multiplied by `c`.
  have hcY : 12 ≤ c * Y := by
    have : 12 / c ≤ Y := by linarith
    calc (12 : ℝ) = c * (12 / c) := by field_simp
      _ ≤ c * Y := by gcongr
  have hcl : 96 * log x ^ 2 ≤ c * Y ^ 4 := by
    calc 96 * log x ^ 2 = c * (96 / c * log x ^ 2) := by field_simp
      _ ≤ c * Y ^ 4 := by gcongr
  have hc3 : 48 * (2 + log x) ≤ c * Y ^ 2 := by
    have e1 : 96 ≤ c * Y ^ 2 / 2 := by
      have : (96 : ℝ) * 2 = c * (192 / c) := by field_simp; norm_num
      have h := mul_le_mul_of_nonneg_left hC3a hc.le
      linarith
    have e2 : 48 * log x ≤ c * Y ^ 2 / 2 := by
      have : 48 * log x * 2 = c * (96 / c * log x) := by field_simp; ring
      have h := mul_le_mul_of_nonneg_left hC3b hc.le
      linarith
    linarith
  have hc4 : 12 * (2 + log x) ≤ c * x := by
    have e1 : 24 ≤ c * x / 2 := by
      have : (24 : ℝ) * 2 = c * (48 / c) := by field_simp; ring
      have h := mul_le_mul_of_nonneg_left hC4a hc.le
      linarith
    have e2 : 12 * log x ≤ c * x / 2 := by
      have : 12 * log x * 2 = c * (24 / c * log x) := by field_simp; ring
      have h := mul_le_mul_of_nonneg_left hC4b hc.le
      linarith
    linarith
  -- The three terms.
  have hT1 : Q * x < c * x * a / 4 := by
    have h1 : Q * x ≤ 3 * σ * x := mul_le_mul_of_nonneg_right hQ hx0.le
    have h2 : 3 * σ * x < 3 * Y ^ 2 * x := by
      have := mul_lt_mul_of_pos_right hσ hx0
      linarith
    have h3 : 3 * Y ^ 2 * x ≤ c * Y ^ 3 * x / 4 := by
      have h := mul_le_mul_of_nonneg_right hcY (by positivity : (0 : ℝ) ≤ Y ^ 2 * x)
      have e : c * Y * (Y ^ 2 * x) = c * Y ^ 3 * x := by ring
      linarith
    have h4 : c * Y ^ 3 * x / 4 ≤ c * x * a / 4 := by
      have h := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ c * x)
      have e : c * x * Y ^ 3 = c * Y ^ 3 * x := by ring
      linarith
    linarith
  have hQY : Q ≤ 3 * Y ^ 2 := by linarith
  have hT2 : Q * ((1 + x / a) * log (x * a) ^ 2) ≤ c * x * a / 4 := by
    have hxa1 : 1 ≤ x * a := by nlinarith
    have hla0 : 0 ≤ log (x * a) := log_nonneg hxa1
    have hla : log (x * a) ≤ 2 * log x := log_mul_le_two_mul_log ha0 hax
    have hf1 : 1 + x / a ≤ 2 * (x / a) := by linarith
    have hf2 : log (x * a) ^ 2 ≤ 4 * log x ^ 2 := by
      have := pow_le_pow_left₀ hla0 hla 2
      linarith [show (2 * log x) ^ 2 = 4 * log x ^ 2 by ring]
    have hfac : (1 + x / a) * log (x * a) ^ 2 ≤ 8 * (x / a) * log x ^ 2 := by
      calc (1 + x / a) * log (x * a) ^ 2 ≤ 2 * (x / a) * (4 * log x ^ 2) :=
            mul_le_mul hf1 hf2 (sq_nonneg _) (by positivity)
        _ = 8 * (x / a) * log x ^ 2 := by ring
    have ha2 : Y ^ 6 ≤ a ^ 2 := by
      calc Y ^ 6 = (Y ^ 3) ^ 2 := by ring
        _ ≤ a ^ 2 := pow_le_pow_left₀ hY3.le ha 2
    have hkey : 96 * (Y ^ 2 * log x ^ 2) ≤ c * a ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hcl (by positivity : (0 : ℝ) ≤ Y ^ 2)
      have h' := mul_le_mul_of_nonneg_left ha2 hc.le
      have e1 : Y ^ 2 * (96 * log x ^ 2) = 96 * (Y ^ 2 * log x ^ 2) := by ring
      have e2 : Y ^ 2 * (c * Y ^ 4) = c * Y ^ 6 := by ring
      linarith
    calc Q * ((1 + x / a) * log (x * a) ^ 2) ≤ 3 * Y ^ 2 * (8 * (x / a) * log x ^ 2) :=
          mul_le_mul hQY hfac (by positivity) (by positivity)
      _ = 24 * x * (Y ^ 2 * log x ^ 2) / a := by ring
      _ ≤ c * x * a / 4 := by
          rw [div_le_iff₀ ha0]
          have h := mul_le_mul_of_nonneg_left hkey (by positivity : (0 : ℝ) ≤ x / 4)
          have e1 : x / 4 * (96 * (Y ^ 2 * log x ^ 2)) = 24 * x * (Y ^ 2 * log x ^ 2) := by ring
          have e2 : x / 4 * (c * a ^ 2) = c * x * a / 4 * a := by ring
          linarith
  have hT3 : Q * (√(log (2 * x)) * ℓ) ≤ c * x * a / 2 := by
    have hm := sqrt_log_two_mul_le hx1
    have hl2 : log 2 ≤ 1 := by
      have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hl20 : 0 ≤ log 2 := log_nonneg (by norm_num)
    have hY4 : 0 < Y ^ 4 := by positivity
    have hub : 4 * x * a * σ / Y ^ 6 ≤ 4 * x * a / Y ^ 4 := by
      rw [div_le_div_iff₀ (by positivity) hY4]
      have h := mul_le_mul_of_nonneg_left hσ.le (by positivity : (0 : ℝ) ≤ 4 * x * a * Y ^ 4)
      have e1 : 4 * x * a * Y ^ 4 * σ = 4 * x * a * σ * Y ^ 4 := by ring
      have e2 : 4 * x * a * Y ^ 4 * Y ^ 2 = 4 * x * a * Y ^ 6 := by ring
      linarith
    have hQm : 0 ≤ Q * √(log (2 * x)) := by positivity
    have hstep1 : Q * (√(log (2 * x)) * ℓ) ≤ Q * √(log (2 * x)) * (log 2 + 4 * x * a / Y ^ 4) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) hQm
    have hstep2 : Q * √(log (2 * x)) * (log 2 + 4 * x * a / Y ^ 4) ≤
        3 * Y ^ 2 * (2 + log x) * (log 2 + 4 * x * a / Y ^ 4) := by
      have h := mul_le_mul hQY hm (Real.sqrt_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right h (by positivity)
    have hA : 3 * Y ^ 2 * (2 + log x) * log 2 ≤ c * x * a / 4 := by
      have hYa : Y ^ 2 ≤ a := by
        have : Y ^ 2 ≤ Y ^ 3 := pow_le_pow_right₀ hY1 (by norm_num)
        linarith
      have h1 : 3 * Y ^ 2 * (2 + log x) * log 2 ≤ 3 * Y ^ 2 * (2 + log x) := by
        have : 0 ≤ 3 * Y ^ 2 * (2 + log x) := by positivity
        nlinarith
      have h2 : 3 * Y ^ 2 * (2 + log x) ≤ a * (c * x / 4) := by
        have h := mul_le_mul hYa (show 3 * (2 + log x) ≤ c * x / 4 by linarith) (by positivity)
          ha0.le
        linarith [show Y ^ 2 * (3 * (2 + log x)) = 3 * Y ^ 2 * (2 + log x) by ring]
      linarith [show a * (c * x / 4) = c * x * a / 4 by ring]
    have hB : 12 * (2 + log x) * x * a / Y ^ 2 ≤ c * x * a / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have h := mul_le_mul_of_nonneg_left hc3 (by positivity : (0 : ℝ) ≤ x * a / 4)
      have e1 : x * a / 4 * (48 * (2 + log x)) = 12 * (2 + log x) * x * a := by ring
      have e2 : x * a / 4 * (c * Y ^ 2) = c * x * a / 4 * Y ^ 2 := by ring
      linarith
    have hsplit : 3 * Y ^ 2 * (2 + log x) * (log 2 + 4 * x * a / Y ^ 4) =
        3 * Y ^ 2 * (2 + log x) * log 2 + 12 * (2 + log x) * x * a / Y ^ 2 := by
      field_simp
      ring
    linarith
  calc Q * (x + (1 + x / a) * log (x * a) ^ 2 + √(log (2 * x)) * ℓ)
      = Q * x + Q * ((1 + x / a) * log (x * a) ^ 2) + Q * (√(log (2 * x)) * ℓ) := by ring
    _ < c * x * a / 4 + c * x * a / 4 + c * x * a / 2 := by linarith
    _ = c * x * a := by ring

/-! ### Arithmetic of the parameters -/

/-- The labels: `D ≤ (N + s) (s + 1) + e` with `N ≤ n²` and `e ≤ n` gives `D ≤ 3 n² (s + 1)²`. -/
private theorem labels_le {n s N e D : ℝ} (hn1 : 1 ≤ n) (hs : 0 ≤ s) (hN : N ≤ n ^ 2)
    (he : e ≤ n) (hD : D ≤ (N + s) * (s + 1) + e) : D ≤ 3 * n ^ 2 * (s + 1) ^ 2 := by
  have hs1 : 1 ≤ s + 1 := by linarith
  have hn2 : 1 ≤ n ^ 2 := one_le_pow₀ hn1
  have hsq : s + 1 ≤ (s + 1) ^ 2 := le_self_pow₀ hs1 two_ne_zero
  have hnn : n ≤ n ^ 2 := le_self_pow₀ hn1 two_ne_zero
  nlinarith

/-- `2 x D ≤ (27 n² (s + 1))³` for `x ≤ n` and `D ≤ 3 n² (s + 1)²`. -/
private theorem two_mul_labels_le {n s x D : ℝ} (hn1 : 1 ≤ n) (hs : 0 ≤ s)
    (hxn : x ≤ n) (hD0 : 0 ≤ D) (hD : D ≤ 3 * n ^ 2 * (s + 1) ^ 2) :
    2 * x * D ≤ (27 * n ^ 2 * (s + 1)) ^ 3 := by
  have hs1 : 1 ≤ s + 1 := by linarith
  have hn3 : n ^ 3 ≤ n ^ 6 := pow_le_pow_right₀ hn1 (by norm_num)
  have hs3 : (s + 1) ^ 2 ≤ (s + 1) ^ 3 := pow_le_pow_right₀ hs1 (by norm_num)
  have h1 : 2 * x * D ≤ 2 * n * (3 * n ^ 2 * (s + 1) ^ 2) := by gcongr
  have e : (27 * n ^ 2 * (s + 1)) ^ 3 = 27 ^ 3 * n ^ 6 * (s + 1) ^ 3 := by ring
  have h2 : 2 * n * (3 * n ^ 2 * (s + 1) ^ 2) = 6 * n ^ 3 * (s + 1) ^ 2 := by ring
  have h3 : 6 * n ^ 3 * (s + 1) ^ 2 ≤ 27 ^ 3 * n ^ 6 * (s + 1) ^ 3 := by
    have := mul_le_mul hn3 hs3 (by positivity) (by positivity)
    nlinarith
  linarith

/-- `D ≤ (27 n² (s + 1))²` for `D ≤ 3 n² (s + 1)²`. -/
private theorem labels_le_sq {n s D : ℝ} (hn1 : 1 ≤ n) (hs : 0 ≤ s)
    (hD : D ≤ 3 * n ^ 2 * (s + 1) ^ 2) : D ≤ (27 * n ^ 2 * (s + 1)) ^ 2 := by
  have hn4 : n ^ 2 ≤ n ^ 4 := pow_le_pow_right₀ hn1 (by norm_num)
  have e : (27 * n ^ 2 * (s + 1)) ^ 2 = 27 ^ 2 * n ^ 4 * (s + 1) ^ 2 := by ring
  have : 3 * n ^ 2 * (s + 1) ^ 2 ≤ 27 ^ 2 * n ^ 4 * (s + 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hn4 (by positivity : 0 ≤ (s + 1) ^ 2)
    nlinarith [sq_nonneg (s + 1)]
  linarith

/-- `2 s + 2 ≤ 27 n² (s + 1)` for `n ≥ 1`. -/
private theorem two_mul_add_two_le {n s : ℝ} (hn1 : 1 ≤ n) (hs : 0 ≤ s) :
    2 * s + 2 ≤ 27 * n ^ 2 * (s + 1) := by
  have hn2 : 1 ≤ n ^ 2 := one_le_pow₀ hn1
  nlinarith

/-- The vertices: `2 x a + 1 ≤ n` for `a ≤ x ≤ √n / 4` and `n ≥ 2`. -/
private theorem two_mul_mul_add_one_le {n r x a : ℝ} (hr : r ^ 2 = n) (hn : 2 ≤ n) (hx : 0 ≤ x)
    (hax : a ≤ x) (hxr : x ≤ r / 4) : 2 * (x * a) + 1 ≤ n := by
  have h1 : x * a ≤ x * x := mul_le_mul_of_nonneg_left hax hx
  have h2 : x * x ≤ r ^ 2 / 16 := by nlinarith
  nlinarith

/-- `x ≤ n` for `x ≤ √n / 4` and `√n ≥ 1`. -/
private theorem le_of_le_sqrt_div {n r x : ℝ} (hr : r ^ 2 = n) (hr1 : 1 ≤ r) (hxr : x ≤ r / 4) :
    x ≤ n := by
  nlinarith

/-- `x ^ β + 2 ≤ x` for `0 < β ≤ 1/4` and `x ≥ 16`. -/
private theorem rpow_add_two_le {β x : ℝ} (hβ : β ≤ 1 / 4) (hx : 16 ≤ x) : x ^ β + 2 ≤ x := by
  have hx1 : 1 ≤ x := by linarith
  have h1 : x ^ β ≤ x ^ (1 / 4 : ℝ) := rpow_le_rpow_of_exponent_le hx1 hβ
  set z := x ^ (1 / 4 : ℝ) with hz
  have hz4 : z ^ 4 = x := by
    rw [hz, ← rpow_natCast, ← rpow_mul (by linarith)]; norm_num
  have hz2 : 2 ≤ z := by
    have : (16 : ℝ) ^ (1 / 4 : ℝ) ≤ z := rpow_le_rpow (by norm_num) hx (by norm_num)
    have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num
    linarith
  nlinarith [sq_nonneg (z - 2), sq_nonneg z]

variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-- **The no-ports case in every characteristic**, from the dictionary bound over an infinite
field `K`: for some `γ, κ > 0` and every large `n`, every syntactically multilinear circuit over a
subfield `F` of `K` with `s` gates computing the multilinear representative of the 2-CNF on `n`
vertices has `κ n ^ γ log 2 ≤ log (27 n² (s + 1))`, so `log s = Ω(n ^ γ)`. -/
private theorem exists_log_le_of_noPortsDictionaryBound (h : NoPortsDictionaryBound K) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ A : Circuit (arithSignature F) (n + n.choose 2) 1, A.IsSyntacticallyMultilinear →
        A.ComputesMultilinear (fn n) →
          κ * (n : ℝ) ^ γ * log 2 ≤ log (27 * (n : ℝ) ^ 2 * (A.size + 1)) := by
  obtain ⟨hinf, κ₀, hκ₀, c, hc, hb⟩ := h
  have := hinf
  set α : ℝ := min (1 / 2) (κ₀ / 2) with hαdef
  have hα : 0 < α := lt_min (by norm_num) (by positivity)
  have hα2 : α ≤ 1 / 2 := min_le_left _ _
  have hαη : α + α / 3 < κ₀ := by
    have := min_le_right (1 / 2 : ℝ) (κ₀ / 2)
    linarith
  have hl2 : (1 : ℝ) / 2 ≤ log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at this
    linarith
  have hl20 : 0 < log 2 := by linarith
  -- The conditions on the number `x = d` of sites.
  have hx : ∀ᶠ x : ℝ in atTop, (∀ a σ Q ℓ : ℝ, x ^ (α / 2) ≤ a → a ≤ x → 0 ≤ σ →
      σ < x ^ (α / 3) → 0 ≤ Q → Q ≤ 3 * σ → ℓ ≤ log 2 + 4 * x * a * σ / x ^ α →
        Q * (x + (1 + x / a) * log (x * a) ^ 2 + √(log (2 * x)) * ℓ) < c * x * a) ∧
      800 * log x ^ 1 ≤ x ^ (α / 2) ∧ 2 ≤ x ^ α ∧ 16 ≤ x :=
    (eventually_lt_bound hα hc).and ((eventually_mul_log_pow_le 800 1 (by positivity)).and
      (((tendsto_rpow_atTop hα).eventually_ge_atTop 2).and (eventually_ge_atTop 16)))
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.mp
    ((hb α (α / 3) 4 hα (by positivity) hαη).and
      ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually hx))
  refine ⟨α / 6, by positivity, (1 / 8 : ℝ) ^ (α / 3) / log 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (64 * (d₀ + 16) ^ 2)] with n hn A hA hf
  -- The sites: `d = 2 ⌊√n / 8⌋`.
  have hn' : (64 * ((d₀ : ℝ) + 16) ^ 2) ≤ n := by exact_mod_cast hn
  set rn := √(n : ℝ) with hrn
  have hrn0 : 0 ≤ rn := Real.sqrt_nonneg _
  have hrn2 : rn ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hrnb : 8 * ((d₀ : ℝ) + 16) ≤ rn := by
    rw [hrn]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  set r := ⌊rn / 8⌋₊ with hrdef
  have hr : (r : ℝ) ≤ rn / 8 := Nat.floor_le (by positivity)
  have hr' : rn / 8 < r + 1 := Nat.lt_floor_add_one _
  set d := 2 * r with hddef
  have hdR : (d : ℝ) = 2 * r := by rw [hddef]; push_cast; ring
  have hdd₀ : d₀ ≤ d := by
    have : (d₀ : ℝ) ≤ d := by rw [hdR]; linarith
    exact_mod_cast this
  obtain ⟨hbd, hcore, hlogx, hxα, hx16⟩ := hd₀ d hdd₀
  set x : ℝ := (d : ℝ) with hxdef
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hxn : rn / 8 ≤ x := by linarith [hdR]
  have hxn' : x ≤ rn / 4 := by linarith [hdR]
  -- The goal follows from `x ^ (α / 3) ≤ σ`.
  set s := A.size with hsdef
  set σ := log (27 * (n : ℝ) ^ 2 * (s + 1)) with hσdef
  have hn1 : (1 : ℝ) ≤ n := by nlinarith
  have hU1 : (1 : ℝ) ≤ 27 * (n : ℝ) ^ 2 * (s + 1) := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
    have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    nlinarith
  have hσ0 : 0 ≤ σ := log_nonneg hU1
  suffices hσx : x ^ (α / 3) ≤ σ by
    have hpow : (1 / 8 : ℝ) ^ (α / 3) * (n : ℝ) ^ (α / 6) = (rn / 8) ^ (α / 3) := by
      rw [div_eq_mul_one_div rn, mul_rpow hrn0 (by norm_num), mul_comm, hrn,
        Real.sqrt_eq_rpow, ← rpow_mul (Nat.cast_nonneg n)]
      ring_nf
    calc (1 / 8 : ℝ) ^ (α / 3) / log 2 * (n : ℝ) ^ (α / 6) * log 2
        = (1 / 8 : ℝ) ^ (α / 3) * (n : ℝ) ^ (α / 6) := by field_simp
      _ = (rn / 8) ^ (α / 3) := hpow
      _ ≤ x ^ (α / 3) := rpow_le_rpow (by positivity) hxn (by positivity)
      _ ≤ σ := hσx
  by_contra hlt
  push Not at hlt
  -- The columns of a site: `a = 2 ⌈x ^ (α / 2) / 2⌉`.
  have hY1 : 1 ≤ x ^ (α / 2) := one_le_rpow hx1 (by positivity)
  set a := 2 * ⌈x ^ (α / 2) / 2⌉₊ with hadef
  have haR : (a : ℝ) = 2 * ⌈x ^ (α / 2) / 2⌉₊ := by rw [hadef]; push_cast; ring
  have ha1 : x ^ (α / 2) ≤ a := by
    have := Nat.le_ceil (x ^ (α / 2) / 2)
    rw [haR]; linarith
  have ha2 : (a : ℝ) ≤ x ^ (α / 2) + 2 := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ x ^ (α / 2) / 2)
    rw [haR]; linarith
  have hxa2 : x ^ (α / 2) + 2 ≤ x := rpow_add_two_le (by linarith) hx16
  have hax : (a : ℝ) ≤ x := ha2.trans hxa2
  have had : a ≤ d := by
    have : (a : ℝ) ≤ (d : ℝ) := hax
    exact_mod_cast this
  have ha0 : 0 < a := by
    have : (0 : ℝ) < a := by linarith
    exact_mod_cast this
  -- The factors: `t = ⌊x ^ α⌋`.
  set t := ⌊x ^ α⌋₊ with htdef
  have ht1 : (t : ℝ) ≤ x ^ α := Nat.floor_le (by positivity)
  have ht2 : x ^ α / 2 ≤ t := by
    have := Nat.lt_floor_add_one (x ^ α)
    linarith
  have ht0 : 0 < t := by
    have : (0 : ℝ) < t := by linarith
    exact_mod_cast this
  -- The realization on `2 d a + 1 ≤ n` vertices.
  have hvert : 2 * (d * a) + 1 ≤ n := by
    have hn2' : (2 : ℝ) ≤ n := by
      have : (0 : ℝ) ≤ d₀ := Nat.cast_nonneg _
      nlinarith
    have h := two_mul_mul_add_one_le hrn2 hn2' hx0.le hax hxn'
    have : ((2 * (d * a) + 1 : ℕ) : ℝ) ≤ n := by
      have e : ((2 * (d * a) + 1 : ℕ) : ℝ) = 2 * (x * a) + 1 := by rw [hxdef]; push_cast; ring
      rw [e]; exact h
    exact_mod_cast this
  let g : VdmV (d * a) ↪ Fin n :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by rw [card_vdmV]; exact hvert))
  obtain ⟨D, hD, L, hL, hrep⟩ := exists_vandermondeDictionaryRepresentable (K := K)
    (inputEquiv n) A hA hf g ht0
  -- The number of labels: `D ≤ 3 n² (s + 1)²`.
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hDle : (D : ℝ) ≤ 3 * (n : ℝ) ^ 2 * (s + 1) ^ 2 := by
    have hN : ((n + n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast add_choose_two_le_sq n
    have hda : ((d * a : ℕ) : ℝ) ≤ n := by
      have : d * a ≤ n := by omega
      exact_mod_cast this
    have hD' : (D : ℝ) ≤ ((n + n.choose 2 : ℕ) + s) * (s + 1) + ((d * a : ℕ) : ℝ) := by
      exact_mod_cast hD
    exact labels_le hn1 hs0 hN hda hD'
  set U := 27 * (n : ℝ) ^ 2 * (s + 1) with hUdef
  have hUσ : log U = σ := rfl
  -- `Q = log (2 d D) ≤ 3 σ` and `log₂ D ≤ 4 x ^ (α / 3)`.
  have hxn1 : x ≤ n := le_of_le_sqrt_div hrn2 (by linarith) hxn'
  have h400 : 400 * log (x * a) ≤ a := by
    have := log_mul_le_two_mul_log (by exact_mod_cast ha0) hax
    simp only [pow_one] at hlogx
    linarith
  rcases Nat.eq_zero_or_pos D with hD0 | hDpos
  · -- Without labels there is no product, and the bound fails.
    exfalso
    have h := hbd a t D L (even_two_mul _) (even_two_mul _) ha0 had h400 ht1
      (by rw [hD0, Nat.cast_zero, Real.logb_zero]; positivity) hrep
    rw [hD0] at h
    simp only [Nat.cast_zero, mul_zero, log_zero, zero_mul] at h
    have : 0 < c * x * a := by positivity
    linarith
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hDpos
  have hQ0 : 0 ≤ log (2 * x * D) := log_nonneg (by
    have := mul_le_mul (show (1 : ℝ) ≤ 2 * x by linarith) hD1 zero_le_one (by linarith)
    linarith)
  have hQ : log (2 * x * D) ≤ 3 * σ := by
    have h1 : 2 * x * D ≤ U ^ 3 :=
      two_mul_labels_le hn1 hs0 hxn1 (Nat.cast_nonneg D) hDle
    calc log (2 * x * D) ≤ log (U ^ 3) := log_le_log (by positivity) h1
      _ = 3 * σ := by rw [log_pow]; push_cast; ring
  have hlogb : logb 2 D ≤ 4 * x ^ (α / 3) := by
    have h1 : log D ≤ 2 * σ := by
      have : (D : ℝ) ≤ U ^ 2 := labels_le_sq hn1 hs0 hDle
      calc log D ≤ log (U ^ 2) := log_le_log (by linarith) this
        _ = 2 * σ := by rw [log_pow]; push_cast; ring
    rw [logb, div_le_iff₀ hl20]
    have h2 : 2 * σ ≤ 4 * x ^ (α / 3) * log 2 := by
      have := mul_le_mul_of_nonneg_left hl2 (by positivity : (0 : ℝ) ≤ 4 * x ^ (α / 3))
      linarith
    linarith
  -- `log (2 L) ≤ log 2 + 4 x a σ / x ^ α`.
  have hℓ : log (2 * L) ≤ log 2 + 4 * x * a * σ / x ^ α := by
    have hrest : 0 ≤ 4 * x * a * σ / x ^ α := by positivity
    rcases Nat.eq_zero_or_pos L with hL0 | hLpos
    · rw [hL0, Nat.cast_zero, mul_zero, log_zero]; linarith
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hLpos
    rw [log_mul (by norm_num) (by linarith)]
    set k := 2 * (d * a / t) with hkdef
    have hLk : (L : ℝ) ≤ (2 * s + 2) ^ k := by exact_mod_cast hL
    have hlogL : log L ≤ k * log (2 * s + 2) := by
      calc log L ≤ log ((2 * s + 2 : ℝ) ^ k) := log_le_log (by linarith) hLk
        _ = k * log (2 * s + 2) := log_pow _ _
    have h2s : log (2 * s + 2) ≤ σ := log_le_log (by positivity) (two_mul_add_two_le hn1 hs0)
    have hk : (k : ℝ) ≤ 4 * x * a / x ^ α := by
      have h1 : ((d * a / t : ℕ) : ℝ) ≤ ((d * a : ℕ) : ℝ) / t := Nat.cast_div_le
      have h2 : ((d * a : ℕ) : ℝ) / t ≤ x * a / (x ^ α / 2) := by
        push_cast
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) ht2
      have : (k : ℝ) = 2 * ((d * a / t : ℕ) : ℝ) := by rw [hkdef]; push_cast; ring
      rw [this]
      have e : x * a / (x ^ α / 2) = 2 * x * a / x ^ α := by field_simp
      have e2 : 4 * x * a / x ^ α = 2 * (2 * x * a / x ^ α) := by ring
      linarith
    have hl2s : 0 ≤ log (2 * s + 2) := log_nonneg (by linarith)
    have : k * log (2 * s + 2) ≤ 4 * x * a / x ^ α * σ :=
      mul_le_mul hk h2s hl2s (by positivity)
    have e : 4 * x * a / x ^ α * σ = 4 * x * a * σ / x ^ α := by ring
    linarith
  -- The two bounds contradict each other.
  have hbound := hbd a t D L (even_two_mul _) (even_two_mul _) ha0 had h400 ht1 hlogb hrep
  have hlt' := hcore a σ (log (2 * x * D)) (log (2 * L)) ha1 hax hσ0 hlt hQ0 hQ hℓ
  linarith

/-! ### The main theorem -/

/-- **The exponential bound in every characteristic, from either case of ports.** This is not
Theorem 1 of [Anonymous][Anonymous2026MonotoneCNF]: it assumes, for an infinite field `K`, the
Hamiltonian cycle bound of the ports case (`Cslib.Circuits.IncidenceCNF.PortsHCBound`) or the
dictionary bound of the no-ports case (`Cslib.Circuits.NoPortsDictionaryBound`, from the sources of
`Cslib.Circuits.DictionarySources`). From either, for some `δ > 0` and every large `n`, every
syntactically multilinear arithmetic circuit over a subfield `F` of `K` computing the multilinear
representative of the incidence-graph 2-CNF on `N = n + n (n - 1) / 2` bits has at least
`2 ^ (N ^ δ)` gates. -/
theorem exists_rpow_le_size_of_bounds (F K : Type) [Field F] [Field K] [Algebra F K] [Infinite K]
    (h : PortsHCBound K ∨ NoPortsDictionaryBound K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Circuit (arithSignature F) (n + n.choose 2) 1,
      A.IsSyntacticallyMultilinear → A.ComputesMultilinear (fn n) →
        (2 : ℝ) ^ (((n + n.choose 2 : ℕ) : ℝ) ^ δ) ≤ A.size := by
  rcases h with hp | hn
  · exact exists_rpow_le_size_of_bound F K (Or.inl hp)
  · obtain ⟨γ, hγ, κ, hκ, hb⟩ := exists_log_le_of_noPortsDictionaryBound (F := F) hn
    refine ⟨γ / 4, by positivity, ?_⟩
    filter_upwards [hb, eventually_rpow_le_of_log hκ (by positivity : (0 : ℝ) < γ / 4)
      (by linarith : 2 * (γ / 4) < γ)] with n h1 h2 A hA hf
    exact h2 A.size (h1 A hA hf)

/-- **Deterministic decomposable circuits, from either case bound.** This is not Corollary 2 of
[Anonymous][Anonymous2026MonotoneCNF]: it assumes, for an infinite field `K` of any characteristic,
the Hamiltonian cycle bound of the ports case (`Cslib.Circuits.IncidenceCNF.PortsHCBound`) or the
dictionary bound of the no-ports case (`Cslib.Circuits.NoPortsDictionaryBound`), steps of the proof
of Theorem 1 whose proofs remain open under #8623. From either, for some `δ > 0` and every large
`n`, a Boolean deterministic decomposable circuit computing the 2-CNF on `N = n + n (n - 1) / 2`
bits has at least `2 ^ (N ^ δ) / 4` gates. -/
theorem exists_rpow_le_size_of_isDeterministicDecomposable_of_bounds (K : Type) [Field K]
    [Infinite K] (h : PortsHCBound K ∨ NoPortsDictionaryBound K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ c : Circuit Boolean.signature (n + n.choose 2) 1,
      c.IsDeterministicDecomposable → (∀ z, c.eval Boolean.interpretation z 0 = fn n z) →
        (2 : ℝ) ^ (((n + n.choose 2 : ℕ) : ℝ) ^ δ) ≤ 4 * c.size := by
  obtain ⟨δ, hδ, h⟩ := exists_rpow_le_size_of_bounds K K h
  exact ⟨δ, hδ, rpow_le_size_of_isDeterministicDecomposable_of_rpow_le K h⟩

end Cslib.Circuits.IncidenceCNF
