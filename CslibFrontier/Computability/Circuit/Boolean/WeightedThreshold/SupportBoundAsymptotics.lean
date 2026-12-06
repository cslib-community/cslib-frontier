/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.SupportBound
public import Mathlib.Analysis.Asymptotics.Defs
import CslibFrontier.Foundations.Analysis.Asymptotics.PowerAbsorption
import CslibFrontier.Foundations.Data.Nat.LogRpow
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp

/-!
# Asymptotic lower bounds for bounded direct input support

The random-cut estimate gives a coefficient `1 / (2 * (1 - 2⁻ᵈ))` for input-reading gates
whose aggregated support on original inputs has size at most the fixed positive integer `d`.
The two Boolean fibers must be rectangle-free at a threshold with sublinear binary logarithm.
Internal predecessor fan-in, depth, fan-out, and real weights remain unrestricted.

For `d = 3`, incidence layouts improve the coefficient to `2 / 3`. The separate
support-at-most-two theorem gives the stronger coefficient `1` when `d = 2`.

This follows from the finite support bound. It does not construct an explicit family with the
required rectangle-freeness property.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.eventually_lt_inputGates_of_inputSupport_card_le`:
  the asymptotic bound for native programs and any fixed Boolean readout of their gate values.
* `Cslib.Circuits.Boolean.WeightedThreshold.eventually_lt_inputGates_of_inputSupport_card_le_three`:
  the coefficient `2 / 3` for direct support of size at most three.
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Filter Asymptotics

private theorem eventually_lt_of_support_bounds {a : ℝ} (ha : 0 < a) (d : ℕ)
    {k : ℕ → ℕ} (hk : (fun n => (k n : ℝ)) =o[atTop] fun n => (n : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 0 < T ∧ ∀ᶠ n : ℕ in atTop, ∀ q : ℝ, 0 ≤ q →
      (n : ℝ) ≤ (a + d / T) * q + 2 * k n + (T + 1 : ℝ) * Real.sqrt (2 * n) →
      (1 / a - ε) * n < q := by
  let δ := a * ε / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨T, hT⟩ := exists_nat_gt ((d : ℝ) / (a * δ))
  have hTpos : (0 : ℝ) < T := lt_of_le_of_lt (by positivity) hT
  have hcoeff : (d : ℝ) / T * (1 / a) ≤ δ := by
    rw [show (d : ℝ) / T * (1 / a) = d / (T * a) by ring, div_le_iff₀ (mul_pos hTpos ha)]
    nlinarith [(div_lt_iff₀ (mul_pos ha hδ)).mp hT]
  refine ⟨T, by exact_mod_cast hTpos, ?_⟩
  filter_upwards [hk.bound (half_pos hδ),
    Cslib.eventually_mul_rpow_le_rpow (a := 1 / 2) (b := 1) (by norm_num)
      ((T + 1 : ℝ) * Real.sqrt 2 / δ),
    eventually_ge_atTop 1] with n hnK hnRoot hn1 q hq hbound
  have hNpos : (0 : ℝ) < n := by exact_mod_cast hn1
  simp only [Real.norm_natCast] at hnK
  have hRoot : (T + 1 : ℝ) * Real.sqrt (2 * n) ≤ δ * n := by
    rw [← Real.sqrt_eq_rpow, Real.rpow_one, div_mul_eq_mul_div, div_le_iff₀ hδ] at hnRoot
    rw [Real.sqrt_mul two_pos.le]; linarith
  by_contra! hsmall
  have hqbound : q ≤ 1 / a * n := by nlinarith [mul_nonneg hε.le hNpos.le]
  have herror : (d : ℝ) / T * q ≤ δ * n :=
    (mul_le_mul_of_nonneg_left hqbound (by positivity)).trans <| by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoeff hNpos.le
  have hmain : a * q ≤ n - a * ε * n := by
    linarith [mul_le_mul_of_nonneg_left hsmall ha.le,
      show a * ((1 / a - ε) * n) = n - a * ε * n by field_simp]
  dsimp only [δ] at hnK hRoot herror
  nlinarith [mul_pos (mul_pos ha hε) hNpos]

private theorem eventually_lt_of_three_support_bounds {k : ℕ → ℕ}
    (hk : (fun n => (k n : ℝ)) =o[atTop] fun n => (n : ℝ))
    {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∃ T : ℕ, ∀ᶠ n : ℕ in atTop, ∀ q : ℕ,
      2 * (n : ℝ) < (3 + 6 / (T + 1 : ℝ)) * q +
        (max 3 T : ℕ) * (Nat.log 2 (n + q) : ℝ) + 6 * k n + C →
      (2 / 3 - ε) * n < q := by
  obtain ⟨T, hT⟩ := exists_nat_gt ((6 : ℝ) / ε)
  have hcoeff : (6 : ℝ) / (T + 1) ≤ ε :=
    (div_le_iff₀ (Nat.cast_add_one_pos T)).mpr (by nlinarith [(div_lt_iff₀ hε).mp hT])
  have hDpos : (0 : ℝ) < (max 3 T : ℕ) := by exact_mod_cast (by omega : 0 < max 3 T)
  refine ⟨T, ?_⟩
  filter_upwards [hk.bound (by positivity : 0 < ε / 6),
    Nat.eventually_mul_log_add_pow_le_rpow one_lt_two 0 1 1
      (by positivity : 0 < 2 * (max 3 T : ℕ) / ε) one_pos,
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (half_pos hε)).eventually_ge_atTop C,
    eventually_ge_atTop 1] with n hnK hlog hC hn1 q hbound
  simp only [Real.norm_natCast] at hnK
  simp only [Nat.add_zero, pow_one, Real.rpow_one, Nat.cast_one] at hlog
  by_contra! hsmall
  have hqn : (q : ℝ) ≤ n := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hlog_le : (Nat.log 2 (n + q) : ℝ) ≤ Nat.log 2 n + 1 := by
    have hnq : n + q ≤ 2 * n := by exact_mod_cast (by linarith : (n : ℝ) + q ≤ 2 * n)
    exact_mod_cast (Nat.log_mono_right (b := 2) (by omega : n + q ≤ n * 2)).trans_eq
      (Nat.log_mul_base one_lt_two (by omega))
  have hDlog : ((max 3 T : ℕ) : ℝ) * Nat.log 2 (n + q) ≤ ε / 2 * n := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hε] at hlog
    nlinarith [mul_le_mul_of_nonneg_left hlog_le hDpos.le]
  have herror : (6 : ℝ) / (T + 1) * q ≤ ε * n :=
    (mul_le_mul_of_nonneg_left hqn (by positivity)).trans
      (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg n))
  nlinarith

/-- A family with both fibers `K(n)`-rectangle-free, with `K(n) ≤ 2 ^ k(n)` and `k(n) = o(n)`,
requires more than `(1 / (2 * (1 - 2⁻ᵈ)) - ε) n` input-reading gates for every `ε > 0` and all
sufficiently large `n`, when each gate directly reads at most `d > 0` original inputs.

The readout may be any Boolean function of the gate values. Internal predecessor fan-in,
depth, fan-out, and real coefficients are unrestricted. -/
theorem eventually_lt_inputGates_of_inputSupport_card_le {d : ℕ} (hd : 0 < d)
    {f : ∀ n, Cslib.BooleanFunction n} {K k : ℕ → ℕ}
    (hf : ∀ᶠ n in atTop, ∀ b : Bool, Frontier.RectangleFree {x | f n x = b} (K n))
    (hK : ∀ᶠ n in atTop, K n ≤ 2 ^ k n)
    (hk : (fun n => (k n : ℝ)) =o[atTop] fun n => (n : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (g : ℕ) (p : Program signature n g)
      (readout : (Fin g → Bool) → Bool),
      (∀ x, readout (p.eval interpretation x) = f n x) →
      (∀ gate, (inputSupport p gate).card ≤ d) →
      (1 / (2 * (1 - (1 / 2 : ℝ) ^ d)) - ε) * n < (inputGates p).card := by
  have hpow : (1 / 2 : ℝ) ^ d < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_zero_of_lt hd)
  have ha : 0 < 2 * (1 - (1 / 2 : ℝ) ^ d) := by linarith
  obtain ⟨T, hT, hnum⟩ := eventually_lt_of_support_bounds ha d hk hε
  filter_upwards [hf, hK, hnum] with n hfn hKn hn
  intro g p readout hreadout hsupport
  apply hn (inputGates p).card (Nat.cast_nonneg _)
  have hfinite := le_inputGates_of_inputSupport_card_le p readout hreadout hfn
    hsupport T hKn
  refine hfinite.trans ?_
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  gcongr
  linarith

/-- For direct support of size at most three, incidence layouts force more than
`(2 / 3 - ε) n` input-reading gates for all sufficiently large input lengths. -/
theorem eventually_lt_inputGates_of_inputSupport_card_le_three
    {f : ∀ n, Cslib.BooleanFunction n} {K k : ℕ → ℕ}
    (hf : ∀ᶠ n in atTop, ∀ b : Bool, Frontier.RectangleFree {x | f n x = b} (K n))
    (hK : ∀ᶠ n in atTop, K n ≤ 2 ^ k n)
    (hk : (fun n => (k n : ℝ)) =o[atTop] fun n => (n : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (g : ℕ) (p : Program signature n g)
      (readout : (Fin g → Bool) → Bool),
      (∀ x, readout (p.eval interpretation x) = f n x) →
      (∀ gate, (inputSupport p gate).card ≤ 3) →
      (2 / 3 - ε) * n < (inputGates p).card := by
  obtain ⟨T, hnum⟩ := eventually_lt_of_three_support_bounds hk hε 1
  filter_upwards [hf, hK, hnum] with n hfn hKn hn
  intro g p readout hreadout hsupport
  apply hn (inputGates p).card
  exact two_mul_lt_inputGates_of_inputSupport_card_le_three p readout hreadout hfn
    hsupport T hKn

end Cslib.Circuits.Boolean.WeightedThreshold
