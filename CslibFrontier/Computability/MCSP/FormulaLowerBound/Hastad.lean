/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.MCSP.FormulaLowerBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.Formula.PseudorandomShrinkage.Hastad
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `Ω(N^(2 - o(1)))` De Morgan formula lower bounds for exact MCSP

Proves an unconditional `N^(2 - ε)` De Morgan formula leaf-size lower bound (`N = 2 ^ m`) for
exact `MCSP[hastadFormulaCutoff]` for every `ε > 0`, using Håstad's `p²` shrinkage under limited
independence (`Cslib.Circuits.Boolean.expect_formulaSize_comp_hashFill_hastad_le`) with
logarithmic prefix length `k = ⌊log₂ m⌋` and a fixed quintic cutoff `hastadFormulaCutoff`.

## Source mapping

* `[HiraharaSanthanam2017, §1.1 Theorem 2 (p. 7:4); §4 Theorem 26 (pp. 7:11–7:13)]`:
  Theorem 2 fixes a size parameter `s` and rules out `N^(2 - Ω(1))` De Morgan formulas for
  `MCSP[s]` (alongside a separate `MKTP[s']` / `AC^0[p]` clause not formalized here);
  Theorem 26 sharpens this to `N^(2 - O(1 / √(log N)))` at `s(N) = 2^(√m / 2)`. Here we fix a
  single quintic cutoff `hastadFormulaCutoff m = O(m^5) = O((log N)^5)` independently of `ε`,
  prove `N^(2 - ε)` for every `ε > 0` eventually (`∀ᶠ m in atTop`, strengthening i.o. to a.e.),
  and use `complexity interpretation` (gate count) for `MCSP[s]` vs `[HiraharaSanthanam2017,
  §2.1 p. 7:5]` wire count, while measuring formula size by native input leaves (`formulaSize`,
  matching §4.1 leaf size).

## Main definitions

* `Cslib.MCSP.hastadFormulaCutoff`: fixed quintic circuit-size cutoff admitting zero completions
  of up to `m` polynomial restriction rounds with `2^(2 * ⌊log₂ m⌋)` coefficients.

## Main results

* `Cslib.MCSP.formulaSize_slice_lower_bound_hastad`: finite formula lower bound using `p²`
  shrinkage under `2^(2 * k)`-wise independent polynomial restrictions.
* `Cslib.MCSP.eventually_truthTableLength_pow_le_formulaSize_pow`: for every `q ≥ 1`,
  `N^(2q - 1) ≤ L^q` eventually, giving `Ω(N^(2 - 1/q))`.
* `Cslib.MCSP.eventually_truthTableLength_rpow_le_formulaSize`: `N^(2 - ε) ≤ L` eventually for
  every `ε > 0`.

## References

* S. Hirahara and R. Santhanam, *On the Average-Case Complexity of MCSP and Its Variants*,
  32nd Computational Complexity Conference (CCC 2017), LIPIcs Vol. 79, pp. 7:1–7:20
  (DOI `10.4230/LIPIcs.CCC.2017.7`), `[HiraharaSanthanam2017]`.
-/

public section

namespace Cslib.MCSP

open Circuits Circuits.Boolean BitString Filter
open scoped BigOperators Finset

/-- Finite formula lower bound for exact MCSP using Håstad `p²` shrinkage under `2 ^ (2 * k)`-wise
independent polynomial restrictions. -/
theorem formulaSize_slice_lower_bound_hastad
    (s : ℕ → ℕ) {m k : ℕ} (hk : 1 ≤ k) (hm : k < m)
    (hshrink : 2 * (24010 * k ^ 2) ≤ 2 ^ (2 * k)) (r : ℕ)
    (hcutoff :
      1 + r * (2 * (m + 2 ^ (2 * k) * (13 * m ^ 2 + 8 * m)) + 4 * k + 6) ≤ s m) :
    (2 : ℚ≥0) ^ m * (((2 : ℚ≥0) ^ k)⁻¹) ^ r ≤
      ((24010 * k ^ 2 : ℚ≥0) / (2 : ℚ≥0) ^ (2 * k)) ^ r *
        formulaSize ((GapMCSP.yesSet s).slice (2 ^ m)) +
      (computableFunctionsLogBound m (s m) : ℚ≥0) + 4 := by
  let d : ℕ := 2 ^ (2 * k)
  let b : Fin m := ⟨k, hm⟩
  let a : ℚ≥0 := (24010 * k ^ 2 : ℚ≥0) / (2 : ℚ≥0) ^ (2 * k)
  have hm0 : m ≠ 0 := by omega
  have hd1 : 1 ≤ d := Nat.one_le_pow _ 2 (by decide)
  let decode := decodeRestrictionWord b
  let q : ℚ≥0 :=
    𝔼 w : Cslib.BitString m, if decode w = some false then (1 : ℚ≥0) else 0
  have hfree : (𝔼 w : Cslib.BitString m, if decode w = none then (1 : ℚ≥0) else 0) =
      ((2 : ℚ≥0) ^ k)⁻¹ := by
    simpa only [decode] using expect_decodeRestrictionWord_none b
  have hfixed v : (𝔼 w : Cslib.BitString m,
      if decode w = some v then (1 : ℚ≥0) else 0) = q :=
    expect_decodeRestrictionWord_some_eq b v
  have hround (f : BooleanFunction (2 ^ m)) :
      (𝔼 j : Fin d → BinaryField m,
        (formulaSize (f ∘ (polynomialRestriction hm0 j b).fill) : ℚ≥0)) ≤
        a * formulaSize f + 2 := by
    change (𝔼 j : Fin d → BinaryField m,
        (formulaSize (f ∘ Cslib.BitString.PartialAssignment.fill
          (fun i => decode (polynomialHashWord hm0 j ((Cslib.BitString.equivFin m).symm i)))) :
          ℚ≥0)) ≤ _
    simpa only [a] using
      expect_formulaSize_comp_hashFill_hastad_le hk
        (isKWiseIndependentHash_polynomialRestriction_words (d := d) hm0)
        decode le_rfl hfree hfixed f
  have ha : a ≤ 1 / 2 := by
    change (24010 * k ^ 2 : ℚ≥0) / (2 : ℚ≥0) ^ (2 * k) ≤ 1 / 2
    apply (div_le_iff₀ (by positivity)).mpr
    have hmul : (24010 * k ^ 2 : ℚ≥0) * 2 ≤ (2 : ℚ≥0) ^ (2 * k) := by
      exact_mod_cast (by simpa [mul_comm] using hshrink)
    calc (24010 * k ^ 2 : ℚ≥0)
      _ = ((24010 * k ^ 2 : ℚ≥0) * 2) * (1 / 2) := by ring
      _ ≤ (2 : ℚ≥0) ^ (2 * k) * (1 / 2) := by gcongr
      _ = (1 / 2 : ℚ≥0) * (2 : ℚ≥0) ^ (2 * k) := by ring
  simpa only [show (2 : ℚ≥0) * 2 = 4 by norm_num] using
    formulaSize_slice_lower_bound_of_round s hm0 hd1 b a 2 ha hround r hcutoff

/-- Fixed quintic circuit-size cutoff covering `m` polynomial restriction rounds with
`2 ^ (2 * Nat.log 2 m)` coefficients and prefix length `Nat.log 2 m`. -/
@[expose] def hastadFormulaCutoff (m : ℕ) : ℕ :=
  1 + m * (2 * (m + m ^ 2 * (13 * m ^ 2 + 8 * m)) + 4 * m + 6)

private theorem eventually_mul_log_add_one_sq_le (A : ℕ) :
    ∀ᶠ m in atTop, A * (Nat.log 2 m + 1) ^ 2 ≤ m := by
  filter_upwards [(Nat.tendsto_log_atTop one_lt_two).eventually
      (Nat.eventually_mul_add_one_pow_le_pow A 2 one_lt_two),
    eventually_ge_atTop 1] with m hle hm1
  exact hle.trans (Nat.pow_log_le_self 2 (by omega))

private theorem description_hastad_eventually :
    ∀ᶠ m in atTop,
      2 * (computableFunctionsLogBound m (hastadFormulaCutoff m) + 4) ≤
        2 ^ (m / (Nat.log 2 m + 1)) := by
  have hp : PolynomiallyBounded fun m : ℕ =>
      2 * ((hastadFormulaCutoff m + 1) * (2 * (m + hastadFormulaCutoff m + 1) + 3) + 4) := by
    dsimp [hastadFormulaCutoff]
    fun_prop
  obtain ⟨a, ha⟩ := hp
  filter_upwards [ha, eventually_mul_log_add_one_sq_le a,
    eventually_ge_atTop 1] with m hm ha_m hm1
  have hlog :
      2 * (computableFunctionsLogBound m (hastadFormulaCutoff m) + 4) ≤ m ^ a := by
    calc 2 * (computableFunctionsLogBound m (hastadFormulaCutoff m) + 4)
      _ ≤ 2 * ((hastadFormulaCutoff m + 1) *
            (2 * (m + hastadFormulaCutoff m + 1) + 3) + 4) := by
          gcongr
          exact computableFunctionsLogBound_le_poly _ _
      _ ≤ m ^ a := hm
  have hm_lt : m ≤ 2 ^ (Nat.log 2 m + 1) := (Nat.lt_pow_succ_log_self (by decide) m).le
  have ha_m' : a * (Nat.log 2 m + 1) * (Nat.log 2 m + 1) ≤ m := by
    simpa [sq, mul_assoc] using ha_m
  have hexp : a * (Nat.log 2 m + 1) ≤ m / (Nat.log 2 m + 1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr ha_m'
  calc 2 * (computableFunctionsLogBound m (hastadFormulaCutoff m) + 4)
    _ ≤ m ^ a := hlog
    _ ≤ (2 ^ (Nat.log 2 m + 1)) ^ a := Nat.pow_le_pow_left hm_lt a
    _ = 2 ^ (a * (Nat.log 2 m + 1)) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ (m / (Nat.log 2 m + 1)) := Nat.pow_le_pow_right (by decide) hexp

private theorem shrink_slack_eventually (q : ℕ) (hq : 1 ≤ q) :
    ∀ᶠ m in atTop, 24010 * (Nat.log 2 m) ^ 2 ≤ 2 ^ (Nat.log 2 m / (2 * q)) :=
  (Nat.tendsto_log_atTop one_lt_two).eventually
    (Nat.eventually_mul_pow_le_pow_div 24010 2 (2 * q) one_lt_two (by omega))

private theorem hastad_cutoff_le (m r k : ℕ) (hr : r ≤ m) (hkm : k ≤ m)
    (hk2 : 2 ^ k ≤ m) :
    1 + r * (2 * (m + 2 ^ (2 * k) * (13 * m ^ 2 + 8 * m)) + 4 * k + 6) ≤
      hastadFormulaCutoff m := by
  have h2pow : 2 ^ (2 * k) ≤ m ^ 2 := by
    calc 2 ^ (2 * k) = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
      _ ≤ m ^ 2 := Nat.pow_le_pow_left hk2 2
  dsimp [hastadFormulaCutoff]
  gcongr

private theorem hastad_exponent_arith {m q k r t : ℕ} (hq : 1 ≤ q) (hkq : 4 * q ≤ k)
    (ht2 : 2 * q * t ≤ k) (hmod_add : m % (k + 1) + (k + 1) * r = m)
    (hmod_lt : m % (k + 1) < k + 1) (hr3 : 3 * (k + 1) ≤ r) :
    (2 * q - 1) * m ≤ q * ((2 * k - t + 1) * r - 1) := by
  have hqt2 : 2 * (q * t) ≤ k := by linarith [show 2 * (q * t) = 2 * q * t by ring]
  have hqt_le : q * t ≤ 2 * (q * k) := by nlinarith
  have hqk_ge : k ≤ 2 * (q * k) + 3 * q := by nlinarith
  have ht_le : t ≤ k := by
    have : 1 * t ≤ 2 * q * t := Nat.mul_le_mul_right t (by omega)
    omega
  have hq_step : (2 * q - 1) * (k + 1) + (q + 1) ≤ q * (2 * k - t + 1) := by
    have hmul : q * (2 * k - t + 1) = 2 * (q * k) - q * t + q := by
      rw [Nat.mul_add, Nat.mul_sub, Nat.mul_one, show q * (2 * k) = 2 * (q * k) by ring]
    have hlhs : (2 * q - 1) * (k + 1) + (q + 1) = 2 * (q * k) + 3 * q - k := by
      have h1 : 1 ≤ 2 * q := by omega
      zify [h1, hqk_ge]
      ring
    rw [hmul, hlhs]
    zify [hqt_le, hqk_ge]
    linarith
  have hm_le : m ≤ (k + 1) * r + k := by omega
  have h1 : (2 * q - 1) * m ≤ (2 * q - 1) * (k + 1) * r + (2 * q - 1) * k := by
    calc (2 * q - 1) * m
      _ ≤ (2 * q - 1) * ((k + 1) * r + k) := Nat.mul_le_mul_left _ hm_le
      _ = (2 * q - 1) * (k + 1) * r + (2 * q - 1) * k := by ring
  have h2a : (2 * q - 1) * k + 2 * q ≤ 2 * q * k + 2 * q := by
    have : 2 * q - 1 ≤ 2 * q := Nat.sub_le _ _
    nlinarith
  have h2b : 2 * q * k + 2 * q ≤ (q + 1) * r := by nlinarith
  have h2 : (q + 1) * r ≥ (2 * q - 1) * k + 2 * q := h2a.trans h2b
  have hmul_sub : q * ((2 * k - t + 1) * r - 1) = q * (2 * k - t + 1) * r - q := by
    rw [Nat.mul_sub, Nat.mul_one, Nat.mul_assoc]
  have h3 : (2 * q - 1) * (k + 1) * r + (q + 1) * r ≤ q * (2 * k - t + 1) * r := by
    calc (2 * q - 1) * (k + 1) * r + (q + 1) * r
      _ = ((2 * q - 1) * (k + 1) + (q + 1)) * r := by ring
      _ ≤ q * (2 * k - t + 1) * r := Nat.mul_le_mul_right r hq_step
  rw [hmul_sub]
  omega

/-- For every `q ≥ 1`, truth tables of length `N = 2^m` satisfy `N ^ (2q - 1) ≤ L ^ q` for all
sufficiently large `m`, where `L` is the De Morgan leaf size of `MCSP[hastadFormulaCutoff]`. -/
theorem eventually_truthTableLength_pow_le_formulaSize_pow (q : ℕ) (hq : 1 ≤ q) :
    ∀ᶠ m in atTop, (2 ^ m : ℕ) ^ (2 * q - 1) ≤
      formulaSize ((GapMCSP.yesSet hastadFormulaCutoff).slice (2 ^ m)) ^ q := by
  filter_upwards [description_hastad_eventually, shrink_slack_eventually q hq,
    eventually_mul_log_add_one_sq_le 3,
    (Nat.tendsto_log_atTop one_lt_two).eventually (eventually_ge_atTop (4 * q)),
    eventually_ge_atTop 2] with m hdesc hshrink_q hm3 hkq hm2
  let k := Nat.log 2 m
  let r := m / (k + 1)
  let t := k / (2 * q)
  let L := formulaSize ((GapMCSP.yesSet hastadFormulaCutoff).slice (2 ^ m))
  have hk_pow : 2 ^ k ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hk_lt : k < m := Nat.lt_of_lt_of_le (Nat.lt_pow_self (by decide)) hk_pow
  have ht2 : 2 * q * t ≤ k := Nat.mul_div_le k (2 * q)
  have hshrink : 2 * (24010 * k ^ 2) ≤ 2 ^ (2 * k) := by
    have htk : t + 1 ≤ 2 * k := by have := Nat.div_le_self k (2 * q); omega
    calc 2 * (24010 * k ^ 2) ≤ 2 * 2 ^ t := by gcongr
      _ = 2 ^ (t + 1) := by rw [pow_succ']
      _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) htk
  have hr_div : (k + 1) * r ≤ m := Nat.mul_div_le m (k + 1)
  have hr3 : 3 * (k + 1) ≤ r := (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr
    (by simpa only [sq, mul_assoc] using hm3)
  have hcut := hastad_cutoff_le m r k (Nat.div_le_self m _) hk_lt.le hk_pow
  have hlo := formulaSize_slice_lower_bound_hastad hastadFormulaCutoff
    (by omega : 1 ≤ k) hk_lt hshrink r hcut
  have ha : (24010 * k ^ 2 : ℚ≥0) / (2 : ℚ≥0) ^ (2 * k) ≤ ((2 : ℚ≥0) ^ (2 * k - t))⁻¹ := by
    have hshQ : (24010 * k ^ 2 : ℚ≥0) ≤ (2 : ℚ≥0) ^ t := by exact_mod_cast hshrink_q
    have ht_le : t ≤ k := Nat.div_le_self _ _
    rw [show ((2 : ℚ≥0) ^ (2 * k - t))⁻¹ = (2 : ℚ≥0) ^ t / (2 : ℚ≥0) ^ (2 * k) by
      rw [eq_div_iff (by positivity), inv_mul_eq_iff_eq_mul₀ (by positivity),
        ← pow_add, show (2 * k - t) + t = 2 * k by omega]]
    exact div_le_div_of_nonneg_right hshQ (by positivity)
  have hL := formulaSize_ge_pow_of_round_bound (by omega : 1 ≤ r) hr_div ha hdesc hlo
  have hpow_exp : (2 * q - 1) * m ≤ q * ((2 * k - t + 1) * r - 1) :=
    hastad_exponent_arith hq hkq ht2 (Nat.mod_add_div m (k + 1))
      (Nat.mod_lt m (Nat.succ_pos k)) hr3
  calc (2 ^ m : ℕ) ^ (2 * q - 1)
    _ = 2 ^ ((2 * q - 1) * m) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ (q * ((2 * k - t + 1) * r - 1)) := Nat.pow_le_pow_right (by decide) hpow_exp
    _ = (2 ^ ((2 * k - t + 1) * r - 1)) ^ q := by rw [mul_comm, pow_mul]
    _ ≤ L ^ q := Nat.pow_le_pow_left hL q

/-- For every `ε > 0`, the truth-table length `N = 2^m` satisfies `N ^ (2 - ε) ≤ L` for all
sufficiently large `m`, where `L` is the De Morgan formula leaf size of
`MCSP[hastadFormulaCutoff]`. -/
theorem eventually_truthTableLength_rpow_le_formulaSize {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ((2 ^ m : ℕ) : ℝ) ^ (2 - ε) ≤
      (formulaSize ((GapMCSP.yesSet hastadFormulaCutoff).slice (2 ^ m)) : ℝ) := by
  obtain ⟨q0, hq0⟩ := exists_nat_one_div_lt hε
  let q := q0 + 1
  have hq : 1 ≤ q := Nat.succ_pos q0
  have hq_real : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hexp_le : (2 : ℝ) - ε ≤ ((2 * q - 1 : ℕ) : ℝ) / (q : ℝ) := by
    have hq_eq : ((2 * q - 1 : ℕ) : ℝ) / (q : ℝ) = 2 - 1 / (q : ℝ) := by
      have h1 : 1 ≤ 2 * q := by omega
      rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      field_simp [hq_real.ne']
    rw [hq_eq]
    have hq0' : (1 : ℝ) / (q : ℝ) = 1 / ((q0 : ℝ) + 1) := by simp [q]
    linarith [hq0, hq0']
  filter_upwards [eventually_truthTableLength_pow_le_formulaSize_pow q hq] with m hm
  let N : ℝ := ((2 ^ m : ℕ) : ℝ)
  let L : ℝ := (formulaSize ((GapMCSP.yesSet hastadFormulaCutoff).slice (2 ^ m)) : ℝ)
  have hN1 : 1 ≤ N := by dsimp only [N]; exact_mod_cast Nat.one_le_pow m 2 (by decide)
  have hpowR : N ^ (2 * q - 1 : ℕ) ≤ L ^ q := by dsimp only [N, L]; exact_mod_cast hm
  have hroot : (N ^ (2 * q - 1 : ℕ)) ^ ((q : ℝ)⁻¹) ≤ (L ^ q) ^ ((q : ℝ)⁻¹) :=
    Real.rpow_le_rpow (by positivity) hpowR (by positivity)
  rw [← Real.rpow_natCast N (2 * q - 1), ← Real.rpow_natCast L q,
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
    mul_inv_cancel₀ hq_real.ne', Real.rpow_one, ← div_eq_mul_inv] at hroot
  exact (Real.rpow_le_rpow_of_exponent_le hN1 hexp_le).trans hroot

end Cslib.MCSP
