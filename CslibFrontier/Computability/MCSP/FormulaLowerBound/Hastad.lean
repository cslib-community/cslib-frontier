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
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tight `Ω(N^(2 - o(1)))` De Morgan formula lower bounds for exact MCSP

Upgrades `Cslib.MCSP.FormulaLowerBound` from Subbotovskaya's `3/2` shrinkage (`Ω(N^(4/3))`) to
Håstad's `p²` shrinkage (`Cslib.Circuits.Boolean.expect_formulaSize_comp_hashFill_hastad_le`)
with logarithmic prefix length `k = ⌊log₂ m⌋` and a fixed quintic cutoff `hastadFormulaCutoff`.

For truth tables of length `N = 2^m`, this establishes the full Hirahara–Santhanam
[HiraharaSanthanam2017] `Ω(N^(2 - ε))` De Morgan formula leaf-size lower bound for every `ε > 0`.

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
* `Cslib.MCSP.eventually_truthTableLength_pow_three_le_formulaSize_sq` and
  `Cslib.MCSP.eventually_truthTableLength_pow_five_le_formulaSize_cube`: concrete `3/2` and `5/3`
  exponents.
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
  have hlo := expect_card_free_le_formulaSize_add_description s hm0 hd1 b r hcutoff
  have hup := expect_formulaSize_polynomialRestrictions_le_of_round hm0 b a 2 hround r
    ((GapMCSP.yesSet s).slice (2 ^ m))
  have hsum : (2 : ℚ≥0) * (∑ j ∈ Finset.range r, a ^ j) ≤ 4 :=
    (mul_le_mul_of_nonneg_left (sum_range_pow_le_two a ha r) (by positivity)).trans_eq
      (by norm_num)
  refine (hlo.trans (add_le_add hup le_rfl)).trans ?_
  exact (add_le_add (add_le_add le_rfl hsum) le_rfl).trans_eq (by ring)

/-- Fixed quintic circuit-size cutoff covering `m` polynomial restriction rounds with
`2 ^ (2 * Nat.log 2 m)` coefficients and prefix length `Nat.log 2 m`. -/
@[expose] def hastadFormulaCutoff (m : ℕ) : ℕ :=
  1 + m * (2 * (m + m ^ 2 * (13 * m ^ 2 + 8 * m)) + 4 * m + 6)

private theorem tendsto_natLog_atTop : Tendsto (Nat.log 2) atTop atTop := by
  refine tendsto_atTop.mpr fun K => eventually_atTop.mpr ⟨2 ^ K, fun m hm => ?_⟩
  exact (Nat.le_log_iff_pow_le (by decide)
    (lt_of_lt_of_le (Nat.two_pow_pos K) hm).ne').mpr hm

private theorem eventually_mul_log_add_one_sq_le (A : ℕ) :
    ∀ᶠ m in atTop, A * (Nat.log 2 m + 1) ^ 2 ≤ m := by
  have hp : PolynomiallyBounded fun u : ℕ => A * (u + 1) ^ 2 := by fun_prop
  filter_upwards [tendsto_natLog_atTop.eventually hp.eventually_lt_two_pow,
    eventually_ge_atTop 1] with m hlt hm1
  have hlog : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
  exact hlt.le.trans hlog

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
    ∀ᶠ m in atTop, 24010 * (Nat.log 2 m) ^ 2 ≤ 2 ^ (Nat.log 2 m / (2 * q)) := by
  have hp : PolynomiallyBounded fun u : ℕ => 24010 * (2 * q * (u + 1)) ^ 2 := by fun_prop
  have ht : Tendsto (fun m : ℕ => Nat.log 2 m / (2 * q)) atTop atTop :=
    (Nat.tendsto_div_const_atTop (by omega)).comp tendsto_natLog_atTop
  filter_upwards [ht.eventually hp.eventually_lt_two_pow] with m hm
  have hk_lt : Nat.log 2 m ≤ 2 * q * (Nat.log 2 m / (2 * q) + 1) := by
    have hmod := Nat.mod_lt (Nat.log 2 m) (show 0 < 2 * q by omega)
    have hdiv := Nat.mod_add_div (Nat.log 2 m) (2 * q)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  calc 24010 * (Nat.log 2 m) ^ 2
    _ ≤ 24010 * (2 * q * (Nat.log 2 m / (2 * q) + 1)) ^ 2 := by gcongr
    _ ≤ 2 ^ (Nat.log 2 m / (2 * q)) := hm.le

private theorem survival_hastad_lower {m k r : ℕ} (hm' : (k + 1) * r ≤ m) :
    (2 : ℚ≥0) ^ r ≤ (2 : ℚ≥0) ^ m * (((2 : ℚ≥0) ^ k)⁻¹) ^ r := by
  calc (2 : ℚ≥0) ^ r
    _ = (2 : ℚ≥0) ^ ((k + 1) * r) * (((2 : ℚ≥0) ^ k)⁻¹) ^ r := by
        rw [add_mul, one_mul, pow_add, inv_pow, ← pow_mul]
        field_simp
    _ ≤ (2 : ℚ≥0) ^ m * (((2 : ℚ≥0) ^ k)⁻¹) ^ r := by gcongr; norm_num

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
    tendsto_natLog_atTop.eventually (eventually_ge_atTop (4 * q)),
    eventually_ge_atTop 2] with m hdesc hshrink_q hm3 hkq hm2
  let k := Nat.log 2 m
  let r := m / (k + 1)
  let t := k / (2 * q)
  let L := formulaSize ((GapMCSP.yesSet hastadFormulaCutoff).slice (2 ^ m))
  have hk_pow : 2 ^ k ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hkm : k ≤ m := (Nat.lt_of_lt_of_le (Nat.lt_pow_self (by decide)) hk_pow).le
  have hk_lt : k < m := Nat.lt_of_lt_of_le (Nat.lt_pow_self (by decide)) hk_pow
  have ht_le : t ≤ k := Nat.div_le_self _ _
  have ht2 : 2 * q * t ≤ k := Nat.mul_div_le k (2 * q)
  have htk : t + 1 ≤ 2 * k := by omega
  have hshrink : 2 * (24010 * k ^ 2) ≤ 2 ^ (2 * k) := by
    calc 2 * (24010 * k ^ 2)
      _ ≤ 2 * 2 ^ t := by gcongr
      _ = 2 ^ (t + 1) := by rw [pow_succ']
      _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) htk
  have hr_div : (k + 1) * r ≤ m := Nat.mul_div_le m (k + 1)
  have hr3 : 3 * (k + 1) ≤ r := by
    refine (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr ?_
    calc 3 * (k + 1) * (k + 1) = 3 * (k + 1) ^ 2 := by ring
      _ ≤ m := hm3
  have hcut := hastad_cutoff_le m r k (Nat.div_le_self m _) hkm hk_pow
  have hlo := formulaSize_slice_lower_bound_hastad hastadFormulaCutoff
    (by omega : 1 ≤ k) hk_lt hshrink r hcut
  have hfree := survival_hastad_lower (m := m) (k := k) (r := r) hr_div
  have hlo' : (2 : ℚ≥0) ^ r ≤
      ((24010 * k ^ 2 : ℚ≥0) / (2 : ℚ≥0) ^ (2 * k)) ^ r * L +
        ((computableFunctionsLogBound m (hastadFormulaCutoff m) : ℚ≥0) + 4) := by
    simpa only [add_assoc] using hfree.trans hlo
  have hD : (computableFunctionsLogBound m (hastadFormulaCutoff m) : ℚ≥0) + 4 ≤
      (2 : ℚ≥0) ^ r / 2 := by
    apply (le_div_iff₀ (by decide : (0 : ℚ≥0) < 2)).mpr
    rw [mul_comm]
    exact_mod_cast hdesc
  let c : ℚ≥0 := (2 : ℚ≥0) ^ (2 * k - t)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have ha : (24010 * k ^ 2 : ℚ≥0) / (2 : ℚ≥0) ^ (2 * k) ≤ c⁻¹ := by
    have hshQ : (24010 * k ^ 2 : ℚ≥0) ≤ (2 : ℚ≥0) ^ t := by exact_mod_cast hshrink_q
    have hc_eq : c⁻¹ = (2 : ℚ≥0) ^ t / (2 : ℚ≥0) ^ (2 * k) := by
      dsimp [c]
      rw [eq_div_iff (by positivity), inv_mul_eq_iff_eq_mul₀ (by positivity),
        ← pow_add, show (2 * k - t) + t = 2 * k by omega]
    rw [hc_eq]
    exact div_le_div_of_nonneg_right hshQ (by positivity)
  have hha : ((24010 * k ^ 2 : ℚ≥0) / (2 : ℚ≥0) ^ (2 * k)) ^ r ≤ (c⁻¹) ^ r := by gcongr
  have hhalf : (2 : ℚ≥0) ^ r / 2 ≤ (c⁻¹) ^ r * L := by
    apply (add_le_add_iff_right ((2 : ℚ≥0) ^ r / 2)).mp
    calc (2 : ℚ≥0) ^ r / 2 + (2 : ℚ≥0) ^ r / 2 = (2 : ℚ≥0) ^ r := by ring
      _ ≤ _ := hlo'
      _ ≤ (c⁻¹) ^ r * L + (2 : ℚ≥0) ^ r / 2 := by gcongr
  have hfinal : (2 : ℚ≥0) ^ r / 2 * c ^ r ≤ L := by
    calc (2 : ℚ≥0) ^ r / 2 * c ^ r
      _ ≤ (c⁻¹) ^ r * L * c ^ r := by gcongr
      _ = L := by rw [inv_pow]; field_simp
  have hpow : (2 : ℚ≥0) ^ r / 2 = (2 : ℚ≥0) ^ (r - 1) := by
    have hr1 : 1 ≤ r := by omega
    nth_rw 1 [show r = (r - 1) + 1 by omega]
    rw [pow_succ]
    field_simp
  rw [hpow, show c ^ r = (2 : ℚ≥0) ^ ((2 * k - t) * r) by simp only [c, pow_mul],
    ← pow_add] at hfinal
  have hexp_eq : (r - 1) + (2 * k - t) * r = (2 * k - t + 1) * r - 1 := by
    have hr1 : 1 ≤ r := by omega
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm ((2 * k - t) * r) r, Nat.sub_add_comm hr1]
  rw [hexp_eq] at hfinal
  have hL : 2 ^ ((2 * k - t + 1) * r - 1) ≤ L := by exact_mod_cast hfinal
  have hpow_exp : (2 * q - 1) * m ≤ q * ((2 * k - t + 1) * r - 1) :=
    hastad_exponent_arith hq hkq ht2 (Nat.mod_add_div m (k + 1))
      (Nat.mod_lt m (Nat.succ_pos k)) hr3
  calc (2 ^ m : ℕ) ^ (2 * q - 1)
    _ = 2 ^ (m * (2 * q - 1)) := (pow_mul _ _ _).symm
    _ = 2 ^ ((2 * q - 1) * m) := by rw [mul_comm]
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

/-- Concrete `Ω(N^(3/2))` De Morgan formula leaf-size lower bound at `hastadFormulaCutoff`. -/
theorem eventually_truthTableLength_pow_three_le_formulaSize_sq :
    ∀ᶠ m in atTop, (2 ^ m : ℕ) ^ 3 ≤
      formulaSize ((GapMCSP.yesSet hastadFormulaCutoff).slice (2 ^ m)) ^ 2 := by
  simpa using eventually_truthTableLength_pow_le_formulaSize_pow 2 (by decide)

/-- Concrete `Ω(N^(5/3))` De Morgan formula leaf-size lower bound at `hastadFormulaCutoff`. -/
theorem eventually_truthTableLength_pow_five_le_formulaSize_cube :
    ∀ᶠ m in atTop, (2 ^ m : ℕ) ^ 5 ≤
      formulaSize ((GapMCSP.yesSet hastadFormulaCutoff).slice (2 ^ m)) ^ 3 := by
  simpa using eventually_truthTableLength_pow_le_formulaSize_pow 3 (by decide)

end Cslib.MCSP
