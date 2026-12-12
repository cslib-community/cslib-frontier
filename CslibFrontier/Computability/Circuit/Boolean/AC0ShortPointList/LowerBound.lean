/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.TrilinearHardness
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.LowerBound.Parametric
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stronger Constant-Depth Circuit Lower Bounds via Short Point Lists

This module combines the three engines of [Li and Zhong][LiZhong2026] (following
[Chukhin et al.][Chukhin2026]):

1. **Short point-list decomposition** (`Decomposition.lean`, `exists_pointList_partition`),
2. **Width-`b` CNF mass transfer under random restrictions** (`MassTransfer.lean`,
   `expect_cnfMass_restrict_le_one`), and
3. **Simultaneous trilinear correlation hardness** (`TrilinearHardness.lean`,
   `exists_bad_z_widthCNF_le`)

with `d - 2` stages of Håstad's switching lemma
(`CslibFrontier.Computability.Circuit.Boolean.Hastad` and
`CslibFrontier.Computability.Circuit.Boolean.Hastad.Sharp`), via the free-coordinate geometry
module (`CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.LowerBound.FreeGeometry`)
and the finite parametric lower bound
(`CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.LowerBound.Parametric`), to prove
that for **every constant depth `d ≥ 3`**, any unbounded fan-in Boolean circuit of AND/OR-depth at
most `d` (negations free) computing the explicit Goldreich–Tal trilinear function `goldreichTal n`
must have size at least `2 ^ (c_d * (n * log n) ^ (1 / (d - 1)))` for all sufficiently large `n`,
breaking Håstad's `2 ^ Ω(n ^ (1 / (d - 1)))` parity barrier at every constant depth `d ≥ 3`
([Li and Zhong][LiZhong2026]).

## Main results

* `Cslib.Circuits.Boolean.AC0ShortPointList.exists_two_rpow_le_size_goldreichTal_depthWith`:
  for every `d ≥ 3`, there exists `c > 0` such that eventually every circuit of AND/OR-depth at
  most `d` computing `goldreichTal n` has size at least `2 ^ (c * (n * log n) ^ (1 / (d - 1)))`.
* `Cslib.Circuits.Boolean.AC0ShortPointList.exists_two_rpow_le_size_goldreichTal_depth`:
  the same bound when depth counts negations.
* `Cslib.Circuits.Boolean.AC0ShortPointList.goldreichTal_notMem_AC0`: `goldreichTal ∉ AC0`.

## Implementation notes

* The proof is factored across three modules:
  `CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.LowerBound.FreeGeometry` handles
  negative-correlation concentration and difference multiplicity (`GoodGeom`);
  `CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.LowerBound.Parametric` handles
  lifting/projection, top-gate stripping, monochromatic covers, and the four-event union bound
  (`LowerBoundParams`, `size_ge_of_computes_goldreichTal_params`); and this file instantiates the
  asymptotic parameters `b = Θ(log n)`, `s = Θ((n * log n) ^ (1 / (d - 1)))`, `p = b / (64 * s)`,
  `D₀`, and `t` to derive the main asymptotic lower bounds.
* Shared scaling expressions (`scaleR`, `tailCD`, `tailCtr`, `tailCup`) are kept as `private`
  reducible abbreviations so every asymptotic helper statement stays concise without bloating the
  public API.

## References

* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [O. Goldreich, A. Tal, *Matrix rigidity of random Toeplitz matrices*][GoldreichTal2018]
* [N. Chukhin, X. Li, I. Mihajlin, Y. Zhong, *Breaking the Parity Barrier for Constant-Depth
  Circuits*][Chukhin2026]
* [X. Li, Y. Zhong, *Short Point Lists for CNFs and Stronger Constant-Depth Circuit
  Hardness*][LiZhong2026]
-/

public section

namespace Cslib.Circuits.Boolean.AC0ShortPointList

open Cslib.BitString Cslib.Circuits.Boolean

/-! ### Elementary growth bounds and asymptotic scaling abbreviations -/

/-- The super-parity scaling quantity `R = (n * log n) ^ (1 / (d - 1))`. -/
private noncomputable abbrev scaleR (d n : ℕ) : ℝ :=
  ((n : ℝ) * Real.log (n : ℝ)) ^ (((d - 1 : ℕ) : ℝ)⁻¹)

private abbrev tailCD (Cup : ℝ) : ℝ := 10 * Cup ^ 2 + 5

private noncomputable abbrev tailCtr (c₁ Cup : ℝ) : ℝ := (45 * c₁) ^ 2 / (4 * tailCD Cup)

private noncomputable abbrev tailCup (d : ℕ) (c₁ : ℝ) : ℝ :=
  1 / (64 * 34 * 8000 * ((d - 1 : ℕ) : ℝ) * (16 : ℝ) ^ (d - 3) * (c₁ / 2) ^ (d - 3 + 1))

/-- Elementary polylogarithmic growth bound: `Real.log x ≤ x ^ α / α` for `x > 0` and `α > 0`. -/
private theorem log_le_rpow_div {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hα]
  linarith

/-- For every natural `n ≥ 4`, `1 ≤ Real.log n`. -/
private theorem one_le_log_of_ge_four {n : ℕ} (hn : 4 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have he : Real.exp 1 ≤ (n : ℝ) := by
    have := Real.exp_one_lt_d9
    cast_linarith
  exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) he)

/-- For any `C > 0` and `β > 0`, eventually `C * (Real.log n) ^ 3 ≤ n ^ β`. -/
private theorem eventually_mul_log_cube_le_rpow {C β : ℝ} (hC : 0 < C) (hβ : 0 < β) :
    ∀ᶠ n : ℕ in Filter.atTop, C * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ β := by
  let α : ℝ := β / 4
  have hα : 0 < α := by positivity
  let N₀ : ℕ := ⌈(C / α ^ 3) ^ (α⁻¹)⌉₊ + 4
  refine Filter.eventually_atTop.2 ⟨N₀, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 4 ≤ n := by omega
    positivity
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by
    have : 1 ≤ n := by omega
    exact_mod_cast this)
  have hlog : Real.log (n : ℝ) ≤ (n : ℝ) ^ α / α := log_le_rpow_div hn_pos hα
  have hcube : (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (3 * α) / α ^ 3 := by
    calc (Real.log (n : ℝ)) ^ 3
        ≤ ((n : ℝ) ^ α / α) ^ 3 := pow_le_pow_left₀ hlog_nn hlog 3
      _ = ((n : ℝ) ^ α) ^ 3 / α ^ 3 := div_pow _ _ 3
      _ = (n : ℝ) ^ (3 * α) / α ^ 3 := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ α) 3, ← Real.rpow_mul hn_pos.le]
          ring_nf
  have hdom : C / α ^ 3 ≤ (n : ℝ) ^ α := by
    have hge : (C / α ^ 3) ^ (α⁻¹) ≤ (n : ℝ) := by
      have h1 : (⌈(C / α ^ 3) ^ (α⁻¹)⌉₊ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : ⌈(C / α ^ 3) ^ (α⁻¹)⌉₊ ≤ n)
      exact (Nat.le_ceil _).trans h1
    have hpow := Real.rpow_le_rpow (by positivity) hge hα.le
    rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα.ne', Real.rpow_one] at hpow
  calc C * (Real.log (n : ℝ)) ^ 3
      ≤ C * ((n : ℝ) ^ (3 * α) / α ^ 3) := mul_le_mul_of_nonneg_left hcube hC.le
    _ = (C / α ^ 3) * (n : ℝ) ^ (3 * α) := by ring
    _ ≤ (n : ℝ) ^ α * (n : ℝ) ^ (3 * α) :=
        mul_le_mul_of_nonneg_right hdom (by positivity)
    _ = (n : ℝ) ^ (α + 3 * α) := (Real.rpow_add hn_pos _ _).symm
    _ = (n : ℝ) ^ β := by
        congr 1
        dsimp only [α]
        ring

/-- For any `C > 0` and `β > 0`, eventually `C * Real.log n ≤ n ^ β`. -/
private theorem eventually_mul_log_le_rpow {C β : ℝ} (hC : 0 < C) (hβ : 0 < β) :
    ∀ᶠ n : ℕ in Filter.atTop, C * Real.log (n : ℝ) ≤ (n : ℝ) ^ β := by
  filter_upwards [eventually_mul_log_cube_le_rpow hC hβ, Filter.eventually_ge_atTop 4] with n h3 hn
  have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_ge_four hn
  have hsq : 1 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlog1]
  have hle : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by nlinarith only [hlog1, hsq]
  exact (mul_le_mul_of_nonneg_left hle hC.le).trans h3

private theorem div_four_bounds {n : ℕ} (hn10k : 10000 ≤ n) :
    (n : ℝ) / 5 ≤ ((n / 4 : ℕ) : ℝ) ∧ (n : ℝ) / 3 ≤ ((2 * (n / 4) : ℕ) : ℝ) := by
  have h1 : n ≤ 4 * (n / 4) + 3 := by omega
  exact ⟨by cast_linarith, by cast_linarith⟩

private theorem nat_log2_le_four_log {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n ^ 2) :
    (Nat.log 2 k : ℝ) ≤ 4 * Real.log (n : ℝ) := by
  have hpow : (2 : ℝ) ^ (Nat.log 2 k) ≤ (k : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hnn : (0 : ℝ) ≤ (Nat.log 2 k : ℝ) := Nat.cast_nonneg _
  have hkn_log : Real.log (k : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    calc Real.log (k : ℝ) ≤ Real.log ((n : ℝ) ^ 2) :=
          Real.log_le_log (by positivity) (by exact_mod_cast hkn)
      _ = 2 * Real.log (n : ℝ) := by
          rw [Real.log_pow]
          norm_num
  nlinarith only [hlog, hln2, hnn, hkn_log]

/-! ### Asymptotic parameter bounds -/

section AsymptoticParams

variable {d n : ℕ}

private theorem rpow_inv_le_scaleR (hn : 1 ≤ n) (hlog : 1 ≤ Real.log (n : ℝ)) :
    (n : ℝ) ^ (((d - 1 : ℕ) : ℝ)⁻¹) ≤ scaleR d n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  exact Real.rpow_le_rpow hn_pos.le (le_mul_of_one_le_right hn_pos.le hlog) (by positivity)

private theorem scaleR_pow_eq (hd : 3 ≤ d) (hlog : 0 ≤ Real.log (n : ℝ)) :
    scaleR d n ^ (d - 1) = (n : ℝ) * Real.log (n : ℝ) :=
  Real.rpow_inv_natCast_pow (mul_nonneg (Nat.cast_nonneg n) hlog) (by omega)

private theorem scaleR_sq_le (hd : 3 ≤ d) (hn : 1 ≤ n) (hlog : 1 ≤ Real.log (n : ℝ)) :
    scaleR d n ^ 2 ≤ (n : ℝ) * Real.log (n : ℝ) := by
  have hM_ge1 : (1 : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
    nlinarith only [hn1, hlog]
  have hq2 : (2 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
    have : 2 ≤ d - 1 := by omega
    exact_mod_cast this
  have hq_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by linarith
  calc scaleR d n ^ 2
      = ((n : ℝ) * Real.log (n : ℝ)) ^ ((2 : ℝ) / ((d - 1 : ℕ) : ℝ)) := by
        dsimp only [scaleR]
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith), Nat.cast_ofNat,
          div_eq_inv_mul, mul_comm]
    _ ≤ ((n : ℝ) * Real.log (n : ℝ)) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hM_ge1 ((div_le_one hq_pos).2 hq2)
    _ = (n : ℝ) * Real.log (n : ℝ) := Real.rpow_one _

/-- Choice of `D₀` and `t = r / (2 * D₀)` with difference-multiplicity, moment-order, and
`t * r ≥ C_tr * R² / log n` lower bounds. -/
private theorem goldreichTal_D0_t_bounds {r : ℕ} {c₁ Cup m : ℝ}
    (hd : 3 ≤ d) (hn10k : 10000 ≤ n) (hc₁ : 0 < c₁) (hCup : 0 < Cup)
    (hlog_b : 16000 * ((d - 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ))
    (hr_D0 : (8 * tailCD Cup / (45 * c₁)) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (((d - 1 : ℕ) : ℝ)⁻¹))
    (hm_nonneg : 0 ≤ m) (hm_le_Cup : m ≤ Cup * scaleR d n)
    (hr_ge_45c1 : 45 * c₁ * scaleR d n ≤ (r : ℝ)) :
    ∃ D₀ t : ℕ, 1 ≤ D₀ ∧ 1 ≤ t ∧
      3 * m ^ 2 ≤ 2 * ((n / 4 : ℕ) : ℝ) * (D₀ : ℝ) ∧
      400 * (n / 4) ≤ 2 ^ D₀ ∧
      4 * t ≤ r ∧ t * (2 * D₀) ≤ r ∧
      tailCtr c₁ Cup * (scaleR d n) ^ 2 / Real.log (n : ℝ) ≤ (t : ℝ) * (r : ℝ) := by
  have hq2 : 2 ≤ d - 1 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_ge3 : 3 ≤ Real.log (n : ℝ) := by cast_linarith
  have hR_ge_n : (n : ℝ) ^ (((d - 1 : ℕ) : ℝ)⁻¹) ≤ scaleR d n :=
    rpow_inv_le_scaleR (by omega) (by linarith)
  have hR2_le_M : (scaleR d n) ^ 2 ≤ (n : ℝ) * Real.log (n : ℝ) :=
    scaleR_sq_le hd (by omega) (by linarith)
  let a : ℕ := n / 4
  have ha_ge : (n : ℝ) / 5 ≤ (a : ℝ) := (div_four_bounds hn10k).1
  -- Phase 1: set `D₀ = ⌈2 m² / a⌉ + log₂(400 a) + 2` and bound `D₀ ≤ tailCD Cup * log n`.
  let D₀ : ℕ := ⌈2 * m ^ 2 / (a : ℝ)⌉₊ + Nat.log 2 (400 * a) + 2
  have hmD : 3 * m ^ 2 ≤ 2 * (a : ℝ) * (D₀ : ℝ) := by
    have h1 : 2 * m ^ 2 / (a : ℝ) ≤ (D₀ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 * m ^ 2 / (a : ℝ)⌉₊ ≤ D₀))
    have h2 := (div_le_iff₀ (Nat.cast_pos.2 (by omega : 0 < a))).1 h1
    nlinarith only [h2, sq_nonneg m]
  have hD₀_pow : 400 * a ≤ 2 ^ D₀ :=
    (Nat.lt_pow_succ_log_self (by norm_num) (400 * a)).le.trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hD₀_le : (D₀ : ℝ) ≤ tailCD Cup * Real.log (n : ℝ) := by
    have hterm1 : (⌈2 * m ^ 2 / (a : ℝ)⌉₊ : ℝ) ≤ 10 * Cup ^ 2 * Real.log (n : ℝ) + 1 := by
      have hceil : (⌈2 * m ^ 2 / (a : ℝ)⌉₊ : ℝ) < 2 * m ^ 2 / (a : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hm2 : 2 * m ^ 2 / (a : ℝ) ≤ 10 * Cup ^ 2 * Real.log (n : ℝ) := by
        calc 2 * m ^ 2 / (a : ℝ)
            ≤ 2 * (Cup * scaleR d n) ^ 2 / ((n : ℝ) / 5) :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm_nonneg hm_le_Cup 2) (by norm_num))
                (by positivity) ha_ge
          _ = 10 * Cup ^ 2 * ((scaleR d n) ^ 2 / (n : ℝ)) := by ring
          _ ≤ 10 * Cup ^ 2 * (((n : ℝ) * Real.log (n : ℝ)) / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hR2_le_M hn_pos.le)
                (by positivity)
          _ = 10 * Cup ^ 2 * Real.log (n : ℝ) := by field_simp [hn_pos.ne']
      linarith only [hceil, hm2]
    have hterm2 : (Nat.log 2 (400 * a) : ℝ) ≤ 4 * Real.log (n : ℝ) :=
      nat_log2_le_four_log (by omega) (by
        have h400 : 400 * a ≤ 100 * n := by omega
        rw [sq]
        nlinarith only [hn10k, h400])
    dsimp only [D₀, tailCD]
    cast_linarith
  -- Phase 2: set `t = r / (2 * D₀)` and deduce `t * r ≥ tailCtr c₁ Cup * R² / log n`.
  let t : ℕ := r / (2 * D₀)
  have h4D0_le_r : 4 * (D₀ : ℝ) ≤ (r : ℝ) := by
    have h3 := mul_le_mul_of_nonneg_left (hr_D0.trans hR_ge_n) (by positivity : (0 : ℝ) ≤ 45 * c₁)
    have hrew : 45 * c₁ * (8 * tailCD Cup / (45 * c₁) * Real.log (n : ℝ)) =
        8 * tailCD Cup * Real.log (n : ℝ) := by field_simp [hc₁.ne']
    have h5 : 0 ≤ tailCD Cup * Real.log (n : ℝ) := by positivity
    linarith only [hD₀_le, h3, hrew, hr_ge_45c1, h5]
  have ht1 : 1 ≤ t := (Nat.le_div_iff_mul_le (by omega)).2 (by
    have h2D0_le : 2 * D₀ ≤ r := by
      exact_mod_cast (show ((2 * D₀ : ℕ) : ℝ) ≤ (r : ℝ) by cast_linarith)
    omega)
  have htD : t * (2 * D₀) ≤ r := Nat.div_mul_le_self r (2 * D₀)
  have ht4 : 4 * t ≤ r :=
    (Nat.mul_le_mul_right t (by omega : 4 ≤ 2 * D₀)).trans ((mul_comm _ _).trans_le htD)
  have ht_ge : (r : ℝ) / (4 * (D₀ : ℝ)) ≤ (t : ℝ) := by
    have h1 : r < (t + 1) * (2 * D₀) := by
      dsimp only [t]
      have := Nat.lt_div_mul_add (by omega : 0 < 2 * D₀) (a := r)
      linarith only [this]
    have h2 : (r : ℝ) / (2 * (D₀ : ℝ)) ≤ (t : ℝ) + 1 :=
      (div_le_iff₀ (by positivity)).2 (by exact_mod_cast h1.le)
    have h3 : 1 ≤ (r : ℝ) / (4 * (D₀ : ℝ)) := (one_le_div (by positivity)).2 h4D0_le_r
    have hhalf : (r : ℝ) / (2 * (D₀ : ℝ)) = 2 * ((r : ℝ) / (4 * (D₀ : ℝ))) := by ring
    linarith only [h2, h3, hhalf]
  have htr_ge : tailCtr c₁ Cup * (scaleR d n) ^ 2 / Real.log (n : ℝ) ≤ (t : ℝ) * (r : ℝ) := by
    have hCD : 0 < tailCD Cup := by positivity
    have hlog_ne : Real.log (n : ℝ) ≠ 0 := by positivity
    calc tailCtr c₁ Cup * (scaleR d n) ^ 2 / Real.log (n : ℝ)
        = (45 * c₁ * scaleR d n) ^ 2 / (4 * (tailCD Cup * Real.log (n : ℝ))) := by
          dsimp only [tailCtr]
          field_simp [hCD.ne', hlog_ne]
      _ ≤ (r : ℝ) ^ 2 / (4 * (D₀ : ℝ)) :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hr_ge_45c1 2)
            (by positivity) (by linarith only [hD₀_le])
      _ = (r : ℝ) / (4 * (D₀ : ℝ)) * (r : ℝ) := by ring
      _ ≤ (t : ℝ) * (r : ℝ) := mul_le_mul_of_nonneg_right ht_ge (Nat.cast_nonneg r)
  exact ⟨D₀, t, by omega, ht1, hmD, hD₀_pow, ht4, htD, htr_ge⟩

/-- Upper bound on the point-list description length:
`6 * r * pointListBound b (6 * r) ≤ 9 * Cup * R^(9/8) * (log n)^2`. -/
private theorem goldreichTal_mMax_Lmax_le {b r : ℕ} {Cup : ℝ}
    (hd : 3 ≤ d) (hn10k : 10000 ≤ n) (hCup : 0 < Cup) (hr_le_n : 6 * r ≤ n)
    (hlog_b : 16000 * ((d - 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ))
    (hb_le : (b : ℝ) ≤ Real.log (n : ℝ) / (8000 * ((d - 1 : ℕ) : ℝ)))
    (hr_le_Cup : (r : ℝ) ≤ (Cup / 4) * scaleR d n) :
    ((6 * r * pointListBound b (6 * r) : ℕ) : ℝ) ≤
      9 * Cup * (scaleR d n) ^ ((9 : ℝ) / 8) * (Real.log (n : ℝ)) ^ 2 := by
  let q : ℕ := d - 1
  have hq2 : 2 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by cast_linarith
  have hR_pos : 0 < scaleR d n := Real.rpow_pos_of_pos (by positivity) _
  have hR_ge_n : (n : ℝ) ^ ((q : ℝ)⁻¹) ≤ scaleR d n :=
    rpow_inv_le_scaleR (by omega) hlog_ge1
  have h2pow_b : (2 : ℝ) ^ (1000 * b) ≤ (scaleR d n) ^ ((1 : ℝ) / 8) := by
    have h2_le_exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h1 : (2 : ℝ) ^ (1000 * b) ≤ Real.exp ((1000 * b : ℕ) : ℝ) :=
      (pow_le_pow_left₀ (by norm_num) h2_le_exp _).trans_eq
        (by rw [← Real.exp_natCast_mul, mul_one])
    have h2 : ((1000 * b : ℕ) : ℝ) ≤ Real.log (n : ℝ) / (8 * (q : ℝ)) := by
      push_cast
      have hmul := mul_le_mul_of_nonneg_left hb_le (by norm_num : (0 : ℝ) ≤ 1000)
      have hrew : 1000 * (Real.log (n : ℝ) / (8000 * (q : ℝ))) =
          Real.log (n : ℝ) / (8 * (q : ℝ)) := by
        field_simp [hq_pos.ne']
        ring
      linarith only [hmul, hrew]
    have h4 : Real.exp (Real.log (n : ℝ) / (8 * (q : ℝ))) ≤ (scaleR d n) ^ ((1 : ℝ) / 8) := by
      calc Real.exp (Real.log (n : ℝ) / (8 * (q : ℝ)))
          = ((n : ℝ) ^ ((q : ℝ)⁻¹)) ^ ((1 : ℝ) / 8) := by
            rw [← Real.rpow_mul hn_pos.le, Real.rpow_def_of_pos hn_pos]
            congr 1
            ring
        _ ≤ (scaleR d n) ^ ((1 : ℝ) / 8) :=
            Real.rpow_le_rpow (by positivity) hR_ge_n (by norm_num)
    exact (h1.trans (Real.exp_le_exp.2 h2)).trans h4
  have hb_le_log : (b : ℝ) ≤ Real.log (n : ℝ) :=
    hb_le.trans ((div_le_iff₀ (by positivity)).2 (by cast_nlinarith))
  have hlog_mMax : (Nat.log 2 (2 * (6 * r) + 1) : ℝ) ≤ 4 * Real.log (n : ℝ) :=
    nat_log2_le_four_log (by omega) (by
      rw [sq]
      nlinarith only [hr_le_n, hn10k])
  have hpoly_log : (b : ℝ) * ((Nat.log 2 (2 * (6 * r) + 1) : ℝ) + 1) + 1 ≤
      6 * (Real.log (n : ℝ)) ^ 2 := by
    have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg _
    nlinarith only [hb_le_log, hlog_mMax, hlog_ge1, hb_nn]
  have hL_le : (pointListBound b (6 * r) : ℝ) ≤
      (scaleR d n) ^ ((1 : ℝ) / 8) * (6 * (Real.log (n : ℝ)) ^ 2) := by
    dsimp only [pointListBound]
    push_cast
    exact mul_le_mul h2pow_b hpoly_log (by positivity) (by positivity)
  have hR98 : scaleR d n * (scaleR d n) ^ ((1 : ℝ) / 8) = (scaleR d n) ^ ((9 : ℝ) / 8) := by
    calc scaleR d n * (scaleR d n) ^ ((1 : ℝ) / 8)
        = (scaleR d n) ^ (1 : ℝ) * (scaleR d n) ^ ((1 : ℝ) / 8) := by rw [Real.rpow_one]
      _ = (scaleR d n) ^ ((1 : ℝ) + (1 : ℝ) / 8) := (Real.rpow_add hR_pos _ _).symm
      _ = (scaleR d n) ^ ((9 : ℝ) / 8) := by norm_num
  have hmMax_le : ((6 * r : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * Cup * scaleR d n := by cast_linarith
  rw [Nat.cast_mul]
  calc ((6 * r : ℕ) : ℝ) * (pointListBound b (6 * r) : ℝ)
      ≤ ((3 / 2 : ℝ) * Cup * scaleR d n) *
          ((scaleR d n) ^ ((1 : ℝ) / 8) * (6 * (Real.log (n : ℝ)) ^ 2)) :=
        mul_le_mul hmMax_le hL_le (Nat.cast_nonneg _) (by positivity)
    _ = 9 * Cup * (scaleR d n * (scaleR d n) ^ ((1 : ℝ) / 8)) * (Real.log (n : ℝ)) ^ 2 := by ring
    _ = 9 * Cup * (scaleR d n) ^ ((9 : ℝ) / 8) * (Real.log (n : ℝ)) ^ 2 := by rw [hR98]

/-- `BadZ` union-bound tail:
`(2 : ℝ) ^ (6 * r * pointListBound b (6 * r)) * (t + 1) * 2 ^ (-t * r / 8) ≤ 1 / 100`. -/
private theorem goldreichTal_badZ_tail {b r t : ℕ} {c₁ Cup : ℝ}
    (hd : 3 ≤ d) (hn10k : 10000 ≤ n) (hc₁ : 0 < c₁) (hCup : 0 < Cup)
    (ht1 : 1 ≤ t) (hr64 : 64 ≤ r) (hr_le_n : 6 * r ≤ n)
    (hlog_b : 16000 * ((d - 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ))
    (hbadz : (32 * (9 * Cup) / tailCtr c₁ Cup) * (Real.log (n : ℝ)) ^ 3 ≤
      (n : ℝ) ^ ((7 : ℝ) / (8 * ((d - 1 : ℕ) : ℝ))))
    (ht_r : (16000 / tailCtr c₁ Cup) * Real.log (n : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / ((d - 1 : ℕ) : ℝ)))
    (hb_le : (b : ℝ) ≤ Real.log (n : ℝ) / (8000 * ((d - 1 : ℕ) : ℝ)))
    (hr_le_Cup : (r : ℝ) ≤ (Cup / 4) * scaleR d n)
    (htr_ge : tailCtr c₁ Cup * (scaleR d n) ^ 2 / Real.log (n : ℝ) ≤ (t : ℝ) * (r : ℝ)) :
    (2 : ℝ) ^ (6 * r * pointListBound b (6 * r)) * ((t : ℝ) + 1) *
      (2 : ℝ) ^ (-((t : ℝ) * (r : ℝ)) / 8) ≤ 1 / 100 := by
  let q : ℕ := d - 1
  have hq2 : 2 ≤ q := by omega
  have hC_tr : 0 < tailCtr c₁ Cup := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by cast_linarith
  have hR_pos : 0 < scaleR d n := Real.rpow_pos_of_pos (by positivity) _
  have hR_ge_n : (n : ℝ) ^ ((q : ℝ)⁻¹) ≤ scaleR d n := rpow_inv_le_scaleR (by omega) hlog_ge1
  have hmMaxL_le := goldreichTal_mMax_Lmax_le hd hn10k hCup hr_le_n hlog_b hb_le hr_le_Cup
  -- Show the description-length exponent `6 * r * pointListBound` is at most `t * r / 32`.
  have hmMaxL_le_tr : ((6 * r * pointListBound b (6 * r) : ℕ) : ℝ) ≤ (t : ℝ) * (r : ℝ) / 32 := by
    have hR78 : (32 * (9 * Cup) / tailCtr c₁ Cup) * (Real.log (n : ℝ)) ^ 3 ≤
        (scaleR d n) ^ ((7 : ℝ) / 8) :=
      hbadz.trans (by
        calc (n : ℝ) ^ ((7 : ℝ) / (8 * (q : ℝ)))
            = ((n : ℝ) ^ ((q : ℝ)⁻¹)) ^ ((7 : ℝ) / 8) := by
              rw [← Real.rpow_mul hn_pos.le]
              congr 1
              ring
          _ ≤ (scaleR d n) ^ ((7 : ℝ) / 8) :=
              Real.rpow_le_rpow (by positivity) hR_ge_n (by norm_num))
    have hstep : 9 * Cup * (scaleR d n) ^ ((9 : ℝ) / 8) * (Real.log (n : ℝ)) ^ 2 ≤
        (tailCtr c₁ Cup * (scaleR d n) ^ 2 / Real.log (n : ℝ)) / 32 := by
      rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hR78
        (by positivity : 0 ≤ tailCtr c₁ Cup * (scaleR d n) ^ ((9 : ℝ) / 8))
      have hlhs : tailCtr c₁ Cup * (scaleR d n) ^ ((9 : ℝ) / 8) *
            ((32 * (9 * Cup) / tailCtr c₁ Cup) * (Real.log (n : ℝ)) ^ 3) =
          9 * Cup * (scaleR d n) ^ ((9 : ℝ) / 8) * (Real.log (n : ℝ)) ^ 2 * 32 *
            Real.log (n : ℝ) := by
        field_simp [hC_tr.ne']
      have hrhs : tailCtr c₁ Cup * (scaleR d n) ^ ((9 : ℝ) / 8) * (scaleR d n) ^ ((7 : ℝ) / 8) =
          tailCtr c₁ Cup * (scaleR d n) ^ 2 := by
        rw [mul_assoc, ← Real.rpow_add hR_pos, ← Real.rpow_natCast (scaleR d n) 2]
        congr 2
        norm_num
      linarith only [hmul, hlhs, hrhs]
    exact hmMaxL_le.trans (hstep.trans (div_le_div_of_nonneg_right htr_ge (by norm_num)))
  -- Bound `t * r ≥ 16000` and `t + 1 ≤ 2 ^ (t * r / 32)`.
  have htr_ge_16k : (16000 : ℝ) ≤ (t : ℝ) * (r : ℝ) := by
    have hR2_n : (n : ℝ) ^ ((2 : ℝ) / (q : ℝ)) ≤ (scaleR d n) ^ 2 := by
      calc (n : ℝ) ^ ((2 : ℝ) / (q : ℝ))
          = ((n : ℝ) ^ ((q : ℝ)⁻¹)) ^ 2 := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]
            congr 1
            ring
        _ ≤ (scaleR d n) ^ 2 := pow_le_pow_left₀ (by positivity) hR_ge_n 2
    have h1 : (16000 : ℝ) ≤ tailCtr c₁ Cup * (scaleR d n) ^ 2 / Real.log (n : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      have h2 := mul_le_mul_of_nonneg_left (ht_r.trans hR2_n) hC_tr.le
      have hrew : tailCtr c₁ Cup * (16000 / tailCtr c₁ Cup * Real.log (n : ℝ)) =
          16000 * Real.log (n : ℝ) := by field_simp [hC_tr.ne']
      linarith only [h2, hrew]
    exact h1.trans htr_ge
  have ht1_le : (t : ℝ) + 1 ≤ (2 : ℝ) ^ ((t : ℝ) * (r : ℝ) / 32) := by
    have ht_le_pow : (t : ℝ) + 1 ≤ (2 : ℝ) ^ (t + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := t + 1)).le
    calc (t : ℝ) + 1 ≤ (2 : ℝ) ^ ((t + 1 : ℕ) : ℝ) := by rwa [Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ ((t : ℝ) * (r : ℝ) / 32) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by cast_nlinarith)
  calc (2 : ℝ) ^ (6 * r * pointListBound b (6 * r)) * ((t : ℝ) + 1) *
          (2 : ℝ) ^ (-((t : ℝ) * (r : ℝ)) / 8)
      = (2 : ℝ) ^ ((6 * r * pointListBound b (6 * r) : ℕ) : ℝ) * ((t : ℝ) + 1) *
          (2 : ℝ) ^ (-((t : ℝ) * (r : ℝ)) / 8) := by rw [Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ ((t : ℝ) * (r : ℝ) / 32) * (2 : ℝ) ^ ((t : ℝ) * (r : ℝ) / 32) *
          (2 : ℝ) ^ (-((t : ℝ) * (r : ℝ)) / 8) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (Real.rpow_le_rpow_of_exponent_le one_le_two hmMaxL_le_tr) ht1_le
            (by positivity) (by positivity)) (by positivity)
    _ = (2 : ℝ) ^ (-((t : ℝ) * (r : ℝ)) / 16) := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 1
        ring
    _ ≤ (2 : ℝ) ^ (-10 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [htr_ge_16k])
    _ ≤ 1 / 100 := by norm_num

/-- Final contradiction tail: `101 * (n + 2 ^ s) * 2 ^ (-r / 30) < 1 / 4`. -/
private theorem goldreichTal_contra_tail {s r : ℕ} (hn : 1 ≤ n) (hs100 : 100 ≤ s)
    (hlog_s : Real.log (n : ℝ) ≤ (s : ℝ) / 2) (hr_ge_90s : 90 * (s : ℝ) ≤ (r : ℝ)) :
    101 * ((n : ℝ) + (2 : ℝ) ^ s) * (2 : ℝ) ^ (-((r : ℝ) / 30)) < 1 / 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hn_le_2s : (n : ℝ) ≤ (2 : ℝ) ^ s := by
    have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
    have hexp : Real.log (n : ℝ) ≤ (s : ℝ) * Real.log 2 := by nlinarith only [hlog_s, hln2, hs_nn]
    calc (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log hn_pos).symm
      _ ≤ Real.exp ((s : ℝ) * Real.log 2) := Real.exp_le_exp.2 hexp
      _ = (2 : ℝ) ^ s := by rw [mul_comm, ← Real.rpow_def_of_pos two_pos, Real.rpow_natCast]
  have hpow_le : (2 : ℝ) ^ (-((r : ℝ) / 30)) ≤ (2 : ℝ) ^ (-(3 * (s : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hr_ge_90s])
  have h2s_ge : (1024 : ℝ) ≤ (2 : ℝ) ^ (2 * s) := by
    have h1 : (2 : ℕ) ^ 10 ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast h1
  have h3s_cast : (3 * (s : ℝ)) = ((3 * s : ℕ) : ℝ) := by
    push_cast
    ring
  have h3s_split : 3 * s = s + 2 * s := by omega
  calc 101 * ((n : ℝ) + (2 : ℝ) ^ s) * (2 : ℝ) ^ (-((r : ℝ) / 30))
      ≤ 101 * ((2 : ℝ) ^ s + (2 : ℝ) ^ s) * (2 : ℝ) ^ (-(3 * (s : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hn_le_2s]) (by norm_num))
          hpow_le (by positivity) (by positivity)
    _ = 101 * ((2 : ℝ) ^ s + (2 : ℝ) ^ s) / ((2 : ℝ) ^ s * (2 : ℝ) ^ (2 * s)) := by
        rw [Real.rpow_neg two_pos.le, h3s_cast, Real.rpow_natCast, h3s_split, pow_add,
          div_eq_mul_inv]
    _ = 202 / (2 : ℝ) ^ (2 * s) := by
        have h2s0 : (2 : ℝ) ^ s ≠ 0 := by positivity
        have h22s0 : (2 : ℝ) ^ (2 * s) ≠ 0 := by positivity
        field_simp [h2s0, h22s0]
        ring
    _ ≤ 202 / 1024 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2s_ge
    _ < 1 / 4 := by norm_num

/-- Construct `D₀` and `t` verifying all `LowerBoundParams` inequalities for a fixed sufficiently
large `n` given the `b, s, N, m` bounds. -/
private theorem goldreichTal_tail_bounds {s b : ℕ} {c₁ Cup : ℝ}
    (hd : 3 ≤ d) (hn10k : 10000 ≤ n) (hc₁ : 0 < c₁) (hCup : 0 < Cup)
    (hlog_b : 16000 * ((d - 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ))
    (hbadz : (32 * (9 * Cup) / tailCtr c₁ Cup) * (Real.log (n : ℝ)) ^ 3 ≤
      (n : ℝ) ^ ((7 : ℝ) / (8 * ((d - 1 : ℕ) : ℝ))))
    (ht_r : (16000 / tailCtr c₁ Cup) * Real.log (n : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / ((d - 1 : ℕ) : ℝ)))
    (hr_D0 : (8 * tailCD Cup / (45 * c₁)) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (((d - 1 : ℕ) : ℝ)⁻¹))
    (hb1 : 1 ≤ b) (hb_le : (b : ℝ) ≤ Real.log (n : ℝ) / (8000 * ((d - 1 : ℕ) : ℝ)))
    (hbs : b ≤ s) (hs_ge_100 : 100 ≤ s)
    (hs_ge : (c₁ / 2) * scaleR d n ≤ (s : ℝ))
    (hlog_le_c1R : Real.log (n : ℝ) ≤ (c₁ / 4000) * scaleR d n)
    (hN_cond : s * (16 * s + 1) ^ (d - 3) ≤ (2 * (n / 4)) / 17)
    (hm_ge_400s : 400 * (s : ℝ) ≤ stage2ExpectedFree n d s ((b : ℝ) / (64 * (s : ℝ))))
    (hm_le_Cup : stage2ExpectedFree n d s ((b : ℝ) / (64 * (s : ℝ))) ≤ Cup * scaleR d n) :
    ∃ D₀ t : ℕ, LowerBoundParams n d s b D₀ t ((b : ℝ) / (64 * (s : ℝ))) := by
  let p : ℝ := (b : ℝ) / (64 * (s : ℝ))
  let m : ℝ := stage2ExpectedFree n d s p
  let r : ℕ := stage2TargetFree n d s p
  have hr_ge_90s : 90 * (s : ℝ) ≤ (r : ℝ) := by
    have h1 : m / 4 < (r : ℝ) + 1 := Nat.lt_floor_add_one (m / 4)
    cast_linarith
  have hr_ge_45c1 : 45 * c₁ * scaleR d n ≤ (r : ℝ) := by linarith only [hr_ge_90s, hs_ge]
  have hr_le_m4 : (r : ℝ) ≤ m / 4 := Nat.floor_le (by positivity)
  obtain ⟨D₀, t, hD₀_ge1, ht1, hmD, hD₀_pow, ht4, htD, htr_ge⟩ :=
    goldreichTal_D0_t_bounds hd hn10k hc₁ hCup hlog_b hr_D0 (by positivity) hm_le_Cup hr_ge_45c1
  have hr_le_n : 6 * r ≤ n := by
    have hN_le : stage1FreeCount n d s ≤ 2 * (n / 4) :=
      (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
    have hp1 : p ≤ 1 := (div_le_one (by positivity)).2 (by cast_linarith)
    have hm_le_2a : m ≤ 2 * ((n / 4 : ℕ) : ℝ) := by
      have hN_R : (stage1FreeCount n d s : ℝ) ≤ 2 * ((n / 4 : ℕ) : ℝ) := by exact_mod_cast hN_le
      have hN_nn : (0 : ℝ) ≤ (stage1FreeCount n d s : ℝ) := Nat.cast_nonneg _
      dsimp only [m, stage2ExpectedFree]
      nlinarith only [hN_R, hp1, hN_nn]
    have h6r : 6 * r ≤ 3 * (n / 4) := by
      exact_mod_cast (show ((6 * r : ℕ) : ℝ) ≤ ((3 * (n / 4) : ℕ) : ℝ) by cast_linarith)
    omega
  have hr64 : 64 ≤ r := by exact_mod_cast (show (64 : ℝ) ≤ (r : ℝ) by cast_linarith)
  have hbad_z := goldreichTal_badZ_tail hd hn10k hc₁ hCup ht1 hr64 hr_le_n hlog_b hbadz ht_r hb_le
    (by linarith only [hr_le_m4, hm_le_Cup]) htr_ge
  have hlog_s : Real.log (n : ℝ) ≤ (s : ℝ) / 2 := by
    have hposR : 0 ≤ c₁ * scaleR d n := by positivity
    linarith only [hlog_le_c1R, hs_ge, hposR]
  exact ⟨D₀, t,
    { depth_ge := hd
      block_pos := by omega
      shallow_ge := by omega
      width_pos := hb1
      width_le := hbs
      diffMult_pos := hD₀_ge1
      moment_pos := ht1
      stage1_cond := hN_cond
      prob_pos := by positivity
      prob_le := le_rfl
      expectedFree_ge := by cast_linarith
      diffMult_sq := hmD
      diffMult_pow := hD₀_pow
      four_mul_moment_le := ht4
      moment_mul_diffMult_le := htD
      badZ_tail := hbad_z
      contra_tail := goldreichTal_contra_tail (by omega) hs_ge_100 hlog_s hr_ge_90s }⟩

/-- Stage-1 switching product bound: `(17 : ℝ) ^ (d - 3) * (s : ℝ) ^ (d - 3 + 1) ≤ n / 10000`. -/
private theorem goldreichTal_switching_prod_le {s : ℕ} {c₁ : ℝ}
    (hd : 3 ≤ d) (hn : 1 ≤ n) (hc₁ : 0 < c₁) (hlog_ge1 : 1 ≤ Real.log (n : ℝ))
    (hs_le : (s : ℝ) ≤ c₁ * scaleR d n)
    (hsw : (10000 * (17 : ℝ) ^ (d - 3) * c₁ ^ (d - 3 + 1)) * (Real.log (n : ℝ)) ^ 3 ≤
      (n : ℝ) ^ (((d - 1 : ℕ) : ℝ)⁻¹)) :
    (17 : ℝ) ^ (d - 3) * (s : ℝ) ^ (d - 3 + 1) ≤ (n : ℝ) / 10000 := by
  let e : ℕ := d - 3
  let q : ℕ := d - 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hR_pos : 0 < scaleR d n := Real.rpow_pos_of_pos (by positivity) _
  have hR_pow : (scaleR d n) ^ q = (n : ℝ) * Real.log (n : ℝ) :=
    scaleR_pow_eq hd (by linarith)
  have hR_ge_n : (n : ℝ) ^ ((q : ℝ)⁻¹) ≤ scaleR d n := rpow_inv_le_scaleR hn hlog_ge1
  have hq_eq : e + 1 + 1 = q := by omega
  have hs_pow_M : (s : ℝ) ^ (e + 1) ≤ c₁ ^ (e + 1) * ((n : ℝ) * Real.log (n : ℝ)) / scaleR d n := by
    rw [le_div_iff₀ hR_pos]
    calc (s : ℝ) ^ (e + 1) * scaleR d n
        ≤ (c₁ * scaleR d n) ^ (e + 1) * scaleR d n :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hs_le _) hR_pos.le
      _ = c₁ ^ (e + 1) * (scaleR d n) ^ q := by
          rw [mul_pow, mul_assoc, ← pow_succ, hq_eq]
      _ = c₁ ^ (e + 1) * ((n : ℝ) * Real.log (n : ℝ)) := by rw [hR_pow]
  refine (mul_le_mul_of_nonneg_left hs_pow_M (by positivity)).trans ?_
  rw [mul_div_assoc', div_le_div_iff₀ hR_pos (by norm_num)]
  have hlog_cube : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by
    nlinarith [hlog_ge1, sq_nonneg (Real.log (n : ℝ) - 1)]
  have hstep : 10000 * (17 : ℝ) ^ e * c₁ ^ (e + 1) * Real.log (n : ℝ) ≤ scaleR d n :=
    (mul_le_mul_of_nonneg_left hlog_cube (by positivity)).trans (hsw.trans hR_ge_n)
  have hmul := mul_le_mul_of_nonneg_left hstep hn_pos.le
  linarith only [hmul]

/-- Stage-1 switching feasibility: `s * (16 * s + 1) ^ (d - 3) ≤ (2 * (n / 4)) / 17`. -/
private theorem goldreichTal_stage1_cond {s : ℕ}
    (hn10k : 10000 ≤ n) (hs1 : 1 ≤ s)
    (hsw_real : (17 : ℝ) ^ (d - 3) * (s : ℝ) ^ (d - 3 + 1) ≤ (n : ℝ) / 10000) :
    s * (16 * s + 1) ^ (d - 3) ≤ (2 * (n / 4)) / 17 := by
  let e : ℕ := d - 3
  have h2a_ge : (n : ℝ) / 3 ≤ ((2 * (n / 4) : ℕ) : ℝ) := (div_four_bounds hn10k).2
  have h16s_le : (16 * s + 1 : ℝ) ≤ 17 * (s : ℝ) := by cast_linarith
  have hpow_le : (((16 * s + 1) ^ e : ℕ) : ℝ) ≤ (17 : ℝ) ^ e * (s : ℝ) ^ e := by
    push_cast
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h16s_le e
  have h1 : ((s * (16 * s + 1) ^ e : ℕ) : ℝ) ≤ (17 : ℝ) ^ e * (s : ℝ) ^ (e + 1) := by
    rw [Nat.cast_mul]
    calc (s : ℝ) * (((16 * s + 1) ^ e : ℕ) : ℝ)
        ≤ (s : ℝ) * ((17 : ℝ) ^ e * (s : ℝ) ^ e) :=
          mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
      _ = (17 : ℝ) ^ e * (s : ℝ) ^ (e + 1) := by
          rw [pow_succ']
          ring
  have h3 : (s * (16 * s + 1) ^ e) * 17 ≤ 2 * (n / 4) := by
    exact_mod_cast (show ((s * (16 * s + 1) ^ e : ℕ) : ℝ) * 17 ≤ ((2 * (n / 4) : ℕ) : ℝ) by
      cast_linarith)
  exact (Nat.le_div_iff_mul_le (by norm_num)).2 h3

/-- Lower bound on `stage1FreeCount n d s`:
`n / (60 * 17 ^ (d - 3) * s ^ (d - 3)) ≤ stage1FreeCount n d s`. -/
private theorem goldreichTal_stage1FreeCount_ge {s : ℕ}
    (hn10k : 10000 ≤ n) (hs1 : 1 ≤ s)
    (hsw_real : (17 : ℝ) ^ (d - 3) * (s : ℝ) ^ (d - 3 + 1) ≤ (n : ℝ) / 10000) :
    (n : ℝ) / (60 * (17 : ℝ) ^ (d - 3) * (s : ℝ) ^ (d - 3)) ≤ (stage1FreeCount n d s : ℝ) := by
  let e : ℕ := d - 3
  have h2a_ge : (n : ℝ) / 3 ≤ ((2 * (n / 4) : ℕ) : ℝ) := (div_four_bounds hn10k).2
  have h16s_le : (16 * s + 1 : ℝ) ≤ 17 * (s : ℝ) := by cast_linarith
  have hpow_le : (((16 * s + 1) ^ e : ℕ) : ℝ) ≤ (17 : ℝ) ^ e * (s : ℝ) ^ e := by
    push_cast
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h16s_le e
  have hden_pos : (0 : ℝ) < (17 : ℝ) ^ e * (s : ℝ) ^ e := by positivity
  have h2a_div : (n : ℝ) / 55 ≤ (((2 * (n / 4)) / 17 : ℕ) : ℝ) := by
    have h1 : 2 * (n / 4) ≤ 17 * ((2 * (n / 4)) / 17) + 16 := by omega
    cast_linarith
  have hN_div :
      (((2 * (n / 4)) / 17 : ℕ) : ℝ) / (((16 * s + 1) ^ e : ℕ) : ℝ) - 1 ≤
        (stage1FreeCount n d s : ℝ) := by
    have h1 : (2 * (n / 4)) / 17 < (stage1FreeCount n d s + 1) * (16 * s + 1) ^ e := by
      dsimp only [stage1FreeCount]
      have := Nat.lt_div_mul_add (by positivity : 0 < (16 * s + 1) ^ e) (a := (2 * (n / 4)) / 17)
      linarith only [this]
    have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < (((16 * s + 1) ^ e : ℕ) : ℝ))).2
      (by exact_mod_cast h1.le : (((2 * (n / 4)) / 17 : ℕ) : ℝ) ≤
        ((stage1FreeCount n d s : ℝ) + 1) * (((16 * s + 1) ^ e : ℕ) : ℝ))
    linarith only [h2]
  have hdiv_ge : (n : ℝ) / (55 * (17 : ℝ) ^ e * (s : ℝ) ^ e) ≤
      (((2 * (n / 4)) / 17 : ℕ) : ℝ) / (((16 * s + 1) ^ e : ℕ) : ℝ) := by
    calc (n : ℝ) / (55 * (17 : ℝ) ^ e * (s : ℝ) ^ e)
        = ((n : ℝ) / 55) / ((17 : ℝ) ^ e * (s : ℝ) ^ e) := by ring
      _ ≤ (((2 * (n / 4)) / 17 : ℕ) : ℝ) / (((16 * s + 1) ^ e : ℕ) : ℝ) :=
          div_le_div₀ (by positivity) h2a_div (by positivity) hpow_le
  have h1_le : (1 : ℝ) ≤ (n : ℝ) / (660 * (17 : ℝ) ^ e * (s : ℝ) ^ e) := by
    rw [one_le_div (by positivity)]
    have hse : (17 : ℝ) ^ e * (s : ℝ) ^ e ≤ (17 : ℝ) ^ e * (s : ℝ) ^ (e + 1) := by
      rw [pow_succ]
      cast_nlinarith
    linarith only [hse, hsw_real]
  have hgap : (n : ℝ) / (55 * (17 : ℝ) ^ e * (s : ℝ) ^ e) -
      (n : ℝ) / (60 * (17 : ℝ) ^ e * (s : ℝ) ^ e) =
      (n : ℝ) / (660 * (17 : ℝ) ^ e * (s : ℝ) ^ e) := by
    field_simp [hden_pos.ne']
    ring
  linarith only [hN_div, hdiv_ge, h1_le, hgap]

/-- Upper bound on `stage1FreeCount n d s`:
`stage1FreeCount n d s ≤ n / (34 * 16 ^ (d - 3) * s ^ (d - 3))`. -/
private theorem goldreichTal_stage1FreeCount_le {s : ℕ} (hs1 : 1 ≤ s) :
    (stage1FreeCount n d s : ℝ) ≤ (n : ℝ) / (34 * (16 : ℝ) ^ (d - 3) * (s : ℝ) ^ (d - 3)) := by
  let e : ℕ := d - 3
  have hnat : stage1FreeCount n d s * (17 * (16 * s) ^ e) ≤ 2 * (n / 4) := by
    calc stage1FreeCount n d s * (17 * (16 * s) ^ e)
        ≤ stage1FreeCount n d s * (17 * (16 * s + 1) ^ e) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) e))
      _ = (stage1FreeCount n d s * (16 * s + 1) ^ e) * 17 := by ring
      _ ≤ ((2 * (n / 4)) / 17) * 17 := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ ≤ 2 * (n / 4) := Nat.div_mul_le_self _ _
  have hR2 : (stage1FreeCount n d s : ℝ) * (34 * (16 * (s : ℝ)) ^ e) ≤ (n : ℝ) := by
    have h2a_le : 2 * (2 * (n / 4)) ≤ n := by omega
    have hnat' : stage1FreeCount n d s * (34 * (16 * s) ^ e) ≤ n := by linarith only [hnat, h2a_le]
    exact_mod_cast hnat'
  rw [mul_pow] at hR2
  exact (le_div_iff₀ (by positivity)).2 (by linarith only [hR2])

/-- Lower bound on expected surviving free count: `400 * s ≤ (b / (64 * s)) * N`. -/
private theorem goldreichTal_expectedFree_ge {b s N : ℕ} {c₁ : ℝ}
    (hd : 3 ≤ d) (hs : 1 ≤ s)
    (hlog_pos : 0 < Real.log (n : ℝ))
    (hc₁_pow : c₁ ^ (d - 1) =
      1 / (400 * (61440000 * ((d - 1 : ℕ) : ℝ) * (17 : ℝ) ^ (d - 3))))
    (hb_ge : Real.log (n : ℝ) / (16000 * ((d - 1 : ℕ) : ℝ)) ≤ (b : ℝ))
    (hs_le : (s : ℝ) ≤ c₁ * scaleR d n)
    (hN_ge : (n : ℝ) / (60 * (17 : ℝ) ^ (d - 3) * (s : ℝ) ^ (d - 3)) ≤ (N : ℝ)) :
    400 * (s : ℝ) ≤ ((b : ℝ) / (64 * (s : ℝ))) * (N : ℝ) := by
  let e : ℕ := d - 3
  let q : ℕ := d - 1
  let M : ℝ := (n : ℝ) * Real.log (n : ℝ)
  let Kd : ℝ := 61440000 * (q : ℝ) * (17 : ℝ) ^ e
  have hR_pow : (scaleR d n) ^ q = M := scaleR_pow_eq hd hlog_pos.le
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 (by omega)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 hs
  have hq_eq : e + 1 + 1 = q := by omega
  have hm1 : M / (Kd * (s : ℝ) ^ (e + 1)) ≤ ((b : ℝ) / (64 * (s : ℝ))) * (N : ℝ) := by
    calc M / (Kd * (s : ℝ) ^ (e + 1))
        = (Real.log (n : ℝ) / (16000 * (q : ℝ))) / (64 * (s : ℝ)) *
            ((n : ℝ) / (60 * (17 : ℝ) ^ e * (s : ℝ) ^ e)) := by
          dsimp only [M, Kd]
          rw [pow_succ]
          have h1 : (q : ℝ) ≠ 0 := hq_pos.ne'
          have h2 : (17 : ℝ) ^ e ≠ 0 := by positivity
          have h3 : (s : ℝ) ^ e ≠ 0 := by positivity
          have h4 : (s : ℝ) ≠ 0 := hs_pos.ne'
          field_simp [h1, h2, h3, h4]
          ring
      _ ≤ (b : ℝ) / (64 * (s : ℝ)) * (N : ℝ) :=
          mul_le_mul (div_le_div_of_nonneg_right hb_ge (by positivity)) hN_ge
            (by positivity) (by positivity)
  have hsq : (s : ℝ) ^ q ≤ c₁ ^ q * M := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg s) hs_le q
    rwa [mul_pow, hR_pow] at h
  have h400 : 400 * (s : ℝ) ≤ M / (Kd * (s : ℝ) ^ (e + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    have hpow_q : (s : ℝ) * (s : ℝ) ^ (e + 1) = (s : ℝ) ^ q := by
      rw [← pow_succ', hq_eq]
    calc 400 * (s : ℝ) * (Kd * (s : ℝ) ^ (e + 1))
        = 400 * Kd * ((s : ℝ) * (s : ℝ) ^ (e + 1)) := by ring
      _ = 400 * Kd * (s : ℝ) ^ q := by rw [hpow_q]
      _ ≤ 400 * Kd * (c₁ ^ q * M) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = M := by
          rw [hc₁_pow]
          dsimp only [Kd, q, e]
          have hd1 : ((d - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
          field_simp [hd1]
  exact h400.trans hm1

/-- Upper bound on expected surviving free count:
`(b / (64 * s)) * N ≤ tailCup d c₁ * scaleR d n`. -/
private theorem goldreichTal_expectedFree_le {b s N : ℕ} {c₁ : ℝ}
    (hd : 3 ≤ d) (hn : 1 ≤ n) (hs : 1 ≤ s) (hc₁ : 0 < c₁)
    (hlog_pos : 0 < Real.log (n : ℝ))
    (hb_le : (b : ℝ) ≤ Real.log (n : ℝ) / (8000 * ((d - 1 : ℕ) : ℝ)))
    (hs_ge : (c₁ / 2) * scaleR d n ≤ (s : ℝ))
    (hN_le : (N : ℝ) ≤ (n : ℝ) / (34 * (16 : ℝ) ^ (d - 3) * (s : ℝ) ^ (d - 3))) :
    ((b : ℝ) / (64 * (s : ℝ))) * (N : ℝ) ≤ tailCup d c₁ * scaleR d n := by
  let e : ℕ := d - 3
  let q : ℕ := d - 1
  let M : ℝ := (n : ℝ) * Real.log (n : ℝ)
  have hM_pos : 0 < M := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    positivity
  have hR_pow : (scaleR d n) ^ q = M := scaleR_pow_eq hd hlog_pos.le
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 (by omega)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 hs
  have hq_eq : e + 1 + 1 = q := by omega
  have hs_pow_ge : (c₁ / 2) ^ (e + 1) * (scaleR d n) ^ (e + 1) ≤ (s : ℝ) ^ (e + 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hs_ge (e + 1)
  have hM_div : M / (scaleR d n) ^ (e + 1) = scaleR d n := by
    have hR_eq : (scaleR d n) ^ (e + 1) * scaleR d n = M := by
      rw [← pow_succ, hq_eq, hR_pow]
    rw [div_eq_iff (by positivity)]
    exact ((mul_comm _ _).trans hR_eq).symm
  calc ((b : ℝ) / (64 * (s : ℝ))) * (N : ℝ)
      ≤ (Real.log (n : ℝ) / (8000 * (q : ℝ))) / (64 * (s : ℝ)) *
          ((n : ℝ) / (34 * (16 : ℝ) ^ e * (s : ℝ) ^ e)) :=
        mul_le_mul (div_le_div_of_nonneg_right hb_le (by positivity)) hN_le
          (Nat.cast_nonneg N) (by positivity)
    _ = M / (64 * 34 * 8000 * (q : ℝ) * (16 : ℝ) ^ e * (s : ℝ) ^ (e + 1)) := by
        dsimp only [M]
        rw [pow_succ]
        have h1 : (q : ℝ) ≠ 0 := hq_pos.ne'
        have h2 : (16 : ℝ) ^ e ≠ 0 := by positivity
        have h3 : (s : ℝ) ^ e ≠ 0 := by positivity
        have h4 : (s : ℝ) ≠ 0 := hs_pos.ne'
        field_simp [h1, h2, h3, h4]
    _ ≤ M / (64 * 34 * 8000 * (q : ℝ) * (16 : ℝ) ^ e *
          ((c₁ / 2) ^ (e + 1) * (scaleR d n) ^ (e + 1))) :=
        div_le_div_of_nonneg_left hM_pos.le (by positivity)
          (mul_le_mul_of_nonneg_left hs_pow_ge (by positivity))
    _ = tailCup d c₁ * (M / (scaleR d n) ^ (e + 1)) := by
        dsimp only [tailCup]
        ring
    _ = tailCup d c₁ * scaleR d n := by rw [hM_div]

end AsymptoticParams

/-! ### Main super-parity `AC⁰` circuit lower bounds -/

/-- **Stronger depth-`d` `AC⁰` lower bound (AND/OR-depth)** [LiZhong2026]: for every constant
depth `d ≥ 3`, there exists `c > 0` such that for all sufficiently large `n`, every unbounded fan-in
circuit of AND/OR-depth at most `d` (negations free) computing `goldreichTal n` has size at least
`2 ^ (c * (n * log n) ^ (1 / (d - 1)))`, beating Håstad's `2 ^ Ω(n ^ (1 / (d - 1)))` parity
barrier at every constant depth `d ≥ 3`. -/
theorem exists_two_rpow_le_size_goldreichTal_depthWith {d : ℕ} (hd : 3 ≤ d) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ∀ C : Circuit Unbounded.signature n 1,
          C.depthWith Unbounded.andOrCost ≤ d →
          C.Computes Unbounded.interpretation (single (goldreichTal n)) →
          (2 : ℝ) ^ (c * ((n : ℝ) * Real.log (n : ℝ)) ^ (((d - 1 : ℕ) : ℝ)⁻¹)) ≤ (C.size : ℝ) := by
  let e : ℕ := d - 3
  let q : ℕ := d - 1
  have hq2 : 2 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 (by omega)
  let Kd : ℝ := 61440000 * (q : ℝ) * (17 : ℝ) ^ e
  let c₁ : ℝ := (1 / (400 * Kd)) ^ ((q : ℝ)⁻¹)
  have hc₁ : 0 < c₁ := by positivity
  have hc₁_pow : c₁ ^ q = 1 / (400 * Kd) := Real.rpow_inv_natCast_pow (by positivity) (by omega)
  let Cup : ℝ := tailCup d c₁
  have hCup : 0 < Cup := by positivity
  have hCD : 0 < tailCD Cup := by positivity
  have hC_tr : 0 < tailCtr c₁ Cup := by positivity
  refine ⟨c₁ / 2, by positivity, ?_⟩
  -- Phase 1: gather the asymptotic growth thresholds on `n`.
  have hev_log_b : ∀ᶠ n : ℕ in Filter.atTop, 16000 * (q : ℝ) ≤ Real.log (n : ℝ) := by
    refine Filter.eventually_atTop.2 ⟨⌈Real.exp (16000 * (q : ℝ))⌉₊ + 1, fun n hn => ?_⟩
    have h1 : Real.exp (16000 * (q : ℝ)) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))
    exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) h1)
  filter_upwards [Filter.eventually_ge_atTop 10000, hev_log_b,
    eventually_mul_log_cube_le_rpow (C := 10000 * (17 : ℝ) ^ e * c₁ ^ (e + 1)) (β := (q : ℝ)⁻¹)
      (by positivity) (by positivity),
    eventually_mul_log_le_rpow (C := 20000 / c₁) (β := (q : ℝ)⁻¹) (by positivity) (by positivity),
    eventually_mul_log_cube_le_rpow (C := 32 * (9 * Cup) / tailCtr c₁ Cup)
      (β := (7 : ℝ) / (8 * (q : ℝ))) (by positivity) (by positivity),
    eventually_mul_log_le_rpow (C := 16000 / tailCtr c₁ Cup) (β := (2 : ℝ) / (q : ℝ))
      (by positivity) (by positivity),
    eventually_mul_log_le_rpow (C := 8 * tailCD Cup / (45 * c₁)) (β := (q : ℝ)⁻¹)
      (by positivity) (by positivity)]
    with n hn10k hlog_b hsw hlog_n hbadz ht_r hr_D0
  intro C hC_depth hC_comp
  -- Phase 2: instantiate `b = Θ(log n)` and `s = Θ((n * log n) ^ (1 / (d - 1)))`.
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by cast_linarith
  have hR_ge_n : (n : ℝ) ^ ((q : ℝ)⁻¹) ≤ scaleR d n := rpow_inv_le_scaleR (by omega) hlog_ge1
  have hc1R_log : 20000 * Real.log (n : ℝ) ≤ c₁ * scaleR d n := by
    have h1 := mul_le_mul_of_nonneg_left (hlog_n.trans hR_ge_n) hc₁.le
    have h2 : c₁ * (20000 / c₁ * Real.log (n : ℝ)) = 20000 * Real.log (n : ℝ) := by
      field_simp [hc₁.ne']
    linarith only [h1, h2]
  have hc1R_20k : 20000 ≤ c₁ * scaleR d n := by linarith only [hc1R_log, hlog_ge1]
  let b : ℕ := ⌊Real.log (n : ℝ) / (8000 * (q : ℝ))⌋₊
  have hb_le : (b : ℝ) ≤ Real.log (n : ℝ) / (8000 * (q : ℝ)) := Nat.floor_le (by positivity)
  have hb_ge : Real.log (n : ℝ) / (16000 * (q : ℝ)) ≤ (b : ℝ) := by
    have h1 := Nat.lt_floor_add_one (Real.log (n : ℝ) / (8000 * (q : ℝ)))
    have h2 : (1 : ℝ) ≤ Real.log (n : ℝ) / (16000 * (q : ℝ)) :=
      (one_le_div (by positivity)).2 hlog_b
    have h3 : Real.log (n : ℝ) / (8000 * (q : ℝ)) =
        2 * (Real.log (n : ℝ) / (16000 * (q : ℝ))) := by ring
    linarith only [h1, h2, h3]
  have hb1 : 1 ≤ b := by
    refine Nat.le_floor ?_
    rw [Nat.cast_one, one_le_div (by positivity)]
    cast_linarith
  let s : ℕ := ⌊c₁ * scaleR d n⌋₊
  have hs_le : (s : ℝ) ≤ c₁ * scaleR d n := Nat.floor_le (by positivity)
  have hs_ge : (c₁ / 2) * scaleR d n ≤ (s : ℝ) := by
    have h1 := Nat.lt_floor_add_one (c₁ * scaleR d n)
    linarith only [h1, hc1R_20k]
  have hs_ge_100 : 100 ≤ s := Nat.le_floor (by cast_linarith)
  have hlog_le_c1R : Real.log (n : ℝ) ≤ (c₁ / 4000) * scaleR d n := by
    linarith only [hc1R_log, hlog_ge1]
  have hbs : b ≤ s := by
    have hb_le_log : (b : ℝ) ≤ Real.log (n : ℝ) :=
      hb_le.trans ((div_le_iff₀ (by positivity)).2 (by cast_nlinarith))
    have hposR : 0 ≤ c₁ * scaleR d n := by positivity
    exact_mod_cast (show (b : ℝ) ≤ (s : ℝ) by linarith only [hb_le_log, hlog_le_c1R, hs_ge, hposR])
  -- Phase 3: verify all `LowerBoundParams` inequalities and apply the finite parametric bound.
  have hsw_real := goldreichTal_switching_prod_le hd (by omega) hc₁ hlog_ge1 hs_le hsw
  have hN_cond := goldreichTal_stage1_cond hn10k (by omega) hsw_real
  have hN_ge := goldreichTal_stage1FreeCount_ge hn10k (by omega) hsw_real
  have hN_le := goldreichTal_stage1FreeCount_le (n := n) (d := d) (s := s) (by omega)
  have hm_ge_400s := goldreichTal_expectedFree_ge hd (by omega)
    (by linarith only [hlog_ge1]) hc₁_pow hb_ge hs_le hN_ge
  have hm_le_Cup := goldreichTal_expectedFree_le hd (by omega) (by omega) hc₁
    (by linarith only [hlog_ge1]) hb_le hs_ge hN_le
  obtain ⟨D₀, t, hparams⟩ := goldreichTal_tail_bounds hd hn10k hc₁ hCup
    hlog_b hbadz ht_r hr_D0 hb1 hb_le hbs hs_ge_100 hs_ge hlog_le_c1R hN_cond hm_ge_400s hm_le_Cup
  have hsize : 2 ^ s < 4 * C.size :=
    size_ge_of_computes_goldreichTal_params hparams hC_depth hC_comp
  -- Phase 4: translate `2 ^ s < 4 * C.size` into `2 ^ ((c₁ / 2) * R) ≤ C.size`.
  have hcR_le : (c₁ / 2) * scaleR d n ≤ ((s - 2 : ℕ) : ℝ) := by
    have h1 := Nat.lt_floor_add_one (c₁ * scaleR d n)
    rw [Nat.cast_sub (by omega : 2 ≤ s)]
    cast_linarith
  have hpow_size : 2 ^ (s - 2) ≤ C.size := by
    have h1 : 4 * 2 ^ (s - 2) = 2 ^ s := by
      have : s = (s - 2) + 2 := by omega
      conv_rhs => rw [this, pow_add]
      ring
    omega
  calc (2 : ℝ) ^ ((c₁ / 2) * scaleR d n)
      ≤ (2 : ℝ) ^ ((s - 2 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hcR_le
    _ = ((2 ^ (s - 2) : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        norm_cast
    _ ≤ (C.size : ℝ) := by exact_mod_cast hpow_size

/-- **Stronger depth-`d` `AC⁰` lower bound (depth counting negations)** [LiZhong2026]: for every
`d ≥ 3`, there exists `c > 0` such that eventually every unbounded fan-in circuit of depth at most
`d` computing `goldreichTal n` has size at least `2 ^ (c * (n * log n) ^ (1 / (d - 1)))`. -/
theorem exists_two_rpow_le_size_goldreichTal_depth {d : ℕ} (hd : 3 ≤ d) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ∀ C : Circuit Unbounded.signature n 1,
          C.depth ≤ d →
          C.Computes Unbounded.interpretation (single (goldreichTal n)) →
          (2 : ℝ) ^ (c * ((n : ℝ) * Real.log (n : ℝ)) ^ (((d - 1 : ℕ) : ℝ)⁻¹)) ≤ (C.size : ℝ) := by
  obtain ⟨c, hc, hev⟩ := exists_two_rpow_le_size_goldreichTal_depthWith hd
  refine ⟨c, hc, ?_⟩
  filter_upwards [hev] with n hn C hCd hCc
  exact hn C ((C.depthWith_le_depth Unbounded.andOrCost_le_one).trans hCd) hCc

/-- **Goldreich–Tal trilinear language is not in AC⁰.** -/
theorem goldreichTal_notMem_AC0 : Language.ofSlices goldreichTal ∉ AC0 := by
  intro hmem
  obtain ⟨d, size, hsize, hC⟩ := ConstDepth.mem_iff.1 hmem
  let d' : ℕ := max d 3
  obtain ⟨c, hc, hev⟩ :=
    exists_two_rpow_le_size_goldreichTal_depth (d := d') (le_max_right d 3)
  let K : ℕ := ⌈1 / c⌉₊ + 1
  have hKc : 1 ≤ c * (K : ℝ) := by
    have h1 : 1 / c ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ ⌈1 / c⌉₊)
    exact (div_le_iff₀ hc).1 h1 |>.trans_eq (mul_comm _ _)
  have hpoly : PolynomiallyBounded fun s : ℕ => size ((K * s) ^ (d' - 1)) :=
    hsize.comp (by fun_prop)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hev
  obtain ⟨s, hlt, hs⟩ := (hpoly.eventually_lt_two_pow.and
    (Filter.eventually_ge_atTop (max N₀ 4))).exists
  let n : ℕ := (K * s) ^ (d' - 1)
  have hK1 : 1 ≤ K := by omega
  have hge_s : s ≤ n := by
    calc s = 1 * s := (one_mul s).symm
      _ ≤ K * s := Nat.mul_le_mul_right s hK1
      _ ≤ (K * s) ^ (d' - 1) := Nat.le_self_pow (by omega) _
  have hn_ge_N₀ : N₀ ≤ n := (le_max_left N₀ 4).trans (hs.trans hge_s)
  have hn_ge_4 : 4 ≤ n := (le_max_right N₀ 4).trans (hs.trans hge_s)
  obtain ⟨C, hCc, hCd, hCs⟩ := hC n
  rw [Language.slice_ofSlices] at hCc
  have hlb := hN₀ n hn_ge_N₀ C (hCd.trans (le_max_left d 3)) hCc
  have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_ge_four hn_ge_4
  have hexp : (s : ℝ) ≤ c * ((n : ℝ) * Real.log (n : ℝ)) ^ (((d' - 1 : ℕ) : ℝ)⁻¹) := by
    have hd'_ne : ((d' - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hbase : (n : ℝ) ^ (((d' - 1 : ℕ) : ℝ)⁻¹) = (K : ℝ) * (s : ℝ) := by
      dsimp only [n]
      rw [Nat.cast_pow, Nat.cast_mul, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hd'_ne, Real.rpow_one]
    have hmono : (n : ℝ) ^ (((d' - 1 : ℕ) : ℝ)⁻¹) ≤ scaleR d' n :=
      rpow_inv_le_scaleR (by omega) hlog1
    calc (s : ℝ) = 1 * (s : ℝ) := (one_mul _).symm
      _ ≤ (c * (K : ℝ)) * (s : ℝ) := mul_le_mul_of_nonneg_right hKc (Nat.cast_nonneg s)
      _ = c * ((n : ℝ) ^ (((d' - 1 : ℕ) : ℝ)⁻¹)) := by
          rw [hbase]
          ring
      _ ≤ c * scaleR d' n := mul_le_mul_of_nonneg_left hmono hc.le
  have h2s_le : (2 : ℝ) ^ s ≤ (C.size : ℝ) := by
    calc (2 : ℝ) ^ s = (2 : ℝ) ^ (s : ℝ) := (Real.rpow_natCast 2 s).symm
      _ ≤ (2 : ℝ) ^ (c * ((n : ℝ) * Real.log (n : ℝ)) ^ (((d' - 1 : ℕ) : ℝ)⁻¹)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hexp
      _ ≤ (C.size : ℝ) := hlb
  have h2s_nat : 2 ^ s ≤ C.size := by exact_mod_cast h2s_le
  dsimp only [n] at hCs
  omega

end Cslib.Circuits.Boolean.AC0ShortPointList
