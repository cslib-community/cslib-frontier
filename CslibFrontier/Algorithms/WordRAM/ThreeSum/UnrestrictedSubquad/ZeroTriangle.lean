/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.ExactTriangle.Defs
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.BaseCaseBSearch
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.CoordSort
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.Preliminaries
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.Primitives
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.SlabLoop
public import CslibFrontier.Computability.WordRAM.Signed.Encoding
public import CslibFrontier.Computability.WordRAM.Structured
public import CslibFrontier.Computability.WordRAM.Time
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import CslibFrontier.Computability.WordRAM.Compile
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Deterministic Subcubic Unrestricted Zero-Weight Triangle on the Word RAM

This module assembles the complete deterministic, width-oblivious Word-RAM program
`chanDomZeroTriangleProgram` for unrestricted `W`-bit signed Zero-Weight Triangle, proves its
non-asymptotic decision and time bound, and establishes the asymptotic
`O(t^3 (log log t)^2 / log t)` and `o(t^3)` bounds.

## Main definitions

* `chanDomZeroTriangleSub`: reusable 44-register Zero-Weight Triangle engine taking matrix base
  pointers and magnitude bound `M` in registers (also invoked by the Convolution-3SUM reduction).
* `chanDomZeroTriangleSteps`: exact non-asymptotic step bound on a `t × t` instance.
* `chanDomZeroTriangleProgram`: compiled flat `Program .standard 44` for unrestricted Zero-Weight
  Triangle.

## Main results

* `not_readsWidth_chanDomZeroTriangleProgram`, `isRandFree_chanDomZeroTriangleProgram`:
  width-independence and determinism of `chanDomZeroTriangleProgram`.
* `exec_chanDomZeroTriangleSub`: correctness and step bound for the reusable matrix engine.
* `chanDomZeroTriangleProgram_decidesInTime`: non-asymptotic `DecidesInTime` certificate.
* `chanDomZeroTriangleSteps_le_div_log`: asymptotic `O(t^3 (log log t)^2 / log t)` upper bound.
* `tendsto_chanDomZeroTriangleSteps_div_cube_zero`: subcubic limit `o(t^3)`.
* `uniformDecidableInO_chanDomZeroTriangle`: uniform subcubic `UniformDecidableInO` theorem.

## Implementation notes

The real-analytic logarithmic helpers (`half_le_log_two`, `log_add_four_pos`,
`one_le_log_log_add_four`, `tendsto_div_pow_zero_of_le_div_log`, `steps_add_one_le_ceil_mul`) live
here rather than in `Preliminaries.lean` so lower Word-RAM layers do not depend on
`Mathlib.Analysis.*`, and are reused directly by `Conv3Sum.lean`.

## References

* [T. M. Chan, *All-Pairs Shortest Paths with Real Weights in O(n³ / log n) Time*][Chan2008]
-/

public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad

open Cslib.WordRAM
open ChanDomReg

/-! ## Real-Analytic Logarithmic and Asymptotic Bounds -/

/-- Elementary lower bound `1 / 2 ≤ log 2`. -/
private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    have he : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1

/-- For `n ≥ 16`, `0 < log (n + 4)`. -/
theorem log_add_four_pos {n : ℕ} (hn : 16 ≤ n) : 0 < Real.log (n + 4 : ℝ) := by
  have hn4_ge : (20 : ℝ) ≤ (n + 4 : ℝ) := by cast_linarith
  exact Real.log_pos (by linarith)

/-- For `n ≥ 16`, `2 ≤ log (n + 4)`. -/
private theorem two_le_log_add_four {n : ℕ} (hn : 16 ≤ n) : 2 ≤ Real.log (n + 4 : ℝ) := by
  have hn4_ge : (20 : ℝ) ≤ (n + 4 : ℝ) := by cast_linarith
  have h2 : Real.exp 2 ≤ 20 := by
    have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc Real.exp 2 = Real.exp (1 + 1) := by norm_num
      _ = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
      _ ≤ 3 * 3 := by nlinarith [Real.exp_pos 1]
      _ ≤ 20 := by norm_num
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) (h2.trans hn4_ge)

/-- For `n ≥ 16`, `1 ≤ log (log (n + 4) + 2)`. -/
theorem one_le_log_log_add_four {n : ℕ} (hn : 16 ≤ n) :
    1 ≤ Real.log (Real.log (n + 4 : ℝ) + 2) := by
  have hlog_ge2 := two_le_log_add_four hn
  have h1 : Real.exp 1 ≤ Real.log (n + 4 : ℝ) + 2 := by linarith [Real.exp_one_lt_d9]
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1

private theorem nat_log_two_le_two_mul_real_log {m : ℕ} (hm : 0 < m) :
    (Nat.log 2 m : ℝ) ≤ 2 * Real.log (m : ℝ) := by
  have hlog2 := half_le_log_two
  have hpow : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h1 := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at h1
  nlinarith

private theorem real_log_add_four_le_nat_log {m a : ℕ} (hm : 16 ≤ m) (ha : a ≤ 2) :
    Real.log (m + 4 : ℝ) ≤ ((Nat.log 2 (m + a) + 2 : ℕ) : ℝ) := by
  have hlt : m + a < 2 ^ (Nat.log 2 (m + a) + 1) :=
    Nat.lt_pow_succ_log_self Nat.one_lt_two (m + a)
  have hpow : m + 4 ≤ 2 ^ (Nat.log 2 (m + a) + 2) := by
    have : 2 ^ (Nat.log 2 (m + a) + 2) = 2 * 2 ^ (Nat.log 2 (m + a) + 1) := by
      rw [pow_succ, Nat.mul_comm]
    omega
  have h1 : Real.log (m + 4 : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 (m + a) + 2)) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hpow)
  rw [Real.log_pow] at h1
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  nlinarith

private theorem nat_log_two_le_four_ll {n k : ℕ} (hn : 16 ≤ n) (hk0 : 0 < k)
    (hk : k ≤ Nat.log 2 (n + 2) + 2) :
    (Nat.log 2 k : ℝ) ≤ 4 * Real.log (Real.log (n + 4 : ℝ) + 2) := by
  have hlog_pos := log_add_four_pos hn
  have hll_ge1 := one_le_log_log_add_four hn
  have h1 : (Nat.log 2 k : ℝ) ≤ 2 * Real.log (k : ℝ) := nat_log_two_le_two_mul_real_log hk0
  have hb_le : (Nat.log 2 (n + 2) : ℝ) ≤ 2 * Real.log (n + 4 : ℝ) := by
    have hlog := nat_log_two_le_two_mul_real_log (m := n + 2) (by omega)
    have hmono : Real.log ((n + 2 : ℕ) : ℝ) ≤ Real.log (n + 4 : ℝ) :=
      Real.log_le_log (by positivity) (by cast_linarith)
    linarith
  have hk_le : (k : ℝ) ≤ 2 * (Real.log (n + 4 : ℝ) + 2) := by cast_linarith
  have h2 : Real.log (k : ℝ) ≤ Real.log (2 * (Real.log (n + 4 : ℝ) + 2)) :=
    Real.log_le_log (by positivity) hk_le
  rw [Real.log_mul (by norm_num) (by positivity)] at h2
  linarith [Real.log_two_lt_d9]

private theorem chanSlabSize_asymptotics :
    ∃ C : ℝ, 0 < C ∧ ∀ t ≥ 16,
      (((t + chanSlabSize t - 1) / chanSlabSize t : ℕ) : ℝ) *
        ((Nat.log 2 (chanSlabSize t) + 2 : ℕ) : ℝ) ≤
        C * ((t : ℝ) * (Real.log (Real.log (t + 4) + 2)) ^ 2 / Real.log (t + 4)) := by
  refine ⟨1000, by norm_num, fun t ht => ?_⟩
  set d := chanSlabSize t
  set b := Nat.log 2 (t + 2)
  set ll := Nat.log 2 (b + 2)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hlog_t4_pos := log_add_four_pos ht
  have hll_log_ge := one_le_log_log_add_four ht
  have hb4 : 4 ≤ b := Nat.le_log_of_pow_le Nat.one_lt_two (by omega : 2 ^ 4 ≤ t + 2)
  have hll2 : 2 ≤ ll := Nat.le_log_of_pow_le Nat.one_lt_two (by omega : 2 ^ 2 ≤ b + 2)
  have hd_pos : 1 ≤ d := chanSlabSize_pos t
  have hll_le : (ll : ℝ) ≤ 4 * Real.log (Real.log (t + 4 : ℝ) + 2) :=
    nat_log_two_le_four_ll ht (by omega) le_rfl
  have hlog_le_dll : Real.log (t + 4 : ℝ) ≤ 12 * (d : ℝ) * (ll : ℝ) := by
    have hdiv : b ≤ (b / (3 * ll) + 1) * (3 * ll) := by
      have h1 := Nat.div_add_mod b (3 * ll)
      have h2 := Nat.mod_lt b (by omega : 0 < 3 * ll)
      nlinarith
    have hd_ge : b / (3 * ll) ≤ d := le_max_right 1 _
    have hbd : b + 2 ≤ 12 * d * ll := by nlinarith
    exact (real_log_add_four_le_nat_log ht (by decide : 2 ≤ 2)).trans (by exact_mod_cast hbd)
  have hlogd_le : ((Nat.log 2 d + 2 : ℕ) : ℝ) ≤ 6 * Real.log (Real.log (t + 4 : ℝ) + 2) := by
    have hd_le_b2 : d ≤ b + 2 := by
      have : b / (3 * ll) ≤ b := Nat.div_le_self b (3 * ll)
      have : d = max 1 (b / (3 * ll)) := rfl
      omega
    have hlogd : Nat.log 2 d ≤ ll := Nat.log_mono_right hd_le_b2
    cast_linarith
  have hceil_le : (((t + d - 1) / d : ℕ) : ℝ) ≤ 2 * (t : ℝ) / (d : ℝ) := by
    have hd_le_t : d ≤ t := by
      have h2b : b < 2 ^ b := Nat.lt_two_pow_self
      have h2b_le : 2 ^ b ≤ t + 2 := Nat.pow_log_le_self 2 (by omega : t + 2 ≠ 0)
      have : b / (3 * ll) ≤ b / 2 := Nat.div_le_div_left (by omega : 2 ≤ 3 * ll) (by omega)
      have : d = max 1 (b / (3 * ll)) := rfl
      omega
    have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    rw [le_div_iff₀ hd_r]
    have h1 : (t + d - 1) / d * d ≤ t + d - 1 := Nat.div_mul_le_self (t + d - 1) d
    exact_mod_cast (by omega : (t + d - 1) / d * d ≤ 2 * t)
  have hd_r_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hinv_d : 1 / (d : ℝ) ≤
      48 * Real.log (Real.log (t + 4 : ℝ) + 2) / Real.log (t + 4 : ℝ) := by
    rw [div_le_div_iff₀ hd_r_pos hlog_t4_pos]
    nlinarith
  calc (((t + d - 1) / d : ℕ) : ℝ) * ((Nat.log 2 d + 2 : ℕ) : ℝ)
      ≤ (2 * (t : ℝ) / (d : ℝ)) * (6 * Real.log (Real.log (t + 4 : ℝ) + 2)) := by gcongr
    _ = 12 * (t : ℝ) * Real.log (Real.log (t + 4 : ℝ) + 2) * (1 / (d : ℝ)) := by ring
    _ ≤ 12 * (t : ℝ) * Real.log (Real.log (t + 4 : ℝ) + 2) *
          (48 * Real.log (Real.log (t + 4 : ℝ) + 2) / Real.log (t + 4 : ℝ)) := by gcongr
    _ = 576 * ((t : ℝ) * (Real.log (Real.log (t + 4 : ℝ) + 2)) ^ 2 / Real.log (t + 4 : ℝ)) := by
          ring
    _ ≤ 1000 * ((t : ℝ) * (Real.log (Real.log (t + 4 : ℝ) + 2)) ^ 2 / Real.log (t + 4 : ℝ)) := by
          gcongr
          norm_num

/-- Any step function bounded by `C * n^k * (log (log (n + 4) + 2))^2 / log (n + 4)` satisfies
`f n / n^k → 0`. -/
theorem tendsto_div_pow_zero_of_le_div_log {f : ℕ → ℕ} {C : ℝ} {k n₀ : ℕ} (hn₀ : 16 ≤ n₀)
    (hbound : ∀ n ≥ n₀,
      (f n : ℝ) ≤ C * (n : ℝ) ^ k * (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 /
        Real.log ((n : ℝ) + 4)) :
    Filter.Tendsto (fun n : ℕ => (f n : ℝ) / (n : ℝ) ^ k) Filter.atTop (nhds 0) := by
  have hupper : Filter.Tendsto (fun n : ℕ =>
      C * ((Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 / Real.log ((n : ℝ) + 4)))
      Filter.atTop (nhds 0) := by
    have hlog_atTop : Filter.Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 4))
        Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp (Filter.tendsto_atTop_add_const_right _ 4
        tendsto_natCast_atTop_atTop)
    have hbase : Filter.Tendsto (fun x : ℝ => (Real.log (x + 2)) ^ 2 / x)
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun y : ℝ => Real.log y / y ^ (1 / 2 : ℝ)) Filter.atTop (nhds 0) :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
      have h2 : Filter.Tendsto (fun y : ℝ => (Real.log y / y ^ (1 / 2 : ℝ)) ^ 2)
          Filter.atTop (nhds 0) := by simpa using h1.pow 2
      have h3 : Filter.Tendsto (fun x : ℝ => (Real.log (x + 2) / (x + 2) ^ (1 / 2 : ℝ)) ^ 2)
          Filter.atTop (nhds 0) :=
        h2.comp (Filter.tendsto_atTop_add_const_right _ 2 Filter.tendsto_id)
      have h4 : Filter.Tendsto (fun x : ℝ => (x + 2) / x) Filter.atTop (nhds 1) := by
        have hsum : Filter.Tendsto (fun x : ℝ => (1 : ℝ) + 2 / x) Filter.atTop (nhds (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Filter.tendsto_id)
        rw [add_zero] at hsum
        refine hsum.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
        field_simp
      have hprod := h3.mul h4
      rw [zero_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      rw [div_pow, ← Real.rpow_natCast ((x + 2) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by linarith)]
      norm_num
      field_simp
    simpa [mul_zero] using (hbase.comp hlog_atTop).const_mul C
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ hupper
  filter_upwards [Filter.eventually_ge_atTop n₀] with n hn
  have hnk : (0 : ℝ) < (n : ℝ) ^ k := by
    have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hn₀.trans hn)
    positivity
  rw [div_le_iff₀ hnk]
  have h1 := hbound n hn
  have heq : C * ((Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 / Real.log ((n : ℝ) + 4)) *
      (n : ℝ) ^ k =
      C * (n : ℝ) ^ k * (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 / Real.log ((n : ℝ) + 4) := by
    ring
  linarith

/-- Converts a real-valued `O(n^k (log log n)^2 / log n)` bound into the natural-number ceiling
bound needed by `UniformDecidableInO`. -/
theorem steps_add_one_le_ceil_mul {f : ℕ → ℕ} {C : ℝ} {n k : ℕ}
    (hC : 0 < C) (hn : 16 ≤ n) (hk : 2 ≤ k)
    (h1 : (f n : ℝ) ≤ C * (n : ℝ) ^ k * (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 /
      Real.log ((n : ℝ) + 4)) :
    f n + 1 ≤ ⌈C + 1⌉₊ *
      ⌈(n : ℝ) ^ k * (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 / Real.log ((n : ℝ) + 4)⌉₊ := by
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  have hnr : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_pos := log_add_four_pos hn
  have hll_ge := one_le_log_log_add_four hn
  have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ k * (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 /
      Real.log ((n : ℝ) + 4) := by
    rw [le_div_iff₀ hlog_pos, one_mul]
    have hlog_le : Real.log ((n : ℝ) + 4) ≤ ((n : ℝ) + 4) - 1 :=
      Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (n : ℝ) + 4)
    have hll_sq : (1 : ℝ) ≤ (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 := by nlinarith
    have hpow : (n : ℝ) + 4 ≤ (n : ℝ) ^ k :=
      (by nlinarith : (n : ℝ) + 4 ≤ (n : ℝ) ^ 2).trans
        (pow_le_pow_right₀ (by linarith) hk)
    have hmul : (n : ℝ) ^ k * 1 ≤ (n : ℝ) ^ k * (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 :=
      mul_le_mul_of_nonneg_left hll_sq (by positivity)
    linarith
  calc (f n : ℝ) + 1
      ≤ (C + 1) * ((n : ℝ) ^ k * (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 /
          Real.log ((n : ℝ) + 4)) := by
        have : C * (n : ℝ) ^ k * (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 /
            Real.log ((n : ℝ) + 4) = C * ((n : ℝ) ^ k *
            (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 / Real.log ((n : ℝ) + 4)) := by ring
        linarith
    _ ≤ (⌈C + 1⌉₊ : ℝ) * (⌈(n : ℝ) ^ k * (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 /
          Real.log ((n : ℝ) + 4)⌉₊ : ℝ) :=
        mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by linarith) (by positivity)

/-! ## Zero-Weight Triangle Subroutine and Top-Level Program -/

/-- Reusable 44-register Zero-Weight Triangle engine taking matrix pointers (`zBaseAB`, `zBaseBC`,
`zBaseAC`), size `zT`, magnitude bound `zM`, workspace pointer `zWork`, and initial answer flag
`zAns = 0`. -/
def chanDomZeroTriangleSub : Code .standard 44 := ram[
  zZero ← #0; zOne ← #1; zTwo ← #2;
  zTwoM ← zM + zM; zThreeM ← zTwoM + zM;
  ⟪computeChanSlabSizeCode⟫;
  zB0 ← #0;
  while zB0 < zT do [ ⟪chanDomSlabStepCode⟫ ] ]

/-- Exact non-asymptotic step bound for `chanDomZeroTriangleProgram` on a `t × t` instance. -/
@[expose] def chanDomZeroTriangleSteps (t : ℕ) : ℕ :=
  (t / chanSlabSize t + 1) *
    (t * t * (40 * (Nat.log 2 (chanSlabSize t) + 1) + 1600) + 600 * t + 600) + 50 * t * t + 300

private def chanDomZeroTriangleCode : Code .standard 44 := ram[
  zS0 ← #1; zT ← *zS0;
  zS1 ← zT * zT;
  zBaseAB ← #2; zBaseBC ← zBaseAB + zS1; zBaseAC ← zBaseBC + zS1; zWork ← zBaseAC + zS1;
  zS2 ← zS1 + zS1; zS2 ← zS2 + zS1;
  zOne ← #1; zTwo ← #2;
  ⟪scanMaxMagCode zBaseAB zS2 zS3 zM zS4 zTwo zOne⟫;
  zAns ← #0;
  ⟪chanDomZeroTriangleSub⟫ ]

/-- Compiled flat `Program .standard 44` for unrestricted-weight Zero-Weight Triangle. -/
def chanDomZeroTriangleProgram : Program .standard 44 :=
  chanDomZeroTriangleCode.program zAns

/-- `chanDomZeroTriangleSub` never reads the physical word width `W`. -/
theorem not_readsWidth_chanDomZeroTriangleSub : ¬chanDomZeroTriangleSub.ReadsWidth := by
  simp only [chanDomZeroTriangleSub, Code.ReadsWidth, not_readsWidth_computeChanSlabSizeCode,
    not_readsWidth_chanDomSlabStepCode, false_or]
  decide

/-- `chanDomZeroTriangleSub` is completely deterministic (randomness-free). -/
theorem isRandFree_chanDomZeroTriangleSub : chanDomZeroTriangleSub.IsRandFree := by
  simp only [chanDomZeroTriangleSub, Code.IsRandFree, isRandFree_computeChanSlabSizeCode,
    isRandFree_chanDomSlabStepCode, and_true]

/-- `chanDomZeroTriangleProgram` never reads the physical word width `W`. -/
theorem not_readsWidth_chanDomZeroTriangleProgram : ¬chanDomZeroTriangleProgram.ReadsWidth :=
  Code.not_readsWidth_program (by
    simp only [chanDomZeroTriangleCode, Code.ReadsWidth, not_readsWidth_scanMaxMagCode,
      not_readsWidth_chanDomZeroTriangleSub, false_or, or_false]
    decide) zAns

/-- `chanDomZeroTriangleProgram` is completely deterministic (randomness-free). -/
theorem isRandFree_chanDomZeroTriangleProgram : chanDomZeroTriangleProgram.IsRandFree :=
  Code.isRandFree_program.mpr (by
    simp only [chanDomZeroTriangleCode, Code.IsRandFree, isRandFree_scanMaxMagCode,
      isRandFree_chanDomZeroTriangleSub, and_true])

/-! ## Verification of `chanDomZeroTriangleSub` and `chanDomZeroTriangleCode` -/

private structure SlabLoopInv (I : ZeroTriangleInstance) (bAB bBC bAC M work d : ℕ)
    (xmem : ℕ → ℕ) (b0 : ℕ) (s : Data 44) : Prop where
  leT : b0 ≤ I.t
  mod : Modifies (chanSlabFootprint work d I.t) xmem s.mem
  regs : ChanSlabRegs I.t bAB bBC bAC M work d s
  rB0 : s.regs zB0 = b0
  ansLe : s.regs zAns ≤ 1
  ansIff : s.regs zAns = 1 ↔
    ∃ a b c : Fin I.t, b.val < b0 ∧ I.wAB a b + I.wBC b c + I.wAC a c = 0

/-- Executing `chanDomZeroTriangleSub` decides `ExactTriangle.HasZeroTriangle` on the matrices at
`bAB`, `bBC`, `bAC` while modifying only `chanSlabFootprint work (chanSlabSize I.t) I.t`. -/
theorem exec_chanDomZeroTriangleSub {w bAB bBC bAC M work : ℕ} {I : ZeroTriangleInstance}
    (x : Data 44) (hmat : MatrixMem I bAB bBC bAC M x.mem)
    (hT : x.regs zT = I.t) (hAB : x.regs zBaseAB = bAB) (hBC : x.regs zBaseBC = bBC)
    (hAC : x.regs zBaseAC = bAC) (hM : x.regs zM = M) (hwork : x.regs zWork = work)
    (hans : x.regs zAns = 0)
    (hdisj : MatrixBasesBefore I.t bAB bBC bAC work)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (chanStackBase work (chanSlabSize I.t) I.t +
      3 * chanSlabSize I.t * I.t + I.t * I.t + 2 * I.t + 12)) :
    ∃ y, ExecWithin w chanDomZeroTriangleSub x y
        ((I.t / chanSlabSize I.t + 1) * chanSlabStepBound I.t (chanSlabSize I.t) +
          12 * I.t + 120) ∧
      Modifies (chanSlabFootprint work (chanSlabSize I.t) I.t) x.mem y.mem ∧
      y.regs zAns ≤ 1 ∧
      (y.regs zAns = 1 ↔ ExactTriangle.HasZeroTriangle I.wAB I.wBC I.wAC) := by
  set d := chanSlabSize I.t
  set Fsub := chanSlabFootprint work d I.t
  set Tslab := chanSlabStepBound I.t d
  have hd_pos : 1 ≤ d := chanSlabSize_pos I.t
  have hmat_of_mod : ∀ {m : ℕ → ℕ}, Modifies Fsub x.mem m → MatrixMem I bAB bBC bAC M m :=
    fun hm => hmat.of_modifies_ge hm hdisj
  let Pslab := SlabLoopInv I bAB bBC bAC M work d x.mem
  refine WP.exists_execWithin ?_
  unfold chanDomZeroTriangleSub
  -- Phase 1: initialize constants `0, 1, 2, 2*M, 3*M` and compute `d = chanSlabSize t`.
  wram_exec (disch := first | assumption | fits | omega) [hM]
  refine WP.of_spec (exec_computeChanSlabSizeCode (t := I.t) _ (by wram_simp [hT]) (by wram_simp)
    (by wram_simp) (by
      dsimp only [chanStackBase] at hfit_addr
      fits)) ?_
  rintro u ⟨hud, hum, hup⟩
  have h2M_eq : M + M = 2 * M := by omega
  have h3M_eq : 2 * M + M = 3 * M := by omega
  have hu_r (i : Fin 44) (hi : i.val < 12) : (u.set zB0 0).regs i =
      (((((x.set zZero 0).set zOne 1).set zTwo 2).set zTwoM (2 * M)).set zThreeM (3 * M)).regs
        i := by
    have hneB : i ≠ zB0 := fun e => by
      have := congrArg Fin.val e
      dsimp only [zB0] at this
      omega
    have hneD : i ≠ zD := fun e => by
      have := congrArg Fin.val e
      dsimp only [zD] at this
      omega
    have h1 := hup i (by omega) hneD
    rw [Data.set_regs, Function.update_of_ne hneB]
    rwa [h2M_eq, h3M_eq] at h1
  have hu_x (i : Fin 44) (hi : i.val < 7) : (u.set zB0 0).regs i = x.regs i := by
    rw [hu_r i (by omega)]
    update_simp [zThreeM, zTwoM, zTwo, zOne, zZero]
  -- Phase 2: iterate over middle-vertex slabs `[b0, b0 + min d (t - b0))`.
  wram_exec
  have hu_ans : (u.set zB0 0).regs zAns = 0 := (hu_x zAns (by decide)).trans hans
  have hinit_slab : Pslab 0 (u.set zB0 0) :=
    ⟨Nat.zero_le I.t, by
        rw [Data.set_mem, hum]
        exact Modifies.refl _ _,
      ⟨(hu_x zT (by decide)).trans hT, (hu_x zBaseAB (by decide)).trans hAB,
       (hu_x zBaseBC (by decide)).trans hBC, (hu_x zBaseAC (by decide)).trans hAC,
       (hu_x zM (by decide)).trans hM, (hu_x zWork (by decide)).trans hwork,
       by rw [Data.set_regs, Function.update_of_ne (by decide), hud],
       (hu_r zZero (by decide)).trans (by wram_simp),
       (hu_r zOne (by decide)).trans (by wram_simp),
       (hu_r zTwo (by decide)).trans (by wram_simp),
       (hu_r zTwoM (by decide)).trans (by wram_simp),
       (hu_r zThreeM (by decide)).trans (by wram_simp)⟩,
      by simp, hu_ans ▸ Nat.zero_le 1, by simp [hu_ans]⟩
  refine WP.of_spec (loop_pot_state_spec Pslab
    (fun b0 => ((I.t - b0 + d - 1) / d) * (Tslab + 2))
    (fun b0 s hs hlt_b0 => by
      simp only [Cond.holds_lt, hs.rB0, hs.regs.rT] at hlt_b0
      set ds := min d (I.t - b0)
      obtain ⟨y, hy_ex, hy_mod, hy_reg, hyB0, hyans, hyiff⟩ :=
        exec_chanDomSlabStep s hlt_b0 hmat_of_mod hs.mod hs.regs hs.rB0 hs.ansLe hdisj
          hfit_val hfit_addr
      have hdiv_drop : (I.t - (b0 + ds) + d - 1) / d + 1 ≤ (I.t - b0 + d - 1) / d := by
        dsimp only [ds]
        by_cases hfull : d < I.t - b0
        · have hsub : I.t - b0 + d - 1 = (I.t - (b0 + d) + d - 1) + d := by omega
          rw [Nat.min_eq_left (le_of_lt hfull), hsub, Nat.add_div_right _ hd_pos]
        · have hzero : I.t - (b0 + (I.t - b0)) = 0 := by omega
          rw [Nat.min_eq_right (Nat.le_of_not_lt hfull), hzero, Nat.zero_add,
            Nat.div_eq_of_lt (by omega : d - 1 < d), Nat.zero_add]
          exact Nat.div_pos (by omega) hd_pos
      refine ⟨b0 + ds, y, Tslab - 4, hy_ex, ⟨by
          dsimp only [ds]
          omega,
        hy_mod, hy_reg, hyB0, hyans, ?_⟩, ?_⟩
      · rw [hyiff, hs.ansIff]
        refine ⟨fun h => h.elim (fun ⟨a, b, c, hlt, h0⟩ => ⟨a, b, c, by omega, h0⟩)
            (fun ⟨a, b, c, _, hhi, h0⟩ => ⟨a, b, c, hhi, h0⟩),
          fun ⟨a, b, c, hlt, h0⟩ => if hlt' : b.val < b0 then Or.inl ⟨a, b, c, hlt', h0⟩
            else Or.inr ⟨a, b, c, by omega, hlt, h0⟩⟩
      · have hmul := Nat.mul_le_mul_right (Tslab + 2) hdiv_drop
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega) hinit_slab) ?_
  rintro y ⟨⟨bEnd, hyInv⟩, hstop⟩
  have hbEnd : bEnd = I.t := by
    have hle := hyInv.leT
    simp only [Cond.holds_lt, hyInv.rB0, hyInv.regs.rT, not_lt] at hstop
    omega
  subst hbEnd
  refine ⟨?_, hyInv.mod, hyInv.ansLe, ?_⟩
  · have hdiv_le : (I.t - 0 + d - 1) / d ≤ I.t / d + 1 :=
      (Nat.div_le_div_right (by omega : I.t - 0 + d - 1 ≤ I.t + d)).trans
        (by rw [Nat.add_div_right _ hd_pos])
    have hlog_t : Nat.log 2 (I.t + 2) ≤ I.t + 1 := Nat.le_of_lt_succ (Nat.log_lt_self 2 (by omega))
    have ha := Nat.mul_le_mul_right (Tslab + 2) hdiv_le
    have hb : I.t / d ≤ I.t := Nat.div_le_self I.t d
    linarith
  · rw [hyInv.ansIff]
    exact ⟨fun ⟨a, b, c, _, h0⟩ => ⟨a, b, c, h0⟩, fun ⟨a, b, c, h0⟩ => ⟨a, b, c, b.isLt, h0⟩⟩

/-- Maximum magnitude scanned over all `3 * I.t^2` encoded entries of `I`. -/
private def zeroTriangleMaxMag (I : ZeroTriangleInstance) : ℕ :=
  prefixMax (fun q => (Data.init I.encode : Data 44).mem (2 + q) / 2) (3 * (I.t * I.t))

private theorem init_zeroTriangle_matrixMem (I : ZeroTriangleInstance) (W : ℕ)
    (hadm : I.Admissible W) :
    zeroTriangleMaxMag I < 2 ^ (W - 4) ∧
    MatrixMem I 2 (2 + I.t * I.t) (2 + I.t * I.t + I.t * I.t) (zeroTriangleMaxMag I)
      (Data.init I.encode : Data 44).mem ∧
    ∀ q < 3 * (I.t * I.t), (Data.init I.encode : Data 44).mem (2 + q) / 2 ≤
      zeroTriangleMaxMag I := by
  let rawEntries : List ℕ := encodeMatrix I.wAB ++ encodeMatrix I.wBC ++ encodeMatrix I.wAC
  have hlen_ab : (encodeMatrix I.wAB).length = I.t * I.t := length_encodeMatrix I.wAB
  have hlen_bc : (encodeMatrix I.wBC).length = I.t * I.t := length_encodeMatrix I.wBC
  have hraw_len : rawEntries.length = 3 * (I.t * I.t) := by
    simp only [rawEntries, List.length_append, hlen_ab, hlen_bc, length_encodeMatrix]
    ring
  have hinit_raw (q : ℕ) (hq : q < 3 * (I.t * I.t)) :
      (Data.init I.encode : Data 44).mem (2 + q) = rawEntries[q]'(hraw_len.symm ▸ hq) := by
    have h1 := Data.init_mem_succ (r := 44) I.encode (q + 1)
    have hcomm : 2 + q = q + 2 := by omega
    rw [hcomm, h1]
    change (I.t :: rawEntries).getD (q + 1) 0 = _
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
      List.getElem?_eq_getElem (hraw_len.symm ▸ hq), Option.getD_some]
  let magFn (q : ℕ) : ℕ := (Data.init I.encode : Data 44).mem (2 + q) / 2
  set M := zeroTriangleMaxMag I
  have hraw_ab (a b : Fin I.t) :
      (Data.init I.encode : Data 44).mem (2 + (a.val * I.t + b.val)) =
        Signed.encode (I.wAB a b) := by
    have hlt := List.mul_add_lt_sq a.isLt b.isLt
    rw [hinit_raw _ (by omega)]
    have h1 : a.val * I.t + b.val < (encodeMatrix I.wAB).length := hlen_ab ▸ hlt
    have h2 : a.val * I.t + b.val < (encodeMatrix I.wAB ++ encodeMatrix I.wBC).length := by
      rw [List.length_append, hlen_ab, hlen_bc]
      omega
    simp only [rawEntries, List.getElem_append_left h2, List.getElem_append_left h1]
    exact getElem_encodeMatrix I.wAB a b _
  have hraw_bc (b c : Fin I.t) :
      (Data.init I.encode : Data 44).mem (2 + (I.t * I.t + (b.val * I.t + c.val))) =
        Signed.encode (I.wBC b c) := by
    have hlt := List.mul_add_lt_sq b.isLt c.isLt
    rw [hinit_raw _ (by omega)]
    have h1 : (encodeMatrix I.wAB).length ≤ I.t * I.t + (b.val * I.t + c.val) := by
      rw [hlen_ab]
      omega
    have h2 : I.t * I.t + (b.val * I.t + c.val) <
        (encodeMatrix I.wAB ++ encodeMatrix I.wBC).length := by
      rw [List.length_append, hlen_ab, hlen_bc]
      omega
    simp only [rawEntries, List.getElem_append_left h2, List.getElem_append_right h1,
      hlen_ab, Nat.add_sub_cancel_left]
    exact getElem_encodeMatrix I.wBC b c _
  have hraw_ac (a c : Fin I.t) :
      (Data.init I.encode : Data 44).mem (2 + (2 * (I.t * I.t) + (a.val * I.t + c.val))) =
        Signed.encode (I.wAC a c) := by
    have hlt := List.mul_add_lt_sq a.isLt c.isLt
    rw [hinit_raw _ (by omega)]
    have h1 : (encodeMatrix I.wAB ++ encodeMatrix I.wBC).length ≤
        2 * (I.t * I.t) + (a.val * I.t + c.val) := by
      rw [List.length_append, hlen_ab, hlen_bc]
      omega
    have hsub : 2 * (I.t * I.t) + (a.val * I.t + c.val) - (I.t * I.t + I.t * I.t) =
        a.val * I.t + c.val := by omega
    simp only [rawEntries, List.getElem_append_right h1, List.length_append, hlen_ab, hlen_bc,
      hsub]
    exact getElem_encodeMatrix I.wAC a c _
  have hM_lt : M < 2 ^ (W - 4) := by
    have hpos : 0 < 2 ^ (W - 4) := Nat.two_pow_pos _
    have hle : M ≤ 2 ^ (W - 4) - 1 := prefixMax_le_iff.mpr fun q hq => by
      rw [hinit_raw q hq]
      have hmem : rawEntries[q]'(hraw_len.symm ▸ hq) ∈ rawEntries := List.getElem_mem _
      simp only [rawEntries, List.mem_append, mem_encodeMatrix_iff] at hmem
      rcases hmem with (⟨a, b, heq⟩ | ⟨b, c, heq⟩) | ⟨a, c, heq⟩
      · obtain ⟨hab, _, _⟩ := hadm.2 a b
        rw [← heq, Signed.encode_div_two]
        omega
      · obtain ⟨_, hbc, _⟩ := hadm.2 b c
        rw [← heq, Signed.encode_div_two]
        omega
      · obtain ⟨_, _, hac⟩ := hadm.2 a c
        rw [← heq, Signed.encode_div_two]
        omega
    omega
  refine ⟨hM_lt, ⟨hraw_ab, fun b c => ?_, fun a c => ?_, fun a b => ?_, fun b c => ?_,
    fun a c => ?_⟩, fun q hq => le_prefixMax (f := magFn) hq⟩
  · have haddr : 2 + I.t * I.t + (b.val * I.t + c.val) =
        2 + (I.t * I.t + (b.val * I.t + c.val)) := by omega
    rw [haddr]
    exact hraw_bc b c
  · have haddr : 2 + I.t * I.t + I.t * I.t + (a.val * I.t + c.val) =
        2 + (2 * (I.t * I.t) + (a.val * I.t + c.val)) := by omega
    rw [haddr]
    exact hraw_ac a c
  · have hlt := List.mul_add_lt_sq a.isLt b.isLt
    have h1 := le_prefixMax (f := magFn) (k := 3 * (I.t * I.t)) (i := a.val * I.t + b.val)
      (by omega)
    dsimp only [magFn] at h1
    rwa [hraw_ab a b, Signed.encode_div_two] at h1
  · have hlt := List.mul_add_lt_sq b.isLt c.isLt
    have h2 := le_prefixMax (f := magFn) (k := 3 * (I.t * I.t))
      (i := I.t * I.t + (b.val * I.t + c.val)) (by omega)
    dsimp only [magFn] at h2
    rwa [hraw_bc b c, Signed.encode_div_two] at h2
  · have hlt := List.mul_add_lt_sq a.isLt c.isLt
    have h3 := le_prefixMax (f := magFn) (k := 3 * (I.t * I.t))
      (i := 2 * (I.t * I.t) + (a.val * I.t + c.val)) (by omega)
    dsimp only [magFn] at h3
    rwa [hraw_ac a c, Signed.encode_div_two] at h3

private theorem exec_chanDomZeroTriangleCode (I : ZeroTriangleInstance) (W : ℕ)
    (hadm : I.Admissible W) :
    ∃ y : Data 44, ExecWithin W chanDomZeroTriangleCode (.init I.encode) y
        (chanDomZeroTriangleSteps I.t) ∧
      y.regs zAns ≤ 1 ∧
      (y.regs zAns = 1 ↔ ExactTriangle.HasZeroTriangle I.wAB I.wBC I.wAC) := by
  have hW6 : 6 ≤ W := by
    have : 1 ≤ Nat.clog 2 (I.t + 2) := Nat.clog_pos Nat.one_lt_two (by omega)
    have := hadm.1
    omega
  set t := I.t
  set d := chanSlabSize t
  have hpow6 : (t + 2) ^ 6 ≤ 2 ^ W :=
    (two_pow_mul_clog_ge 6 t).trans (Nat.pow_le_pow_right (by decide) hadm.1)
  have hd_le_t2 : d ≤ t + 2 := by
    have h1 := chanSlabSize_le_clog_add_one t
    have h2 : Nat.clog 2 (2 * t) ≤ t + 1 := Nat.clog_le_of_le_pow (by
      have := Nat.lt_two_pow_self (n := t)
      rw [pow_succ]
      omega)
    omega
  -- Phase 1: verify all scratch and value bounds fit in `W`-bit words.
  have hfit_addr : Fits W (chanStackBase (2 + 3 * (t * t)) d t +
      3 * d * t + t * t + 2 * t + 12) := by
    change _ < 2 ^ W
    have h1 : chanStackBase (2 + 3 * (t * t)) d t + 3 * d * t + t * t + 2 * t + 12 =
        4 * t * t + 5 * d * t + 8 * t + 2 * d + 14 := by
      dsimp only [chanStackBase]
      ring
    rw [h1]
    have hdt : d * t ≤ (t + 2) * (t + 2) := Nat.mul_le_mul hd_le_t2 (by omega)
    have htt : t * t ≤ (t + 2) * (t + 2) := Nat.mul_le_mul (by omega) (by omega)
    have hpow4 : (t + 2) ^ 6 = (t + 2) ^ 2 * (t + 2) ^ 4 := by ring
    have hge16 : 16 ≤ (t + 2) ^ 4 := Nat.pow_le_pow_left (by omega : 2 ≤ t + 2) 4
    have hsq : (t + 2) ^ 2 = (t + 2) * (t + 2) := sq _
    nlinarith
  have hfit_flat : Fits W (2 + 3 * (t * t) + 2 * d + 6 * t + d * (2 * t) + 3 * d * t +
      t * t + 2 * t + 12) := hfit_addr
  have hinit_len : (Data.init I.encode : Data 44).mem 1 = t := by
    simp [ZeroTriangleInstance.encode, t]
  obtain ⟨hM_lt, hmat_init, hmag_le⟩ := init_zeroTriangle_matrixMem I W hadm
  set M := zeroTriangleMaxMag I
  have hfit_val : Fits W (8 * M + 4) :=
    fits_of_mul_add_le_pow (k := 4) (by omega) (by decide) hM_lt (by decide)
  have h3tt : t * t + t * t + t * t = 3 * (t * t) := by ring
  have hwk_eq : 2 + t * t + t * t + t * t = 2 + 3 * (t * t) := by omega
  -- Phase 2: parse header, scan maximum magnitude `M`, and invoke `chanDomZeroTriangleSub`.
  refine WP.exists_execWithin ?_
  unfold chanDomZeroTriangleCode
  wram_exec (disch := first | assumption | fits | omega) [hinit_len, h3tt]
  refine WP.of_spec (exec_scanMaxMagCode (b := 2) (N := 3 * (t * t)) (by decide) _
    (by wram_simp) (by wram_simp) (by fits) (fun q hq => by
      wram_simp [Data.set_mem]
      have hmq := hmag_le q hq
      exact hfit_val.of_le (by omega))) ?_
  rintro u ⟨huM, hum, hup⟩
  wram_exec
  have hu_reg (r : Fin 44) (hr : r.val < 6) (hneM : r ≠ zM) :
      (u.set zAns 0).regs r =
        ((((((((((((Data.init I.encode : Data 44).set zS0 1).set zT t).set zS1 (t * t)).set
          zBaseAB 2).set zBaseBC (2 + t * t)).set zBaseAC (2 + t * t + t * t)).set
          zWork (2 + t * t + t * t + t * t)).set zS2 (t * t + t * t)).set
          zS2 (3 * (t * t))).set zOne 1).set zTwo 2).regs r := by
    have hne (s : Fin 44) (hs : 6 ≤ s.val) : r ≠ s := fun e => by
      subst e
      omega
    rw [Data.set_regs, Function.update_of_ne (hne zAns (by decide)),
      hup r (hne zS3 (by decide)) hneM (hne zS4 (by decide))
        (hne zTwo (by decide)) (hne zOne (by decide))]
  refine WP.of_spec (exec_chanDomZeroTriangleSub (I := I) (bAB := 2) (bBC := 2 + t * t)
    (bAC := 2 + t * t + t * t) (M := M) (work := 2 + 3 * (t * t)) (u.set zAns 0)
    (by
      rw [Data.set_mem, hum]
      exact hmat_init)
    ((hu_reg zT (by decide) (by decide)).trans (by
      wram_simp
      rfl))
    ((hu_reg zBaseAB (by decide) (by decide)).trans (by wram_simp))
    ((hu_reg zBaseBC (by decide) (by decide)).trans (by wram_simp))
    ((hu_reg zBaseAC (by decide) (by decide)).trans (by wram_simp))
    (by
      rw [Data.set_regs, Function.update_of_ne (by decide)]
      exact huM)
    ((hu_reg zWork (by decide) (by decide)).trans (by wram_simp [hwk_eq]))
    (by simp) ⟨by dsimp only [t]; omega, by dsimp only [t]; omega, by dsimp only [t]; omega⟩
    hfit_val hfit_addr) ?_
  rintro y ⟨_, hy_ans, hy_iff⟩
  refine ⟨?_, hy_ans, hy_iff⟩
  dsimp only [chanDomZeroTriangleSteps, chanSlabStepBound, t, d]
  have h12t : 12 * I.t ≤ 2 * (I.t * I.t) + 18 := by
    have hsq : 0 ≤ ((I.t : ℤ) - 3) * ((I.t : ℤ) - 3) := mul_self_nonneg _
    zify
    linarith
  have h50 : 50 * I.t * I.t = 50 * (I.t * I.t) := by ring
  omega

/-! ## Headline Theorems for Unrestricted Zero-Weight Triangle -/

/-- **Headline Theorem (Unrestricted-Weight Zero-Weight Triangle `DecidesInTime`):**
The deterministic, width-oblivious standard Word-RAM program `chanDomZeroTriangleProgram` decides
unrestricted `W`-bit signed Zero-Weight Triangle on every admissible instance (`|z| < 2^(W-4)`,
`W ≥ max 6 (6 * Nat.clog 2 (t + 2))`) within `chanDomZeroTriangleSteps I.t + 1` instructions. -/
theorem chanDomZeroTriangleProgram_decidesInTime :
    chanDomZeroTriangleProgram.DecidesInTime (fun _ (I : ZeroTriangleInstance) => I.encode)
      {I | ExactTriangle.HasZeroTriangle I.wAB I.wBC I.wAC}
      (fun I _ => chanDomZeroTriangleSteps I.t + 1) ZeroTriangleInstance.Admissible := by
  intro I W hadm _
  obtain ⟨y, ⟨n, hn, he⟩, hans, hiff⟩ := exec_chanDomZeroTriangleCode I W hadm
  exact ⟨y.regs zAns, n + 1, he.executes zAns, by dsimp only; omega, by omega, hiff⟩

/-- **Asymptotic Subcubic Upper Bound (`O(t^3 (log log t)^2 / log t)`):**
Every `t ≥ 16` satisfies `chanDomZeroTriangleSteps t ≤ C * t^3 * (log (log (t + 4) +
  2))^2 / log (t + 4)`. -/
theorem chanDomZeroTriangleSteps_le_div_log :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 16 ≤ t →
      (chanDomZeroTriangleSteps t : ℝ) ≤
        C * (t : ℝ) ^ 3 * (Real.log (Real.log ((t : ℝ) + 4) + 2)) ^ 2 / Real.log ((t : ℝ) + 4) := by
  obtain ⟨C₁, hC₁, hratio⟩ := chanSlabSize_asymptotics
  refine ⟨10000 * C₁, by positivity, fun t ht => ?_⟩
  set d := chanSlabSize t
  have hd_pos : 1 ≤ d := chanSlabSize_pos t
  have hceil_pos : 1 ≤ (t + d - 1) / d := Nat.div_pos (by omega) hd_pos
  have hdiv_le : t / d + 1 ≤ 2 * ((t + d - 1) / d) := by
    have h1 : t / d ≤ (t + d - 1) / d := Nat.div_le_div_right (by omega)
    omega
  have hnat : chanDomZeroTriangleSteps t ≤
      5000 * (t * t) * (((t + d - 1) / d) * (Nat.log 2 d + 2)) := by
    unfold chanDomZeroTriangleSteps
    have h16 : 16 * t ≤ t * t := Nat.mul_le_mul_right t ht
    have h1 : 600 * t + 600 ≤ 400 * (t * t) :=
      (by omega : 600 * t + 600 ≤ 400 * (16 * t)).trans (Nat.mul_le_mul_left 400 h16)
    have hinner : t * t * (40 * (Nat.log 2 d + 1) + 1600) + 600 * t + 600 ≤
        2000 * (t * t) * (Nat.log 2 d + 2) := by
      have h2 : t * t * (40 * (Nat.log 2 d + 1) + 1600) + 400 * (t * t) =
          t * t * (40 * Nat.log 2 d + 2040) := by ring
      have h4 := Nat.mul_le_mul_left (t * t)
        (by omega : 40 * Nat.log 2 d + 2040 ≤ 2000 * (Nat.log 2 d + 2))
      linarith
    have hprod : (t / d + 1) * (t * t * (40 * (Nat.log 2 d + 1) + 1600) + 600 * t + 600) ≤
        4000 * (t * t) * (((t + d - 1) / d) * (Nat.log 2 d + 2)) := by
      calc (t / d + 1) * (t * t * (40 * (Nat.log 2 d + 1) + 1600) + 600 * t + 600)
          ≤ (2 * ((t + d - 1) / d)) * (2000 * (t * t) * (Nat.log 2 d + 2)) :=
            Nat.mul_le_mul hdiv_le hinner
        _ = 4000 * (t * t) * (((t + d - 1) / d) * (Nat.log 2 d + 2)) := by ring
    have htail : 50 * t * t + 300 ≤ 1000 * (t * t) * (((t + d - 1) / d) * (Nat.log 2 d + 2)) := by
      have h2' : 50 * t * t + 300 ≤ 1000 * (t * t) := by
        have hb : 950 * (16 * t) ≤ 950 * (t * t) := Nat.mul_le_mul_left 950 h16
        linarith
      exact h2'.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hceil_pos (by omega)))
    dsimp only [d] at hprod htail ⊢
    linarith
  have hreal : (chanDomZeroTriangleSteps t : ℝ) ≤
      5000 * (t : ℝ) ^ 2 * ((((t + d - 1) / d : ℕ) : ℝ) * ((Nat.log 2 d + 2 : ℕ) : ℝ)) := by
    have hsq : (t : ℝ) * (t : ℝ) = (t : ℝ) ^ 2 := (sq _).symm
    have h1 : (chanDomZeroTriangleSteps t : ℝ) ≤
        ((5000 * (t * t) * (((t + d - 1) / d) * (Nat.log 2 d + 2)) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa only [Nat.cast_mul, Nat.cast_ofNat, hsq] using h1
  have hlog_pos : (0 : ℝ) < Real.log ((t : ℝ) + 4) := Real.log_pos (by cast_linarith)
  calc (chanDomZeroTriangleSteps t : ℝ)
      ≤ 5000 * (t : ℝ) ^ 2 *
          (C₁ * ((t : ℝ) * (Real.log (Real.log ((t : ℝ) + 4) + 2)) ^ 2 / Real.log ((t : ℝ) + 4))) :=
        hreal.trans (mul_le_mul_of_nonneg_left (hratio t ht) (by positivity))
    _ = 5000 * C₁ * (t : ℝ) ^ 3 * (Real.log (Real.log ((t : ℝ) + 4) + 2)) ^ 2 /
          Real.log ((t : ℝ) + 4) := by ring
    _ ≤ 10000 * C₁ * (t : ℝ) ^ 3 * (Real.log (Real.log ((t : ℝ) + 4) + 2)) ^ 2 /
          Real.log ((t : ℝ) + 4) := by
        gcongr
        linarith

/-- **Subcubic Limit (`o(t^3)`):**
`chanDomZeroTriangleSteps t / t^3 → 0` as `t → ∞`. -/
theorem tendsto_chanDomZeroTriangleSteps_div_cube_zero :
    Filter.Tendsto (fun t : ℕ => (chanDomZeroTriangleSteps t : ℝ) / (t : ℝ) ^ 3)
      Filter.atTop (nhds 0) := by
  obtain ⟨_, _, hbound⟩ := chanDomZeroTriangleSteps_le_div_log
  exact tendsto_div_pow_zero_of_le_div_log le_rfl hbound

/-- **Headline Theorem (Uniform Subcubic `UniformDecidableInO` for Unrestricted Zero-Weight
  Triangle):**
Unrestricted `W`-bit signed Zero-Weight Triangle is uniformly decidable on `Basis.standard` in
`O(t^3 (log log t)^2 / log t)` instructions. -/
theorem uniformDecidableInO_chanDomZeroTriangle :
    UniformDecidableInO .standard
      {I : ZeroTriangleInstance | ExactTriangle.HasZeroTriangle I.wAB I.wBC I.wAC}
      (fun _ I => I.encode) ZeroTriangleInstance.t
      (fun t _ => ⌈(t : ℝ) ^ 3 * (Real.log (Real.log ((t : ℝ) + 4) + 2)) ^ 2 /
        Real.log ((t : ℝ) + 4)⌉₊)
      ZeroTriangleInstance.Admissible := by
  obtain ⟨C, hC, hbound⟩ := chanDomZeroTriangleSteps_le_div_log
  refine ⟨fun I _ => chanDomZeroTriangleSteps I.t + 1,
    ⟨44, chanDomZeroTriangleProgram, chanDomZeroTriangleProgram_decidesInTime,
      inputAdmissible_zeroTriangle⟩,
    ⌈C + 1⌉₊, 16, Nat.ceil_pos.mpr (by linarith), fun I _ ht _ => ?_⟩
  exact steps_add_one_le_ceil_mul hC ht (by decide) (hbound I.t ht)

end Cslib.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad
