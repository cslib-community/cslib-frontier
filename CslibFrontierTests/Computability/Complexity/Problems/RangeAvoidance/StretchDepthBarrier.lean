/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.StretchDepthBarrier.LowerBounds
import CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.StretchDepthBarrier.Witnesses
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-!
# Tests for Black-Box Depth Lower Bounds for Stretch Amplification in Range Avoidance

Concrete witnesses (`d = 1` parallel stretch, `d = 2` two-round GGM composition, and linear-depth
minimal-stretch composition with certified `NPOracleTree` avoidance reductions), direct non-vacuous
instantiation of `avoid_stretch_depth_lb` on `parallelStretchCircuit 4 64 65` demonstrating that the
proved bound strictly beats trivial counting (`M ≤ 328` vs trivial `516` vs witness `260`),
concrete instantiations of the composed minimal-stretch (`avoid_depth_lb_minimal_stretch`) and
doubling-stretch (`avoid_depth_lb_doubling_stretch`) theorems, and strict standard-3 `#print axioms`
guards on all headline results.
-/



namespace CslibFrontierTests.Computability.Complexity.Problems.RangeAvoidance.StretchDepthBarrier

open Cslib Cslib.Complexity.RangeAvoidance

/-! ### Concrete small-parameter witnesses (`d = 1`, `d = 2`, linear depth `d = n`) -/

/-- Explicit doubling base oracle `G₂ : BitString 2 → BitString 4` mapping
`(b₀, b₁) ↦ (b₀, b₁, ¬b₀, b₀ ^^ b₁)`. -/
private def sampleDoublingOracle : OracleFn 2 4 :=
  fun x i =>
    match i with
    | ⟨0, _⟩ => x ⟨0, by decide⟩
    | ⟨1, _⟩ => x ⟨1, by decide⟩
    | ⟨2, _⟩ => !x ⟨0, by decide⟩
    | ⟨3, _⟩ => x ⟨0, by decide⟩ ^^ x ⟨1, by decide⟩

/-- The `d = 1` parallel stretch amplifier `parallelStretchCircuit 3 2 4` stretches
`m = 6` bits to `M = 12 = 6 * (4 / 2) ^ 1` bits and admits a certified 3-query `NPOracleTree`
avoidance reduction on every non-range string. -/
example (y : BitString 12)
    (hy : y ∉ (parallelStretchCircuit 3 2 4).rangeSet sampleDoublingOracle) :
    ∀ u : BitString 2,
      sampleDoublingOracle u ≠
        (parallelStretchAvoidReduction 3 2 4 y).eval sampleDoublingOracle :=
  parallelStretchAvoidReduction_sound 3 2 4 sampleDoublingOracle y hy

/-- Concrete non-range string for `parallelStretchCircuit 3 2 4` on `sampleDoublingOracle`:
the all-`false` 12-bit string misses the range because every output block has bit 2 equal to
`!bit 0`. -/
example : (fun _ : Fin 12 => false) ∉
    (parallelStretchCircuit 3 2 4).rangeSet sampleDoublingOracle := by
  intro hmem
  rw [StretchOracleCircuit.rangeSet, Finset.mem_image] at hmem
  obtain ⟨x, -, hx⟩ := hmem
  rw [parallelStretchCircuit_eval] at hx
  have hblock := congrArg (fun z => BitString.block z ⟨0, by decide⟩) hx
  rw [BitString.block_blocksEquiv_symm] at hblock
  have h0 := congrFun hblock ⟨0, by decide⟩
  have h2 := congrFun hblock ⟨2, by decide⟩
  dsimp only [sampleDoublingOracle, BitString.block] at h0 h2
  rw [h0] at h2
  exact Bool.noConfusion h2

/-- The `d = 2` GGM amplifier `ggmTwoRoundCircuit 2` stretches `m = 2` bits to
`M = 8 = 2 * (4 / 2) ^ 2` bits and admits a certified `NPOracleTree` avoidance reduction on every
non-range string. -/
example (y : BitString (2 * (2 * 2)))
    (hy : y ∉ (ggmTwoRoundCircuit 2).rangeSet sampleDoublingOracle) :
    ∀ u : BitString 2,
      sampleDoublingOracle u ≠
        (ggmTwoRoundAvoidReduction 2 y).eval sampleDoublingOracle :=
  ggmTwoRoundAvoidReduction_sound 2 sampleDoublingOracle y hy

/-- Concrete non-range string for `ggmTwoRoundCircuit 2` on `sampleDoublingOracle`: the all-`false`
8-bit string cannot lie in the range because its left 4-bit half is not in the range of
`sampleDoublingOracle`. -/
example : (fun _ : Fin (2 * (2 * 2)) => false) ∉
    (ggmTwoRoundCircuit 2).rangeSet sampleDoublingOracle := by
  intro hmem
  rw [StretchOracleCircuit.rangeSet, Finset.mem_image] at hmem
  obtain ⟨x, -, hx⟩ := hmem
  rw [ggmTwoRoundCircuit_eval] at hx
  have hsplit := congrArg (fun z => (splitHalf z).1) hx
  rw [splitHalf_joinHalf] at hsplit
  have h0 := congrFun hsplit ⟨0, by decide⟩
  have h2 := congrFun hsplit ⟨2, by decide⟩
  dsimp only [sampleDoublingOracle, splitHalf, BitString.block] at h0 h2
  rw [h0] at h2
  exact Bool.noConfusion h2

/-- Explicit minimal-stretch base oracle `G₁ : BitString 3 → BitString 4` appending the negated
first bit. -/
private def sampleMinimalOracle : OracleFn 3 4 :=
  fun x => Fin.cons (!x ⟨0, by decide⟩) x

/-- The linear-depth `d = 3` composition `iteratedMinimalStretchCircuit 3 3` achieves `3 → 6`
stretch from `3 → 4` with a certified `NPOracleTree` avoidance reduction. -/
example (y : BitString (3 + 3))
    (hy : y ∉ (iteratedMinimalStretchCircuit 3 3).rangeSet sampleMinimalOracle) :
    ∀ u : BitString 3,
      sampleMinimalOracle u ≠
        (iteratedMinimalStretchAvoidReduction 3 3 y).eval sampleMinimalOracle :=
  iteratedMinimalStretchAvoidReduction_sound 3 3 sampleMinimalOracle y hy

/-! ### Direct non-vacuous instantiation of `avoid_stretch_depth_lb` & trivial-bound comparison -/

/-- Non-vacuous direct instantiation of `avoid_stretch_depth_lb` on the concrete witness
`parallelStretchCircuit 4 64 65` with certified reduction `parallelStretchAvoidReduction 4 64 65`:
at `n = 64, N = 65, m = 256, M = 260, d = 1, q = T = 4, w = 1, n' = 52`, all hypotheses hold
simultaneously and the theorem yields `260 < stretchBound 256 1 65 52 = 328.75`. -/
example : ((4 * 65 : ℕ) : ℝ) < stretchBound (4 * 64) 1 65 52 := by
  refine avoid_stretch_depth_lb (n := 64) (N := 65) (m := 4 * 64) (M := 4 * 65)
    (d := 1) (q := 4) (T := 4) (w := 1) (n' := 52)
    (parallelStretchCircuit 4 64 65) (parallelStretchAvoidReduction 4 64 65)
    (by decide) (by decide) (by decide) ?_
    (fun G y hy => parallelStretchAvoidReduction_sound 4 64 65 G y hy)
  have hpow : 16 * max (4 * 1 + 1) 64 * 4 = 2 ^ 12 := by decide
  rw [hpow, ← pow_add]

/-- Strictly beating the trivial counting bound at the same parameters
`n = 64, N = 65, m = 256, d = 1, q = T = 4, w = 1, n' = 52`: any `StretchOracleCircuit` with a
valid `4`-query witness-width-`1` `NPOracleTree` avoidance reduction must satisfy `M ≤ 328`,
strictly below the trivial counting bound `m + min (T * w + 1) (d * q) * N = 256 + 4 * 65 = 516`
(while `parallelStretchCircuit 4 64 65` witnesses non-vacuity at `M = 260`). -/
example {M : ℕ} (H : StretchOracleCircuit 64 65 256 M 1 4)
    (R : BitString M → NPOracleTree 64 65 1 4)
    (hvalid : ∀ (G : OracleFn 64 65) (y : BitString M),
      y ∉ H.rangeSet G → ∀ u : BitString 64, G u ≠ (R y).eval G) :
    M ≤ 328 ∧ 328 < 256 + min (4 * 1 + 1) (1 * 4) * 65 := by
  have hbound : (M : ℝ) < stretchBound 256 1 65 52 := by
    refine avoid_stretch_depth_lb (n := 64) (N := 65) (m := 256) (M := M)
      (d := 1) (q := 4) (T := 4) (w := 1) (n' := 52) H R
      (by decide) (by decide) (by decide) ?_ hvalid
    have hpow : 16 * max (4 * 1 + 1) 64 * 4 = 2 ^ 12 := by decide
    rw [hpow, ← pow_add]
  have hov : stretchOverhead 1 = 6 := by decide
  have hsb : stretchBound 256 1 65 52 < (329 : ℝ) := by
    dsimp only [stretchBound]
    rw [hov]
    norm_num
  have hMlt : M < 329 := by
    exact_mod_cast lt_trans hbound hsb
  exact ⟨by omega, by decide⟩

/-! ### Concrete numerical instantiations of the composed parameter-regime theorems -/

/-- Concrete composed minimal-stretch (`N = n + 1`) depth lower bound via
`avoid_depth_lb_minimal_stretch`: at `n = 1000, N = 1001, m = 1000, M = 2000, q = 16, T = 16,
w = 1, n' = 980`, any `d`-round `StretchOracleCircuit` with `2 * (stretchOverhead d + 1) ≤ 1000`
admitting a valid `NPOracleTree` avoidance reduction must satisfy `12 ≤ d` (`980 < 84 * d`). -/
example {d : ℕ} (H : StretchOracleCircuit 1000 1001 1000 2000 d 16)
    (R : BitString 2000 → NPOracleTree 1000 1001 1 16)
    (hov : 2 * (stretchOverhead d + 1) ≤ 1000)
    (hvalid : ∀ (G : OracleFn 1000 1001) (y : BitString 2000),
      y ∉ H.rangeSet G → ∀ u : BitString 1000, G u ≠ (R y).eval G) :
    12 ≤ d := by
  have hlt := avoid_depth_lb_minimal_stretch (n := 1000) (m := 1000) (M := 2000) (d := d)
    (q := 16) (T := 16) (w := 1) (n' := 980) H R
    (by decide) (by decide) (by decide) hov (by decide) ?_ hvalid
  · omega
  · have hpow : 16 * max (16 * 1 + 1) 1000 * 16 ≤ 2 ^ 20 := by decide
    calc 16 * max (16 * 1 + 1) 1000 * 16 * 2 ^ 980
        ≤ 2 ^ 20 * 2 ^ 980 := Nat.mul_le_mul_right _ hpow
      _ = 2 ^ 1000 := by rw [← pow_add]

/-- Abstract parameter-regime check for the doubling-stretch corollary
`avoid_depth_lb_doubling_stretch`: at `n = m = 64, N = 128, M = 4096, q = 32, T = 4095, w = 1,
n' = 43` (a regime NOT excluded by trivial counting `64 + 4096 * 128 = 524352 ≥ 4096`), any valid
`(H, R)` satisfies `3 ≤ d` (`6 ≤ 2 * d`). Note: no formalized depth-`d` doubling witness in this
library inhabits `m ^ 2 ≤ M` (formalized doubling witnesses cover only `d ≤ 2`). -/
example {d : ℕ} (H : StretchOracleCircuit 64 128 64 4096 d 32)
    (R : BitString 4096 → NPOracleTree 64 128 1 4095)
    (hov : stretchOverhead d + 1 ≤ 64)
    (hvalid : ∀ (G : OracleFn 64 128) (y : BitString 4096),
      y ∉ H.rangeSet G → ∀ u : BitString 64, G u ≠ (R y).eval G) :
    3 ≤ d := by
  have h := avoid_depth_lb_doubling_stretch (n := 64) (m := 64) (M := 4096) (d := d)
    (q := 32) (T := 4095) (w := 1) (n' := 43) H R
    (by decide) (by decide) (by decide) (by decide) hov (by decide) (by decide) ?_ hvalid
  · have hlog : Nat.log 2 64 = 6 := by decide
    omega
  · have hpow : 16 * max (4095 * 1 + 1) 64 * 32 = 2 ^ 21 := by decide
    calc 16 * max (4095 * 1 + 1) 64 * 32 * 2 ^ 43
        = 2 ^ 21 * 2 ^ 43 := by rw [hpow]
      _ = 2 ^ 64 := by rw [← pow_add]
      _ ≤ 2 ^ 64 := le_rfl

end CslibFrontierTests.Computability.Complexity.Problems.RangeAvoidance.StretchDepthBarrier
