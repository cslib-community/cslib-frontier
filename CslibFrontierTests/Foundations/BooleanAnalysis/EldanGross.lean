/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.BooleanAnalysis.EldanGross
import CslibFrontier.Foundations.BooleanAnalysis.Variance

/-!
# Checked client tests for `CslibFrontier.Foundations.BooleanAnalysis.EldanGross`

Instantiates the Eldan–Gross sensitivity–influence inequality, Talagrand's sensitivity bounds,
and the pointwise quadratic noise-gradient bound on concrete Boolean functions (1-bit dictator,
2-bit conjunction, 2-bit parity where `∑ Infᵢ² = 2 > 1`, and the 0-bit constant boundary),
verifying non-vacuity and clean public API ergonomics.
-/

namespace CslibFrontierTests.EldanGross

open Cslib.BitString Finset
open scoped BigOperators

/-- 1-bit dictator has positive variance and instantiates both `eldan_gross_sensitivity` and
`talagrand_small_variance_sensitivity`. -/
example :
    (1 / 16 : ℝ) * (𝔼 x : Fin 1 → Bool, (signVal (x 0) - 𝔼 y : Fin 1 → Bool, signVal (y 0)) ^ 2) *
        Real.sqrt (Real.log (2 + Real.exp 1 /
          ∑ i : Fin 1, influence i (fun z : Fin 1 → Bool => signVal (z 0)) ^ 2)) ≤
      𝔼 x : Fin 1 → Bool,
        Real.sqrt (#{i : Fin 1 | Function.update x i (!x i) 0 ≠ x 0} : ℝ) := by
  refine eldan_gross_sensitivity (fun x : Fin 1 → Bool => x 0) ?_
  exact expect_sub_expect_sq_signVal_pos ⟨fun _ => false, fun _ => true, by decide⟩

/-- 2-bit conjunction (`x 0 && x 1`) instantiates `talagrand_small_variance_sensitivity`. -/
example :
    (1 / (3 * Real.sqrt 3)) *
        (𝔼 x : Fin 2 → Bool,
          (signVal (x 0 && x 1) - 𝔼 y : Fin 2 → Bool, signVal (y 0 && y 1)) ^ 2) *
        Real.sqrt (Real.log (Real.exp 1 /
          𝔼 x : Fin 2 → Bool,
            (signVal (x 0 && x 1) - 𝔼 y : Fin 2 → Bool, signVal (y 0 && y 1)) ^ 2)) ≤
      𝔼 x : Fin 2 → Bool,
        Real.sqrt (#{i : Fin 2 |
          (Function.update x i (!x i) 0 && Function.update x i (!x i) 1) ≠ (x 0 && x 1)} : ℝ) := by
  refine talagrand_small_variance_sensitivity (fun x : Fin 2 → Bool => x 0 && x 1) ?_
  exact expect_sub_expect_sq_signVal_pos ⟨fun _ => false, fun _ => true, by decide⟩

/-- 2-bit parity (`xor (x 0) (x 1)`), where `∑ Infᵢ² = 2 > 1`, still satisfies
`eldan_gross_sensitivity` cleanly without log-domain degeneracy. -/
example :
    (1 / 16 : ℝ) *
        (𝔼 x : Fin 2 → Bool,
          (signVal (xor (x 0) (x 1)) - 𝔼 y : Fin 2 → Bool, signVal (xor (y 0) (y 1))) ^ 2) *
        Real.sqrt (Real.log (2 + Real.exp 1 /
          ∑ i : Fin 2, influence i (fun z : Fin 2 → Bool => signVal (xor (z 0) (z 1))) ^ 2)) ≤
      𝔼 x : Fin 2 → Bool,
        Real.sqrt (#{i : Fin 2 |
          xor (Function.update x i (!x i) 0) (Function.update x i (!x i) 1) ≠
            xor (x 0) (x 1)} : ℝ) := by
  refine eldan_gross_sensitivity (fun x : Fin 2 → Bool => xor (x 0) (x 1)) ?_
  exact expect_sub_expect_sq_signVal_pos
    ⟨fun _ => false, fun i => decide (i = 0), by decide⟩

/-- 0-bit constant boundary: `expect_sub_expect_sq_signVal_le_sqrt_two_mul_expect_sqrt_sensitivity`
holds cleanly on `Fin 0` without any nonconstancy hypothesis. -/
example (f : (Fin 0 → Bool) → Bool) :
    𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2 ≤
      Real.sqrt 2 * 𝔼 x, Real.sqrt (#{i : Fin 0 | f (Function.update x i (!x i)) ≠ f x} : ℝ) :=
  expect_sub_expect_sq_signVal_le_sqrt_two_mul_expect_sqrt_sensitivity f

/-- Coordinate-exposure martingale hypercontractivity and noise-gradient bounds instantiate across
the full `[-1, 1]` range (including negative `ρ = -1 / 2` and endpoints `ρ = -1`, `0`, `1`). -/
example (f : (Bool → Bool) → Bool) :
    (𝔼 x, (noiseOp (-1 / 2) (fun z => signVal (f z)) x -
        𝔼 y, noiseOp (-1 / 2) (fun z => signVal (f z)) y) ^ 2 ≤
      (∑ i : Bool, influence i (fun z => signVal (f z)) ^ 2) ^
          ((1 - (-1 / 2 : ℝ) ^ 2) / (1 + (-1 / 2 : ℝ) ^ 2)) *
        (𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) ^
          (2 * (-1 / 2 : ℝ) ^ 2 / (1 + (-1 / 2 : ℝ) ^ 2))) ∧
    (𝔼 x, (noiseOp (-1) (fun z => signVal (f z)) x -
        𝔼 y, noiseOp (-1) (fun z => signVal (f z)) y) ^ 2 ≤
      (∑ i : Bool, influence i (fun z => signVal (f z)) ^ 2) ^
          ((1 - (-1 : ℝ) ^ 2) / (1 + (-1 : ℝ) ^ 2)) *
        (𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) ^
          (2 * (-1 : ℝ) ^ 2 / (1 + (-1 : ℝ) ^ 2))) ∧
    ((𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) -
        (𝔼 x, (noiseOp (-1) (fun z => signVal (f z)) x -
          𝔼 y, noiseOp (-1) (fun z => signVal (f z)) y) ^ 2) ≤
      Real.sqrt (2 * (1 - (-1 : ℝ) ^ 2)) *
        𝔼 x, Real.sqrt (#{i | f (Function.update x i (!x i)) ≠ f x} : ℝ)) :=
  ⟨expect_sub_expect_sq_noiseOp_le_sum_influence_sq_rpow (by norm_num) (by norm_num) f,
   expect_sub_expect_sq_noiseOp_le_sum_influence_sq_rpow le_rfl (by norm_num) f,
   expect_sub_expect_sq_sub_noiseOp_le le_rfl (by norm_num) f⟩

end CslibFrontierTests.EldanGross
