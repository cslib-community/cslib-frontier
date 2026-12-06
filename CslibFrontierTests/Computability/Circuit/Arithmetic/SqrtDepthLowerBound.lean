/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Arithmetic.SqrtDepthLowerBound
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for sharp `√d` arithmetic circuit lower bounds over any field

Ordinary-`import` client and non-vacuity checks covering:

* Exact evaluation `sqrtStepWord 8 4 = ![6, -8, 6, -8]` and its unbiasedness and sum bound.
* Boundary witness at `d = 0` (`immFormula (ZMod 2) 4 0`) confirming no `1 ≤ d` hypothesis is
  needed.
* Satisfying witness over characteristic `2` (`ZMod 2`): `immFormula (ZMod 2) 16 1` satisfies
  all hypotheses of the syntactic, semantic, and general `ΣΠΣ` formula lower bounds.
* Non-trivial quantitative instantiations at `d = 576` (`√d = 24`, `k = 96`, `n = 2 ^ 96`) over
  both `ZMod 2` (characteristic `2`) and `ℚ` (characteristic `0`), giving explicit lower bounds
  `2 ^ 48 ≤ F.nodeCount`, `2 ^ 48 ≤ (C.size + N + 1) ^ 5`, and
  `2 ^ 48 ≤ smCost 576 * (C.size + N + 1) ^ 3`.
-/

set_option linter.privateModule false

open Cslib.Circuits.Arithmetic MvPolynomial

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.SqrtDepthLowerBound

private theorem natSqrt_four : Nat.sqrt 4 = 2 := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.sqrt_eq']

private theorem natSqrt_576 : Nat.sqrt 576 = 24 := by
  rw [show (576 : ℕ) = 24 ^ 2 by norm_num, Nat.sqrt_eq']

/-- Concrete `sqrtStepWord 8 4` entries equal `![6, -8, 6, -8]` and satisfy the unbiasedness and
total-sum bounds. -/
example :
    sqrtStepWord 8 4 = ![6, -8, 6, -8] ∧
      IsUnbiased (sqrtStepWord 8 4) 8 ∧
      (∑ i : Fin 4, sqrtStepWord 8 4 i).natAbs ≤ 8 := by
  refine ⟨?_, isUnbiased_sqrtStepWord 8 4, by simpa using isUnbiased_sqrtStepWord 8 4 4 le_rfl⟩
  rw [sqrtStepWord, natSqrt_four]
  decide

/-- Boundary witness at `d = 0` over `ZMod 2`: `immFormula (ZMod 2) 4 0` discharges all
hypotheses of the syntactic and general `ΣΠΣ` bounds without requiring `1 ≤ d`. -/
example :
    (2 : ℝ) ^ ((2 : ℝ) * (√(0 : ℝ) / 24 - 1 / 2)) ≤ (immFormula (ZMod 2) 4 0).nodeCount ∧
      (2 : ℝ) ^ ((2 : ℝ) * (√(0 : ℝ) / 24 - 1 / 2)) ≤
        SPFormula.smCost 0 * (immFormula (ZMod 2) 4 0).nodeCount := by
  have hsm := isSetMultilinear_immFormula (K := ZMod 2) 4 (d := 0)
  have hdep := productDepth_immFormula_le (K := ZMod 2) 4 (d := 0)
  have hpoly := rename_polynomial_immFormula (K := ZMod 2) 4 (d := 0)
  refine ⟨?_, ?_⟩
  · simpa only [Nat.cast_ofNat, Nat.cast_zero] using
      hsm.two_rpow_sqrt_le_nodeCount_of_imm (immVarEquiv 4 0) (k := 2) (by simp) (by norm_num)
        (hdep.trans (by omega)) hpoly
  · simpa only [Nat.cast_ofNat, Nat.cast_zero] using
      SPFormula.two_rpow_sqrt_le_of_imm (immVarEquiv 4 0) (k := 2) (by simp) (by norm_num)
        hdep hpoly

/-- Non-vacuous witness over characteristic `2` (`ZMod 2`): `immFormula (ZMod 2) 16 1`
satisfies all hypotheses of the syntactic, semantic, and general `ΣΠΣ` `√d` lower bounds. -/
example :
    (2 : ℝ) ^ ((4 : ℝ) * (√(1 : ℝ) / 24 - 1 / 2)) ≤ (immFormula (ZMod 2) 16 1).nodeCount ∧
      (2 : ℝ) ^ ((4 : ℝ) * (√(1 : ℝ) / 24 - 1 / 2)) ≤
        SPFormula.smCost 1 * (immFormula (ZMod 2) 16 1).nodeCount := by
  have hsm := isSetMultilinear_immFormula (K := ZMod 2) 16 (d := 1)
  have hdep := productDepth_immFormula_le (K := ZMod 2) 16 (d := 1)
  have hpoly := rename_polynomial_immFormula (K := ZMod 2) 16 (d := 1)
  have hk : 4 * Nat.sqrt 1 ≤ 4 := by
    rw [Nat.sqrt_one]
  refine ⟨?_, ?_⟩
  · simpa only [Nat.cast_ofNat, Nat.cast_one] using
      hsm.two_rpow_sqrt_le_nodeCount_of_imm (immVarEquiv 16 1) (k := 4) hk (by norm_num)
        (hdep.trans (by omega)) hpoly
  · simpa only [Nat.cast_ofNat, Nat.cast_one] using
      SPFormula.two_rpow_sqrt_le_of_imm (immVarEquiv 16 1) (k := 4) hk (by norm_num)
        hdep hpoly

private theorem exponent_576_96 :
    ((96 : ℕ) : ℝ) * (√((576 : ℕ) : ℝ) / 24 - 1 / 2) = (48 : ℕ) := by
  have hsqrt : √((576 : ℕ) : ℝ) = 24 := by
    rw [show ((576 : ℕ) : ℝ) = 24 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  norm_num

/-- Quantitative non-triviality over `ZMod 2` (characteristic `2`) at `d = 576` (`√d = 24`),
`k = 96`, `n = 2 ^ 96`: every product-depth-`≤ 2` semantically set-multilinear formula computing
`IMM_{2^96, 576}` has at least `2 ^ 48` nodes. -/
example {N : ℕ} (e : Fin N → Fin 576 × Fin (2 ^ 96) × Fin (2 ^ 96)) {F : SPFormula (ZMod 2) N}
    (hF : F.IsSemSetMultilinear (fun v => (e v).1)) (hFΔ : F.productDepth ≤ 2)
    (hFP : rename e F.polynomial = imm (ZMod 2) (2 ^ 96) 576) :
    (2 : ℝ) ^ (48 : ℕ) ≤ F.nodeCount := by
  have hk : 4 * Nat.sqrt 576 ≤ 96 := by
    rw [natSqrt_576]
  have h := hF.two_rpow_sqrt_le_nodeCount_of_imm e (k := 96) hk le_rfl hFΔ hFP
  rwa [exponent_576_96, Real.rpow_natCast] at h

/-- Quantitative non-triviality over `ZMod 2` for semantically set-multilinear product-depth-`≤ 2`
simple circuits at `d = 576`, `k = 96`, `n = 2 ^ 96`. -/
example {N : ℕ} (e : Fin N → Fin 576 × Fin (2 ^ 96) × Fin (2 ^ 96)) {C : SPCircuit (ZMod 2) N}
    (hC : C.IsSimple) (hCsm : C.IsSemSetMultilinear (fun v => (e v).1)) (hCΔ : C.productDepth ≤ 2)
    (hCP : rename e C.polynomial = imm (ZMod 2) (2 ^ 96) 576) :
    (2 : ℝ) ^ (48 : ℕ) ≤ (C.size + N + 1 : ℕ) ^ 5 := by
  have hk : 4 * Nat.sqrt 576 ≤ 96 := by
    rw [natSqrt_576]
  have h := hCsm.two_rpow_sqrt_le_of_imm e (k := 96) hk le_rfl hC hCΔ hCP
  rwa [exponent_576_96, Real.rpow_natCast] at h

/-- Quantitative non-triviality over `ℚ` (characteristic `0`) for general product-depth-`≤ 1`
(`ΣΠΣ`) simple circuits at `d = 576`, `k = 96`, `n = 2 ^ 96`. -/
example {N : ℕ} (e : Fin N → Fin 576 × Fin (2 ^ 96) × Fin (2 ^ 96)) {C : SPCircuit ℚ N}
    (hC : C.IsSimple) (hCΔ : C.productDepth ≤ 1)
    (hCP : rename e C.polynomial = imm ℚ (2 ^ 96) 576) :
    (2 : ℝ) ^ (48 : ℕ) ≤ SPFormula.smCost 576 * (C.size + N + 1 : ℕ) ^ 3 := by
  have hk : 4 * Nat.sqrt 576 ≤ 96 := by
    rw [natSqrt_576]
  have h := SPCircuit.two_rpow_sqrt_le_of_imm e (k := 96) hk le_rfl hC hCΔ hCP
  rwa [exponent_576_96, Real.rpow_natCast] at h

end CslibFrontierTests.Computability.Circuit.Arithmetic.SqrtDepthLowerBound
