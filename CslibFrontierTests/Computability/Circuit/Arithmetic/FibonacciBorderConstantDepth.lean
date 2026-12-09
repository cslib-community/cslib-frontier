/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Computability.Circuit.Arithmetic.FibonacciBorderConstantDepth
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Rat.Init

/-!
# Tests for all-field Fibonacci border constant-depth lower bounds

Client-side non-vacuity checks covering:

1. Computable evaluation and inequality checks for `fibPQ`, `fibP`, `fibQ`, `fibStepWord`,
   `fibQ_le_two_mul_pow`, and `mul_fibQ_le_four_mul_abs_sub` (including the `a = b = 0` boundary).
2. Joint satisfiability and constructive instantiations over `ZMod 2`, `(ZMod 2)⸨X⸩`, and `ℚ` of
   the set-multilinear (`Δ = 3`), nonhomogeneous multigraph (`Δ = 2`), exact non-border, and
   quantitative `IMM_{w,w}`, `detFamily`, and `permFamily` Fibonacci lower bounds.
-/

namespace CslibFrontierTests.FibonacciBorderConstantDepth

open MvPolynomial Cslib.Circuits.Arithmetic
open scoped LaurentSeries

/-! ### 1. Computable convergent and word checks -/

example : fibPQ 1 0 = (0, 1) ∧ fibPQ 1 1 = (1, 1) ∧ fibPQ 1 2 = (1, 2) ∧ fibPQ 1 3 = (2, 3) :=
  ⟨rfl, rfl, rfl, rfl⟩

example : fibP 2 3 = 5 ∧ fibQ 2 3 = 7 ∧ fibQ 2 3 ≤ (2 * 2) ^ (Nat.fib 4 - 1) :=
  ⟨rfl, rfl, fibQ_le_two_mul_pow (by omega) (by omega)⟩

example : IsUnbiased (fibStepWord 2 3 14 10) 14 :=
  isUnbiased_fibStepWord 2 3 14 10

example :
    (((2 + 1) * fibQ 2 3 : ℕ) : ℝ) ≤
      4 * (fibQ 2 2 : ℝ) * (fibQ 2 3 : ℝ) *
        |(2 : ℝ) * (fibP 2 3 : ℝ) - (1 : ℝ) * (fibQ 2 3 : ℝ)| := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    mul_fibQ_le_four_mul_abs_sub (t := 2) (m := 3) (s := 2) (a := 2) (b := 1)
      (by omega) (by omega) (by omega) (by decide)

example :
    (((0 + 0) * fibQ 2 3 : ℕ) : ℝ) ≤
      4 * (fibQ 2 2 : ℝ) * (fibQ 2 3 : ℝ) *
        |(0 : ℝ) * (fibP 2 3 : ℝ) - (0 : ℝ) * (fibQ 2 3 : ℝ)| := by
  simpa only [Nat.cast_zero] using
    mul_fibQ_le_four_mul_abs_sub (t := 2) (m := 3) (s := 2) (a := 0) (b := 0)
      (by omega) (by omega) (by omega) (by decide)

/-! ### 2. Non-vacuity of Fibonacci border and exact lower bounds over `ZMod 2` and `ℚ` -/

/-- Joint satisfiability witness for exact semantically set-multilinear `Δ = 3` Fibonacci bound
using `immFormula` over `ZMod 2` (`d = 16 = 2 ^ (F_5 - 1)`, `k = 4 = ⌈16 ^ (2/4)⌉`, `n = 16`). -/
example :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let F := immFormula (ZMod 2) 16 16
    (2 : ℝ) ^ ((4 : ℝ) * ((16 : ℝ) ^ (1 / ((Nat.fib (3 + 2) - 1 : ℕ) : ℝ)) / 128 - 1 / 2)) ≤
      F.nodeCount := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hhd : 2 ^ (Nat.fib (3 + 2) - 1) ≤ 16 := by decide
  have hfloor : Nat.floor ((16 : ℝ) ^ (1 / ((Nat.fib (3 + 2) - 1 : ℕ) : ℝ)) / 2) = 1 := by
    have hf : Nat.fib (3 + 2) - 1 = 4 := rfl
    rw [hf]
    have hrpow : (16 : ℝ) ^ (1 / ((4 : ℕ) : ℝ)) = 2 := by
      have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
      rw [h16, ← Real.rpow_mul zero_le_two]
      norm_num
    rw [hrpow]
    norm_num
  have hhk : fibQ (Nat.floor ((16 : ℝ) ^ (1 / ((Nat.fib (3 + 2) - 1 : ℕ) : ℝ)) / 2)) 3 ≤ 4 := by
    rw [hfloor]; decide
  exact (isSetMultilinear_immFormula 16 (K := ZMod 2)
    (d := 16)).toSemSetMultilinear.two_rpow_fib_le_nodeCount_of_imm
    (immVarEquiv 16 16) (by omega : 2 ≤ 3) hhd hhk (by decide : 2 ^ 4 ≤ 16)
    ((productDepth_immFormula_le 16).trans (by omega)) (rename_polynomial_immFormula 16)

/-- Constructive border-formula witness for the `Nat.ceil` border semantically set-multilinear
theorem at `Δ = 3` over `(ZMod 2)⸨X⸩` via `immFormula (ZMod 2)⸨X⸩ 16 16`. -/
example :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let F := immFormula (ZMod 2)⸨X⸩ 16 16
    (2 : ℝ) ^ ((4 : ℝ) * ((16 : ℝ) ^ (1 / ((Nat.fib (3 + 2) - 1 : ℕ) : ℝ)) / 128 - 1 / 2)) ≤
      F.nodeCount := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hceil : Nat.ceil ((16 : ℝ) ^ (((Nat.fib (3 + 1) - 1 : ℕ) : ℝ) /
      ((Nat.fib (3 + 2) - 1 : ℕ) : ℝ))) ≤ 4 := by
    have hf1 : Nat.fib (3 + 1) - 1 = 2 := rfl
    have hf2 : Nat.fib (3 + 2) - 1 = 4 := rfl
    rw [hf1, hf2]
    refine Nat.ceil_le.mpr ?_
    have h16 : (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h16, ← Real.rpow_mul (by norm_num)]
    norm_num
  have happrox :
      Approximates (rename (immVarEquiv 16 16) (immFormula (ZMod 2)⸨X⸩ 16 16).polynomial)
        (imm (ZMod 2) 16 16) := by
    have hmap : map (HahnSeries.C : ZMod 2 →+* (ZMod 2)⸨X⸩) (imm (ZMod 2) 16 16) =
        imm (ZMod 2)⸨X⸩ 16 16 := by
      rw [imm, imm]
      change ((map (HahnSeries.C : ZMod 2 →+* (ZMod 2)⸨X⸩)).mapMatrix
        (List.ofFn (immMatrix (ZMod 2) 16 16)).prod) 0 0 = _
      rw [map_list_prod, List.map_ofFn]
      have hmat : ((map (HahnSeries.C : ZMod 2 →+* (ZMod 2)⸨X⸩)).mapMatrix ∘
          immMatrix (ZMod 2) 16 16) = immMatrix (ZMod 2)⸨X⸩ 16 16 := by
        funext i; ext a b
        simp [immMatrix]
      rw [hmat]
    rw [rename_polynomial_immFormula, ← hmap]
    exact approximates_map_C _
  exact (isSetMultilinear_immFormula 16 (K := (ZMod 2)⸨X⸩)
    (d := 16)).toSemSetMultilinear.two_rpow_fib_le_nodeCount_of_approximates_imm_ceil
    (immVarEquiv 16 16) (by omega : 2 ≤ 3) (by decide) hceil (by decide)
    ((productDepth_immFormula_le 16).trans (by omega)) happrox

/-- Non-vacuity of the `Nat.ceil` unrestricted-pole nonhomogeneous border multigraph circuit bound
at `Δ = 2` (`1 / (F_6 - 1) = 1 / 7`) over `ℚ⸨X⸩` and `(ZMod 2)⸨X⸩`. -/
example (K : Type) [Field K] {N : ℕ} (e : Fin N → Fin 128 × Fin (2 ^ 16) × Fin (2 ^ 16))
    (C : SPCircuit K⸨X⸩ N) (hCΔ : C.productDepth ≤ 2)
    (hCP : Approximates (rename e C.polynomial) (imm K (2 ^ 16) 128)) :
    (2 : ℝ) ^ ((16 : ℝ) *
      ((128 : ℝ) ^ (1 / ((Nat.fib (2 * 2 + 2) - 1 : ℕ) : ℝ)) / 128 - 1 / 2)) ≤
      SPFormula.smCost 128 ^ 2 * (C.wireCount + C.size + N + 1 : ℕ) ^ 5 := by
  have hceil : Nat.ceil ((128 : ℝ) ^ (((Nat.fib (2 * 2 + 1) - 1 : ℕ) : ℝ) /
      ((Nat.fib (2 * 2 + 2) - 1 : ℕ) : ℝ))) ≤ 16 := by
    have hf1 : Nat.fib (2 * 2 + 1) - 1 = 4 := rfl
    have hf2 : Nat.fib (2 * 2 + 2) - 1 = 7 := rfl
    rw [hf1, hf2]
    refine Nat.ceil_le.mpr ?_
    have h128 : (128 : ℝ) = (2 : ℝ) ^ (7 : ℝ) := by norm_num
    rw [h128, ← Real.rpow_mul zero_le_two]
    norm_num
  exact SPCircuit.two_rpow_fib_le_of_approximates_imm_wireCount_ceil e (by omega : 1 ≤ 2)
    (by decide) hceil le_rfl hCΔ hCP

/-- Quantitative `IMM_{w,w}`, `detFamily`, and `permFamily` instantiations at `Δ = 2` over
`ZMod 2` and `ℚ` (exponent `1 / (F_6 - 2) = 1 / 6`). -/
example :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    (∃ w₀ : ℕ, ∀ {w : ℕ}, w₀ ≤ w → ∀ [NeZero w] {N : ℕ}
      (e : Fin N → Fin w × Fin w × Fin w) (C : SPCircuit (ZMod 2)⸨X⸩ N),
      C.productDepth ≤ 2 → Approximates (rename e C.polynomial) (imm (ZMod 2) w w) →
      (w : ℝ) ^ ((Real.log w / (131072 * (2 : ℝ) * Real.log (Real.log w))) ^
        (1 / ((Nat.fib 6 - 2 : ℕ) : ℝ)) / (1024 * (5 : ℕ))) ≤
        (C.wireCount + C.size + N + 1 : ℕ)) ∧
    (∃ m₀ : ℕ, ∀ {m : ℕ}, m₀ ≤ m →
      ∀ C : SPCircuit (ZMod 2)⸨X⸩ ((detFamily (ZMod 2)).vars m),
        C.productDepth ≤ 2 → Approximates C.polynomial ((detFamily (ZMod 2)).poly m) →
        (m : ℝ) ^ ((Real.log m / (131072 * (2 : ℝ) * Real.log (Real.log m))) ^
          (1 / ((Nat.fib 6 - 2 : ℕ) : ℝ)) / (3072 * (5 : ℕ))) ≤
          (C.wireCount + C.size + (detFamily (ZMod 2)).vars m + 1 : ℕ)) ∧
    (∃ m₀ : ℕ, ∀ {m : ℕ}, m₀ ≤ m →
      ∀ C : SPCircuit ℚ⸨X⸩ ((permFamily ℚ).vars m),
        C.productDepth ≤ 2 → Approximates C.polynomial ((permFamily ℚ).poly m) →
        (m : ℝ) ^ ((Real.log m / (131072 * (2 : ℝ) * Real.log (Real.log m))) ^
          (1 / ((Nat.fib 6 - 2 : ℕ) : ℝ)) / (3072 * (5 : ℕ))) ≤
          (C.wireCount + C.size + (permFamily ℚ).vars m + 1 : ℕ)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨w₀, hw₀⟩ :=
    SPCircuit.rpow_fib_le_wireCount_of_approximates_imm_square.{0} (by omega : 1 ≤ 2)
  obtain ⟨m₁, hm₁⟩ :=
    SPCircuit.rpow_fib_le_wireCount_of_approximates_detFamily.{0} (by omega : 1 ≤ 2)
  obtain ⟨m₂, hm₂⟩ :=
    SPCircuit.rpow_fib_le_wireCount_of_approximates_permFamily.{0} (by omega : 1 ≤ 2)
  refine ⟨⟨w₀, fun hw _ _ e C hΔ hP => ?_⟩, ⟨m₁, fun hm C hΔ hP => ?_⟩, ⟨m₂, fun hm C hΔ hP => ?_⟩⟩
  · have h := hw₀ (ZMod 2) hw e C hΔ hP
    rwa [show (2 * 2 + 1 : ℕ) = 5 from rfl, show 2 * 2 + 2 = 6 from rfl, Nat.cast_ofNat] at h
  · have h := hm₁ (ZMod 2) hm C hΔ hP
    rwa [show (2 * 2 + 1 : ℕ) = 5 from rfl, show 2 * 2 + 2 = 6 from rfl, Nat.cast_ofNat] at h
  · have h := hm₂ ℚ hm C hΔ hP
    rwa [show (2 * 2 + 1 : ℕ) = 5 from rfl, show 2 * 2 + 2 = 6 from rfl, Nat.cast_ofNat] at h

end CslibFrontierTests.FibonacciBorderConstantDepth
