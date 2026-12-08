/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Circuit.Arithmetic.ConstantDepthAllFields
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic

/-!
# Tests for `ConstantDepthAllFields`

Concrete non-vacuity witnesses and positive-characteristic (`ZMod 2`, `ZMod 3`, `ZMod 5`) plus
characteristic-zero (`ℚ`) instantiations for `SPCircuit.wireCount`,
`SPCircuit.nodeCount_toSPFormula_le_wireCount`, `SPCircuit.exists_isSimple_det`,
`SPCircuit.exists_isSimple_perm`, `growingDepth`, and the field-uniform superpolynomial lower
bounds for `IMM_{n, d(n)}`, `IMM_{n, n}`, `detFamily`, and `permFamily`.
-/

-- Regression tests intentionally export no declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.ConstantDepthAllFields

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial Filter

/-! ### Non-simple multigraph circuit and `SPCircuit.wireCount` over `ZMod 3` -/

/-- A non-simple `SPCircuit` over `ZMod 3` computing `x₀ ^ 2` via parallel input wires. -/
private def sqZ3 : SPCircuit (ZMod 3) 1 :=
  ⟨(Program.empty.gate ⟨SigmaPiOp.mul 2, ![Wire.input 0, Wire.input 0]⟩ :
    Program (sigmaPiSignature (ZMod 3)) 1 1), fun _ => Wire.gate 0⟩

example : ¬ sqZ3.IsSimple := fun h => by
  have h01 := h ⟨0, Nat.one_pos⟩ 2 rfl (a₁ := ⟨0, Nat.two_pos⟩) (a₂ := ⟨1, Nat.one_lt_two⟩) rfl
  exact absurd (Fin.val_eq_of_eq h01) (by decide)

private theorem wireCount_sqZ3 : sqZ3.wireCount = 2 := by
  rw [SPCircuit.wireCount]
  change ∑ k : Fin 1, SigmaPiOp.arity (sqZ3.program.lines k).op = 2
  rw [Fin.sum_univ_one]
  rfl

example : sqZ3.toSPFormula.nodeCount ≤ (2 + 1 + 1 + 1) ^ (2 * sqZ3.productDepth + 1) := by
  have hs : sqZ3.size = 1 := rfl
  simpa only [wireCount_sqZ3, hs] using SPCircuit.nodeCount_toSPFormula_le_wireCount sqZ3

/-! ### Non-vacuity witnesses across characteristics (`ZMod 2`, `ZMod 3`, `ℚ`) -/

example : ∃ C : SPCircuit (ZMod 2) ((detFamily (ZMod 2)).vars 3),
    C.IsSimple ∧ C.productDepth ≤ 1 ∧ C.polynomial = (detFamily (ZMod 2)).poly 3 :=
  SPCircuit.exists_isSimple_det (ZMod 2) 3

example : ∃ C : SPCircuit ℚ ((detFamily ℚ).vars 3),
    C.IsSimple ∧ C.productDepth ≤ 1 ∧ C.polynomial = (detFamily ℚ).poly 3 :=
  SPCircuit.exists_isSimple_det ℚ 3

example : ∃ C : SPCircuit (ZMod 2) ((permFamily (ZMod 2)).vars 3),
    C.IsSimple ∧ C.productDepth ≤ 1 ∧ C.polynomial = (permFamily (ZMod 2)).poly 3 :=
  SPCircuit.exists_isSimple_perm (ZMod 2) 3

example : ∃ C : SPCircuit (ZMod 3) ((permFamily (ZMod 3)).vars 3),
    C.IsSimple ∧ C.productDepth ≤ 1 ∧ C.polynomial = (permFamily (ZMod 3)).poly 3 :=
  SPCircuit.exists_isSimple_perm (ZMod 3) 3

/-! ### Field-uniform positive-characteristic and characteristic-zero instantiations -/

/-- A single field-uniform threshold `m₀` yields superpolynomial growing-depth determinant lower
bounds simultaneously over `ZMod 2`, `ZMod 3`, `ZMod 5`, and `ℚ`. -/
example (c : ℕ) : ∃ m₀ : ℕ, ∀ {m : ℕ}, m₀ ≤ m →
    (∀ C : SPCircuit (ZMod 2) ((detFamily (ZMod 2)).vars m),
      C.productDepth ≤ growingDepth m → C.polynomial = (detFamily (ZMod 2)).poly m →
      m ^ c < C.wireCount + C.size) ∧
    (∀ C : SPCircuit (ZMod 3) ((detFamily (ZMod 3)).vars m),
      C.productDepth ≤ growingDepth m → C.polynomial = (detFamily (ZMod 3)).poly m →
      m ^ c < C.wireCount + C.size) ∧
    (∀ C : SPCircuit (ZMod 5) ((detFamily (ZMod 5)).vars m),
      C.productDepth ≤ growingDepth m → C.polynomial = (detFamily (ZMod 5)).poly m →
      m ^ c < C.wireCount + C.size) ∧
    (∀ C : SPCircuit ℚ ((detFamily ℚ).vars m),
      C.productDepth ≤ growingDepth m → C.polynomial = (detFamily ℚ).poly m →
      m ^ c < C.wireCount + C.size) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨m₀, hm₀⟩ := SPCircuit.exists_forall_pow_lt_wireCount_of_detFamily_growing_depth.{0} c
  exact ⟨m₀, fun hm => ⟨hm₀ (ZMod 2) hm, hm₀ (ZMod 3) hm, hm₀ (ZMod 5) hm, hm₀ ℚ hm⟩⟩

/-- Simultaneous positive-characteristic (`ZMod 2`, `ZMod 3`) and characteristic-zero (`ℚ`)
permanent lower bounds at constant product-depth without `SPCircuit.IsSimple`. -/
example (Δ c : ℕ) : ∃ m₀ : ℕ, ∀ {m : ℕ}, m₀ ≤ m →
    (∀ C : SPCircuit (ZMod 2) ((permFamily (ZMod 2)).vars m),
      C.productDepth ≤ Δ → C.polynomial = (permFamily (ZMod 2)).poly m →
      m ^ c < C.wireCount + C.size) ∧
    (∀ C : SPCircuit (ZMod 3) ((permFamily (ZMod 3)).vars m),
      C.productDepth ≤ Δ → C.polynomial = (permFamily (ZMod 3)).poly m →
      m ^ c < C.wireCount + C.size) ∧
    (∀ C : SPCircuit ℚ ((permFamily ℚ).vars m),
      C.productDepth ≤ Δ → C.polynomial = (permFamily ℚ).poly m →
      m ^ c < C.wireCount + C.size) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨m₀, hm₀⟩ := SPCircuit.exists_forall_pow_lt_wireCount_of_permFamily.{0} Δ c
  exact ⟨m₀, fun hm => ⟨hm₀ (ZMod 2) hm, hm₀ (ZMod 3) hm, hm₀ ℚ hm⟩⟩

/-- Canonical square `IMM_{n,n}` growing-depth lower bound instantiated simultaneously over `ZMod 2`
and `ℚ`. -/
example (c : ℕ) : ∃ n₀ : ℕ, ∀ {n : ℕ}, n₀ ≤ n → ∀ [NeZero n] {N : ℕ}
    (e : Fin N ≃ Fin n × Fin n × Fin n),
    (∀ C : SPCircuit (ZMod 2) N,
      C.productDepth ≤ growingDepth n → rename e C.polynomial = imm (ZMod 2) n n →
      n ^ c < C.wireCount + C.size) ∧
    (∀ C : SPCircuit ℚ N,
      C.productDepth ≤ growingDepth n → rename e C.polynomial = imm ℚ n n →
      n ^ c < C.wireCount + C.size) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n₀, hn₀⟩ := SPCircuit.exists_forall_pow_lt_wireCount_of_imm_square_growing_depth.{0} c
  exact ⟨n₀, fun hn _ _ e => ⟨hn₀ (ZMod 2) hn e, hn₀ ℚ hn e⟩⟩

end CslibFrontierTests.Computability.Circuit.Arithmetic.ConstantDepthAllFields
