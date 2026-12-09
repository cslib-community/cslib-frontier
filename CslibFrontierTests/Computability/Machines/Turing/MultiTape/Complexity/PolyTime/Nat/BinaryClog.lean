/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryClog
import CslibFrontier.Tactic.PolyTime

/-! # Clients and boundary checks for polynomial-time base-two ceiling logarithm -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Concrete boundary values of `Nat.clog 2` at `0`, `1`, powers of two, and successors of powers
of two, plus their binary and unary encoding lengths. -/
example :
    Nat.clog 2 0 = 0 ∧ Nat.clog 2 1 = 0 ∧ Nat.clog 2 2 = 1 ∧
      Nat.clog 2 3 = 2 ∧ Nat.clog 2 4 = 2 ∧ Nat.clog 2 5 = 3 ∧
      Nat.clog 2 1024 = 10 ∧ Nat.clog 2 1025 = 11 ∧
      (encUnary (Nat.clog 2 1024)).length = 10 ∧
      (encNat (Nat.clog 2 1025)).length = 4 := by
  decide

/-- Concrete boundary values of the comparison `decide (j < 2 ^ L)` at `L = 0`, `j = 2 ^ L - 1`,
and `j = 2 ^ L`. -/
example :
    decide (0 < 2 ^ 0) = true ∧ decide (1 < 2 ^ 0) = false ∧
      decide (7 < 2 ^ 3) = true ∧ decide (8 < 2 ^ 3) = false ∧
      decide (1023 < 2 ^ 10) = true ∧ decide (1024 < 2 ^ 10) = false := by
  decide

/-- `fun_prop` synthesizes `BinaryClog.clog_two` and composes it with `binary_two_pow`. -/
example : ComputableInPolyTime (fun n : ℕ => 2 ^ Nat.clog 2 n) encNat encNat := by
  fun_prop

/-- `fun_prop` synthesizes iterated binary-output `Nat.clog 2` and sums inside `Nat.clog 2`. -/
example :
    ComputableInPolyTime (fun n : ℕ => Nat.clog 2 (Nat.clog 2 n)) encNat encNat ∧
      ComputableInPolyTime (fun p : ℕ × ℕ => Nat.clog 2 (p.1 + p.2))
        (encProd encNat encNat) encNat :=
  ⟨by fun_prop, by fun_prop⟩

/-- `polytime` uses the `@[program_certificate]` registrations for `clog_two_nat` and
`clog_two_nat'`. -/
example : ComputableInPolyTime (fun n : ℕ => Nat.clog 2 (Nat.clog 2 n + 1)) encNat encNat := by
  polytime

/-- `fun_prop` synthesizes `BinaryClog.unary_lt_two_pow'` on unary inputs with shifted
exponent and operand. -/
example :
    ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 + 1 < 2 ^ (p.2 + 2)))
      (encProd encUnary encUnary) encBool := by
  fun_prop
