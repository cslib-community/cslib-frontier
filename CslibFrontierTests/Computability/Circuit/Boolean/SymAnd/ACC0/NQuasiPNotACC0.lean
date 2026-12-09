/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.NQuasiPNotACC0
import Mathlib.Tactic.ByContra

/-!
# Tests for the `NQuasiP` lower bound against quasi-polynomial-size `ACC⁰`

The theorem gives a single language of `NQuasiP` that defeats every depth and modulus at once.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.SymAnd.ACC0.NQuasiPNotACC0

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open _root_.Turing _root_.Turing.MultiTapeTM

/-- One language of `NQuasiP`, for all depths `d`, moduli `m ≥ 2` and constants `c`, has no
circuit family of size `2 ^ (c (log₂ n + 1) ^ 2)`, which is quasi-polynomial in `n`. -/
example : ∃ L : Language Bool, (L : Set (List Bool)) ∈ NQuasiP encBits ∧
    ∀ m d c : ℕ, 2 ≤ m → ¬ ∀ n, ∃ C : Circuit Unbounded.extSignature n 1,
      C.Computes (Unbounded.extInterpretation (modGate m)) (single (L.slice n)) ∧
      C.depth ≤ d ∧ C.size ≤ 2 ^ (c * (Nat.log 2 n + 1) ^ 2) := by
  by_contra h
  refine SymAnd.not_forall_NQuasiP_quasiPoly_ACC0 2 fun L hL => ?_
  by_contra h'
  exact h ⟨L, hL, fun m d c hm hC => h' ⟨m, d, c, hm, hC⟩⟩

end CslibFrontierTests.Computability.Circuit.Boolean.SymAnd.ACC0.NQuasiPNotACC0
