/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.LogarithmicTimeHierarchy.Pow2SipserMachine

/-!
# Tests for `Pow2SipserMachine` and `AlternatingLogTime`

Concrete boundary and evaluation witnesses for `pow2SipserSlice`, `pow2SipserLang`,
`exists_machine_pow2SipserLang`, and the `BoundedAltLogTime_eq_LH` characterization.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.LogarithmicTimeHierarchy.Pow2Sipser

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-- Depth-1 (`D = 1, k = 1, n = 2`) computes 2-input OR; depth-2 (`D = 2, k = 1, n = 4`)
computes `(x₀ ∧ x₁) ∨ (x₂ ∧ x₃)`. -/
example :
    pow2SipserSlice 1 2 ![false, false] = false ∧
    pow2SipserSlice 1 2 ![false, true] = true ∧
    pow2SipserSlice 1 2 ![true, false] = true ∧
    pow2SipserSlice 2 4 ![true, true, false, false] = true ∧
    pow2SipserSlice 2 4 ![false, false, true, true] = true ∧
    pow2SipserSlice 2 4 ![true, false, true, false] = false ∧
    pow2SipserSlice 2 4 ![false, true, false, true] = false := by
  decide

/-- Non-canonical input lengths and the degenerate depth `D = 0` all evaluate to `false`. -/
example :
    pow2SipserSlice 1 0 Fin.elim0 = false ∧
    pow2SipserSlice 1 1 ![true] = false ∧
    pow2SipserSlice 1 3 ![true, true, true] = false ∧
    pow2SipserSlice 2 2 ![true, true] = false ∧
    pow2SipserSlice 0 2 ![true, true] = false := by
  decide

/-- Concrete membership and non-membership witnesses for `pow2SipserLang 2`. -/
example :
    [true, true, false, false] ∈ pow2SipserLang 2 ∧
    [true, false, true, false] ∉ pow2SipserLang 2 ∧
    [true, true, true] ∉ pow2SipserLang 2 := by
  have h1 : [true, true, false, false] = List.ofFn ![true, true, false, false] := by decide
  have h2 : [true, false, true, false] = List.ofFn ![true, false, true, false] := by decide
  have h3 : [true, true, true] = List.ofFn ![true, true, true] := by decide
  rw [h1, h2, h3]
  simp only [← Language.slice_eq_true_iff, pow2SipserLang, Language.slice_ofSlices]
  decide

/-- Combining `exists_machine_pow2SipserLang` with `BoundedAltLogTime_eq_LH` places every
power-of-two Sipser language `pow2SipserLang D` (`D ≥ 1`) in `LH encBits`, and yields a concrete
non-universal-start machine witness with at most `D - 1` alternations. -/
example {D : ℕ} (hD : 1 ≤ D) :
    (pow2SipserLang D : Set (List Bool)) ∈ BoundedAltLogTime encBits ∧
    (pow2SipserLang D : Set (List Bool)) ∈ LH encBits := by
  obtain ⟨k, State, hFin, M, c₁, c₂, _, hDec⟩ := exists_machine_pow2SipserLang hD
  have hmem : (pow2SipserLang D : Set (List Bool)) ∈ BoundedAltLogTime encBits :=
    ⟨k, State, hFin, M, c₁, c₂, D - 1, hDec⟩
  exact ⟨hmem, (BoundedAltLogTime_eq_LH encBits) ▸ hmem⟩

end CslibFrontierTests.Computability.Complexity.Classes.LogarithmicTimeHierarchy.Pow2Sipser
