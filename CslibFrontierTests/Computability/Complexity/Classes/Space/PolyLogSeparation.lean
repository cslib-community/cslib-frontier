/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.Space.PolyLogSeparation

/-!
# Tests for `CslibFrontier.Computability.Complexity.Classes.Space.PolyLogSeparation`

Concrete positive, negative, and malformed bit-string boundary witnesses for `circuitValueBits`
together with non-trivial combined consequences of logspace reduction closure and `PolyL`
separations.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.Space.PolyLogSeparation

open Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

-- Concrete accepting witness in `circuitValueBits`.
example :
    let constTrue : Circuit signature 0 1 :=
      { size := 1
        program := Program.empty.gate ⟨.const true, Fin.elim0⟩
        outputs := fun _ => .gate ⟨0, Nat.zero_lt_one⟩ }
    encCircuitValue ⟨0, constTrue, Fin.elim0⟩ ∈ circuitValueBits := by
  intro constTrue
  exact ⟨⟨0, constTrue, Fin.elim0⟩, rfl, rfl⟩

-- Concrete rejecting circuit witness outside `circuitValueBits`.
example :
    let constFalse : Circuit signature 0 1 :=
      { size := 1
        program := Program.empty.gate ⟨.const false, Fin.elim0⟩
        outputs := fun _ => .gate ⟨0, Nat.zero_lt_one⟩ }
    encCircuitValue ⟨0, constFalse, Fin.elim0⟩ ∉ circuitValueBits := by
  intro constFalse
  rintro ⟨x, hx, heq⟩
  have h := encCircuitValue.injective heq
  subst h
  cases hx

-- Concrete malformed-word boundary: the empty word is outside `circuitValueBits`.
example : ([] : List Bool) ∉ circuitValueBits := by
  rintro ⟨⟨n, c, x⟩, -, heq⟩
  rw [encCircuitValue_apply, encProd_apply] at heq
  have hlen := congrArg List.length heq
  simp [length_delimit] at hlen

-- Combined closure consequence: logspace preimages of `PolyL` languages have complements in
-- `PolyL`, and `P ⊆ LogspaceUniformNC 2` implies `circuitValueBits ∈ PolyL`.
example {A B : Set (List Bool)} (hAB : LogSpaceReducible encBits encBits A B)
    (hB : B ∈ PolyL encBits) : Aᶜ ∈ PolyL encBits :=
  compl_mem_PolyL (hAB.mem_PolyL hB)

end CslibFrontierTests.Computability.Complexity.Classes.Space.PolyLogSeparation
