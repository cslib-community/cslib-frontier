/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.HornSAT.Completeness

/-!
# Tests for `HornSAT` and `DualHornSAT` logspace `P`-completeness

Concrete boundary and client checks exercising `HornSAT.mcvToHornCNF` on accepting and rejecting
monotone circuits (including empty-input constant circuits, `and` gates, and `or` gates),
`DualHornSAT` polarity-flip transfer, and the logspace `P`-completeness headlines.
-/

namespace CslibFrontierTests.HornSATCompleteness

open Cslib.Circuits Cslib.Complexity Cslib.Logic.PL

/-- An accepting monotone circuit `(x₀ ∧ x₁) ∨ x₀` on `(true, false)` maps to a syntactically Horn
formula that is unsatisfiable (`∉ HornSAT`), while on `(false, true)` it maps to a satisfiable Horn
formula (`∈ HornSAT`). -/
example :
    let c : Circuit Monotone.signature 2 1 :=
      ⟨.gate (.gate .empty ⟨.and, ![.input 0, .input 1]⟩) ⟨.or, ![.gate 0, .input 0]⟩,
        fun _ => .gate 1⟩
    let xTrue : MonotoneCircuitValueInstance :=
      { arity := 2, circuit := c, input := ![true, false] }
    let xFalse : MonotoneCircuitValueInstance :=
      { arity := 2, circuit := c, input := ![false, true] }
    (HornSAT.mcvToHornCNF xTrue).IsHorn ∧
    HornSAT.solve (HornSAT.mcvToHornCNF xTrue) = false ∧
    HornSAT.mcvToHornCNF xTrue ∉ HornSAT ∧
    (HornSAT.mcvToHornCNF xFalse).IsHorn ∧
    HornSAT.solve (HornSAT.mcvToHornCNF xFalse) = true ∧
    HornSAT.mcvToHornCNF xFalse ∈ HornSAT := by
  intro c xTrue xFalse
  refine ⟨HornSAT.isHorn_mcvToHornCNF _, by decide, ?_,
    HornSAT.isHorn_mcvToHornCNF _, by decide, (HornSAT.solve_eq_true_iff _).mp (by decide)⟩
  intro h
  have ht : HornSAT.solve (HornSAT.mcvToHornCNF xTrue) = true := (HornSAT.solve_eq_true_iff _).mpr h
  have hf : HornSAT.solve (HornSAT.mcvToHornCNF xTrue) = false := by decide
  exact Bool.false_ne_true (hf.symm.trans ht)

/-- Empty-input constant-`false` monotone circuit boundary: `mcvToHornCNF` produces a satisfiable
Horn formula, and its polarity flip lies in `DualHornSAT`. -/
example :
    let c0 : Circuit Monotone.signature 0 1 :=
      ⟨.gate .empty ⟨.const false, Fin.elim0⟩, fun _ => .gate 0⟩
    let x0 : MonotoneCircuitValueInstance := { arity := 0, circuit := c0, input := Fin.elim0 }
    HornSAT.mcvToHornCNF x0 ∈ HornSAT ∧
    (HornSAT.mcvToHornCNF x0).flip ∈ DualHornSAT := by
  intro c0 x0
  have hsat : HornSAT.mcvToHornCNF x0 ∈ HornSAT := (HornSAT.solve_eq_true_iff _).mp (by decide)
  exact ⟨hsat, (DualHornSAT.solve_eq_true_iff _).mp (by
    simpa [DualHornSAT.solve, CNF.flip_flip] using (HornSAT.solve_eq_true_iff _).mpr hsat)⟩

/-- Client check for `HornSAT.logSpaceComplete`, `DualHornSAT.logSpaceComplete`, and `L`-collapse
equivalences. -/
example :
    LogSpaceComplete @P encCNF HornSAT ∧
    LogSpaceComplete @P encCNF DualHornSAT ∧
    (HornSAT ∈ @L _ encCNF ↔ DualHornSAT ∈ @L _ encCNF) :=
  ⟨HornSAT.logSpaceComplete, DualHornSAT.logSpaceComplete,
    HornSAT.mem_L_iff_forall_P_eq_L.trans DualHornSAT.mem_L_iff_forall_P_eq_L.symm⟩

end CslibFrontierTests.HornSATCompleteness
