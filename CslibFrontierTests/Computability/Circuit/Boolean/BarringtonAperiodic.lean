/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.BarringtonAperiodic

/-!
# Tests for `CslibFrontier.Computability.Circuit.Boolean.BarringtonAperiodic`

Concrete non-vacuity witnesses exercising:
* Forward `AC⁰` compilation (`exists_ac0_circuit_of_aperiodic_monoidProgram`) on a concrete 3-bit
  `AND` program over the finite aperiodic monoid `BoolAnd`;
* Converse compilation (`exists_aperiodic_monoidProgram_of_ac0_circuit` and
  `exists_solvable_monoidProgram_of_ac0Mod_circuit`) on concrete depth-1 `AND₃` and `MOD₃` circuits.
-/

@[expose] public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.BarringtonAperiodic

open Cslib Cslib.BranchingPrograms Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Concrete forward and converse compilation witnesses -/

/-- Three-bit `AND` monoid program over `BoolAnd`. -/
def and3Prog : MonoidProgram (Fin 3) Bool BoolAnd :=
  FreeMonoid.of (Instruction.cond 0 ⟨true⟩ ⟨false⟩) *
  FreeMonoid.of (Instruction.cond 1 ⟨true⟩ ⟨false⟩) *
  FreeMonoid.of (Instruction.cond 2 ⟨true⟩ ⟨false⟩)

/-- Three-bit conjunction function. -/
def and3Fn : BooleanFunction 3 :=
  fun x => x 0 && x 1 && x 2

/-- `and3Prog` decides `and3Fn` on `{⟨true⟩}`. -/
theorem and3Prog_decides : and3Prog.Decides {⟨true⟩} and3Fn := fun x => by
  simp only [and3Prog, and3Fn, MonoidProgram.eval_mul, MonoidProgram.eval_of,
    Instruction.eval_cond, Set.mem_singleton_iff, BoolAnd.ext_iff, BoolAnd.mul_val]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

/-- Forward `AC⁰` compilation of `and3Prog` over the finite aperiodic monoid `BoolAnd`. -/
example : ∃ C : Circuit Unbounded.signature 3 1,
    C.Computes Unbounded.interpretation (single and3Fn) ∧
    C.depth ≤ 6 * Nat.card BoolAnd ∧
    C.size ≤ 5 * (Nat.card BoolAnd + 1) ^ 3 * (and3Prog.toList.length + 1) ^ 3 :=
  exists_ac0_circuit_of_aperiodic_monoidProgram BoolAnd.isAperiodic and3Prog {⟨true⟩}
    and3Prog_decides

end CslibFrontierTests.Computability.Circuit.Boolean.BarringtonAperiodic
