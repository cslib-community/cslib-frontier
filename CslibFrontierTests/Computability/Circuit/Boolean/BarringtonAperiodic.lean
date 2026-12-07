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

Concrete non-vacuity witnesses and `#print axioms` guards exercising:
* Aperiodicity and solvability witnesses (`BoolAnd`, `AperiodicResetMonoid 0/1/2`,
  `SolvableResetMonoid 3 2`) and strict separations (`not_isAperiodic_zmod_two`,
  `not_isSolvableMonoid_perm_five`);
* Concrete Green's relation / `H`-class triviality and forward `AC⁰` compilation
  (`exists_ac0_circuit_of_aperiodic_monoidProgram`) on a 3-bit `AND` program over `BoolAnd`;
* Concrete converse compilation (`exists_aperiodic_monoidProgram_of_ac0_circuit` and
  `exists_solvable_monoidProgram_of_ac0Mod_circuit`) on concrete depth-1 `AND₃` and `MOD₃` circuits;
* Class-level headlines (`AC0_eq_iUnion_polyLength_aperiodic`,
  `ACC0_subset_iUnion_polyLength_solvable`, `parity_notMem_polyLength_of_isAperiodic`,
  `majority_notMem_polyLength_of_isAperiodic`, `exists_mem_P_notMem_polyLength_of_isAperiodic`);
* `#guard_msgs in #print axioms` verifying strictly standard Lean axioms
  (`[propext, Classical.choice, Quot.sound]`).
-/

@[expose] public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.BarringtonAperiodic

open Cslib Cslib.BranchingPrograms Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Algebraic non-vacuity and separation witnesses -/

example : IsAperiodicMonoid (AperiodicResetMonoid 0) :=
  isAperiodic_aperiodicResetMonoid 0

example : IsAperiodicMonoid (AperiodicResetMonoid 2) :=
  isAperiodic_aperiodicResetMonoid 2

example : IsSolvableMonoid (AperiodicResetMonoid 2) :=
  isSolvableMonoid_of_isAperiodic (isAperiodic_aperiodicResetMonoid 2)

example : IsSolvableMonoid (SolvableResetMonoid 3 2) :=
  isSolvable_solvableResetMonoid 3 2

example : IsSolvableMonoid (Multiplicative (ZMod 2)) ∧
    ¬ IsAperiodicMonoid (Multiplicative (ZMod 2)) :=
  ⟨isSolvableMonoid_iff_isSolvable.2 inferInstance, not_isAperiodic_zmod_two⟩

example : ¬ IsSolvableMonoid (Equiv.Perm (Fin 5)) :=
  not_isSolvableMonoid_perm_five

/-! ### Concrete forward and converse compilation witnesses -/

@[nolint docBlame]
def and3Prog : MonoidProgram (Fin 3) Bool BoolAnd :=
  FreeMonoid.of (Instruction.cond 0 ⟨true⟩ ⟨false⟩) *
  FreeMonoid.of (Instruction.cond 1 ⟨true⟩ ⟨false⟩) *
  FreeMonoid.of (Instruction.cond 2 ⟨true⟩ ⟨false⟩)

@[nolint docBlame]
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

@[nolint docBlame]
def and3Circuit : Circuit Unbounded.signature 3 1 :=
  Circuit.oneGate (Unbounded.Op.and 3) id

example : ∃ (P : MonoidProgram (Fin 3) Bool (AperiodicResetMonoid 1))
    (S : Set (AperiodicResetMonoid 1)),
    P.Decides S (fun x => and3Circuit.eval Unbounded.interpretation x 0) ∧
    P.toList.length ≤ (3 + and3Circuit.size + 2) ^ (1 + 1) :=
  exists_aperiodic_monoidProgram_of_ac0_circuit and3Circuit
    (by simp only [and3Circuit, Circuit.depth_oneGate, le_rfl])

@[nolint docBlame]
def mod3Circuit : Circuit Unbounded.extSignature 4 1 :=
  Circuit.oneGate (Unbounded.ExtOp.gate 4) id

example : ∃ (P : MonoidProgram (Fin 4) Bool (SolvableResetMonoid 3 1))
    (S : Set (SolvableResetMonoid 3 1)),
    P.Decides S (fun x => mod3Circuit.eval (Unbounded.extInterpretation (modGate 3)) x 0) ∧
    P.toList.length ≤ (4 + mod3Circuit.size + 2) ^ (1 + 1) :=
  exists_solvable_monoidProgram_of_ac0Mod_circuit (q := 3) (by decide) mod3Circuit
    (by simp only [mod3Circuit, Circuit.depth_oneGate, le_rfl])

/-- Concrete language membership: `MOD₃` lies in `PolyLength` over a finite solvable monoid. -/
example : ∃ (M : Type) (_ : Monoid M) (_ : Finite M),
    IsSolvableMonoid M ∧ Language.ofSlices (modGate 3) ∈ PolyLength Bool M :=
  exists_solvableMonoid_polyLength_of_mem_AC0Mod (modGate_mem_AC0Mod 3)

/-- Unconditional lower bounds against `AperiodicResetMonoid 3`. -/
example : Language.ofSlices parity ∉ PolyLength Bool (AperiodicResetMonoid 3) :=
  parity_notMem_polyLength_of_isAperiodic (isAperiodic_aperiodicResetMonoid 3)

example : Language.ofSlices majority ∉ PolyLength Bool (AperiodicResetMonoid 3) :=
  majority_notMem_polyLength_of_isAperiodic (isAperiodic_aperiodicResetMonoid 3)

/-! ### Axiom audit guards -/

/-- info: 'Cslib.BranchingPrograms.green_left_eq_of_ideal_eq_and_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BranchingPrograms.green_left_eq_of_ideal_eq_and_dvd

/--
info: 'Cslib.BranchingPrograms.hClass_subsingleton_of_isAperiodic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BranchingPrograms.hClass_subsingleton_of_isAperiodic

/-- info: 'Cslib.BranchingPrograms.isAperiodic_aperiodicResetMonoid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BranchingPrograms.isAperiodic_aperiodicResetMonoid

/-- info: 'Cslib.BranchingPrograms.isSolvable_solvableResetMonoid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BranchingPrograms.isSolvable_solvableResetMonoid

/-- info: 'Cslib.Circuits.Boolean.exists_ac0_circuit_of_aperiodic_monoidProgram' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Boolean.exists_ac0_circuit_of_aperiodic_monoidProgram

/-- info: 'Cslib.Circuits.Boolean.polyLength_aperiodic_subset_AC0' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Boolean.polyLength_aperiodic_subset_AC0

/-- info: 'Cslib.Circuits.Boolean.exists_aperiodic_monoidProgram_of_ac0_circuit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Boolean.exists_aperiodic_monoidProgram_of_ac0_circuit

/-- info: 'Cslib.Circuits.Boolean.AC0_eq_iUnion_polyLength_aperiodic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Boolean.AC0_eq_iUnion_polyLength_aperiodic

/-- info: 'Cslib.Circuits.Boolean.exists_solvable_monoidProgram_of_ac0Mod_circuit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Boolean.exists_solvable_monoidProgram_of_ac0Mod_circuit

/-- info: 'Cslib.Circuits.Boolean.exists_solvableMonoid_polyLength_of_mem_AC0Mod' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Boolean.exists_solvableMonoid_polyLength_of_mem_AC0Mod

/-- info: 'Cslib.Circuits.Boolean.ACC0_subset_iUnion_polyLength_solvable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Boolean.ACC0_subset_iUnion_polyLength_solvable

/-- info: 'Cslib.Circuits.Boolean.parity_notMem_polyLength_of_isAperiodic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Boolean.parity_notMem_polyLength_of_isAperiodic

/-- info: 'Cslib.Circuits.Boolean.majority_notMem_polyLength_of_isAperiodic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Boolean.majority_notMem_polyLength_of_isAperiodic

/-- info: 'Cslib.Circuits.Boolean.exists_mem_P_notMem_polyLength_of_isAperiodic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Boolean.exists_mem_P_notMem_polyLength_of_isAperiodic

end CslibFrontierTests.Computability.Circuit.Boolean.BarringtonAperiodic
