/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: local-only (tests)
import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.ChanWilliamsCore
import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.ChanWilliamsArith
import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.ChanWilliamsPrimitives
import CslibFrontier.Foundations.FieldTheory.Finite.Trinomial
/-! # Finite witness and axiom tests for Chan-Williams OV core and primitives (Slice 1/3) -/
set_option linter.privateModule false
namespace CslibFrontierTests.Algorithms.WordRAM.OrthogonalVectors.ChanWilliamsPrimitives
open Cslib.Algorithms.WordRAM.OrthogonalVectors.ChanWilliams
private def posOVWitness : ChanOVInstance :=
  ⟨2, 3, ⟨#[fun i => i.val ≠ 1, fun _ => true], rfl⟩, ⟨#[fun i => i.val = 1, fun _ => true], rfl⟩⟩
private def negOVWitness : ChanOVInstance :=
  ⟨2, 2, ⟨#[fun _ => true, fun i => i.val = 0], rfl⟩, ⟨#[fun _ => true, fun i => i.val = 0], rfl⟩⟩
example :
    posOVWitness.perQueryCounts = [1, 0] ∧ posOVWitness.hasOrthogonalPair ∧
    posOVWitness.toComplexityOV ∈ Cslib.Complexity.OV ∧
    negOVWitness.perQueryCounts = [0, 0] ∧ ¬negOVWitness.hasOrthogonalPair ∧
    binomParityLift 4 7 ≡ 0 [ZMOD (2 : ℤ) ^ 4] ∧ binomParityLift 4 8 ≡ 1 [ZMOD (2 : ℤ) ^ 4] ∧
    Irreducible (Cslib.trinomial 1) ∧ gfMulWord 6 8 8 = 9 := by
  have hno : ¬negOVWitness.hasOrthogonalPair := by
    unfold ChanOVInstance.hasOrthogonalPair negOVWitness; decide
  exact ⟨by decide, ⟨⟨0, by decide⟩, ⟨0, by decide⟩, by decide⟩,
    (posOVWitness.hasOrthogonalPair_iff_mem_OV).mp ⟨⟨0, by decide⟩, ⟨0, by decide⟩, by decide⟩,
    by decide, hno, binomParityLift_modEq_two_pow (by decide) 7,
    binomParityLift_modEq_two_pow (by decide) 8, Cslib.irreducible_trinomial 1, by decide⟩
/-- info: 'Cslib.Algorithms.WordRAM.OrthogonalVectors.ChanWilliams.binomParityLift_modEq_two_pow'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms binomParityLift_modEq_two_pow
/-- info: 'Cslib.Algorithms.WordRAM.OrthogonalVectors.ChanWilliams.monomialVecProg_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms monomialVecProg_spec
/-- info: 'Cslib.Algorithms.WordRAM.OrthogonalVectors.ChanWilliams.buildMuCoeffProg_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms buildMuCoeffProg_spec
end CslibFrontierTests.Algorithms.WordRAM.OrthogonalVectors.ChanWilliamsPrimitives
