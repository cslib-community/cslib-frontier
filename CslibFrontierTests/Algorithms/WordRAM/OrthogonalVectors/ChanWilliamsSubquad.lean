/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: local-only (tests)
import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.ChanWilliamsSubquad
import CslibFrontier.Foundations.FieldTheory.Finite.Trinomial
/-! # Finite witness and axiom tests for `ChanWilliamsSubquad` -/
set_option linter.privateModule false
namespace CslibFrontierTests.Algorithms.WordRAM.OrthogonalVectors.ChanWilliamsSubquad
open Cslib.Algorithms.WordRAM.OrthogonalVectors.ChanWilliams
private def posOVWitness : ChanOVInstance :=
  ⟨2, 3, ⟨#[fun i => i.val ≠ 1, fun _ => true], rfl⟩, ⟨#[fun i => i.val = 1, fun _ => true], rfl⟩⟩
private def negOVWitness : ChanOVInstance :=
  ⟨2, 2, ⟨#[fun _ => true, fun i => i.val = 0], rfl⟩, ⟨#[fun _ => true, fun i => i.val = 0], rfl⟩⟩
private def pmWitness : BatchPartialMatchInstance := ⟨3, 2,
  ⟨#[fun _ => false, fun i => i.val = 0, fun _ => true], rfl⟩,
  ⟨#[fun _ => none, fun i => if i.val = 0 then some true else none,
    fun i => if i.val = 0 then some false else some true], rfl⟩⟩
example :
    posOVWitness.perQueryCounts = [1, 0] ∧ posOVWitness.hasOrthogonalPair ∧
    posOVWitness.toComplexityOV ∈ Cslib.Complexity.OV ∧
    posOVWitness.perQueryCounts = Cslib.Algorithms.WordRAM.OrthogonalVectors.sharpOV
      (posOVWitness.toComplexityOV.2, posOVWitness.toComplexityOV.1) ∧
    negOVWitness.perQueryCounts = [0, 0] ∧
    ¬negOVWitness.hasOrthogonalPair ∧ negOVWitness.toComplexityOV ∉ Cslib.Complexity.OV ∧
    pmWitness.perQueryCounts = [3, 2, 0] ∧ pmWitness.toOV.perQueryCounts = [3, 2, 0] ∧
    pmWitness.perQueryCounts = Cslib.Algorithms.WordRAM.OrthogonalVectors.sharpPartialMatch
      pmWitness.toPartialMatchInstance ∧
    binomParityLift 4 7 ≡ 0 [ZMOD (2 : ℤ) ^ 4] ∧ binomParityLift 4 8 ≡ 1 [ZMOD (2 : ℤ) ^ 4] ∧
    ¬(binomParityLift 3 4 ≡ 1 [ZMOD (2 : ℤ) ^ 4]) ∧ Irreducible (Cslib.trinomial 1) ∧
    gfMulWord 6 8 8 = 9 ∧ 2 * 64 ≤ 2 * 98 + 64 / 2 ∧ (2 * 98 + 64 / 2) / 64 - 2 = 1 := by
  have hno : ¬negOVWitness.hasOrthogonalPair := by
    unfold ChanOVInstance.hasOrthogonalPair negOVWitness; decide
  refine ⟨by decide, ⟨⟨0, by decide⟩, ⟨0, by decide⟩, by decide⟩,
    (posOVWitness.hasOrthogonalPair_iff_mem_OV).mp ⟨⟨0, by decide⟩, ⟨0, by decide⟩, by decide⟩,
    posOVWitness.perQueryCounts_eq_sharpOV,
    by decide, hno, mt (negOVWitness.hasOrthogonalPair_iff_mem_OV).mpr hno, by decide,
    by rw [pmWitness.toOV_perQueryCounts]; decide,
    pmWitness.perQueryCounts_eq_sharpPartialMatch,
    binomParityLift_modEq_two_pow (by decide) 7,
    binomParityLift_modEq_two_pow (by decide) 8, ?_, Cslib.irreducible_trinomial 1, by decide,
    exact_block_count_recovery (S := 64) (s1 := 2) (bsz := 2) (cOrth := 1) (err := 8) (Y := 98)
      ⟨32, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  simpa [show Even 4 by decide] using (binomParityLift_degree_sharp (k := 4) (by decide)).2
/-- info: 'Cslib.Algorithms.WordRAM.OrthogonalVectors.ChanWilliams.exists_deterministic_perQueryCountOV_cLogN'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_deterministic_perQueryCountOV_cLogN
/-- info: 'Cslib.Algorithms.WordRAM.OrthogonalVectors.ChanWilliams.exists_deterministic_perQueryCountOV_polylog'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_deterministic_perQueryCountOV_polylog
/-- info: 'Cslib.Algorithms.WordRAM.OrthogonalVectors.ChanWilliams.exists_deterministic_perQueryCountOV_superpolylog'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_deterministic_perQueryCountOV_superpolylog
/-- info: 'Cslib.Algorithms.WordRAM.OrthogonalVectors.ChanWilliams.exists_deterministic_OV_decision_and_witness'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_deterministic_OV_decision_and_witness
/-- info: 'Cslib.Algorithms.WordRAM.OrthogonalVectors.ChanWilliams.exists_deterministic_batchPartialMatch_subquad'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_deterministic_batchPartialMatch_subquad
end CslibFrontierTests.Algorithms.WordRAM.OrthogonalVectors.ChanWilliamsSubquad
