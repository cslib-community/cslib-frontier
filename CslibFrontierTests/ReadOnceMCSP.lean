/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

import CslibFrontier.Computability.MCSP.ReadOnceBranchingProgram

/-!
# MCSP and read-once nondeterministic branching programs

* A one-word program on two inputs, read on partial inputs, accepts a partial input that its word
  extends and rejects one that it does not.
* For `n = 5` some read-once program decides MCSP at arity `30` and threshold `29`, and every such
  program has `5! = 120 ≤ 4 · size`; the same program read on partial tables has
  `120 ≤ 2 · size`.
* The hypotheses of the lower bounds for the measure that counts only AND and OR gates, and for the
  graph problem, are satisfiable.
* A client can build an explicit program, list its contacts, count its nodes with contacts and
  show that it is querying.
-/

namespace CslibFrontierTests.ReadOnceMCSP

open Cslib Cslib.Complexity Cslib.BranchingPrograms Cslib.BranchingPrograms.NBP

/-- Reading partial inputs: the extension `![true, false]` of `![some true, none]` is accepted, and
no accepted input extends `![some false, none]`. -/
example : ∃ (k : ℕ) (P : NBP (Fin 2) Bool k), P.size = 2 ∧
    P.toPartial.Accepts ![some true, none] ∧ ¬P.toPartial.Accepts ![some false, none] := by
  obtain ⟨k, P, hP, hs, -, h⟩ :=
    exists_isReadOnce_accepts_iff_mem ({![true, false]} : Finset (Fin 2 → Bool))
  refine ⟨k, P, hs, (accepts_toPartial_iff hP _).2
    ⟨![true, false], by decide, (h _).2 (Finset.mem_singleton_self _)⟩, fun hacc => ?_⟩
  obtain ⟨x, hx, ha⟩ := (accepts_toPartial_iff hP _).1 hacc
  rw [h, Finset.mem_singleton] at ha
  subst ha
  exact absurd (hx 0 false rfl) (by decide)

/-- At `n = 5` the lower bound for MCSP applies to an existing program, between `30` and the upper
bound; reading partial tables, the lower bound for partial MCSP applies too. -/
example : ∃ (k : ℕ) (P : NBP (Fin (2 ^ (6 * 5))) Bool k), P.IsReadOnce ∧
    30 ≤ P.size ∧ P.size ≤ 2 ^ (6 * 5 * (2 * Nat.clog 2 (12 * 5) + 4)) ∧
      Nat.factorial 5 ≤ 2 * P.toPartial.size ∧ 15 ≤ P.contactNodes := by
  obtain ⟨k, P, hP, hs, hq, h⟩ := exists_isReadOnce_accepts_iff_mcsp_linear (n := 5) (by decide)
  have h₈ := factorial_le_eight_mul_contactNodes_of_forall_accepts_iff_mcsp (n := 5) (by decide)
    hP hq h
  have h₄ := factorial_le_four_mul_size_of_forall_accepts_iff_mcsp (n := 5) (by decide) hP h
  have h₂ := factorial_le_two_mul_size_of_forall_accepts_iff_partialMCSP (n := 5) (by decide)
    hP.toPartial (accepts_toPartial_iff_mem_partialMCSP hP h)
  have e : Nat.factorial 5 = 120 := rfl
  exact ⟨k, P, hP, by omega, hs, h₂, by omega⟩

/-- The measure counting AND and OR gates: some read-once program decides it on total tables, so
the lower bound is about an inhabited class. -/
example : ∃ (k : ℕ) (P : NBP (Fin (2 ^ (6 * 5))) Bool k), P.IsReadOnce ∧
    Nat.factorial 5 ≤ 4 * P.size := by
  classical
  obtain ⟨k, P, hP, -, -, h⟩ := exists_isReadOnce_accepts_iff_mem
    (Set.toFinite {T : Fin (2 ^ (6 * 5)) → Bool |
      (⟨6 * 5, fun i => some (T i), 6 * 5 - 1⟩ : PartialMCSP.Instance) ∈
        PartialMCSP.BinaryGate}).toFinset
  exact ⟨k, P, hP, factorial_le_four_mul_size_of_forall_accepts_iff_total_binaryGate
    (by decide) hP fun T => (h T).trans (Set.Finite.mem_toFinset _)⟩

/-- Some read-once program decides the graph problem with parameter `5`, so its lower bound is
about an inhabited class. -/
example : ∃ (k : ℕ) (P : NBP (BipartiteEdge 5) Bool k), P.IsReadOnce ∧
    Nat.factorial 5 ≤ 2 * P.size := by
  classical
  obtain ⟨k, P, hP, -, -, h⟩ := exists_isReadOnce_accepts_iff_mem
    (Set.toFinite {E : BipartiteEdge 5 → Bool |
      BipartitePermutationGraph.ofIndicator E ∈ BipartitePermutationIndependentSet}).toFinset
  exact ⟨k, P, hP, factorial_le_two_mul_size_of_forall_accepts_iff_independentSet (by decide) hP
    fun E => (h E).trans (Set.Finite.mem_toFinset _)⟩

/-- A node that queries one variable with one contact for each of its two values: the contacts
leave that node, it is the only node with contacts, and the program is querying, so the
node-counting measure bounds its size. -/
example :
    let P : NBP (Fin 1) Bool 2 := .node .target [⟨0, some (0, true)⟩, ⟨0, some (0, false)⟩]
    P.contacts = [(1, (0, true)), (1, (0, false))] ∧ P.contactNodes = 1 ∧ P.IsQuerying ∧
      P.size ≤ 2 * P.contactNodes := by
  intro P
  have hq : P.IsQuerying := by simp [P, IsQuerying]
  exact ⟨by simp [P, contacts], by simp [P, contactNodes], hq, by simpa using hq.size_le⟩

end CslibFrontierTests.ReadOnceMCSP
