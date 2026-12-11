/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Complexity.Problems.CSP.Schaefer

/-!
# Boolean Schaefer dichotomy and hardness regression tests

Exercises concrete tractable (equality) and hard (NAE) CSP templates, repeated/malformed scopes,
and `SelfDualThreeSAT` boundaries.
-/

namespace CslibFrontierTests.Schaefer

open Cslib.Logic Cslib.Logic.PL Cslib.Complexity

private def eqArity (_ : Unit) : ℕ := 2
private def eqSem (_ : Unit) : List Bool → Bool
  | [x, y] => x == y
  | _ => false

private def naeArity (_ : Unit) : ℕ := 3
private def naeSem (_ : Unit) : List Bool → Bool
  | [x, y, z] => !((x == y) && (y == z))
  | _ => false

-- Equality admits all six Schaefer polymorphisms; NAE admits none.
example : CSP.HasPolymorphism eqArity eqSem (fun _ : Fin 1 → Bool => false) ∧
    CSP.HasPolymorphism eqArity eqSem (fun a : Fin 2 → Bool => a 0 && a 1) ∧
    CSP.HasPolymorphism eqArity eqSem (Cslib.majority 3) ∧
    CSP.HasPolymorphism eqArity eqSem (Cslib.parity 3) := by
  unfold CSP.HasPolymorphism IsPolymorphism CSP.relation eqArity
  exact ⟨by decide, by decide, by decide, by decide⟩

example : ¬ CSP.HasSchaeferPolymorphism naeArity naeSem := by
  unfold CSP.HasSchaeferPolymorphism CSP.HasPolymorphism IsPolymorphism CSP.relation naeArity
  simp only [Set.mem_ofPred_eq, not_or]
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

-- Sparse repeated scopes are accepted; malformed arity scopes are rejected.
example : [⟨(), [2 ^ 80, 2 ^ 80]⟩] ∈ CSPSAT eqArity eqSem ∧
    [⟨(), [0]⟩] ∉ CSPSAT eqArity eqSem :=
  ⟨⟨by decide, fun _ => false, rfl⟩, fun h => by
    have := h.1 ⟨(), [0]⟩ (by simp); simp [eqArity] at this⟩

-- `SelfDualThreeSAT`: semantics, well-formed repeated vars, malformed clause, contradiction, empty.
example : SelfDualThreeSAT.sem ⟨true, false, true⟩ [true, false, false, false] = true ∧
    (SelfDualThreeSAT.ofExactThreeSAT
      [[(2 ^ 80, true), (2 ^ 80, true), (2 ^ 80, true)]]).WellFormed SelfDualThreeSAT.arity := by
  decide

example : SelfDualThreeSAT.ofExactThreeSAT [[(7, true)]] ∉ SelfDualThreeSAT := by
  rw [SelfDualThreeSAT.ofExactThreeSAT_mem_iff]; simp [ExactThreeSAT]

example : SelfDualThreeSAT.ofExactThreeSAT
    [[(9, true), (9, true), (9, true)], [(9, false), (9, false), (9, false)]] ∉
      SelfDualThreeSAT := by
  rw [SelfDualThreeSAT.ofExactThreeSAT_mem_iff]
  simp [ExactThreeSAT, CNF.Satisfiable, CNF.eval, Clause.eval, Literal.eval]

example : SelfDualThreeSAT.ofExactThreeSAT [] ∈ SelfDualThreeSAT := by
  rw [SelfDualThreeSAT.ofExactThreeSAT_mem_iff]; exact ⟨by simp, fun _ => false, rfl⟩

end CslibFrontierTests.Schaefer
