/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.WitnessLanguage

/-!
# Tests for the witness language of a succinct reduction

The language of all words reduces to the 3-CNF `v ∨ v ∨ v` on one variable, which forces `v`. This
gives a `Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction`, so the fields of the
structure can hold together, and a word that is in its witness language.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Complexity.CookLevin.Quasilinear.WitnessLanguage

open Cslib Cslib.Complexity Cslib.Complexity.CookLevin.Quasilinear Cslib.Logic.PL
  Turing.MultiTapeTM

/-- The reduction of the language of all words to the 3-CNF `v ∨ v ∨ v` on one variable. -/
def forcingReduction : PolySuccinctReduction (Set.univ : Set (List Bool)) where
  addressBits _ := 0
  variableBits _ := 1
  clause _ := [(0, true), (0, true), (0, true)]
  slack := 1
  addressBits_polyTime := ComputableInPolyTime.const 0
  variableBits_polyTime := ComputableInPolyTime.const 1
  clause_polyTime := ComputableInPolyTime.const _
  length_clause _ _ := rfl
  clause_lt _ _ l hl := by
    obtain rfl : l = (0, true) := by simpa using hl
    decide
  addressBits_le _ := Nat.zero_le _
  variableBits_le x := by omega
  mem_iff _ := iff_of_true (Set.mem_univ _) ⟨fun _ => true, by decide⟩

/-- The formula of the instance `[true]` forces its variable `0`, so the word
`delimit [true] ++ [false]`, which asks for the variable numbered `0`, is in the witness
language. -/
example : delimit [true] ++ [false] ∈ forcingReduction.witnessLanguage := by
  refine (forcingReduction.delimit_append_mem_witnessLanguage_iff [true]
    (fun _ : Fin 1 => false)).2 ?_
  have hsat : forcingReduction.formula [true] ∈ SAT :=
    mem_SAT.2 ((forcingReduction.mem_iff [true]).1 (Set.mem_univ _))
  have h := (CNF.eval_eq_true_iff _ _).1 (SAT.eval_witnessBit hsat)
    [(0, true), (0, true), (0, true)] (by decide)
  obtain ⟨l, hl, hv⟩ := (Clause.eval_eq_true_iff _ _).1 h
  obtain rfl : l = (0, true) := by simpa using hl
  exact hv

end CslibFrontierTests.Computability.Complexity.CookLevin.Quasilinear.WitnessLanguage
