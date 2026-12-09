/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Tests for polynomially balanced witness sets

A toy language: every word, witnessed by a copy of itself, is in `NP` through
`mem_NP_iff_polyBalanced` and, relative to the empty oracle, through
`mem_NPWithOracle_iff_polyBalanced`; the converse directions recover a balanced witness set. The
padding checks cover the boundary words: an all-`false` word is not a padding, and the empty witness
pads to `true` followed by `false`s.
-/

@[expose] public section

open Cslib Cslib.Complexity Turing.MultiTapeTM

namespace CslibFrontierTests.Computability.Complexity.Classes.PolyBalanced

/-- Words witnessed by a copy of themselves. -/
def copyWitnesses : Set (List Bool × List Bool) := {x | x.2 = x.1}

theorem copyWitnesses_polyBalanced : PolyBalanced encBits copyWitnesses :=
  ⟨id, .id, fun _ hx => (congrArg List.length hx).le⟩

theorem copyWitnesses_mem_P : copyWitnesses ∈ P (encProd encBits encBits) :=
  ⟨fun x => decide (x.2 = x.1), by fun_prop, fun x => by simp [copyWitnesses]⟩

theorem image_fst_copyWitnesses : Prod.fst '' copyWitnesses = Set.univ :=
  Set.eq_univ_of_forall fun a => ⟨(a, a), rfl, rfl⟩

/-- Both directions of `mem_NP_iff_polyBalanced` on the toy language. -/
example : (Set.univ : Set (List Bool)) ∈ NP encBits ∧
    ∃ W : Set (List Bool × List Bool), PolyBalanced encBits W ∧
      W ∈ P (encProd encBits encBits) ∧ Prod.fst '' W = Set.univ := by
  have h := mem_NP_iff_polyBalanced.2
    ⟨_, copyWitnesses_polyBalanced, copyWitnesses_mem_P, image_fst_copyWitnesses⟩
  exact ⟨h, mem_NP_iff_polyBalanced.1 h⟩

/-- Both directions of `mem_NPWithOracle_iff_polyBalanced` on the toy language. -/
example : (Set.univ : Set (List Bool)) ∈ NPWithOracle ∅ encBits ∧
    ∃ W : Set (List Bool × List Bool), PolyBalanced encBits W ∧
      W ∈ PWithOracle ∅ (encProd encBits encBits) ∧ Prod.fst '' W = Set.univ := by
  have h := mem_NPWithOracle_iff_polyBalanced.2 ⟨_, copyWitnesses_polyBalanced,
    P_subset_PWithOracle ∅ _ copyWitnesses_mem_P, image_fst_copyWitnesses⟩
  exact ⟨h, mem_NPWithOracle_iff_polyBalanced.1 h⟩

/-- Padding appends `true` and then `false`s up to length `n + 1`, and unpadding inverts it. -/
example : padWitness 3 [true, false] = [true, false, true, false] ∧
    unpadWitness [true, false, true, false] = [true, false] ∧
    padWitness 2 [] = [true, false, false] ∧ unpadWitness [true, false, false] = [] := by
  decide

/-- An all-`false` word is not a padded witness, even when `W` contains its unpadding. -/
example : (([] : List Bool), [false, false]) ∉ padWitnesses encBits 1 copyWitnesses := by
  simp [padWitnesses]

end CslibFrontierTests.Computability.Complexity.Classes.PolyBalanced

end
