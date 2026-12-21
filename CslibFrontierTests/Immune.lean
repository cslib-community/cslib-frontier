/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Complexity.Classes.Immune.Construction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! Immunity boundary witnesses on small classes, `even_length` in `P`, and
`[] ∉ BiImmune.language`. -/

namespace CslibFrontierTests.Immune

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

example {A : Set ℕ} (hA : A.Infinite) (C : Set (Set ℕ)) :
    IsImmune {B | B.Finite} A ∧
    ¬ IsImmune C ∅ ∧
    ¬ IsImmune ({Set.univ} : Set (Set ℕ)) Set.univ ∧
    ¬ IsBiImmune C Set.univ ∧
    ¬ IsImmune (P encBits) (Set.univ : Set (List Bool)) :=
  ⟨isImmune_iff.mpr ⟨hA, fun _ hB _ => hB⟩,
   fun h => h.infinite Set.finite_empty,
   fun h => h.notMem rfl,
   fun h => h.isImmune_compl.infinite (by simp),
   fun h => h.notMem univ_mem_P⟩

theorem even_length_mem_P : {w : List Bool | w.length % 2 = 0} ∈ P encBits :=
  ⟨fun w => decide (w.length % 2 = 0), by fun_prop, fun _ => by simp⟩

theorem even_length_infinite : {w : List Bool | w.length % 2 = 0}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n : ℕ => List.replicate (2 * n) false)
    (fun m n h => by simpa using congrArg List.length h) fun n => by simp

/-- The empty word, at stage `0`, lies outside `BiImmune.language`. -/
example : [] ∉ BiImmune.language := by
  have h0 : Ladner.index [] = 0 := by decide
  rw [BiImmune.mem_language_iff, h0]
  have := BiImmune.act_le 0
  omega

/-- `BiImmune.language` meets both the infinite `P`-language `even_length` and its complement. -/
example : ∃ w ∈ BiImmune.language, w.length % 2 = 0 ∧
    ∃ w' ∉ BiImmune.language, w'.length % 2 = 0 := by
  obtain ⟨⟨w, hw, hwL⟩, ⟨w', hw', hw'L⟩⟩ :=
    isBiImmune_P_iff.mp BiImmune.isBiImmune_language _ even_length_mem_P even_length_infinite
  exact ⟨w, hwL, hw, w', hw'L, hw'⟩

end CslibFrontierTests.Immune
