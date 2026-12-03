/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InputCursor.Initialize

/-!
# Initial checkpoint on an arbitrary input suffix

For an empty transition table the first logical input position is the fifth physical cell.
A single native machine reaches it within the same step and space bounds on every suffix,
including an empty input or a first unary token of arbitrary size.
-/

namespace CslibFrontierTests.UniversalInputInitialize

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal Turing.MultiTapeTM.Universal.InputCursor

private def emptyTable : Desc := ⟨0, 0, []⟩

example : ∃ (K : ℕ) (V N : Fin K) (State : Type) (_ : Finite State)
    (tm : MultiTapeTM K Bool State) (t s : ℕ), V ≠ N ∧ ∀ x : List ℕ,
      TransformsWordsAt tm (eCursorInput (emptyTable, x)) 1 5 (fun _ => [])
        (Function.update (Function.update (fun _ => []) V (eStored (initCache emptyTable)))
          N [true]) [] t s := by
  obtain ⟨k, h⟩ := exists_initialize_with_time
  let V : Fin (k + 3) := ⟨0, by omega⟩
  let N : Fin (k + 3) := ⟨1, by omega⟩
  let F : Fin (k + 3) := ⟨2, by omega⟩
  have hVN : V ≠ N := by simp [V, N]
  obtain ⟨State, hfinite, tm, time, c, htm⟩ := h (k + 3) (by omega) V N F hVN
    (by simp [V, F]) (by simp [N, F])
  exact ⟨k + 3, V, N, State, hfinite, tm, time emptyTable, c * (descLen emptyTable + 1), hVN,
    htm emptyTable⟩

end CslibFrontierTests.UniversalInputInitialize
