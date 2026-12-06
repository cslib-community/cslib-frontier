/-
Copyright (c) 2026 Matthew Doty, Alexandre Rademaker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Alexandre Rademaker
-/

module

import CslibFrontier.MachineLearning.InductiveInference.Patterns

/-! Boundary checks for pattern languages over the alphabet `ℕ`: substitutions are nonerasing,
replace every occurrence of a variable by the same string, the empty pattern names `{[]}`, and
canonical renaming numbers the variables by first occurrence. Over an empty alphabet a pattern
with a variable has the empty language. -/

namespace CslibFrontierTests.InductiveInference.Patterns

open Cslib.MachineLearning.InductiveInference Pattern

/-- Nonerasing: the variable of `0 x` cannot be replaced by the empty string. -/
example : [0] ∉ language ([.inl 0, .inr 0] : Pattern ℕ) := fun h ↦
  absurd (length_le_of_mem_language h) (by decide)

/-- Both occurrences of `x` in `x x` are replaced by `0 1`. -/
example : [0, 1, 0, 1] ∈ language ([.inr 0, .inr 0] : Pattern ℕ) :=
  ⟨fun _ ↦ [0, 1], by simp, rfl⟩

/-- Consistent replacement: `0 1` would need `x` replaced by `0` once and by `1` once. -/
example : [0, 1] ∉ language ([.inr 0, .inr 0] : Pattern ℕ) := by
  rintro ⟨f, -, hf⟩
  simp only [subst_cons, Sum.elim_inr, subst_nil, List.append_nil] at hf
  rcases h : f 0 with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp only [h] at hf <;> simp at hf
  omega

/-- The empty pattern names the language of the empty string over every alphabet, including the
empty one, where no variable could be replaced. -/
example (β : Type) : language ([] : Pattern β) = {[]} := by
  ext w
  simp [language, eq_comm]

/-- Over an empty alphabet a variable cannot be replaced, so `x` has the empty language, while the
empty pattern (previous example) still names `{[]}`. -/
example : language ([.inr 0] : Pattern Empty) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun w ⟨f, hf, _⟩ ↦ hf 0 List.mem_cons_self ?_
  cases h : f 0 with
  | nil => rfl
  | cons a _ => exact a.elim

/-- Canonical renaming numbers variables by first occurrence and keeps repetitions. -/
example : canonical ([.inr 5, .inl 3, .inr 7, .inr 5] : Pattern ℕ) =
    [.inr 0, .inl 3, .inr 1, .inr 0] := by
  decide

end CslibFrontierTests.InductiveInference.Patterns
