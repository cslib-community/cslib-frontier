/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Communication.HiddenMatching.Defs
import Mathlib.Tactic.FinCases

/-!
# Tests for `CslibFrontier.Computability.Communication.HiddenMatching.Defs`

Concrete witnesses exercising `PartialMatching`, `left`, `right`, `left_lt_right`, `left_ne_right`,
`parityVec`, `edgeVertices`, `mem_edgeVertices_iff`, and `card_edgeVertices`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace CslibFrontierTests.Computability.Communication.HiddenMatching.Defs

open Cslib Cslib.Communication

@[expose] def part21 : PartialMatching 2 1 where
  embed :=
    { toFun := fun p => if p.2 then ⟨2, by omega⟩ else ⟨0, by omega⟩
      inj' := by
        rintro ⟨r₁, b₁⟩ ⟨r₂, b₂⟩ h
        fin_cases r₁
        fin_cases r₂
        cases b₁ <;> cases b₂ <;> simp at h ⊢ }
  ordered r := by
    fin_cases r
    decide

@[expose] def part22 : PartialMatching 2 2 where
  embed :=
    { toFun := fun p => ⟨2 * p.1.val + if p.2 then 1 else 0, by cases p.2 <;> simp <;> omega⟩
      inj' := by
        rintro ⟨r₁, b₁⟩ ⟨r₂, b₂⟩ h
        fin_cases r₁ <;> fin_cases r₂ <;> cases b₁ <;> cases b₂ <;> simp at h ⊢ }
  ordered r := by
    fin_cases r <;> decide

/-- Concrete witnesses for `PartialMatching` endpoints, `edgeVertices`, and `parityVec`. -/
theorem witness_partialMatching :
    part21.left 0 < part21.right 0 ∧
    part21.left 0 ≠ part21.right 0 ∧
    (part21.edgeVertices {0}).card = 2 ∧
    (0 : Fin 4) ∈ part21.edgeVertices {0} ∧
    (1 : Fin 4) ∉ part21.edgeVertices {0} ∧
    part22.parityVec ![true, false, false, true] = ![true, true] := by
  refine ⟨part21.left_lt_right 0, part21.left_ne_right 0,
    by simpa using part21.card_edgeVertices {0}, ?_, ?_, ?_⟩
  · rw [PartialMatching.mem_edgeVertices_iff]
    exact ⟨0, by simp, Or.inl rfl⟩
  · rw [PartialMatching.mem_edgeVertices_iff]
    rintro ⟨r, -, hr | hr⟩ <;> fin_cases r <;> revert hr <;> decide
  · funext r
    fin_cases r <;> decide

end CslibFrontierTests.Computability.Communication.HiddenMatching.Defs
