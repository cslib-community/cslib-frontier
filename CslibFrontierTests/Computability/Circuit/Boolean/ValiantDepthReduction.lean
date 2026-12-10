/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ValiantDepthReduction

/-!
# Tests for `CslibFrontier.Computability.Circuit.Boolean.ValiantDepthReduction`

Concrete positive and negative boundary witnesses for `AltFormula.BottomWidthAtMost` and an
explicit finite instantiation of `exists_depthThree_valiant_of_fanIn_le_two`.
-/

@[expose] public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.ValiantDepthReduction

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-- Concrete non-empty depth-3 formula `(x₀ ∨ ¬x₁)` with one 2-literal bottom clause. -/
def sampleClauseFormula : AltFormula 2 3 :=
  [[[(0, true), (1, false)]]]

example :
    AltFormula.BottomWidthAtMost sampleClauseFormula 2 ∧
    ¬AltFormula.BottomWidthAtMost sampleClauseFormula 1 ∧
    AltFormula.eval .or sampleClauseFormula ![true, true] = true ∧
    AltFormula.eval .or sampleClauseFormula ![false, true] = false := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · intro andBranch hAnd orClause hOr
    simp only [sampleClauseFormula, List.mem_singleton] at hAnd
    subst hAnd
    simp only [List.mem_singleton] at hOr
    subst hOr
    decide
  · intro hle
    have h2 : ([(0, true), (1, false)] : AltFormula 2 1).length ≤ 1 :=
      hle [[(0, true), (1, false)]] List.mem_cons_self [(0, true), (1, false)] List.mem_cons_self
    simp at h2

/-- Concrete 2-input `AND` circuit over the De Morgan basis `Boolean.signature`. -/
def and2Circuit : Circuit signature 2 1 :=
  Circuit.oneGate (σ := signature) .and id

/-- Finite Valiant depth-reduction witness applied to `and2Circuit` with `k = 1, r = 1`. -/
example :
    ∃ (B : ℕ) (F : AltFormula 2 3),
      B ≤ 2 * 1 * and2Circuit.size / 1 ∧
      F.BottomWidthAtMost 1 ∧
      AltFormula.size F ≤ 1 + 2 ^ B * (1 + (B + 1) * 2) ∧
      AltFormula.eval .or F ![true, true] = true ∧
      AltFormula.eval .or F ![true, false] = false := by
  have hσ : ∀ op : signature.Op, signature.Arity op ≤ 2 := fun op => by
    cases op with
    | const b => cases b <;> decide
    | not => decide
    | and => decide
    | or => decide
  have hdep : and2Circuit.depth < 2 ^ 1 := by
    simp [and2Circuit, Circuit.depth_oneGate]
  obtain ⟨B, F, hB, hw, hsz, hev⟩ :=
    exists_depthThree_valiant_of_fanIn_le_two (I := interpretation) hσ and2Circuit hdep le_rfl
      (by decide)
  refine ⟨B, F, hB, ?_, ?_, ?_, ?_⟩
  · simpa using hw
  · simpa using hsz
  · rw [hev]
    decide
  · rw [hev]
    decide

end CslibFrontierTests.Computability.Circuit.Boolean.ValiantDepthReduction
