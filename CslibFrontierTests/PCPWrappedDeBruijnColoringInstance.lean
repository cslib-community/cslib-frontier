/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Daniel M. Borkhus
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.WrappedDeBruijnColoring

/-! Checked clients for wrapped de Bruijn coloring instances and their unique walks. -/

namespace CslibFrontierTests.PCPWrappedDeBruijnColoringInstance

open Cslib Polynomial
open Cslib.PCP

-- With one-bit words and one layer, the zero edge at the zero word is a loop, so the
-- predicate "differ from the zero successor" has no coloring.
example : ¬ (⟨0, 0, fun _ c => c 1 ≠ c 0⟩ : WrappedDeBruijnColoringInstance Bool).Satisfiable := by
  rintro ⟨color, hcolor⟩
  have hloop : wrappedDeBruijnSuccessor 0 ((0, 0) : WrappedDeBruijnVertex 0 0) = (0, 0) := by
    decide
  have h := hcolor (0, 0)
  simp only [WrappedDeBruijnColoringInstance.Valid, hloop] at h
  exact h rfl

-- With two layers, coloring by the layer parity differs from both successors everywhere.
example : (⟨1, 1, fun _ c => c 1 ≠ c 0 ∧ c 2 ≠ c 0⟩ :
    WrappedDeBruijnColoringInstance Bool).Satisfiable := by
  refine ⟨fun v => decide (v.2 = 0), ?_⟩
  unfold WrappedDeBruijnColoringInstance.Valid
  decide

-- Width three: the walk adds the reversed bits to the word and returns to the same layer
-- of a three-layer clock.
example : wrappedDeBruijnWalk ((![1, 0, 0], 0) : WrappedDeBruijnVertex 2 2) ![1, 1, 0] =
    (![1, 1, 1], 0) := by
  decide

-- Width two: from the zero layer every word is reached by a two-bit walk, and different bit
-- pairs reach different words.
example : ∀ w₀ w₁ u₀ u₁ : ZMod 2, ∃ b₀ b₁ : ZMod 2,
    (wrappedDeBruijnWalk ((![w₀, w₁], 0) : WrappedDeBruijnVertex 1 0) ![b₀, b₁]).1 =
      ![u₀, u₁] := by
  decide

example : ∀ w₀ w₁ b₀ b₁ c₀ c₁ : ZMod 2,
    (wrappedDeBruijnWalk ((![w₀, w₁], 0) : WrappedDeBruijnVertex 1 0) ![b₀, b₁]).1 =
      (wrappedDeBruijnWalk ((![w₀, w₁], 0) : WrappedDeBruijnVertex 1 0) ![c₀, c₁]).1 →
      b₀ = c₀ ∧ b₁ = c₁ := by
  decide

-- Width three: the same existence and uniqueness for three-bit walks.
example : ∀ w₀ w₁ w₂ u₀ u₁ u₂ : ZMod 2, ∃ b₀ b₁ b₂ : ZMod 2,
    (wrappedDeBruijnWalk ((![w₀, w₁, w₂], 0) : WrappedDeBruijnVertex 2 0) ![b₀, b₁, b₂]).1 =
      ![u₀, u₁, u₂] := by
  decide

example : ∀ w₀ w₁ w₂ b₀ b₁ b₂ c₀ c₁ c₂ : ZMod 2,
    (wrappedDeBruijnWalk ((![w₀, w₁, w₂], 0) : WrappedDeBruijnVertex 2 0) ![b₀, b₁, b₂]).1 =
      (wrappedDeBruijnWalk ((![w₀, w₁, w₂], 0) : WrappedDeBruijnVertex 2 0) ![c₀, c₁, c₂]).1 →
      b₀ = c₀ ∧ b₁ = c₁ ∧ b₂ = c₂ := by
  decide

-- A two-layer clock and one payload bit give eight distinct points in a degree-three quotient.
example :
    ((BitString.enumList 3).map (AdjoinRoot.mk ((X : (ZMod 2)[X]) ^ 3) ∘ polyOfBits)).Nodup := by
  let p : (ZMod 2)[X] := X - C 1
  let _ : Fact (Irreducible p) := ⟨irreducible_X_sub_C 1⟩
  have hdegree : p.natDegree = 1 := natDegree_X_sub_C 1
  have horder : orderOf (1 : (AdjoinRoot p)ˣ) + 1 = 2 ^ p.natDegree := by simp [hdegree]
  have hwidth : p.natDegree + 0 + 1 < ((X : (ZMod 2)[X]) ^ 3).natDegree := by
    simp [hdegree]
  simpa only [hdegree] using (wrappedDeBruijnEmbedding_evaluationDomain_enumList
    (k := 0) (1 : (AdjoinRoot p)ˣ) horder hwidth).1

end CslibFrontierTests.PCPWrappedDeBruijnColoringInstance
