/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Rectifier
import CslibFrontier.Computability.Circuit.Rectifier.ComplementSeparation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic

/-!
# Boundary and tightness tests for rectifier circuits and complement separation

Tests input-to-input chaining (`chainedInputs`), depth-`0` infeasibility (`⊤`), rectangle-free
identity bounds, asymmetric orientation (`asymMatrix`), and tightness (`¬IsRectangleFreeMatrix
(brownMatrix 3) 2`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Rectifier

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean.Rectifier

/-- Edge between two input poles `a₀ → a₁` and `a₁ → b₀, b₁, b₂`: permitted in `RectifierCircuit`,
showing `orDepthComplexity 2` of the all-true `3 × 2` matrix is at most `4`. -/
private def chainedInputs : RectifierCircuit (Fin 3) (Fin 2) (Fin 2 ⊕ Fin 3) where
  edges := insert (Sum.inl 0, Sum.inl 1) (univ.image fun j : Fin 3 => (Sum.inl 1, Sum.inr j))
  inp := Function.Embedding.inl
  out := Function.Embedding.inr
  disjoint_poles := by
    refine Set.disjoint_iff_forall_ne.mpr ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    nomatch h

example : orDepthComplexity 2 (fun (_ : Fin 3) (_ : Fin 2) => true) ≤ 4 := by
  have hedge (j : Fin 3) : ((Sum.inl 1 : Fin 2 ⊕ Fin 3), Sum.inr j) ∈ chainedInputs.edges :=
    mem_insert_of_mem (mem_image_of_mem _ (mem_univ j))
  have hC : chainedInputs.Computes fun _ _ => true := by
    intro j i
    refine iff_of_true rfl ?_
    fin_cases i
    · exact ⟨.cons (mem_insert_self _ _) (.cons (hedge j) (.nil _))⟩
    · exact ⟨.cons (hedge j) (.nil _)⟩
  have hd : chainedInputs.HasDepthLE 2 := by
    refine RectifierCircuit.hasDepthLE_of_layer (Sum.elim (fun i => i.val) fun _ => 2) ?_ ?_
    · intro u v h
      rcases mem_insert.mp h with h | h
      · cases h; rfl
      · obtain ⟨j, -, h⟩ := mem_image.mp h; cases h; rfl
    · rintro (i | j)
      · exact Nat.le_of_lt_succ (i.isLt.trans (by decide))
      · exact le_rfl
  refine (hC.orDepthComplexity_le hd).trans ?_
  exact_mod_cast (card_insert_le _ _).trans
    (Nat.succ_le_succ (card_image_le.trans (Finset.card_fin 3).le))

-- Infeasible depth-0 infinite-domain and finite `idMatrix 1` boundaries.
example : orDepthComplexity 0 (fun (_ : ℕ) (_ : Fin 1) => true) = ⊤ :=
  orDepthComplexity_zero_eq_top (i := 0) (j := 0) rfl

private def asymMatrix : Matrix (Fin 2) (Fin 3) Bool :=
  Matrix.of fun i j => !(i == 0 && j == 2)

example : boolMatrixWeight asymMatrix = 5 ∧ boolMatrixWeight (twoRectMatrix asymMatrix) = 1 ∧
    (complTwoRectCircuit asymMatrix).size = 9 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [size_complTwoRectCircuit]
  have hw : boolMatrixWeight (asymMatrix.map (! ·)) = 1 := by decide
  rw [hw, Fintype.card_fin, Fintype.card_fin]
  decide

-- Tightness: `brownMatrix 3` is 3-rectangle-free but not 2-rectangle-free.
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

example : ¬ IsRectangleFreeMatrix (brownMatrix 3) 2 := by
  intro h2
  let a₀ : Fin 3 → ZMod 3 := ![0, 0, 0]
  let a₁ : Fin 3 → ZMod 3 := ![1, 1, 0]
  let b₀ : Fin 3 → ZMod 3 := ![1, 0, 0]
  let b₁ : Fin 3 → ZMod 3 := ![0, 1, 0]
  have ha : a₀ ≠ a₁ := fun h => by simpa [a₀, a₁] using congrFun h 0
  have hb : b₀ ≠ b₁ := fun h => by simpa [b₀, b₁] using congrFun h 0
  refine h2 {a₀, a₁} {b₀, b₁} (card_pair ha) (card_pair hb) fun i hi j hj => ?_
  rcases mem_insert.mp hi with rfl | hi'
  · rcases mem_insert.mp hj with rfl | hj'
    · decide
    · rw [mem_singleton.mp hj']; decide
  · rw [mem_singleton.mp hi']
    rcases mem_insert.mp hj with rfl | hj'
    · decide
    · rw [mem_singleton.mp hj']; decide

end CslibFrontierTests.Rectifier
