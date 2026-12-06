/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module

import CslibFrontier.Computability.Communication.Nondeterministic.Ambiguity
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Intersection
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-! Boundary and characteristic-two clients for rectangle-cover rank bounds. -/

-- This test module exports no API; its anonymous examples are intentionally private.
set_option linter.privateModule false

open Finset Cslib.Communication Cslib.Communication.Nondeterministic

private def nonemptyTwo : Finset (Finset (Fin 2)) := {{0}, {1}, {0, 1}}

-- The alternating-sign factorization is still invertible in characteristic two.
example : (Matrix.intersectionMatrix (ZMod 2) nonemptyTwo).rank = 3 := by
  rw [Matrix.rank_intersectionMatrix nonemptyTwo (by decide) (by decide)]
  decide

example : (Matrix.intersectionMatrix ℤ nonemptyTwo).det = -1 := by
  rw [Matrix.det_intersectionMatrix nonemptyTwo (by decide) (by decide)]
  decide

-- An empty indexing family is allowed; an empty member would instead give a zero row.
example : (Matrix.intersectionMatrix ℚ (∅ : Finset (Finset (Fin 2)))).rank = 0 := by
  simpa using Matrix.rank_intersectionMatrix (R := ℚ) (∅ : Finset (Finset (Fin 2)))
    (by simp) (by simp)

example : Matrix.intersectionMatrix ℚ ({∅} : Finset (Finset (Fin 2))) = 0 := by
  ext S T
  have hS : S.val = ∅ := by simpa only [Finset.mem_singleton] using S.prop
  simp [Matrix.intersectionMatrix, hS]

-- Pairwise-intersecting families need not satisfy the hereditary hypothesis.
private def pairsThree : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}, {1, 2}}

example : ∀ S T : pairsThree, (S.val ∩ T.val).Nonempty := by decide

example : ¬∀ S ∈ pairsThree, ∀ U ⊆ S, U.Nonempty → U ∈ pairsThree := by decide

-- Zero ambiguity and an empty witness type give the zero matrix.
example : (communicationMatrix ℚ (fun (_ _ : Unit) => false)).rank ≤ 0 := by
  let C : Fin 0 → Set Unit × Set Unit := fun i => Fin.elim0 i
  have hC : IsCover true (fun (_ _ : Unit) b => false = b) Set.univ Set.univ C := by
    refine isCover_fun_iff.mpr ⟨?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro x hx y hy h
      cases h
  simpa using hC.rank_le_sum_choose_of_ambiguity (R := ℚ) (a := 0) (by intro x y; simp)

-- Duplicate rectangles are counted as separate accepting witnesses.
example : (communicationMatrix ℚ (fun (_ _ : Unit) => true)).rank ≤ 3 := by
  have hC : IsCover true (fun (_ _ : Unit) b => true = b) Set.univ Set.univ
      (fun _ : Fin 2 => (Set.univ, Set.univ)) := by
    refine isCover_fun_iff.mpr ⟨?_, ?_⟩
    · intro i x hx hi y hy hj
      rfl
    · intro x hx y hy h
      exact ⟨0, Set.mem_univ x, Set.mem_univ y⟩
  have h := hC.rank_le_sum_choose_of_ambiguity (R := ℚ) (a := 2) (by intro x y; simp)
  norm_num at h ⊢
  exact h
