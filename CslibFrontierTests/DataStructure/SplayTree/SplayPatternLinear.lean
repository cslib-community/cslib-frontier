/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import Mathlib.Data.Tree.Basic
import Mathlib.Order.Hom.Basic
import CslibFrontier.DataStructure.SplayTree.StampedSplay
import CslibFrontier.DataStructure.SplayTree.AccessLemma
import CslibFrontier.DataStructure.SearchTree.Traversal
import CslibFrontier.Foundations.Combinatorics.PermutationPattern.Basic

/-!
# Concrete witnesses for stamped splaying, order-embedding invariance, and traversal costs

This test module provides concrete computed witnesses verifying:
* `Stamped.rebuild` matches `SplayTree.splayUp` across zig, zig-zig, and zig-zag
  configurations;
* `Stamped.locate` and `Stamped.Spine.after` match `SplayTree.splay` on a concrete
  `Ordered` tree;
* `splaySeqRotations` and `splaySeqCost` evaluate concretely on a `231`-avoiding
  `SearchTree.preorder` traversal;
* `splay`, `splaySeqRotations`, and `splaySeqCost` commute concretely with an
  `OrderEmbedding : Fin 5 ↪o ℕ`.
-/

set_option linter.privateModule false

namespace Cslib.DataStructure.SplayTree.Tests

open Cslib.DataStructure.SearchTree
open Cslib.PermutationPattern

/-- Right-skewed `5`-node ordered tree on `Fin 5` (`0 → 1 → 2 → 3 → 4`). -/
private def sampleStart : BinaryTree (Fin 5) :=
  .node 0 .nil (.node 1 .nil (.node 2 .nil (.node 3 .nil (.node 4 .nil .nil))))

/-- Target `5`-node ordered tree whose preorder `[0, 2, 1, 4, 3]` hits the root first
(`0` rotations, `splayCost = 1`) and avoids `231`. -/
private def sampleTarget : BinaryTree (Fin 5) :=
  .node 0 .nil (.node 2 (.node 1 .nil .nil) (.node 4 (.node 3 .nil .nil) .nil))

/-- Concrete `OrderEmbedding : Fin 5 ↪o ℕ` mapping `i ↦ 2 * i + 1`. -/
private def doubleOddEmb : Fin 5 ↪o ℕ where
  toFun i := 2 * i.val + 1
  inj' a b h := Fin.ext (by simp only at h; omega)
  map_rel_iff' := by
    intro a b
    change 2 * a.val + 1 ≤ 2 * b.val + 1 ↔ a.val ≤ b.val
    omega

/-! ### `Stamped.rebuild` vs `SplayTree.splayUp` on zig, zig-zig, and zig-zag -/

example :
    let l : BinaryTree ℕ := .nil
    let r : BinaryTree ℕ := .node 2 .nil .nil
    let fs : List (Stamped.Frame ℕ) := [⟨true, 3, .node 4 .nil .nil⟩]
    Stamped.rebuild (fun _ => id) 1 l r fs =
      (splayUp 1 l r (fs.map Stamped.Frame.toSplayFrame)).tree := rfl

example :
    let l : BinaryTree ℕ := .node 2 .nil .nil
    let r : BinaryTree ℕ := .nil
    let fs : List (Stamped.Frame ℕ) := [⟨false, 0, .nil⟩]
    Stamped.rebuild (fun _ => id) 3 l r fs =
      (splayUp 3 l r (fs.map Stamped.Frame.toSplayFrame)).tree := rfl

example :
    let l : BinaryTree ℕ := .nil
    let r : BinaryTree ℕ := .node 2 .nil .nil
    let fs : List (Stamped.Frame ℕ) :=
      [⟨true, 3, .node 4 .nil .nil⟩, ⟨true, 5, .node 6 .nil .nil⟩]
    Stamped.rebuild (fun _ => id) 1 l r fs =
      (splayUp 1 l r (fs.map Stamped.Frame.toSplayFrame)).tree ∧
      (splayUp 1 l r (fs.map Stamped.Frame.toSplayFrame)).rotations = 2 := by
  exact ⟨rfl, rfl⟩

example :
    let l : BinaryTree ℕ := .node 4 .nil .nil
    let r : BinaryTree ℕ := .nil
    let fs : List (Stamped.Frame ℕ) :=
      [⟨false, 3, .node 2 .nil .nil⟩, ⟨false, 0, .nil⟩]
    Stamped.rebuild (fun _ => id) 5 l r fs =
      (splayUp 5 l r (fs.map Stamped.Frame.toSplayFrame)).tree ∧
      (splayUp 5 l r (fs.map Stamped.Frame.toSplayFrame)).rotations = 2 := by
  exact ⟨rfl, rfl⟩

example :
    let l : BinaryTree ℕ := .nil
    let r : BinaryTree ℕ := .node 3 .nil .nil
    let fs : List (Stamped.Frame ℕ) :=
      [⟨true, 4, .node 5 .nil .nil⟩, ⟨false, 1, .node 0 .nil .nil⟩]
    Stamped.rebuild (fun _ => id) 2 l r fs =
      (splayUp 2 l r (fs.map Stamped.Frame.toSplayFrame)).tree ∧
      (splayUp 2 l r (fs.map Stamped.Frame.toSplayFrame)).rotations = 2 := by
  exact ⟨rfl, rfl⟩

example :
    let l : BinaryTree ℕ := .node 2 .nil .nil
    let r : BinaryTree ℕ := .nil
    let fs : List (Stamped.Frame ℕ) :=
      [⟨false, 1, .node 0 .nil .nil⟩, ⟨true, 4, .node 5 .nil .nil⟩]
    Stamped.rebuild (fun _ => id) 3 l r fs =
      (splayUp 3 l r (fs.map Stamped.Frame.toSplayFrame)).tree ∧
      (splayUp 3 l r (fs.map Stamped.Frame.toSplayFrame)).rotations = 2 := by
  exact ⟨rfl, rfl⟩

/-! ### `Stamped.locate` / `Spine.after` vs `SplayTree.splay` -/

example :
    (Stamped.locate id (3 : Fin 5) [] sampleStart).map Stamped.Spine.after =
      some (splay (3 : Fin 5) sampleStart).tree ∧
    (Stamped.locate id (3 : Fin 5) [] sampleStart).map (fun s => s.frames.length) =
      some (splay (3 : Fin 5) sampleStart).rotations := by
  exact ⟨rfl, rfl⟩

/-! ### Concrete `splaySeqRotations` and `splaySeqCost` on `231`-avoiding preorder -/

example :
    preorder sampleTarget = [0, 2, 1, 4, 3] ∧
    splaySeqRotations (preorder sampleTarget) sampleStart = 8 ∧
    splaySeqCost (preorder sampleTarget) sampleStart = 9 := by
  exact ⟨rfl, rfl, rfl⟩

example : Ordered sampleStart ∧ Ordered sampleTarget ∧
    AvoidsListPattern pattern231 (preorder sampleTarget) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [sampleStart, Ordered, elements]
  · simp [sampleTarget, Ordered, elements]
  · rintro ⟨t, key, ht, hk, hm⟩
    have hlt (i : Fin 3) : t i < 5 := (List.getElem?_eq_some_iff.mp (hm i)).1
    have hval (i : Fin 3) : (preorder sampleTarget)[t i]'(hlt i) = key (pattern231 i) :=
      (List.getElem?_eq_some_iff.mp (hm i)).2
    have hk20 : (preorder sampleTarget)[t 2]'(hlt 2) < (preorder sampleTarget)[t 0]'(hlt 0) := by
      rw [hval 2, hval 0]
      exact hk (by decide : pattern231 2 < pattern231 0)
    have hk01 : (preorder sampleTarget)[t 0]'(hlt 0) < (preorder sampleTarget)[t 1]'(hlt 1) := by
      rw [hval 0, hval 1]
      exact hk (by decide : pattern231 0 < pattern231 1)
    have h5 : ∀ i j k : Fin 5, i < j → j < k →
        ¬ ((preorder sampleTarget)[k.val] < (preorder sampleTarget)[i.val] ∧
           (preorder sampleTarget)[i.val] < (preorder sampleTarget)[j.val]) := by
      decide
    exact h5 ⟨t 0, hlt 0⟩ ⟨t 1, hlt 1⟩ ⟨t 2, hlt 2⟩ (ht (by decide)) (ht (by decide))
      ⟨hk20, hk01⟩

/-! ### Concrete order-embedding commutation checks -/

example :
    splay (doubleOddEmb 3) (sampleStart.map doubleOddEmb) =
      ⟨(splay 3 sampleStart).tree.map doubleOddEmb, (splay 3 sampleStart).rotations⟩ ∧
    splaySeqRotations ((preorder sampleTarget).map doubleOddEmb)
        (sampleStart.map doubleOddEmb) =
      splaySeqRotations (preorder sampleTarget) sampleStart ∧
    splaySeqCost ((preorder sampleTarget).map doubleOddEmb)
        (sampleStart.map doubleOddEmb) =
      splaySeqCost (preorder sampleTarget) sampleStart := by
  exact ⟨rfl, rfl, rfl⟩

end Cslib.DataStructure.SplayTree.Tests
