/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Motions

/-!
# Hirsch construction: `Route`

Formalizes the `Route` stage of [OpenAI2026Hirsch] on top of `Cslib.Polyhedra`.

## Main definitions

* `depth`, `node`.

## Main results

* `node_next`, `path_node`, `depth_node`, `step_node`, `depth_card`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Route` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch.Forest

variable {I A : Type*} {h : ℕ} (tree : Forest I A h)

/-- Definition `depth` in the `Route` stage of [OpenAI2026Hirsch]. -/
def depth (i : I) := (tree.path i).length

/-- Definition `node` in the `Route` stage of [OpenAI2026Hirsch]. -/
def node (i : I) : ℕ → I
  | 0 => i
  | k + 1 => ((tree.path i)[k]?).elim i Prod.fst

/-- Theorem `node_next` in the `Route` stage of [OpenAI2026Hirsch]. -/
theorem node_next (i : I) {k : ℕ} (hk : k < tree.depth i) :
    tree.node i (k + 1) = (tree.path i)[k].1 := by
  rw [node, List.getElem?_eq_getElem hk]
  rfl

/-- Theorem `path_node` in the `Route` stage of [OpenAI2026Hirsch]. -/
theorem path_node (i : I) {k : ℕ} (hk : k ≤ tree.depth i) :
    tree.path (tree.node i k) = (tree.path i).drop k := by
  induction k with
  | zero => simp [node]
  | succ k ih =>
    have ht := ih (by omega)
    have hl : k < (tree.path i).length := hk
    rw [List.drop_eq_getElem_cons hl] at ht
    rw [node_next tree i hk]
    exact tree.proper _ _ (tree.path i)[k].2 _ ht

/-- Theorem `depth_node` in the `Route` stage of [OpenAI2026Hirsch]. -/
theorem depth_node (i : I) {k : ℕ} (hk : k ≤ tree.depth i) :
    tree.depth (tree.node i k) = tree.depth i - k := by simp [depth, path_node tree i hk]

/-- Theorem `step_node` in the `Route` stage of [OpenAI2026Hirsch]. -/
theorem step_node (i : I) {k : ℕ} (hk : k < tree.depth i) :
    tree.path (tree.node i k) = (tree.node i (k + 1), (tree.path i)[k].2) ::
      tree.path (tree.node i (k + 1)) := by
  rw [path_node tree i hk.le, path_node tree i hk, node_next tree i hk]
  exact List.drop_eq_getElem_cons hk

/-- Theorem `depth_card` in the `Route` stage of [OpenAI2026Hirsch]. -/
theorem depth_card [Fintype I] (i : I) : tree.depth i + 1 ≤ Fintype.card I := by
  let f := fun k : Fin (tree.depth i + 1) => tree.node i k.val
  have hi : Function.Injective f := by
    intro a b he
    have hh := congrArg tree.depth he
    unfold f at hh
    rw [depth_node tree i (by omega), depth_node tree i (by omega)] at hh
    exact Fin.ext (by omega)
  simpa using Fintype.card_le_of_injective f hi

end Cslib.Polyhedra.Hirsch.Forest
