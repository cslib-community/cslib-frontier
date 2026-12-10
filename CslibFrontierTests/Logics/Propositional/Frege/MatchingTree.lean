/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Logics.Propositional.Frege.MatchingTree
import Mathlib.Tactic.NormNum

/-!
# Client tests for `PartialMatching` and `MatchingTree`

Exercises the public interface of `CslibFrontier.Logics.Propositional.Frege.MatchingTree` from a
strict `module` client using ordinary `import` (zero `import all`, zero `native_decide`):

* Positive and negative `Consistent` / `union` witnesses on `PartialMatching (bipartiteGraph 3 2)`.
* Exact extension counts on `K_{3,2}` (`#extensions 2 = 1`, `#extensions 1 = 6`,
  `#extensions 0 = 6`, and `extensions 2 3 = ∅` confirming no `ℕ`-truncation when `ℓ > N`) via
  `card_extensions_sub_one_mul`, plus `card_extensionsOfSize_add_mul_pow_le` and
  `bipartite_extensions_nonempty`.
* Non-bipartite instantiation on `⊤ : SimpleGraph (Fin 3)` checking `insertEdge`,
  `eraseEdge_insertEdge`, `card_free_add_two_mul_size`, and `size_diff`.
* `MatchingTree` evaluation, negation, determinism (`leaves_of_extends_mem_leaves`), validity
  (`IsValid`, `not_isValid_leaf_false`), and a boundary witness on `K_{2,1}` where
  `ρ.size + T.height > 1` produces `leaves = []`, showing the height hypothesis of
  `exists_mem_leaves_of_height_le` is needed.
-/

-- Regression tests intentionally export no declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.Logics.Propositional.Frege.MatchingTree

open Cslib.Logic.PL.PHP

private def match00 : PartialMatching (bipartiteGraph 3 2) :=
  PartialMatching.empty.insertEdge (toLex (Sum.inl 0)) (toLex (Sum.inr 0))
    (bipartiteGraph_adj_inl_inr 0 0) (PartialMatching.empty_toFun _) (PartialMatching.empty_toFun _)

private def match11 : PartialMatching (bipartiteGraph 3 2) :=
  PartialMatching.empty.insertEdge (toLex (Sum.inl 1)) (toLex (Sum.inr 1))
    (bipartiteGraph_adj_inl_inr 1 1) (PartialMatching.empty_toFun _) (PartialMatching.empty_toFun _)

private def match10 : PartialMatching (bipartiteGraph 3 2) :=
  PartialMatching.empty.insertEdge (toLex (Sum.inl 1)) (toLex (Sum.inr 0))
    (bipartiteGraph_adj_inl_inr 1 0) (PartialMatching.empty_toFun _) (PartialMatching.empty_toFun _)

/-- Consistent matchings admit a least-upper-bound `union`; colliding matchings are inconsistent. -/
example :
    match00.Consistent match11 ∧
    ¬ match00.Consistent match10 ∧
    ∀ h : match00.Consistent match11,
      (match00.union match11 h).toFun (toLex (Sum.inl 0)) = some (toLex (Sum.inr 0)) ∧
      (match00.union match11 h).toFun (toLex (Sum.inl 1)) = some (toLex (Sum.inr 1)) ∧
      (match00.union match11 h).toFun (toLex (Sum.inl 2)) = none := by
  refine ⟨by decide, by decide, fun h => ⟨?_, ?_, ?_⟩⟩
  · exact PartialMatching.extends_union_left match00 match11 h _ _ (by simp [match00])
  · exact PartialMatching.extends_union_right match00 match11 h _ _ (by simp [match11])
  · exact PartialMatching.union_toFun_eq_none h (by decide) (by decide)

/-- Exact extension counts for `K_{3,2}`: `1` at `ℓ = 2`, `6` at `ℓ = 1`, `6` at `ℓ = 0`, and
empty at `ℓ = 3 > 2`. -/
example :
    ((PartialMatching.empty : PartialMatching (bipartiteGraph 3 2)).extensions 2 2).card = 1 ∧
    ((PartialMatching.empty : PartialMatching (bipartiteGraph 3 2)).extensions 2 1).card = 6 ∧
    ((PartialMatching.empty : PartialMatching (bipartiteGraph 3 2)).extensions 2 0).card = 6 ∧
    (PartialMatching.empty : PartialMatching (bipartiteGraph 3 2)).extensions 2 3 = ∅ := by
  let ρ₀ : PartialMatching (bipartiteGraph 3 2) := PartialMatching.empty
  have hext2 : (ρ₀.extensions 2 2).card = 1 := by
    have hsub : ρ₀.extensions 2 2 = {ρ₀} := by
      ext ρ
      simp only [PartialMatching.mem_extensions_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hsz⟩
        have hsz0 : ρ.size = 0 := by omega
        refine PartialMatching.ext (funext fun u => ?_)
        cases hu : ρ.toFun u with
        | none => rfl
        | some v =>
          have hmem : (if u < v then (u, v) else (v, u)) ∈ ρ.edges := by
            split_ifs with hlt
            · exact PartialMatching.mem_edges_iff.mpr ⟨hlt, hu⟩
            · exact PartialMatching.mem_edges_iff.mpr
                ⟨lt_of_le_of_ne (not_lt.mp hlt) (ρ.adj hu).ne', ρ.symm hu⟩
          have hpos : 0 < ρ.size := Finset.card_pos.mpr ⟨_, hmem⟩
          omega
      · rintro rfl
        exact ⟨.refl _, by simp [ρ₀]⟩
    rw [hsub, Finset.card_singleton]
  have hfree0 : ρ₀.freeRight.card = 2 := by simp [ρ₀]
  have h1 := PartialMatching.card_extensions_sub_one_mul (by decide)
    (ρ := ρ₀) (ℓ := 2) (by decide) (by omega)
  rw [hfree0, hext2] at h1
  have hext1 : (ρ₀.extensions 2 1).card = 6 := by
    norm_num at h1
    exact h1
  have h0 := PartialMatching.card_extensions_sub_one_mul (by decide)
    (ρ := ρ₀) (ℓ := 1) (by decide) (by omega)
  rw [hfree0, hext1] at h0
  have hext0 : (ρ₀.extensions 2 0).card = 6 := by
    norm_num at h0
    omega
  exact ⟨hext2, hext1, hext0, PartialMatching.extensions_eq_empty_of_lt (by simp)⟩

/-- Instantiating `card_extensionsOfSize_add_mul_pow_le` and `bipartite_extensions_nonempty` on
`K_{3,2}`. -/
example :
    let ρ₀ : PartialMatching (bipartiteGraph 3 2) := PartialMatching.empty
    (ρ₀.extensionsOfSize 2).card * 1 ^ 2 ≤ (ρ₀.extensionsOfSize 0).card * (2 * 3) ^ 2 ∧
    (ρ₀.extensions 2 0).Nonempty := by
  intro ρ₀
  refine ⟨?_, PartialMatching.bipartite_extensions_nonempty (by decide) ρ₀ (by simp [ρ₀])⟩
  have h := PartialMatching.card_extensionsOfSize_add_mul_pow_le (ρ := ρ₀) (k := 0) (s := 2)
    (M := 2 * 3) (by simp [ρ₀]) fun τ hτ => by
      have hsz := (PartialMatching.mem_extensionsOfSize_iff.mp hτ).2
      have hl := τ.card_freeLeft_add_size
      have hr := τ.card_freeRight_add_size
      rw [τ.card_freeEdges_bipartite, show τ.freeLeft.card = 3 by omega,
        show τ.freeRight.card = 2 by omega]
  simpa [ρ₀] using h

/-- Non-bipartite check on the complete graph `⊤ : SimpleGraph (Fin 3)`. -/
example :
    let ρ₀ : PartialMatching (⊤ : SimpleGraph (Fin 3)) := .empty
    let ρ₁ := ρ₀.insertEdge 0 1 (by decide) rfl rfl
    ρ₁.size = 1 ∧ ρ₁.free.card = 1 ∧ (ρ₁.diff ρ₀).size = 1 ∧ ρ₁.eraseEdge 0 = ρ₀ := by
  intro ρ₀ ρ₁
  have hsz : ρ₁.size = 1 := by
    simpa [ρ₀] using PartialMatching.size_insertEdge ρ₀ (u := 0) (v := 1) (by decide) rfl rfl
  have hfree : ρ₁.free.card = 1 := by
    have h := ρ₁.card_free_add_two_mul_size
    rw [Fintype.card_fin, hsz] at h
    omega
  have hdiff : (ρ₁.diff ρ₀).size = 1 := by
    rw [PartialMatching.size_diff (PartialMatching.extends_empty ρ₁), hsz]
    simp
  exact ⟨hsz, hfree, hdiff, PartialMatching.eraseEdge_insertEdge ρ₀ (by decide) rfl rfl⟩

/-- Matching decision tree height, negation, determinism, and validity. -/
example :
    let T : MatchingTree (Fin 3 ⊕ₗ Fin 2) :=
      .queryVertex (toLex (Sum.inl 0)) fun u =>
        .queryVertex u fun v => .leaf (v == toLex (Sum.inl 0))
    T.height = 2 ∧
    T.neg.height = 2 ∧
    T.IsValid (PartialMatching.empty : PartialMatching (bipartiteGraph 3 2)) ∧
    T.IsValid match00 ∧
    MatchingTree.leaves match00 T = [(match00, true)] ∧
    ¬ (MatchingTree.leaf false : MatchingTree (Fin 2 ⊕ₗ Fin 1)).IsValid
        (PartialMatching.empty : PartialMatching (bipartiteGraph 2 1)) := by
  intro T
  have hheight : T.height = 2 := by decide
  have hvalid : T.IsValid (PartialMatching.empty : PartialMatching (bipartiteGraph 3 2)) := by
    intro π b hmem
    obtain ⟨u, ⟨hadj, hu⟩, humem⟩ :=
      (MatchingTree.mem_leaves_queryVertex_free_iff (PartialMatching.empty_toFun _)).mp hmem
    rw [MatchingTree.leaves_queryVertex_matched (u := toLex (Sum.inl 0)) (by simp)] at humem
    simp only [MatchingTree.leaves_leaf, beq_self_eq_true, List.mem_singleton,
      Prod.mk.injEq] at humem
    exact humem.2
  have hvalid00 : T.IsValid match00 := hvalid.mono (PartialMatching.extends_empty match00)
  have hmem00 : (match00, true) ∈
      MatchingTree.leaves (PartialMatching.empty : PartialMatching (bipartiteGraph 3 2)) T := by
    refine (MatchingTree.mem_leaves_queryVertex_free_iff (PartialMatching.empty_toFun _)).mpr
      ⟨toLex (Sum.inr 0), ⟨bipartiteGraph_adj_inl_inr 0 0, PartialMatching.empty_toFun _⟩, ?_⟩
    have hm : match00.toFun (toLex (Sum.inr 0)) = some (toLex (Sum.inl 0)) := by simp [match00]
    change (match00, true) ∈ MatchingTree.leaves match00
      (.queryVertex (toLex (Sum.inr 0)) fun v => .leaf (v == toLex (Sum.inl 0)))
    rw [MatchingTree.leaves_queryVertex_matched hm]
    simp
  have hdet : MatchingTree.leaves match00 T = [(match00, true)] :=
    MatchingTree.leaves_of_extends_mem_leaves hmem00 (.refl match00)
  exact ⟨hheight, by rw [MatchingTree.height_neg, hheight], hvalid, hvalid00, hdet,
    MatchingTree.not_isValid_leaf_false _⟩

/-- Boundary witness: querying an unmatched left vertex when `freeRight.card = 0 < height` yields
no leaves, showing `ρ.size + T.height ≤ N` in `exists_mem_leaves_of_height_le` is needed. -/
example :
    let ρ : PartialMatching (bipartiteGraph 2 1) :=
      PartialMatching.empty.insertEdge (toLex (Sum.inl 0)) (toLex (Sum.inr 0))
        (bipartiteGraph_adj_inl_inr 0 0) (PartialMatching.empty_toFun _)
        (PartialMatching.empty_toFun _)
    let T : MatchingTree (Fin 2 ⊕ₗ Fin 1) := .queryVertex (toLex (Sum.inl 1)) fun _ => .leaf true
    ρ.freeRight.card = 0 ∧ T.height = 1 ∧ MatchingTree.leaves ρ T = [] := by
  intro ρ T
  have hsz : ρ.size = 1 := by
    have h := PartialMatching.size_insertEdge
      (PartialMatching.empty : PartialMatching (bipartiteGraph 2 1))
      (bipartiteGraph_adj_inl_inr 0 0) (PartialMatching.empty_toFun _)
      (PartialMatching.empty_toFun _)
    rw [PartialMatching.size_empty] at h
    exact h
  have hfree : ρ.freeRight.card = 0 := by
    have := ρ.card_freeRight_add_size
    omega
  have hleaves : MatchingTree.leaves ρ T = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    rintro ⟨π, b⟩ hmem
    have h1 : ρ.toFun (toLex (Sum.inl 1)) = none := by decide
    obtain ⟨u, ⟨hadj, hu⟩, -⟩ := (MatchingTree.mem_leaves_queryVertex_free_iff h1).mp hmem
    obtain ⟨j, rfl⟩ := bipartiteGraph_adj_inl_iff.mp hadj
    have hpos : 0 < ρ.freeRight.card :=
      Finset.card_pos.mpr ⟨j, PartialMatching.mem_freeRight_iff.mpr hu⟩
    omega
  exact ⟨hfree, by decide, hleaves⟩

end CslibFrontierTests.Logics.Propositional.Frege.MatchingTree
