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

* Positive and negative `Consistent` / `union` witnesses on `PartialMatching 3 2`.
* Exact extension counts on `PHP^3_2` (`#extensions 2 = 1`, `#extensions 1 = 6`,
  `#extensions 0 = 6`) via `card_extensions_sub_one_mul`, plus `card_extensions_sub_mul_pow_le`
  and `extensions_nonempty`.
* `MatchingTree` evaluation, negation, determinism (`leaves_of_extends_mem_leaves`), leaf
  monotonicity (`exists_mem_leaves_of_mem_leaves_of_extends`), validity (`IsValid`,
  `not_isValid_leaf_false`), and a boundary witness on `PHP^2_1` where `height > freeHoles.card`
  produces `leaves = []`, showing the height hypothesis of `exists_mem_leaves_of_height_le` is
  needed.
-/

-- Regression tests intentionally export no declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.Logics.Propositional.Frege.MatchingTree

open Cslib.Logic.PL.PHP

private def match00 : PartialMatching 3 2 :=
  PartialMatching.empty.insert 0 0 (fun _ h => by cases h)

private def match11 : PartialMatching 3 2 :=
  PartialMatching.empty.insert 1 1 (fun _ h => by cases h)

private def match10 : PartialMatching 3 2 :=
  PartialMatching.empty.insert 1 0 (fun _ h => by cases h)

/-- Consistent matchings admit a least-upper-bound `union`; colliding matchings are inconsistent. -/
example :
    PartialMatching.Consistent match00 match11 ∧
    ¬ PartialMatching.Consistent match00 match10 ∧
    ∀ h : PartialMatching.Consistent match00 match11,
      (match00.union match11 h).toFun 0 = some 0 ∧
      (match00.union match11 h).toFun 1 = some 1 ∧
      (match00.union match11 h).toFun 2 = none := by
  refine ⟨by decide, by decide, fun h => ⟨?_, ?_, ?_⟩⟩
  · exact (PartialMatching.extends_union_left match00 match11 h) 0 0 (by simp [match00])
  · exact (PartialMatching.extends_union_right match00 match11 h) 1 1 (by simp [match11])
  · simp [PartialMatching.union, match00, match11, PartialMatching.insert]

/-- Exact extension counts for `PHP^3_2`: `1` at `ℓ = 2`, `6` at `ℓ = 1`, `6` at `ℓ = 0`. -/
example :
    ((PartialMatching.empty (m := 3) (n := 2)).extensions 2).card = 1 ∧
    ((PartialMatching.empty (m := 3) (n := 2)).extensions 1).card = 6 ∧
    ((PartialMatching.empty (m := 3) (n := 2)).extensions 0).card = 6 := by
  have hext2 : ((PartialMatching.empty (m := 3) (n := 2)).extensions 2).card = 1 := by
    have hsub : (PartialMatching.empty (m := 3) (n := 2)).extensions 2 =
        {PartialMatching.empty} := by
      ext ρ
      simp only [PartialMatching.mem_extensions_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hfree⟩
        have hsz := ρ.card_freeHoles_add_size
        have hsz0 : ρ.size = 0 := by omega
        ext i
        cases hi : ρ.toFun i with
        | none => rfl
        | some j =>
          have hmem : i ∈ ρ.dom := PartialMatching.mem_dom_iff.mpr ⟨j, hi⟩
          have hpos : 0 < ρ.size := Finset.card_pos.mpr ⟨i, hmem⟩
          omega
      · rintro rfl
        exact ⟨.refl _, by simp⟩
    rw [hsub, Finset.card_singleton]
  have h1 := PartialMatching.card_extensions_sub_one_mul (by decide)
    (ρ := PartialMatching.empty (m := 3) (n := 2)) (ℓ := 2) (by decide) (by simp)
  simp only [PartialMatching.freeHoles_empty, Finset.card_univ, Fintype.card_fin] at h1
  rw [hext2] at h1
  have hext1 : ((PartialMatching.empty (m := 3) (n := 2)).extensions 1).card = 6 := by
    norm_num at h1; exact h1
  have h0 := PartialMatching.card_extensions_sub_one_mul (by decide)
    (ρ := PartialMatching.empty (m := 3) (n := 2)) (ℓ := 1) (by decide) (by simp)
  simp only [PartialMatching.freeHoles_empty, Finset.card_univ, Fintype.card_fin] at h0
  rw [hext1] at h0
  have hext0 : ((PartialMatching.empty (m := 3) (n := 2)).extensions 0).card = 6 := by
    norm_num at h0; omega
  exact ⟨hext2, hext1, hext0⟩

/-- Instantiating `card_extensions_sub_mul_pow_le` and `extensions_nonempty` on `PHP^3_2`. -/
example :
    ((PartialMatching.empty (m := 3) (n := 2)).extensions 0).card * 1 ^ 2 ≤
      ((PartialMatching.empty (m := 3) (n := 2)).extensions 2).card * (2 * 3) ^ 2 ∧
    ((PartialMatching.empty (m := 3) (n := 2)).extensions 0).Nonempty := by
  refine ⟨?_, PartialMatching.extensions_nonempty (by decide) _ (by simp)⟩
  have h := PartialMatching.card_extensions_sub_mul_pow_le
    (ρ := PartialMatching.empty (m := 3) (n := 2)) (ℓ := 2) (s := 2) (by decide) (by simp)
  simpa using h

/-- Matching decision tree height, negation, determinism, validity, and leaf nonemptiness. -/
example :
    let T : MatchingTree 3 2 :=
      .queryPigeon 0 fun j =>
        .queryHole j fun i => .leaf (i == 0)
    T.height = 2 ∧
    T.neg.height = 2 ∧
    T.IsValid PartialMatching.empty ∧
    T.IsValid match00 ∧
    MatchingTree.leaves match00 T = [(match00, true)] ∧
    ¬ (MatchingTree.leaf (m := 2) (n := 1) false).IsValid PartialMatching.empty := by
  intro T
  have hheight : T.height = 2 := by decide
  have hvalid : T.IsValid PartialMatching.empty := by
    intro π b hmem
    obtain ⟨j, -, hjmem⟩ := List.mem_flatMap.mp hmem
    split_ifs at hjmem with hj
    · have h0 : (PartialMatching.empty.insert (0 : Fin 3) j hj).toFun 0 = some j :=
        PartialMatching.insert_toFun_self _ hj
      have hnot : ¬ ∀ i', (PartialMatching.empty.insert (0 : Fin 3) j hj).toFun i' ≠ some j :=
        fun h => h 0 h0
      have hinv : (PartialMatching.empty.insert (0 : Fin 3) j hj).inv j = some 0 :=
        PartialMatching.inv_eq_some_iff _ |>.mpr h0
      simp only [MatchingTree.leaves, hnot, ↓reduceDIte, hinv, List.mem_singleton,
        Prod.mk.injEq] at hjmem
      simpa using hjmem.2.symm
    · cases hjmem
  have hvalid00 : T.IsValid match00 :=
    hvalid.mono (PartialMatching.extends_empty match00)
  have hmem00 : (match00, true) ∈ MatchingTree.leaves PartialMatching.empty T := by
    refine List.mem_flatMap.mpr ⟨0, List.mem_finRange 0, ?_⟩
    have hj : ∀ i' : Fin 3, (PartialMatching.empty : PartialMatching 3 2).toFun i' ≠ some 0 :=
      fun _ h => by cases h
    have h0 : match00.toFun 0 = some 0 := PartialMatching.insert_toFun_self _ hj
    have hnot : ¬ ∀ i', match00.toFun i' ≠ some 0 := fun h => h 0 h0
    have hinv : match00.inv 0 = some 0 := PartialMatching.inv_eq_some_iff _ |>.mpr h0
    split_ifs
    change (match00, true) ∈ MatchingTree.leaves match00 (.queryHole 0 fun i => .leaf (i == 0))
    simp [MatchingTree.leaves, hnot, hinv]
  have hdet : MatchingTree.leaves match00 T = [(match00, true)] :=
    MatchingTree.leaves_of_extends_mem_leaves hmem00 (PartialMatching.Extends.refl match00)
  exact ⟨hheight, by rw [MatchingTree.height_neg, hheight], hvalid, hvalid00, hdet,
    MatchingTree.not_isValid_leaf_false _⟩

/-- Boundary witness: querying an unmatched pigeon when `freeHoles.card = 0 < height` yields
no leaves, showing `T.height ≤ ρ.freeHoles.card` in `exists_mem_leaves_of_height_le` is needed. -/
example :
    let ρ : PartialMatching 2 1 := PartialMatching.empty.insert 0 0 (fun _ h => by cases h)
    let T : MatchingTree 2 1 := .queryPigeon 1 fun _ => .leaf true
    ρ.freeHoles.card = 0 ∧ T.height = 1 ∧ MatchingTree.leaves ρ T = [] := by
  intro ρ T
  have hfree : ρ.freeHoles.card = 0 := by
    have h := PartialMatching.card_freeHoles_insert
      (PartialMatching.empty (m := 2) (n := 1)) (i := 0) (j := 0) rfl (fun _ h => by cases h)
    simpa [ρ] using h
  have hleaves : MatchingTree.leaves ρ T = [] := by
    have h1 : ρ.toFun 1 = none := PartialMatching.insert_toFun_ne _ _ (by decide)
    have h0 : ¬ ∀ i' : Fin 2, ρ.toFun i' ≠ some 0 := fun h =>
      h 0 (PartialMatching.insert_toFun_self (PartialMatching.empty (m := 2) (n := 1)) _)
    simp only [T, MatchingTree.leaves, h1]
    refine List.flatMap_eq_nil_iff.mpr fun j _ => ?_
    obtain rfl : j = 0 := Fin.eq_zero j
    simp [h0]
  exact ⟨hfree, by decide, hleaves⟩

end CslibFrontierTests.Logics.Propositional.Frege.MatchingTree
