/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.SearchTree.Basic
public import CslibFrontier.DataStructure.SearchTree.Cost
public import CslibFrontier.Init
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Tree.Basic
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.List.Perm.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-`Real` Wilber First Interleave Lower Bound and Exact Bit-Reversal Dynamic-BST Separation

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
offline dynamic binary search tree lower-bound theory (Wilber, *SIAM J. Comput.* 18:56–67, 1989;
Demaine, Harmon, Iacono, and Pătraşcu, *SIAM J. Comput.* 37:240–251, 2007):

1. **Zero-Additive-Loss Wilber I Lower Bound:** `interleaveBound P xs ≤ 2 * (Us.map card).sum`
   across every offline clairvoyant root-subtree-restructuring execution `IsValidDynBSTExec` and
   every static reference BST `P`, paired with `interleaveBound P xs ≤ staticBSTCost P xs`.
2. **Exact Bit-Reversal Interleave & Same-Frequency Separation:** exact `k · 2^k + k + 2 - 2 · 2^k`
   interleave and `k · 2^k + k + 2 - 2^k` uniform `optStaticBSTCost` on `bitRevSeq k`, forcing
   `(k - 2) · 2^(k - 1) + 2` offline cost while `List.range (2 ^ k)` executes in cost `2 · 2^k - 1`.

## Main definitions

* `staticBSTCost`: node-visit search cost of an access sequence on a fixed static BST.
* `optStaticBSTCost`: minimum static-BST search cost over all ordered BSTs representing a key set.
* `untouchedFringe`: ordered list of untouched maximal subtrees hanging off a root-closed subset.
* `IsRootClosed`: predicate asserting that a node subset forms a root-containing subtree (or `∅`).
* `IsValidDynBSTStep`: single offline dynamic-BST access and root-subtree restructuring step.
* `IsValidDynBSTExec`: multi-step offline clairvoyant dynamic-BST execution trace.
* `regionAlternationsAux`: accumulator counting left-right region alternations along a sequence.
* `regionAlternations`: total left-right region alternations of an access sequence.
* `interleaveBound`: Wilber's first interleave lower bound summed over left-splitting nodes.
* `bitReverseNat`: computable `k`-bit reversal of a natural number into `[0, 2 ^ k)`.
* `bitRevSeq`: bit-reversal permutation of `List.range (2 ^ k)`.
* `rightDyadicBST`: balanced right-half dyadic reference BST on `[a, a + (2 ^ h - 1))`.
* `dyadicRefBST`: canonical dyadic reference BST on `[lo, lo + 2 ^ k)`.

## Main results

* `interleaveBound_le_two_mul_dynBSTCost`: zero-additive-loss Wilber I bound against every offline
  dynamic-BST execution and against the static reference tree cost.
* `bitRevSeq_exact_interleave_and_optStatic`: exact bit-reversal interleave and optimal static-BST
  cost identities on `bitRevSeq k` and `List.range (2 ^ k)` for `k ≥ 1`.
* `dynBST_bitRev_lower_bound_and_range_linear`: offline dynamic-BST lower bound on `bitRevSeq k`
  contrasted with exact `2 * 2 ^ k - 1` sequential execution cost on `List.range (2 ^ k)`.

## References

* [Knuth1971]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.DataStructure.SplayTree

open Cslib.DataStructure.SearchTree (elements Ordered searchVisits)

/-- Node-visit search cost of executing `xs` on a fixed static BST `tStar`. -/
@[expose] def staticBSTCost {α : Type*} [LinearOrder α] (tStar : BinaryTree α)
    (xs : List α) : ℕ :=
  (xs.map fun x => searchVisits x tStar).sum

open scoped Classical in
/-- Minimum static-BST search cost over all ordered BSTs representing key set `s` ([Knuth1971]). -/
@[expose] noncomputable def optStaticBSTCost {α : Type*} [LinearOrder α]
    (s : Finset α) (xs : List α) : ℕ :=
  sInf {c : ℕ | ∃ tStar : BinaryTree α, Ordered tStar ∧ elements tStar = s ∧
    staticBSTCost tStar xs = c}

/-- Ordered list of untouched maximal subtrees hanging off a root-closed node subset `U` of `t`. -/
@[expose] def untouchedFringe {α : Type*} [DecidableEq α] (U : Finset α) :
    BinaryTree α → List (BinaryTree α)
  | .nil => [.nil]
  | .node a l r =>
    if a ∈ U then untouchedFringe U l ++ untouchedFringe U r else [.node a l r]

/-- `U` induces a connected root-containing subtree of `t` (or is empty). -/
@[expose] def IsRootClosed {α : Type*} [LinearOrder α] (U : Finset α) : BinaryTree α → Prop
  | .nil => True
  | .node a l r =>
    (a ∈ U → IsRootClosed U l ∧ IsRootClosed U r) ∧
    (a ∉ U → ∀ y ∈ elements (.node a l r), y ∉ U)

/-- One valid offline dynamic-BST access step serving key `x`, restructuring a root-closed subset
`U ⊆ elements t` (`x ∈ U`) while preserving `untouchedFringe U` verbatim and paying `U.card`. -/
@[expose] def IsValidDynBSTStep {α : Type*} [LinearOrder α]
    (t t' : BinaryTree α) (U : Finset α) (x : α) : Prop :=
  Ordered t ∧ Ordered t' ∧ elements t' = elements t ∧
  U ⊆ elements t ∧ x ∈ U ∧ IsRootClosed U t ∧ IsRootClosed U t' ∧
  untouchedFringe U t' = untouchedFringe U t

/-- Multi-step offline clairvoyant dynamic-BST execution for `xs` with touched-set trace `Us`. -/
inductive IsValidDynBSTExec {α : Type*} [LinearOrder α] :
    BinaryTree α → List α → List (Finset α) → Prop
  /-- Empty access sequence from any valid BST `t`. -/
  | nil {t : BinaryTree α} (ht : Ordered t) : IsValidDynBSTExec t [] []
  /-- Serve head access `x` via `IsValidDynBSTStep t t' U x` and continue on `xs` from `t'`. -/
  | cons {t t' : BinaryTree α} {x : α} {xs : List α} {U : Finset α} {Us : List (Finset α)} :
      IsValidDynBSTStep t t' U x → IsValidDynBSTExec t' xs Us →
      IsValidDynBSTExec t (x :: xs) (U :: Us)

/-- Accumulator counting `L ↔ R` alternations (`some false` = `A`, `some true` = `B`). -/
@[expose] def regionAlternationsAux {α : Type*} [DecidableEq α] (A B : Finset α) :
    Option Bool → List α → ℕ
  | _, [] => 0
  | prev, x :: rest =>
    if x ∈ A then
      (match prev with | some true => 1 | _ => 0) + regionAlternationsAux A B (some false) rest
    else if x ∈ B then
      (match prev with | some false => 1 | _ => 0) + regionAlternationsAux A B (some true) rest
    else regionAlternationsAux A B prev rest

/-- Number of `L ↔ R` side alternations when scanning `xs` restricted to `(A, B)`. -/
@[expose] def regionAlternations {α : Type*} [DecidableEq α] (A B : Finset α)
    (xs : List α) : ℕ :=
  regionAlternationsAux A B none xs

/-- **Wilber's First Interleave Bound** `IB(P, xs)` summed over all left-splitting nodes of `P`. -/
@[expose] def interleaveBound {α : Type*} [LinearOrder α] : BinaryTree α → List α → ℕ
  | .nil, _ => 0
  | .node v l r, xs =>
    (match l with
      | .nil => 0
      | .node a ll lr =>
        regionAlternations (elements (.node a ll lr)) (insert v (elements r)) xs) +
    interleaveBound l xs + interleaveBound r xs

/-! ### Private helpers for Wilber's first interleave lower bound -/

section WilberProof

variable {α : Type*} [LinearOrder α]

private def visitsIn (t : BinaryTree α) (x : α) : ℕ :=
  if x ∈ elements t then searchVisits x t else 0

private theorem visitsIn_le_searchVisits (t : BinaryTree α) (x : α) :
    visitsIn t x ≤ searchVisits x t := by
  simp only [visitsIn]
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

private theorem visitsIn_node {a : α} {l r : BinaryTree α} (h : Ordered (.node a l r)) (x : α) :
    visitsIn (.node a l r) x =
      (if x ∈ elements (.node a l r) then 1 else 0) + visitsIn l x + visitsIn r x := by
  obtain ⟨_, _, hla, har⟩ := h
  simp only [visitsIn]
  by_cases hx : x ∈ elements (.node a l r)
  · simp only [hx, ↓reduceIte, searchVisits]
    rcases SearchTree.mem_elements_node.mp hx with rfl | hxl | hxr
    · have hnl : x ∉ elements l := fun h1 => lt_irrefl x (hla x h1)
      have hnr : x ∉ elements r := fun h1 => lt_irrefl x (har x h1)
      simp only [lt_irrefl, ↓reduceIte, hnl, hnr, Nat.add_zero]
    · have hxa : x < a := hla x hxl
      have hnr : x ∉ elements r := fun h1 => lt_asymm hxa (har x h1)
      simp only [hxa, ↓reduceIte, hxl, hnr, Nat.add_zero]
    · have hax : a < x := har x hxr
      have hna : ¬ x < a := not_lt_of_gt hax
      have hnl : x ∉ elements l := fun h1 => lt_asymm hax (hla x h1)
      simp only [hna, hax, ↓reduceIte, hnl, hxr, Nat.add_zero]
  · have hnl : x ∉ elements l := fun h1 =>
      hx (SearchTree.mem_elements_node.mpr (Or.inr (Or.inl h1)))
    have hnr : x ∉ elements r := fun h1 =>
      hx (SearchTree.mem_elements_node.mpr (Or.inr (Or.inr h1)))
    simp only [hx, hnl, hnr, ↓reduceIte, Nat.add_zero]

private theorem regionAlternationsAux_le_count {β : Type*} [DecidableEq β]
    (A B : Finset β) (prev : Option Bool) (xs : List β) :
    regionAlternationsAux A B prev xs ≤ (xs.map fun x => if x ∈ A ∪ B then 1 else 0).sum := by
  induction xs generalizing prev with
  | nil => simp only [regionAlternationsAux, List.map_nil, List.sum_nil, le_rfl]
  | cons x rest ih =>
    simp only [regionAlternationsAux, List.map_cons, List.sum_cons]
    by_cases hxA : x ∈ A
    · have hxAB : x ∈ A ∪ B := Finset.mem_union_left B hxA
      simp only [hxA, hxAB, ↓reduceIte]
      have hrest := ih (some false)
      cases prev with
      | none => dsimp only; omega
      | some b => cases b <;> dsimp only <;> omega
    · by_cases hxB : x ∈ B
      · have hxAB : x ∈ A ∪ B := Finset.mem_union_right A hxB
        simp only [hxA, hxB, hxAB, ↓reduceIte]
        have hrest := ih (some true)
        cases prev with
        | none => dsimp only; omega
        | some b => cases b <;> dsimp only <;> omega
      · have hxAB : x ∉ A ∪ B := by
          intro h
          rcases Finset.mem_union.mp h with hA | hB
          · exact hxA hA
          · exact hxB hB
        simp only [hxA, hxB, hxAB, ↓reduceIte, Nat.zero_add]
        exact ih prev

private theorem interleaveBound_le_visitsIn {P : BinaryTree α} (hP : Ordered P) (xs : List α) :
    interleaveBound P xs ≤ (xs.map (visitsIn P)).sum := by
  induction P with
  | nil => simp only [interleaveBound, Nat.zero_le]
  | node v l r ihl ihr =>
    have hsum : (xs.map (visitsIn (.node v l r))).sum =
        (xs.map fun x => if x ∈ elements (.node v l r) then 1 else 0).sum +
        (xs.map (visitsIn l)).sum + (xs.map (visitsIn r)).sum := by
      have h1 : xs.map (visitsIn (.node v l r)) =
          xs.map fun x => ((if x ∈ elements (.node v l r) then 1 else 0) + visitsIn l x) +
            visitsIn r x := by
        refine List.map_congr_left fun x _ => ?_
        exact visitsIn_node hP x
      rw [h1, List.sum_map_add, List.sum_map_add]
    rw [hsum]
    have hl := ihl hP.1
    have hr := ihr hP.2.1
    cases l with
    | nil =>
      simp only [interleaveBound, Nat.zero_add]
      omega
    | node a ll lr =>
      conv_lhs => rw [interleaveBound.eq_def]
      dsimp only
      have hunion : elements (.node a ll lr) ∪ insert v (elements r) =
          elements (.node v (.node a ll lr) r) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, SearchTree.mem_elements_node]
        tauto
      have hroot : regionAlternations (elements (.node a ll lr)) (insert v (elements r)) xs ≤
          (xs.map fun x => if x ∈ elements (.node v (.node a ll lr) r) then 1 else 0).sum := by
        rw [← hunion]
        exact regionAlternationsAux_le_count _ _ none xs
      omega

private theorem interleaveBound_le_staticBSTCost {P : BinaryTree α} (hP : Ordered P) (xs : List α) :
    interleaveBound P xs ≤ staticBSTCost P xs :=
  (interleaveBound_le_visitsIn hP xs).trans
    (List.sum_le_sum fun x _ => visitsIn_le_searchVisits P x)

private def subtreeAt : BinaryTree α → α → BinaryTree α
  | .nil, _ => .nil
  | .node a l r, x =>
    if x < a then subtreeAt l x
    else if a < x then subtreeAt r x
    else .node a l r

private theorem subtreeAt_ordered {t : BinaryTree α} (ht : Ordered t) (x : α) :
    Ordered (subtreeAt t x) := by
  induction t with
  | nil => exact trivial
  | node a l r ihl ihr =>
    simp only [subtreeAt]
    split_ifs
    · exact ihl ht.1
    · exact ihr ht.2.1
    · exact ht

private theorem elements_subtreeAt_subset {t : BinaryTree α} (ht : Ordered t) (x : α) :
    elements (subtreeAt t x) ⊆ elements t := by
  induction t with
  | nil => exact Finset.Subset.refl _
  | node a l r ihl ihr =>
    simp only [subtreeAt]
    split_ifs
    · intro y hy
      exact SearchTree.mem_elements_node.mpr (Or.inr (Or.inl (ihl ht.1 hy)))
    · intro y hy
      exact SearchTree.mem_elements_node.mpr (Or.inr (Or.inr (ihr ht.2.1 hy)))
    · exact Finset.Subset.refl _

private theorem subtreeAt_eq_node_of_mem {t : BinaryTree α} (ht : Ordered t) {x : α}
    (hx : x ∈ elements t) : ∃ l r, subtreeAt t x = .node x l r := by
  induction t with
  | nil => simp only [elements, Finset.notMem_empty] at hx
  | node a l r ihl ihr =>
    obtain ⟨hl, hr, hla, har⟩ := ht
    rcases SearchTree.mem_elements_node.mp hx with rfl | hxl | hxr
    · exact ⟨l, r, by simp only [subtreeAt, lt_irrefl, ↓reduceIte]⟩
    · have hxa : x < a := hla x hxl
      simpa only [subtreeAt, hxa, ↓reduceIte] using ihl hl hxl
    · have hax : a < x := har x hxr
      have hna : ¬ x < a := not_lt_of_gt hax
      simpa only [subtreeAt, hna, hax, ↓reduceIte] using ihr hr hxr

private theorem subtreeAt_subtreeAt {t : BinaryTree α} (ht : Ordered t) {x y : α}
    (hy : y ∈ elements (subtreeAt t x)) :
    subtreeAt (subtreeAt t x) y = subtreeAt t y := by
  induction t with
  | nil => simp only [subtreeAt, elements, Finset.notMem_empty] at hy
  | node a l r ihl ihr =>
    obtain ⟨hl, hr, hla, har⟩ := ht
    simp only [subtreeAt] at hy ⊢
    split_ifs at hy with hxa hax
    · have hyl : y ∈ elements l := elements_subtreeAt_subset hl x hy
      have hya : y < a := hla y hyl
      simp only [hxa, hya, ↓reduceIte]
      exact ihl hl hy
    · have hyr : y ∈ elements r := elements_subtreeAt_subset hr x hy
      have hay : a < y := har y hyr
      have hny : ¬ y < a := not_lt_of_gt hay
      simp only [hxa, hax, hny, hay, ↓reduceIte]
      exact ihr hr hy
    · simp only [hxa, hax, ↓reduceIte, subtreeAt]

private theorem numNodes_subtreeAt_le_self (t : BinaryTree α) (y : α) :
    (subtreeAt t y).numNodes ≤ t.numNodes := by
  induction t with
  | nil => exact le_rfl
  | node a l r ihl ihr =>
    simp only [subtreeAt]
    split_ifs <;> simp only [BinaryTree.numNodes] <;> omega

private theorem numNodes_subtreeAt_le {t : BinaryTree α} (ht : Ordered t) {x y : α}
    (hy : y ∈ elements (subtreeAt t x)) :
    (subtreeAt t y).numNodes ≤ (subtreeAt t x).numNodes := by
  rw [← subtreeAt_subtreeAt ht hy]
  exact numNodes_subtreeAt_le_self (subtreeAt t x) y

private theorem numNodes_subtreeAt_lt {t : BinaryTree α} (ht : Ordered t) {x y : α}
    (hx : x ∈ elements t) (hy : y ∈ elements (subtreeAt t x)) (hne : y ≠ x) :
    (subtreeAt t y).numNodes < (subtreeAt t x).numNodes := by
  rw [← subtreeAt_subtreeAt ht hy]
  obtain ⟨l, r, hsub⟩ := subtreeAt_eq_node_of_mem ht hx
  rw [hsub] at hy ⊢
  rcases lt_or_gt_of_ne hne with hyx | hxy
  · simp only [subtreeAt, hyx, ↓reduceIte, BinaryTree.numNodes]
    have h := numNodes_subtreeAt_le_self l y
    omega
  · have hny : ¬ y < x := not_lt_of_gt hxy
    simp only [subtreeAt, hny, hxy, ↓reduceIte, BinaryTree.numNodes]
    have h := numNodes_subtreeAt_le_self r y
    omega

private theorem subtreeAt_mem_of_isRootClosed {t : BinaryTree α} {U : Finset α}
    (ht : Ordered t) (hrc : IsRootClosed U t) {x y : α}
    (hy : y ∈ elements (subtreeAt t x)) (hyU : y ∈ U) : x ∈ U := by
  induction t with
  | nil => simp only [subtreeAt, elements, Finset.notMem_empty] at hy
  | node a l r ihl ihr =>
    have haU : a ∈ U := by
      by_contra haU
      exact hrc.2 haU y (elements_subtreeAt_subset ht x hy) hyU
    obtain ⟨hrcL, hrcR⟩ := hrc.1 haU
    simp only [subtreeAt] at hy
    split_ifs at hy with hxa hax
    · exact ihl ht.1 hrcL hy
    · exact ihr ht.2.1 hrcR hy
    · have hxe : x = a := le_antisymm (not_lt.mp hax) (not_lt.mp hxa)
      exact hxe ▸ haU

private theorem elements_mem_untouchedFringe_subset {U : Finset α} {t T : BinaryTree α}
    (hT : T ∈ untouchedFringe U t) : elements T ⊆ elements t := by
  induction t with
  | nil =>
    simp only [untouchedFringe, List.mem_singleton] at hT
    rw [hT]
  | node a l r ihl ihr =>
    simp only [untouchedFringe] at hT
    split_ifs at hT
    · rcases List.mem_append.mp hT with hL | hR
      · intro y hy
        exact SearchTree.mem_elements_node.mpr (Or.inr (Or.inl (ihl hL hy)))
      · intro y hy
        exact SearchTree.mem_elements_node.mpr (Or.inr (Or.inr (ihr hR hy)))
    · simp only [List.mem_singleton] at hT
      rw [hT]

private theorem subtreeAt_eq_of_mem_untouchedFringe {U : Finset α} {t T : BinaryTree α}
    (ht : Ordered t) (hT : T ∈ untouchedFringe U t) {w : α} (hw : w ∈ elements T) :
    subtreeAt t w = subtreeAt T w := by
  induction t with
  | nil =>
    simp only [untouchedFringe, List.mem_singleton] at hT
    rw [hT]
  | node a l r ihl ihr =>
    obtain ⟨hl, hr, hla, har⟩ := ht
    simp only [untouchedFringe] at hT
    split_ifs at hT
    · rcases List.mem_append.mp hT with hL | hR
      · have hwl : w ∈ elements l := elements_mem_untouchedFringe_subset hL hw
        have hwa : w < a := hla w hwl
        simp only [subtreeAt, hwa, ↓reduceIte]
        exact ihl hl hL
      · have hwr : w ∈ elements r := elements_mem_untouchedFringe_subset hR hw
        have haw : a < w := har w hwr
        have hnw : ¬ w < a := not_lt_of_gt haw
        simp only [subtreeAt, hnw, haw, ↓reduceIte]
        exact ihr hr hR
    · simp only [List.mem_singleton] at hT
      rw [hT]

private theorem exists_mem_untouchedFringe {U : Finset α} {t : BinaryTree α}
    (hrc : IsRootClosed U t) {w : α} (hw : w ∈ elements t) (hwU : w ∉ U) :
    ∃ T ∈ untouchedFringe U t, w ∈ elements T := by
  induction t with
  | nil => simp only [elements, Finset.notMem_empty] at hw
  | node a l r ihl ihr =>
    by_cases haU : a ∈ U
    · obtain ⟨hrcL, hrcR⟩ := hrc.1 haU
      rcases SearchTree.mem_elements_node.mp hw with rfl | hwl | hwr
      · exact absurd haU hwU
      · obtain ⟨T, hT, hwT⟩ := ihl hrcL hwl
        refine ⟨T, ?_, hwT⟩
        simp only [untouchedFringe, haU, ↓reduceIte]
        exact List.mem_append_left _ hT
      · obtain ⟨T, hT, hwT⟩ := ihr hrcR hwr
        refine ⟨T, ?_, hwT⟩
        simp only [untouchedFringe, haU, ↓reduceIte]
        exact List.mem_append_right _ hT
    · refine ⟨.node a l r, ?_, hw⟩
      simp only [untouchedFringe, haU, ↓reduceIte, List.mem_singleton]

private theorem subtreeAt_eq_of_notMem_U {t t' : BinaryTree α} {U : Finset α} {x w : α}
    (hstep : IsValidDynBSTStep t t' U x) (hw : w ∈ elements t) (hwU : w ∉ U) :
    subtreeAt t' w = subtreeAt t w := by
  obtain ⟨ht, ht', _, _, _, hrc, _, hfringe⟩ := hstep
  obtain ⟨T, hT, hwT⟩ := exists_mem_untouchedFringe hrc hw hwU
  have hT' : T ∈ untouchedFringe U t' := hfringe ▸ hT
  rw [subtreeAt_eq_of_mem_untouchedFringe ht' hT' hwT,
    subtreeAt_eq_of_mem_untouchedFringe ht hT hwT]

private def IsConvexIn (S E : Finset α) : Prop :=
  ∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ E, x ≤ y → y ≤ z → y ∈ S

private theorem isConvexIn_of_subset {S E₁ E₂ : Finset α} (hconv : IsConvexIn S E₂)
    (hsub : E₁ ⊆ E₂) : IsConvexIn S E₁ :=
  fun x hx z hz y hy hxy hyz => hconv x hx z hz y (hsub hy) hxy hyz

private def shallowest (S : Finset α) : BinaryTree α → Option α
  | .nil => none
  | .node a l r =>
    if a ∈ S then some a
    else if ∃ x ∈ S, x < a then shallowest S l
    else shallowest S r

private theorem shallowest_spec {t : BinaryTree α} {S : Finset α}
    (ht : Ordered t) (hsub : S ⊆ elements t) (hne : S.Nonempty)
    (hconv : IsConvexIn S (elements t)) :
    ∃ z, shallowest S t = some z ∧ z ∈ S ∧ S ⊆ elements (subtreeAt t z) := by
  induction t with
  | nil =>
    obtain ⟨x, hx⟩ := hne
    have := hsub hx
    simp only [elements, Finset.notMem_empty] at this
  | node a l r ihl ihr =>
    obtain ⟨hl, hr, hla, har⟩ := ht
    by_cases haS : a ∈ S
    · refine ⟨a, ?_, haS, ?_⟩
      · simp only [shallowest, haS, ↓reduceIte]
      · simp only [subtreeAt, lt_irrefl, ↓reduceIte]
        exact hsub
    · by_cases hlt : ∃ x ∈ S, x < a
      · obtain ⟨x₀, hx₀S, hx₀lt⟩ := hlt
        have hall : ∀ y ∈ S, y < a := by
          intro y hyS
          by_contra hny
          have hay : a ≤ y := not_lt.mp hny
          have haE : a ∈ elements (.node a l r) := SearchTree.mem_elements_node.mpr (Or.inl rfl)
          exact haS (hconv x₀ hx₀S y hyS a haE (le_of_lt hx₀lt) hay)
        have hsubL : S ⊆ elements l := by
          intro y hyS
          rcases SearchTree.mem_elements_node.mp (hsub hyS) with rfl | hyl | hyr
          · exact absurd (hall y hyS) (lt_irrefl y)
          · exact hyl
          · exact absurd (har y hyr) (not_lt_of_gt (hall y hyS))
        have hconvL : IsConvexIn S (elements l) :=
          isConvexIn_of_subset hconv fun y hy =>
            SearchTree.mem_elements_node.mpr (Or.inr (Or.inl hy))
        obtain ⟨z, hsh, hzS, hsubz⟩ := ihl hl hsubL hconvL
        refine ⟨z, ?_, hzS, ?_⟩
        · simp only [shallowest, haS, ↓reduceIte]
          have hcond : ∃ x ∈ S, x < a := ⟨x₀, hx₀S, hx₀lt⟩
          simp only [hcond, ↓reduceIte, hsh]
        · have hza : z < a := hall z hzS
          simpa only [subtreeAt, hza, ↓reduceIte] using hsubz
      · have hall : ∀ y ∈ S, a < y := by
          intro y hyS
          have hay : a ≤ y := not_lt.mp fun hya => hlt ⟨y, hyS, hya⟩
          exact lt_of_le_of_ne hay fun h => haS (h ▸ hyS)
        have hsubR : S ⊆ elements r := by
          intro y hyS
          rcases SearchTree.mem_elements_node.mp (hsub hyS) with rfl | hyl | hyr
          · exact absurd (hall y hyS) (lt_irrefl y)
          · exact absurd (hla y hyl) (not_lt_of_gt (hall y hyS))
          · exact hyr
        have hconvR : IsConvexIn S (elements r) :=
          isConvexIn_of_subset hconv fun y hy =>
            SearchTree.mem_elements_node.mpr (Or.inr (Or.inr hy))
        obtain ⟨z, hsh, hzS, hsubz⟩ := ihr hr hsubR hconvR
        refine ⟨z, ?_, hzS, ?_⟩
        · simp only [shallowest, haS, hlt, ↓reduceIte, hsh]
        · have haz : a < z := hall z hzS
          have hnz : ¬ z < a := not_lt_of_gt haz
          simpa only [subtreeAt, hnz, haz, ↓reduceIte] using hsubz

private theorem shallowest_eq_some_of_subset {t : BinaryTree α} {S : Finset α} {z : α}
    (ht : Ordered t) (hz : z ∈ S) (hsubz : S ⊆ elements (subtreeAt t z)) :
    shallowest S t = some z := by
  induction t with
  | nil =>
    have := hsubz hz
    simp only [subtreeAt, elements, Finset.notMem_empty] at this
  | node a l r ihl ihr =>
    obtain ⟨hl, hr, hla, har⟩ := ht
    rcases lt_trichotomy z a with hza | rfl | haz
    · simp only [subtreeAt, hza, ↓reduceIte] at hsubz
      have hsubL : S ⊆ elements l := hsubz.trans (elements_subtreeAt_subset hl z)
      have haS : a ∉ S := fun ha => lt_irrefl a (hla a (hsubL ha))
      have hlt : ∃ x ∈ S, x < a := ⟨z, hz, hza⟩
      simp only [shallowest, haS, hlt, ↓reduceIte]
      exact ihl hl hsubz
    · simp only [shallowest, hz, ↓reduceIte]
    · have hnz : ¬ z < a := not_lt_of_gt haz
      simp only [subtreeAt, hnz, haz, ↓reduceIte] at hsubz
      have hsubR : S ⊆ elements r := hsubz.trans (elements_subtreeAt_subset hr z)
      have haS : a ∉ S := fun ha => lt_irrefl a (har a (hsubR ha))
      have hlt : ¬ ∃ x ∈ S, x < a := by
        rintro ⟨x, hxS, hxa⟩
        exact lt_asymm hxa (har x (hsubR hxS))
      simp only [shallowest, haS, hlt, ↓reduceIte]
      exact ihr hr hsubz

private def IsSplitPair (A B E : Finset α) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ⊆ E ∧ B ⊆ E ∧
  IsConvexIn A E ∧ IsConvexIn B E ∧ IsConvexIn (A ∪ B) E

private def transSide (t : BinaryTree α) (A B : Finset α) : Bool :=
  match shallowest (A ∪ B) t with
  | some z => decide (z ∈ A)
  | none => false

private def transPoint (t : BinaryTree α) (A B : Finset α) : Option α :=
  if transSide t A B then shallowest B t else shallowest A t

private theorem transPoint_spec {t : BinaryTree α} {A B : Finset α}
    (ht : Ordered t) (hsp : IsSplitPair A B (elements t)) :
    ∃ z τ,
      shallowest (A ∪ B) t = some z ∧
      transPoint t A B = some τ ∧
      z ∈ A ∪ B ∧ τ ∈ A ∪ B ∧
      A ∪ B ⊆ elements (subtreeAt t z) ∧
      τ ∈ elements (subtreeAt t z) ∧
      τ ≠ z ∧
      z ∉ elements (subtreeAt t τ) ∧
      (transSide t A B = true → z ∈ A ∧ τ ∈ B ∧ B ⊆ elements (subtreeAt t τ)) ∧
      (transSide t A B = false → z ∈ B ∧ τ ∈ A ∧ A ⊆ elements (subtreeAt t τ)) := by
  obtain ⟨hAne, hBne, hdisj, hAsub, hBsub, hAconv, hBconv, hABconv⟩ := hsp
  have hABsub : A ∪ B ⊆ elements t := Finset.union_subset hAsub hBsub
  have hABne : (A ∪ B).Nonempty := hAne.mono Finset.subset_union_left
  obtain ⟨z, hshAB, hzAB, hsubz⟩ := shallowest_spec ht hABsub hABne hABconv
  obtain ⟨zA, hshA, hzA, hsubA⟩ := shallowest_spec ht hAsub hAne hAconv
  obtain ⟨zB, hshB, hzB, hsubB⟩ := shallowest_spec ht hBsub hBne hBconv
  rcases Finset.mem_union.mp hzAB with hzA' | hzB'
  · have hside : transSide t A B = true := by
      simp only [transSide, hshAB, hzA', decide_true]
    have hpt : transPoint t A B = some zB := by
      simp only [transPoint, hside, ↓reduceIte, hshB]
    have hne : zB ≠ z := fun h =>
      Finset.disjoint_left.mp hdisj hzA' (h ▸ hzB)
    have hzBmem : zB ∈ elements (subtreeAt t z) := hsubz (Finset.mem_union_right A hzB)
    have hznotmem : z ∉ elements (subtreeAt t zB) := by
      intro hmem
      have hlt := numNodes_subtreeAt_lt ht (hABsub hzAB) hzBmem hne
      have hle := numNodes_subtreeAt_le ht hmem
      omega
    refine ⟨z, zB, hshAB, hpt, hzAB, Finset.mem_union_right A hzB, hsubz, hzBmem, hne, hznotmem,
      fun _ => ⟨hzA', hzB, hsubB⟩, (fun h => by rw [hside] at h; cases h)⟩
  · have hznotA : z ∉ A := fun h => Finset.disjoint_left.mp hdisj h hzB'
    have hside : transSide t A B = false := by
      simp only [transSide, hshAB, hznotA, decide_false]
    have hpt : transPoint t A B = some zA := by
      simp only [transPoint, hside, Bool.false_eq_true, ↓reduceIte, hshA]
    have hne : zA ≠ z := fun h =>
      Finset.disjoint_left.mp hdisj hzA (h ▸ hzB')
    have hzAmem : zA ∈ elements (subtreeAt t z) := hsubz (Finset.mem_union_left B hzA)
    have hznotmem : z ∉ elements (subtreeAt t zA) := by
      intro hmem
      have hlt := numNodes_subtreeAt_lt ht (hABsub hzAB) hzAmem hne
      have hle := numNodes_subtreeAt_le ht hmem
      omega
    refine ⟨z, zA, hshAB, hpt, hzAB, Finset.mem_union_left B hzA, hsubz, hzAmem, hne, hznotmem,
      (fun h => by rw [hside] at h; cases h), fun _ => ⟨hzB', hzA, hsubA⟩⟩

private theorem trans_stable_of_notMem {t t' : BinaryTree α} {U : Finset α} {x : α}
    {A B : Finset α} (hstep : IsValidDynBSTStep t t' U x)
    (hsp : IsSplitPair A B (elements t))
    (hnot : transPoint t A B ∉ U.image some) :
    transSide t' A B = transSide t A B := by
  have ht : Ordered t := hstep.1
  have ht' : Ordered t' := hstep.2.1
  have heq : elements t' = elements t := hstep.2.2.1
  have hsp' : IsSplitPair A B (elements t') := heq.symm ▸ hsp
  obtain ⟨z, τ, _, hpt, hzAB, hτAB, _, _, _, hznotmem, htrue, hfalse⟩ := transPoint_spec ht hsp
  have hτnotU : τ ∉ U := fun hτU => hnot (hpt ▸ Finset.mem_image_of_mem some hτU)
  have hτE : τ ∈ elements t := (Finset.union_subset hsp.2.2.2.1 hsp.2.2.2.2.1) hτAB
  have hsubEq : subtreeAt t' τ = subtreeAt t τ := subtreeAt_eq_of_notMem_U hstep hτE hτnotU
  obtain ⟨z', _, hshAB', _, hz'AB, _, hsubz', _, _, _, _, _⟩ := transPoint_spec ht' hsp'
  cases hside : transSide t A B
  · obtain ⟨hzB, hτA, hAsub⟩ := hfalse hside
    have hshA' : shallowest A t' = some τ :=
      shallowest_eq_some_of_subset ht' hτA (hsubEq.symm ▸ hAsub)
    have hz'notA : z' ∉ A := by
      intro hz'A
      have hshA'' : shallowest A t' = some z' :=
        shallowest_eq_some_of_subset ht' hz'A (Finset.subset_union_left.trans hsubz')
      have heqz : z' = τ := Option.some.inj (hshA''.symm.trans hshA')
      have hzmem : z ∈ elements (subtreeAt t τ) :=
        hsubEq ▸ heqz ▸ hsubz' (Finset.mem_union_right A hzB)
      exact hznotmem hzmem
    simp only [transSide, hshAB', hz'notA, decide_false]
  · obtain ⟨hzA, hτB, hBsub⟩ := htrue hside
    have hshB' : shallowest B t' = some τ :=
      shallowest_eq_some_of_subset ht' hτB (hsubEq.symm ▸ hBsub)
    have hz'notB : z' ∉ B := by
      intro hz'B
      have hshB'' : shallowest B t' = some z' :=
        shallowest_eq_some_of_subset ht' hz'B (Finset.subset_union_right.trans hsubz')
      have heqz : z' = τ := Option.some.inj (hshB''.symm.trans hshB')
      have hzmem : z ∈ elements (subtreeAt t τ) :=
        hsubEq ▸ heqz ▸ hsubz' (Finset.mem_union_left B hzA)
      exact hznotmem hzmem
    have hz'A : z' ∈ A := (Finset.mem_union.mp hz'AB).resolve_right hz'notB
    simp only [transSide, hshAB', hz'A, decide_true]

private theorem transPoint_mem_of_hit_left {t t' : BinaryTree α} {U : Finset α} {x : α}
    {A B : Finset α} (hstep : IsValidDynBSTStep t t' U x)
    (hsp : IsSplitPair A B (elements t)) (hxA : x ∈ A) (hside : transSide t A B = false) :
    transPoint t A B ∈ U.image some := by
  obtain ⟨_, τ, _, hpt, _, _, _, _, _, _, _, hfalse⟩ := transPoint_spec hstep.1 hsp
  obtain ⟨_, _, hAsub⟩ := hfalse hside
  have hτU : τ ∈ U :=
    subtreeAt_mem_of_isRootClosed hstep.1 hstep.2.2.2.2.2.1 (hAsub hxA) hstep.2.2.2.2.1
  exact hpt ▸ Finset.mem_image_of_mem some hτU

private theorem transPoint_mem_of_hit_right {t t' : BinaryTree α} {U : Finset α} {x : α}
    {A B : Finset α} (hstep : IsValidDynBSTStep t t' U x)
    (hsp : IsSplitPair A B (elements t)) (hxB : x ∈ B) (hside : transSide t A B = true) :
    transPoint t A B ∈ U.image some := by
  obtain ⟨_, τ, _, hpt, _, _, _, _, _, _, htrue, _⟩ := transPoint_spec hstep.1 hsp
  obtain ⟨_, _, hBsub⟩ := htrue hside
  have hτU : τ ∈ U :=
    subtreeAt_mem_of_isRootClosed hstep.1 hstep.2.2.2.2.2.1 (hBsub hxB) hstep.2.2.2.2.1
  exact hpt ▸ Finset.mem_image_of_mem some hτU

private def leftSplitNodes : BinaryTree α → Finset α
  | .nil => ∅
  | .node _ .nil r => leftSplitNodes r
  | .node v (.node a ll lr) r =>
    insert v (leftSplitNodes (.node a ll lr) ∪ leftSplitNodes r)

private def leftPart (P : BinaryTree α) (v : α) : Finset α :=
  match subtreeAt P v with
  | .node _ l _ => elements l
  | .nil => ∅

private def rightPart (P : BinaryTree α) (v : α) : Finset α :=
  match subtreeAt P v with
  | .node v' _ r => insert v' (elements r)
  | .nil => ∅

private theorem leftSplitNodes_subset (P : BinaryTree α) :
    leftSplitNodes P ⊆ elements P := by
  induction P with
  | nil => exact Finset.Subset.refl _
  | node v l r ihl ihr =>
    cases l with
    | nil =>
      intro x hx
      exact SearchTree.mem_elements_node.mpr (Or.inr (Or.inr (ihr hx)))
    | node a ll lr =>
      intro x hx
      simp only [leftSplitNodes, Finset.mem_insert, Finset.mem_union] at hx
      rcases hx with rfl | hL | hR
      · exact SearchTree.mem_elements_node.mpr (Or.inl rfl)
      · exact SearchTree.mem_elements_node.mpr (Or.inr (Or.inl (ihl hL)))
      · exact SearchTree.mem_elements_node.mpr (Or.inr (Or.inr (ihr hR)))

private theorem isConvexIn_elements_subtreeAt {P : BinaryTree α} (hP : Ordered P) (v : α) :
    IsConvexIn (elements (subtreeAt P v)) (elements P) := by
  induction P with
  | nil =>
    intro x hx
    simp only [subtreeAt, elements, Finset.notMem_empty] at hx
  | node a l r ihl ihr =>
    obtain ⟨hl, hr, hla, har⟩ := hP
    simp only [subtreeAt]
    split_ifs with hva hav
    · intro x hx z hz y hy hxy hyz
      have hzl : z ∈ elements l := elements_subtreeAt_subset hl v hz
      have hya : y < a := lt_of_le_of_lt hyz (hla z hzl)
      have hyl : y ∈ elements l := by
        rcases SearchTree.mem_elements_node.mp hy with rfl | h1 | h2
        · exact absurd hya (lt_irrefl y)
        · exact h1
        · exact absurd (har y h2) (not_lt_of_gt hya)
      exact ihl hl x hx z hz y hyl hxy hyz
    · intro x hx z hz y hy hxy hyz
      have hxr : x ∈ elements r := elements_subtreeAt_subset hr v hx
      have hay : a < y := lt_of_lt_of_le (har x hxr) hxy
      have hyr : y ∈ elements r := by
        rcases SearchTree.mem_elements_node.mp hy with rfl | h1 | h2
        · exact absurd hay (lt_irrefl y)
        · exact absurd (hla y h1) (not_lt_of_gt hay)
        · exact h2
      exact ihr hr x hx z hz y hyr hxy hyz
    · intro _ _ _ _ y hy _ _
      exact hy

private theorem subtreeAt_leftSplitNode {P : BinaryTree α} (hP : Ordered P) {v : α}
    (hv : v ∈ leftSplitNodes P) :
    ∃ a ll lr r, subtreeAt P v = .node v (.node a ll lr) r := by
  induction P with
  | nil => simp only [leftSplitNodes, Finset.notMem_empty] at hv
  | node w l r ihl ihr =>
    obtain ⟨hl, hr, hlw, hwr⟩ := hP
    cases l with
    | nil =>
      simp only [leftSplitNodes] at hv
      have hvr : v ∈ elements r := leftSplitNodes_subset r hv
      have hwv : w < v := hwr v hvr
      have hnv : ¬ v < w := not_lt_of_gt hwv
      simpa only [subtreeAt, hnv, hwv, ↓reduceIte] using ihr hr hv
    | node a ll lr =>
      simp only [leftSplitNodes, Finset.mem_insert, Finset.mem_union] at hv
      rcases hv with rfl | hL | hR
      · exact ⟨a, ll, lr, r, by simp only [subtreeAt, lt_irrefl, ↓reduceIte]⟩
      · have hvl : v ∈ elements (.node a ll lr) := leftSplitNodes_subset _ hL
        have hvw : v < w := hlw v hvl
        simpa only [subtreeAt, hvw, ↓reduceIte] using ihl hl hL
      · have hvr : v ∈ elements r := leftSplitNodes_subset r hR
        have hwv : w < v := hwr v hvr
        have hnv : ¬ v < w := not_lt_of_gt hwv
        simpa only [subtreeAt, hnv, hwv, ↓reduceIte] using ihr hr hR

private theorem leftPart_union_rightPart {P : BinaryTree α} (hP : Ordered P) {v : α}
    (hv : v ∈ leftSplitNodes P) :
    leftPart P v ∪ rightPart P v = elements (subtreeAt P v) := by
  obtain ⟨a, ll, lr, r, hsub⟩ := subtreeAt_leftSplitNode hP hv
  simp only [leftPart, rightPart, hsub]
  ext x
  simp only [Finset.mem_union, Finset.mem_insert, SearchTree.mem_elements_node]
  tauto

private theorem isSplitPair_of_mem_leftSplitNodes {P : BinaryTree α} (hP : Ordered P) {v : α}
    (hv : v ∈ leftSplitNodes P) :
    IsSplitPair (leftPart P v) (rightPart P v) (elements P) := by
  obtain ⟨a, ll, lr, r, hsub⟩ := subtreeAt_leftSplitNode hP hv
  have hordSub : Ordered (.node v (.node a ll lr) r) := hsub ▸ subtreeAt_ordered hP v
  obtain ⟨_, _, hlv, hvr⟩ := hordSub
  have hconvSub : IsConvexIn (elements (.node v (.node a ll lr) r)) (elements P) :=
    hsub ▸ isConvexIn_elements_subtreeAt hP v
  have hsubE : elements (.node v (.node a ll lr) r) ⊆ elements P :=
    hsub ▸ elements_subtreeAt_subset hP v
  have hL : leftPart P v = elements (.node a ll lr) := by simp only [leftPart, hsub]
  have hR : rightPart P v = insert v (elements r) := by simp only [rightPart, hsub]
  have hunion : leftPart P v ∪ rightPart P v = elements (.node v (.node a ll lr) r) := by
    rw [leftPart_union_rightPart hP hv, hsub]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hL]
    exact ⟨a, SearchTree.mem_elements_node.mpr (Or.inl rfl)⟩
  · rw [hR]
    exact ⟨v, Finset.mem_insert_self v _⟩
  · rw [hL, hR, Finset.disjoint_left]
    intro x hxL hxR
    rcases Finset.mem_insert.mp hxR with rfl | hxR'
    · exact lt_irrefl x (hlv x hxL)
    · exact lt_asymm (hlv x hxL) (hvr x hxR')
  · rw [hL]
    intro x hx
    exact hsubE (SearchTree.mem_elements_node.mpr (Or.inr (Or.inl hx)))
  · rw [hR]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hsubE (SearchTree.mem_elements_node.mpr (Or.inl rfl))
    · exact hsubE (SearchTree.mem_elements_node.mpr (Or.inr (Or.inr hx')))
  · rw [hL]
    intro x hx z hz y hy hxy hyz
    have hySub : y ∈ elements (.node v (.node a ll lr) r) :=
      hconvSub x (SearchTree.mem_elements_node.mpr (Or.inr (Or.inl hx)))
        z (SearchTree.mem_elements_node.mpr (Or.inr (Or.inl hz))) y hy hxy hyz
    have hyv : y < v := lt_of_le_of_lt hyz (hlv z hz)
    rcases SearchTree.mem_elements_node.mp hySub with rfl | h1 | h2
    · exact absurd hyv (lt_irrefl y)
    · exact h1
    · exact absurd (hvr y h2) (not_lt_of_gt hyv)
  · rw [hR]
    intro x hx z hz y hy hxy hyz
    have hmemNode : ∀ {u}, u ∈ insert v (elements r) → u ∈ elements (.node v (.node a ll lr) r) :=
      fun {u} hu => (Finset.mem_insert.mp hu).elim
        (fun h => SearchTree.mem_elements_node.mpr (Or.inl h))
        (fun h => SearchTree.mem_elements_node.mpr (Or.inr (Or.inr h)))
    have hySub : y ∈ elements (.node v (.node a ll lr) r) :=
      hconvSub x (hmemNode hx) z (hmemNode hz) y hy hxy hyz
    have hvx : v ≤ x := by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact le_rfl
      · exact le_of_lt (hvr x hx')
    have hvy : v ≤ y := le_trans hvx hxy
    rcases SearchTree.mem_elements_node.mp hySub with rfl | h1 | h2
    · exact Finset.mem_insert_self y _
    · exact absurd (hlv y h1) (not_lt_of_ge hvy)
    · exact Finset.mem_insert_of_mem h2
  · rw [hunion]
    exact hconvSub

private theorem mem_leftSplitNodes_left {w : α} {l r : BinaryTree α}
    (hP : Ordered (.node w l r)) {v : α}
    (hv : v ∈ leftSplitNodes (.node w l r)) (hvl : v ∈ elements l) :
    v ∈ leftSplitNodes l := by
  have hvw : v < w := hP.2.2.1 v hvl
  cases l with
  | nil => simp only [elements, Finset.notMem_empty] at hvl
  | node a ll lr =>
    simp only [leftSplitNodes, Finset.mem_insert, Finset.mem_union] at hv
    rcases hv with rfl | hL | hR
    · exact absurd hvw (lt_irrefl v)
    · exact hL
    · exact absurd (hP.2.2.2 v (leftSplitNodes_subset r hR)) (not_lt_of_gt hvw)

private theorem mem_leftSplitNodes_right {w : α} {l r : BinaryTree α}
    (hP : Ordered (.node w l r)) {v : α}
    (hv : v ∈ leftSplitNodes (.node w l r)) (hvr : v ∈ elements r) :
    v ∈ leftSplitNodes r := by
  have hwv : w < v := hP.2.2.2 v hvr
  cases l with
  | nil => exact hv
  | node a ll lr =>
    simp only [leftSplitNodes, Finset.mem_insert, Finset.mem_union] at hv
    rcases hv with rfl | hL | hR
    · exact absurd hwv (lt_irrefl v)
    · exact absurd (hP.2.2.1 v (leftSplitNodes_subset _ hL)) (not_lt_of_gt hwv)
    · exact hR

private theorem subtreeAt_dichotomy {P : BinaryTree α} (hP : Ordered P)
    {v₁ v₂ : α} (hv₁ : v₁ ∈ leftSplitNodes P) (hv₂ : v₂ ∈ leftSplitNodes P) (hne : v₁ ≠ v₂) :
    elements (subtreeAt P v₂) ⊆ leftPart P v₁ ∨
    elements (subtreeAt P v₂) ⊆ rightPart P v₁ ∨
    elements (subtreeAt P v₁) ⊆ leftPart P v₂ ∨
    elements (subtreeAt P v₁) ⊆ rightPart P v₂ ∨
    Disjoint (elements (subtreeAt P v₁)) (elements (subtreeAt P v₂)) := by
  induction P with
  | nil => simp only [leftSplitNodes, Finset.notMem_empty] at hv₁
  | node w l r ihl ihr =>
    obtain ⟨hl, hr, hlw, hwr⟩ := hP
    have hord : Ordered (.node w l r) := ⟨hl, hr, hlw, hwr⟩
    have hv₁E : v₁ ∈ elements (.node w l r) := leftSplitNodes_subset _ hv₁
    have hv₂E : v₂ ∈ elements (.node w l r) := leftSplitNodes_subset _ hv₂
    rcases SearchTree.mem_elements_node.mp hv₁E with rfl | hv₁L | hv₁R
    · rcases SearchTree.mem_elements_node.mp hv₂E with rfl | hv₂L | hv₂R
      · exact absurd rfl hne
      · left
        have hlt : v₂ < v₁ := hlw v₂ hv₂L
        simp only [subtreeAt, hlt, lt_irrefl, ↓reduceIte, leftPart]
        exact elements_subtreeAt_subset hl v₂
      · right; left
        have hgt : v₁ < v₂ := hwr v₂ hv₂R
        have hngt : ¬ v₂ < v₁ := not_lt_of_gt hgt
        simp only [subtreeAt, hngt, hgt, lt_irrefl, ↓reduceIte, rightPart]
        intro y hy
        exact Finset.mem_insert_of_mem (elements_subtreeAt_subset hr v₂ hy)
    · rcases SearchTree.mem_elements_node.mp hv₂E with rfl | hv₂L | hv₂R
      · right; right; left
        have hlt : v₁ < v₂ := hlw v₁ hv₁L
        simp only [subtreeAt, hlt, lt_irrefl, ↓reduceIte, leftPart]
        exact elements_subtreeAt_subset hl v₁
      · have h1 : v₁ < w := hlw v₁ hv₁L
        have h2 : v₂ < w := hlw v₂ hv₂L
        have hih := ihl hl (mem_leftSplitNodes_left hord hv₁ hv₁L)
          (mem_leftSplitNodes_left hord hv₂ hv₂L)
        simpa only [subtreeAt, leftPart, rightPart, h1, h2, ↓reduceIte] using hih
      · right; right; right; right
        have h1 : v₁ < w := hlw v₁ hv₁L
        have h2 : w < v₂ := hwr v₂ hv₂R
        have h2n : ¬ v₂ < w := not_lt_of_gt h2
        simp only [subtreeAt, h1, h2, h2n, ↓reduceIte]
        exact Finset.disjoint_left.mpr fun y hy1 hy2 =>
          lt_asymm (hlw y (elements_subtreeAt_subset hl v₁ hy1))
            (hwr y (elements_subtreeAt_subset hr v₂ hy2))
    · rcases SearchTree.mem_elements_node.mp hv₂E with rfl | hv₂L | hv₂R
      · right; right; right; left
        have hgt : v₂ < v₁ := hwr v₁ hv₁R
        have hngt : ¬ v₁ < v₂ := not_lt_of_gt hgt
        simp only [subtreeAt, hngt, hgt, lt_irrefl, ↓reduceIte, rightPart]
        intro y hy
        exact Finset.mem_insert_of_mem (elements_subtreeAt_subset hr v₁ hy)
      · right; right; right; right
        have h1 : w < v₁ := hwr v₁ hv₁R
        have h1n : ¬ v₁ < w := not_lt_of_gt h1
        have h2 : v₂ < w := hlw v₂ hv₂L
        simp only [subtreeAt, h1, h1n, h2, ↓reduceIte]
        exact Finset.disjoint_left.mpr fun y hy1 hy2 =>
          lt_asymm (hlw y (elements_subtreeAt_subset hl v₂ hy2))
            (hwr y (elements_subtreeAt_subset hr v₁ hy1))
      · have h1 : w < v₁ := hwr v₁ hv₁R
        have h1n : ¬ v₁ < w := not_lt_of_gt h1
        have h2 : w < v₂ := hwr v₂ hv₂R
        have h2n : ¬ v₂ < w := not_lt_of_gt h2
        have hih := ihr hr (mem_leftSplitNodes_right hord hv₁ hv₁R)
          (mem_leftSplitNodes_right hord hv₂ hv₂R)
        simpa only [subtreeAt, leftPart, rightPart, h1, h1n, h2, h2n, ↓reduceIte] using hih

private theorem transPoint_ne_of_subset_side {t : BinaryTree α} {A₁ B₁ A₂ B₂ : Finset α}
    (ht : Ordered t)
    (hsp₁ : IsSplitPair A₁ B₁ (elements t)) (hsp₂ : IsSplitPair A₂ B₂ (elements t))
    (hsub : A₂ ∪ B₂ ⊆ A₁ ∨ A₂ ∪ B₂ ⊆ B₁) :
    transPoint t A₁ B₁ ≠ transPoint t A₂ B₂ := by
  obtain ⟨_, τ₁, _, hpt₁, _, _, _, _, _, _, htrue₁, hfalse₁⟩ := transPoint_spec ht hsp₁
  obtain ⟨z₂, τ₂, _, hpt₂, hz₂AB, hτ₂AB, _, hτ₂sub, hτ₂ne, _, _, _⟩ := transPoint_spec ht hsp₂
  rw [hpt₁, hpt₂]
  intro heq
  have hτeq : τ₁ = τ₂ := Option.some.inj heq
  rcases hsub with hsubA | hsubB
  · cases hside₁ : transSide t A₁ B₁
    · obtain ⟨_, _, hA₁sub⟩ := hfalse₁ hside₁
      have hz₂mem : z₂ ∈ elements (subtreeAt t τ₁) := hA₁sub (hsubA hz₂AB)
      have hle := numNodes_subtreeAt_le ht hz₂mem
      have hz₂E : z₂ ∈ elements t := (Finset.union_subset hsp₂.2.2.2.1 hsp₂.2.2.2.2.1) hz₂AB
      have hlt := numNodes_subtreeAt_lt ht hz₂E hτ₂sub hτ₂ne
      rw [hτeq] at hle
      omega
    · obtain ⟨_, hτ₁B, _⟩ := htrue₁ hside₁
      exact Finset.disjoint_left.mp hsp₁.2.2.1 (hsubA (hτeq ▸ hτ₂AB)) hτ₁B
  · cases hside₁ : transSide t A₁ B₁
    · obtain ⟨_, hτ₁A, _⟩ := hfalse₁ hside₁
      exact Finset.disjoint_left.mp hsp₁.2.2.1 hτ₁A (hsubB (hτeq ▸ hτ₂AB))
    · obtain ⟨_, _, hB₁sub⟩ := htrue₁ hside₁
      have hz₂mem : z₂ ∈ elements (subtreeAt t τ₁) := hB₁sub (hsubB hz₂AB)
      have hle := numNodes_subtreeAt_le ht hz₂mem
      have hz₂E : z₂ ∈ elements t := (Finset.union_subset hsp₂.2.2.2.1 hsp₂.2.2.2.2.1) hz₂AB
      have hlt := numNodes_subtreeAt_lt ht hz₂E hτ₂sub hτ₂ne
      rw [hτeq] at hle
      omega

private theorem transPoint_injOn {P t : BinaryTree α} (hP : Ordered P) (ht : Ordered t)
    (heq : elements P = elements t) :
    Set.InjOn (fun v => transPoint t (leftPart P v) (rightPart P v))
      (leftSplitNodes P : Set α) := by
  intro v₁ hv₁ v₂ hv₂ htp
  by_contra hne
  have hsp₁ : IsSplitPair (leftPart P v₁) (rightPart P v₁) (elements t) :=
    heq ▸ isSplitPair_of_mem_leftSplitNodes hP hv₁
  have hsp₂ : IsSplitPair (leftPart P v₂) (rightPart P v₂) (elements t) :=
    heq ▸ isSplitPair_of_mem_leftSplitNodes hP hv₂
  have hu₁ := leftPart_union_rightPart hP hv₁
  have hu₂ := leftPart_union_rightPart hP hv₂
  rcases subtreeAt_dichotomy hP hv₁ hv₂ hne with h1 | h2 | h3 | h4 | h5
  · exact transPoint_ne_of_subset_side ht hsp₁ hsp₂ (Or.inl (hu₂.symm ▸ h1)) htp
  · exact transPoint_ne_of_subset_side ht hsp₁ hsp₂ (Or.inr (hu₂.symm ▸ h2)) htp
  · exact transPoint_ne_of_subset_side ht hsp₂ hsp₁ (Or.inl (hu₁.symm ▸ h3)) htp.symm
  · exact transPoint_ne_of_subset_side ht hsp₂ hsp₁ (Or.inr (hu₁.symm ▸ h4)) htp.symm
  · obtain ⟨_, τ₁, _, hpt₁, _, hτ₁AB, _, _, _, _, _, _⟩ := transPoint_spec ht hsp₁
    obtain ⟨_, τ₂, _, hpt₂, _, hτ₂AB, _, _, _, _, _, _⟩ := transPoint_spec ht hsp₂
    have hτeq : τ₁ = τ₂ := Option.some.inj (hpt₁.symm.trans (htp.trans hpt₂))
    exact Finset.disjoint_left.mp h5 (hu₁ ▸ hτ₁AB) (hu₂ ▸ hτeq ▸ hτ₂AB)

private theorem sum_hit_le_card {P t : BinaryTree α} (hP : Ordered P) (ht : Ordered t)
    (heq : elements P = elements t) (U : Finset α) :
    (∑ v ∈ leftSplitNodes P,
      if transPoint t (leftPart P v) (rightPart P v) ∈ U.image some then 1 else 0) ≤ U.card := by
  rw [← Finset.card_filter]
  have hcardImg : (U.image some).card = U.card :=
    Finset.card_image_of_injective U (Option.some_injective α)
  rw [← hcardImg]
  refine Finset.card_le_card_of_injOn
    (fun v => transPoint t (leftPart P v) (rightPart P v)) ?_ ?_
  · intro v hv
    exact (Finset.mem_filter.mp hv).2
  · intro v₁ hv₁ v₂ hv₂ htp
    exact transPoint_injOn hP ht heq (Finset.mem_filter.mp hv₁).1 (Finset.mem_filter.mp hv₂).1 htp

private theorem interleaveBound_eq_sum {P : BinaryTree α} (hP : Ordered P) (xs : List α) :
    interleaveBound P xs =
      ∑ v ∈ leftSplitNodes P, regionAlternations (leftPart P v) (rightPart P v) xs := by
  induction P with
  | nil => simp only [interleaveBound, leftSplitNodes, Finset.sum_empty]
  | node w l r ihl ihr =>
    obtain ⟨hl, hr, hlw, hwr⟩ := hP
    have hLcongr : ∀ v ∈ leftSplitNodes l,
        regionAlternations (leftPart (.node w l r) v) (rightPart (.node w l r) v) xs =
        regionAlternations (leftPart l v) (rightPart l v) xs := by
      intro v hv
      have hvw : v < w := hlw v (leftSplitNodes_subset l hv)
      simp only [leftPart, rightPart, subtreeAt, hvw, ↓reduceIte]
    have hRcongr : ∀ v ∈ leftSplitNodes r,
        regionAlternations (leftPart (.node w l r) v) (rightPart (.node w l r) v) xs =
        regionAlternations (leftPart r v) (rightPart r v) xs := by
      intro v hv
      have hwv : w < v := hwr v (leftSplitNodes_subset r hv)
      have hnv : ¬ v < w := not_lt_of_gt hwv
      simp only [leftPart, rightPart, subtreeAt, hnv, hwv, ↓reduceIte]
    cases l with
    | nil =>
      simp only [interleaveBound, leftSplitNodes, Nat.zero_add]
      rw [ihr hr]
      exact (Finset.sum_congr rfl hRcongr).symm
    | node a ll lr =>
      conv_lhs => rw [interleaveBound.eq_def]
      dsimp only
      simp only [leftSplitNodes]
      have hdisj : Disjoint (leftSplitNodes (.node a ll lr)) (leftSplitNodes r) :=
        Finset.disjoint_left.mpr fun v hvL hvR =>
          lt_asymm (hlw v (leftSplitNodes_subset _ hvL)) (hwr v (leftSplitNodes_subset r hvR))
      have hwNotMem : w ∉ leftSplitNodes (.node a ll lr) ∪ leftSplitNodes r := by
        intro hw
        rcases Finset.mem_union.mp hw with hL | hR
        · exact lt_irrefl w (hlw w (leftSplitNodes_subset _ hL))
        · exact lt_irrefl w (hwr w (leftSplitNodes_subset r hR))
      rw [Finset.sum_insert hwNotMem, Finset.sum_union hdisj,
        Finset.sum_congr rfl hLcongr, Finset.sum_congr rfl hRcongr,
        ← ihl hl, ← ihr hr]
      have hrootL : leftPart (.node w (.node a ll lr) r) w = elements (.node a ll lr) := by
        simp only [leftPart, subtreeAt, lt_irrefl, ↓reduceIte]
      have hrootR : rightPart (.node w (.node a ll lr) r) w = insert w (elements r) := by
        simp only [rightPart, subtreeAt, lt_irrefl, ↓reduceIte]
      rw [hrootL, hrootR]
      omega

private theorem step_potential_bound {t t' : BinaryTree α} {U : Finset α} {x : α}
    {A B : Finset α} (hstep : IsValidDynBSTStep t t' U x)
    (hsp : IsSplitPair A B (elements t)) (prev : Option Bool) :
    (if x ∈ A then (match prev with | some true => 1 | _ => 0)
     else if x ∈ B then (match prev with | some false => 1 | _ => 0)
     else 0) +
    (if (if x ∈ A then some false else if x ∈ B then some true else prev) =
        some (transSide t' A B) then 1 else 0) ≤
    2 * (if transPoint t A B ∈ U.image some then 1 else 0) +
    (if prev = some (transSide t A B) then 1 else 0) := by
  by_cases hhit : transPoint t A B ∈ U.image some
  · simp only [hhit, ↓reduceIte]
    have h1 : (if x ∈ A then (match prev with | some true => 1 | _ => 0)
        else if x ∈ B then (match prev with | some false => 1 | _ => 0) else 0) ≤ 1 := by
      split_ifs
      · cases prev with
        | none => decide
        | some b => cases b <;> decide
      · cases prev with
        | none => decide
        | some b => cases b <;> decide
      · exact Nat.zero_le 1
    have h2 : (if (if x ∈ A then some false else if x ∈ B then some true else prev) =
        some (transSide t' A B) then 1 else 0) ≤ 1 := by
      split_ifs <;> decide
    omega
  · have hstab : transSide t' A B = transSide t A B := trans_stable_of_notMem hstep hsp hhit
    rw [hstab]
    simp only [hhit, ↓reduceIte, Nat.mul_zero, Nat.zero_add]
    by_cases hxA : x ∈ A
    · have hside : transSide t A B = true := by
        cases hs : transSide t A B
        · exact absurd (transPoint_mem_of_hit_left hstep hsp hxA hs) hhit
        · rfl
      simp only [hxA, hside, ↓reduceIte, Option.some.injEq, Bool.false_eq_true]
      cases prev with
      | none => simp only [Nat.add_zero, reduceCtorEq, ↓reduceIte, le_rfl]
      | some b => cases b <;> decide
    · by_cases hxB : x ∈ B
      · have hside : transSide t A B = false := by
          cases hs : transSide t A B
          · rfl
          · exact absurd (transPoint_mem_of_hit_right hstep hsp hxB hs) hhit
        simp only [hxA, hxB, hside, ↓reduceIte, Option.some.injEq, Bool.true_eq_false]
        cases prev with
        | none => simp only [Nat.add_zero, reduceCtorEq, ↓reduceIte, le_rfl]
        | some b => cases b <;> decide
      · simp only [hxA, hxB, ↓reduceIte, Nat.zero_add, le_rfl]

private theorem interleaveBoundAux_le_two_mul_dynBSTCost
    {P t₀ : BinaryTree α} {xs : List α} {Us : List (Finset α)}
    (hP : Ordered P) (heq : elements P = elements t₀)
    (hexec : IsValidDynBSTExec t₀ xs Us) (prevs : α → Option Bool) :
    (∑ v ∈ leftSplitNodes P,
      regionAlternationsAux (leftPart P v) (rightPart P v) (prevs v) xs) ≤
    2 * (Us.map Finset.card).sum +
    ∑ v ∈ leftSplitNodes P,
      if prevs v = some (transSide t₀ (leftPart P v) (rightPart P v)) then 1 else 0 := by
  induction hexec generalizing prevs with
  | nil _ =>
    simp only [regionAlternationsAux, Finset.sum_const_zero, Nat.zero_le]
  | @cons t t' x xs' U Us' hstep hrest ih =>
    have heq' : elements P = elements t' := heq.trans hstep.2.2.1.symm
    let nextPrevs : α → Option Bool := fun v =>
      if x ∈ leftPart P v then some false
      else if x ∈ rightPart P v then some true
      else prevs v
    have hih := ih heq' nextPrevs
    have hdecomp :
        (∑ v ∈ leftSplitNodes P,
          regionAlternationsAux (leftPart P v) (rightPart P v) (prevs v) (x :: xs')) =
        (∑ v ∈ leftSplitNodes P,
          if x ∈ leftPart P v then (match prevs v with | some true => 1 | _ => 0)
          else if x ∈ rightPart P v then (match prevs v with | some false => 1 | _ => 0)
          else 0) +
        (∑ v ∈ leftSplitNodes P,
          regionAlternationsAux (leftPart P v) (rightPart P v) (nextPrevs v) xs') := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [regionAlternationsAux, nextPrevs]
      by_cases hxL : x ∈ leftPart P v
      · simp only [hxL, ↓reduceIte]; rfl
      · by_cases hxR : x ∈ rightPart P v
        · simp only [hxL, hxR, ↓reduceIte]; rfl
        · simp only [hxL, hxR, ↓reduceIte, Nat.zero_add]
    have hstepSum :
        (∑ v ∈ leftSplitNodes P,
          if x ∈ leftPart P v then (match prevs v with | some true => 1 | _ => 0)
          else if x ∈ rightPart P v then (match prevs v with | some false => 1 | _ => 0)
          else 0) +
        (∑ v ∈ leftSplitNodes P,
          if nextPrevs v = some (transSide t' (leftPart P v) (rightPart P v)) then 1 else 0) ≤
        2 * (∑ v ∈ leftSplitNodes P,
          if transPoint t (leftPart P v) (rightPart P v) ∈ U.image some then 1 else 0) +
        (∑ v ∈ leftSplitNodes P,
          if prevs v = some (transSide t (leftPart P v) (rightPart P v)) then 1 else 0) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v hv => ?_
      have hsp : IsSplitPair (leftPart P v) (rightPart P v) (elements t) :=
        heq ▸ isSplitPair_of_mem_leftSplitNodes hP hv
      exact step_potential_bound hstep hsp (prevs v)
    have hhitCard := sum_hit_le_card hP hstep.1 heq U
    simp only [List.map_cons, List.sum_cons]
    omega

end WilberProof

/-- **Zero-Loss Wilber First Interleave Lower Bound** (Wilber, 1989; DHIP, 2007): every offline
clairvoyant dynamic-BST execution obeys `interleaveBound P xs ≤ 2 * (Us.map card).sum` (zero
additive loss), while `interleaveBound P xs ≤ staticBSTCost P xs`. -/
theorem interleaveBound_le_two_mul_dynBSTCost {α : Type*} [LinearOrder α]
    {P t₀ : BinaryTree α} {xs : List α} {Us : List (Finset α)}
    (hP : Ordered P) (heq : elements P = elements t₀)
    (hexec : IsValidDynBSTExec t₀ xs Us) :
    interleaveBound P xs ≤ 2 * (Us.map Finset.card).sum ∧
    interleaveBound P xs ≤ staticBSTCost P xs := by
  refine ⟨?_, interleaveBound_le_staticBSTCost hP xs⟩
  rw [interleaveBound_eq_sum hP xs]
  have h := interleaveBoundAux_le_two_mul_dynBSTCost hP heq hexec (fun _ => none)
  simpa only [regionAlternations, reduceCtorEq, ↓reduceIte, Finset.sum_const_zero,
    Nat.add_zero] using h

/-- Computable `k`-bit reversal of `x : ℕ` into `[0, 2 ^ k)`. -/
@[expose] def bitReverseNat : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => (x % 2) * 2 ^ k + bitReverseNat k (x / 2)

/-- Bit-reversal permutation `[bitReverseNat k 0, …, bitReverseNat k (2 ^ k - 1)]`. -/
@[expose] def bitRevSeq (k : ℕ) : List ℕ :=
  (List.range (2 ^ k)).map (bitReverseNat k)

/-- Balanced right-half dyadic reference BST on `[a, a + (2 ^ h - 1))` (intended for `1 ≤ a`). -/
@[expose] def rightDyadicBST (a : ℕ) : ℕ → BinaryTree ℕ
  | 0 => .nil
  | 1 => .node a .nil .nil
  | h + 2 =>
    let mid := (a - 1) + 2 ^ (h + 1)
    .node mid (rightDyadicBST a (h + 1)) (rightDyadicBST (mid + 1) (h + 1))

/-- Canonical dyadic reference BST on `[lo, lo + 2 ^ k)` attaining both the bit-reversal interleave
bound and `optStaticBSTCost` on uniform permutations. -/
@[expose] def dyadicRefBST (lo : ℕ) : ℕ → BinaryTree ℕ
  | 0 => .node lo .nil .nil
  | k + 1 =>
    let mid := lo + 2 ^ k
    .node mid (dyadicRefBST lo k) (rightDyadicBST (mid + 1) k)

/-! ### Private helpers for exact bit-reversal interleave, optimal static BST, and separation -/

section BitRevProof

private theorem ordered_and_elements_rightDyadicBST (h : ℕ) :
    ∀ a : ℕ, 1 ≤ a →
      Ordered (rightDyadicBST a h) ∧
      elements (rightDyadicBST a h) = Finset.Ico a (a + (2 ^ h - 1)) := by
  induction h with
  | zero =>
    intro a _
    refine ⟨trivial, ?_⟩
    simp only [rightDyadicBST, elements, Nat.pow_zero, Nat.sub_self, Nat.add_zero, Finset.Ico_self]
  | succ h ih =>
    cases h with
    | zero =>
      intro a _
      refine ⟨⟨trivial, trivial, fun _ hx => by simp only [elements, Finset.notMem_empty] at hx,
        fun _ hx => by simp only [elements, Finset.notMem_empty] at hx⟩, ?_⟩
      ext x
      simp only [rightDyadicBST, SearchTree.mem_elements_node, Finset.mem_Ico]
      simp only [elements, Finset.notMem_empty, or_false]
      omega
    | succ h' =>
      intro a ha
      let mid := (a - 1) + 2 ^ (h' + 1)
      have hL := ih a ha
      have hmidPos : 1 ≤ mid + 1 := Nat.succ_le_succ (Nat.zero_le _)
      have hR := ih (mid + 1) hmidPos
      have hpow : 1 ≤ 2 ^ (h' + 1) := Nat.one_le_two_pow
      have hmidEq : a + (2 ^ (h' + 1) - 1) = mid := by
        dsimp only [mid]
        omega
      have htopEq : mid + 1 + (2 ^ (h' + 1) - 1) = a + (2 ^ (h' + 1 + 1) - 1) := by
        have h2 : 2 ^ (h' + 1 + 1) = 2 * 2 ^ (h' + 1) := by ring
        dsimp only [mid]
        omega
      refine ⟨?_, ?_⟩
      · refine ⟨hL.1, hR.1, ?_, ?_⟩
        · intro x hx
          rw [hL.2, hmidEq, Finset.mem_Ico] at hx
          exact hx.2
        · intro x hx
          rw [hR.2, Finset.mem_Ico] at hx
          omega
      · change elements (.node mid (rightDyadicBST a (h' + 1))
          (rightDyadicBST (mid + 1) (h' + 1))) = _
        ext x
        rw [SearchTree.mem_elements_node, hL.2, hR.2, hmidEq, htopEq]
        simp only [Finset.mem_Ico]
        dsimp only [mid]
        omega

private theorem ordered_and_elements_dyadicRefBST (k : ℕ) :
    ∀ lo : ℕ,
      Ordered (dyadicRefBST lo k) ∧
      elements (dyadicRefBST lo k) = Finset.Ico lo (lo + 2 ^ k) := by
  induction k with
  | zero =>
    intro lo
    refine ⟨⟨trivial, trivial, fun _ hx => by simp only [elements, Finset.notMem_empty] at hx,
      fun _ hx => by simp only [elements, Finset.notMem_empty] at hx⟩, ?_⟩
    ext x
    simp only [dyadicRefBST, SearchTree.mem_elements_node, Finset.mem_Ico, Nat.pow_zero]
    simp only [elements, Finset.notMem_empty, or_false]
    omega
  | succ k ih =>
    intro lo
    let mid := lo + 2 ^ k
    have hL := ih lo
    have hmidPos : 1 ≤ mid + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have hR := ordered_and_elements_rightDyadicBST k (mid + 1) hmidPos
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have htopEq : mid + 1 + (2 ^ k - 1) = lo + 2 ^ (k + 1) := by
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      dsimp only [mid]
      omega
    refine ⟨?_, ?_⟩
    · refine ⟨hL.1, hR.1, ?_, ?_⟩
      · intro x hx
        rw [hL.2, Finset.mem_Ico] at hx
        exact hx.2
      · intro x hx
        rw [hR.2, Finset.mem_Ico] at hx
        omega
    · change elements (.node mid (dyadicRefBST lo k) (rightDyadicBST (mid + 1) k)) = _
      ext x
      rw [SearchTree.mem_elements_node, hL.2, hR.2, htopEq]
      simp only [Finset.mem_Ico]
      dsimp only [mid]
      omega

private theorem bitReverseNat_lt (k x : ℕ) : bitReverseNat k x < 2 ^ k := by
  induction k generalizing x with
  | zero => simp only [bitReverseNat, Nat.pow_zero, Nat.zero_lt_one]
  | succ k ih =>
    simp only [bitReverseNat]
    have h1 := ih (x / 2)
    have h3 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    have h4 : (x % 2) * 2 ^ k ≤ 2 ^ k := by
      rcases Nat.mod_two_eq_zero_or_one x with hmod | hmod
      · rw [hmod, Nat.zero_mul]; exact Nat.zero_le _
      · rw [hmod, Nat.one_mul]
    omega

private theorem bitReverseNat_zero (k : ℕ) : bitReverseNat k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [bitReverseNat, Nat.zero_mod, Nat.zero_mul, Nat.zero_div, ih]

private theorem bitReverseNat_eq_zero_iff (k : ℕ) :
    ∀ x : ℕ, x < 2 ^ k → (bitReverseNat k x = 0 ↔ x = 0) := by
  induction k with
  | zero =>
    intro x hx
    simp only [Nat.pow_zero] at hx
    simp only [bitReverseNat, true_iff]
    omega
  | succ k ih =>
    intro x hx
    constructor
    · intro h
      simp only [bitReverseNat] at h
      have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hmod : x % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one x with hm | hm
        · exact hm
        · rw [hm, Nat.one_mul] at h
          omega
      have hrec : bitReverseNat k (x / 2) = 0 := by omega
      have hdivlt : x / 2 < 2 ^ k := by
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      have hdiv0 : x / 2 = 0 := (ih (x / 2) hdivlt).mp hrec
      omega
    · rintro rfl
      exact bitReverseNat_zero (k + 1)

private theorem bitReverseNat_injOn (k : ℕ) :
    ∀ {x y : ℕ}, x < 2 ^ k → y < 2 ^ k → bitReverseNat k x = bitReverseNat k y → x = y := by
  induction k with
  | zero =>
    intro x y hx hy _
    simp only [Nat.pow_zero] at hx hy
    omega
  | succ k ih =>
    intro x y hx hy heq
    simp only [bitReverseNat] at heq
    have hltX := bitReverseNat_lt k (x / 2)
    have hltY := bitReverseNat_lt k (y / 2)
    have hmodEq : x % 2 = y % 2 := by
      rcases Nat.mod_two_eq_zero_or_one x with hmx | hmx <;>
        rcases Nat.mod_two_eq_zero_or_one y with hmy | hmy <;>
        simp only [hmx, hmy, Nat.zero_mul, Nat.one_mul] at heq ⊢ <;> omega
    have hrecEq : bitReverseNat k (x / 2) = bitReverseNat k (y / 2) := by
      rw [hmodEq] at heq
      omega
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hdivEq : x / 2 = y / 2 := ih (by omega) (by omega) hrecEq
    omega

private theorem bitRevSeq_perm_range (k : ℕ) :
    (bitRevSeq k).Perm (List.range (2 ^ k)) := by
  have hnodup : (bitRevSeq k).Nodup := by
    rw [bitRevSeq]
    refine List.Nodup.map_on ?_ List.nodup_range
    intro x hx y hy heq
    exact bitReverseNat_injOn k (List.mem_range.mp hx) (List.mem_range.mp hy) heq
  have hsub : (bitRevSeq k).toFinset ⊆ Finset.range (2 ^ k) := by
    intro y hy
    rw [List.mem_toFinset, bitRevSeq, List.mem_map] at hy
    obtain ⟨x, _, rfl⟩ := hy
    exact Finset.mem_range.mpr (bitReverseNat_lt k x)
  have hcard : (Finset.range (2 ^ k)).card ≤ (bitRevSeq k).toFinset.card := by
    rw [List.toFinset_card_of_nodup hnodup, bitRevSeq, List.length_map, List.length_range,
      Finset.card_range]
  have hfinEq : (bitRevSeq k).toFinset = Finset.range (2 ^ k) :=
    Finset.eq_of_subset_of_card_le hsub hcard
  refine (List.perm_ext_iff_of_nodup hnodup List.nodup_range).mpr fun y => ?_
  rw [← List.mem_toFinset, hfinEq, Finset.mem_range, List.mem_range]

private def zipInterleave {β : Type*} : List β → List β → List β
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => x :: y :: zipInterleave xs ys

private theorem zipInterleave_append_singleton {β : Type*} :
    ∀ {xs ys : List β} (a b : β), xs.length = ys.length →
      zipInterleave (xs ++ [a]) (ys ++ [b]) = zipInterleave xs ys ++ [a, b]
  | [], [], _, _, _ => rfl
  | x :: xs, y :: ys, a, b, hlen => by
    simp only [List.cons_append, zipInterleave, List.length_cons, Nat.succ.injEq] at hlen ⊢
    rw [zipInterleave_append_singleton a b hlen]

private theorem map_range_two_mul {β : Type*} (f : ℕ → β) (n : ℕ) :
    (List.range (2 * n)).map f =
      zipInterleave ((List.range n).map fun j => f (2 * j))
        ((List.range n).map fun j => f (2 * j + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hr : List.range (2 * (n + 1)) = List.range (2 * n) ++ [2 * n, 2 * n + 1] := by
      have h1 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [h1, List.range_succ, List.range_succ, List.append_assoc]
      rfl
    rw [hr, List.map_append, ih, List.range_succ, List.map_append, List.map_append,
      List.map_singleton, List.map_singleton, List.map_cons, List.map_singleton]
    have hlen : ((List.range n).map fun j => f (2 * j)).length =
        ((List.range n).map fun j => f (2 * j + 1)).length := by
      simp only [List.length_map]
    exact (zipInterleave_append_singleton (f (2 * n)) (f (2 * n + 1)) hlen).symm

private theorem bitRevSeq_succ (k : ℕ) :
    bitRevSeq (k + 1) = zipInterleave (bitRevSeq k) ((bitRevSeq k).map (· + 2 ^ k)) := by
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  rw [bitRevSeq, h2, map_range_two_mul]
  congr 1
  · refine List.map_congr_left fun j _ => ?_
    simp only [bitReverseNat, Nat.mul_mod_right, Nat.zero_mul, Nat.zero_add]
    have hdiv : 2 * j / 2 = j := Nat.mul_div_cancel_left j (by decide)
    rw [hdiv]
  · rw [bitRevSeq, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, bitReverseNat]
    have hmod : (2 * j + 1) % 2 = 1 := by omega
    have hdiv : (2 * j + 1) / 2 = j := by omega
    rw [hmod, hdiv, Nat.one_mul, Nat.add_comm]

private theorem bitRevSeq_head (k : ℕ) :
    ∃ tail : List ℕ, bitRevSeq k = 0 :: tail ∧ tail.length = 2 ^ k - 1 ∧
      ∀ x ∈ tail, 1 ≤ x ∧ x < 2 ^ k := by
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hpow
  have hrange : List.range (2 ^ k) = 0 :: (List.range m).map (· + 1) := by
    rw [hm, List.range_succ_eq_map]
  refine ⟨((List.range m).map (· + 1)).map (bitReverseNat k), ?_, ?_, ?_⟩
  · rw [bitRevSeq, hrange, List.map_cons, bitReverseNat_zero]
  · simp only [List.length_map, List.length_range]
    omega
  · intro x hx
    rw [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [List.mem_map] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    have hjlt : j + 1 < 2 ^ k := by
      have := List.mem_range.mp hj
      omega
    have hne0 : bitReverseNat k (j + 1) ≠ 0 := by
      intro h0
      have := (bitReverseNat_eq_zero_iff k (j + 1) hjlt).mp h0
      omega
    exact ⟨Nat.pos_of_ne_zero hne0, bitReverseNat_lt k (j + 1)⟩

private theorem regionAlternationsAux_cons {β : Type*} [DecidableEq β]
    (A B : Finset β) (prev : Option Bool) (x : β) (rest : List β) :
    regionAlternationsAux A B prev (x :: rest) =
      if x ∈ A then
        (match prev with | some true => 1 | _ => 0) + regionAlternationsAux A B (some false) rest
      else if x ∈ B then
        (match prev with | some false => 1 | _ => 0) + regionAlternationsAux A B (some true) rest
      else regionAlternationsAux A B prev rest := rfl

private theorem regionAlternationsAux_zipInterleave_AB {β : Type*} [DecidableEq β]
    {A B : Finset β} (hdisj : Disjoint A B) :
    ∀ {xs ys : List β} (prev : Option Bool),
      xs ≠ [] → xs.length = ys.length → (∀ x ∈ xs, x ∈ A) → (∀ y ∈ ys, y ∈ B) →
      regionAlternationsAux A B prev (zipInterleave xs ys) =
        (match prev with | some true => 1 | _ => 0) + (2 * xs.length - 1)
  | [], _, _, hne, _, _, _ => absurd rfl hne
  | [_], [], _, _, hlen, _, _ => by simp only [List.length_cons, List.length_nil] at hlen; omega
  | [x], [y], prev, _, _, hA, hB => by
    have hxA : x ∈ A := hA x List.mem_cons_self
    have hyB : y ∈ B := hB y List.mem_cons_self
    have hynotA : y ∉ A := fun h => Finset.disjoint_left.mp hdisj h hyB
    simp only [zipInterleave, regionAlternationsAux, hxA, hynotA, hyB, ↓reduceIte,
      List.length_singleton, Nat.add_zero]
    rfl
  | [_], _ :: _ :: _, _, _, hlen, _, _ => by
    simp only [List.length_cons, List.length_nil] at hlen; omega
  | _ :: _ :: _, [], _, _, hlen, _, _ => by
    simp only [List.length_cons, List.length_nil] at hlen; omega
  | _ :: _ :: _, [_], _, _, hlen, _, _ => by
    simp only [List.length_cons, List.length_nil] at hlen; omega
  | x :: x' :: xs, y :: y' :: ys, prev, _, hlen, hA, hB => by
    have hxA : x ∈ A := hA x List.mem_cons_self
    have hyB : y ∈ B := hB y List.mem_cons_self
    have hynotA : y ∉ A := fun h => Finset.disjoint_left.mp hdisj h hyB
    have hlen' : (x' :: xs).length = (y' :: ys).length := by
      simp only [List.length_cons, Nat.succ.injEq] at hlen ⊢
      exact hlen
    have ih := regionAlternationsAux_zipInterleave_AB hdisj (some true) (List.cons_ne_nil x' xs)
      hlen' (fun z hz => hA z (List.mem_cons_of_mem x hz))
      (fun z hz => hB z (List.mem_cons_of_mem y hz))
    have hstep1 : regionAlternationsAux A B prev (zipInterleave (x :: x' :: xs) (y :: y' :: ys)) =
        (match prev with | some true => 1 | _ => 0) +
        (1 + regionAlternationsAux A B (some true) (zipInterleave (x' :: xs) (y' :: ys))) := by
      rw [zipInterleave, regionAlternationsAux_cons]
      simp only [hxA, ↓reduceIte]
      congr 1
      rw [regionAlternationsAux_cons]
      simp only [hynotA, hyB, ↓reduceIte]
    rw [hstep1, ih]
    simp only [List.length_cons]
    omega

private theorem regionAlternationsAux_filter {β : Type*} [DecidableEq β]
    {A B : Finset β} {p : β → Bool} (hp : ∀ x ∈ A ∪ B, p x = true)
    (prev : Option Bool) (xs : List β) :
    regionAlternationsAux A B prev (xs.filter p) = regionAlternationsAux A B prev xs := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.filter_cons]
    by_cases hxA : x ∈ A
    · have hpx : p x = true := hp x (Finset.mem_union_left B hxA)
      simp only [hpx, ↓reduceIte, regionAlternationsAux, hxA]
      rw [ih (some false)]
    · by_cases hxB : x ∈ B
      · have hpx : p x = true := hp x (Finset.mem_union_right A hxB)
        simp only [hpx, ↓reduceIte, regionAlternationsAux, hxA, hxB]
        rw [ih (some true)]
      · cases hpx : p x
        · simp only [regionAlternationsAux, hxA, hxB, ↓reduceIte]
          exact ih prev
        · simp only [regionAlternationsAux, hxA, hxB, ↓reduceIte]
          exact ih prev

private theorem interleaveBound_filter {α : Type*} [LinearOrder α]
    {t : BinaryTree α} {p : α → Bool} (hp : ∀ x ∈ elements t, p x = true) (xs : List α) :
    interleaveBound t (xs.filter p) = interleaveBound t xs := by
  induction t with
  | nil => rfl
  | node v l r ihl ihr =>
    have hpL : ∀ x ∈ elements l, p x = true :=
      fun x hx => hp x (SearchTree.mem_elements_node.mpr (Or.inr (Or.inl hx)))
    have hpR : ∀ x ∈ elements r, p x = true :=
      fun x hx => hp x (SearchTree.mem_elements_node.mpr (Or.inr (Or.inr hx)))
    simp only [interleaveBound, ihl hpL, ihr hpR]
    cases l with
    | nil => rfl
    | node a ll lr =>
      have hpAB : ∀ x ∈ elements (.node a ll lr) ∪ insert v (elements r), p x = true := by
        intro x hx
        refine hp x ?_
        rw [SearchTree.mem_elements_node]
        simp only [Finset.mem_union, Finset.mem_insert] at hx
        tauto
      simp only [regionAlternations, regionAlternationsAux_filter hpAB]

private theorem filter_zipInterleave_left {β : Type*} {p : β → Bool} :
    ∀ {xs ys : List β}, xs.length = ys.length →
      (∀ x ∈ xs, p x = true) → (∀ y ∈ ys, p y = false) →
      (zipInterleave xs ys).filter p = xs
  | [], [], _, _, _ => rfl
  | x :: xs, y :: ys, hlen, hx, hy => by
    have hpx := hx x List.mem_cons_self
    have hpy := hy y List.mem_cons_self
    have hlen' : xs.length = ys.length := by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      exact hlen
    simp only [zipInterleave, List.filter_cons, hpx, hpy, Bool.false_eq_true, ↓reduceIte]
    rw [filter_zipInterleave_left hlen'
      (fun z hz => hx z (List.mem_cons_of_mem x hz))
      (fun z hz => hy z (List.mem_cons_of_mem y hz))]

private theorem filter_zipInterleave_right {β : Type*} {p : β → Bool} :
    ∀ {xs ys : List β}, xs.length = ys.length →
      (∀ x ∈ xs, p x = false) → (∀ y ∈ ys, p y = true) →
      (zipInterleave xs ys).filter p = ys
  | [], [], _, _, _ => rfl
  | x :: xs, y :: ys, hlen, hx, hy => by
    have hpx := hx x List.mem_cons_self
    have hpy := hy y List.mem_cons_self
    have hlen' : xs.length = ys.length := by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      exact hlen
    simp only [zipInterleave, List.filter_cons, hpx, hpy, Bool.false_eq_true, ↓reduceIte]
    rw [filter_zipInterleave_right hlen'
      (fun z hz => hx z (List.mem_cons_of_mem x hz))
      (fun z hz => hy z (List.mem_cons_of_mem y hz))]

private theorem elements_map_add (t : BinaryTree ℕ) (d : ℕ) :
    elements (t.map (· + d)) = (elements t).image (· + d) := by
  induction t with
  | nil => simp only [BinaryTree.map, elements, Finset.image_empty]
  | node a l r ihl ihr =>
    simp only [BinaryTree.map, elements, ihl, ihr, Finset.image_insert, Finset.image_union]

private theorem mem_image_add_iff (S : Finset ℕ) (x d : ℕ) :
    x + d ∈ S.image (· + d) ↔ x ∈ S := by
  simp only [Finset.mem_image, Nat.add_right_cancel_iff, exists_eq_right]

private theorem regionAlternationsAux_map_add (A B : Finset ℕ) (d : ℕ)
    (prev : Option Bool) (xs : List ℕ) :
    regionAlternationsAux (A.image (· + d)) (B.image (· + d)) prev (xs.map (· + d)) =
      regionAlternationsAux A B prev xs := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, regionAlternationsAux, mem_image_add_iff]
    by_cases hxA : x ∈ A
    · simp only [hxA, ↓reduceIte, ih (some false)]
    · by_cases hxB : x ∈ B
      · simp only [hxA, hxB, ↓reduceIte, ih (some true)]
      · simp only [hxA, hxB, ↓reduceIte, ih prev]

private theorem interleaveBound_map_add (t : BinaryTree ℕ) (d : ℕ) (xs : List ℕ) :
    interleaveBound (t.map (· + d)) (xs.map (· + d)) = interleaveBound t xs := by
  induction t with
  | nil => rfl
  | node v l r ihl ihr =>
    simp only [BinaryTree.map, interleaveBound, ihl, ihr]
    cases l with
    | nil => rfl
    | node a ll lr =>
      simp only [BinaryTree.map, regionAlternations]
      have hL : elements (BinaryTree.node (a + d) (ll.map (· + d)) (lr.map (· + d))) =
          (elements (BinaryTree.node a ll lr)).image (· + d) := by
        simpa only [BinaryTree.map] using elements_map_add (.node a ll lr) d
      have hR : insert (v + d) (elements (r.map (· + d))) =
          (insert v (elements r)).image (· + d) := by
        rw [elements_map_add, Finset.image_insert]
      rw [hL, hR, regionAlternationsAux_map_add]

private theorem rightDyadicBST_add (h : ℕ) :
    ∀ a d : ℕ, 1 ≤ a →
      rightDyadicBST (a + d) h = (rightDyadicBST a h).map (· + d) := by
  induction h with
  | zero => intro _ _ _; rfl
  | succ h ih =>
    cases h with
    | zero => intro _ _ _; rfl
    | succ h' =>
      intro a d ha
      simp only [rightDyadicBST, BinaryTree.map]
      have hmid : a + d - 1 + 2 ^ (h' + 1) = (a - 1 + 2 ^ (h' + 1)) + d := by omega
      have hmid1 : a + d - 1 + 2 ^ (h' + 1) + 1 = (a - 1 + 2 ^ (h' + 1) + 1) + d := by omega
      rw [hmid1, hmid, ih a d ha,
        ih (a - 1 + 2 ^ (h' + 1) + 1) d (Nat.succ_le_succ (Nat.zero_le _))]

private theorem bitRevSeq_mem_lt (k : ℕ) {x : ℕ} (hx : x ∈ bitRevSeq k) : x < 2 ^ k := by
  rw [bitRevSeq, List.mem_map] at hx
  obtain ⟨j, _, rfl⟩ := hx
  exact bitReverseNat_lt k j

private theorem bitRevSeq_map_ge (k : ℕ) {y : ℕ}
    (hy : y ∈ (bitRevSeq k).map (· + 2 ^ k)) : 2 ^ k ≤ y := by
  rw [List.mem_map] at hy
  obtain ⟨x, _, rfl⟩ := hy
  omega

private theorem bitRevSeq_filter_lt (k : ℕ) :
    (bitRevSeq (k + 1)).filter (fun x => decide (x < 2 ^ k)) = bitRevSeq k := by
  rw [bitRevSeq_succ]
  exact filter_zipInterleave_left (by simp only [List.length_map])
    (fun _ hx => decide_eq_true (bitRevSeq_mem_lt k hx))
    (fun _ hy => decide_eq_false (Nat.not_lt_of_ge (bitRevSeq_map_ge k hy)))

private theorem bitRevSeq_filter_ge (k : ℕ) :
    (bitRevSeq (k + 1)).filter (fun x => decide (2 ^ k ≤ x)) =
      (bitRevSeq k).map (· + 2 ^ k) := by
  rw [bitRevSeq_succ]
  exact filter_zipInterleave_right (by simp only [List.length_map])
    (fun _ hx => decide_eq_false (Nat.not_le_of_lt (bitRevSeq_mem_lt k hx)))
    (fun _ hy => decide_eq_true (bitRevSeq_map_ge k hy))

private theorem interleaveBound_filter_lt {t : BinaryTree ℕ} {k : ℕ}
    (hsub : ∀ x ∈ elements t, x < 2 ^ k) :
    interleaveBound t (bitRevSeq (k + 1)) = interleaveBound t (bitRevSeq k) := by
  rw [← bitRevSeq_filter_lt k]
  exact (interleaveBound_filter (fun x hx => decide_eq_true (hsub x hx)) _).symm

private theorem rightDyadicBST_insert_Ico (k : ℕ) :
    insert (2 ^ k) (elements (rightDyadicBST (2 ^ k + 1) k)) =
      Finset.Ico (2 ^ k) (2 ^ (k + 1)) := by
  have hRel :=
    (ordered_and_elements_rightDyadicBST k (2 ^ k + 1) (Nat.succ_le_succ (Nat.zero_le _))).2
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  rw [hRel]
  ext x
  simp only [Finset.mem_insert, Finset.mem_Ico]
  omega

private theorem mul_two_pow_succ_step (n : ℕ) :
    (n + 1 + 1) * 2 ^ (n + 1 + 1) = 2 * ((n + 1) * 2 ^ (n + 1)) + 2 ^ (n + 1 + 1) := by
  have h2 : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
  rw [h2]; ring

private theorem two_mul_pow_le_mul_pow_add_two (n : ℕ) :
    2 * 2 ^ (n + 1) ≤ (n + 1) * 2 ^ (n + 1) + 2 := by
  cases n with
  | zero => decide
  | succ m =>
    have : 2 * 2 ^ (m + 1 + 1) ≤ (m + 1 + 1) * 2 ^ (m + 1 + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

private theorem interleaveBound_rightDyadicBST_shift (k : ℕ) :
    interleaveBound (rightDyadicBST (2 ^ k + 1) k) (bitRevSeq (k + 1)) =
      interleaveBound (rightDyadicBST 1 k) (bitRevSeq k) := by
  have hRel :=
    (ordered_and_elements_rightDyadicBST k (2 ^ k + 1) (Nat.succ_le_succ (Nat.zero_le _))).2
  have hRtree : rightDyadicBST (2 ^ k + 1) k = (rightDyadicBST 1 k).map (· + 2 ^ k) := by
    have := rightDyadicBST_add k 1 (2 ^ k) le_rfl
    simpa only [Nat.add_comm 1 (2 ^ k)] using this
  have h1 : interleaveBound (rightDyadicBST (2 ^ k + 1) k) (bitRevSeq (k + 1)) =
      interleaveBound (rightDyadicBST (2 ^ k + 1) k)
        ((bitRevSeq (k + 1)).filter (fun x => decide (2 ^ k ≤ x))) := by
    refine (interleaveBound_filter ?_ _).symm
    intro x hx
    rw [hRel, Finset.mem_Ico] at hx
    exact decide_eq_true (by omega)
  rw [h1, bitRevSeq_filter_ge, hRtree, interleaveBound_map_add]

private theorem interleaveBound_rightDyadicBST (h : ℕ) (hh : 1 ≤ h) :
    interleaveBound (rightDyadicBST 1 h) (bitRevSeq h) = h * 2 ^ h + 2 - 2 * 2 ^ h := by
  induction h with
  | zero => omega
  | succ h ih =>
    cases h with
    | zero => rfl
    | succ h' =>
      have hmid : (1 - 1) + 2 ^ (h' + 1) = 2 ^ (h' + 1) := by omega
      have hpow : 1 ≤ 2 ^ (h' + 1) := Nat.one_le_two_pow
      have hLel := (ordered_and_elements_rightDyadicBST (h' + 1) 1 le_rfl).2
      have hLnonNil : ∃ a ll lr, rightDyadicBST 1 (h' + 1) = .node a ll lr := by
        cases h' with
        | zero => exact ⟨1, .nil, .nil, rfl⟩
        | succ h'' =>
          exact ⟨(1 - 1) + 2 ^ (h'' + 1), rightDyadicBST 1 (h'' + 1),
            rightDyadicBST ((1 - 1) + 2 ^ (h'' + 1) + 1) (h'' + 1), rfl⟩
      obtain ⟨a₀, ll₀, lr₀, hLnode⟩ := hLnonNil
      have hleftIB : interleaveBound (rightDyadicBST 1 (h' + 1)) (bitRevSeq (h' + 1 + 1)) =
          interleaveBound (rightDyadicBST 1 (h' + 1)) (bitRevSeq (h' + 1)) :=
        interleaveBound_filter_lt fun x hx => by rw [hLel, Finset.mem_Ico] at hx; omega
      have hrightIB := interleaveBound_rightDyadicBST_shift (h' + 1)
      have hrootIB :
          regionAlternations (elements (rightDyadicBST 1 (h' + 1)))
            (insert (2 ^ (h' + 1)) (elements (rightDyadicBST (2 ^ (h' + 1) + 1) (h' + 1))))
            (bitRevSeq (h' + 1 + 1)) = 2 ^ (h' + 1 + 1) - 2 := by
        obtain ⟨tail, hhead, htlen, htail⟩ := bitRevSeq_head (h' + 1)
        let A := elements (rightDyadicBST 1 (h' + 1))
        let B := insert (2 ^ (h' + 1)) (elements (rightDyadicBST (2 ^ (h' + 1) + 1) (h' + 1)))
        change regionAlternations A B (bitRevSeq (h' + 1 + 1)) = _
        have hAeq : A = Finset.Ico 1 (2 ^ (h' + 1)) := by
          dsimp only [A]; rw [hLel]; congr 1; omega
        have hBeq : B = Finset.Ico (2 ^ (h' + 1)) (2 ^ (h' + 1 + 1)) :=
          rightDyadicBST_insert_Ico (h' + 1)
        have hdisj : Disjoint A B := by
          rw [hAeq, hBeq, Finset.disjoint_left]
          intro x hxA hxB; rw [Finset.mem_Ico] at hxA hxB; omega
        have h0A : 0 ∉ A := by rw [hAeq, Finset.mem_Ico]; omega
        have h0B : 0 ∉ B := by rw [hBeq, Finset.mem_Ico]; omega
        have hy0A : 2 ^ (h' + 1) ∉ A := by rw [hAeq, Finset.mem_Ico]; omega
        have hy0B : 2 ^ (h' + 1) ∈ B := by
          rw [hBeq, Finset.mem_Ico]
          have h2 : 2 ^ (h' + 1 + 1) = 2 * 2 ^ (h' + 1) := by ring
          omega
        have htailne : tail ≠ [] := by
          intro hnil
          rw [hnil, List.length_nil] at htlen
          have : 2 ^ (h' + 1) = 2 * 2 ^ h' := by ring
          have : 1 ≤ 2 ^ h' := Nat.one_le_two_pow
          omega
        rw [regionAlternations, bitRevSeq_succ, hhead]
        simp only [List.map_cons, Nat.zero_add, zipInterleave]
        rw [regionAlternationsAux_cons]
        simp only [h0A, h0B, ↓reduceIte]
        rw [regionAlternationsAux_cons]
        simp only [hy0A, hy0B, ↓reduceIte, Nat.zero_add]
        have hAB := regionAlternationsAux_zipInterleave_AB
          (xs := tail) (ys := tail.map (· + 2 ^ (h' + 1))) hdisj (some true) htailne
          (by simp only [List.length_map])
          (fun x hx => by rw [hAeq, Finset.mem_Ico]; exact htail x hx)
          (fun y hy => by
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            rw [hBeq, Finset.mem_Ico]
            have hxlt := (htail x hx).2
            have h2 : 2 ^ (h' + 1 + 1) = 2 * 2 ^ (h' + 1) := by ring
            omega)
        rw [hAB, htlen]
        dsimp only
        have h2 : 2 ^ (h' + 1 + 1) = 2 * 2 ^ (h' + 1) := by ring
        omega
      have hih := ih (by omega)
      conv_lhs => rw [rightDyadicBST, interleaveBound.eq_def]
      dsimp only
      rw [hmid, hLnode]
      simp only [← hLnode]
      rw [hrootIB, hleftIB, hrightIB, hih]
      have h2 : 2 ^ (h' + 1 + 1) = 2 * 2 ^ (h' + 1) := by ring
      have hge := two_mul_pow_le_mul_pow_add_two h'
      have hmul := mul_two_pow_succ_step h'
      omega

private theorem interleaveBound_dyadicRefBST (k : ℕ) (hk : 1 ≤ k) :
    interleaveBound (dyadicRefBST 0 k) (bitRevSeq k) = k * 2 ^ k + k + 2 - 2 * 2 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k' =>
      have hpow : 1 ≤ 2 ^ (k' + 1) := Nat.one_le_two_pow
      have hmid : 0 + 2 ^ (k' + 1) = 2 ^ (k' + 1) := Nat.zero_add _
      have hLel := (ordered_and_elements_dyadicRefBST (k' + 1) 0).2
      have hLnonNil : ∃ a ll lr, dyadicRefBST 0 (k' + 1) = .node a ll lr :=
        ⟨0 + 2 ^ k', dyadicRefBST 0 k', rightDyadicBST (0 + 2 ^ k' + 1) k', rfl⟩
      obtain ⟨a₀, ll₀, lr₀, hLnode⟩ := hLnonNil
      have hleftIB : interleaveBound (dyadicRefBST 0 (k' + 1)) (bitRevSeq (k' + 1 + 1)) =
          interleaveBound (dyadicRefBST 0 (k' + 1)) (bitRevSeq (k' + 1)) :=
        interleaveBound_filter_lt fun x hx => by rw [hLel, Finset.mem_Ico] at hx; omega
      have hrightIB := interleaveBound_rightDyadicBST_shift (k' + 1)
      have hrootIB :
          regionAlternations (elements (dyadicRefBST 0 (k' + 1)))
            (insert (2 ^ (k' + 1)) (elements (rightDyadicBST (2 ^ (k' + 1) + 1) (k' + 1))))
            (bitRevSeq (k' + 1 + 1)) = 2 ^ (k' + 1 + 1) - 1 := by
        let A := elements (dyadicRefBST 0 (k' + 1))
        let B := insert (2 ^ (k' + 1)) (elements (rightDyadicBST (2 ^ (k' + 1) + 1) (k' + 1)))
        change regionAlternations A B (bitRevSeq (k' + 1 + 1)) = _
        have hAeq : A = Finset.Ico 0 (2 ^ (k' + 1)) := by dsimp only [A]; rw [hLel, Nat.zero_add]
        have hBeq : B = Finset.Ico (2 ^ (k' + 1)) (2 ^ (k' + 1 + 1)) :=
          rightDyadicBST_insert_Ico (k' + 1)
        have hdisj : Disjoint A B := by
          rw [hAeq, hBeq, Finset.disjoint_left]
          intro x hxA hxB; rw [Finset.mem_Ico] at hxA hxB; omega
        have hne : bitRevSeq (k' + 1) ≠ [] := by
          intro hnil
          have hlen : (bitRevSeq (k' + 1)).length = 2 ^ (k' + 1) := by
            simp only [bitRevSeq, List.length_map, List.length_range]
          rw [hnil, List.length_nil] at hlen; omega
        rw [regionAlternations, bitRevSeq_succ]
        have hAB := regionAlternationsAux_zipInterleave_AB
          (xs := bitRevSeq (k' + 1)) (ys := (bitRevSeq (k' + 1)).map (· + 2 ^ (k' + 1)))
          hdisj none hne (by simp only [List.length_map])
          (fun x hx => by
            rw [hAeq, Finset.mem_Ico]
            exact ⟨Nat.zero_le _, bitRevSeq_mem_lt (k' + 1) hx⟩)
          (fun y hy => by
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            rw [hBeq, Finset.mem_Ico]
            have hxlt := bitRevSeq_mem_lt (k' + 1) hx
            have h2 : 2 ^ (k' + 1 + 1) = 2 * 2 ^ (k' + 1) := by ring
            omega)
        rw [hAB]
        simp only [Nat.zero_add, bitRevSeq, List.length_map, List.length_range]
        have h2 : 2 ^ (k' + 1 + 1) = 2 * 2 ^ (k' + 1) := by ring
        omega
      have hih := ih (by omega)
      have hR := interleaveBound_rightDyadicBST (k' + 1) (by omega)
      conv_lhs => rw [dyadicRefBST, interleaveBound.eq_def]
      dsimp only
      rw [hmid, hLnode]
      simp only [← hLnode]
      rw [hrootIB, hleftIB, hrightIB, hih, hR]
      have h2 : 2 ^ (k' + 1 + 1) = 2 * 2 ^ (k' + 1) := by ring
      have hge1 := two_mul_pow_le_mul_pow_add_two k'
      have hmul := mul_two_pow_succ_step k'
      omega

private def totalVisitsTree {α : Type*} : BinaryTree α → ℕ
  | .nil => 0
  | .node _ l r => (l.numNodes + r.numNodes + 1) + totalVisitsTree l + totalVisitsTree r

private theorem numNodes_le_totalVisitsTree {α : Type*} (t : BinaryTree α) :
    t.numNodes ≤ totalVisitsTree t := by
  induction t with
  | nil => exact le_rfl
  | node _ l r _ _ =>
    simp only [BinaryTree.numNodes, totalVisitsTree]
    omega

private theorem add_three_le_two_pow_add_two (k : ℕ) : k + 3 ≤ 2 ^ (k + 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h2 : 2 ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by ring
    omega

private theorem totalVisitsTree_lower_bound {α : Type*} (k : ℕ) :
    ∀ t : BinaryTree α, (k + 1) * t.numNodes + (k + 2) ≤ totalVisitsTree t + 2 ^ (k + 1) := by
  induction k with
  | zero =>
    intro t
    have h := numNodes_le_totalVisitsTree t
    omega
  | succ k ih =>
    intro t
    cases t with
    | nil =>
      simp only [BinaryTree.numNodes, Nat.mul_zero, Nat.zero_add, totalVisitsTree]
      exact add_three_le_two_pow_add_two k
    | node _ l r =>
      have hl := ih l
      have hr := ih r
      have h2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
      simp only [BinaryTree.numNodes, totalVisitsTree]
      linarith

private theorem sum_searchVisits_eq_totalVisitsTree {α : Type*} [LinearOrder α]
    {t : BinaryTree α} (ht : Ordered t) :
    (∑ x ∈ elements t, searchVisits x t) = totalVisitsTree t := by
  induction t with
  | nil => simp only [elements, Finset.sum_empty, totalVisitsTree]
  | node a l r ihl ihr =>
    obtain ⟨hl, hr, hla, har⟩ := ht
    have hnotMem : a ∉ elements l ∪ elements r :=
      SearchTree.Ordered.notMem_elements_union ⟨hl, hr, hla, har⟩
    have hdisj : Disjoint (elements l) (elements r) :=
      SearchTree.Ordered.disjoint_elements ⟨hl, hr, hla, har⟩
    simp only [elements, totalVisitsTree]
    rw [Finset.sum_insert hnotMem, Finset.sum_union hdisj]
    have ha : searchVisits a (.node a l r) = 1 := by
      simp only [searchVisits, lt_irrefl, ↓reduceIte]
    have hLsum : (∑ x ∈ elements l, searchVisits x (.node a l r)) =
        (elements l).card + ∑ x ∈ elements l, searchVisits x l := by
      have h1 : ∀ x ∈ elements l, searchVisits x (.node a l r) = 1 + searchVisits x l := by
        intro x hx
        simp only [searchVisits, hla x hx, ↓reduceIte]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
        Finset.sum_const_nat fun _ _ => rfl, Nat.mul_one]
    have hRsum : (∑ x ∈ elements r, searchVisits x (.node a l r)) =
        (elements r).card + ∑ x ∈ elements r, searchVisits x r := by
      have h1 : ∀ x ∈ elements r, searchVisits x (.node a l r) = 1 + searchVisits x r := by
        intro x hx
        have hax : a < x := har x hx
        have hna : ¬ x < a := not_lt_of_gt hax
        simp only [searchVisits, hna, hax, ↓reduceIte]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
        Finset.sum_const_nat fun _ _ => rfl, Nat.mul_one]
    rw [ha, hLsum, hRsum, ihl hl, ihr hr, SearchTree.card_elements hl, SearchTree.card_elements hr]
    omega

private theorem staticBSTCost_range_eq_totalVisitsTree {t : BinaryTree ℕ} {n : ℕ}
    (ht : Ordered t) (he : elements t = Finset.range n) :
    staticBSTCost t (List.range n) = totalVisitsTree t := by
  rw [staticBSTCost, ← sum_searchVisits_eq_totalVisitsTree ht, he]
  have h1 : ∑ x ∈ Finset.range n, searchVisits x t =
      ((List.range n).map fun x => searchVisits x t).sum := by
    have hto : (List.range n).toFinset = Finset.range n := List.toFinset_range n
    rw [← hto, List.sum_toFinset _ List.nodup_range]
  exact h1.symm

private theorem staticBSTCost_perm {α : Type*} [LinearOrder α] (t : BinaryTree α)
    {xs ys : List α} (hp : xs.Perm ys) :
    staticBSTCost t xs = staticBSTCost t ys :=
  (hp.map fun x => searchVisits x t).sum_eq

private theorem optStaticBSTCost_perm {α : Type*} [LinearOrder α] (s : Finset α)
    {xs ys : List α} (hp : xs.Perm ys) :
    optStaticBSTCost s xs = optStaticBSTCost s ys := by
  simp only [optStaticBSTCost]
  congr 1
  ext c
  constructor <;> rintro ⟨tStar, hord, hel, hcost⟩
  · exact ⟨tStar, hord, hel, (staticBSTCost_perm tStar hp).symm.trans hcost⟩
  · exact ⟨tStar, hord, hel, (staticBSTCost_perm tStar hp).trans hcost⟩

private theorem numNodes_rightDyadicBST (h : ℕ) :
    ∀ a : ℕ, (rightDyadicBST a h).numNodes = 2 ^ h - 1 := by
  induction h with
  | zero => intro _; rfl
  | succ h ih =>
    cases h with
    | zero => intro _; rfl
    | succ h' =>
      intro a
      simp only [rightDyadicBST, BinaryTree.numNodes, ih]
      have hpow : 1 ≤ 2 ^ (h' + 1) := Nat.one_le_two_pow
      have h2 : 2 ^ (h' + 1 + 1) = 2 * 2 ^ (h' + 1) := by ring
      omega

private theorem numNodes_dyadicRefBST (k : ℕ) :
    ∀ lo : ℕ, (dyadicRefBST lo k).numNodes = 2 ^ k := by
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro lo
    simp only [dyadicRefBST, BinaryTree.numNodes, ih, numNodes_rightDyadicBST]
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

private theorem totalVisitsTree_rightDyadicBST (h : ℕ) :
    ∀ a : ℕ, totalVisitsTree (rightDyadicBST a h) = h * 2 ^ h + 1 - 2 ^ h := by
  induction h with
  | zero => intro _; rfl
  | succ h ih =>
    cases h with
    | zero => intro _; rfl
    | succ h' =>
      intro a
      simp only [rightDyadicBST, totalVisitsTree, numNodes_rightDyadicBST, ih]
      have hpow : 1 ≤ 2 ^ (h' + 1) := Nat.one_le_two_pow
      have hle : 2 ^ (h' + 1) ≤ (h' + 1) * 2 ^ (h' + 1) := Nat.le_mul_of_pos_left _ (by omega)
      have hmul := mul_two_pow_succ_step h'
      have h2 : 2 ^ (h' + 1 + 1) = 2 * 2 ^ (h' + 1) := by ring
      omega

private theorem totalVisitsTree_dyadicRefBST (k : ℕ) :
    ∀ lo : ℕ, totalVisitsTree (dyadicRefBST lo k) = k * 2 ^ k + k + 2 - 2 ^ k := by
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro lo
    simp only [dyadicRefBST, totalVisitsTree, numNodes_dyadicRefBST, numNodes_rightDyadicBST,
      ih, totalVisitsTree_rightDyadicBST]
    cases k with
    | zero => decide
    | succ k' =>
      have hmul := mul_two_pow_succ_step k'
      have h2 : 2 ^ (k' + 1 + 1) = 2 * 2 ^ (k' + 1) := by ring
      have hpow : 1 ≤ 2 ^ (k' + 1) := Nat.one_le_two_pow
      have hle : 2 ^ (k' + 1) ≤ (k' + 1) * 2 ^ (k' + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega

private theorem optStaticBSTCost_range (k : ℕ) :
    optStaticBSTCost (Finset.range (2 ^ k)) (List.range (2 ^ k)) =
      k * 2 ^ k + k + 2 - 2 ^ k := by
  let S : Set ℕ := {c : ℕ | ∃ tStar : BinaryTree ℕ, Ordered tStar ∧
    elements tStar = Finset.range (2 ^ k) ∧ staticBSTCost tStar (List.range (2 ^ k)) = c}
  have hmem : k * 2 ^ k + k + 2 - 2 ^ k ∈ S := by
    refine ⟨dyadicRefBST 0 k, (ordered_and_elements_dyadicRefBST k 0).1, ?_, ?_⟩
    · rw [(ordered_and_elements_dyadicRefBST k 0).2, Nat.zero_add, Nat.Ico_zero_eq_range]
    · rw [staticBSTCost_range_eq_totalVisitsTree (ordered_and_elements_dyadicRefBST k 0).1]
      · exact totalVisitsTree_dyadicRefBST k 0
      · rw [(ordered_and_elements_dyadicRefBST k 0).2, Nat.zero_add, Nat.Ico_zero_eq_range]
  have hle : ∀ c ∈ S, k * 2 ^ k + k + 2 - 2 ^ k ≤ c := by
    rintro c ⟨tStar, hord, hel, rfl⟩
    rw [staticBSTCost_range_eq_totalVisitsTree hord hel]
    have hnodes : tStar.numNodes = 2 ^ k := by
      rw [← SearchTree.card_elements hord, hel, Finset.card_range]
    have hlb := totalVisitsTree_lower_bound k tStar
    rw [hnodes] at hlb
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hmul : (k + 1) * 2 ^ k = k * 2 ^ k + 2 ^ k := by ring
    omega
  exact le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ hle)

private def leftSpine : ℕ → BinaryTree ℕ
  | 0 => .nil
  | m + 1 => .node m (leftSpine m) .nil

private def rightSpine (a : ℕ) : ℕ → BinaryTree ℕ
  | 0 => .nil
  | m + 1 => .node a .nil (rightSpine (a + 1) m)

private def combState (i m : ℕ) : BinaryTree ℕ :=
  .node i (leftSpine i) (rightSpine (i + 1) m)

private theorem ordered_and_elements_leftSpine (m : ℕ) :
    Ordered (leftSpine m) ∧ elements (leftSpine m) = Finset.range m := by
  induction m with
  | zero => exact ⟨trivial, rfl⟩
  | succ m ih =>
    refine ⟨⟨ih.1, trivial, fun x hx => ?_, fun _ hx => by
      simp only [elements, Finset.notMem_empty] at hx⟩, ?_⟩
    · rw [ih.2, Finset.mem_range] at hx
      exact hx
    · ext x
      simp only [leftSpine, SearchTree.mem_elements_node, ih.2, Finset.mem_range]
      simp only [elements, Finset.notMem_empty, or_false]
      omega

private theorem ordered_and_elements_rightSpine (m : ℕ) :
    ∀ a : ℕ, Ordered (rightSpine a m) ∧ elements (rightSpine a m) = Finset.Ico a (a + m) := by
  induction m with
  | zero =>
    intro a
    refine ⟨trivial, ?_⟩
    simp only [rightSpine, elements, Nat.add_zero, Finset.Ico_self]
  | succ m ih =>
    intro a
    have hR := ih (a + 1)
    refine ⟨⟨trivial, hR.1, fun _ hx => by simp only [elements, Finset.notMem_empty] at hx,
      fun x hx => ?_⟩, ?_⟩
    · rw [hR.2, Finset.mem_Ico] at hx
      omega
    · ext x
      simp only [rightSpine, SearchTree.mem_elements_node, hR.2, Finset.mem_Ico]
      simp only [elements, Finset.notMem_empty, false_or]
      omega

private theorem ordered_and_elements_combState (i m : ℕ) :
    Ordered (combState i m) ∧ elements (combState i m) = Finset.range (i + 1 + m) := by
  have hL := ordered_and_elements_leftSpine i
  have hR := ordered_and_elements_rightSpine m (i + 1)
  refine ⟨⟨hL.1, hR.1, fun x hx => ?_, fun x hx => ?_⟩, ?_⟩
  · rw [hL.2, Finset.mem_range] at hx
    exact hx
  · rw [hR.2, Finset.mem_Ico] at hx
    omega
  · ext x
    simp only [combState, SearchTree.mem_elements_node, hL.2, hR.2, Finset.mem_range,
      Finset.mem_Ico]
    omega

private theorem isRootClosed_of_disjoint {α : Type*} [LinearOrder α] {U : Finset α}
    {t : BinaryTree α} (h : ∀ y ∈ elements t, y ∉ U) : IsRootClosed U t := by
  cases t with
  | nil => trivial
  | node a l r =>
    refine ⟨fun ha => absurd ha (h a (SearchTree.mem_elements_node.mpr (Or.inl rfl))),
      fun _ => h⟩

private theorem comb_step_zero (m : ℕ) :
    IsValidDynBSTStep (combState 0 m) (combState 0 m) {0} 0 := by
  have hord := ordered_and_elements_combState 0 m
  have hrc : IsRootClosed {0} (combState 0 m) := by
    refine ⟨fun _ => ⟨trivial, isRootClosed_of_disjoint fun y hy => ?_⟩,
      fun h => absurd (Finset.mem_singleton_self 0) h⟩
    rw [(ordered_and_elements_rightSpine m 1).2, Finset.mem_Ico] at hy
    simp only [Finset.mem_singleton]
    omega
  refine ⟨hord.1, hord.1, rfl, ?_, Finset.mem_singleton_self 0, hrc, hrc, rfl⟩
  intro y hy
  rw [Finset.mem_singleton] at hy
  rw [hord.2, Finset.mem_range]
  omega

private theorem comb_step_succ (i m : ℕ) :
    IsValidDynBSTStep (combState i (m + 1)) (combState (i + 1) m) {i, i + 1} (i + 1) := by
  have hord1 := ordered_and_elements_combState i (m + 1)
  have hord2 := ordered_and_elements_combState (i + 1) m
  have heq : elements (combState (i + 1) m) = elements (combState i (m + 1)) := by
    rw [hord1.2, hord2.2]
    congr 1
    omega
  have hsub : ({i, i + 1} : Finset ℕ) ⊆ elements (combState i (m + 1)) := by
    intro y hy
    rw [hord1.2, Finset.mem_range]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    omega
  have hLdisj : ∀ y ∈ elements (leftSpine i), y ∉ ({i, i + 1} : Finset ℕ) := by
    intro y hy
    rw [(ordered_and_elements_leftSpine i).2, Finset.mem_range] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hRdisj : ∀ y ∈ elements (rightSpine (i + 2) m), y ∉ ({i, i + 1} : Finset ℕ) := by
    intro y hy
    rw [(ordered_and_elements_rightSpine m (i + 2)).2, Finset.mem_Ico] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hiMem : i ∈ ({i, i + 1} : Finset ℕ) := Finset.mem_insert_self i _
  have hi1Mem : i + 1 ∈ ({i, i + 1} : Finset ℕ) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self (i + 1))
  have hrc1 : IsRootClosed {i, i + 1} (combState i (m + 1)) := by
    refine ⟨fun _ => ⟨isRootClosed_of_disjoint hLdisj, ?_⟩, fun h => absurd hiMem h⟩
    refine ⟨fun _ => ⟨trivial, isRootClosed_of_disjoint hRdisj⟩, fun h => absurd hi1Mem h⟩
  have hrc2 : IsRootClosed {i, i + 1} (combState (i + 1) m) := by
    refine ⟨fun _ => ⟨?_, isRootClosed_of_disjoint hRdisj⟩, fun h => absurd hi1Mem h⟩
    refine ⟨fun _ => ⟨isRootClosed_of_disjoint hLdisj, trivial⟩, fun h => absurd hiMem h⟩
  have hfringe :
      untouchedFringe {i, i + 1} (combState (i + 1) m) =
      untouchedFringe {i, i + 1} (combState i (m + 1)) := by
    simp only [combState, leftSpine, rightSpine, untouchedFringe, hiMem, hi1Mem, ↓reduceIte,
      List.append_assoc]
  exact ⟨hord1.1, hord2.1, heq, hsub, hi1Mem, hrc1, hrc2, hfringe⟩

private theorem comb_exec_suffix (m : ℕ) :
    ∀ i : ℕ, ∃ Us : List (Finset ℕ),
      IsValidDynBSTExec (combState i m) ((List.range m).map (· + (i + 1))) Us ∧
      (Us.map Finset.card).sum = 2 * m := by
  induction m with
  | zero =>
    intro i
    exact ⟨[], IsValidDynBSTExec.nil (ordered_and_elements_combState i 0).1, rfl⟩
  | succ m ih =>
    intro i
    obtain ⟨Us, hexec, hcost⟩ := ih (i + 1)
    have hlist : (List.range (m + 1)).map (· + (i + 1)) =
        (i + 1) :: (List.range m).map (· + (i + 2)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.zero_add]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_apply]
      omega
    refine ⟨{i, i + 1} :: Us, ?_, ?_⟩
    · rw [hlist]
      exact IsValidDynBSTExec.cons (comb_step_succ i m) hexec
    · have hcard : ({i, i + 1} : Finset ℕ).card = 2 := by
        rw [Finset.card_pair (by omega)]
      simp only [List.map_cons, List.sum_cons, hcard, hcost]
      omega

end BitRevProof

/-- **Exact Bit-Reversal Interleave and Optimal-Static-BST Identities** (`k ≥ 1`). -/
theorem bitRevSeq_exact_interleave_and_optStatic {k : ℕ} (hk : 1 ≤ k) :
    Ordered (dyadicRefBST 0 k) ∧
    elements (dyadicRefBST 0 k) = Finset.range (2 ^ k) ∧
    interleaveBound (dyadicRefBST 0 k) (bitRevSeq k) = k * 2 ^ k + k + 2 - 2 * 2 ^ k ∧
    optStaticBSTCost (Finset.range (2 ^ k)) (bitRevSeq k) = k * 2 ^ k + k + 2 - 2 ^ k ∧
    optStaticBSTCost (Finset.range (2 ^ k)) (List.range (2 ^ k)) = k * 2 ^ k + k + 2 - 2 ^ k := by
  have hord := ordered_and_elements_dyadicRefBST k 0
  have hel : elements (dyadicRefBST 0 k) = Finset.range (2 ^ k) := by
    rw [hord.2, Nat.zero_add, Nat.Ico_zero_eq_range]
  have hoptRange := optStaticBSTCost_range k
  have hoptBitRev : optStaticBSTCost (Finset.range (2 ^ k)) (bitRevSeq k) =
      k * 2 ^ k + k + 2 - 2 ^ k := by
    rw [optStaticBSTCost_perm (Finset.range (2 ^ k)) (bitRevSeq_perm_range k), hoptRange]
  exact ⟨hord.1, hel, interleaveBound_dyadicRefBST k hk, hoptBitRev, hoptRange⟩

/-- **Offline Dynamic-BST `Ω(n log₂ n)` Bit-Reversal Lower Bound vs. `2 n - 1` Sequential Cost:**
`bitRevSeq k` forces `(k - 2) * 2 ^ (k - 1) + 2` touches on every offline BST, whereas its
monotone permutation `List.range (2 ^ k)` executes in exact cost `2 * 2 ^ k - 1` (`k ≥ 3`). -/
theorem dynBST_bitRev_lower_bound_and_range_linear {k : ℕ} (hk : 3 ≤ k) :
    (∀ (t₀ : BinaryTree ℕ) (Us : List (Finset ℕ)),
      elements t₀ = Finset.range (2 ^ k) → IsValidDynBSTExec t₀ (bitRevSeq k) Us →
      (k - 2) * 2 ^ (k - 1) + 2 ≤ (Us.map Finset.card).sum) ∧
    (∃ (t₀ : BinaryTree ℕ) (Us : List (Finset ℕ)),
      elements t₀ = Finset.range (2 ^ k) ∧ IsValidDynBSTExec t₀ (List.range (2 ^ k)) Us ∧
      (Us.map Finset.card).sum = 2 * 2 ^ k - 1) := by
  constructor
  · intro t₀ Us heq hexec
    have hexact := bitRevSeq_exact_interleave_and_optStatic (by omega : 1 ≤ k)
    have hlb := (interleaveBound_le_two_mul_dynBSTCost hexact.1
      (hexact.2.1.trans heq.symm) hexec).1
    rw [hexact.2.2.1] at hlb
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1]
      ring
    have hmul : (k - 2) * 2 ^ k + 2 * 2 ^ k = k * 2 ^ k := by
      rw [← Nat.add_mul]
      congr 1
      omega
    have hmul2 : 2 * ((k - 2) * 2 ^ (k - 1)) = (k - 2) * 2 ^ k := by
      rw [hpow]
      ring
    omega
  · have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    let m := 2 ^ k - 1
    have hm : 2 ^ k = m + 1 := by omega
    obtain ⟨Us, hexec, hcost⟩ := comb_exec_suffix m 0
    refine ⟨combState 0 m, {0} :: Us, ?_, ?_, ?_⟩
    · rw [(ordered_and_elements_combState 0 m).2]
      congr 1
      omega
    · have hlist : List.range (2 ^ k) = 0 :: (List.range m).map (· + 1) := by
        rw [hm, List.range_succ_eq_map]
      rw [hlist]
      exact IsValidDynBSTExec.cons (comb_step_zero m) hexec
    · simp only [List.map_cons, List.sum_cons, Finset.card_singleton, hcost]
      omega

end Cslib.DataStructure.SplayTree
