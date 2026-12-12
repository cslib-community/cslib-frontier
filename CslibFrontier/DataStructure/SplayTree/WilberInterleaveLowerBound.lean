/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.WilberFirst
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Perm.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Static-BST Upper Bound and Exact `2^k` Bit-Reversal Dynamic-BST Separation

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
consequences of the canonical touched-subtree BST model (`TouchedExecution` in `BSTModel.lean`),
Wilber's first lower bound (`wilberFirst`, `wilberFirst_le_two_mul_cost`, `completeBST`,
`zipInterleave` in `WilberFirst.lean`), and `Cslib.Radix.bitRev`:

1. **Static-BST comparison:** `wilberFirst P xs ≤ staticBSTCost P xs` (constant `1`) for every
   ordered reference BST `P` and access sequence `xs`.
2. **Exact `2^k` bit-reversal interleave and optimal static-BST cost:** on the full `2^k`-key
   bit-reversal permutation `bitRevSeq k` and dyadic reference tree `dyadicRefBST 0 k`,
   `wilberFirst (dyadicRefBST 0 k) (bitRevSeq k) = k * 2 ^ k + k + 2 - 2 * 2 ^ k`, while both
   `bitRevSeq k` and `List.range (2 ^ k)` have exact optimal static-BST cost
   `k * 2 ^ k + k + 2 - 2 ^ k`.
3. **Same-frequency dynamic-BST separation:** for `k ≥ 3`, every `TouchedExecution` serving
   `bitRevSeq k` from an ordered BST on `Finset.range (2 ^ k)` has cost at least
   `(k - 2) * 2 ^ (k - 1) + 2`, whereas the monotone permutation `List.range (2 ^ k)` admits a
   `TouchedExecution` from an ordered comb tree of exact cost `2 * 2 ^ k - 1`.

## Main definitions

* `staticBSTCost`: node-visit search cost of an access sequence on a fixed static BST.
* `optStaticBSTCost`: minimum static-BST search cost over all ordered BSTs representing a key set.
* `bitRevSeq`: bit-reversal permutation of `List.range (2 ^ k)` via `Cslib.Radix.bitRev`.
* `dyadicRefBST`: canonical dyadic reference BST on `[lo, lo + 2 ^ k)` built with `completeBST`.

## Main results

* `wilberFirst_le_staticBSTCost`: constant-`1` upper bound `wilberFirst P xs ≤ staticBSTCost P xs`
  against the static search cost of the reference tree `P`.
* `bitRevSeq_exact_interleave_and_optStatic`: exact `wilberFirst` and `optStaticBSTCost`
  identities on `bitRevSeq k` and `List.range (2 ^ k)`.
* `dynBST_bitRev_lower_bound_and_range_linear`: offline `TouchedExecution` lower bound on
  `bitRevSeq k` contrasted with exact `2 * 2 ^ k - 1` sequential execution cost on
  `List.range (2 ^ k)` (`k ≥ 3`).

## References

* [Knuth1971] Donald E. Knuth, *Optimum Binary Search Trees*, Acta Informatica 1(1), 14–25, 1971.
* [Wilber1989] Robert Wilber, *Lower Bounds for Accessing Binary Search Trees with Rotations*,
  SIAM Journal on Computing 18(1), 56–67, 1989 (cited at topic level; journal full text not
  inspected).
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.DataStructure.SplayTree

open Cslib.DataStructure.SearchTree (elements Ordered mem_elements_node searchVisits)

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

/-! ### Constant-`1` Static-BST Upper Bound on `wilberFirst` -/

section StaticBound

variable {α : Type*} [LinearOrder α]

private theorem wilberFirst_node {v : α} {l r : BinaryTree α}
    (h : Ordered (.node v l r)) (xs : List α) :
    wilberFirst (.node v l r) xs =
      interleave (.node v l r) v xs + wilberFirst l xs + wilberFirst r xs := by
  simp only [wilberFirst, elements, Finset.sum_insert h.notMem_elements_union,
    Finset.sum_union h.disjoint_elements, ← add_assoc]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun z hz => by
      simp only [interleave, regionSides_congr_subtreeAt (subtreeAt_node_of_lt (h.2.2.1 z hz) l r)]
  · exact Finset.sum_congr rfl fun z hz => by
      simp only [interleave, regionSides_congr_subtreeAt (subtreeAt_node_of_gt (h.2.2.2 z hz) l r)]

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
    rcases mem_elements_node.mp hx with rfl | hxl | hxr
    · have hnl : x ∉ elements l := fun h1 => lt_irrefl x (hla x h1)
      have hnr : x ∉ elements r := fun h1 => lt_irrefl x (har x h1)
      simp only [lt_irrefl, ↓reduceIte, hnl, hnr, Nat.add_zero]
    · have hxa : x < a := hla x hxl
      have hnr : x ∉ elements r := fun h1 => lt_asymm hxa (har x h1)
      simp only [hxa, ↓reduceIte, hxl, hnr, Nat.add_zero]
    · have hax : a < x := har x hxr
      have hnl : x ∉ elements l := fun h1 => lt_asymm hax (hla x h1)
      simp only [not_lt_of_gt hax, hax, ↓reduceIte, hnl, hxr, Nat.add_zero]
  · have hnl : x ∉ elements l := fun h1 => hx (mem_elements_node.mpr (.inr (.inl h1)))
    have hnr : x ∉ elements r := fun h1 => hx (mem_elements_node.mpr (.inr (.inr h1)))
    simp only [hx, hnl, hnr, ↓reduceIte, Nat.add_zero]

private theorem alternations_le_length (bs : List Bool) : alternations bs ≤ bs.length := by
  fun_induction alternations bs with
  | case1 | case2 => simp
  | case3 _ _ _ ih =>
    simp only [List.length_cons] at ih ⊢
    split_ifs <;> omega

private theorem length_regionSides_eq (P : BinaryTree α) (y : α) (xs : List α) :
    (regionSides P y xs).length =
      (xs.map fun x => if x ∈ elements (subtreeAt y P) then 1 else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hmem : x ∈ elements (subtreeAt y P) ↔ x ∈ leftRegion P y ∨ x ∈ rightRegion P y := by
      rw [← leftRegion_union_rightRegion P y, Finset.mem_union]
    simp only [regionSides, List.map_cons, List.sum_cons]
    by_cases hxL : x ∈ leftRegion P y
    · simp only [hxL, hmem.mpr (.inl hxL), ↓reduceIte, List.length_cons, ih]
      omega
    · by_cases hxR : x ∈ rightRegion P y
      · simp only [hxL, hxR, hmem.mpr (.inr hxR), ↓reduceIte, List.length_cons, ih]
        omega
      · have hnot : x ∉ elements (subtreeAt y P) := fun h =>
          (hmem.mp h).elim hxL hxR
        simp only [hxL, hxR, hnot, ↓reduceIte, Nat.zero_add, ih]

private theorem wilberFirst_le_visitsIn {P : BinaryTree α} (hP : Ordered P) (xs : List α) :
    wilberFirst P xs ≤ (xs.map (visitsIn P)).sum := by
  induction P with
  | nil => simp [wilberFirst, elements]
  | node v l r ihl ihr =>
    rw [wilberFirst_node hP]
    have hsum : (xs.map (visitsIn (.node v l r))).sum =
        (xs.map fun x => if x ∈ elements (.node v l r) then 1 else 0).sum +
        (xs.map (visitsIn l)).sum + (xs.map (visitsIn r)).sum := by
      rw [show xs.map (visitsIn (.node v l r)) =
          xs.map fun x => ((if x ∈ elements (.node v l r) then 1 else 0) + visitsIn l x) +
            visitsIn r x from List.map_congr_left fun x _ => visitsIn_node hP x,
        List.sum_map_add, List.sum_map_add]
    have hroot : interleave (.node v l r) v xs ≤
        (xs.map fun x => if x ∈ elements (.node v l r) then 1 else 0).sum := by
      calc interleave (.node v l r) v xs
          ≤ (regionSides (.node v l r) v xs).length := alternations_le_length _
        _ = (xs.map fun x => if x ∈ elements (.node v l r) then 1 else 0).sum := by
            simpa only [subtreeAt_node_self] using length_regionSides_eq (.node v l r) v xs
    have hl := ihl hP.1
    have hr := ihr hP.2.1
    omega

/-- **Static-BST upper bound on Wilber's first lower bound:** for every ordered reference BST `P`
and access sequence `xs`, `wilberFirst P xs ≤ staticBSTCost P xs`. -/
theorem wilberFirst_le_staticBSTCost {P : BinaryTree α} (hP : Ordered P) (xs : List α) :
    wilberFirst P xs ≤ staticBSTCost P xs :=
  (wilberFirst_le_visitsIn hP xs).trans
    (List.sum_le_sum fun x _ => visitsIn_le_searchVisits P x)

end StaticBound

/-! ### Full `2^k` Bit-Reversal Sequence and Dyadic Reference BST -/

/-- Bit-reversal permutation `[Radix.bitRev k 0, …, Radix.bitRev k (2 ^ k - 1)]`. -/
@[expose] def bitRevSeq (k : ℕ) : List ℕ :=
  (List.range (2 ^ k)).map (Radix.bitRev k)

/-- Canonical dyadic reference BST on `[lo, lo + 2 ^ k)` attaining both the bit-reversal interleave
bound and `optStaticBSTCost` on uniform permutations. -/
@[expose] def dyadicRefBST (lo : ℕ) : ℕ → BinaryTree ℕ
  | 0 => .node lo .nil .nil
  | k + 1 =>
    let mid := lo + 2 ^ k
    .node mid (dyadicRefBST lo k) (completeBST mid k)

section BitRevProof

private theorem ordered_and_elements_dyadicRefBST (k lo : ℕ) :
    Ordered (dyadicRefBST lo k) ∧
    elements (dyadicRefBST lo k) = Finset.Ico lo (lo + 2 ^ k) := by
  induction k generalizing lo with
  | zero =>
    refine ⟨by simp [dyadicRefBST, Ordered, elements], ?_⟩
    ext x
    simp only [dyadicRefBST, mem_elements_node, Finset.mem_Ico, pow_zero]
    simp only [elements, Finset.notMem_empty, or_false]
    omega
  | succ k ih =>
    obtain ⟨hL, hLelem⟩ := ih lo
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    refine ⟨⟨hL, ordered_completeBST (lo + 2 ^ k) k, ?_, ?_⟩, ?_⟩
    · intro x hx
      rw [hLelem, Finset.mem_Ico] at hx
      exact hx.2
    · intro x hx
      exact ((mem_elements_completeBST (lo + 2 ^ k) k x).mp hx).1
    · ext x
      simp only [dyadicRefBST, mem_elements_node, hLelem, Finset.mem_Ico, mem_elements_completeBST,
        pow_succ]
      omega

private theorem bitRev_zero_right (k : ℕ) : Radix.bitRev k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Radix.bitRev_succ, Nat.zero_mod, Nat.zero_mul, Nat.zero_div, ih]

private theorem bitRevSeq_mem_lt (k : ℕ) {x : ℕ} (hx : x ∈ bitRevSeq k) : x < 2 ^ k := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
  exact Radix.bitRev_lt k j

private theorem bitRevSeq_perm_range (k : ℕ) :
    (bitRevSeq k).Perm (List.range (2 ^ k)) := by
  have hnodup : (bitRevSeq k).Nodup :=
    List.Nodup.map_on
      (fun _ hx _ hy => Radix.bitRev_injOn (List.mem_range.mp hx) (List.mem_range.mp hy))
      List.nodup_range
  refine (List.perm_ext_iff_of_nodup hnodup List.nodup_range).mpr fun y => ?_
  constructor
  · intro hy
    exact List.mem_range.mpr (bitRevSeq_mem_lt k hy)
  · intro hy
    have hylt : y < 2 ^ k := List.mem_range.mp hy
    exact List.mem_map.mpr ⟨Radix.bitRev k y, List.mem_range.mpr (Radix.bitRev_lt k y),
      Radix.bitRev_involutive hylt⟩

private theorem map_zipInterleave {α β : Type*} (f : α → β) (xs ys : List α) :
    (zipInterleave xs ys).map f = zipInterleave (xs.map f) (ys.map f) := by
  fun_induction zipInterleave xs ys <;> simp_all [zipInterleave]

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
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, List.range_succ, List.range_succ,
        List.append_assoc]
      rfl
    rw [hr, List.map_append, ih, List.range_succ, List.map_append, List.map_append,
      List.map_singleton, List.map_singleton, List.map_cons, List.map_singleton]
    exact (zipInterleave_append_singleton (f (2 * n)) (f (2 * n + 1)) (by simp)).symm

private theorem bitRevSeq_succ (k : ℕ) :
    bitRevSeq (k + 1) = zipInterleave (bitRevSeq k) ((bitRevSeq k).map (· + 2 ^ k)) := by
  rw [bitRevSeq, pow_succ' 2 k, map_range_two_mul]
  congr 1
  · refine List.map_congr_left fun j _ => ?_
    simp only [Radix.bitRev_succ, Nat.mul_mod_right, Nat.zero_mul, Nat.zero_add,
      Nat.mul_div_cancel_left j (by decide : 0 < 2)]
  · rw [bitRevSeq, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, Radix.bitRev_succ,
      show (2 * j + 1) % 2 = 1 by omega, show (2 * j + 1) / 2 = j by omega, Nat.one_mul]
    exact Nat.add_comm _ _

private theorem bitRevSeq_head (k : ℕ) :
    ∃ tail : List ℕ, bitRevSeq k = 0 :: tail ∧ tail.length = 2 ^ k - 1 ∧
      ∀ x ∈ tail, 0 < x ∧ x < 2 ^ k := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_two_pow : 1 ≤ 2 ^ k)
  refine ⟨((List.range m).map (· + 1)).map (Radix.bitRev k), ?_, ?_, ?_⟩
  · rw [bitRevSeq, hm, List.range_succ_eq_map, List.map_cons, bitRev_zero_right]
  · simp only [List.length_map, List.length_range]
    omega
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    have hjlt : j + 1 < 2 ^ k := by
      have := List.mem_range.mp hj
      omega
    refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, Radix.bitRev_lt k (j + 1)⟩
    have := Radix.bitRev_injOn hjlt (Nat.two_pow_pos k) (h0.trans (bitRev_zero_right k).symm)
    omega

private theorem wilberFirst_zipInterleave_of_notMem_right {α : Type*} [LinearOrder α]
    {P : BinaryTree α} {l₁ l₂ : List α} (hl₂ : ∀ y ∈ l₂, y ∉ elements P) :
    wilberFirst P (zipInterleave l₁ l₂) = wilberFirst P l₁ :=
  Finset.sum_congr rfl fun z _ => by
    simp only [interleave, regionSides_zipInterleave_of_notMem_right z hl₂]

private theorem wilberFirst_zipInterleave_of_notMem_left {α : Type*} [LinearOrder α]
    {P : BinaryTree α} {l₁ l₂ : List α} (hl₁ : ∀ x ∈ l₁, x ∉ elements P) :
    wilberFirst P (zipInterleave l₁ l₂) = wilberFirst P l₂ :=
  Finset.sum_congr rfl fun z _ => by
    simp only [interleave, regionSides_zipInterleave_of_notMem_left z hl₁]

private theorem alternations_true_cons_altBool (n : ℕ) :
    alternations (true :: (List.replicate n [false, true]).flatten) = 2 * n := by
  cases n with
  | zero => rfl
  | succ n =>
    have h := alternations_altBool (n + 1)
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append] at h ⊢
    rw [alternations_cons_cons, h]
    simp only [ne_eq, Bool.true_eq_false, not_false_eq_true, ↓reduceIte]
    omega

private theorem mul_two_pow_succ (n : ℕ) :
    (n + 1) * 2 ^ (n + 1) = 2 * (n * 2 ^ n) + 2 ^ (n + 1) := by
  rw [Nat.succ_mul, pow_succ' 2 n, Nat.mul_left_comm]

private theorem two_mul_pow_le_mul_pow_add_two (n : ℕ) : 2 * 2 ^ n ≤ n * 2 ^ n + 2 := by
  rcases n with _ | _ | n
  · decide
  · decide
  · exact (Nat.mul_le_mul_right _ (by omega)).trans (Nat.le_add_right _ 2)

private theorem wilberFirst_completeBST_bitRevSeq (h lo : ℕ) :
    wilberFirst (completeBST lo h) ((bitRevSeq h).map (· + lo)) =
      h * 2 ^ h + 2 - 2 * 2 ^ h := by
  induction h generalizing lo with
  | zero => simp [completeBST, wilberFirst, elements]
  | succ h ih =>
    have hord : Ordered (completeBST lo (h + 1)) := ordered_completeBST lo (h + 1)
    rw [completeBST] at hord ⊢
    set P : BinaryTree ℕ := .node (lo + 2 ^ h) (completeBST lo h) (completeBST (lo + 2 ^ h) h)
    have hseq : (bitRevSeq (h + 1)).map (· + lo) =
        zipInterleave ((bitRevSeq h).map (· + lo)) ((bitRevSeq h).map (· + (lo + 2 ^ h))) := by
      rw [bitRevSeq_succ, map_zipInterleave, List.map_map]
      exact congrArg _ (List.map_congr_left fun x _ => by
        change x + 2 ^ h + lo = x + (lo + 2 ^ h)
        omega)
    have hpow : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    have hL : ∀ y, y ∈ leftRegion P (lo + 2 ^ h) ↔ lo < y ∧ y < lo + 2 ^ h := fun y => by
      simp only [P, leftRegion, subtreeAt_node_self, mem_elements_completeBST]
    have hR : ∀ y, y ∈ rightRegion P (lo + 2 ^ h) ↔
        y = lo + 2 ^ h ∨ (lo + 2 ^ h < y ∧ y < lo + 2 ^ h + 2 ^ h) := fun y => by
      simp only [P, rightRegion, subtreeAt_node_self, Finset.mem_insert, mem_elements_completeBST]
    have hroot : interleave P (lo + 2 ^ h)
        (zipInterleave ((bitRevSeq h).map (· + lo)) ((bitRevSeq h).map (· + (lo + 2 ^ h)))) =
        2 * (2 ^ h - 1) := by
      obtain ⟨tail, hhead, htlen, htail⟩ := bitRevSeq_head h
      rw [interleave, hhead]
      simp only [List.map_cons, Nat.zero_add, zipInterleave, regionSides, hL, hR,
        show ¬ (lo < lo ∧ lo < lo + 2 ^ h) by omega,
        show ¬ (lo = lo + 2 ^ h ∨ lo + 2 ^ h < lo ∧ lo < lo + 2 ^ h + 2 ^ h) by omega,
        show ¬ (lo < lo + 2 ^ h ∧ lo + 2 ^ h < lo + 2 ^ h) by omega,
        true_or, ↓reduceIte]
      rw [regionSides_zipInterleave hord (by simp)
        (fun y hy => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          exact (hL _).mpr (by have := htail x hx; omega))
        (fun y hy => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          exact (hR _).mpr (.inr (by have := htail x hx; omega))),
        List.length_map, htlen, alternations_true_cons_altBool]
    rw [wilberFirst_node hord, hseq, hroot,
      wilberFirst_zipInterleave_of_notMem_right (fun y hy => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
        rw [mem_elements_completeBST]
        omega),
      wilberFirst_zipInterleave_of_notMem_left (fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        have := bitRevSeq_mem_lt h hx
        rw [mem_elements_completeBST]
        omega),
      ih lo, ih (lo + 2 ^ h)]
    have h2 := pow_succ' 2 h
    have hge := two_mul_pow_le_mul_pow_add_two h
    have hmul := mul_two_pow_succ h
    omega

private theorem wilberFirst_dyadicRefBST (k : ℕ) :
    wilberFirst (dyadicRefBST 0 k) (bitRevSeq k) = k * 2 ^ k + k + 2 - 2 * 2 ^ k := by
  induction k with
  | zero =>
    simp [dyadicRefBST, bitRevSeq, wilberFirst, elements, interleave, regionSides,
      leftRegion, rightRegion, subtreeAt]
  | succ k ih =>
    have hord : Ordered (dyadicRefBST 0 (k + 1)) := (ordered_and_elements_dyadicRefBST (k + 1) 0).1
    have hLelem : elements (dyadicRefBST 0 k) = Finset.Ico 0 (2 ^ k) := by
      simpa only [Nat.zero_add] using (ordered_and_elements_dyadicRefBST k 0).2
    simp only [dyadicRefBST, Nat.zero_add] at hord ⊢
    rw [wilberFirst_node hord, bitRevSeq_succ]
    have hleft : wilberFirst (dyadicRefBST 0 k)
        (zipInterleave (bitRevSeq k) ((bitRevSeq k).map (· + 2 ^ k))) =
        wilberFirst (dyadicRefBST 0 k) (bitRevSeq k) :=
      wilberFirst_zipInterleave_of_notMem_right fun y hy => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
        rw [hLelem, Finset.mem_Ico]
        omega
    have hright : wilberFirst (completeBST (2 ^ k) k)
        (zipInterleave (bitRevSeq k) ((bitRevSeq k).map (· + 2 ^ k))) =
        wilberFirst (completeBST (2 ^ k) k) ((bitRevSeq k).map (· + 2 ^ k)) :=
      wilberFirst_zipInterleave_of_notMem_left fun y hy => by
        have := bitRevSeq_mem_lt k hy
        rw [mem_elements_completeBST]
        omega
    have hroot :
        interleave (.node (2 ^ k) (dyadicRefBST 0 k) (completeBST (2 ^ k) k)) (2 ^ k)
          (zipInterleave (bitRevSeq k) ((bitRevSeq k).map (· + 2 ^ k))) =
        2 * 2 ^ k - 1 := by
      rw [interleave, regionSides_zipInterleave hord (by simp)
        (fun x hx => by
          simp only [leftRegion, subtreeAt_node_self, hLelem, Finset.mem_Ico]
          exact ⟨Nat.zero_le _, bitRevSeq_mem_lt k hx⟩)
        (fun y hy => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          have := bitRevSeq_mem_lt k hx
          simp only [rightRegion, subtreeAt_node_self, Finset.mem_insert, mem_elements_completeBST]
          omega)]
      simp only [bitRevSeq, List.length_map, List.length_range, alternations_altBool]
    rw [hroot, hleft, hright, ih, wilberFirst_completeBST_bitRevSeq k (2 ^ k)]
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 := pow_succ' 2 k
    have hge := two_mul_pow_le_mul_pow_add_two k
    have hmul := mul_two_pow_succ k
    omega

/-! ### Exact Optimal Static-BST Cost on `Finset.range (2 ^ k)` -/

private def totalVisitsTree {α : Type*} : BinaryTree α → ℕ
  | .nil => 0
  | .node _ l r => (l.numNodes + r.numNodes + 1) + totalVisitsTree l + totalVisitsTree r

private theorem numNodes_le_totalVisitsTree {α : Type*} (t : BinaryTree α) :
    t.numNodes ≤ totalVisitsTree t := by
  cases t with
  | nil => exact le_rfl
  | node _ _ _ =>
    simp only [BinaryTree.numNodes, totalVisitsTree]
    omega

private theorem totalVisitsTree_lower_bound {α : Type*} (k : ℕ) (t : BinaryTree α) :
    (k + 1) * t.numNodes + (k + 2) ≤ totalVisitsTree t + 2 ^ (k + 1) := by
  induction k generalizing t with
  | zero =>
    have h := numNodes_le_totalVisitsTree t
    omega
  | succ k ih =>
    cases t with
    | nil =>
      simp only [BinaryTree.numNodes, Nat.mul_zero, Nat.zero_add, totalVisitsTree]
      exact Nat.lt_two_pow_self
    | node _ l r =>
      have hl := ih l
      have hr := ih r
      have h2 := pow_succ' 2 (k + 1)
      simp only [BinaryTree.numNodes, totalVisitsTree]
      linarith

private theorem sum_searchVisits_eq_totalVisitsTree {α : Type*} [LinearOrder α]
    {t : BinaryTree α} (ht : Ordered t) :
    (∑ x ∈ elements t, searchVisits x t) = totalVisitsTree t := by
  induction t with
  | nil => simp only [elements, Finset.sum_empty, totalVisitsTree]
  | node a l r ihl ihr =>
    simp only [elements, totalVisitsTree, Finset.sum_insert ht.notMem_elements_union,
      Finset.sum_union ht.disjoint_elements]
    have ha : searchVisits a (.node a l r) = 1 := by
      simp only [searchVisits, lt_irrefl, ↓reduceIte]
    have hLsum : (∑ x ∈ elements l, searchVisits x (.node a l r)) =
        (elements l).card + ∑ x ∈ elements l, searchVisits x l := by
      have h1 : ∀ x ∈ elements l, searchVisits x (.node a l r) = 1 + searchVisits x l :=
        fun x hx => by simp only [searchVisits, ht.2.2.1 x hx, ↓reduceIte]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
        Finset.sum_const_nat fun _ _ => rfl, Nat.mul_one]
    have hRsum : (∑ x ∈ elements r, searchVisits x (.node a l r)) =
        (elements r).card + ∑ x ∈ elements r, searchVisits x r := by
      have h1 : ∀ x ∈ elements r, searchVisits x (.node a l r) = 1 + searchVisits x r :=
        fun x hx => by
          have hax := ht.2.2.2 x hx
          simp only [searchVisits, not_lt_of_gt hax, hax, ↓reduceIte]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
        Finset.sum_const_nat fun _ _ => rfl, Nat.mul_one]
    rw [ha, hLsum, hRsum, ihl ht.1, ihr ht.2.1,
      SearchTree.card_elements ht.1, SearchTree.card_elements ht.2.1]
    omega

private theorem staticBSTCost_range_eq_totalVisitsTree {t : BinaryTree ℕ} {n : ℕ}
    (ht : Ordered t) (he : elements t = Finset.range n) :
    staticBSTCost t (List.range n) = totalVisitsTree t := by
  rw [staticBSTCost, ← sum_searchVisits_eq_totalVisitsTree ht, he, ← List.toFinset_range n,
    List.sum_toFinset _ List.nodup_range]

private theorem optStaticBSTCost_perm {α : Type*} [LinearOrder α] (s : Finset α)
    {xs ys : List α} (hp : xs.Perm ys) :
    optStaticBSTCost s xs = optStaticBSTCost s ys := by
  have hcost : ∀ t : BinaryTree α, staticBSTCost t xs = staticBSTCost t ys :=
    fun t => (hp.map fun x => searchVisits x t).sum_eq
  simp only [optStaticBSTCost, hcost]

private theorem numNodes_completeBST (lo h : ℕ) : (completeBST lo h).numNodes = 2 ^ h - 1 :=
  (SearchTree.card_elements (ordered_completeBST lo h)).symm.trans (card_elements_completeBST lo h)

private theorem numNodes_dyadicRefBST (lo k : ℕ) : (dyadicRefBST lo k).numNodes = 2 ^ k := by
  obtain ⟨hord, hel⟩ := ordered_and_elements_dyadicRefBST k lo
  rw [← SearchTree.card_elements hord, hel, Nat.card_Ico, Nat.add_sub_cancel_left]

private theorem totalVisitsTree_completeBST (h lo : ℕ) :
    totalVisitsTree (completeBST lo h) = h * 2 ^ h + 1 - 2 ^ h := by
  induction h generalizing lo with
  | zero => rfl
  | succ h ih =>
    simp only [completeBST, totalVisitsTree, numNodes_completeBST, ih]
    have hpow : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    have hge := two_mul_pow_le_mul_pow_add_two h
    have hmul := mul_two_pow_succ h
    have h2 := pow_succ' 2 h
    omega

private theorem totalVisitsTree_dyadicRefBST (k lo : ℕ) :
    totalVisitsTree (dyadicRefBST lo k) = k * 2 ^ k + k + 2 - 2 ^ k := by
  induction k generalizing lo with
  | zero => rfl
  | succ k ih =>
    simp only [dyadicRefBST, totalVisitsTree, numNodes_dyadicRefBST, numNodes_completeBST,
      ih, totalVisitsTree_completeBST]
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hge := two_mul_pow_le_mul_pow_add_two k
    have hmul := mul_two_pow_succ k
    have h2 := pow_succ' 2 k
    omega

private theorem optStaticBSTCost_range (k : ℕ) :
    optStaticBSTCost (Finset.range (2 ^ k)) (List.range (2 ^ k)) =
      k * 2 ^ k + k + 2 - 2 ^ k := by
  let S : Set ℕ := {c : ℕ | ∃ tStar : BinaryTree ℕ, Ordered tStar ∧
    elements tStar = Finset.range (2 ^ k) ∧ staticBSTCost tStar (List.range (2 ^ k)) = c}
  obtain ⟨hord, hel0⟩ := ordered_and_elements_dyadicRefBST k 0
  have hel : elements (dyadicRefBST 0 k) = Finset.range (2 ^ k) := by
    rwa [Nat.zero_add, Nat.Ico_zero_eq_range] at hel0
  have hmem : k * 2 ^ k + k + 2 - 2 ^ k ∈ S :=
    ⟨dyadicRefBST 0 k, hord, hel,
      (staticBSTCost_range_eq_totalVisitsTree hord hel).trans (totalVisitsTree_dyadicRefBST k 0)⟩
  have hle : ∀ c ∈ S, k * 2 ^ k + k + 2 - 2 ^ k ≤ c := by
    rintro c ⟨tStar, hord', hel', rfl⟩
    rw [staticBSTCost_range_eq_totalVisitsTree hord' hel']
    have hnodes : tStar.numNodes = 2 ^ k := by
      rw [← SearchTree.card_elements hord', hel', Finset.card_range]
    have hlb := totalVisitsTree_lower_bound k tStar
    rw [hnodes] at hlb
    have h2 := pow_succ' 2 k
    have hmul : (k + 1) * 2 ^ k = k * 2 ^ k + 2 ^ k := Nat.succ_mul k (2 ^ k)
    omega
  exact le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ hle)

/-! ### Sequential `2n - 1` Comb Witness in `TouchedExecution` -/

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
    refine ⟨⟨ih.1, trivial, fun x hx => Finset.mem_range.mp (ih.2 ▸ hx),
      fun _ hx => by simp [elements] at hx⟩, ?_⟩
    ext x
    simp only [leftSpine, mem_elements_node, ih.2, Finset.mem_range]
    simp only [elements, Finset.notMem_empty, or_false]
    omega

private theorem ordered_and_elements_rightSpine (m a : ℕ) :
    Ordered (rightSpine a m) ∧ elements (rightSpine a m) = Finset.Ico a (a + m) := by
  induction m generalizing a with
  | zero =>
    exact ⟨trivial, by simp [rightSpine, elements]⟩
  | succ m ih =>
    obtain ⟨hR, hRelem⟩ := ih (a + 1)
    refine ⟨⟨trivial, hR, fun _ hx => by simp [elements] at hx, fun x hx => by
      rw [hRelem, Finset.mem_Ico] at hx; omega⟩, ?_⟩
    ext x
    simp only [rightSpine, mem_elements_node, hRelem, Finset.mem_Ico]
    simp only [elements, Finset.notMem_empty, false_or]
    omega

private theorem ordered_and_elements_combState (i m : ℕ) :
    Ordered (combState i m) ∧ elements (combState i m) = Finset.range (i + 1 + m) := by
  obtain ⟨hL, hLelem⟩ := ordered_and_elements_leftSpine i
  obtain ⟨hR, hRelem⟩ := ordered_and_elements_rightSpine m (i + 1)
  refine ⟨⟨hL, hR, fun x hx => Finset.mem_range.mp (hLelem ▸ hx), fun x hx => by
    rw [hRelem, Finset.mem_Ico] at hx; omega⟩, ?_⟩
  ext x
  simp only [combState, mem_elements_node, hLelem, hRelem, Finset.mem_range, Finset.mem_Ico]
  omega

private def combAccessZero (m : ℕ) : BSTAccess (combState 0 m) 0 (combState 0 m) where
  rootFocus := ⟨0, .nil, rightSpine 1 m, []⟩
  steps := []
  finalFocus := ⟨0, .nil, rightSpine 1 m, []⟩
  touched := {0}
  hstart := rfl
  hrun := rfl
  hfinal := rfl
  haccess := Finset.mem_singleton_self 0

private def combAccessSucc (i m : ℕ) :
    BSTAccess (combState i (m + 1)) (i + 1) (combState (i + 1) m) where
  rootFocus := ⟨i, leftSpine i, .node (i + 1) .nil (rightSpine (i + 2) m), []⟩
  steps := [.moveRight, .rotateUp]
  finalFocus := ⟨i + 1, .node i (leftSpine i) .nil, rightSpine (i + 2) m, []⟩
  touched := {i + 1, i}
  hstart := rfl
  hrun := by simp only [runSteps, Focus.applyStep?, Finset.insert_idem]
  hfinal := rfl
  haccess := Finset.mem_insert_self _ _

private theorem comb_exec_suffix (m i : ℕ) :
    ∃ e : TouchedExecution (combState i m) ((List.range m).map (· + (i + 1))),
      e.cost = 2 * m := by
  induction m generalizing i with
  | zero => exact ⟨.nil _, rfl⟩
  | succ m ih =>
    obtain ⟨tail, hcost⟩ := ih (i + 1)
    have hlist : (List.range (m + 1)).map (· + (i + 1)) =
        (i + 1) :: (List.range m).map (· + (i + 2)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.zero_add]
      congr 1
      exact List.map_congr_left fun j _ => by simp only [Function.comp_apply]; omega
    rw [hlist]
    let step := (combAccessSucc i m).toTouchedStep (ordered_and_elements_combState i (m + 1)).1
    refine ⟨.cons step tail, ?_⟩
    have hcard : step.touched.card = 2 := Finset.card_pair (by omega : i + 1 ≠ i)
    simp only [TouchedExecution.cost, hcard, hcost]
    omega

end BitRevProof

/-- **Exact Bit-Reversal Interleave and Optimal-Static-BST Identities** on `2 ^ k` keys. -/
theorem bitRevSeq_exact_interleave_and_optStatic (k : ℕ) :
    Ordered (dyadicRefBST 0 k) ∧
    elements (dyadicRefBST 0 k) = Finset.range (2 ^ k) ∧
    wilberFirst (dyadicRefBST 0 k) (bitRevSeq k) = k * 2 ^ k + k + 2 - 2 * 2 ^ k ∧
    optStaticBSTCost (Finset.range (2 ^ k)) (bitRevSeq k) = k * 2 ^ k + k + 2 - 2 ^ k ∧
    optStaticBSTCost (Finset.range (2 ^ k)) (List.range (2 ^ k)) = k * 2 ^ k + k + 2 - 2 ^ k := by
  obtain ⟨hord, hel0⟩ := ordered_and_elements_dyadicRefBST k 0
  have hel : elements (dyadicRefBST 0 k) = Finset.range (2 ^ k) := by
    rwa [Nat.zero_add, Nat.Ico_zero_eq_range] at hel0
  have hoptRange := optStaticBSTCost_range k
  have hoptBitRev : optStaticBSTCost (Finset.range (2 ^ k)) (bitRevSeq k) =
      k * 2 ^ k + k + 2 - 2 ^ k := by
    rw [optStaticBSTCost_perm (Finset.range (2 ^ k)) (bitRevSeq_perm_range k), hoptRange]
  exact ⟨hord, hel, wilberFirst_dyadicRefBST k, hoptBitRev, hoptRange⟩

/-- **Offline Dynamic-BST `Ω(n log₂ n)` Bit-Reversal Lower Bound vs. `2 n - 1` Sequential Cost:**
for `k ≥ 3`, `bitRevSeq k` forces at least `(k - 2) * 2 ^ (k - 1) + 2` touched nodes on every
`TouchedExecution` starting from any ordered BST on `Finset.range (2 ^ k)`, whereas its monotone
permutation `List.range (2 ^ k)` admits a `TouchedExecution` from an ordered BST of exact cost
`2 * 2 ^ k - 1`. -/
theorem dynBST_bitRev_lower_bound_and_range_linear {k : ℕ} (hk : 3 ≤ k) :
    (∀ (t₀ : BinaryTree ℕ) (e : TouchedExecution t₀ (bitRevSeq k)),
      Ordered t₀ → elements t₀ = Finset.range (2 ^ k) →
      (k - 2) * 2 ^ (k - 1) + 2 ≤ e.cost) ∧
    (∃ (t₀ : BinaryTree ℕ) (e : TouchedExecution t₀ (List.range (2 ^ k))),
      Ordered t₀ ∧ elements t₀ = Finset.range (2 ^ k) ∧
      e.cost = 2 * 2 ^ k - 1) := by
  constructor
  · intro t₀ e ht₀ heq
    obtain ⟨hP, hPel, hwf, -, -⟩ := bitRevSeq_exact_interleave_and_optStatic k
    have hlb := wilberFirst_le_two_mul_cost hP ht₀ (heq.trans hPel.symm) e
    rw [hwf] at hlb
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [show k = (k - 1) + 1 by omega, pow_succ' 2 (k - 1), Nat.add_sub_cancel]
    have hmul : (k - 2) * 2 ^ k + 2 * 2 ^ k = k * 2 ^ k := by
      rw [← Nat.add_mul, show k - 2 + 2 = k by omega]
    have hmul2 : 2 * ((k - 2) * 2 ^ (k - 1)) = (k - 2) * 2 ^ k := by
      rw [Nat.mul_left_comm, ← hpow]
    omega
  · have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    let m := 2 ^ k - 1
    have hm : 2 ^ k = m + 1 := by omega
    obtain ⟨hord₀, hel₀⟩ := ordered_and_elements_combState 0 m
    obtain ⟨tail, hcost⟩ := comb_exec_suffix m 0
    have hlist : List.range (2 ^ k) = 0 :: (List.range m).map (· + 1) := by
      rw [hm, List.range_succ_eq_map]
    refine ⟨combState 0 m, ?_⟩
    rw [hlist]
    refine ⟨.cons ((combAccessZero m).toTouchedStep hord₀) tail,
      hord₀, hel₀.trans (congrArg Finset.range (by omega)), ?_⟩
    simp only [TouchedExecution.cost, BSTAccess.toTouchedStep, combAccessZero,
      Finset.card_singleton, hcost]
    omega

end Cslib.DataStructure.SplayTree
