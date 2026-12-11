/-
Copyright (c) 2026 Luka Uljaj, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luka Uljaj, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Parallel routing of literal occurrences

The insertion schedule is adapted from Luka Uljaj's
[`PlesnikRouting.lean`](https://github.com/luljaj/rolling-die-np/blob/e66bec0db4b21567cfb6b5411a1b718ccc0cec54/DiceReduction/PlesnikRouting.lean).
The swaps moving target item `r` into place receive time `2*r + w - k`, where `w` is
the width and `k` is the lower lane of the swap. Reordering by time only commutes disjoint swaps.
This gives `2*w+1` columns, each consisting of disjoint crossings.

## Main results

* `Cslib.Complexity.Plesnik.Layout.route_layers` proves that the layers realize a permutation.
* `Cslib.Complexity.Plesnik.Layout.layer_valid` checks the range and disjointness of each layer.
-/

public section

namespace Cslib.Complexity.Plesnik.Layout

variable {A : Type*}

private def swapAt : Nat → List A → List A
  | 0, a :: b :: tail => b :: a :: tail
  | k + 1, a :: tail => a :: swapAt k tail
  | _, xs => xs

/-- Execute the adjacent swaps listed by their lower lane, in order. -/
def route (word : List Nat) (xs : List A) : List A :=
  word.foldl (fun row k => swapAt k row) xs

private theorem swap_perm (k : Nat) (xs : List A) : (swapAt k xs).Perm xs := by
  induction k generalizing xs with
  | zero =>
    match xs with
    | [] | [_] => exact List.Perm.refl _
    | a :: b :: xs => exact List.Perm.swap a b xs
  | succ k ih =>
    cases xs with
    | nil => exact List.Perm.nil
    | cons a xs => exact (ih xs).cons a

/-- Executing adjacent swaps preserves the multiset of lanes. -/
theorem route_perm (word : List Nat) (xs : List A) : (route word xs).Perm xs := by
  induction word generalizing xs with
  | nil => exact List.Perm.refl _
  | cons k word ih => exact (ih _).trans (swap_perm k xs)

/-- Consecutive schedules execute in sequence. -/
theorem route_append (a b : List Nat) (xs : List A) :
    route (a ++ b) xs = route b (route a xs) := by
  simp [route]

private theorem route_keep (word : List Nat) (x : A) (xs : List A) :
    route (word.map (· + 1)) (x :: xs) = x :: route word xs := by
  induction word generalizing xs with
  | nil => rfl
  | cons k word ih => exact ih _

/-- Move the item at position k to the front. -/
private def bubble : Nat → List Nat
  | 0 => []
  | k + 1 => (bubble k).map (· + 1) ++ [0]

private theorem bubble_route (before : List A) (a : A) (after : List A) :
    route (bubble before.length) (before ++ a :: after) = a :: (before ++ after) := by
  induction before with
  | nil => rfl
  | cons b before ih =>
    simp only [List.length_cons, bubble, List.cons_append, route_append, route_keep, ih]
    rfl

private theorem bubble_in {i k : Nat} (h : i ∈ bubble k) : i < k := by
  induction k generalizing i with
  | zero => contradiction
  | succ k ih =>
    rcases List.mem_append.mp h with rest | last
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp rest
      exact Nat.succ_lt_succ (ih hj)
    · have hi : i = 0 := List.mem_singleton.mp last
      omega

private def reorder [DecidableEq A] : List A → List A → List Nat
  | _, [] => []
  | xs, target :: rest => bubble (xs.idxOf target) ++ (reorder (xs.erase target) rest).map (· + 1)

private theorem locate [DecidableEq A] (xs : List A) (a : A) (ha : a ∈ xs) :
    ∃ before after, xs = before ++ a :: after ∧
      xs.erase a = before ++ after ∧ xs.idxOf a = before.length := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases h : x = a
    · subst x
      exact ⟨[], xs, rfl, by simp, by simp⟩
    · obtain ⟨before, after, hxs, herase, hidx⟩ :=
        ih ((List.mem_cons.mp ha).resolve_left (Ne.symm h))
      refine ⟨x :: before, after, congrArg (x :: ·) hxs, ?_, ?_⟩
      · simp [beq_eq_false_iff_ne.mpr h, herase]
      · simp [List.idxOf_cons, beq_eq_false_iff_ne.mpr h, hidx]

private theorem reorder_correct [DecidableEq A] (xs ys : List A) (h : xs.Perm ys) :
    route (reorder xs ys) xs = ys ∧ ∀ i ∈ reorder xs ys, i + 1 < xs.length := by
  induction ys generalizing xs with
  | nil => exact ⟨by simpa [reorder, route] using h, by simp [reorder]⟩
  | cons y ys ih =>
    have hy := h.mem_iff.mpr (List.mem_cons_self (a := y) (l := ys))
    obtain ⟨before, after, hxs, herase, hidx⟩ := locate xs y hy
    have htail : (xs.erase y).Perm ys := ((List.perm_cons_erase hy).symm.trans h).cons_inv
    obtain ⟨hr, hfit⟩ := ih _ htail
    have hlen : xs.length = (xs.erase y).length + 1 := by
      have hp := h.length_eq
      have ht := htail.length_eq
      simp only [List.length_cons] at hp
      omega
    have hfirst : route (bubble (xs.idxOf y)) xs = y :: xs.erase y := by
      rw [hidx, herase, hxs]
      exact bubble_route ..
    refine ⟨by simp [reorder, route_append, hfirst, route_keep, hr], ?_⟩
    intro i hi
    rcases List.mem_append.mp hi with hb | ht
    · have hidx := List.idxOf_lt_length_of_mem hy
      have hi := bubble_in hb
      omega
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
      have hi := hfit j hj
      omega

/-- An adjacent swap annotated with the target position of the item being moved left. -/
private structure Swap where
  row : Nat
  lane : Nat

private def swaps [DecidableEq A] (r : Nat) (xs : List A) : List A → List Swap
  | [] => []
  | y :: ys =>
    (bubble (xs.idxOf y)).map (fun k => ⟨r, r + k⟩) ++ swaps (r + 1) (xs.erase y) ys

private theorem swap_lanes [DecidableEq A] (r : Nat) (xs ys : List A) :
    (swaps r xs ys).map Swap.lane = (reorder xs ys).map (r + ·) := by
  induction ys generalizing xs r with
  | nil => rfl
  | cons y ys ih =>
    simp only [swaps, reorder, List.map_append, List.map_map, ih, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro k _
    omega

private theorem first_row_le [DecidableEq A] {r : Nat} {xs ys : List A} {a : Swap}
    (ha : a ∈ swaps r xs ys) : r ≤ a.row := by
  induction ys generalizing r xs with
  | nil => simp [swaps] at ha
  | cons y ys ih =>
    rcases List.mem_append.mp ha with h | h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_succ _) (ih h)

private theorem rows_le_lanes [DecidableEq A] {r : Nat} {xs ys : List A} {a : Swap}
    (ha : a ∈ swaps r xs ys) : a.row ≤ a.lane := by
  induction ys generalizing r xs with
  | nil => simp [swaps] at ha
  | cons y ys ih =>
    rcases List.mem_append.mp ha with h | h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      exact Nat.le_add_right ..
    · exact ih h

private theorem bubble_descending (n : Nat) : (bubble n).Pairwise (· > ·) := by
  induction n with
  | zero => simp [bubble]
  | succ n ih =>
    rw [bubble, List.pairwise_append, List.pairwise_map]
    refine ⟨ih.imp (fun h => Nat.succ_lt_succ h), by simp, ?_⟩
    simp only [List.mem_map, List.mem_singleton, forall_exists_index, and_imp]
    rintro _ i _ rfl _ rfl
    omega

private theorem swaps_order [DecidableEq A] (r : Nat) (xs ys : List A) :
    (swaps r xs ys).Pairwise
      (fun a b => a.row < b.row ∨ a.row = b.row ∧ b.lane < a.lane) := by
  induction ys generalizing r xs with
  | nil => simp [swaps]
  | cons y ys ih =>
    rw [swaps, List.pairwise_append, List.pairwise_map]
    refine ⟨(bubble_descending _).imp (fun h => Or.inr ⟨rfl, Nat.add_lt_add_left h _⟩),
      ih _ _, ?_⟩
    intro a ha b hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    exact Or.inl (first_row_le hb)

private def Swap.time (w : Nat) (a : Swap) : Nat := 2 * a.row + (w - a.lane)

private def separate (a b : Nat) : Prop := a + 1 < b ∨ b + 1 < a

private theorem swapAt_comm (i j : Nat) (h : separate i j) (xs : List A) :
    swapAt i (swapAt j xs) = swapAt j (swapAt i xs) := by
  induction i generalizing j xs with
  | zero =>
    have hj : 1 < j := by unfold separate at h; omega
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases xs with
      | nil => rfl
      | cons y ys => rfl
  | succ i ih =>
    cases j with
    | zero =>
      have hi : 1 < i + 1 := by unfold separate at h; omega
      cases i with
      | zero => omega
      | succ i =>
        cases xs with
        | nil => rfl
        | cons x xs =>
          cases xs with
          | nil => rfl
          | cons y ys => rfl
    | succ j =>
      cases xs with
      | nil => rfl
      | cons x xs =>
        change x :: swapAt i (swapAt j xs) = x :: swapAt j (swapAt i xs)
        rw [ih j (by unfold separate at h ⊢; omega)]

private theorem route_swapAt (ks : List Nat) (i : Nat) (h : ∀ k ∈ ks, separate i k)
    (xs : List A) : route ks (swapAt i xs) = swapAt i (route ks xs) := by
  induction ks generalizing xs with
  | nil => rfl
  | cons k ks ih =>
    change route ks (swapAt k (swapAt i xs)) = swapAt i (route ks (swapAt k xs))
    rw [← swapAt_comm i k (h k (by simp)), ih (fun j hj => h j (by simp [hj]))]

private def bucket (w t : Nat) (es : List Swap) : List Nat :=
  (es.filter fun a => a.time w == t).map Swap.lane

private theorem bucket_cons (w t : Nat) (a : Swap) (es : List Swap) :
    bucket w t (a :: es) =
      if a.time w = t then a.lane :: bucket w t es else bucket w t es := by
  by_cases h : a.time w = t <;> simp [bucket, h]

private theorem collect_cons (w : Nat) (a : Swap) (es : List Swap) (ts : List Nat)
    (hs : ts.Pairwise (· < ·)) (ht : a.time w ∈ ts)
    (hc : ∀ b ∈ es, b.time w < a.time w → separate a.lane b.lane) (xs : List A) :
    route (ts.flatMap fun t => bucket w t (a :: es)) xs =
      route (ts.flatMap fun t => bucket w t es) (swapAt a.lane xs) := by
  induction ts generalizing xs with
  | nil => simp at ht
  | cons t ts ih =>
    rw [List.flatMap_cons, List.flatMap_cons, route_append, route_append, bucket_cons w t a es]
    by_cases h : a.time w = t
    · rw [ite_eq_left h]
      have htail : (ts.flatMap fun j => bucket w j (a :: es)) =
          ts.flatMap fun j => bucket w j es := by
        apply congrArg List.flatten
        apply List.map_congr_left
        intro j hj
        have hlt := (List.pairwise_cons.mp hs).1 j hj
        rw [bucket_cons, ite_eq_right (fun ha => (Nat.ne_of_lt hlt) (h.symm.trans ha))]
      rw [htail]
      rfl
    · rw [ite_eq_right h]
      have hmem := (List.mem_cons.mp ht).resolve_left h
      have hlt := (List.pairwise_cons.mp hs).1 _ hmem
      rw [ih (List.pairwise_cons.mp hs).2 hmem, ← route_swapAt _ _ _]
      intro k hk
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hk
      obtain ⟨hb, hbt⟩ := List.mem_filter.mp hb
      exact hc b hb (by simpa only [beq_iff_eq.mp hbt] using hlt)

private theorem route_collect (w : Nat) (es : List Swap) (ts : List Nat)
    (hs : ts.Pairwise (· < ·)) (ht : ∀ a ∈ es, a.time w ∈ ts)
    (hc : es.Pairwise (fun a b => b.time w < a.time w → separate a.lane b.lane))
    (xs : List A) :
    route (ts.flatMap fun t => bucket w t es) xs = route (es.map Swap.lane) xs := by
  induction es generalizing xs with
  | nil =>
    have hnil : (ts.flatMap fun t => bucket w t []) = [] :=
      List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
    rw [hnil]
    rfl
  | cons a es ih =>
    rw [collect_cons w a es ts hs (ht a (by simp)) (List.pairwise_cons.mp hc).1,
      ih (fun b hb => ht b (by simp [hb])) (List.pairwise_cons.mp hc).2]
    rfl

private theorem compatible [DecidableEq A] {xs ys : List A} (h : xs.Perm ys) :
    (swaps 0 xs ys).Pairwise
      (fun a b => b.time xs.length ≤ a.time xs.length →
        a.lane + 1 < b.lane) := by
  have fit {a : Swap} (ha : a ∈ swaps 0 xs ys) : a.lane + 1 < xs.length := by
    have hm := List.mem_map_of_mem (f := Swap.lane) ha
    simp only [swap_lanes, Nat.zero_add, List.map_id_fun', id_eq] at hm
    exact (reorder_correct xs ys h).2 a.lane hm
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij htime
  have order := (List.pairwise_iff_getElem.mp (swaps_order 0 xs ys)) i j hi hj hij
  have ha := fit (List.getElem_mem hi)
  have hb := fit (List.getElem_mem hj)
  unfold Swap.time at htime
  rcases order with hrow | ⟨hrow, hlane⟩ <;> omega

/-- A sequence of simultaneous adjacent-swap layers. A layer lists its lower lane indices
in increasing order, and successive indices are at least two apart. -/
def layers [DecidableEq A] (xs ys : List A) : List (List Nat) :=
  (List.range (2 * xs.length + 1)).map fun t => bucket xs.length t (swaps 0 xs ys)

/-- Executing the layers from left to right realizes the specified permutation. -/
theorem route_layers [DecidableEq A] {xs ys : List A} (h : xs.Perm ys) :
    route (layers xs ys).flatten xs = ys := by
  have hc := compatible h
  change route ((List.range (2 * xs.length + 1)).flatMap fun t =>
    bucket xs.length t (swaps 0 xs ys)) xs = ys
  rw [route_collect _ _ _ List.pairwise_lt_range]
  · simpa [swap_lanes] using (reorder_correct xs ys h).1
  · intro a ha
    have hr := rows_le_lanes ha
    have hm := List.mem_map_of_mem (f := Swap.lane) ha
    simp only [swap_lanes, Nat.zero_add, List.map_id_fun', id_eq] at hm
    have hf := (reorder_correct xs ys h).2 _ hm
    rw [List.mem_range]
    unfold Swap.time
    omega
  · exact hc.imp (fun hab hlt => Or.inl (hab (Nat.le_of_lt hlt)))

/-- Every crossing in a layer is in range, and distinct crossings in that layer use
disjoint pairs of lanes. -/
theorem layer_valid [DecidableEq A] {xs ys : List A} (h : xs.Perm ys)
    {ks : List Nat} (hk : ks ∈ layers xs ys) :
    (∀ k ∈ ks, k + 1 < xs.length) ∧ ks.Pairwise (fun k l => k + 1 < l) := by
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hk
  constructor
  · intro k hk
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk
    have hm := List.mem_map_of_mem (f := Swap.lane) (List.mem_filter.mp ha).1
    simp only [swap_lanes, Nat.zero_add, List.map_id_fun', id_eq] at hm
    exact (reorder_correct xs ys h).2 _ hm
  · rw [bucket, List.pairwise_map, List.pairwise_filter]
    exact (compatible h).imp fun hab ha hb =>
      hab (by simp only [beq_iff_eq.mp ha, beq_iff_eq.mp hb, Nat.le_refl])

/-- The schedule has an odd number of columns and uses exactly $2w+1$ columns at width $w$. -/
theorem length_layers [DecidableEq A] (xs ys : List A) :
    (layers xs ys).length = 2 * xs.length + 1 := by
  simp [layers]

end Cslib.Complexity.Plesnik.Layout
