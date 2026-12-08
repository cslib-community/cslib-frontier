/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.InitialTree
public import CslibFrontier.DataStructure.SplayTree.Geometry.MarkedTrace
import CslibFrontier.DataStructure.SplayTree.Geometry.Traversal
import CslibFrontier.DataStructure.SplayTree.Split.Forest

/-!
# Linear split bound for Geometric Greedy BST

This module formalizes Geometric Greedy execution for chronological binary-search-tree splits
([DemaineHarmonIaconoKanePatrascu2009]), where each pivot `a` touches its outward height records
inside its surviving interval component (`greedySplitMarks`) and deletes `a` from future
components. Using the split-forest serialization in
`CslibFrontier.DataStructure.SplayTree.Split.Forest` and local-clock invariance across independent
components, it proves that Geometric Greedy incurs `O(n)` total touches on any split sequence
starting from any `FreshAt h 1` frontier or any `initialHeights t` (`t : BinaryTree (Fin n)`),
without requiring `SearchTree.Ordered t` or duplicate-free pivot lists.

Adapted from [Zhou2026DynamicallySuboptimal]:
https://github.com/orbitingflea/dynamically-suboptimal/blob/cec89367d5137bf8334b522171bdb377db2ac8cf/DynamicallySuboptimal/Abstract.lean
(definitions at lines 24–66 and 160–202, theorem `Abstract.greedy_split_linear` at lines 436–440;
generalized to arbitrary starting trees `t : BinaryTree (Fin n)` without `IsBST` or full key
coverage, and arbitrary pivot lists `xs : List (Fin n)` allowing repeated pivots as zero-cost
no-ops without `List.Nodup`).

## Main definitions

* `Cslib.DataStructure.SplayTree.Split.greedySplitActive`: keys in the active interval component
  of a pivot `a` given previously removed separators `cut`.
* `Cslib.DataStructure.SplayTree.Split.greedySplitMarks`: Geometric Greedy marks touched when
  splitting at `a` inside its active component.
* `Cslib.DataStructure.SplayTree.Split.greedySplitRows`, `greedySplitCost`: marked-row trace and
  total touch cost of a chronological Geometric Greedy split sequence.

## Main results

* `Cslib.DataStructure.SplayTree.Split.exists_greedy_split_from_heights_linear`: uniform `O(n)`
  bound on `greedySplitCost h xs` for any `FreshAt h 1` height state and any `xs : List (Fin n)`.
* `Cslib.DataStructure.SplayTree.Split.exists_greedy_split_linear`: uniform `O(n)` bound on
  `greedySplitCost (initialHeights t) xs` for any `t : BinaryTree (Fin n)` and `xs : List (Fin n)`.

## References

* [E. D. Demaine, D. Harmon, J. Iacono, D. M. Kane, and M. Pătrașcu, *The Geometry of Binary
  Search Trees*, SODA 2009][DemaineHarmonIaconoKanePatrascu2009].
-/

public section

namespace Cslib.DataStructure.SplayTree.Split

open Cslib.DataStructure.SearchTree (preorder Ordered)
open Cslib.DataStructure.SplayTree.Geometry
open Cslib.PermutationPattern (pattern231)

section GreedyTrace

variable {n : ℕ}

/-- Surviving key component of `a`, consisting of keys separated from `a` by no pivot in `cut`. -/
@[expose] def greedySplitActive (cut : Finset (Fin n)) (a : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun y => ∀ p ∈ cut, ¬ keyBetween a y p

/-- Keys touched by Geometric Greedy when splitting at `a` inside its surviving component. -/
@[expose] def greedySplitMarks (h : HeightState n) (cut : Finset (Fin n)) (a : Fin n) :
    Finset (Fin n) :=
  touchSet h a ∩ greedySplitActive cut a

/-- Marked-row trace produced by chronological Geometric Greedy splits starting at row `t`. -/
@[expose] def greedySplitRows (h : HeightState n) (cut : Finset (Fin n)) (t : ℕ) :
    List (Fin n) → List (MarkedRow n)
  | [] => []
  | a :: xs =>
      let m := greedySplitMarks h cut a
      ⟨a, m, ∅⟩ :: greedySplitRows (updateHeights h m t) (insert a cut) (t + 1) xs

private theorem requests_greedySplitRows (h : HeightState n) (cut : Finset (Fin n)) (t : ℕ)
    (xs : List (Fin n)) :
    (greedySplitRows h cut t xs).map MarkedRow.request = xs := by
  induction xs generalizing h cut t with
  | nil => rfl
  | cons a xs ih => simp only [greedySplitRows, List.map_cons, ih]

/-- Total number of touches across a chronological Geometric Greedy split sequence starting at
row `1`. -/
@[expose] def greedySplitCost (h : HeightState n) (xs : List (Fin n)) : ℕ :=
  ((greedySplitRows h ∅ 1 xs).map (fun r => r.marks.card)).sum

private theorem certifiedFrom {P : History n} {h : HeightState n} (cut : Finset (Fin n))
    (t : ℕ) (xs : List (Fin n)) (below : HistoryBelow P t)
    (clip : ∀ x, (colHeightBelow P x t : Height) = max (rowHeight 0) (h x)) :
    MarkedRow.Certified P t 0 (greedySplitRows h cut t xs) := by
  induction xs generalizing P h cut t with
  | nil => trivial
  | cons a xs ih =>
    let m := greedySplitMarks h cut a
    have record {x : Fin n} (hx : x ∈ m) (hn : x ≠ a) : recordVisible h a x :=
      (mem_touchSet.mp (Finset.mem_inter.mp hx).1).resolve_left hn
    refine ⟨?_, ?_, 0, by simp, ?_⟩
    · intro x hx hn y hy
      by_cases he : y = x
      · exact he ▸ le_rfl
      have le := (record hx hn).2.2 y hy he
      exact_mod_cast ((clip y).trans_le ((max_le_max_left (rowHeight 0) le.le).trans_eq
        (clip x).symm))
    · intro x hx hn hp _
      refine ⟨hn, hp, ?_⟩
      intro y hy he
      have strict := (record hx hn).2.2 y hy he
      have pos : rowHeight 0 < (colHeightBelow P x t : Height) := WithBot.coe_lt_coe.mpr hp
      have lt : max (rowHeight 0) (h y) < max (rowHeight 0) (h x) :=
        max_lt (pos.trans_eq (clip x)) (strict.trans_le (le_max_right ..))
      exact_mod_cast ((clip y).trans_lt (lt.trans_eq (clip x).symm))
    · apply ih _ _ (addRow_historyBelow_succ below)
      intro x
      rw [colHeightBelow_add_visit below]
      simp only [updateHeights]
      split_ifs with hx
      · simp only [rowHeight]
        exact (max_eq_right (WithBot.coe_le_coe.mpr (Int.natCast_nonneg t))).symm
      · exact clip x

private theorem greedySplitRows_certified (h : HeightState n) (hf : FreshAt h 1)
    (xs : List (Fin n)) :
    MarkedRow.Certified ∅ 1 0 (greedySplitRows h ∅ 1 xs) := by
  apply certifiedFrom _ _ _ (by simp [HistoryBelow])
  intro x
  have le : h x ≤ rowHeight 0 := by
    have fresh := hf x
    cases e : h x using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe d =>
      rw [e] at fresh
      have lt : d < 1 := WithBot.coe_lt_coe.mp fresh
      exact WithBot.coe_le_coe.mpr (by omega)
  simpa only [rowHeight, Int.natCast_zero, Int.cast_zero, colHeightBelow, colRowsBelow,
    Finset.filter_empty, Finset.image_empty, Finset.fold_empty, id_eq] using
    (max_eq_left le).symm

end GreedyTrace

section ForestEquivalence

variable {n : ℕ} {σ : Type*}

private def Interval (B : Finset (Fin n)) : Prop :=
  ∀ a ∈ B, ∀ y ∈ B, ∀ z, keyBetween a y z → z ∈ B

private theorem Interval.left {B : Finset (Fin n)} (h : Interval B) (p : Fin n) :
    Interval (B.filter (· < p)) := by
  intro a ha y hy z hz
  obtain ⟨ha, la⟩ := Finset.mem_filter.mp ha
  obtain ⟨hy, ly⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨h _ ha _ hy _ hz, hz.2.trans_lt (max_lt la ly)⟩

private theorem Interval.right {B : Finset (Fin n)} (h : Interval B) (p : Fin n) :
    Interval (B.filter (p < ·)) := by
  intro a ha y hy z hz
  obtain ⟨ha, la⟩ := Finset.mem_filter.mp ha
  obtain ⟨hy, ly⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨h _ ha _ hy _ hz, (lt_min la ly).trans_le hz.1⟩

private structure SameDates (B : Finset (Fin n)) (l g : HeightState n) : Prop where
  absent : ∀ x ∈ B, l x = ⊥ ↔ g x = ⊥
  order : ∀ x ∈ B, ∀ y ∈ B, l x < l y ↔ g x < g y

private theorem SameDates.restrict {B D : Finset (Fin n)} {l g : HeightState n}
    (h : SameDates B l g) (sub : D ⊆ B) : SameDates D l g :=
  ⟨fun _ hx => h.absent _ (sub hx), fun _ hx _ hy => h.order _ (sub hx) _ (sub hy)⟩

private theorem SameDates.record {B : Finset (Fin n)} {l g : HeightState n}
    (h : SameDates B l g) (closed : Interval B) {a x : Fin n} (ha : a ∈ B) (hx : x ∈ B) :
    recordVisible l a x ↔ recordVisible g a x := by
  unfold recordVisible
  refine and_congr Iff.rfl (and_congr (h.absent x hx).not ?_)
  constructor <;> intro each z hz hn
  · exact (h.order z (closed a ha x hx z hz) x hx).mp (each _ hz hn)
  · exact (h.order z (closed a ha x hx z hz) x hx).mpr (each _ hz hn)

private theorem SameDates.update {B : Finset (Fin n)} {l g : HeightState n} {u t : ℕ}
    (h : SameDates B l g) (hl : FreshAt l u) (hg : FreshAt g t) (m : Finset (Fin n)) :
    SameDates B (updateHeights l m u) (updateHeights g m t) := by
  constructor
  · intro x hx
    by_cases hm : x ∈ m
    · simp [updateHeights, hm, rowHeight]
    · simpa [updateHeights, hm] using h.absent x hx
  · intro x hx y hy
    by_cases hmx : x ∈ m <;> by_cases hmy : y ∈ m <;>
      simp [updateHeights, hmx, hmy, hl x, hg x, not_lt_of_ge (hl y).le,
        not_lt_of_ge (hg y).le, h.order x hx y hy]

private def pivots : Forest (Fin n) σ → Finset (Fin n)
  | .component _ => ∅
  | .cut p l r => insert p (pivots l ∪ pivots r)

private def candidates (B : Finset (Fin n)) (f : Forest (Fin n) σ) (a : Fin n) :
    Finset (Fin n) :=
  B ∩ greedySplitActive (pivots f) a

private theorem candidates_left {B : Finset (Fin n)} {p a : Fin n} {l r : Forest (Fin n) σ}
    (hr : ∀ z ∈ pivots r, p < z) (hap : a < p) :
    candidates B (.cut p l r) a = candidates (B.filter (· < p)) l a := by
  ext y
  simp only [candidates, pivots, greedySplitActive, Finset.mem_inter, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union]
  unfold keyBetween
  constructor
  · rintro ⟨hy, no⟩
    have ny := no p (Or.inl rfl)
    refine ⟨⟨hy, ?_⟩, fun z hz => no z (Or.inr (Or.inl hz))⟩
    grind
  · rintro ⟨⟨hy, hyp⟩, no⟩
    refine ⟨hy, ?_⟩
    rintro z (rfl | hl | hz)
    · grind
    · exact no _ hl
    · have := hr _ hz
      grind

private theorem candidates_right {B : Finset (Fin n)} {p a : Fin n} {l r : Forest (Fin n) σ}
    (hl : ∀ z ∈ pivots l, z < p) (hpa : p < a) :
    candidates B (.cut p l r) a = candidates (B.filter (p < ·)) r a := by
  ext y
  simp only [candidates, pivots, greedySplitActive, Finset.mem_inter, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union]
  unfold keyBetween
  constructor
  · rintro ⟨hy, no⟩
    have ny := no p (Or.inl rfl)
    refine ⟨⟨hy, ?_⟩, fun z hz => no z (Or.inr (Or.inr hz))⟩
    grind
  · rintro ⟨⟨hy, hpy⟩, no⟩
    refine ⟨hy, ?_⟩
    rintro z (rfl | hz | hr)
    · grind
    · have := hl _ hz
      grind
    · exact no _ hr

private theorem candidates_pivot (B : Finset (Fin n)) (p : Fin n) (l r : Forest (Fin n) σ) :
    candidates B (.cut p l r) p = ∅ := by
  ext y
  simp [candidates, greedySplitActive, pivots, keyBetween]

private structure GreedyComponent (n : ℕ) where
  keys : Finset (Fin n)
  heights : HeightState n
  next : ℕ

private def greedyInitial (h : HeightState n) : GreedyComponent n := ⟨Finset.univ, h, 1⟩

private def greedyOperate (c : GreedyComponent n) (a : Fin n) :
    SplitOutcome (GreedyComponent n) :=
  let marks := touchSet c.heights a ∩ c.keys
  let heights := updateHeights c.heights marks c.next
  ⟨⟨c.keys.filter (· < a), heights, c.next + 1⟩,
    ⟨c.keys.filter (a < ·), heights, c.next + 1⟩, marks.card⟩

private theorem sameDates_marks {B : Finset (Fin n)} {l g : HeightState n}
    (h : SameDates B l g) (closed : Interval B) {a : Fin n} (ha : a ∈ B) :
    touchSet l a ∩ B = touchSet g a ∩ B := by
  ext x
  simp only [Finset.mem_inter, mem_touchSet]
  exact and_congr_left fun hx => or_congr_right (h.record closed ha hx)

private abbrev GreedyForest (n : ℕ) := Forest (Fin n) (GreedyComponent n)

private def Good (h : HeightState n) (B : Finset (Fin n)) : GreedyForest n → Prop
  | .component c => c.keys = B ∧ FreshAt c.heights c.next ∧ SameDates B c.heights h
  | .cut p l r => p ∈ B ∧ Good h (B.filter (· < p)) l ∧ Good h (B.filter (p < ·)) r

private theorem Good.pivots_subset {h : HeightState n} {B : Finset (Fin n)}
    {f : GreedyForest n} (ok : Good h B f) : pivots f ⊆ B := by
  induction f generalizing B with
  | component => simp [pivots]
  | cut p l r ihl ihr =>
    obtain ⟨hp, hl, hr⟩ := ok
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hp
    · rcases Finset.mem_union.mp hx with h | h
      · exact (Finset.mem_filter.mp (ihl hl h)).1
      · exact (Finset.mem_filter.mp (ihr hr h)).1

private theorem Good.congr {h g : HeightState n} {B : Finset (Fin n)} {f : GreedyForest n}
    (ok : Good h B f) (eq : ∀ x ∈ B, h x = g x) : Good g B f := by
  induction f generalizing B with
  | component c =>
    refine ⟨ok.1, ok.2.1, ⟨fun x hx => ?_, fun x hx y hy => ?_⟩⟩
    · exact eq x hx ▸ ok.2.2.absent x hx
    · simpa only [← eq x hx, ← eq y hy] using ok.2.2.order x hx y hy
  | cut p l r il ir =>
    exact ⟨ok.1, il ok.2.1 (fun x hx => eq x (Finset.mem_filter.mp hx).1),
      ir ok.2.2 (fun x hx => eq x (Finset.mem_filter.mp hx).1)⟩

private theorem step_correct (f : GreedyForest n) (B : Finset (Fin n)) (h : HeightState n)
    (t : ℕ) (a : Fin n) (ha : a ∈ B) (ok : Good h B f) (iv : Interval B) (fresh : FreshAt h t) :
    let m := touchSet h a ∩ candidates B f a
    let result := Forest.step greedyOperate f a
    result.2 = m.card ∧ pivots result.1 = insert a (pivots f) ∧
      Good (updateHeights h m t) B result.1 := by
  induction f generalizing B with
  | component c =>
    have ⟨keys, localFresh, agree⟩ := ok
    have eq := sameDates_marks agree iv ha
    have active0 : greedySplitActive (∅ : Finset (Fin n)) a = Finset.univ := by
      simp [greedySplitActive]
    simp only [Forest.step, greedyOperate, pivots, candidates, active0, Finset.inter_univ,
      keys, eq, Finset.empty_union, Good]
    let m := touchSet h a ∩ B
    have new := agree.update localFresh fresh m
    exact ⟨trivial, trivial, ha,
      ⟨trivial, updateHeights_freshAt_succ m localFresh, new.restrict (Finset.filter_subset _ _)⟩,
      ⟨trivial, updateHeights_freshAt_succ m localFresh, new.restrict (Finset.filter_subset _ _)⟩⟩
  | cut p l r il ir =>
    obtain ⟨hp, hl, hr⟩ := ok
    rcases lt_trichotomy a p with alt | rfl | palt
    · have eq := candidates_left (B := B) (l := l)
        (fun z hz => (Finset.mem_filter.mp (hr.pivots_subset hz)).2) alt
      simp only [Forest.step, alt, ↓reduceIte, eq]
      obtain ⟨costEq, cutEq, subOk⟩ := il _ (Finset.mem_filter.mpr ⟨ha, alt⟩) hl (iv.left p)
      refine ⟨costEq, ?_, hp, subOk, hr.congr ?_⟩
      · simp only [pivots, cutEq, Finset.insert_union, Finset.insert_comm]
      · intro z hz
        have hn : z ∉ touchSet h a ∩ candidates (B.filter (· < p)) l a := fun hm =>
          (not_lt_of_gt (Finset.mem_filter.mp hz).2)
            (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hm).2).1).2
        simp [updateHeights, hn]
    · simp only [Forest.step, lt_irrefl, ↓reduceIte, candidates_pivot, Finset.inter_empty,
        Finset.card_empty, pivots, Finset.insert_idem]
      refine ⟨trivial, trivial, ?_⟩
      have heq : updateHeights h ∅ t = h := by funext x; simp [updateHeights]
      rw [heq]
      exact ⟨hp, hl, hr⟩
    · have eq := candidates_right (B := B) (r := r)
        (fun z hz => (Finset.mem_filter.mp (hl.pivots_subset hz)).2) palt
      simp only [Forest.step, not_lt_of_gt palt, palt, ↓reduceIte, eq]
      obtain ⟨costEq, cutEq, subOk⟩ := ir _ (Finset.mem_filter.mpr ⟨ha, palt⟩) hr (iv.right p)
      refine ⟨costEq, ?_, hp, hl.congr ?_, subOk⟩
      · simp only [pivots, cutEq, Finset.union_insert, Finset.insert_comm]
      · intro z hz
        have hn : z ∉ touchSet h a ∩ candidates (B.filter (p < ·)) r a := fun hm =>
          (not_lt_of_gt (Finset.mem_filter.mp hz).2)
            (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hm).2).1).2
        simp [updateHeights, hn]

private theorem run_correct (xs : List (Fin n)) (f : GreedyForest n) (h : HeightState n) (t : ℕ)
    (fresh : FreshAt h t) (ok : Good h Finset.univ f) :
    (Forest.run greedyOperate f xs).2 =
      ((greedySplitRows h (pivots f) t xs).map (fun r => r.marks.card)).sum := by
  induction xs generalizing f h t with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨he, cuts, new⟩ := step_correct f Finset.univ h t a (Finset.mem_univ _) ok
      (by simp [Interval]) fresh
    simp only [candidates, Finset.univ_inter] at he new
    rw [Forest.run, greedySplitRows]
    simp only [List.map_cons, List.sum_cons, he]
    congr 1
    rw [← cuts]
    exact ih _ _ _ (updateHeights_freshAt_succ _ fresh) new

private theorem forest_cost_eq (h : HeightState n) (fresh : FreshAt h 1) (xs : List (Fin n)) :
    (Forest.run greedyOperate (.component (greedyInitial h)) xs).2 = greedySplitCost h xs := by
  apply run_correct xs _ h 1 fresh
  exact ⟨rfl, fresh, ⟨fun _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩⟩

private theorem exists_full_preorder_cost_ge (h : HeightState n) (fresh : FreshAt h 1)
    (xs : List (Fin n)) :
    ∃ u : BinaryTree (Fin n), Ordered u ∧ SearchTree.elements u = Finset.univ ∧
      greedySplitCost h xs ≤ greedySplitCost h (preorder u) := by
  obtain ⟨u, hu, hfull, bound⟩ :=
    Forest.exists_full_preorder_cost_ge greedyOperate (greedyInitial h) xs
  exact ⟨u, hu, hfull, by simpa only [forest_cost_eq h fresh] using bound⟩

end ForestEquivalence

section Theorems

/-- **Linear Geometric Greedy split bound from height frontiers**: one universal constant `C`
bounds `greedySplitCost h xs ≤ C * n` for every `FreshAt h 1` height state `h` and every split
sequence `xs : List (Fin n)` (allowing repeated pivots). -/
theorem exists_greedy_split_from_heights_linear :
    ∃ C : ℕ, ∀ {n : ℕ} (h : HeightState n), FreshAt h 1 → ∀ xs : List (Fin n),
      greedySplitCost h xs ≤ C * n := by
  obtain ⟨C, count⟩ := MarkedRow.exists_linear_cost 3
  refine ⟨C, fun {n} h hf xs => ?_⟩
  obtain ⟨u, hu, hfull, le⟩ := exists_full_preorder_cost_ge h hf xs
  let rs := greedySplitRows h ∅ 1 (preorder u)
  have req : rs.map MarkedRow.request = preorder u := requests_greedySplitRows ..
  have hlen : (preorder u).length = n := by
    rw [SearchTree.length_preorder, ← SearchTree.card_elements hu, hfull,
      Finset.card_univ, Fintype.card_fin]
  have bound := count pattern231 rs (greedySplitRows_certified h hf _) (req ▸ hlen)
    (req ▸ avoidsPermutation231_preorder hu)
  have rlen : rs.length = n :=
    (List.length_map ..).symm.trans ((congrArg List.length req).trans hlen)
  rw [rlen] at bound
  exact le.trans bound

/-- **Geometric Greedy split theorem from any initial tree**: one universal constant `C` bounds
`greedySplitCost (initialHeights t) xs ≤ C * n` for any `t : BinaryTree (Fin n)` (without
requiring `SearchTree.Ordered t`) and any split sequence `xs : List (Fin n)`. -/
theorem exists_greedy_split_linear :
    ∃ C : ℕ, ∀ {n : ℕ} (t : BinaryTree (Fin n)) (xs : List (Fin n)),
      greedySplitCost (initialHeights t) xs ≤ C * n := by
  obtain ⟨C, bound⟩ := exists_greedy_split_from_heights_linear
  exact ⟨C, fun t xs => bound (initialHeights t) (initialHeights_freshAt_one t) xs⟩

end Theorems

end Cslib.DataStructure.SplayTree.Split
