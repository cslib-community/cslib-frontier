/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.Select.Correctness
public import CslibFrontier.Algorithms.Lean.Query.Select.MinMax.Basic
public import CslibFrontier.Algorithms.Lean.Query.Select.SecondMin.Tournament
public import CslibFrontier.Algorithms.Lean.Query.Sort.LEQuery.Fooling
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Extension.Linear

/-!
# Exact comparison complexity of finding the second smallest element

In cslib's comparison-query model `FreeM (LEQuery α)`:

* **Specification (`Cslib.Query.IsRankAlg`):** `IsRankAlg k alg` asserts that against every
  oracle implementing a linear order `r`, `alg xs` returns the rank-`k` order statistic
  (`List.IsOrderStatistic r k y`, counting from `0`) on every list `xs` of distinct elements with
  `k < xs.length`. Both `Cslib.Query.findMin` (for `k = 0`) and `Cslib.Query.select k` satisfy
  `IsRankAlg`.
* **Knockout-tournament upper bound (`Cslib.Query.findSecondMin`,
  [Schreier][Schreier1932]; [Knuth][Knuth1998], Section 5.3.3):** running `⌈log₂ n⌉` rounds of
  pairwise elimination records at most `⌈log₂ n⌉` elements that directly lost to the overall
  winner `m`, in `n - 1` comparisons; scanning those direct losers with `Cslib.Query.findMin`
  uses at most `⌈log₂ n⌉ - 1` further comparisons, giving `n + ⌈log₂ n⌉ - 2` comparisons in total
  against every oracle (`countQueries_findSecondMin_le`, `findSecondMin_upperBound`), and
  returning a rank-`1` order statistic against every total preorder (`findSecondMin_correct`).
* **Exact lower bound (`Cslib.Query.IsRankAlg.exists_secondMin_le_countQueries`,
  [Kislitsyn][Kislitsyn1964]; [Knuth][Knuth1998], Section 5.3.3, Theorem S):** every algorithm
  satisfying `IsRankAlg 1 alg` requires at least `n + ⌈log₂ n⌉ - 2` comparisons on every list of
  `n` distinct elements against some linear-order oracle, proving optimality of `findSecondMin`
  on every distinct-element input (`IsRankAlg.exists_countQueries_findSecondMin_le`).

## Proof of the lower bound

The adversary maintains a linear order `r` in which the input set `S` is an initial segment
(`∀ x ∈ S, ∀ z ∉ S, r x z`) together with a weight function `w : α → ℕ` on `S`:

1. Initially `w x = 1` for every `x ∈ S`.
2. Invariant: `w x = 0 ↔ FoundAbove r T x` for every `x ∈ S`, `∑ x ∈ S, w x = |S|`, and
   `w x ≤ 2 ^ #(beaten S r T x)`, where `beaten S r T x` is the set of distinct elements of `S`
   that `x` has directly beaten in `T`.
3. When the algorithm compares distinct `a, b ∈ S`: if both are already defeated (`w = 0`), keep
   `r` and `w`; if one is undefeated (`w u > 0`) and one defeated (`w v = 0`), move `u` to the
   bottom (`moveToBot r u`) so `u` wins without changing `w`; if both are undefeated with
   `w u ≥ w v > 0`, move `u` to the bottom (`moveToBot r u`), transfer `w v` to `u`, and set
   `w v := 0` (since `v` was undefeated, `v ∉ beaten S r T u`, so `#(beaten … u)` increases by `1`
   and `w u + w v ≤ 2 * w u ≤ 2 ^ (#beaten + 1)`).
4. At termination, every `x ∈ S \ {m}` (where `m` is the minimum of `S`) must be `FoundAbove`,
   so `w m = |S| ≤ 2 ^ #(beaten S r Q m)` and hence `⌈log₂ |S|⌉ ≤ #(beaten S r Q m)`. Moreover,
   moving any `x ∈ S \ {m, y}` that only ever lost to `≤ m` immediately above `m`
   (`moveJustAbove r m x`) would make `x` the unique rank-`1` element without altering any query
   answer, so every `x ∈ S \ {m, y}` must lose to some element strictly above `m`. Those `≥ n - 2`
   comparisons are disjoint from the `≥ ⌈log₂ n⌉` comparisons won by `m`, yielding
   `n + ⌈log₂ n⌉ - 2 ≤ countQueries`.

## Main definitions

* `Cslib.Query.IsRankAlg`: specification of comparison algorithms selecting the rank-`k` order
  statistic on distinct inputs (re-exporting `Cslib.Query.findSecondMin`,
  `Cslib.Query.findSecondMin_upperBound`, and `Cslib.Query.findSecondMin_correct` from
  `CslibFrontier.Algorithms.Lean.Query.Select.SecondMin.Tournament`).

## Main results

* `Cslib.Query.exists_linearOrder_initialSegment`: existence of a linear order with a given finite
  set as an initial segment.
* `Cslib.Query.card_filter_lt_eq_of_isOrderStatistic`,
  `Cslib.Query.card_filter_gt_eq_of_isOrderStatistic`: exact below/above counts for order
  statistics on distinct elements in a linear order.
* `Cslib.Query.IsMinAlg.isRankAlg_zero`, `Cslib.Query.select_isRankAlg`: compatibility of
  `findMin` and `select` with `IsRankAlg`.
* `Cslib.Query.countQueries_findSecondMin_le`, `Cslib.Query.findSecondMin_isRankAlg`: pointwise
  query bound and `IsRankAlg 1` instance for `findSecondMin`.
* `Cslib.Query.IsRankAlg.exists_secondMin_le_countQueries`,
  `Cslib.Query.IsRankAlg.secondMin_lowerBound_infinite`,
  `Cslib.Query.IsRankAlg.exists_countQueries_findSecondMin_le`: Kislitsyn's exact
  `n + ⌈log₂ n⌉ - 2` lower bound and optimality of `findSecondMin`.

## References

* [S. S. Kislitsyn, *On the Selection of the k-th Element of an Ordered Set by Pairwise
  Comparisons*][Kislitsyn1964].
* [D. E. Knuth, *The Art of Computer Programming, Volume 3: Sorting and Searching*][Knuth1998],
  Section 5.3.3, Theorem S.
* [J. Schreier, *O systemach eliminacji w turniejach*][Schreier1932].
-/

public section

namespace Cslib.Query

variable {α γ : Type}

/-! ## Rank-`k` selection specification and shared linear-order helpers -/

/-- `IsRankAlg k alg` asserts that against every oracle implementing a linear order `r`, `alg xs`
returns the rank-`k` order statistic (`List.IsOrderStatistic r k y`, counting from `0`) on every
list `xs` of distinct elements with `k < xs.length`. Nothing is required when `xs.length ≤ k`,
when `xs` has duplicates, or against non-linear-order oracles. -/
structure IsRankAlg (k : ℕ) (alg : List α → FreeM (LEQuery α) (Option α)) : Prop where
  /-- Against a linear order, the result on a distinct list of length `> k` is the rank-`k`
  order statistic. -/
  correct : ∀ (r : α → α → Prop) [DecidableRel r] [IsLinearOrder α r]
    (oracle : {ι : Type} → LEQuery α ι → ι), (∀ a b, oracle (.le a b) = decide (r a b)) →
    ∀ xs : List α, xs.Nodup → k < xs.length →
      ∃ y, (alg xs).eval oracle = some y ∧ xs.IsOrderStatistic r k y

/-- Every finite set `S` is an initial segment of some linear order on `α`. -/
theorem exists_linearOrder_initialSegment (S : Finset α) :
    ∃ r : α → α → Prop, IsLinearOrder α r ∧ ∀ x ∈ S, ∀ z, z ∉ S → r x z := by
  have hpo : IsPartialOrder α (· = ·) :=
    { refl := fun _ => rfl, trans := fun _ _ _ => Eq.trans, antisymm := fun _ _ h _ => h }
  obtain ⟨r₀, hr₀, -⟩ := extend_partialOrder (α := α) (· = ·)
  let r : α → α → Prop := fun a b => (a ∈ S ∧ b ∉ S) ∨ ((a ∈ S ↔ b ∈ S) ∧ r₀ a b)
  refine ⟨r, ?_, fun x hx z hz => Or.inl ⟨hx, hz⟩⟩
  refine
    { refl := fun a => Or.inr ⟨Iff.rfl, refl_of r₀ a⟩
      trans := fun a b c hab hbc => ?_
      antisymm := fun a b hab hba => ?_
      total := fun a b => ?_ }
  · rcases hab with ⟨ha, hb⟩ | ⟨habS, hab₀⟩ <;> rcases hbc with ⟨hb', hc⟩ | ⟨hbcS, hbc₀⟩
    · exact absurd hb' hb
    · exact Or.inl ⟨ha, fun hcS => hb (hbcS.mpr hcS)⟩
    · exact Or.inl ⟨habS.mpr hb', hc⟩
    · exact Or.inr ⟨habS.trans hbcS, _root_.trans hab₀ hbc₀⟩
  · rcases hab with ⟨ha, hb⟩ | ⟨habS, hab₀⟩ <;> rcases hba with ⟨hb', ha'⟩ | ⟨hbaS, hba₀⟩
    · exact absurd hb' hb
    · exact absurd (hbaS.mpr ha) hb
    · exact absurd (habS.mpr hb') ha'
    · exact antisymm hab₀ hba₀
  · by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · exact (total_of r₀ a b).imp (fun h => Or.inr ⟨⟨fun _ => hb, fun _ => ha⟩, h⟩)
        fun h => Or.inr ⟨⟨fun _ => ha, fun _ => hb⟩, h⟩
    · exact Or.inl (Or.inl ⟨ha, hb⟩)
    · exact Or.inr (Or.inl ⟨hb, ha⟩)
    · exact (total_of r₀ a b).imp
        (fun h => Or.inr ⟨⟨fun h' => absurd h' ha, fun h' => absurd h' hb⟩, h⟩)
        (fun h => Or.inr ⟨⟨fun h' => absurd h' hb, fun h' => absurd h' ha⟩, h⟩)

/-- On a `Nodup` list under a linear order `r`, the rank-`k` order statistic `y` has exactly `k`
elements strictly below it. -/
theorem card_filter_lt_eq_of_isOrderStatistic [DecidableEq α] {r : α → α → Prop} [DecidableRel r]
    [IsLinearOrder α r] {xs : List α} (hxs : xs.Nodup) {k : ℕ} {y : α}
    (hy : xs.IsOrderStatistic r k y) :
    (xs.toFinset.filter fun x => r x y ∧ x ≠ y).card = k := by
  have hlt : xs.countP (fun x => ¬ r y x) =
      (xs.toFinset.filter fun x => r x y ∧ x ≠ y).card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hxs.filter _)]
    congr 1
    ext x
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, decide_not,
      Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, and_congr_right_iff]
    intro _
    refine ⟨fun h => ⟨(total_of r x y).resolve_right h, fun hxy => h (hxy ▸ refl_of r y)⟩,
      fun ⟨hxy, hne⟩ hyx => hne (antisymm hxy hyx)⟩
  have hle : xs.countP (fun x => r x y) =
      (xs.toFinset.filter fun x => r x y ∧ x ≠ y).card + 1 := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hxs.filter _)]
    have hins : (xs.filter fun x => decide (r x y)).toFinset =
        insert y (xs.toFinset.filter fun x => r x y ∧ x ≠ y) := by
      ext x
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_insert,
        Finset.mem_filter]
      constructor
      · rintro ⟨hx, hxy⟩
        exact (eq_or_ne x y).imp_right fun hne => ⟨hx, hxy, hne⟩
      · rintro (rfl | ⟨hx, hxy, -⟩)
        · exact ⟨hy.mem, refl_of r x⟩
        · exact ⟨hx, hxy⟩
    rw [hins, Finset.card_insert_of_notMem (by simp)]
  have h1 := hy.countP_lt_le
  have h2 := hy.lt_countP_le
  omega

/-- On a `Nodup` list under a linear order `r`, the rank-`k` order statistic `y` has exactly
`xs.length - 1 - k` elements strictly above it. -/
theorem card_filter_gt_eq_of_isOrderStatistic [DecidableEq α] {r : α → α → Prop} [DecidableRel r]
    [IsLinearOrder α r] {xs : List α} (hxs : xs.Nodup) {k : ℕ} {y : α}
    (hy : xs.IsOrderStatistic r k y) :
    (xs.toFinset.filter fun x => r y x ∧ x ≠ y).card = xs.length - 1 - k := by
  have hlt := card_filter_lt_eq_of_isOrderStatistic hxs hy
  have hdisj : Disjoint (xs.toFinset.filter fun x => r x y ∧ x ≠ y)
      (xs.toFinset.filter fun x => r y x ∧ x ≠ y) := by
    rw [Finset.disjoint_filter]
    intro x _ ⟨h1, hne⟩ ⟨h2, _⟩
    exact hne (antisymm h1 h2)
  have hunion : (xs.toFinset.filter fun x => r x y ∧ x ≠ y) ∪
      (xs.toFinset.filter fun x => r y x ∧ x ≠ y) = xs.toFinset.erase y := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨hx, -, hne⟩ | ⟨hx, -, hne⟩) <;> exact ⟨hne, hx⟩
    · rintro ⟨hne, hx⟩
      exact (total_of r x y).imp (fun h => ⟨hx, h, hne⟩) (fun h => ⟨hx, h, hne⟩)
  have hcard : (xs.toFinset.erase y).card = xs.length - 1 := by
    rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hy.mem), List.toFinset_card_of_nodup hxs]
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, hcard, hlt] at hsum
  omega

/-- A correct algorithm for the minimum (`IsMinAlg`) is a correct rank-`0` selection algorithm. -/
theorem IsMinAlg.isRankAlg_zero {alg : List α → FreeM (LEQuery α) (Option α)}
    (halg : IsMinAlg alg) : IsRankAlg 0 alg where
  correct r _ _ oracle horacle xs _ hlen := by
    obtain ⟨m, hm, hmem, hmin⟩ := halg.correct r oracle horacle xs (List.ne_nil_of_length_pos hlen)
    refine ⟨m, hm, hmem, ?_, ?_⟩
    · rw [Nat.le_zero, List.countP_eq_zero]
      intro x hx
      simpa using hmin x hx
    · exact List.countP_pos_iff.mpr ⟨m, hmem, by simpa using refl_of r m⟩

/-- Deterministic median-of-medians selection (`Cslib.Query.select k`) satisfies `IsRankAlg k`. -/
theorem select_isRankAlg (k : ℕ) : IsRankAlg k (select (α := α) k) where
  correct r _ _ oracle horacle _ _ hlen := select_isOrderStatistic r oracle horacle hlen

/-! ## Knockout-tournament upper bound for the second smallest element -/

/-- **Exact query upper bound for `findSecondMin`** [Schreier][Schreier1932]: on any list of `n`
elements, under every oracle, `findSecondMin` makes at most `n + ⌈log₂ n⌉ - 2` comparisons. -/
theorem countQueries_findSecondMin_le (oracle : {ι : Type} → LEQuery α ι → ι) (xs : List α) :
    (findSecondMin xs).countQueries oracle ≤ xs.length + Nat.clog 2 xs.length - 2 :=
  findSecondMin_upperBound oracle xs.length xs le_rfl

/-- `findSecondMin` is a correct rank-`1` selection algorithm. -/
theorem findSecondMin_isRankAlg : IsRankAlg 1 (findSecondMin (α := α)) where
  correct r _ _ oracle horacle _ _ hlen := findSecondMin_correct r oracle horacle hlen

/-! ## Kislitsyn's weighted knockout-tournament adversary and exact lower bound -/

section SecondMinLowerBound

/-- Linear order obtained from `r` by moving `x` immediately above `m`: every element `≤ m` stays
strictly below `x`, and every element `> m` stays strictly above `x`, while the relative order of
all other pairs is preserved. -/
private def moveJustAbove (r : α → α → Prop) (m x : α) (a b : α) : Prop :=
  (a = x ∧ (b = x ∨ ¬ r b m)) ∨ (a ≠ x ∧ ((b = x ∧ r a m) ∨ (b ≠ x ∧ r a b)))

private theorem isLinearOrder_moveJustAbove (r : α → α → Prop) [IsLinearOrder α r] (m x : α) :
    IsLinearOrder α (moveJustAbove r m x) where
  refl a := by
    by_cases ha : a = x
    · exact Or.inl ⟨ha, Or.inl ha⟩
    · exact Or.inr ⟨ha, Or.inr ⟨ha, refl_of r a⟩⟩
  trans a b c hab hbc := by
    rcases hab with ⟨rfl, rfl | hbm⟩ | ⟨ha, ⟨rfl, ham⟩ | ⟨hb, hab⟩⟩
    · exact hbc
    · rcases hbc with ⟨rfl, hcb⟩ | ⟨_, ⟨rfl, hbm'⟩ | ⟨_, hbc⟩⟩
      · exact Or.inl ⟨rfl, hcb⟩
      · exact absurd hbm' hbm
      · exact Or.inl ⟨rfl, Or.inr fun hcm => hbm (_root_.trans hbc hcm)⟩
    · rcases hbc with ⟨_, rfl | hcm⟩ | ⟨hx, _⟩
      · exact Or.inr ⟨ha, Or.inl ⟨rfl, ham⟩⟩
      · by_cases hcx : c = b
        · exact Or.inr ⟨ha, Or.inl ⟨hcx, ham⟩⟩
        · exact Or.inr ⟨ha, Or.inr ⟨hcx,
            (total_of r a c).resolve_right fun hca => hcm (_root_.trans hca ham)⟩⟩
      · exact absurd rfl hx
    · rcases hbc with ⟨rfl, _⟩ | ⟨_, ⟨rfl, hbm⟩ | ⟨hc, hbc⟩⟩
      · exact absurd rfl hb
      · exact Or.inr ⟨ha, Or.inl ⟨rfl, _root_.trans hab hbm⟩⟩
      · exact Or.inr ⟨ha, Or.inr ⟨hc, _root_.trans hab hbc⟩⟩
  antisymm a b hab hba := by
    rcases hab with ⟨rfl, rfl | hbm⟩ | ⟨ha, ⟨rfl, ham⟩ | ⟨hb, hab⟩⟩
    · rfl
    · rcases hba with ⟨rfl, _⟩ | ⟨_, ⟨_, hbm'⟩ | ⟨hx, _⟩⟩
      · rfl
      · exact absurd hbm' hbm
      · exact absurd rfl hx
    · rcases hba with ⟨_, rfl | ham'⟩ | ⟨hx, _⟩
      · exact absurd rfl ha
      · exact absurd ham ham'
      · exact absurd rfl hx
    · rcases hba with ⟨rfl, _⟩ | ⟨_, ⟨rfl, _⟩ | ⟨_, hba⟩⟩
      · exact absurd rfl hb
      · exact absurd rfl ha
      · exact antisymm hab hba
  total a b := by
    by_cases ha : a = x <;> by_cases hb : b = x
    · exact Or.inl (Or.inl ⟨ha, Or.inl hb⟩)
    · by_cases hbm : r b m
      · exact Or.inr (Or.inr ⟨hb, Or.inl ⟨ha, hbm⟩⟩)
      · exact Or.inl (Or.inl ⟨ha, Or.inr hbm⟩)
    · by_cases ham : r a m
      · exact Or.inl (Or.inr ⟨ha, Or.inl ⟨hb, ham⟩⟩)
      · exact Or.inr (Or.inl ⟨hb, Or.inr ham⟩)
    · exact (total_of r a b).imp (fun h => Or.inr ⟨ha, Or.inr ⟨hb, h⟩⟩)
        fun h => Or.inr ⟨hb, Or.inr ⟨ha, h⟩⟩

/-- `x` was strictly beaten in `T` by some element strictly above `m` under `r`. -/
private def FoundAboveAboveMin (r : α → α → Prop) (m : α) (T : List (α × α)) (x : α) : Prop :=
  ∃ a b, (a, b) ∈ T ∧ a ≠ b ∧
    ((x = b ∧ r a b ∧ ¬ r a m) ∨ (x = a ∧ ¬ r a b ∧ ¬ r b m))

private theorem agree_moveJustAbove {r : α → α → Prop} [IsLinearOrder α r] {m x : α}
    (hmx : r m x) (hne : m ≠ x) {T : List (α × α)} (hx : ¬ FoundAboveAboveMin r m T x) :
    ∀ a b, (a, b) ∈ T → (r a b ↔ moveJustAbove r m x a b) := by
  intro a b hab
  unfold moveJustAbove
  by_cases ha : a = x <;> by_cases hb : b = x
  · subst ha; subst hb
    simp [refl_of r]
  · subst ha
    simp only [hb, false_or, true_and, ne_eq, not_true_eq_false, false_and, or_false]
    constructor
    · intro hxb hbm
      exact hne (antisymm hmx (_root_.trans hxb hbm))
    · intro hbm
      by_contra hxb
      exact hx ⟨a, b, hab, Ne.symm hb, Or.inr ⟨rfl, hxb, hbm⟩⟩
  · subst hb
    simp only [ha, false_and, ne_eq, not_false_eq_true, true_and, not_true_eq_false, or_false,
      false_or]
    constructor
    · intro hax
      by_contra ham
      exact hx ⟨a, b, hab, ha, Or.inl ⟨rfl, hax, ham⟩⟩
    · intro ham
      exact _root_.trans ham hmx
  · simp only [ha, hb, false_and, ne_eq, not_false_eq_true, true_and, false_or]

open Classical in
/-- Distinct elements of `S` directly beaten by `x` in `T` under `r`. -/
private noncomputable def beaten (S : Finset α) (r : α → α → Prop) (T : List (α × α)) (x : α) :
    Finset α :=
  S.filter fun u => u ≠ x ∧
    ∃ a b, (a, b) ∈ T ∧ ((a = x ∧ b = u ∧ r x u) ∨ (a = u ∧ b = x ∧ ¬ r u x))

private theorem beaten_congr {S : Finset α} {r r' : α → α → Prop} {T : List (α × α)}
    (h : AgreeOn r r' T) (x : α) : beaten S r T x = beaten S r' T x := by
  classical
  ext u
  simp only [beaten, Finset.mem_filter]
  refine and_congr_right fun _ => and_congr_right fun _ => exists₂_congr fun a b =>
    and_congr_right fun hab => ?_
  have hiff := h.iff hab
  constructor
  · rintro (⟨rfl, rfl, hxu⟩ | ⟨rfl, rfl, hux⟩)
    · exact Or.inl ⟨rfl, rfl, hiff.mp hxu⟩
    · exact Or.inr ⟨rfl, rfl, fun h' => hux (hiff.mpr h')⟩
  · rintro (⟨rfl, rfl, hxu⟩ | ⟨rfl, rfl, hux⟩)
    · exact Or.inl ⟨rfl, rfl, hiff.mpr hxu⟩
    · exact Or.inr ⟨rfl, rfl, fun h' => hux (hiff.mp h')⟩

private theorem beaten_subset_append (S : Finset α) (r : α → α → Prop) (T : List (α × α))
    (q : α × α) (x : α) : beaten S r T x ⊆ beaten S r (T ++ [q]) x := by
  classical
  intro u hu
  simp only [beaten, Finset.mem_filter] at hu ⊢
  obtain ⟨huS, hne, a, b, hab, hrel⟩ := hu
  exact ⟨huS, hne, a, b, List.mem_append_left _ hab, hrel⟩

private theorem foundAbove_of_mem_beaten {S : Finset α} {r : α → α → Prop} {T : List (α × α)}
    {x u : α} (hu : u ∈ beaten S r T x) : FoundAbove r T u := by
  classical
  simp only [beaten, Finset.mem_filter] at hu
  obtain ⟨_, hne, a, b, hab, hrel⟩ := hu
  rw [foundAbove_iff]
  rcases hrel with ⟨rfl, rfl, hxu⟩ | ⟨rfl, rfl, hux⟩
  · exact ⟨a, b, hab, hne.symm, Or.inl ⟨rfl, hxu⟩⟩
  · exact ⟨a, b, hab, hne, Or.inr ⟨rfl, hux⟩⟩

/-- Invariant of Kislitsyn's weighted knockout-tournament adversary on input set `S`. -/
private structure AdvInv (S : Finset α) (T : List (α × α)) (r : α → α → Prop) (w : α → ℕ) :
    Prop where
  lin : IsLinearOrder α r
  initSeg : ∀ x ∈ S, ∀ z, z ∉ S → r x z
  zero_iff : ∀ x ∈ S, w x = 0 ↔ FoundAbove r T x
  sum_eq : ∑ x ∈ S, w x = S.card
  pow_bound : ∀ x ∈ S, w x ≤ 2 ^ (beaten S r T x).card

private theorem moveToBot_initSeg {S : Finset α} {r : α → α → Prop}
    (hinit : ∀ x ∈ S, ∀ z, z ∉ S → r x z) {u : α} (hu : u ∈ S) :
    ∀ x ∈ S, ∀ z, z ∉ S → moveToBot r u x z := by
  intro x hx z hz
  rw [moveToBot_iff]
  by_cases hxu : x = u
  · exact Or.inl hxu
  · exact Or.inr ⟨fun hzu => hz (hzu ▸ hu), hinit x hx z hz⟩

/-- **One adversary step** for Kislitsyn's tournament lower bound: before comparison `(a, b)`, the
adversary updates `(r, w)` preserving all earlier answers `T` and all invariants of `AdvInv`. -/
private theorem exists_adv_step (S : Finset α) (T : List (α × α)) (r : α → α → Prop) (w : α → ℕ)
    (hinv : AdvInv S T r w) (a b : α) :
    ∃ (r' : α → α → Prop) (w' : α → ℕ), AgreeOn r r' T ∧ AdvInv S (T ++ [(a, b)]) r' w' := by
  classical
  have : IsLinearOrder α r := hinv.lin
  obtain rfl | hab := eq_or_ne a b
  · refine ⟨r, w, AgreeOn.refl r T, hinv.lin, hinv.initSeg, ?_, hinv.sum_eq, ?_⟩
    · intro x hx
      rw [foundAbove_append_singleton_self]
      exact hinv.zero_iff x hx
    · intro x hx
      exact (hinv.pow_bound x hx).trans (Nat.pow_le_pow_right (by omega)
        (Finset.card_le_card (beaten_subset_append S r T (a, a) x)))
  by_cases hboth : a ∈ S ∧ b ∈ S
  · obtain ⟨haS, hbS⟩ := hboth
    -- Moving an undefeated `u ∈ {a, b}` to the bottom beats `v ∈ {a, b}` with `w v = 0`.
    have hbeatDefeated : ∀ (u v : α), (u = a ∧ v = b ∨ u = b ∧ v = a) → u ∈ S → v ∈ S →
        w u ≠ 0 → w v = 0 →
        ∃ (r' : α → α → Prop) (w' : α → ℕ), AgreeOn r r' T ∧ AdvInv S (T ++ [(a, b)]) r' w' := by
      intro u v huv huS hvS hwu hwv
      have hnotu : ¬ FoundAbove r T u := mt (hinv.zero_iff u huS).mpr hwu
      have hagree : AgreeOn r (moveToBot r u) T := agreeOn_moveToBot hnotu
      have : IsLinearOrder α (moveToBot r u) := isLinearOrder_moveToBot r u
      refine ⟨moveToBot r u, w, hagree, inferInstance, moveToBot_initSeg hinv.initSeg huS, ?_,
        hinv.sum_eq, ?_⟩
      · intro x hx
        rw [hinv.zero_iff x hx, foundAbove_congr hagree x]
        have hfv : FoundAbove (moveToBot r u) T v :=
          (foundAbove_congr hagree v).mp ((hinv.zero_iff v hvS).mp hwv)
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [foundAbove_append_singleton_of_rel hab (moveToBot_bot r u v)]
          exact ⟨Or.inl, fun h => h.elim id fun hxv => hxv ▸ hfv⟩
        · have hnotba : ¬ moveToBot r u v u := fun h =>
            (moveToBot_iff.mp h).elim (fun h' => hab h') fun h' => h'.1 rfl
          rw [foundAbove_append_singleton_of_not_rel hab hnotba]
          exact ⟨Or.inl, fun h => h.elim id fun hxa => hxa ▸ hfv⟩
      · intro x hx
        exact (hinv.pow_bound x hx).trans <| by
          rw [beaten_congr hagree x]
          exact Nat.pow_le_pow_right (by omega)
            (Finset.card_le_card (beaten_subset_append S (moveToBot r u) T (a, b) x))
    -- When both `u, v ∈ {a, b}` are undefeated with `w v ≤ w u`, move `u` to bottom and merge.
    have hmergeUndefeated : ∀ (u v : α), (u = a ∧ v = b ∨ u = b ∧ v = a) → u ∈ S → v ∈ S →
        w u ≠ 0 → w v ≠ 0 → w v ≤ w u →
        ∃ (r' : α → α → Prop) (w' : α → ℕ), AgreeOn r r' T ∧ AdvInv S (T ++ [(a, b)]) r' w' := by
      intro u v huv huS hvS hwu hwv hle
      have huv_ne : u ≠ v := by
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab
        · exact hab.symm
      have hnotu : ¬ FoundAbove r T u := mt (hinv.zero_iff u huS).mpr hwu
      have hnotv : ¬ FoundAbove r T v := mt (hinv.zero_iff v hvS).mpr hwv
      have hagree : AgreeOn r (moveToBot r u) T := agreeOn_moveToBot hnotu
      have : IsLinearOrder α (moveToBot r u) := isLinearOrder_moveToBot r u
      let w' : α → ℕ := fun x => if x = u then w u + w v else if x = v then 0 else w x
      refine ⟨moveToBot r u, w', hagree, inferInstance, moveToBot_initSeg hinv.initSeg huS, ?_,
        ?_, ?_⟩
      · intro x hx
        have hfound_step : FoundAbove (moveToBot r u) (T ++ [(a, b)]) x ↔
            FoundAbove (moveToBot r u) T x ∨ x = v := by
          rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact foundAbove_append_singleton_of_rel hab (moveToBot_bot r u v) x
          · have hnotba : ¬ moveToBot r u v u := fun h =>
              (moveToBot_iff.mp h).elim (fun h' => hab h') fun h' => h'.1 rfl
            exact foundAbove_append_singleton_of_not_rel hab hnotba x
        rw [hfound_step, ← foundAbove_congr hagree x]
        by_cases hxu : x = u
        · subst hxu
          simp only [w', ↓reduceIte, hnotu, false_or, huv_ne, iff_false]
          omega
        · by_cases hxv : x = v
          · subst hxv
            simp [w', huv_ne.symm]
          · simp only [w', hxu, hxv, ↓reduceIte, or_false]
            exact hinv.zero_iff x hx
      · have hsum : ∑ x ∈ S, w' x = ∑ x ∈ S, w x := by
          have hsub : {u, v} ⊆ S := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          rw [← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub]
          congr 1
          · refine Finset.sum_congr rfl fun x hx => ?_
            have hnot : x ∉ ({u, v} : Finset α) := (Finset.mem_sdiff.mp hx).2
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            simp [w', hnot.1, hnot.2]
          · rw [Finset.sum_pair huv_ne, Finset.sum_pair huv_ne]
            simp [w', huv_ne.symm]
        rw [hsum, hinv.sum_eq]
      · intro x hx
        by_cases hxu : x = u
        · subst hxu
          simp only [w', ↓reduceIte]
          have hv_notmem : v ∉ beaten S (moveToBot r x) T x := fun hmem =>
            hnotv ((foundAbove_congr hagree v).mpr (foundAbove_of_mem_beaten hmem))
          have hv_mem : v ∈ beaten S (moveToBot r x) (T ++ [(a, b)]) x := by
            simp only [beaten, Finset.mem_filter]
            refine ⟨hvS, huv_ne.symm, a, b, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
            rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨rfl, rfl, moveToBot_bot r x v⟩
            · have hnotba : ¬ moveToBot r x v x := fun h =>
                (moveToBot_iff.mp h).elim (fun h' => hab h') fun h' => h'.1 rfl
              exact Or.inr ⟨rfl, rfl, hnotba⟩
          have hins : insert v (beaten S (moveToBot r x) T x) ⊆
              beaten S (moveToBot r x) (T ++ [(a, b)]) x :=
            Finset.insert_subset_iff.mpr ⟨hv_mem, beaten_subset_append S (moveToBot r x) T (a, b) x⟩
          have hcard : (beaten S r T x).card + 1 ≤
              (beaten S (moveToBot r x) (T ++ [(a, b)]) x).card := by
            rw [beaten_congr hagree x, ← Finset.card_insert_of_notMem hv_notmem]
            exact Finset.card_le_card hins
          calc w x + w v ≤ 2 * w x := by omega
            _ ≤ 2 * 2 ^ (beaten S r T x).card := Nat.mul_le_mul_left 2 (hinv.pow_bound x huS)
            _ = 2 ^ ((beaten S r T x).card + 1) := by rw [pow_succ']
            _ ≤ 2 ^ (beaten S (moveToBot r x) (T ++ [(a, b)]) x).card :=
                Nat.pow_le_pow_right (by omega) hcard
        · by_cases hxv : x = v
          · subst hxv
            simp [w', huv_ne.symm]
          · simp only [w', hxu, hxv, ↓reduceIte]
            exact (hinv.pow_bound x hx).trans <| by
              rw [beaten_congr hagree x]
              exact Nat.pow_le_pow_right (by omega)
                (Finset.card_le_card (beaten_subset_append S (moveToBot r u) T (a, b) x))
    by_cases hwa : w a = 0 <;> by_cases hwb : w b = 0
    · -- Both already defeated: keep `r` and `w`.
      refine ⟨r, w, AgreeOn.refl r T, hinv.lin, hinv.initSeg, ?_, hinv.sum_eq, ?_⟩
      · intro x hx
        rw [hinv.zero_iff x hx]
        by_cases hrab : r a b
        · rw [foundAbove_append_singleton_of_rel hab hrab]
          exact ⟨Or.inl, fun h => h.elim id fun hxb => hxb ▸ (hinv.zero_iff b hbS).mp hwb⟩
        · rw [foundAbove_append_singleton_of_not_rel hab hrab]
          exact ⟨Or.inl, fun h => h.elim id fun hxa => hxa ▸ (hinv.zero_iff a haS).mp hwa⟩
      · intro x hx
        exact (hinv.pow_bound x hx).trans (Nat.pow_le_pow_right (by omega)
          (Finset.card_le_card (beaten_subset_append S r T (a, b) x)))
    · exact hbeatDefeated b a (Or.inr ⟨rfl, rfl⟩) hbS haS hwb hwa
    · exact hbeatDefeated a b (Or.inl ⟨rfl, rfl⟩) haS hbS hwa hwb
    · by_cases hle : w b ≤ w a
      · exact hmergeUndefeated a b (Or.inl ⟨rfl, rfl⟩) haS hbS hwa hwb hle
      · exact hmergeUndefeated b a (Or.inr ⟨rfl, rfl⟩) hbS haS hwb hwa (by omega)
  · -- At least one endpoint lies outside `S`; since `S` is an initial segment, no element of `S`
    -- becomes `FoundAbove`.
    refine ⟨r, w, AgreeOn.refl r T, hinv.lin, hinv.initSeg, ?_, hinv.sum_eq, ?_⟩
    · intro x hx
      rw [hinv.zero_iff x hx]
      by_cases hrab : r a b
      · rw [foundAbove_append_singleton_of_rel hab hrab]
        have hbnot : b ∉ S := by
          intro hbS
          have hanot : a ∉ S := fun haS => hboth ⟨haS, hbS⟩
          exact hab (antisymm hrab (hinv.initSeg b hbS a hanot))
        exact ⟨Or.inl, fun h => h.elim id fun hxb => absurd (hxb ▸ hx) hbnot⟩
      · rw [foundAbove_append_singleton_of_not_rel hab hrab]
        have hanot : a ∉ S := by
          intro haS
          have hbnot : b ∉ S := fun hbS => hboth ⟨haS, hbS⟩
          exact hrab (hinv.initSeg a haS b hbnot)
        exact ⟨Or.inl, fun h => h.elim id fun hxa => absurd (hxa ▸ hx) hanot⟩
    · intro x hx
      exact (hinv.pow_bound x hx).trans (Nat.pow_le_pow_right (by omega)
        (Finset.card_le_card (beaten_subset_append S r T (a, b) x)))

/-- Run Kislitsyn's weighted adversary over an entire comparison program `p`. -/
private theorem exists_adv_run (S : Finset α) (p : FreeM (LEQuery α) γ) :
    ∀ (T : List (α × α)) (r : α → α → Prop) (w : α → ℕ), AdvInv S T r w →
      ∃ (r' : α → α → Prop) (w' : α → ℕ), AgreeOn r r' T ∧
        AdvInv S (T ++ LEQuery.queriedPairs
          (LEQuery.oracleOf fun a b => @decide (r' a b) (Classical.propDecidable _)) p) r' w' := by
  induction p with
  | pure _ => exact fun T r w hinv => ⟨r, w, AgreeOn.refl r T, by simpa using hinv⟩
  | lift_bind op cont ih =>
    cases op with
    | le a b =>
      intro T r w hinv
      obtain ⟨r₁, w₁, hagree₁, hinv₁⟩ := exists_adv_step S T r w hinv a b
      obtain ⟨r₂, w₂, hagree₂, hinv₂⟩ :=
        ih (@decide (r₁ a b) (Classical.propDecidable _)) (T ++ [(a, b)]) r₁ w₁ hinv₁
      refine ⟨r₂, w₂, hagree₁.trans (hagree₂.mono fun q hq => List.mem_append_left _ hq), ?_⟩
      have hans : @decide (r₂ a b) (Classical.propDecidable _) =
          @decide (r₁ a b) (Classical.propDecidable _) :=
        decide_eq_decide.mpr
          (hagree₂.iff (List.mem_append_right _ (List.mem_singleton_self _))).symm
      rw [FreeM.bind_eq_bind, LEQuery.queriedPairs_liftBind, LEQuery.oracleOf_le, hans]
      simpa only [List.append_assoc, List.singleton_append] using hinv₂

/-- **Kislitsyn's exact lower bound for the second smallest element** [Kislitsyn][Kislitsyn1964],
[Knuth][Knuth1998] (Section 5.3.3, Theorem S): for every correct rank-`1` selection algorithm and
every list `xs` of `n` distinct elements, some linear-order oracle forces at least
`n + ⌈log₂ n⌉ - 2` comparisons. -/
theorem IsRankAlg.exists_secondMin_le_countQueries {alg : List α → FreeM (LEQuery α) (Option α)}
    (halg : IsRankAlg 1 alg) {xs : List α} (hxs : xs.Nodup) :
    ∃ f : α → α → Bool, IsLinearOrder α (fun a b => f a b = true) ∧
      xs.length + Nat.clog 2 xs.length - 2 ≤ (alg xs).countQueries (LEQuery.oracleOf f) := by
  classical
  set S : Finset α := xs.toFinset
  obtain ⟨r₀, hr₀, hinit₀⟩ := exists_linearOrder_initialSegment S
  have hinv₀ : AdvInv S [] r₀ (fun _ => 1) :=
    ⟨hr₀, hinit₀, fun _ _ => by simp, by simp, fun _ _ => Nat.one_le_two_pow⟩
  obtain ⟨r, w, -, hinv⟩ := exists_adv_run S (alg xs) [] r₀ (fun _ => 1) hinv₀
  have : IsLinearOrder α r := hinv.lin
  set f : α → α → Bool := fun a b => @decide (r a b) (Classical.propDecidable _)
  have hfr : (fun a b => f a b = true) = r := by funext a b; simp [f]
  refine ⟨f, hfr.symm ▸ hinv.lin, ?_⟩
  rcases Nat.lt_or_ge xs.length 2 with hlt | hge
  · have : xs.length + Nat.clog 2 xs.length - 2 = 0 := by
      have hclog : Nat.clog 2 xs.length = 0 := Nat.clog_of_right_le_one (by omega) 2
      omega
    omega
  set oracle : {ι : Type} → LEQuery α ι → ι := LEQuery.oracleOf f
  have horacle (a b : α) : oracle (.le a b) = decide (r a b) := rfl
  set Q : List (α × α) := LEQuery.queriedPairs oracle (alg xs)
  rw [List.nil_append] at hinv
  obtain ⟨y, hy_eval, hy_os⟩ := halg.correct r oracle horacle xs hxs (by omega)
  -- Extract the unique element `m ∈ S` strictly below `y`, which is the minimum of `S` under `r`.
  have hlt_card : (S.filter fun x => r x y ∧ x ≠ y).card = 1 :=
    card_filter_lt_eq_of_isOrderStatistic hxs hy_os
  obtain ⟨m, hm_eq⟩ := Finset.card_eq_one.mp hlt_card
  have hm_mem : m ∈ S.filter fun x => r x y ∧ x ≠ y := by
    rw [hm_eq]; exact Finset.mem_singleton_self m
  obtain ⟨hmS, hmy, hne_my⟩ := Finset.mem_filter.mp hm_mem
  have hm_min : ∀ x ∈ S, r m x := by
    intro x hxS
    by_cases hxy : r x y ∧ x ≠ y
    · have : x ∈ ({m} : Finset α) := hm_eq ▸ Finset.mem_filter.mpr ⟨hxS, hxy⟩
      rw [Finset.mem_singleton.mp this]
      exact refl_of r m
    · have hyx : r y x := by
        by_contra h
        exact hxy ⟨(total_of r x y).resolve_right h, fun h' => h (h' ▸ refl_of r y)⟩
      exact _root_.trans hmy hyx
  -- Step 1: every `x ∈ S \ {m}` must be `FoundAbove r Q x`, else moving `x` to bottom breaks `y`.
  have hfound_all : ∀ x ∈ S, x ≠ m → FoundAbove r Q x := by
    intro x hxS hxm
    by_contra hnot
    have := isLinearOrder_moveToBot r x
    obtain ⟨y', hy'_eval, hy'_os⟩ := halg.correct (moveToBot r x)
      (LEQuery.oracleOf fun a b => decide (moveToBot r x a b)) (fun _ _ => rfl) xs hxs (by omega)
    rw [eval_moveToBot_eq oracle horacle (alg xs) hnot, hy_eval, Option.some.injEq] at hy'_eval
    subst hy'_eval
    have hcard' : (S.filter fun z => moveToBot r x z y ∧ z ≠ y).card = 1 :=
      card_filter_lt_eq_of_isOrderStatistic hxs hy'_os
    by_cases hxy : x = y
    · subst hxy
      -- Now `x` is at the bottom of `moveToBot r x`, so `0` elements are strictly below `x`.
      have hempty : (S.filter fun z => moveToBot r x z x ∧ z ≠ x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro z _ ⟨hzy, hne⟩
        exact (moveToBot_iff.mp hzy).elim hne fun h => h.1 rfl
      rw [hempty, Finset.card_empty] at hcard'
      omega
    · -- Both `x` and `m` are strictly below `y` under `moveToBot r x`, giving `≥ 2` elements `< y`.
      have hsub : {x, m} ⊆ S.filter fun z => moveToBot r x z y ∧ z ≠ y := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hxS, moveToBot_bot r z y, hxy⟩
        · exact Finset.mem_filter.mpr ⟨hmS, moveToBot_iff.mpr (Or.inr ⟨Ne.symm hxy, hmy⟩), hne_my⟩
      have htwo : 2 ≤ (S.filter fun z => moveToBot r x z y ∧ z ≠ y).card := by
        calc 2 = ({x, m} : Finset α).card := (Finset.card_pair hxm).symm
          _ ≤ _ := Finset.card_le_card hsub
      omega
  -- Step 2: deduce `Nat.clog 2 n ≤ (beaten S r Q m).card` from the adversary weight invariant.
  have hwm : w m = S.card := by
    have hzero : ∀ x ∈ S, x ≠ m → w x = 0 := fun x hx hxm =>
      (hinv.zero_iff x hx).mpr (hfound_all x hx hxm)
    have hsum : ∑ x ∈ S, w x = w m := Finset.sum_eq_single m hzero fun h => absurd hmS h
    rw [← hsum, hinv.sum_eq]
  have hclog_le : Nat.clog 2 xs.length ≤ (beaten S r Q m).card := by
    have hpow : xs.length ≤ 2 ^ (beaten S r Q m).card := by
      have hlen : S.card = xs.length := List.toFinset_card_of_nodup hxs
      rw [← hlen, ← hwm]
      exact hinv.pow_bound m hmS
    exact Nat.clog_le_of_le_pow hpow
  -- Step 3: every `x ∈ S \ {m, y}` must lose to some element strictly above `m`.
  have hfound_above_m : ∀ x ∈ S, x ≠ m → x ≠ y → FoundAboveAboveMin r m Q x := by
    intro x hxS hxm hxy
    by_contra hnot
    have := isLinearOrder_moveJustAbove r m x
    have hagree := agree_moveJustAbove (hm_min x hxS) hxm.symm hnot
    obtain ⟨y', hy'_eval, hy'_os⟩ := halg.correct (moveJustAbove r m x)
      (LEQuery.oracleOf fun a b => decide (moveJustAbove r m x a b)) (fun _ _ => rfl) xs hxs
      (by omega)
    have heval_eq : (alg xs).eval (LEQuery.oracleOf fun a b => decide (moveJustAbove r m x a b)) =
        (alg xs).eval oracle :=
      LEQuery.eval_eq_of_agree oracle _ (alg xs) fun a b hab => by
        simp [horacle, hagree a b hab]
    rw [heval_eq, hy_eval, Option.some.injEq] at hy'_eval
    subst hy'_eval
    -- Under `moveJustAbove r m x`, both `m` and `x` lie strictly below `y`, contradicting
    -- `card_filter_lt_eq_of_isOrderStatistic = 1`.
    have hcard' : (S.filter fun z => moveJustAbove r m x z y ∧ z ≠ y).card = 1 :=
      card_filter_lt_eq_of_isOrderStatistic hxs hy'_os
    have hsub : {m, x} ⊆ S.filter fun z => moveJustAbove r m x z y ∧ z ≠ y := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · refine Finset.mem_filter.mpr ⟨hmS, ?_, hne_my⟩
        exact Or.inr ⟨hxm.symm, Or.inr ⟨hxy.symm, hmy⟩⟩
      · refine Finset.mem_filter.mpr ⟨hxS, ?_, hxy⟩
        exact Or.inl ⟨rfl, Or.inr fun hym => hne_my (antisymm hmy hym)⟩
    have htwo : 2 ≤ (S.filter fun z => moveJustAbove r m x z y ∧ z ≠ y).card := by
      calc 2 = ({m, x} : Finset α).card := (Finset.card_pair hxm.symm).symm
        _ ≤ _ := Finset.card_le_card hsub
    omega
  -- Step 4: partition `Q.toFinset` into comparisons won by `≤ m` vs. won by `> m`.
  let loser : α × α → α := fun ab => if r ab.1 ab.2 then ab.2 else ab.1
  let Q₀ : Finset (α × α) := Q.toFinset.filter fun ab =>
    ab.1 ≠ ab.2 ∧ (if r ab.1 ab.2 then r ab.1 m else r ab.2 m)
  let Q₁ : Finset (α × α) := Q.toFinset.filter fun ab =>
    ab.1 ≠ ab.2 ∧ (if r ab.1 ab.2 then ¬ r ab.1 m else ¬ r ab.2 m)
  have hdisj : Disjoint Q₀ Q₁ := by
    rw [Finset.disjoint_filter]
    intro ab _ ⟨_, h0⟩ ⟨_, h1⟩
    split_ifs at h0 h1 <;> exact h1 h0
  have hbeaten_sub : beaten S r Q m ⊆ Q₀.image loser := by
    intro u hu
    simp only [beaten, Finset.mem_filter] at hu
    obtain ⟨_, hne, a, b, hab, hrel⟩ := hu
    rcases hrel with ⟨ha, hb, hmu⟩ | ⟨ha, hb, hum⟩
    · refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr hab, ha.symm ▸ hb.symm ▸ hne.symm, ?_⟩, ?_⟩
      · rw [ha, hb]; simp [hmu, refl_of r]
      · rw [ha, hb]; simp [loser, hmu]
    · refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr hab, ha.symm ▸ hb.symm ▸ hne, ?_⟩, ?_⟩
      · rw [ha, hb]; simp [hum, refl_of r]
      · rw [ha, hb]; simp [loser, hum]
  have hrest_sub : (S.erase m).erase y ⊆ Q₁.image loser := by
    intro x hx
    obtain ⟨hxy, hx'⟩ := Finset.mem_erase.mp hx
    obtain ⟨hxm, hxS⟩ := Finset.mem_erase.mp hx'
    obtain ⟨a, b, hab, hne, hrel⟩ := hfound_above_m x hxS hxm hxy
    refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr hab, hne, ?_⟩, ?_⟩
    · rcases hrel with ⟨rfl, hrab, hnam⟩ | ⟨rfl, hrab, hnbm⟩
      · simp [hrab, hnam]
      · simp [hrab, hnbm]
    · rcases hrel with ⟨rfl, hrab, _⟩ | ⟨rfl, hrab, _⟩
      · simp [loser, hrab]
      · simp [loser, hrab]
  have hQ0 : (beaten S r Q m).card ≤ Q₀.card :=
    (Finset.card_le_card hbeaten_sub).trans Finset.card_image_le
  have hQ1 : xs.length - 2 ≤ Q₁.card := by
    have hcard : ((S.erase m).erase y).card = xs.length - 2 := by
      have hy_in : y ∈ S.erase m :=
        Finset.mem_erase.mpr ⟨hne_my.symm, List.mem_toFinset.mpr hy_os.mem⟩
      rw [Finset.card_erase_of_mem hy_in, Finset.card_erase_of_mem hmS,
        List.toFinset_card_of_nodup hxs]
      omega
    rw [← hcard]
    exact (Finset.card_le_card hrest_sub).trans Finset.card_image_le
  have hQ_tot : Q₀.card + Q₁.card ≤ (alg xs).countQueries (LEQuery.oracleOf f) := by
    calc Q₀.card + Q₁.card = (Q₀ ∪ Q₁).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ Q.toFinset.card := Finset.card_le_card (Finset.union_subset
            (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      _ ≤ Q.length := List.toFinset_card_le Q
      _ = (alg xs).countQueries oracle := LEQuery.length_queriedPairs oracle (alg xs)
  omega

/-- **Kislitsyn's lower bound as a `Cslib.Query.LowerBound`**: on an infinite type, every correct
rank-`1` selection algorithm makes at least `n + ⌈log₂ n⌉ - 2` comparisons on some list of length
`n`. -/
theorem IsRankAlg.secondMin_lowerBound_infinite [Infinite α]
    {alg : List α → FreeM (LEQuery α) (Option α)} (halg : IsRankAlg 1 alg) :
    LowerBound alg List.length (fun n => n + Nat.clog 2 n - 2) := by
  intro n
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq α n
  have hlen : s.toList.length = n := by rw [Finset.length_toList, hs]
  obtain ⟨f, -, h⟩ := halg.exists_secondMin_le_countQueries s.nodup_toList
  exact ⟨s.toList, hlen.le, LEQuery.oracleOf f, hlen ▸ h⟩

/-- **Exact optimality of `findSecondMin`**: on every list of distinct elements, any correct
rank-`1` selection algorithm makes, against some linear-order oracle, at least as many comparisons
as `findSecondMin` makes against any oracle. -/
theorem IsRankAlg.exists_countQueries_findSecondMin_le
    {alg : List α → FreeM (LEQuery α) (Option α)} (halg : IsRankAlg 1 alg)
    {xs : List α} (hxs : xs.Nodup) (oracle : {ι : Type} → LEQuery α ι → ι) :
    ∃ f : α → α → Bool, IsLinearOrder α (fun a b => f a b = true) ∧
      (findSecondMin xs).countQueries oracle ≤ (alg xs).countQueries (LEQuery.oracleOf f) := by
  obtain ⟨f, hf, h⟩ := halg.exists_secondMin_le_countQueries hxs
  exact ⟨f, hf, (countQueries_findSecondMin_le oracle xs).trans h⟩

end SecondMinLowerBound

end Cslib.Query
