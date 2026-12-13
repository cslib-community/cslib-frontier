/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Antichain
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Order.PiLex
import Mathlib.Tactic.FinCases

/-!
# Pareto Dominance, Non-Dominated Sorting Ranks, and Ordinal Rank Matrices

Order-theoretic foundations of multi-objective Pareto dominance (minimization convention),
non-dominated front decomposition (0-indexed Pareto ranking), and dominance-preserving
coordinate-sorting permutation families (ordinal rank matrices) over partially and linearly ordered
objective spaces [Kung, Luccio and Preparata][KungLuccioPreparata1975],
[Deb et al.][DebPratapAgarwalMeyarivan2002], [Jensen][Jensen2003].

## Main definitions

* `Cslib.Algorithms.Sorting.NonDominated.ParetoDom`: weak-all / distinct Pareto dominance
  `(∀ k, y k ≤ z k) ∧ y ≠ z` (agreeing with the `Pi` strict order `y < z` over any `PartialOrder`).
* `Cslib.Algorithms.Sorting.NonDominated.MutuallyNonDom`: mutual non-dominance of two vectors.
* `Cslib.Algorithms.Sorting.NonDominated.IsParetoFront`: mutual non-dominance on a subset of
  population indices (an antichain of objective vectors under `ParetoDom`).
* `Cslib.Algorithms.Sorting.NonDominated.IsParetoOptimal`: absence of a dominating solution in the
  population.
* `Cslib.Algorithms.Sorting.NonDominated.predSet`: set of dominating solutions of `i` in `S`.
* `Cslib.Algorithms.Sorting.NonDominated.paretoRank`: 0-indexed non-dominated front rank, defined
  as longest-chain height in the finite dominance poset.
* `Cslib.Algorithms.Sorting.NonDominated.IsValidPermMatrix`: family of coordinate-sorting
  permutations `P : Fin M → Equiv.Perm (Fin N)` preserving `ParetoDom`.
* `Cslib.Algorithms.Sorting.NonDominated.ordRankMatrix`: inverse permutation matrix
  `ordRankMatrix P k i = (P k).symm i` giving each solution's 0-indexed ordinal rank in objective
  `k`.

## Main results

* `Cslib.Algorithms.Sorting.NonDominated.paretoDom_iff_lt`,
  `Cslib.Algorithms.Sorting.NonDominated.paretoDom_iff_le_and_exists_lt`,
  `Cslib.Algorithms.Sorting.NonDominated.paretoDom_isStrictOrder`: agreement with the product
  strict partial order over any `PartialOrder`.
* `Cslib.Algorithms.Sorting.NonDominated.paretoRank_eq_zero_iff`,
  `Cslib.Algorithms.Sorting.NonDominated.paretoRank_lt_of_paretoDom`,
  `Cslib.Algorithms.Sorting.NonDominated.exists_pred_of_paretoRank_succ`,
  `Cslib.Algorithms.Sorting.NonDominated.paretoRank_lt_card`,
  `Cslib.Algorithms.Sorting.NonDominated.isParetoFront_filter_paretoRank_eq`,
  `Cslib.Algorithms.Sorting.NonDominated.paretoRank_unique`: characterization, front partition,
  cardinality bound, and axiomatic uniqueness of 0-indexed non-dominated sorting ranks.
* `Cslib.Algorithms.Sorting.NonDominated.exists_validPermMatrix`: every finite population over a
  `LinearOrder` admits a dominance-preserving coordinate-sorting permutation matrix via
  lexicographic sorting on objective `0` and iterative stable sorting on objectives `1, …, M - 1`.
* `Cslib.Algorithms.Sorting.NonDominated.paretoDom_iff_forall_ordRank_lt_of_injective`,
  `Cslib.Algorithms.Sorting.NonDominated.paretoDom_iff_forall_ordRank_lt_and_ne`: reduction of
  Pareto dominance over arbitrary ordered values to strict coordinatewise ordinal-rank comparison.
* `Cslib.Algorithms.Sorting.NonDominated.exists_sorted_not_dom_pres`: coordinate sorting without
  tie-breaking stability need not preserve `ParetoDom`.

## References

* [H. T. Kung, F. Luccio, F. P. Preparata, *On Finding the Maxima of a Set of
  Vectors*][KungLuccioPreparata1975]
* [K. Deb, A. Pratap, S. Agarwal, T. Meyarivan, *A Fast and Elitist Multiobjective Genetic
  Algorithm: NSGA-II*][DebPratapAgarwalMeyarivan2002]
* [M. T. Jensen, *Reducing the Run-Time Complexity of Multiobjective EAs: The NSGA-II and Other
  Algorithms*][Jensen2003]
-/

public section

namespace Cslib.Algorithms.Sorting.NonDominated

/-! ### Pareto dominance and non-dominated fronts -/

/-- Pareto dominance (minimization): `y` is coordinatewise at most `z` and `y ≠ z`
[Kung, Luccio and Preparata][KungLuccioPreparata1975],
[Deb et al.][DebPratapAgarwalMeyarivan2002]. -/
@[expose] def ParetoDom {α : Type*} [LE α] {M : ℕ} (y z : Fin M → α) : Prop :=
  (∀ k : Fin M, y k ≤ z k) ∧ y ≠ z

/-- Mutual non-dominance: neither `y` dominates `z` nor `z` dominates `y`. -/
@[expose] def MutuallyNonDom {α : Type*} [LE α] {M : ℕ} (y z : Fin M → α) : Prop :=
  ¬ ParetoDom y z ∧ ¬ ParetoDom z y

/-- A subset `F` of population indices is a *Pareto front* if its elements are pairwise mutually
non-dominated [Deb et al.][DebPratapAgarwalMeyarivan2002]. -/
@[expose] def IsParetoFront {α : Type*} [LE α] {N M : ℕ}
    (S : Fin N → Fin M → α) (F : Finset (Fin N)) : Prop :=
  ∀ i ∈ F, ∀ j ∈ F, MutuallyNonDom (S i) (S j)

/-- A solution `i` is *Pareto optimal* (non-dominated) in population `S` if no solution in `S`
dominates it [Kung, Luccio and Preparata][KungLuccioPreparata1975]. -/
@[expose] def IsParetoOptimal {α : Type*} [LE α] {N M : ℕ}
    (S : Fin N → Fin M → α) (i : Fin N) : Prop :=
  ∀ j : Fin N, ¬ ParetoDom (S j) (S i)

/-- Pareto dominance is irreflexive. -/
theorem paretoDom_irrefl {α : Type*} [LE α] {M : ℕ} (y : Fin M → α) : ¬ ParetoDom y y :=
  fun h => h.2 rfl

/-- Over a partial order, `ParetoDom y z` agrees with the coordinatewise `Pi` strict order
`y < z`. -/
theorem paretoDom_iff_lt {α : Type*} [PartialOrder α] {M : ℕ} {y z : Fin M → α} :
    ParetoDom y z ↔ y < z := by
  rw [ParetoDom, lt_iff_le_and_ne, Pi.le_def]

/-- Over a partial order, Pareto dominance is equivalent to coordinatewise `≤` together with
strict inequality in at least one objective coordinate. -/
theorem paretoDom_iff_le_and_exists_lt {α : Type*} [PartialOrder α] {M : ℕ} {y z : Fin M → α} :
    ParetoDom y z ↔ y ≤ z ∧ ∃ k : Fin M, y k < z k := by
  rw [paretoDom_iff_lt, Pi.lt_def]

/-- Pareto dominance is transitive over any partial order. -/
theorem paretoDom_trans {α : Type*} [PartialOrder α] {M : ℕ} {x y z : Fin M → α}
    (hxy : ParetoDom x y) (hyz : ParetoDom y z) : ParetoDom x z :=
  paretoDom_iff_lt.mpr (lt_trans (paretoDom_iff_lt.mp hxy) (paretoDom_iff_lt.mp hyz))

/-- Pareto dominance is a strict partial order over any partial order. -/
theorem paretoDom_isStrictOrder {α : Type*} [PartialOrder α] {M : ℕ} :
    IsStrictOrder (Fin M → α) ParetoDom where
  irrefl := paretoDom_irrefl
  trans _ _ _ := paretoDom_trans

/-- `MutuallyNonDom` is symmetric. -/
theorem MutuallyNonDom.symm {α : Type*} [LE α] {M : ℕ} {y z : Fin M → α}
    (h : MutuallyNonDom y z) : MutuallyNonDom z y :=
  ⟨h.2, h.1⟩

/-- `IsParetoFront S F` holds iff `F` is an antichain under pulled-back `ParetoDom`. -/
theorem isParetoFront_iff_isAntichain {α : Type*} [LE α] {N M : ℕ}
    (S : Fin N → Fin M → α) (F : Finset (Fin N)) :
    IsParetoFront S F ↔ IsAntichain (fun i j => ParetoDom (S i) (S j)) (F : Set (Fin N)) := by
  constructor
  · intro h i hi j hj _
    exact (h i hi j hj).1
  · intro h i hi j hj
    by_cases hij : i = j
    · subst hij; exact ⟨paretoDom_irrefl _, paretoDom_irrefl _⟩
    · exact ⟨h hi hj hij, h hj hi (Ne.symm hij)⟩

/-! ### Non-dominated front decomposition (0-indexed Pareto rank) -/

open Classical in
/-- Predecessor set `{j | ParetoDom (S j) (S i)}` of dominating solutions of `i` in `S`. -/
noncomputable def predSet {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun j => ParetoDom (S j) (S i)

/-- Membership in `predSet S i` is exact dominance `ParetoDom (S j) (S i)`. -/
@[simp]
theorem mem_predSet_iff {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) {i j : Fin N} :
    j ∈ predSet S i ↔ ParetoDom (S j) (S i) := by
  simp [predSet]

/-- Strict dominance implies strict inclusion of predecessor sets. -/
theorem predSet_ssubset_of_paretoDom {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) {i j : Fin N} (h : ParetoDom (S j) (S i)) :
    predSet S j ⊂ predSet S i := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun u hu => ?_, fun heq => ?_⟩
  · exact (mem_predSet_iff S).mpr (paretoDom_trans ((mem_predSet_iff S).mp hu) h)
  · have hj : j ∈ predSet S j := heq.symm ▸ (mem_predSet_iff S).mpr h
    exact paretoDom_irrefl (S j) ((mem_predSet_iff S).mp hj)

/-- Predecessor-set cardinality strictly decreases along `ParetoDom`. -/
private theorem predSet_card_lt_of_paretoDom {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) {i j : Fin N} (h : ParetoDom (S j) (S i)) :
    (predSet S j).card < (predSet S i).card :=
  Finset.card_lt_card (predSet_ssubset_of_paretoDom S h)

/-- 0-indexed non-dominated front rank: `0` for Pareto-optimal solutions, and
`1 + max {paretoRank S j | ParetoDom (S j) (S i)}` otherwise
[Deb et al.][DebPratapAgarwalMeyarivan2002], [Jensen][Jensen2003]. -/
noncomputable def paretoRank {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (i : Fin N) : ℕ :=
  (predSet S i).sup fun j =>
    if h : j ∈ predSet S i then
      have : (predSet S j).card < (predSet S i).card :=
        predSet_card_lt_of_paretoDom S ((mem_predSet_iff S).mp h)
      paretoRank S j + 1
    else 0
termination_by (predSet S i).card

/-- Unfolding recurrence `paretoRank S i = (predSet S i).sup (fun j => paretoRank S j + 1)`. -/
theorem paretoRank_eq_sup {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (i : Fin N) :
    paretoRank S i = (predSet S i).sup fun j => paretoRank S j + 1 := by
  rw [paretoRank]
  exact Finset.sup_congr rfl fun _ hj => dite_eq_left hj

/-- A solution has `paretoRank S i = 0` iff it is Pareto optimal in `S`. -/
theorem paretoRank_eq_zero_iff {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (i : Fin N) :
    paretoRank S i = 0 ↔ IsParetoOptimal S i := by
  rw [paretoRank_eq_sup]
  constructor
  · intro h j hj
    have hle := Finset.le_sup (f := fun k => paretoRank S k + 1) ((mem_predSet_iff S).mpr hj)
    omega
  · intro h
    have hempty : predSet S i = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj =>
      h j ((mem_predSet_iff S).mp hj)
    simp [hempty]

/-- Pareto rank strictly increases along `ParetoDom`. -/
theorem paretoRank_lt_of_paretoDom {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) {i j : Fin N} (h : ParetoDom (S j) (S i)) :
    paretoRank S j < paretoRank S i := by
  rw [paretoRank_eq_sup S i]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    (Finset.le_sup (f := fun k => paretoRank S k + 1) ((mem_predSet_iff S).mpr h))

/-- Every solution of rank `r + 1` is dominated by some solution of rank `r`. -/
theorem exists_pred_of_paretoRank_succ {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) {i : Fin N} {r : ℕ} (h : paretoRank S i = r + 1) :
    ∃ j : Fin N, ParetoDom (S j) (S i) ∧ paretoRank S j = r := by
  have hne : (predSet S i).Nonempty := Finset.ne_empty_iff_nonempty.mp fun he => by
    rw [paretoRank_eq_sup, he] at h; simp at h
  obtain ⟨j, hj_mem, hj_sup⟩ :=
    Finset.exists_mem_eq_sup (predSet S i) hne fun j => paretoRank S j + 1
  rw [← paretoRank_eq_sup, h] at hj_sup
  exact ⟨j, (mem_predSet_iff S).mp hj_mem, by omega⟩

/-- The Pareto rank of every solution is bounded by its number of dominators, and in particular is
strictly smaller than the population size `N`. -/
theorem paretoRank_le_card_predSet {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (i : Fin N) :
    paretoRank S i ≤ (predSet S i).card := by
  rw [paretoRank_eq_sup]
  refine Finset.sup_le fun j hj => ?_
  have hlt := predSet_card_lt_of_paretoDom S ((mem_predSet_iff S).mp hj)
  have ih := paretoRank_le_card_predSet S j
  omega
termination_by (predSet S i).card

/-- Every solution in an `N`-element population has `paretoRank S i < N`. -/
theorem paretoRank_lt_card {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (i : Fin N) :
    paretoRank S i < N := by
  refine (paretoRank_le_card_predSet S i).trans_lt ?_
  have hss : predSet S i ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_univ _, fun he =>
      paretoDom_irrefl (S i) ((mem_predSet_iff S).mp (he.symm ▸ Finset.mem_univ i))⟩
  simpa using Finset.card_lt_card hss

open Classical in
/-- Every rank level set `{i | paretoRank S i = r}` is a Pareto front
[Deb et al.][DebPratapAgarwalMeyarivan2002]. -/
theorem isParetoFront_filter_paretoRank_eq {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (r : ℕ) :
    IsParetoFront S (Finset.univ.filter fun i => paretoRank S i = r) := by
  intro i hi j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  exact ⟨fun h => by have := paretoRank_lt_of_paretoDom S h; omega,
    fun h => by have := paretoRank_lt_of_paretoDom S h; omega⟩

/-- **Axiomatic uniqueness of non-dominated front ranking:** any rank assignment `f : Fin N → ℕ`
that strictly increases along `ParetoDom` and supplies a rank-`r` dominator for every rank-`(r + 1)`
solution coincides with `paretoRank S`. -/
theorem paretoRank_unique {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (f : Fin N → ℕ)
    (hmono : ∀ i j : Fin N, ParetoDom (S j) (S i) → f j < f i)
    (hpred : ∀ (i : Fin N) (r : ℕ), f i = r + 1 →
      ∃ j : Fin N, ParetoDom (S j) (S i) ∧ f j = r) :
    f = paretoRank S := by
  funext i
  suffices h : ∀ (c : ℕ) (x : Fin N), (predSet S x).card = c → f x = paretoRank S x from
    h (predSet S i).card i rfl
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro x hcx
    apply le_antisymm
    · cases hfx : f x with
      | zero => exact Nat.zero_le _
      | succ r =>
        obtain ⟨j, hdom, hfj⟩ := hpred x r hfx
        have heq := ih _ (hcx ▸ predSet_card_lt_of_paretoDom S hdom) j rfl
        have hlt := paretoRank_lt_of_paretoDom S hdom
        omega
    · rw [paretoRank_eq_sup]
      refine Finset.sup_le fun j hj => ?_
      have hdom := (mem_predSet_iff S).mp hj
      have heq := ih _ (hcx ▸ predSet_card_lt_of_paretoDom S hdom) j rfl
      have hlt := hmono x j hdom
      omega

/-! ### Iterative stable sorting and ordinal rank matrices -/

/-- Column-`k` strict total order produced by lexicographic sorting (`Pi.Lex`) on objective `0`
(with index tie-breaking for duplicate vectors) followed by iterative stable sorting on objectives
`1, …, M - 1`. -/
private def colOrderLT {α : Type*} [LT α] {N M : ℕ} (S : Fin N → Fin M → α) :
    ℕ → Fin N → Fin N → Prop
  | 0, i, j => toLex (S i) < toLex (S j) ∨ (S i = S j ∧ i < j)
  | k + 1, i, j =>
      if hk : k + 1 < M then
        S i ⟨k + 1, hk⟩ < S j ⟨k + 1, hk⟩ ∨
          (S i ⟨k + 1, hk⟩ = S j ⟨k + 1, hk⟩ ∧ colOrderLT S k i j)
      else i < j

private theorem colOrderLT_irrefl {α : Type*} [Preorder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (k : ℕ) (i : Fin N) :
    ¬ colOrderLT S k i i := by
  induction k with
  | zero =>
    rintro (⟨_, _, hl⟩ | ⟨_, hi⟩)
    · exact lt_irrefl _ hl
    · exact lt_irrefl _ hi
  | succ k ih =>
    simp only [colOrderLT]
    split_ifs
    · rintro (h | ⟨_, h⟩)
      · exact lt_irrefl _ h
      · exact ih h
    · exact lt_irrefl _

private theorem colOrderLT_trans {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (k : ℕ) {a b c : Fin N}
    (hab : colOrderLT S k a b) (hbc : colOrderLT S k b c) :
    colOrderLT S k a c := by
  induction k with
  | zero =>
    rcases hab with hab_lex | ⟨hab_eq, hab_lt⟩ <;>
    rcases hbc with hbc_lex | ⟨hbc_eq, hbc_lt⟩
    · exact Or.inl (lt_trans hab_lex hbc_lex)
    · exact Or.inl (hbc_eq ▸ hab_lex)
    · exact Or.inl (hab_eq ▸ hbc_lex)
    · exact Or.inr ⟨hab_eq.trans hbc_eq, lt_trans hab_lt hbc_lt⟩
  | succ k ih =>
    by_cases hk : k + 1 < M
    · simp only [colOrderLT, dite_eq_left hk] at hab hbc ⊢
      rcases hab with hab_lt | ⟨hab_eq, hab_rec⟩ <;>
      rcases hbc with hbc_lt | ⟨hbc_eq, hbc_rec⟩
      · exact Or.inl (lt_trans hab_lt hbc_lt)
      · exact Or.inl (hbc_eq ▸ hab_lt)
      · exact Or.inl (hab_eq ▸ hbc_lt)
      · exact Or.inr ⟨hab_eq.trans hbc_eq, ih hab_rec hbc_rec⟩
    · simp only [colOrderLT, dite_eq_right hk] at hab hbc ⊢
      exact lt_trans hab hbc

private theorem colOrderLT_trichotomous {α : Type*} [LinearOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (k : ℕ) (i j : Fin N) :
    colOrderLT S k i j ∨ i = j ∨ colOrderLT S k j i := by
  induction k with
  | zero =>
    rcases lt_trichotomy (toLex (S i)) (toLex (S j)) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · have hS : S i = S j := congrArg ofLex heq
      rcases lt_trichotomy i j with h | rfl | h
      · exact Or.inl (Or.inr ⟨hS, h⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨hS.symm, h⟩))
    · exact Or.inr (Or.inr (Or.inl hgt))
  | succ k ih =>
    simp only [colOrderLT]
    split_ifs with hk
    · rcases lt_trichotomy (S i ⟨k + 1, hk⟩) (S j ⟨k + 1, hk⟩) with hlt | heq | hgt
      · exact Or.inl (Or.inl hlt)
      · rcases ih with h | h | h
        · exact Or.inl (Or.inr ⟨heq, h⟩)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, h⟩))
      · exact Or.inr (Or.inr (Or.inl hgt))
    · exact lt_trichotomy i j

private theorem colOrderLT_sorted {α : Type*} [Preorder α] {N M : ℕ}
    (S : Fin N → Fin M → α) {k : ℕ} (hk : k < M) {i j : Fin N}
    (h : colOrderLT S k i j) :
    S i ⟨k, hk⟩ ≤ S j ⟨k, hk⟩ := by
  cases k with
  | zero =>
    rcases h with ⟨l, hl_eq, hl_lt⟩ | ⟨heq, _⟩
    · rcases Nat.eq_zero_or_pos l.val with h0 | hpos
      · exact (Fin.ext h0 : l = ⟨0, hk⟩) ▸ le_of_lt hl_lt
      · exact le_of_eq (hl_eq ⟨0, hk⟩ hpos)
    · exact le_of_eq (congrFun heq _)
  | succ k' =>
    simp only [colOrderLT, dite_eq_left hk] at h
    exact h.elim le_of_lt fun h' => le_of_eq h'.1

private theorem colOrderLT_dom_pres {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) {k : ℕ} (hk : k < M) {i j : Fin N}
    (h : ParetoDom (S i) (S j)) :
    colOrderLT S k i j := by
  induction k with
  | zero =>
    exact Or.inl ((Pi.toLex_monotone.strictMono_of_injective toLex.injective)
      (paretoDom_iff_lt.mp h))
  | succ k ih =>
    simp only [colOrderLT, dite_eq_left hk]
    rcases lt_or_eq_of_le (h.1 ⟨k + 1, hk⟩) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, ih (Nat.lt_of_succ_lt hk)⟩

/-- Every strict total order on a finite type of cardinality `N` is represented by a sorting
equivalence `e : Fin N ≃ ι` with `e.symm i < e.symm j ↔ lt i j`. -/
private theorem exists_equiv_of_isStrictTotalOrder {ι : Type*} [Fintype ι] {N : ℕ}
    (hN : Fintype.card ι = N) (lt : ι → ι → Prop) [IsStrictTotalOrder ι lt] :
    ∃ e : Fin N ≃ ι, ∀ i j : ι, e.symm i < e.symm j ↔ lt i j := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO lt
  let e : Fin N ≃o (Finset.univ : Finset ι) :=
    Finset.univ.orderIsoOfFin (by simpa using hN)
  exact ⟨e.toEquiv.trans (Equiv.subtypeUnivEquiv Finset.mem_univ), fun _ _ => e.symm.lt_iff_lt⟩

/-- A valid (dominance-preserving) coordinate-sorting permutation matrix `P` for population `S`:
each column `P k` sorts solutions non-decreasingly in objective `k` and places every dominator
strictly before every solution it dominates [Jensen][Jensen2003]. -/
structure IsValidPermMatrix {α : Type*} [LE α] {N M : ℕ}
    (S : Fin N → Fin M → α) (P : Fin M → Equiv.Perm (Fin N)) : Prop where
  /-- Each column `P k` is non-decreasing in objective `k`. -/
  sorted : ∀ (k : Fin M) (t₁ t₂ : Fin N), t₁ < t₂ → S (P k t₁) k ≤ S (P k t₂) k
  /-- Strict Pareto dominance is preserved by every column's inverse rank. -/
  dom_pres : ∀ (k : Fin M) (i j : Fin N),
    ParetoDom (S i) (S j) → (P k).symm i < (P k).symm j

/-- Ordinal rank matrix associated with permutation family `P`: `ordRankMatrix P k i = (P k).symm i`
is the 0-indexed position of solution `i` in column `k`. -/
@[expose] def ordRankMatrix {N M : ℕ} (P : Fin M → Equiv.Perm (Fin N)) :
    Fin M → Fin N → Fin N :=
  fun k => (P k).symm

/-- `ordRankMatrix P k` is a left inverse of `P k`. -/
@[simp]
theorem ordRankMatrix_apply_perm {N M : ℕ} (P : Fin M → Equiv.Perm (Fin N))
    (k : Fin M) (t : Fin N) :
    ordRankMatrix P k (P k t) = t :=
  (P k).symm_apply_apply t

/-- `ordRankMatrix P k` is a right inverse of `P k`. -/
@[simp]
theorem perm_apply_ordRankMatrix {N M : ℕ} (P : Fin M → Equiv.Perm (Fin N))
    (k : Fin M) (i : Fin N) :
    P k (ordRankMatrix P k i) = i :=
  (P k).apply_symm_apply i

/-- **Existence of dominance-preserving sorting permutations:** every finite population over a
`LinearOrder` admits a valid permutation matrix, obtained by lexicographic sorting on objective `0`
and iterative stable sorting on objectives `1, …, M - 1`
[Kung, Luccio and Preparata][KungLuccioPreparata1975], [Jensen][Jensen2003]. -/
theorem exists_validPermMatrix {α : Type*} [LinearOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) :
    ∃ P : Fin M → Equiv.Perm (Fin N), IsValidPermMatrix S P := by
  have hex : ∀ k : Fin M, ∃ p : Equiv.Perm (Fin N),
      ∀ i j : Fin N, p.symm i < p.symm j ↔ colOrderLT S k.val i j := fun k => by
    have : IsStrictTotalOrder (Fin N) (colOrderLT S k.val) :=
      { irrefl := colOrderLT_irrefl S k.val
        trans := fun _ _ _ => colOrderLT_trans S k.val
        trichotomous := fun a b h1 h2 =>
          ((colOrderLT_trichotomous S k.val a b).resolve_left h1).resolve_right h2 }
    exact exists_equiv_of_isStrictTotalOrder (Fintype.card_fin N) (colOrderLT S k.val)
  choose P hP using hex
  refine ⟨P, fun k t₁ t₂ ht => ?_,
    fun k i j hdom => (hP k i j).mpr (colOrderLT_dom_pres S k.isLt hdom)⟩
  exact colOrderLT_sorted S k.isLt ((hP k (P k t₁) (P k t₂)).mp (by simpa using ht))

/-- In any valid permutation matrix, the leading entry `P k 0` of every column is Pareto optimal. -/
theorem isParetoOptimal_perm_zero {α : Type*} [LE α] {N M : ℕ} (hN : 0 < N)
    (S : Fin N → Fin M → α) (P : Fin M → Equiv.Perm (Fin N))
    (hP : IsValidPermMatrix S P) (k : Fin M) :
    IsParetoOptimal S (P k ⟨0, hN⟩) := fun j hj => by
  have hlt := hP.dom_pres k j (P k ⟨0, hN⟩) hj
  rw [(P k).symm_apply_apply] at hlt
  exact Nat.not_lt_zero _ hlt

/-- Along any column `P k` of a valid permutation matrix, a later entry never dominates an earlier
entry (`t₁ < t₂ → ¬ ParetoDom (S (P k t₂)) (S (P k t₁))`). -/
theorem not_paretoDom_of_lt {α : Type*} [LE α] {N M : ℕ}
    (S : Fin N → Fin M → α) (P : Fin M → Equiv.Perm (Fin N))
    (hP : IsValidPermMatrix S P) (k : Fin M) {t₁ t₂ : Fin N} (ht : t₁ < t₂) :
    ¬ ParetoDom (S (P k t₂)) (S (P k t₁)) := fun h => by
  have hlt := hP.dom_pres k (P k t₂) (P k t₁) h
  simp only [Equiv.symm_apply_apply] at hlt
  exact lt_asymm ht hlt

/-- If `S i` dominates `S j`, then `i` precedes `j` in every objective's ordinal ranking. -/
theorem ordRankMatrix_lt_of_paretoDom {α : Type*} [LE α] {N M : ℕ}
    (S : Fin N → Fin M → α) (P : Fin M → Equiv.Perm (Fin N))
    (hP : IsValidPermMatrix S P) {i j : Fin N} (h : ParetoDom (S i) (S j)) (k : Fin M) :
    ordRankMatrix P k i < ordRankMatrix P k j :=
  hP.dom_pres k i j h

/-- If `j` precedes `i` in some objective's ordinal ranking, then `S i` does not dominate `S j`. -/
theorem not_paretoDom_of_ordRankMatrix_lt {α : Type*} [LE α] {N M : ℕ}
    (S : Fin N → Fin M → α) (P : Fin M → Equiv.Perm (Fin N))
    (hP : IsValidPermMatrix S P) {i j : Fin N} {k : Fin M}
    (h : ordRankMatrix P k j < ordRankMatrix P k i) :
    ¬ ParetoDom (S i) (S j) :=
  fun hdom => lt_asymm h (ordRankMatrix_lt_of_paretoDom S P hP hdom k)

/-- If the ordinal ranks of `i` and `j` cross between two objectives, then `S i` and `S j` are
mutually non-dominated. -/
theorem mutuallyNonDom_of_ordRankMatrix_cross {α : Type*} [LE α] {N M : ℕ}
    (S : Fin N → Fin M → α) (P : Fin M → Equiv.Perm (Fin N))
    (hP : IsValidPermMatrix S P) {i j : Fin N} {k₁ k₂ : Fin M}
    (h₁ : ordRankMatrix P k₁ j < ordRankMatrix P k₁ i)
    (h₂ : ordRankMatrix P k₂ i < ordRankMatrix P k₂ j) :
    MutuallyNonDom (S i) (S j) :=
  ⟨not_paretoDom_of_ordRankMatrix_lt S P hP h₁, not_paretoDom_of_ordRankMatrix_lt S P hP h₂⟩

/-- Strict coordinatewise ordinal-rank dominance implies coordinatewise `≤` on objective vectors. -/
private theorem le_of_forall_ordRankMatrix_lt {α : Type*} [LE α] {N M : ℕ}
    (S : Fin N → Fin M → α) (P : Fin M → Equiv.Perm (Fin N))
    (hP : IsValidPermMatrix S P) {i j : Fin N}
    (h : ∀ k : Fin M, ordRankMatrix P k i < ordRankMatrix P k j) :
    ∀ k : Fin M, S i k ≤ S j k := fun k => by
  simpa only [Equiv.apply_symm_apply] using hP.sorted k ((P k).symm i) ((P k).symm j) (h k)

/-- **Ordinal-rank characterization of Pareto dominance (distinct objective vectors):** when
`0 < M` and `S` is injective, `ParetoDom (S i) (S j)` holds iff `i` has strictly smaller ordinal
rank than `j` in every objective. -/
theorem paretoDom_iff_forall_ordRank_lt_of_injective {α : Type*} [LE α] {N M : ℕ} (hM : 0 < M)
    (S : Fin N → Fin M → α) (hS : Function.Injective S)
    (P : Fin M → Equiv.Perm (Fin N)) (hP : IsValidPermMatrix S P) (i j : Fin N) :
    ParetoDom (S i) (S j) ↔ ∀ k : Fin M, ordRankMatrix P k i < ordRankMatrix P k j :=
  ⟨ordRankMatrix_lt_of_paretoDom S P hP, fun h =>
    ⟨le_of_forall_ordRankMatrix_lt S P hP h, fun heq => lt_irrefl _ (hS heq ▸ h ⟨0, hM⟩)⟩⟩

/-- **Ordinal-rank characterization of Pareto dominance (general populations with duplicates):**
`ParetoDom (S i) (S j)` holds iff `i` has strictly smaller ordinal rank than `j` in every objective
and `S i ≠ S j`. -/
theorem paretoDom_iff_forall_ordRank_lt_and_ne {α : Type*} [LE α] {N M : ℕ}
    (S : Fin N → Fin M → α) (P : Fin M → Equiv.Perm (Fin N))
    (hP : IsValidPermMatrix S P) (i j : Fin N) :
    ParetoDom (S i) (S j) ↔
      (∀ k : Fin M, ordRankMatrix P k i < ordRankMatrix P k j) ∧ S i ≠ S j :=
  ⟨fun h => ⟨ordRankMatrix_lt_of_paretoDom S P hP h, h.2⟩,
    fun ⟨hlt, hne⟩ => ⟨le_of_forall_ordRankMatrix_lt S P hP hlt, hne⟩⟩

/-- **Necessity of tie-breaking stability:** coordinate sorting alone does not enforce `dom_pres`
when ties occur — there exist `S : Fin 2 → Fin 2 → ℕ` and permutations `P` sorting each coordinate
non-decreasingly with `ParetoDom (S 0) (S 1)` yet `ordRankMatrix P 0 1 < ordRankMatrix P 0 0`. -/
theorem exists_sorted_not_dom_pres :
    ∃ (S : Fin 2 → Fin 2 → ℕ) (P : Fin 2 → Equiv.Perm (Fin 2)),
      (∀ (k : Fin 2) (t₁ t₂ : Fin 2), t₁ < t₂ → S (P k t₁) k ≤ S (P k t₂) k) ∧
      ParetoDom (S 0) (S 1) ∧
      ordRankMatrix P 0 1 < ordRankMatrix P 0 0 := by
  refine ⟨fun i k => if i = 1 ∧ k = 1 then 1 else 0,
    fun k => if k = 0 then Equiv.swap 0 1 else Equiv.refl _, ?_, ?_, by decide⟩
  · intro k t₁ t₂ ht
    fin_cases k <;> fin_cases t₁ <;> fin_cases t₂ <;> simp at ht ⊢
  · exact ⟨fun k => by fin_cases k <;> decide, fun h => by simpa using congrFun h 1⟩

end Cslib.Algorithms.Sorting.NonDominated
