/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Sorting.NonDominated.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Ordinal-Rank Non-Dominated Sorting Algorithms and Complexity Bounds

Building on `CslibFrontier/Algorithms/Sorting/NonDominated/Basic.lean`, this module formalizes
Burlacu's [Burlacu2022] two rank-based multi-objective non-dominated sorting algorithms operating on
the ordinal rank matrix `Cslib.Algorithms.Sorting.NonDominated.ordRankMatrix` of a
dominance-preserving coordinate-sorting permutation family (in the multi-objective non-dominated
sorting setting of [DebPratapAgarwalMeyarivan2002], [Jensen2003], and [KungLuccioPreparata1975]):

1. **Ordinal-rank non-dominated sorting** (`rankOrdinal`, and duplicate-safe `rankOrdinalDupSafe`,
   formalizing RankOrdinal of [Burlacu2022]): sweeps along the first sorted coordinate `P 0`,
   selects for each pivot `i` the objective `argmaxOrdRank hM P i` maximizing its ordinal rank
   (thereby minimizing the number of candidate successors), and increments the rank of dominated
   solutions currently sharing `rank i`.
2. **Intersection-based non-dominated sorting** (`rankIntersect`, formalizing RankIntersect of
   [Burlacu2022]): sweeps along the last sorted coordinate `P (M - 1)` and updates explicit rank
   level sets `rankSet` by intersecting prefix and final-objective ordinal dominance sets with the
   pivot's current level set.

Both algorithms are proved functionally equal to `paretoRank` over any partial order via a shared
prefix-maximum topological dynamic-programming invariant, together with exact rank-increment
accounting and tight inner-loop iteration bounds.

## Main definitions

* `Cslib.Algorithms.Sorting.NonDominated.kDomSet`,
  `Cslib.Algorithms.Sorting.NonDominated.domSetIntersect`: per-objective and intersected same-rank
  ordinal dominance sets.
* `Cslib.Algorithms.Sorting.NonDominated.argmaxOrdRank`: objective coordinate maximizing a
  solution's ordinal rank.
* `Cslib.Algorithms.Sorting.NonDominated.rankOrdinal`,
  `Cslib.Algorithms.Sorting.NonDominated.rankOrdinalDupSafe`: ordinal-rank non-dominated sorting
  for distinct populations and general populations with duplicate objective vectors.
* `Cslib.Algorithms.Sorting.NonDominated.rankSet`,
  `Cslib.Algorithms.Sorting.NonDominated.rankIntDomSet`,
  `Cslib.Algorithms.Sorting.NonDominated.rankIntStep`,
  `Cslib.Algorithms.Sorting.NonDominated.rankIntersect`: level-set representation and
  level-set intersection non-dominated sorting.
* `Cslib.Algorithms.Sorting.NonDominated.rankOrdInnerIters`,
  `Cslib.Algorithms.Sorting.NonDominated.rankOrdTotalIters`,
  `Cslib.Algorithms.Sorting.NonDominated.rankOrdTotalUpdates`: per-pivot and total inner-loop
  iteration counts and cumulative rank-increment count of `rankOrdinal`.

## Main results

* `Cslib.Algorithms.Sorting.NonDominated.mem_domSetIntersect_iff`: for injective populations, the
  intersected ordinal dominance set equals the exact same-rank Pareto dominance set.
* `Cslib.Algorithms.Sorting.NonDominated.le_ordRankMatrix_argmaxOrdRank`,
  `Cslib.Algorithms.Sorting.NonDominated.argmaxOrdRank_minimizes_successors`: choosing
  `argmaxOrdRank hM P i` maximizes ordinal rank and minimizes the cardinality of the candidate
  successor set.
* `Cslib.Algorithms.Sorting.NonDominated.rankOrdinal_eq_paretoRank`,
  `Cslib.Algorithms.Sorting.NonDominated.rankOrdinalDupSafe_eq_paretoRank`: exact correctness of
  ordinal-rank non-dominated sorting (injective and general populations).
* `Cslib.Algorithms.Sorting.NonDominated.rankSet_after_rankIntStep`,
  `Cslib.Algorithms.Sorting.NonDominated.rankIntersect_eq_paretoRank`: level-set transition and
  exact correctness of `rankIntersect`.
* `Cslib.Algorithms.Sorting.NonDominated.rankOrdTotalUpdates_eq_sum_paretoRank`: the total number
  of rank increments equals `∑ j, paretoRank S j`.
* `Cslib.Algorithms.Sorting.NonDominated.rankOrdTotalIters_le`,
  `Cslib.Algorithms.Sorting.NonDominated.rankOrdTotalIters_eq_of_all_eq`,
  `Cslib.Algorithms.Sorting.NonDominated.rankOrdTotalIters_le_of_revPerm`: tight worst-case bound
  `N * (N - 1) / 2` (attained on identical permutations) and `N ^ 2 / 4` single-front bound when
  two objective permutations are reverses of one another.

## References

* [B. Burlacu, *Rank-based Non-dominated Sorting*][Burlacu2022]
* [K. Deb, A. Pratap, S. Agarwal, and T. Meyarivan, *A Fast and Elitist Multiobjective Genetic
  Algorithm: NSGA-II*][DebPratapAgarwalMeyarivan2002]
* [M. T. Jensen, *Reducing the Run-Time Complexity of Multiobjective EAs: The NSGA-II and Other
  Algorithms*][Jensen2003]
* [H. T. Kung, F. Luccio, and F. P. Preparata, *On Finding the Maxima of a Set of
  Vectors*][KungLuccioPreparata1975]
-/

public section

namespace Cslib.Algorithms.Sorting.NonDominated

/-! ### Ordinal dominance sets and optimal pivot-objective selection -/

/-- Objective-`k` dominance set at provisional `rank`: indices `j` sharing `rank i` with strictly
larger ordinal rank in objective `k`. -/
@[expose] def kDomSet {N M : ℕ} (P : Fin M → Equiv.Perm (Fin N)) (rank : Fin N → ℕ)
    (k : Fin M) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun j => rank i = rank j ∧ ordRankMatrix P k i < ordRankMatrix P k j

/-- Intersection of per-objective dominance sets `kDomSet P rank k i` over all `k : Fin M`. -/
@[expose] def domSetIntersect {N M : ℕ} (hM : 0 < M) (P : Fin M → Equiv.Perm (Fin N))
    (rank : Fin N → ℕ) (i : Fin N) : Finset (Fin N) :=
  (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun k => kDomSet P rank k i

/-- For injective populations, `domSetIntersect` is the exact same-rank Pareto dominance set. -/
theorem mem_domSetIntersect_iff {α : Type*} [LE α] {N M : ℕ} (hM : 0 < M)
    (S : Fin N → Fin M → α) (hS : Function.Injective S)
    (P : Fin M → Equiv.Perm (Fin N)) (hP : IsValidPermMatrix S P)
    (rank : Fin N → ℕ) (i j : Fin N) :
    j ∈ domSetIntersect hM P rank i ↔ rank i = rank j ∧ ParetoDom (S i) (S j) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  change j ∈ Finset.univ.inf' Finset.univ_nonempty (fun k => kDomSet P rank k i) ↔ _
  rw [Finset.mem_inf']
  simp only [kDomSet, Finset.mem_univ, Finset.mem_filter, true_and, forall_and, forall_const,
    ← paretoDom_iff_forall_ordRank_lt_of_injective hM S hS P hP i j]

/-- Objective coordinate `k : Fin M` maximizing `ordRankMatrix P k i`. -/
@[expose] def argmaxOrdRank {N M : ℕ} (hM : 0 < M) (P : Fin M → Equiv.Perm (Fin N))
    (i : Fin N) : Fin M :=
  Fin.foldl M (fun best k =>
    if ordRankMatrix P best i < ordRankMatrix P k i then k else best) ⟨0, hM⟩

/-- `argmaxOrdRank hM P i` achieves the maximum ordinal rank of `i` across all objectives. -/
theorem le_ordRankMatrix_argmaxOrdRank {N M : ℕ} (hM : 0 < M)
    (P : Fin M → Equiv.Perm (Fin N)) (i : Fin N) (k : Fin M) :
    ordRankMatrix P k i ≤ ordRankMatrix P (argmaxOrdRank hM P i) i := by
  let step : Fin M → Fin M → Fin M := fun best l =>
    if ordRankMatrix P best i < ordRankMatrix P l i then l else best
  have hstep : ∀ a b : Fin M,
      ordRankMatrix P a i ≤ ordRankMatrix P (step a b) i ∧
      ordRankMatrix P b i ≤ ordRankMatrix P (step a b) i := fun a b => by
    dsimp only [step]
    split_ifs with h
    · exact ⟨h.le, le_rfl⟩
    · exact ⟨le_rfl, not_lt.mp h⟩
  have hinv : ∀ (m : ℕ) (hm : m ≤ M) (init : Fin M),
      let res := Fin.foldl m
        (fun best (j : Fin m) => step best ⟨j.val, j.isLt.trans_le hm⟩) init
      ordRankMatrix P init i ≤ ordRankMatrix P res i ∧
        ∀ l : Fin M, l.val < m → ordRankMatrix P l i ≤ ordRankMatrix P res i := by
    intro m
    induction m with
    | zero =>
      intro _ _
      simp only [Fin.foldl_zero]
      exact ⟨le_rfl, fun _ hl => absurd hl (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm init
      simp only [Fin.foldl_succ_last]
      obtain ⟨hinit, hl⟩ := ih (Nat.le_of_succ_le hm) init
      obtain ⟨hs1, hs2⟩ := hstep _ ⟨m, hm⟩
      refine ⟨hinit.trans hs1, fun l hlm => ?_⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlm) with heq | hlt
      · exact (Fin.ext heq : l = ⟨m, hm⟩) ▸ hs2
      · exact (hl l hlt).trans hs1
  exact (hinv M le_rfl ⟨0, hM⟩).2 k k.isLt

private theorem card_filter_ordRankMatrix_gt {N M : ℕ} (P : Fin M → Equiv.Perm (Fin N))
    (k : Fin M) (i : Fin N) :
    (Finset.univ.filter fun j => ordRankMatrix P k i < ordRankMatrix P k j).card =
      N - 1 - (ordRankMatrix P k i).val := by
  set a : Fin N := ordRankMatrix P k i
  have h1 : (Finset.univ.filter fun j => a < ordRankMatrix P k j).card =
      (Finset.univ.filter fun x : Fin N => a < x).card :=
    Finset.card_bij (fun j _ => ordRankMatrix P k j)
      (fun _ hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h => (P k).symm.injective h)
      (fun x hx => ⟨P k x, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa only [ordRankMatrix, Equiv.symm_apply_apply] using
          (Finset.mem_filter.mp hx).2⟩, Equiv.symm_apply_apply (P k) x⟩)
  have h2 : (Finset.univ.filter fun x : Fin N => ¬ a < x).card = a.val + 1 := by
    rw [← Finset.card_range (a.val + 1)]
    refine Finset.card_bij (fun (x : Fin N) _ => x.val) ?_ (fun _ _ _ _ => Fin.ext) ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hx)
    · intro r hr
      have hra : r ≤ a.val := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      refine ⟨⟨r, hra.trans_lt a.isLt⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Fin.le_def]
      exact hra
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun x : Fin N => a < x)
  rw [Finset.card_univ, Fintype.card_fin, h2] at hsum
  rw [h1]
  omega

/-- Selecting `argmaxOrdRank hM P i` minimizes the cardinality of the candidate successor set
`{j | ordRankMatrix P k i < ordRankMatrix P k j}` across all objectives `k`. -/
theorem argmaxOrdRank_minimizes_successors {N M : ℕ} (hM : 0 < M)
    (P : Fin M → Equiv.Perm (Fin N)) (i : Fin N) (k : Fin M) :
    (Finset.univ.filter fun j =>
      ordRankMatrix P (argmaxOrdRank hM P i) i <
        ordRankMatrix P (argmaxOrdRank hM P i) j).card ≤
      (Finset.univ.filter fun j => ordRankMatrix P k i < ordRankMatrix P k j).card := by
  have h : (ordRankMatrix P k i).val ≤ (ordRankMatrix P (argmaxOrdRank hM P i) i).val :=
    le_ordRankMatrix_argmaxOrdRank hM P i k
  rw [card_filter_ordRankMatrix_gt, card_filter_ordRankMatrix_gt]
  exact Nat.sub_le_sub_left h (N - 1)

/-! ### Prefix-maximum topological dynamic-programming invariant -/

private theorem fin_foldl_invariant {N : ℕ} {β : Type*} (Inv : ℕ → β → Prop)
    (step : β → Fin N → β) (init : β) (h0 : Inv 0 init)
    (hstep : ∀ (t : Fin N) (a : β), Inv t.val a → Inv (t.val + 1) (step a t)) :
    Inv N (Fin.foldl N step init) := by
  induction N with
  | zero => simpa only [Fin.foldl_zero] using h0
  | succ n ih =>
    rw [Fin.foldl_succ_last]
    exact hstep (Fin.last n) _
      (ih (fun a i => step a i.castSucc) fun t a ht => hstep t.castSucc a ht)

private noncomputable def PrefixMaxInv {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (ord : Equiv.Perm (Fin N)) (t : ℕ) (rank : Fin N → ℕ) : Prop :=
  open Classical in
  ∀ x : Fin N, rank x =
    (Finset.univ.filter fun s : Fin N => s.val < t ∧ ParetoDom (S (ord s)) (S x)).sup
      fun s => paretoRank S (ord s) + 1

private theorem prefixMaxInv_zero {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (ord : Equiv.Perm (Fin N)) :
    PrefixMaxInv S ord 0 (fun _ => 0) := fun _ => by simp

private theorem prefixMaxInv_le_paretoRank {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (ord : Equiv.Perm (Fin N)) {t : ℕ}
    {rank : Fin N → ℕ} (hinv : PrefixMaxInv S ord t rank) (x : Fin N) :
    rank x ≤ paretoRank S x := by
  classical
  rw [hinv x, paretoRank_eq_sup]
  refine Finset.sup_le fun s hs => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  exact Finset.le_sup (f := fun j => paretoRank S j + 1) ((mem_predSet_iff S).mpr hs.2)

private theorem prefixMaxInv_finish {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (ord : Equiv.Perm (Fin N))
    {rank : Fin N → ℕ} (hinv : PrefixMaxInv S ord N rank) :
    rank = paretoRank S := by
  classical
  funext x
  refine le_antisymm (prefixMaxInv_le_paretoRank S ord hinv x) ?_
  rw [hinv x, paretoRank_eq_sup]
  refine Finset.sup_le fun j hj => ?_
  have hdom := (mem_predSet_iff S).mp hj
  have hs : ord.symm j ∈
      Finset.univ.filter fun s : Fin N => s.val < N ∧ ParetoDom (S (ord s)) (S x) := by
    simp [hdom]
  simpa only [Equiv.apply_symm_apply] using
    Finset.le_sup (f := fun s => paretoRank S (ord s) + 1) hs

private theorem prefixMaxInv_step_bounds {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (ord : Equiv.Perm (Fin N))
    (htopo : ∀ a b : Fin N, ParetoDom (S a) (S b) → ord.symm a < ord.symm b)
    (t : Fin N) {rank : Fin N → ℕ} (hinv : PrefixMaxInv S ord t.val rank) :
    rank (ord t) = paretoRank S (ord t) ∧
      ∀ j : Fin N, ParetoDom (S (ord t)) (S j) → rank (ord t) ≤ rank j := by
  classical
  have hmem_of : ∀ {u x : Fin N}, ParetoDom (S u) (S (ord t)) → ParetoDom (S u) (S x) →
      ord.symm u ∈
        Finset.univ.filter fun s : Fin N => s.val < t.val ∧ ParetoDom (S (ord s)) (S x) := by
    intro u x hut hux
    have hlt : (ord.symm u).val < t.val := by
      simpa only [Equiv.symm_apply_apply, Fin.lt_def] using htopo u (ord t) hut
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, by rwa [ord.apply_symm_apply]⟩
  have hrank : rank (ord t) = paretoRank S (ord t) := by
    refine le_antisymm (prefixMaxInv_le_paretoRank S ord hinv (ord t)) ?_
    rw [hinv (ord t), paretoRank_eq_sup]
    refine Finset.sup_le fun j hj => ?_
    have hdom := (mem_predSet_iff S).mp hj
    simpa only [ord.apply_symm_apply] using
      Finset.le_sup (f := fun s => paretoRank S (ord s) + 1) (hmem_of hdom hdom)
  refine ⟨hrank, fun j hj => ?_⟩
  rw [hrank]
  cases h : paretoRank S (ord t) with
  | zero => exact Nat.zero_le _
  | succ r =>
    obtain ⟨u, hu_dom, hu_rank⟩ := exists_pred_of_paretoRank_succ S h
    rw [hinv j]
    simpa [ord.apply_symm_apply, hu_rank] using
      Finset.le_sup (f := fun s => paretoRank S (ord s) + 1)
        (hmem_of hu_dom (paretoDom_trans hu_dom hj))

open Classical in
private theorem prefixMaxInv_step_update {α : Type*} [PartialOrder α] {N M : ℕ}
    (S : Fin N → Fin M → α) (ord : Equiv.Perm (Fin N))
    (htopo : ∀ a b : Fin N, ParetoDom (S a) (S b) → ord.symm a < ord.symm b)
    (t : Fin N) {rank : Fin N → ℕ} (hinv : PrefixMaxInv S ord t.val rank) :
    PrefixMaxInv S ord (t.val + 1)
      fun j => if ParetoDom (S (ord t)) (S j) ∧ rank (ord t) = rank j
        then rank j + 1 else rank j := by
  intro x
  obtain ⟨hrank_t, hle⟩ := prefixMaxInv_step_bounds S ord htopo t hinv
  have hsplit : ∀ s : Fin N, s.val < t.val + 1 ↔ s = t ∨ s.val < t.val := fun s =>
    ⟨fun h => (Nat.lt_succ_iff_lt_or_eq.mp h).elim Or.inr fun he => Or.inl (Fin.ext he),
     fun h => h.elim (fun hs => hs ▸ Nat.lt_succ_self _) Nat.lt_succ_of_lt⟩
  by_cases hdom : ParetoDom (S (ord t)) (S x)
  · have hfilter :
        (Finset.univ.filter fun s : Fin N => s.val < t.val + 1 ∧ ParetoDom (S (ord s)) (S x)) =
          insert t (Finset.univ.filter fun s : Fin N =>
            s.val < t.val ∧ ParetoDom (S (ord s)) (S x)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hsplit s]
      exact ⟨fun ⟨hs, hd⟩ => hs.imp_right fun h => ⟨h, hd⟩,
        fun h => h.elim (fun hs => ⟨Or.inl hs, hs.symm ▸ hdom⟩) fun ⟨hl, hd⟩ => ⟨Or.inr hl, hd⟩⟩
    rw [hfilter, Finset.sup_insert, ← hinv x, ← hrank_t]
    simp only [hdom, true_and]
    split_ifs with heq
    · rw [heq, max_eq_left (Nat.le_succ _)]
    · rw [max_eq_right (Nat.succ_le_of_lt (lt_of_le_of_ne (hle x hdom) heq))]
  · have hfilter :
        (Finset.univ.filter fun s : Fin N => s.val < t.val + 1 ∧ ParetoDom (S (ord s)) (S x)) =
          Finset.univ.filter fun s : Fin N => s.val < t.val ∧ ParetoDom (S (ord s)) (S x) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsplit s]
      exact ⟨fun ⟨hs, hd⟩ => ⟨hs.resolve_left fun he => hdom (he ▸ hd), hd⟩,
        fun ⟨hl, hd⟩ => ⟨Or.inr hl, hd⟩⟩
    rw [hfilter, ← hinv x]
    simp [hdom]

/-! ### Ordinal-rank non-dominated sorting -/

/-- Ordinal-rank non-dominated sorting (RankOrdinal of [Burlacu2022]): sweeps along `P 0`, selects
pivot objective `argmaxOrdRank hM P i`, and increments `rank j` on same-rank successors dominated
in every coordinate of `ordRankMatrix P`. -/
@[expose] def rankOrdinal {N M : ℕ} (hM : 0 < M) (P : Fin M → Equiv.Perm (Fin N)) : Fin N → ℕ :=
  Fin.foldl N (fun rank t =>
    let i := P ⟨0, hM⟩ t
    let k := argmaxOrdRank hM P i
    fun j =>
      if ordRankMatrix P k i < ordRankMatrix P k j ∧
          rank i = rank j ∧
          (∀ l : Fin M, ordRankMatrix P l i < ordRankMatrix P l j)
      then rank j + 1
      else rank j) fun _ => 0

/-- Duplicate-safe ordinal-rank non-dominated sorting (RankOrdinal of [Burlacu2022] with tie guard
`S i ≠ S j`) over general populations. -/
@[expose] def rankOrdinalDupSafe {α : Type*} [DecidableEq α] {N M : ℕ} (hM : 0 < M)
    (S : Fin N → Fin M → α) (P : Fin M → Equiv.Perm (Fin N)) : Fin N → ℕ :=
  Fin.foldl N (fun rank t =>
    let i := P ⟨0, hM⟩ t
    let k := argmaxOrdRank hM P i
    fun j =>
      if ordRankMatrix P k i < ordRankMatrix P k j ∧
          rank i = rank j ∧
          (∀ l : Fin M, ordRankMatrix P l i < ordRankMatrix P l j) ∧
          S i ≠ S j
      then rank j + 1
      else rank j) fun _ => 0

private def rankOrdStepAux {N M : ℕ} (hM : 0 < M) (P : Fin M → Equiv.Perm (Fin N))
    (rank : Fin N → ℕ) (t : Fin N) : Fin N → ℕ :=
  let i := P ⟨0, hM⟩ t
  let k := argmaxOrdRank hM P i
  fun j =>
    if ordRankMatrix P k i < ordRankMatrix P k j ∧
        rank i = rank j ∧
        (∀ l : Fin M, ordRankMatrix P l i < ordRankMatrix P l j)
    then rank j + 1
    else rank j

private theorem rankOrdStepAux_preserves_inv {α : Type*} [PartialOrder α] {N M : ℕ} (hM : 0 < M)
    (S : Fin N → Fin M → α) (hS : Function.Injective S)
    (P : Fin M → Equiv.Perm (Fin N)) (hP : IsValidPermMatrix S P)
    (t : Fin N) {rank : Fin N → ℕ} (hinv : PrefixMaxInv S (P ⟨0, hM⟩) t.val rank) :
    PrefixMaxInv S (P ⟨0, hM⟩) (t.val + 1) (rankOrdStepAux hM P rank t) := by
  classical
  have htopo : ∀ a b : Fin N, ParetoDom (S a) (S b) →
      (P ⟨0, hM⟩).symm a < (P ⟨0, hM⟩).symm b := fun _ _ hab =>
    ordRankMatrix_lt_of_paretoDom S P hP hab ⟨0, hM⟩
  have heq : rankOrdStepAux hM P rank t =
      fun j => if ParetoDom (S (P ⟨0, hM⟩ t)) (S j) ∧ rank (P ⟨0, hM⟩ t) = rank j
        then rank j + 1 else rank j := funext fun j =>
    if_congr
      (by
        rw [paretoDom_iff_forall_ordRank_lt_of_injective hM S hS P hP]
        exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨h.1 _, h.2, h.1⟩⟩)
      rfl rfl
  exact heq ▸ prefixMaxInv_step_update S (P ⟨0, hM⟩) htopo t hinv

/-- **Correctness of `rankOrdinal`:** for any injective population `S` over a partial order and any
valid permutation matrix `P`, `rankOrdinal hM P = paretoRank S`. -/
theorem rankOrdinal_eq_paretoRank {α : Type*} [PartialOrder α] {N M : ℕ} (hM : 0 < M)
    (S : Fin N → Fin M → α) (hS : Function.Injective S)
    (P : Fin M → Equiv.Perm (Fin N)) (hP : IsValidPermMatrix S P) :
    rankOrdinal hM P = paretoRank S :=
  prefixMaxInv_finish S (P ⟨0, hM⟩) <|
    fin_foldl_invariant (PrefixMaxInv S (P ⟨0, hM⟩)) (rankOrdStepAux hM P) (fun _ => 0)
      (prefixMaxInv_zero S _) fun t _ => rankOrdStepAux_preserves_inv hM S hS P hP t

/-- **Correctness of `rankOrdinalDupSafe`:** computes `paretoRank S` for any population `S`
(including populations with duplicate objective vectors) and valid permutation matrix `P`. -/
theorem rankOrdinalDupSafe_eq_paretoRank {α : Type*} [PartialOrder α] [DecidableEq α] {N M : ℕ}
    (hM : 0 < M) (S : Fin N → Fin M → α)
    (P : Fin M → Equiv.Perm (Fin N)) (hP : IsValidPermMatrix S P) :
    rankOrdinalDupSafe hM S P = paretoRank S := by
  classical
  have htopo : ∀ a b : Fin N, ParetoDom (S a) (S b) →
      (P ⟨0, hM⟩).symm a < (P ⟨0, hM⟩).symm b := fun _ _ hab =>
    ordRankMatrix_lt_of_paretoDom S P hP hab ⟨0, hM⟩
  refine prefixMaxInv_finish S (P ⟨0, hM⟩) <|
    fin_foldl_invariant (PrefixMaxInv S (P ⟨0, hM⟩)) _ (fun _ => 0)
      (prefixMaxInv_zero S _) fun t rank hinv => ?_
  have heq : (fun j =>
        if ordRankMatrix P (argmaxOrdRank hM P (P ⟨0, hM⟩ t)) (P ⟨0, hM⟩ t) <
              ordRankMatrix P (argmaxOrdRank hM P (P ⟨0, hM⟩ t)) j ∧
            rank (P ⟨0, hM⟩ t) = rank j ∧
            (∀ l : Fin M, ordRankMatrix P l (P ⟨0, hM⟩ t) < ordRankMatrix P l j) ∧
            S (P ⟨0, hM⟩ t) ≠ S j
        then rank j + 1 else rank j) =
      fun j => if ParetoDom (S (P ⟨0, hM⟩ t)) (S j) ∧ rank (P ⟨0, hM⟩ t) = rank j
        then rank j + 1 else rank j := funext fun j =>
    if_congr
      (by
        rw [paretoDom_iff_forall_ordRank_lt_and_ne S P hP]
        exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨h.1.1 _, h.2, h.1⟩⟩)
      rfl rfl
  exact heq ▸ prefixMaxInv_step_update S (P ⟨0, hM⟩) htopo t hinv

/-! ### Level-set intersection non-dominated sorting -/

/-- Level set of solution indices currently assigned rank `r`. -/
@[expose] def rankSet {N : ℕ} (rank : Fin N → ℕ) (r : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun j => rank j = r

/-- Same-rank dominance set computed at step `t` of `rankIntersect` along `P (M - 1)`, intersecting
the prefix-objective dominance set, final-objective dominance set, and pivot level set. -/
@[expose] def rankIntDomSet {N M : ℕ} (hM : 0 < M) (P : Fin M → Equiv.Perm (Fin N))
    (rank : Fin N → ℕ) (t : Fin N) : Finset (Fin N) :=
  let lastK : Fin M := ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩
  let i := P lastK t
  (Finset.univ.filter fun j =>
      ∀ k : Fin M, k.val + 1 < M → ordRankMatrix P k i < ordRankMatrix P k j) ∩
    Finset.univ.filter (fun j => ordRankMatrix P lastK i < ordRankMatrix P lastK j) ∩
    rankSet rank (rank i)

/-- One rank-update step of intersection-based non-dominated sorting along `P (M - 1)`. -/
@[expose] def rankIntStep {N M : ℕ} (hM : 0 < M) (P : Fin M → Equiv.Perm (Fin N))
    (rank : Fin N → ℕ) (t : Fin N) : Fin N → ℕ :=
  let v := rankIntDomSet hM P rank t
  fun j => if j ∈ v then rank j + 1 else rank j

/-- Level-set intersection non-dominated sorting (RankIntersect of [Burlacu2022]; 0-indexed
ranks). -/
@[expose] def rankIntersect {N M : ℕ} (hM : 0 < M) (P : Fin M → Equiv.Perm (Fin N)) : Fin N → ℕ :=
  Fin.foldl N (rankIntStep hM P) fun _ => 0

private theorem mem_rankIntDomSet_iff {N M : ℕ} (hM : 0 < M)
    (P : Fin M → Equiv.Perm (Fin N)) (rank : Fin N → ℕ) (t j : Fin N) :
    let i := P ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩ t
    j ∈ rankIntDomSet hM P rank t ↔
      (∀ k : Fin M, ordRankMatrix P k i < ordRankMatrix P k j) ∧ rank i = rank j := by
  simp only [rankIntDomSet, Finset.mem_inter, rankSet, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨fun k => ?_, h3.symm⟩,
    fun ⟨h, h3⟩ => ⟨⟨fun k _ => h k, h _⟩, h3.symm⟩⟩
  by_cases hk : k.val + 1 < M
  · exact h1 k hk
  · have hkeq : k = ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩ := Fin.ext <| by
      dsimp only
      have := k.isLt
      omega
    exact hkeq ▸ h2

/-- `rankIntStep` removes `rankIntDomSet hM P rank t` from level set `r` and adjoins it to `r + 1`,
where `r = rank (P (M - 1) t)`. -/
theorem rankSet_after_rankIntStep {N M : ℕ} (hM : 0 < M)
    (P : Fin M → Equiv.Perm (Fin N)) (rank : Fin N → ℕ) (t : Fin N) :
    let r := rank (P ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩ t)
    let v := rankIntDomSet hM P rank t
    rankSet (rankIntStep hM P rank t) r = rankSet rank r \ v ∧
      rankSet (rankIntStep hM P rank t) (r + 1) = rankSet rank (r + 1) ∪ v := by
  refine ⟨Finset.ext fun j => ?_, Finset.ext fun j => ?_⟩
  · simp only [rankSet, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [rankIntStep]
    split_ifs with hj
    · have hji := ((mem_rankIntDomSet_iff hM P rank t j).mp hj).2
      exact ⟨fun h => by omega, fun h => (h.2 hj).elim⟩
    · exact ⟨fun h => ⟨h, hj⟩, fun h => h.1⟩
  · simp only [rankSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [rankIntStep]
    split_ifs with hj
    · have hji := ((mem_rankIntDomSet_iff hM P rank t j).mp hj).2
      exact ⟨fun _ => Or.inr hj, fun _ => by omega⟩
    · exact ⟨Or.inl, fun h => h.resolve_right hj⟩

private theorem rankIntStep_preserves_inv {α : Type*} [PartialOrder α] {N M : ℕ} (hM : 0 < M)
    (S : Fin N → Fin M → α) (hS : Function.Injective S)
    (P : Fin M → Equiv.Perm (Fin N)) (hP : IsValidPermMatrix S P) (t : Fin N)
    {rank : Fin N → ℕ}
    (hinv : PrefixMaxInv S (P ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩) t.val rank) :
    PrefixMaxInv S (P ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩) (t.val + 1)
      (rankIntStep hM P rank t) := by
  classical
  let lastK : Fin M := ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩
  have htopo : ∀ a b : Fin N, ParetoDom (S a) (S b) →
      (P lastK).symm a < (P lastK).symm b := fun _ _ hab =>
    ordRankMatrix_lt_of_paretoDom S P hP hab lastK
  have heq : rankIntStep hM P rank t =
      fun j => if ParetoDom (S (P lastK t)) (S j) ∧ rank (P lastK t) = rank j
        then rank j + 1 else rank j := funext fun j =>
    if_congr
      ((mem_rankIntDomSet_iff hM P rank t j).trans <|
        and_congr_left' (paretoDom_iff_forall_ordRank_lt_of_injective hM S hS P hP _ j).symm)
      rfl rfl
  exact heq ▸ prefixMaxInv_step_update S (P lastK) htopo t hinv

/-- **Correctness of `rankIntersect`:** for any injective population `S` over a partial order and
any valid permutation matrix `P`, `rankIntersect hM P = paretoRank S`. -/
theorem rankIntersect_eq_paretoRank {α : Type*} [PartialOrder α] {N M : ℕ} (hM : 0 < M)
    (S : Fin N → Fin M → α) (hS : Function.Injective S)
    (P : Fin M → Equiv.Perm (Fin N)) (hP : IsValidPermMatrix S P) :
    rankIntersect hM P = paretoRank S :=
  let lastK : Fin M := ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩
  prefixMaxInv_finish S (P lastK) <|
    fin_foldl_invariant (PrefixMaxInv S (P lastK)) (rankIntStep hM P) (fun _ => 0)
      (prefixMaxInv_zero S _) fun t _ => rankIntStep_preserves_inv hM S hS P hP t

/-! ### Exact rank-increment accounting and tight iteration complexity bounds -/

/-- Number of inner-loop iterations of `rankOrdinal` at outer step `t`: the number of successors of
`i = P 0 t` in pivot objective `argmaxOrdRank hM P i`. -/
@[expose] def rankOrdInnerIters {N M : ℕ} (hM : 0 < M)
    (P : Fin M → Equiv.Perm (Fin N)) (t : Fin N) : ℕ :=
  let i := P ⟨0, hM⟩ t
  N - 1 - (ordRankMatrix P (argmaxOrdRank hM P i) i).val

/-- Total number of inner-loop iterations performed by `rankOrdinal`. -/
@[expose] def rankOrdTotalIters {N M : ℕ} (hM : 0 < M) (P : Fin M → Equiv.Perm (Fin N)) : ℕ :=
  ∑ t : Fin N, rankOrdInnerIters hM P t

/-- Cumulative number of rank increments performed during `rankOrdinal`. -/
@[expose] def rankOrdTotalUpdates {N M : ℕ} (hM : 0 < M) (P : Fin M → Equiv.Perm (Fin N)) : ℕ :=
  (Fin.foldl N (fun (st : (Fin N → ℕ) × ℕ) t =>
    let i := P ⟨0, hM⟩ t
    let k := argmaxOrdRank hM P i
    let updated := Finset.univ.filter fun j =>
      ordRankMatrix P k i < ordRankMatrix P k j ∧
        st.1 i = st.1 j ∧
        (∀ l : Fin M, ordRankMatrix P l i < ordRankMatrix P l j)
    (fun j =>
      if ordRankMatrix P k i < ordRankMatrix P k j ∧
          st.1 i = st.1 j ∧
          (∀ l : Fin M, ordRankMatrix P l i < ordRankMatrix P l j)
      then st.1 j + 1 else st.1 j,
     st.2 + updated.card)) (fun _ => 0, 0)).2

/-- **Exact rank-update accounting** ([Burlacu2022]): the cumulative number of rank increments
performed by `rankOrdinal` equals `∑ j, paretoRank S j`. -/
theorem rankOrdTotalUpdates_eq_sum_paretoRank {α : Type*} [PartialOrder α] {N M : ℕ} (hM : 0 < M)
    (S : Fin N → Fin M → α) (hS : Function.Injective S)
    (P : Fin M → Equiv.Perm (Fin N)) (hP : IsValidPermMatrix S P) :
    rankOrdTotalUpdates hM P = ∑ j : Fin N, paretoRank S j := by
  have hinv := fin_foldl_invariant
    (fun k (st : (Fin N → ℕ) × ℕ) =>
      PrefixMaxInv S (P ⟨0, hM⟩) k st.1 ∧ st.2 = ∑ j : Fin N, st.1 j)
    (fun st t =>
      let i := P ⟨0, hM⟩ t
      let k := argmaxOrdRank hM P i
      let updated := Finset.univ.filter fun j =>
        ordRankMatrix P k i < ordRankMatrix P k j ∧
          st.1 i = st.1 j ∧
          (∀ l : Fin M, ordRankMatrix P l i < ordRankMatrix P l j)
      (rankOrdStepAux hM P st.1 t, st.2 + updated.card))
    (fun _ => 0, 0)
    ⟨prefixMaxInv_zero S _, by simp⟩
    fun t st h => by
      refine ⟨rankOrdStepAux_preserves_inv hM S hS P hP t h.1, ?_⟩
      dsimp only [rankOrdStepAux]
      rw [h.2, Finset.card_filter, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> omega
  exact hinv.2.trans (by rw [prefixMaxInv_finish S (P ⟨0, hM⟩) hinv.1])

private theorem sum_range_min_step2 (N : ℕ) :
    ∑ i ∈ Finset.range (N + 2), min i (N + 1 - i) =
      N + ∑ i ∈ Finset.range N, min i (N - 1 - i) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ',
    show min (N + 1) (N + 1 - (N + 1)) = 0 by omega,
    show min 0 (N + 1 - 0) = 0 by omega, add_zero, add_zero]
  have h : ∑ i ∈ Finset.range N, min (i + 1) (N + 1 - (i + 1)) =
      ∑ i ∈ Finset.range N, (min i (N - 1 - i) + 1) :=
    Finset.sum_congr rfl fun i hi => by
      have := Finset.mem_range.mp hi
      omega
  rw [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
    add_comm]

private theorem sum_range_min_le_sq_div_four (N : ℕ) :
    ∑ i ∈ Finset.range N, min i (N - 1 - i) ≤ N ^ 2 / 4 := by
  match N with
  | 0 | 1 => simp
  | N + 2 =>
    change ∑ i ∈ Finset.range (N + 2), min i (N + 1 - i) ≤ (N + 2) ^ 2 / 4
    rw [sum_range_min_step2]
    have ih := sum_range_min_le_sq_div_four N
    have hsq : (N + 2) ^ 2 = N ^ 2 + 4 * N + 4 := by ring
    omega

/-- **Multi-objective single-front bound** ([Burlacu2022]): whenever two objective columns `k₀, k₁`
are reverses of each other (`P k₁ = Fin.revPerm.trans (P k₀)`, with arbitrary permutations in
remaining objectives), `rankOrdTotalIters` is at most `N ^ 2 / 4`. -/
theorem rankOrdTotalIters_le_of_revPerm {N M : ℕ} (hM : 0 < M)
    (P : Fin M → Equiv.Perm (Fin N)) {k₀ k₁ : Fin M}
    (hrev : P k₁ = Fin.revPerm.trans (P k₀)) :
    rankOrdTotalIters hM P ≤ N ^ 2 / 4 := by
  refine le_trans ?_ (sum_range_min_le_sq_div_four N)
  rw [rankOrdTotalIters, ← Fin.sum_univ_eq_sum_range fun i => min i (N - 1 - i)]
  let e : Equiv.Perm (Fin N) := (P ⟨0, hM⟩).trans (P k₀).symm
  rw [← Equiv.sum_comp e fun r => min r.val (N - 1 - r.val)]
  refine Finset.sum_le_sum fun t _ => ?_
  dsimp only [rankOrdInnerIters]
  set i : Fin N := P ⟨0, hM⟩ t
  have he : e t = ordRankMatrix P k₀ i := rfl
  have hk0 : (ordRankMatrix P k₀ i).val ≤ (ordRankMatrix P (argmaxOrdRank hM P i) i).val :=
    le_ordRankMatrix_argmaxOrdRank hM P i k₀
  have hk1 :
      N - 1 - (ordRankMatrix P k₀ i).val ≤ (ordRankMatrix P (argmaxOrdRank hM P i) i).val := by
    have h := le_ordRankMatrix_argmaxOrdRank hM P i k₁
    have hr1 : (ordRankMatrix P k₁ i).val = N - 1 - (ordRankMatrix P k₀ i).val := by
      have hsym : ordRankMatrix P k₁ i = (ordRankMatrix P k₀ i).rev := by
        simp [ordRankMatrix, hrev, Fin.revPerm_symm]
      rw [hsym, Fin.val_rev]
      omega
    have hval : (ordRankMatrix P k₁ i).val ≤ (ordRankMatrix P (argmaxOrdRank hM P i) i).val := h
    omega
  rw [he]
  exact le_min (by omega) (by omega)

/-- **Worst-case iteration upper bound** ([Burlacu2022]):
`rankOrdTotalIters hM P ≤ N * (N - 1) / 2` for every permutation matrix `P`. -/
theorem rankOrdTotalIters_le {N M : ℕ} (hM : 0 < M) (P : Fin M → Equiv.Perm (Fin N)) :
    rankOrdTotalIters hM P ≤ N * (N - 1) / 2 := by
  calc rankOrdTotalIters hM P
      ≤ ∑ t : Fin N, (N - 1 - t.val) := Finset.sum_le_sum fun t _ => by
        have h := le_ordRankMatrix_argmaxOrdRank hM P (P ⟨0, hM⟩ t) ⟨0, hM⟩
        simp only [Fin.le_def, ordRankMatrix, Equiv.symm_apply_apply] at h
        exact Nat.sub_le_sub_left h (N - 1)
    _ = ∑ i ∈ Finset.range N, (N - 1 - i) := Fin.sum_univ_eq_sum_range (fun i => N - 1 - i) N
    _ = N * (N - 1) / 2 := (Finset.sum_range_reflect id N).trans (Finset.sum_range_id N)

/-- **Tightness of the worst-case bound:** when all objective permutations coincide,
`rankOrdTotalIters hM P = N * (N - 1) / 2`. -/
theorem rankOrdTotalIters_eq_of_all_eq {N M : ℕ} (hM : 0 < M)
    (P : Fin M → Equiv.Perm (Fin N)) (hall : ∀ k : Fin M, P k = P ⟨0, hM⟩) :
    rankOrdTotalIters hM P = N * (N - 1) / 2 := by
  calc rankOrdTotalIters hM P
      = ∑ t : Fin N, (N - 1 - t.val) := Finset.sum_congr rfl fun t _ => by
        simp [rankOrdInnerIters, ordRankMatrix, hall (argmaxOrdRank hM P (P ⟨0, hM⟩ t))]
    _ = ∑ i ∈ Finset.range N, (N - 1 - i) := Fin.sum_univ_eq_sum_range (fun i => N - 1 - i) N
    _ = N * (N - 1) / 2 := (Finset.sum_range_reflect id N).trans (Finset.sum_range_id N)

end Cslib.Algorithms.Sorting.NonDominated
