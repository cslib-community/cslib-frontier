/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.FairDivision.Indivisible.EnvyCycle
public import CslibFrontier.Init
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.OfFn
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Sort

/-!
# Plaut–Roughgarden `Leximin++`, `2`-Agent Cut-and-Choose, and Common-Order `EFX`

Computable indivisible-goods envy-freeness up to any good (`IsEFX`) over general ordered value
domains ([PlautRoughgarden2020, arXiv:1707.04769v3, §2, §4–§5, Appendix B]).
Note that `CslibFrontier/GameTheory/FairDivision/Indivisible/Basic.lean` defines
`MonotoneValuation.IsEFX` as **strong EFX (`EFX₀`)**—quantifying over *every* `g ∈ A.bundle j`,
including zero-marginal goods—matching `[PlautRoughgarden2020, arXiv:1707.04769v3, §2,
Definition 2.3, p. 7]` (the same convention used in the zero-marginal `EFX + PO` counterexample of
Theorem 5.1, pp. 18–19):

1. **Identical general monotone valuations:** executable `leximinPPAllocate` maximizes sorted
   `(v (A.bundle i), (A.bundle i).card)` pairs lexicographically (`R ×ₗ ℕ`) and achieves `IsEFX`
   over every `[LinearOrder R]` (allowing zero marginals and arbitrary complementarities).
2. **`EFX + PO` dichotomy:** plain `IsLeximinValMax` exists for every `n ≥ 1`
   (`exists_isLeximinValMax`) and achieves `IsEFX ∧ IsParetoOptimal` under strictly positive
   marginals (`StrictMono v`), contrasted with the `2`-agent `3`-good zero-weight additive
   instance `![![2, 1, 0], ![2, 0, 1]]` where no allocation is both `IsEFX` and `IsParetoOptimal`.
3. **Distinct `2`-agent monotone & general-`n` common-order additive `EFX`:** executable
   `twoAgentEFX` cut-and-choose and executable `sortedEnvyCycleAllocate` atop `eliminateCycles`.

## Main definitions

* `Cslib.GameTheory.FairDivision.Indivisible.MonotoneValuation.identical`: replicates a single
  monotone bundle valuation across `n` identical agents.
* `Cslib.GameTheory.FairDivision.Indivisible.leximinPPSort`,
  `Cslib.GameTheory.FairDivision.Indivisible.IsLeximinPPMax`,
  `Cslib.GameTheory.FairDivision.Indivisible.leximinPPAllocate`: ascending `Leximin++` signature
  in `List (R ×ₗ ℕ)`, optimality predicate, and computable maximizer
  ([PlautRoughgarden2020, arXiv:1707.04769v3, §4.2, Algorithm 1, p. 16]).
* `Cslib.GameTheory.FairDivision.Indivisible.leximinValSort`,
  `Cslib.GameTheory.FairDivision.Indivisible.IsLeximinValMax`: ascending value signature and plain
  leximin optimality predicate
  ([PlautRoughgarden2020, arXiv:1707.04769v3, §4.1, Algorithm 1, pp. 15–16]).
* `Cslib.GameTheory.FairDivision.Indivisible.MonotoneValuation.twoAgentEFX`: computable `2`-agent
  monotone cut-and-choose `EFX` protocol
  ([PlautRoughgarden2020, arXiv:1707.04769v3, §4.2, Algorithm 2, p. 17]).
* `Cslib.GameTheory.FairDivision.Indivisible.AdditiveValuation.HasCommonGoodOrder`,
  `Cslib.GameTheory.FairDivision.Indivisible.AdditiveValuation.sortedEnvyCycleSteps`,
  `Cslib.GameTheory.FairDivision.Indivisible.AdditiveValuation.sortedEnvyCycleAllocate`: common good
  ordering predicate and computable sorted envy-cycle elimination
  ([PlautRoughgarden2020, arXiv:1707.04769v3, Appendix B, Algorithm 4, p. 30]).

## Main results

* `Cslib.GameTheory.FairDivision.Indivisible.isLeximinPPMax_leximinPPAllocate`: `leximinPPAllocate`
  produces a complete `IsLeximinPPMax` allocation under `[NeZero n]`.
* `Cslib.GameTheory.FairDivision.Indivisible.IsLeximinPPMax.isEFX`: every `Leximin++` maximizer is
  `IsEFX` for identical monotone valuations allowing zero marginals
  ([PlautRoughgarden2020, arXiv:1707.04769v3, §4.2, Theorem 4.2, pp. 16–17]).
* `Cslib.GameTheory.FairDivision.Indivisible.exists_isLeximinValMax`: a plain leximin maximizer
  (`IsLeximinValMax`) exists under `[NeZero n]`.
* `Cslib.GameTheory.FairDivision.Indivisible.IsLeximinValMax.isEFX_and_isParetoOptimal`: under
  strictly positive marginals (`StrictMono v`), every plain leximin maximizer is both `IsEFX` and
  `IsParetoOptimal`
  ([PlautRoughgarden2020, arXiv:1707.04769v3, §5.1.1, Theorem 5.4, p. 20]).
* `Cslib.GameTheory.FairDivision.Indivisible.exists_additive_forall_not_isEFX_and_isParetoOptimal`:
  there exists a `2`-agent `3`-good zero-marginal additive valuation (witnessed in the proof by
  `![![2, 1, 0], ![2, 0, 1]]`) admitting no allocation that is simultaneously `IsEFX` and
  `IsParetoOptimal`
  ([PlautRoughgarden2020, arXiv:1707.04769v3, §5, Theorem 5.1, pp. 18–19]).
* `Cslib.GameTheory.FairDivision.Indivisible.MonotoneValuation.isComplete_and_isEFX_twoAgentEFX`:
  `twoAgentEFX` returns a complete `IsEFX` allocation that is envy-free for agent `1`
  ([PlautRoughgarden2020, arXiv:1707.04769v3, §4.2, Theorem 4.3, p. 18]).
* `AdditiveValuation.isComplete_and_isEFX_sortedEnvyCycleAllocate`: under a common good order `σ`,
  `sortedEnvyCycleAllocate` outputs a complete `IsEFX` allocation for all `n > 0`
  ([PlautRoughgarden2020, arXiv:1707.04769v3, Appendix B, Theorem B.1, p. 30]).

## References

* [B. Plaut, T. Roughgarden, *Almost Envy-Freeness with General Valuations*,
  SIAM J. Discrete Math. 34(2), 1039–1068, 2020; internal locators verified against open preprint
  arXiv:1707.04769v3][PlautRoughgarden2020]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.GameTheory.FairDivision.Indivisible

/-! ### Part 1: Identical valuations and sorted-list lexicographic improvement -/

/-- Replicate a single monotone bundle valuation `v` across `n` identical agents. -/
@[expose] def MonotoneValuation.identical (n : ℕ) {m : ℕ} {R : Type*} [Preorder R]
    (v : Finset (Fin m) → R) (hmono : Monotone v) : MonotoneValuation n m R where
  val _ := v
  mono _ _ _ h := hmono h

/-- Lexicographic strict improvement for ascending-sorted lists: if `l₁` and `l₂` are sorted, have
equal length, preserve counts strictly below `p`, and strictly reduce the count of `p`, then
`List.Lex (· < ·) l₁ l₂`. -/
private theorem listLex_of_pairwise_count {α : Type*} [LinearOrder α] (p : α) :
    ∀ {l₁ l₂ : List α}, l₁.length = l₂.length →
      l₁.Pairwise (· ≤ ·) → l₂.Pairwise (· ≤ ·) →
      (∀ q < p, l₁.count q = l₂.count q) → l₂.count p < l₁.count p →
      List.Lex (· < ·) l₁ l₂
  | [], _, _, _, _, _, hcnt => absurd hcnt (Nat.not_lt_zero _)
  | _ :: _, [], hlen, _, _, _, _ => nomatch hlen
  | a :: as, b :: bs, hlen, hp₁, hp₂, hbelow, hcnt => by
    rcases List.pairwise_cons.1 hp₁ with ⟨ha_le, has_pw⟩
    rcases List.pairwise_cons.1 hp₂ with ⟨_, hbs_pw⟩
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact .rel hab
    · refine .cons (listLex_of_pairwise_count p (Nat.succ.inj hlen) has_pw hbs_pw
        (fun q hqp => ?_) ?_)
      · have hq := hbelow q hqp
        simp only [List.count_cons] at hq
        omega
      · simp only [List.count_cons] at hcnt
        omega
    · have hp_mem : p ∈ a :: as := List.count_pos_iff.1 (Nat.zero_lt_of_lt hcnt)
      have hap : a ≤ p :=
        (List.mem_cons.1 hp_mem).elim (fun h => h ▸ le_rfl) (ha_le p)
      have hb_pos : 0 < (a :: as).count b := by
        rw [hbelow b (hba.trans_le hap)]
        exact List.count_pos_iff.2 List.mem_cons_self
      rcases List.mem_cons.1 (List.count_pos_iff.1 hb_pos) with rfl | hb_as
      · exact absurd hba (lt_irrefl b)
      · exact absurd (hba.trans_le (ha_le b hb_as)) (lt_irrefl b)

/-- Lexicographic improvement of `(List.ofFn f₁).mergeSort` to `(List.ofFn f₂).mergeSort` when
every changed coordinate satisfies `p ≤ f₁ k` and `p < f₂ k`, with at least one `i₀` achieving
`f₁ i₀ = p < f₂ i₀`. -/
private theorem listLex_mergeSort_ofFn {α : Type*} [LinearOrder α] {n : ℕ}
    {f₁ f₂ : Fin n → α} {p : α} {i₀ : Fin n} (hi₀_eq : f₁ i₀ = p) (hi₀_lt : p < f₂ i₀)
    (hstep : ∀ k : Fin n, f₁ k = f₂ k ∨ (p ≤ f₁ k ∧ p < f₂ k)) :
    List.Lex (· < ·) (List.ofFn f₁).mergeSort (List.ofFn f₂).mergeSort := by
  refine listLex_of_pairwise_count p (by simp)
    (List.pairwise_mergeSort' (· ≤ ·) _) (List.pairwise_mergeSort' (· ≤ ·) _) (fun q hqp => ?_) ?_
  · rw [(List.mergeSort_perm _ _).count_eq, (List.mergeSort_perm _ _).count_eq,
      List.count_ofFn, List.count_ofFn]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hstep k with heq | ⟨hf₁, hf₂⟩
    · rw [heq]
    · have h₁ : f₁ k ≠ q := fun h => not_lt_of_ge hf₁ (h ▸ hqp)
      have h₂ : f₂ k ≠ q := fun h => not_lt_of_ge hf₂.le (h ▸ hqp)
      simp only [h₁, h₂]
  · rw [(List.mergeSort_perm _ _).count_eq, (List.mergeSort_perm _ _).count_eq,
      List.count_ofFn, List.count_ofFn]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun k hk => ?_, fun hEq => ?_⟩)
    · have hk₂ : f₂ k = p := (Finset.mem_filter.1 hk).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ k, ?_⟩
      rcases hstep k with heq | ⟨-, hf₂⟩
      exacts [heq.trans hk₂, absurd (hk₂ ▸ hf₂) (lt_irrefl p)]
    · have hmem₁ : i₀ ∈ Finset.univ.filter (fun k : Fin n => f₁ k = p) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ i₀, hi₀_eq⟩
      rw [← hEq] at hmem₁
      exact lt_irrefl p ((Finset.mem_filter.1 hmem₁).2 ▸ hi₀_lt)

/-- Transferring good `g` from `j` to `i` lexicographically improves the sorted score vector
whenever `i`'s score strictly increases while `j`'s pre- and post-transfer scores exceed `i`'s
original score. -/
private theorem listLex_mergeSort_transferGood {n m : ℕ} {α : Type*} [LinearOrder α]
    (score : Finset (Fin m) → α) {A : BundleAllocation n m} {i j : Fin n} {g : Fin m}
    (hg : g ∈ A.bundle j) (hji : j ≠ i)
    (hi_lt : score (A.bundle i) < score (insert g (A.bundle i)))
    (hj₁_lt : score (A.bundle i) < score (A.bundle j))
    (hj₂_lt : score (A.bundle i) < score (A.bundle j \ {g})) :
    List.Lex (· < ·) (List.ofFn fun k => score (A.bundle k)).mergeSort
      (List.ofFn fun k => score ((A.transferGood j i g hg).bundle k)).mergeSort := by
  refine listLex_mergeSort_ofFn rfl (by rwa [A.transferGood_bundle_target j i g hg]) fun k => ?_
  by_cases hki : k = i
  · rw [hki]
    exact Or.inr ⟨le_rfl, by rwa [A.transferGood_bundle_target j i g hg]⟩
  · by_cases hkj : k = j
    · rw [hkj]
      exact Or.inr ⟨hj₁_lt.le, by rwa [A.transferGood_bundle_source g hg hji]⟩
    · exact Or.inl (by rw [A.transferGood_bundle_other g hg hki hkj])

/-! ### Part 2: `Leximin++` maximizer and identical-valuation `EFX` -/

/-- Sorted ascending `(v (A.bundle i), (A.bundle i).card)` lexicographic signature of `A`. -/
@[expose] def leximinPPSort {n m : ℕ} {R : Type*} [LinearOrder R] (v : Finset (Fin m) → R)
    (A : BundleAllocation n m) : List (R ×ₗ ℕ) :=
  (List.ofFn fun i : Fin n => toLex (v (A.bundle i), (A.bundle i).card)).mergeSort

/-- `A` is a **`Leximin++` maximizer**
([PlautRoughgarden2020, arXiv:1707.04769v3, §4.2, Algorithm 1, p. 16]) if it is complete and no
complete allocation has a lexicographically strictly larger `leximinPPSort`. -/
@[expose] def IsLeximinPPMax {n m : ℕ} {R : Type*} [LinearOrder R] (v : Finset (Fin m) → R)
    (A : BundleAllocation n m) : Prop :=
  A.IsComplete ∧ ∀ B : BundleAllocation n m, B.IsComplete →
    ¬ List.Lex (· < ·) (leximinPPSort v A) (leximinPPSort v B)

/-- Computable `Leximin++` maximizer scanning `BundleAllocation.completeAllocationList n m`. -/
@[expose] def leximinPPAllocate (n : ℕ) [NeZero n] {m : ℕ} {R : Type*} [LinearOrder R]
    (v : Finset (Fin m) → R) : BundleAllocation n m :=
  let init := BundleAllocation.ofAssignment fun _ : Fin m => (0 : Fin n)
  ((BundleAllocation.completeAllocationList n m).foldl
    (fun best B =>
      let sB := leximinPPSort v B
      if List.Lex (· < ·) best.2 sB then (B, sB) else best)
    (init, leximinPPSort v init)).1

private theorem foldl_lexMax_spec {α β : Type*} [LinearOrder β] (P : α → Prop)
    (key : α → List β) :
    ∀ (L : List α) (acc : α × List β),
      P acc.1 → acc.2 = key acc.1 → (∀ x ∈ L, P x) →
      let res := L.foldl
        (fun best x => let sx := key x; if List.Lex (· < ·) best.2 sx then (x, sx) else best) acc
      P res.1 ∧ res.2 = key res.1 ∧ acc.2 ≤ res.2 ∧ ∀ x ∈ L, key x ≤ res.2
  | [], acc, hP, hkey, _ => ⟨hP, hkey, le_rfl, fun _ h => nomatch h⟩
  | x :: xs, acc, hP, hkey, hL => by
    have hx : P x := hL x List.mem_cons_self
    have hxs : ∀ y ∈ xs, P y := fun y hy => hL y (List.mem_cons_of_mem x hy)
    let acc' := if List.Lex (· < ·) acc.2 (key x) then (x, key x) else acc
    have hstep : P acc'.1 ∧ acc'.2 = key acc'.1 ∧ acc.2 ≤ acc'.2 ∧ key x ≤ acc'.2 := by
      dsimp only [acc']
      split_ifs with hlt
      · exact ⟨hx, rfl, le_of_lt ((List.lt_iff_lex_lt _ _).2 hlt), le_rfl⟩
      · exact ⟨hP, hkey, le_rfl, le_of_not_gt fun h => hlt ((List.lt_iff_lex_lt _ _).1 h)⟩
    obtain ⟨hP', hkey', hacc_le, hx_le⟩ := hstep
    obtain ⟨hP₂, hkey₂, hacc'_le, hxs_le⟩ := foldl_lexMax_spec P key xs acc' hP' hkey' hxs
    refine ⟨hP₂, hkey₂, hacc_le.trans hacc'_le, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hyxs
    exacts [hx_le.trans hacc'_le, hxs_le y hyxs]

private theorem foldl_lexMax_isMax {n m : ℕ} [NeZero n] {β : Type*} [LinearOrder β]
    (key : BundleAllocation n m → List β) :
    let init := BundleAllocation.ofAssignment fun _ : Fin m => (0 : Fin n)
    let A := ((BundleAllocation.completeAllocationList n m).foldl
      (fun best B =>
        let sB := key B
        if List.Lex (· < ·) best.2 sB then (B, sB) else best)
      (init, key init)).1
    A.IsComplete ∧ ∀ B : BundleAllocation n m, B.IsComplete →
      ¬ List.Lex (· < ·) (key A) (key B) := by
  let init := BundleAllocation.ofAssignment fun _ : Fin m => (0 : Fin n)
  obtain ⟨hcomp, hsort, -, hmax⟩ := foldl_lexMax_spec BundleAllocation.IsComplete key
    (BundleAllocation.completeAllocationList n m) (init, key init)
    (BundleAllocation.isComplete_ofAssignment _) rfl
    (fun _ h => BundleAllocation.mem_completeAllocationList_iff.1 h)
  refine ⟨hcomp, fun B hB hlex => ?_⟩
  have hle := hmax B (BundleAllocation.mem_completeAllocationList_iff.2 hB)
  rw [hsort] at hle
  exact not_lt_of_ge hle ((List.lt_iff_lex_lt _ _).2 hlex)

/-- `leximinPPAllocate n v` produces a complete `IsLeximinPPMax` allocation. -/
theorem isLeximinPPMax_leximinPPAllocate (n : ℕ) [NeZero n] {m : ℕ} {R : Type*} [LinearOrder R]
    (v : Finset (Fin m) → R) : IsLeximinPPMax v (leximinPPAllocate n v) :=
  foldl_lexMax_isMax (leximinPPSort v)

/-- **Plaut–Roughgarden Identical-Valuation `EFX` Theorem**
([PlautRoughgarden2020, arXiv:1707.04769v3, §4.2, Theorem 4.2, pp. 16–17]): for every monotone
valuation `v` (allowing zero marginals), every `Leximin++` maximizer is `EFX`. -/
theorem IsLeximinPPMax.isEFX {n m : ℕ} {R : Type*} [LinearOrder R] {v : Finset (Fin m) → R}
    (hmono : Monotone v) {A : BundleAllocation n m} (hmax : IsLeximinPPMax v A) :
    (MonotoneValuation.identical n v hmono).IsEFX A := by
  intro i j g hg
  simp only [MonotoneValuation.identical]
  by_contra hnot
  have hlt : v (A.bundle i) < v (A.bundle j \ {g}) := lt_of_not_ge hnot
  have hji : j ≠ i := fun heq => lt_irrefl _ (hlt.trans_le (heq ▸ hmono Finset.sdiff_subset))
  have hgi : g ∉ A.bundle i := fun hmem => hji (A.eq_of_mem_bundle hg hmem)
  have hi_lt : toLex (v (A.bundle i), (A.bundle i).card) <
      toLex (v (insert g (A.bundle i)), (insert g (A.bundle i)).card) := by
    rw [Prod.Lex.toLex_lt_toLex]
    rcases lt_or_eq_of_le (hmono (Finset.subset_insert g (A.bundle i))) with hv | hv
    · exact Or.inl hv
    · exact Or.inr ⟨hv, by rw [Finset.card_insert_of_notMem hgi]; exact Nat.lt_succ_self _⟩
  exact hmax.2 (A.transferGood j i g hg) (A.isComplete_transferGood j i g hg hmax.1)
    (listLex_mergeSort_transferGood (fun S => toLex (v S, S.card)) hg hji hi_lt
      (Prod.Lex.toLex_lt_toLex.2 (Or.inl (hlt.trans_le (hmono Finset.sdiff_subset))))
      (Prod.Lex.toLex_lt_toLex.2 (Or.inl hlt)))

/-! ### Part 3: Plain leximin (`EFX + PO`) under strict marginals and zero-marginal impossibility -/

/-- Plain ascending-sorted value vector `(v (A.bundle i))`. -/
@[expose] def leximinValSort {n m : ℕ} {R : Type*} [LinearOrder R] (v : Finset (Fin m) → R)
    (A : BundleAllocation n m) : List R :=
  (List.ofFn fun i : Fin n => v (A.bundle i)).mergeSort

/-- `A` maximizes `leximinValSort` lexicographically over all complete allocations
([PlautRoughgarden2020, arXiv:1707.04769v3, §4.1, Algorithm 1, pp. 15–16]). -/
@[expose] def IsLeximinValMax {n m : ℕ} {R : Type*} [LinearOrder R] (v : Finset (Fin m) → R)
    (A : BundleAllocation n m) : Prop :=
  A.IsComplete ∧ ∀ B : BundleAllocation n m, B.IsComplete →
    ¬ List.Lex (· < ·) (leximinValSort v A) (leximinValSort v B)

/-- Under `[NeZero n]`, a plain leximin maximizer (`IsLeximinValMax v A`) always exists. -/
theorem exists_isLeximinValMax (n : ℕ) [NeZero n] {m : ℕ} {R : Type*} [LinearOrder R]
    (v : Finset (Fin m) → R) : ∃ A : BundleAllocation n m, IsLeximinValMax v A :=
  ⟨_, foldl_lexMax_isMax (leximinValSort v)⟩

/-- Under strictly positive marginals (`StrictMono v`), every `IsLeximinValMax` allocation is
simultaneously `IsEFX` and `IsParetoOptimal`
([PlautRoughgarden2020, arXiv:1707.04769v3, §5.1.1, Theorem 5.4, p. 20]); by
`exists_isLeximinValMax`, such a maximizer exists whenever `[NeZero n]`. -/
theorem IsLeximinValMax.isEFX_and_isParetoOptimal {n m : ℕ} {R : Type*} [LinearOrder R]
    {v : Finset (Fin m) → R} (hstrict : StrictMono v) {A : BundleAllocation n m}
    (hmax : IsLeximinValMax v A) :
    (MonotoneValuation.identical n v hstrict.monotone).IsEFX A ∧
      (MonotoneValuation.identical n v hstrict.monotone).IsParetoOptimal A := by
  refine ⟨fun i j g hg => ?_, ⟨hmax.1, ?_⟩⟩
  · simp only [MonotoneValuation.identical]
    by_contra hnot
    have hlt : v (A.bundle i) < v (A.bundle j \ {g}) := lt_of_not_ge hnot
    have hji : j ≠ i :=
      fun heq => lt_irrefl _ (hlt.trans_le (heq ▸ hstrict.monotone Finset.sdiff_subset))
    have hgi : g ∉ A.bundle i := fun hmem => hji (A.eq_of_mem_bundle hg hmem)
    exact hmax.2 (A.transferGood j i g hg) (A.isComplete_transferGood j i g hg hmax.1)
      (listLex_mergeSort_transferGood v hg hji (hstrict (Finset.ssubset_insert hgi))
        (hlt.trans_le (hstrict.monotone Finset.sdiff_subset)) hlt)
  · rintro ⟨B, hB, hle, i₀, hi₀⟩
    simp only [MonotoneValuation.identical] at hle hi₀
    let S : Finset (Fin n) := Finset.univ.filter fun k => v (A.bundle k) < v (B.bundle k)
    have hSne : S.Nonempty := ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ i₀, hi₀⟩⟩
    let p : R := (S.image fun k => v (A.bundle k)).min' (hSne.image _)
    obtain ⟨i₁, hi₁S, hi₁_eq⟩ : ∃ i₁ ∈ S, v (A.bundle i₁) = p :=
      Finset.mem_image.1 ((S.image fun k => v (A.bundle k)).min'_mem (hSne.image _))
    have hi₁_lt : p < v (B.bundle i₁) := hi₁_eq ▸ (Finset.mem_filter.1 hi₁S).2
    refine hmax.2 B hB (listLex_mergeSort_ofFn hi₁_eq hi₁_lt fun k => ?_)
    by_cases hkS : k ∈ S
    · have hp_le : p ≤ v (A.bundle k) := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hkS)
      exact Or.inr ⟨hp_le, hp_le.trans_lt (Finset.mem_filter.1 hkS).2⟩
    · have hnot_lt : ¬ v (A.bundle k) < v (B.bundle k) :=
        fun h => hkS (Finset.mem_filter.2 ⟨Finset.mem_univ k, h⟩)
      exact Or.inl (le_antisymm (hle k) (le_of_not_gt hnot_lt))

/-- **Plaut–Roughgarden `EFX + PO` Zero-Marginal Impossibility**
([PlautRoughgarden2020, arXiv:1707.04769v3, §5, Theorem 5.1, pp. 18–19]): there exists a `2`-agent
`3`-good additive valuation (witnessed in the proof by
`w = ![![2, 1, 0], ![2, 0, 1]] : Fin 2 → Fin 3 → ℕ`) admitting no `IsEFX ∧ IsParetoOptimal`
allocation. -/
theorem exists_additive_forall_not_isEFX_and_isParetoOptimal :
    ∃ W : AdditiveValuation 2 3 ℕ, ∀ A : BundleAllocation 2 3,
      ¬ (W.toMonotoneValuation.IsEFX A ∧ W.toMonotoneValuation.IsParetoOptimal A) := by
  let W : AdditiveValuation 2 3 ℕ :=
    { weight := ![![2, 1, 0], ![2, 0, 1]]
      weight_nonneg := fun _ _ => Nat.zero_le _ }
  refine ⟨W, fun A ⟨hEFX, hcomp, hnoPO⟩ => ?_⟩
  have hzero_not {s t : Fin 2} (hst : s ≠ t) {g : Fin 3} (hws : W.weight s g = 0)
      (hwt : 0 < W.weight t g) : g ∉ A.bundle s := fun hgs => by
    let B := A.transferGood s t g hgs
    have hgt : g ∉ A.bundle t := fun h => hst (A.eq_of_mem_bundle hgs h)
    have hBt : W.bundleVal t (B.bundle t) = W.bundleVal t (A.bundle t) + W.weight t g := by
      rw [A.transferGood_bundle_target s t g hgs, W.bundleVal_insert hgt]
    have hBs : W.bundleVal s (B.bundle s) = W.bundleVal s (A.bundle s) := by
      have h := W.bundleVal_sdiff_singleton_add (i := s) hgs
      rw [hws, Nat.add_zero] at h
      rw [A.transferGood_bundle_source g hgs hst]
      exact h
    refine hnoPO ⟨B, A.isComplete_transferGood s t g hgs hcomp, fun i => ?_, t, ?_⟩
    · rcases eq_or_ne i t with rfl | hit
      · simp only [W.toMonotoneValuation_val, hBt]
        omega
      · have his : i = s := by omega
        simp only [his, W.toMonotoneValuation_val, hBs, le_rfl]
    · simp only [W.toMonotoneValuation_val, hBt]
      omega
  have h1_not_1 : (1 : Fin 3) ∉ A.bundle 1 := hzero_not (t := 0) (by decide) rfl (by decide)
  have h2_not_0 : (2 : Fin 3) ∉ A.bundle 0 := hzero_not (t := 1) (by decide) rfl (by decide)
  have hmem01 (g : Fin 3) : g ∈ A.bundle 0 ∨ g ∈ A.bundle 1 := by
    obtain ⟨i, hi⟩ := hcomp g
    exact match i with | 0 => Or.inl hi | 1 => Or.inr hi
  have hkill {a b : Fin 2} (hab : a ≠ b) {ga gb : Fin 3} (hgb : gb ∈ A.bundle b)
      (hgb_not_a : gb ∉ A.bundle a) (h0b : (0 : Fin 3) ∈ A.bundle b) (hne : (0 : Fin 3) ≠ gb)
      (hcover : ∀ g : Fin 3, g = 0 ∨ g = gb ∨ g = ga)
      (hlow : 2 ≤ W.weight a 0) (hhigh : W.weight a ga ≤ 1) : False := by
    have h0_not_a : (0 : Fin 3) ∉ A.bundle a := fun h => hab (A.eq_of_mem_bundle h h0b)
    have hsub : A.bundle a ⊆ {ga} := fun g hg => by
      rcases hcover g with rfl | rfl | rfl
      · exact absurd hg h0_not_a
      · exact absurd hg hgb_not_a
      · exact Finset.mem_singleton_self _
    have h1 : W.weight a 0 ≤ W.bundleVal a (A.bundle b \ {gb}) := by
      simpa only [W.toMonotoneValuation_val, AdditiveValuation.bundleVal_singleton] using
        W.toMonotoneValuation.mono a
          (Finset.singleton_subset_iff.2 (Finset.mem_sdiff.2 ⟨h0b, by simp [hne]⟩))
    have h2 : W.bundleVal a (A.bundle a) ≤ W.weight a ga := by
      simpa only [W.toMonotoneValuation_val, AdditiveValuation.bundleVal_singleton] using
        W.toMonotoneValuation.mono a hsub
    have h3 : W.bundleVal a (A.bundle b \ {gb}) ≤ W.bundleVal a (A.bundle a) := hEFX a b gb hgb
    omega
  rcases hmem01 0 with h0_in_0 | h0_in_1
  · exact hkill (a := 1) (b := 0) (by decide) (ga := 2) ((hmem01 1).resolve_right h1_not_1)
      h1_not_1 h0_in_0 (by decide) (by decide) (by decide) (by decide)
  · exact hkill (a := 0) (b := 1) (by decide) (ga := 1) ((hmem01 2).resolve_left h2_not_0)
      h2_not_0 h0_in_1 (by decide) (by decide) (by decide) (by decide)

/-! ### Part 4: `2`-agent distinct monotone cut-and-choose `EFX` -/

/-- **Plaut–Roughgarden `2`-Agent Cut-and-Choose `EFX`**
([PlautRoughgarden2020, arXiv:1707.04769v3, §4.2, Algorithm 2, p. 17]): agent `0` partitions via
`leximinPPAllocate 2 (V.val 0)` and agent `1` takes her preferred piece. -/
@[expose] def MonotoneValuation.twoAgentEFX {m : ℕ} {R : Type*} [LinearOrder R]
    (V : MonotoneValuation 2 m R) : BundleAllocation 2 m :=
  let C := leximinPPAllocate 2 (V.val 0)
  if V.val 1 (C.bundle 1) ≤ V.val 1 (C.bundle 0) then C.relabel (Equiv.swap 0 1) else C

/-- `twoAgentEFX` outputs a complete `IsEFX` allocation that is envy-free for agent `1`
([PlautRoughgarden2020, arXiv:1707.04769v3, §4.2, Theorem 4.3, p. 18]). -/
theorem MonotoneValuation.isComplete_and_isEFX_twoAgentEFX {m : ℕ} {R : Type*} [LinearOrder R]
    (V : MonotoneValuation 2 m R) :
    V.twoAgentEFX.IsComplete ∧ V.IsEFX V.twoAgentEFX ∧
      V.val 1 (V.twoAgentEFX.bundle 0) ≤ V.val 1 (V.twoAgentEFX.bundle 1) := by
  let C := leximinPPAllocate 2 (V.val 0)
  have hC_max : IsLeximinPPMax (V.val 0) C := isLeximinPPMax_leximinPPAllocate 2 (V.val 0)
  have hC_efx := hC_max.isEFX fun _ _ h => V.mono 0 h
  have hfinish (σ : Equiv.Perm (Fin 2))
      (h1 : V.val 1 ((C.relabel σ).bundle 0) ≤ V.val 1 ((C.relabel σ).bundle 1)) :
      (C.relabel σ).IsComplete ∧ V.IsEFX (C.relabel σ) ∧
        V.val 1 ((C.relabel σ).bundle 0) ≤ V.val 1 ((C.relabel σ).bundle 1) := by
    refine ⟨(BundleAllocation.isComplete_relabel σ).2 hC_max.1, fun i j g hg => ?_, h1⟩
    match i with
    | 0 => exact hC_efx (σ 0) (σ j) g hg
    | 1 =>
      match j with
      | 0 => exact (V.mono 1 Finset.sdiff_subset).trans h1
      | 1 => exact V.mono 1 Finset.sdiff_subset
  dsimp only [twoAgentEFX]
  by_cases h : V.val 1 (C.bundle 1) ≤ V.val 1 (C.bundle 0)
  · rw [ite_eq_left h]
    exact hfinish (Equiv.swap 0 1) (by simpa only [BundleAllocation.relabel_bundle,
      Equiv.swap_apply_left, Equiv.swap_apply_right] using h)
  · rw [ite_eq_right h]
    exact hfinish (Equiv.refl (Fin 2)) (le_of_not_ge h)

/-! ### Part 5: General-`n` common-order additive `EFX` -/

/-- Common good ordering `σ : Equiv.Perm (Fin m)`: all agents rank `σ 0 ≥ σ 1 ≥ … ≥ σ (m - 1)`. -/
@[expose] def AdditiveValuation.HasCommonGoodOrder {n m : ℕ} {R : Type*} [AddCommMonoid R]
    [PartialOrder R] (W : AdditiveValuation n m R) (σ : Equiv.Perm (Fin m)) : Prop :=
  ∀ i : Fin n, Antitone (W.weight i ∘ σ)

/-- Stepwise sorted envy-cycle elimination allocating `σ 0, …, σ (k - 1)`. -/
@[expose] def AdditiveValuation.sortedEnvyCycleSteps {n m : ℕ} {R : Type*} [AddCommMonoid R]
    [LinearOrder R] [IsOrderedAddMonoid R] (W : AdditiveValuation n m R) (hn : 0 < n)
    (σ : Equiv.Perm (Fin m)) : ∀ k ≤ m, BundleAllocation n m
  | 0, _ => BundleAllocation.empty
  | k + 1, hk =>
    let prev := W.sortedEnvyCycleSteps hn σ k (Nat.le_of_succ_le hk)
    let cyc := W.toMonotoneValuation.eliminateCycles hn prev
    let g : Fin m := σ ⟨k, hk⟩
    if hg : g ∉ cyc.alloc.allocatedGoods then cyc.alloc.giveGood cyc.source g hg else cyc.alloc

/-- Executable sorted envy-cycle elimination allocating `σ 0, …, σ (m - 1)` in decreasing order. -/
@[expose] def AdditiveValuation.sortedEnvyCycleAllocate {n m : ℕ} {R : Type*} [AddCommMonoid R]
    [LinearOrder R] [IsOrderedAddMonoid R] (W : AdditiveValuation n m R) (hn : 0 < n)
    (σ : Equiv.Perm (Fin m)) : BundleAllocation n m :=
  W.sortedEnvyCycleSteps hn σ m le_rfl

private theorem isEFX_relabel_of_le {n m : ℕ} {R : Type*} [LinearOrder R]
    {V : MonotoneValuation n m R} {A : BundleAllocation n m} (hEFX : V.IsEFX A)
    {τ : Equiv.Perm (Fin n)} (himp : ∀ i : Fin n, V.val i (A.bundle i) ≤ V.val i (A.bundle (τ i))) :
    V.IsEFX (A.relabel τ) :=
  fun i j g hg => (hEFX i (τ j) g hg).trans (himp i)

private theorem isEFX_eliminateCyclesAux {n m : ℕ} {R : Type*} [LinearOrder R]
    (V : MonotoneValuation n m R) (hn : 0 < n) :
    ∀ (fuel : ℕ) {A : BundleAllocation n m}, V.IsEFX A →
      V.IsEFX (V.eliminateCyclesAux hn fuel A).alloc
  | 0, _, hEFX => by
    dsimp only [MonotoneValuation.eliminateCyclesAux]
    split_ifs <;> exact hEFX
  | f + 1, A, hEFX => by
    dsimp only [MonotoneValuation.eliminateCyclesAux]
    split_ifs with h
    · exact hEFX
    · exact isEFX_eliminateCyclesAux V hn f (isEFX_relabel_of_le hEFX fun x =>
        ((V.envyCyclePerm_spec hn A h).1 x).elim (fun hx => by rw [hx]) le_of_lt)

/-- Giving a fresh good `g` to an unenvied agent `s` preserves `IsEFX` for an additive valuation
whenever every agent values `g` no more than every good already held by `s`. -/
private theorem isEFX_giveGood_of_weight_le {n m : ℕ} {R : Type*} [AddCommMonoid R]
    [LinearOrder R] [IsOrderedAddMonoid R] {W : AdditiveValuation n m R}
    {A : BundleAllocation n m} {s : Fin n} {g : Fin m}
    (hEFX : W.toMonotoneValuation.IsEFX A) (hUn : W.toMonotoneValuation.IsUnenvied A s)
    (hg : g ∉ A.allocatedGoods)
    (hle : ∀ (a : Fin n), ∀ g' ∈ A.bundle s, W.weight a g ≤ W.weight a g') :
    W.toMonotoneValuation.IsEFX (A.giveGood s g hg) := by
  intro a j g' hg'
  have hmono_a : W.bundleVal a (A.bundle a) ≤ W.bundleVal a ((A.giveGood s g hg).bundle a) := by
    by_cases has : a = s
    · rw [has, BundleAllocation.giveGood_bundle_self]
      exact W.toMonotoneValuation.mono s (Finset.subset_insert _ _)
    · rw [BundleAllocation.giveGood_bundle_of_ne _ g hg has]
  rcases eq_or_ne s j with rfl | hsj
  · rw [BundleAllocation.giveGood_bundle_self] at hg' ⊢
    have hg_not : g ∉ A.bundle s := fun hmem => hg (BundleAllocation.mem_allocatedGoods.2 ⟨s, hmem⟩)
    have hUn_le : W.bundleVal a (A.bundle s) ≤ W.bundleVal a (A.bundle a) := not_lt.1 (hUn a)
    rcases eq_or_ne g' g with rfl | hne
    · rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hg_not]
      exact hUn_le.trans hmono_a
    · have hg'S : g' ∈ A.bundle s := (Finset.mem_insert.1 hg').resolve_left hne
      have hins_eq : insert g (A.bundle s) \ {g'} = insert g (A.bundle s \ {g'}) := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hy, hyne⟩ => hy.elim Or.inl fun h => Or.inr ⟨h, hyne⟩,
          fun hy => hy.elim (fun h => ⟨Or.inl h, h ▸ hne.symm⟩) fun ⟨h, hyne⟩ => ⟨Or.inr h, hyne⟩⟩
      have hg_not' : g ∉ A.bundle s \ {g'} := fun h => hg_not (Finset.mem_sdiff.1 h).1
      calc W.bundleVal a (insert g (A.bundle s) \ {g'})
          = W.bundleVal a (A.bundle s \ {g'}) + W.weight a g := by
            rw [hins_eq, W.bundleVal_insert hg_not']
        _ ≤ W.bundleVal a (A.bundle s \ {g'}) + W.weight a g' :=
            add_le_add_right (hle a g' hg'S) _
        _ = W.bundleVal a (A.bundle s) := W.bundleVal_sdiff_singleton_add hg'S
        _ ≤ W.bundleVal a ((A.giveGood s g hg).bundle a) := hUn_le.trans hmono_a
  · rw [BundleAllocation.giveGood_bundle_of_ne _ g hg hsj.symm] at hg' ⊢
    exact (hEFX a j g' hg').trans hmono_a

private theorem sortedEnvyCycleSteps_spec {n m : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R]
    [IsOrderedAddMonoid R] (W : AdditiveValuation n m R) (hn : 0 < n) {σ : Equiv.Perm (Fin m)}
    (hord : W.HasCommonGoodOrder σ) :
    ∀ (k : ℕ) (hk : k ≤ m),
      let res := W.sortedEnvyCycleSteps hn σ k hk
      W.toMonotoneValuation.IsEFX res ∧
        ∀ x : Fin m, x ∈ res.allocatedGoods ↔ (σ.symm x).val < k
  | 0, _ =>
    ⟨W.toMonotoneValuation.isEnvyFree_empty.isEFX,
      fun _ => by simp [AdditiveValuation.sortedEnvyCycleSteps]⟩
  | k + 1, hk => by
    obtain ⟨hEFX_prev, halloc_prev⟩ :=
      sortedEnvyCycleSteps_spec W hn hord k (Nat.le_of_succ_le hk)
    set prev := W.sortedEnvyCycleSteps hn σ k (Nat.le_of_succ_le hk)
    set V := W.toMonotoneValuation
    set cyc := V.eliminateCycles hn prev
    obtain ⟨hUn, -, halloc_cyc, -⟩ := V.eliminateCycles_spec hn hEFX_prev.isEF1
    have hEFX_cyc : V.IsEFX cyc.alloc :=
      isEFX_eliminateCyclesAux V hn (V.envyEdgeCount prev) hEFX_prev
    let g : Fin m := σ ⟨k, hk⟩
    have hg : g ∉ cyc.alloc.allocatedGoods := by
      rw [halloc_cyc, halloc_prev]
      simp [g]
    dsimp only [AdditiveValuation.sortedEnvyCycleSteps]
    rw [dite_eq_left hg]
    refine ⟨isEFX_giveGood_of_weight_le hEFX_cyc hUn hg fun a g' hg' => ?_, fun x => ?_⟩
    · have hg'_lt : (σ.symm g').val < k :=
        (halloc_prev g').1 (halloc_cyc ▸ BundleAllocation.mem_allocatedGoods.2 ⟨cyc.source, hg'⟩)
      have h := hord a (Fin.le_iff_val_le_val.2 hg'_lt.le : σ.symm g' ≤ ⟨k, hk⟩)
      simpa only [Function.comp_apply, σ.apply_symm_apply] using h
    · rw [BundleAllocation.allocatedGoods_giveGood, halloc_cyc, Finset.mem_insert, halloc_prev]
      constructor
      · rintro (rfl | hlt)
        · simp
        · omega
      · intro hlt
        rcases eq_or_ne (σ.symm x).val k with heq | hne
        · left
          simpa only [σ.apply_symm_apply] using congrArg σ (Fin.ext heq : σ.symm x = ⟨k, hk⟩)
        · exact Or.inr (by omega)

/-- **General-`n` Common-Order Additive `EFX`**
([PlautRoughgarden2020, arXiv:1707.04769v3, Appendix B, Algorithm 4 & Theorem B.1, p. 30]):
whenever all `n > 0` additive agents share good ordering `σ`, `sortedEnvyCycleAllocate` outputs a
complete `IsEFX` allocation. -/
theorem AdditiveValuation.isComplete_and_isEFX_sortedEnvyCycleAllocate {n m : ℕ} {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R] (W : AdditiveValuation n m R)
    (hn : 0 < n) {σ : Equiv.Perm (Fin m)} (hord : W.HasCommonGoodOrder σ) :
    (W.sortedEnvyCycleAllocate hn σ).IsComplete ∧
      W.toMonotoneValuation.IsEFX (W.sortedEnvyCycleAllocate hn σ) := by
  obtain ⟨hEFX, halloc⟩ := sortedEnvyCycleSteps_spec W hn hord m le_rfl
  refine ⟨BundleAllocation.isComplete_iff_allocatedGoods_eq_univ.2 (Finset.ext fun x => ?_), hEFX⟩
  simp [sortedEnvyCycleAllocate, halloc x, (σ.symm x).isLt]

end Cslib.GameTheory.FairDivision.Indivisible
