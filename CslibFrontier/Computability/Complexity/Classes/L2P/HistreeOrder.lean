/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.S2P.Histree
public import CslibFrontier.Computability.Complexity.Classes.S2P.RangeAvoidance

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.BitString.List.Binary
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD

/-!
# Strict linear orderings and the two-tree `Histree` linear order

This module develops finite strict linear order combinators and upgrades Zeyong Li's two-tree
GGM `HistreeDesc` selector (`Cslib.Complexity.HistreeDesc`, `Cslib.Complexity.avoidSelectBits`
[Li2024]) into an exact **strict linear order** (`twoTreeOrderLt`) on fixed-width witness bit
implementing the linear-ordering principle (`LOP`) construction of Korten and Pitassi
[KortenPitassi2024].

## Proof architecture

1. **Finite strict linear order combinators (`IsStrictLinearOrder`):**
   * `exists_unique_min_of_isStrictLinearOrder`: every strict linear order on a nonempty finite
     type has a unique minimum element.
   * `isStrictLinearOrder_pullback`: pulling back a strict linear order along any projection with a
     tie-breaking strict linear order yields a strict linear order.
   * `isStrictLinearOrder_lexProduct`: dependent lexicographic composition of strict linear orders
     is a strict linear order whose unique minimum is the pair of unique minima.
   * `isStrictLinearOrder_firstDiff`: history-dependent first-difference ordering on sequences
     indexed by a finite strict linear order is always a strict linear order.
2. **Single-tree `Histree` strict linear order (`histreeDescLt`, `histreeBitsLt`):**
   * Each well-formed `HistreeDesc` determines an action trace (`label v`, `fail`, `after`) across
     all post-order tree nodes `|u| ≤ d`.
   * Comparing two descriptions at their post-order-first disagreeing node—preferring `.label` over
     `.fail`, lexicographically smaller colliding preimages at internal nodes, and the locally
     resolved target leaf bit via `leafRankLt` at leaves—agrees identically with the polynomial-time
     tree-descent comparator `histreeDescLt` and is therefore a strict linear order.
   * Minimality alone proves that the unique minimum `D*` either fails at a genuine non-image
     `D*.vL ++ D*.vR ∉ Range(C)` or compresses all `2 ^ d` leaves faithfully to the target
     self-reducible function `f`.
3. **Two-tree Range-Avoidance linear order (`twoTreeOrderLt`, `twoTreeExtract`):**
   * Composing the Tree-1 and Tree-2 `Histree` linear orders lexicographically yields a
     polynomial-time strict linear order on `avoidWitnessLen N`-bit strings whose unique minimum
     deterministically extracts a `2 * N`-bit string outside `Range(C)`.

## Main definitions

* `Cslib.Complexity.IsStrictLinearOrder`: irreflexive, transitive, total Boolean relation
  (equivalent to Mathlib's `IsStrictTotalOrder` via `IsStrictLinearOrder.isStrictTotalOrder`).
* `Cslib.Complexity.leafRankLt`: strict linear order on `N`-bit strings preferring the honest leaf.
* `Cslib.Complexity.histreeDescLt`, `Cslib.Complexity.histreeBitsLt`: polynomial-time strict linear
  order on `HistreeDesc` and on fixed-width bit strings (reusing `Cslib.Complexity.evalDesc`).
* `Cslib.Complexity.twoTreeOrderLt`, `Cslib.Complexity.twoTreeExtract`: two-tree strict linear
  order and deterministic non-image extractor for length-doubling maps `C : {0, 1}^N → {0, 1}^{2N}`
  (reusing `Cslib.Complexity.inRangeViaG1` and `Cslib.Complexity.lexFirstNonImage`).

## Main results

* `Cslib.Complexity.exists_unique_min_of_isStrictLinearOrder`
* `Cslib.Complexity.isStrictLinearOrder_pullback`, `Cslib.Complexity.isStrictLinearOrder_lexProduct`
* `Cslib.Complexity.isStrictLinearOrder_firstDiff`
* `Cslib.Complexity.isStrictLinearOrder_histreeBitsLt`
* `Cslib.Complexity.isStrictLinearOrder_twoTreeOrderLt`
* `Cslib.Complexity.twoTreeExtract_min_spec`
* `Cslib.Complexity.computableInPolyTime_twoTreeOrderLt`,
  `Cslib.Complexity.computableInPolyTime_twoTreeExtract`

## References

* [O. Korten and T. Pitassi, *Strong vs. Weak Range Avoidance and the Linear Ordering
  Principle*][KortenPitassi2024]
* [Z. Li, *Symmetric Exponential Time Requires Near-Maximum Circuit Size: Simplified, Truly
  Uniform*][Li2024]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-! ### 1. Finite strict linear orders and combinators -/

/-- A Boolean binary relation `lt` on `α` is a **strict linear order** when it is irreflexive,
transitive, and total (trichotomous on distinct elements). -/
@[expose] def IsStrictLinearOrder {α : Type} (lt : α → α → Bool) : Prop :=
  (∀ x, lt x x = false) ∧
  (∀ x y z, lt x y = true → lt y z = true → lt x z = true) ∧
  (∀ x y, x ≠ y → lt x y = true ∨ lt y x = true)

theorem IsStrictLinearOrder.irrefl {α : Type} {lt : α → α → Bool}
    (h : IsStrictLinearOrder lt) (x : α) : lt x x = false :=
  h.1 x

theorem IsStrictLinearOrder.trans {α : Type} {lt : α → α → Bool}
    (h : IsStrictLinearOrder lt) {x y z : α} (hxy : lt x y = true) (hyz : lt y z = true) :
    lt x z = true :=
  h.2.1 x y z hxy hyz

theorem IsStrictLinearOrder.total {α : Type} {lt : α → α → Bool}
    (h : IsStrictLinearOrder lt) {x y : α} (hne : x ≠ y) :
    lt x y = true ∨ lt y x = true :=
  h.2.2 x y hne

theorem IsStrictLinearOrder.asymm {α : Type} {lt : α → α → Bool}
    (h : IsStrictLinearOrder lt) {x y : α} (hxy : lt x y = true) : lt y x = false :=
  Bool.eq_false_iff.2 fun hyx => Bool.noConfusion ((h.trans hxy hyx).symm.trans (h.irrefl x))

theorem IsStrictLinearOrder.ne_of_lt {α : Type} {lt : α → α → Bool}
    (h : IsStrictLinearOrder lt) {x y : α} (hxy : lt x y = true) : x ≠ y :=
  fun heq => Bool.noConfusion ((heq ▸ hxy).symm.trans (h.irrefl y))

theorem IsStrictLinearOrder.eq_of_not_lt_not_lt {α : Type} {lt : α → α → Bool}
    (h : IsStrictLinearOrder lt) {x y : α} (h1 : lt x y = false) (h2 : lt y x = false) :
    x = y := by
  by_contra hne
  rcases h.total hne with hxy | hyx
  · exact Bool.noConfusion (h1.symm.trans hxy)
  · exact Bool.noConfusion (h2.symm.trans hyx)

theorem IsStrictLinearOrder.not_lt_eq_lt_swap {α : Type} {lt : α → α → Bool}
    (h : IsStrictLinearOrder lt) {x y : α} (hne : x ≠ y) : (!lt x y) = lt y x := by
  cases hxy : lt x y
  · rcases h.total hne with h1 | h2
    · exact absurd (hxy.symm.trans h1) Bool.noConfusion
    · simp [h2]
  · simp [h.asymm hxy]

/-- A Boolean-valued `IsStrictLinearOrder` induces a Mathlib `IsStrictTotalOrder` on
`fun x y => lt x y = true`. -/
theorem IsStrictLinearOrder.isStrictTotalOrder {α : Type} {lt : α → α → Bool}
    (h : IsStrictLinearOrder lt) : IsStrictTotalOrder α (fun x y => lt x y = true) where
  irrefl x hx := Bool.noConfusion (hx.symm.trans (h.irrefl x))
  trans _ _ _ hxy hyz := h.trans hxy hyz
  trichotomous _ _ h1 h2 :=
    h.eq_of_not_lt_not_lt (Bool.eq_false_iff.2 h1) (Bool.eq_false_iff.2 h2)

/-- Any irreflexive, transitive Boolean relation on a nonempty finite set has a minimal element. -/
theorem exists_minimal_of_irrefl_trans {α : Type} {lt : α → α → Bool}
    (hirr : ∀ x, lt x x = false)
    (htrans : ∀ x y z, lt x y = true → lt y z = true → lt x z = true)
    (S : Finset α) (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ y ∈ S, lt y m = false := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    obtain ⟨x, hx⟩ := hS
    by_cases hmin : ∀ y ∈ S, lt y x = false
    · exact ⟨x, hx, hmin⟩
    · push Not at hmin
      obtain ⟨y₀, hy₀, hy₀x⟩ := hmin
      have hy₀x' : lt y₀ x = true := Bool.eq_true_of_not_eq_false hy₀x
      let T : Finset α := S.filter fun y => lt y x = true
      have hT_sub : T ⊆ S := Finset.filter_subset _ S
      have hT_ne : T.Nonempty := ⟨y₀, Finset.mem_filter.2 ⟨hy₀, hy₀x'⟩⟩
      have hx_not : x ∉ T := fun hmem =>
        Bool.noConfusion ((Finset.mem_filter.1 hmem).2.symm.trans (hirr x))
      have hT_lt : T.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨hT_sub, fun heq => hx_not (heq ▸ hx)⟩)
      obtain ⟨m, hmT, hm_min⟩ := ih T.card hT_lt T hT_ne rfl
      refine ⟨m, hT_sub hmT, fun z hz => Bool.eq_false_iff.2 fun hzm => ?_⟩
      have hzT : z ∈ T :=
        Finset.mem_filter.2 ⟨hz, htrans z m x hzm (Finset.mem_filter.1 hmT).2⟩
      exact Bool.noConfusion ((hm_min z hzT).symm.trans hzm)

/-- Every strict linear order on a nonempty finite type has a **unique minimum** element `m`
satisfying `lt m y = true` for all `y ≠ m` and `lt y m = false` for all `y`. -/
theorem exists_unique_min_of_isStrictLinearOrder {α : Type} [Finite α] [Nonempty α]
    {lt : α → α → Bool} (h : IsStrictLinearOrder lt) :
    ∃! m : α, ∀ y : α, lt y m = false := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨m, -, hm⟩ := exists_minimal_of_irrefl_trans h.irrefl (fun _ _ _ => h.trans)
    Finset.univ Finset.univ_nonempty
  refine ⟨m, fun y => hm y (Finset.mem_univ y), fun m' hm' => ?_⟩
  exact h.eq_of_not_lt_not_lt (hm m' (Finset.mem_univ m')) (hm' m)

/-- At the minimum `m` of a strict linear order, `lt m y = true` for every `y ≠ m`. -/
theorem IsStrictLinearOrder.lt_of_min {α : Type} {lt : α → α → Bool}
    (h : IsStrictLinearOrder lt) {m y : α} (hm : ∀ z, lt z m = false) (hne : y ≠ m) :
    lt m y = true := by
  rcases h.total hne.symm with hmy | hym
  · exact hmy
  · exact absurd (hym.symm.trans (hm y)) Bool.noConfusion

/-- `BitString.wordLt` on `BitString m` is a strict linear order. -/
theorem isStrictLinearOrder_wordLt (m : ℕ) :
    IsStrictLinearOrder
      (fun x y : BitString m => BitString.wordLt (List.ofFn x) (List.ofFn y)) := by
  have hiff (x y : BitString m) :
      BitString.wordLt (List.ofFn x) (List.ofFn y) = true ↔
        BitString.binaryValue (List.ofFn x) < BitString.binaryValue (List.ofFn y) :=
    wordLt_iff_binaryValue_lt (by simp)
  refine ⟨fun x => Bool.eq_false_iff.2 fun h => Nat.lt_irrefl _ ((hiff x x).1 h),
    fun x y z hxy hyz => (hiff x z).2 (((hiff x y).1 hxy).trans ((hiff y z).1 hyz)),
    fun x y hne => ?_⟩
  have hne_bv : BitString.binaryValue (List.ofFn x) ≠ BitString.binaryValue (List.ofFn y) := by
    intro heq
    apply hne
    have hlist : List.ofFn x = List.ofFn y :=
      BitString.binaryValue_injective_of_length_eq (by simp) heq
    exact List.ofFn_injective hlist
  rcases Nat.lt_or_gt_of_ne hne_bv with hlt | hgt
  · exact Or.inl ((hiff x y).2 hlt)
  · exact Or.inr ((hiff y x).2 hgt)

/-- Pulling back a strict linear order `ltB` along `f : α → β` with a tie-breaking strict linear
order `ltA` on equal fibers yields a strict linear order on `α`. -/
theorem isStrictLinearOrder_pullback {α β : Type} [DecidableEq β]
    {ltB : β → β → Bool} {ltA : α → α → Bool}
    (hB : IsStrictLinearOrder ltB) (hA : IsStrictLinearOrder ltA) (f : α → β) :
    IsStrictLinearOrder (fun x y => ltB (f x) (f y) || (decide (f x = f y) && ltA x y)) := by
  refine ⟨fun x => by simp [hB.irrefl, hA.irrefl], fun x y z hxy hyz => ?_, fun x y hne => ?_⟩
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hxy hyz ⊢
    rcases hxy with h1 | ⟨heq1, h1⟩ <;> rcases hyz with h2 | ⟨heq2, h2⟩
    · exact Or.inl (hB.trans h1 h2)
    · exact Or.inl (heq2 ▸ h1)
    · exact Or.inl (heq1 ▸ h2)
    · exact Or.inr ⟨heq1.trans heq2, hA.trans h1 h2⟩
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hfx : f x = f y
    · rcases hA.total hne with h1 | h2
      · exact Or.inl (Or.inr ⟨hfx, h1⟩)
      · exact Or.inr (Or.inr ⟨hfx.symm, h2⟩)
    · rcases hB.total hfx with h1 | h2
      · exact Or.inl (Or.inl h1)
      · exact Or.inr (Or.inl h2)

/-- Dependent lexicographic composition of strict linear orders is a strict linear order. -/
theorem isStrictLinearOrder_lexProduct {α β : Type} [DecidableEq α]
    {ltA : α → α → Bool} {ltB : α → β → β → Bool}
    (hA : IsStrictLinearOrder ltA) (hB : ∀ a, IsStrictLinearOrder (ltB a)) :
    IsStrictLinearOrder (fun p q : α × β =>
      ltA p.1 q.1 || (decide (p.1 = q.1) && ltB p.1 p.2 q.2)) := by
  refine ⟨fun p => by simp [hA.irrefl, (hB p.1).irrefl], fun p q r hpq hqr => ?_,
    fun p q hne => ?_⟩
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpq hqr ⊢
    rcases hpq with h1 | ⟨heq1, h1⟩ <;> rcases hqr with h2 | ⟨heq2, h2⟩
    · exact Or.inl (hA.trans h1 h2)
    · exact Or.inl (heq2 ▸ h1)
    · exact Or.inl (heq1 ▸ h2)
    · exact Or.inr ⟨heq1.trans heq2, (hB p.1).trans h1 (heq1 ▸ h2)⟩
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hp1 : p.1 = q.1
    · have hp2 : p.2 ≠ q.2 := fun h => hne (Prod.ext hp1 h)
      rcases (hB p.1).total hp2 with h1 | h2
      · exact Or.inl (Or.inr ⟨hp1, h1⟩)
      · exact Or.inr (Or.inr ⟨hp1.symm, hp1 ▸ h2⟩)
    · rcases hA.total hp1 with h1 | h2
      · exact Or.inl (Or.inl h1)
      · exact Or.inr (Or.inl h2)

/-- The minimum of a dependent lexicographic product projects to the minima of both components. -/
theorem lexProduct_min_spec {α β : Type} [DecidableEq α]
    {ltA : α → α → Bool} {ltB : α → β → β → Bool}
    {a : α} {b : β}
    (hmin : ∀ q : α × β, (ltA q.1 a || (decide (q.1 = a) && ltB q.1 q.2 b)) = false) :
    (∀ a' : α, ltA a' a = false) ∧ (∀ b' : β, ltB a b' b = false) := by
  refine ⟨fun a' => ?_, fun b' => ?_⟩
  · have h := hmin (a', b)
    simp only [Bool.or_eq_false_iff] at h
    exact h.1
  · have h := hmin (a, b')
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_true, Bool.true_eq_false,
      false_or] at h
    exact h.2

/-- **History-dependent first-difference strict linear order**: given a finite strict linear order
`(T, ltT)`, an injective trace map `trace : α → T → Act`, and for every `t : T` and prefix history
`h` a strict linear order `localLt t h` on `Act` depending only on `{t' | ltT t' t = true}`, any
Boolean relation `lt` that agrees on distinct `x ≠ y` with `localLt t* (trace x) (trace x t*)
(trace y t*)` at the `ltT`-first disagreement `t*` of `trace x` and `trace y` is a strict linear
order. -/
theorem isStrictLinearOrder_firstDiff {α T Act : Type} [Finite T]
    {ltT : T → T → Bool} (hT : IsStrictLinearOrder ltT)
    (trace : α → T → Act) (hinj : Function.Injective trace)
    (localLt : T → (T → Act) → Act → Act → Bool)
    (hloc_ord : ∀ t h, IsStrictLinearOrder (localLt t h))
    (hloc_hist : ∀ t h₁ h₂ a₁ a₂,
      (∀ t', ltT t' t = true → h₁ t' = h₂ t') → localLt t h₁ a₁ a₂ = localLt t h₂ a₁ a₂)
    {lt : α → α → Bool} (hirr : ∀ x, lt x x = false)
    (hspec : ∀ x y t,
      trace x t ≠ trace y t →
      (∀ t', ltT t' t = true → trace x t' = trace y t') →
      lt x y = localLt t (trace x) (trace x t) (trace y t)) :
    IsStrictLinearOrder lt := by
  classical
  have : Fintype T := Fintype.ofFinite T
  have exists_firstDiff (x y : α) (hne : x ≠ y) :
      ∃ t : T, trace x t ≠ trace y t ∧ ∀ t', ltT t' t = true → trace x t' = trace y t' := by
    let S : Finset T := Finset.univ.filter fun t => trace x t ≠ trace y t
    have hSne : S.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hne; apply hinj; funext t
      by_contra hdiff
      have : t ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ t, hdiff⟩
      rw [hemp] at this; exact Finset.notMem_empty t this
    obtain ⟨t, htS, htmin⟩ :=
      exists_minimal_of_irrefl_trans hT.irrefl (fun _ _ _ => hT.trans) S hSne
    refine ⟨t, (Finset.mem_filter.1 htS).2, fun t' ht' => ?_⟩
    by_contra hdiff
    have ht'S : t' ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ t', hdiff⟩
    exact Bool.noConfusion ((htmin t' ht'S).symm.trans ht')
  refine ⟨hirr, fun x y z hxy hyz => ?_, fun x y hne => ?_⟩
  · have hnexy : x ≠ y := fun heq => Bool.noConfusion ((heq ▸ hxy).symm.trans (hirr y))
    have hneyz : y ≠ z := fun heq => Bool.noConfusion ((heq ▸ hyz).symm.trans (hirr z))
    obtain ⟨t₁, hd₁, hp₁⟩ := exists_firstDiff x y hnexy
    obtain ⟨t₂, hd₂, hp₂⟩ := exists_firstDiff y z hneyz
    rw [hspec x y t₁ hd₁ hp₁] at hxy
    rw [hspec y z t₂ hd₂ hp₂] at hyz
    by_cases heq : t₁ = t₂
    · subst heq
      have hhist : ∀ t', ltT t' t₁ = true → trace x t' = trace y t' := hp₁
      rw [← hloc_hist t₁ (trace x) (trace y) (trace y t₁) (trace z t₁) hhist] at hyz
      have hxz_loc : localLt t₁ (trace x) (trace x t₁) (trace z t₁) = true :=
        (hloc_ord t₁ (trace x)).trans hxy hyz
      have hdxz : trace x t₁ ≠ trace z t₁ := (hloc_ord t₁ (trace x)).ne_of_lt hxz_loc
      have hpxz : ∀ t', ltT t' t₁ = true → trace x t' = trace z t' :=
        fun t' ht' => (hp₁ t' ht').trans (hp₂ t' ht')
      rw [hspec x z t₁ hdxz hpxz]
      exact hxz_loc
    · rcases hT.total heq with h12 | h21
      · have hyz_eq : trace y t₁ = trace z t₁ := hp₂ t₁ h12
        have hdxz : trace x t₁ ≠ trace z t₁ := hyz_eq ▸ hd₁
        have hpxz : ∀ t', ltT t' t₁ = true → trace x t' = trace z t' :=
          fun t' ht' => (hp₁ t' ht').trans (hp₂ t' (hT.trans ht' h12))
        rw [hspec x z t₁ hdxz hpxz, ← hyz_eq]
        exact hxy
      · have hxy_eq : trace x t₂ = trace y t₂ := hp₁ t₂ h21
        have hdxz : trace x t₂ ≠ trace z t₂ := hxy_eq.symm ▸ hd₂
        have hpxz : ∀ t', ltT t' t₂ = true → trace x t' = trace z t' :=
          fun t' ht' => (hp₁ t' (hT.trans ht' h21)).trans (hp₂ t' ht')
        rw [hspec x z t₂ hdxz hpxz, hxy_eq]
        rw [hloc_hist t₂ (trace x) (trace y) (trace y t₂) (trace z t₂)
          (fun t' ht' => hp₁ t' (hT.trans ht' h21))]
        exact hyz
  · obtain ⟨t, hd, hp⟩ := exists_firstDiff x y hne
    rw [hspec x y t hd hp]
    rw [hspec y x t hd.symm (fun t' ht' => (hp t' ht').symm)]
    rw [hloc_hist t (trace y) (trace x) (trace y t) (trace x t) (fun t' ht' => (hp t' ht').symm)]
    exact (hloc_ord t (trace x)).total hd

/-! ### 2. Transparent `Histree` evaluation and action trace -/

/-- Strict linear order on `N`-bit strings preferring the honest leaf `(tb :: 0^(N-1)).take N`
first, and tie-breaking all remaining strings via `BitString.wordLt`. -/
@[expose] def leafRankLt (N : ℕ) (tb : Bool) (a₁ a₂ : List Bool) : Bool :=
  let honest := (tb :: List.replicate (N - 1) false).take N
  if a₁ == honest then a₂ != honest
  else if a₂ == honest then false
  else BitString.wordLt a₁ a₂

theorem isStrictLinearOrder_leafRankLt (N : ℕ) (tb : Bool) :
    IsStrictLinearOrder (fun x y : BitString N => leafRankLt N tb (List.ofFn x) (List.ofFn y)) := by
  have hord := isStrictLinearOrder_wordLt N
  let honest := (tb :: List.replicate (N - 1) false).take N
  refine ⟨fun x => ?_, fun x y z hxy hyz => ?_, fun x y hne => ?_⟩
  · unfold leafRankLt; dsimp only
    by_cases hx : List.ofFn x = honest
    · simp [honest, hx]
    · simp [honest, beq_eq_false_iff_ne.2 hx, hord.irrefl x]
  · unfold leafRankLt at hxy hyz ⊢; dsimp only at hxy hyz ⊢
    by_cases hx : List.ofFn x = honest <;>
      by_cases hy : List.ofFn y = honest <;>
      by_cases hz : List.ofFn z = honest
    · simp [honest, hx, hy] at hxy
    · simp [honest, hx, bne_iff_ne.2 hz]
    · simp [honest, hy, hz] at hyz
    · simp [honest, hx, bne_iff_ne.2 hz]
    · simp [honest, beq_eq_false_iff_ne.2 hx, hy] at hxy
    · simp [honest, beq_eq_false_iff_ne.2 hx, hy] at hxy
    · simp [honest, beq_eq_false_iff_ne.2 hy, hz] at hyz
    · simp only [honest, beq_eq_false_iff_ne.2 hx, beq_eq_false_iff_ne.2 hy,
        beq_eq_false_iff_ne.2 hz, Bool.false_eq_true, ↓reduceIte] at hxy hyz ⊢
      exact hord.trans hxy hyz
  · unfold leafRankLt; dsimp only
    by_cases hx : List.ofFn x = honest
    · have hy : List.ofFn y ≠ honest := fun h => hne (List.ofFn_injective (hx.trans h.symm))
      left; simp [honest, hx, bne_iff_ne.2 hy]
    · by_cases hy : List.ofFn y = honest
      · right; simp [honest, hy, bne_iff_ne.2 hx]
      · simp only [honest, beq_eq_false_iff_ne.2 hx, beq_eq_false_iff_ne.2 hy, Bool.false_eq_true,
          ↓reduceIte]
        exact hord.total hne

/-- The action of a `HistreeDesc` at a tree node `u` (`|u| ≤ d`). -/
private inductive HistreeNodeAction (N : ℕ) where
  | label (v : BitString N)
  | fail
  | after
  deriving DecidableEq

/-- Trace of a well-formed `HistreeDesc` on tree nodes `u` of depth `≤ d`. -/
private def histreeAction (C : List Bool → List Bool) (N : ℕ) (D : HistreeDesc)
    (u : List Bool) : HistreeNodeAction N :=
  match evalDesc C N D u with
  | some v => .label (BitString.ofList N v)
  | none => if D.isFailed && decide (D.uPath = u) then .fail else .after

/-- Local strict linear order on `HistreeNodeAction N` at node `u` given target bit `tb`. -/
private def actionLocalLt (N d : ℕ) (u : List Bool) (tb : Bool) :
    HistreeNodeAction N → HistreeNodeAction N → Bool
  | .label v₁, .label v₂ =>
    if u.length == d then leafRankLt N tb (List.ofFn v₁) (List.ofFn v₂)
    else BitString.wordLt (List.ofFn v₁) (List.ofFn v₂)
  | .label _, .fail => true
  | .label _, .after => true
  | .fail, .after => true
  | _, _ => false

private theorem isStrictLinearOrder_actionLocalLt (N d : ℕ) (u : List Bool) (tb : Bool) :
    IsStrictLinearOrder (actionLocalLt N d u tb) := by
  have hleaf := isStrictLinearOrder_leafRankLt N tb
  have hword := isStrictLinearOrder_wordLt N
  refine ⟨fun a => ?_, fun a b c hab hbc => ?_, fun a b hne => ?_⟩
  · cases a with
    | label v =>
      unfold actionLocalLt; split_ifs
      · exact hleaf.irrefl v
      · exact hword.irrefl v
    | fail | after => rfl
  · cases a <;> cases b <;> cases c <;> simp only [actionLocalLt] at hab hbc ⊢
    · split_ifs at hab hbc ⊢
      · exact hleaf.trans hab hbc
      · exact hword.trans hab hbc
    all_goals first | exact Bool.noConfusion hab | exact Bool.noConfusion hbc
  · cases a with
    | label v₁ =>
      cases b with
      | label v₂ =>
        have hv : v₁ ≠ v₂ := fun h => hne (congrArg HistreeNodeAction.label h)
        unfold actionLocalLt; split_ifs
        · exact hleaf.total hv
        · exact hword.total hv
      | fail | after => exact Or.inl rfl
    | fail =>
      cases b with
      | label _ => exact Or.inr rfl
      | fail => exact absurd rfl hne
      | after => exact Or.inl rfl
    | after =>
      cases b with
      | label _ | fail => exact Or.inr rfl
      | after => exact absurd rfl hne

/-- Tree nodes of depth at most `d`, finite via `Σ k : Fin (d + 1), BitString k.1`. -/
private abbrev TreeNode (d : ℕ) := Σ k : Fin (d + 1), BitString k.val

private def treeNodeToList {d : ℕ} (t : TreeNode d) : List Bool := List.ofFn t.2

private theorem length_treeNodeToList_le {d : ℕ} (t : TreeNode d) :
    (treeNodeToList t).length ≤ d := by
  simp only [treeNodeToList, List.length_ofFn]; exact Nat.lt_succ_iff.1 t.1.isLt

private theorem treeNodeToList_injective {d : ℕ} :
    Function.Injective (treeNodeToList (d := d)) := by
  intro ⟨k₁, v₁⟩ ⟨k₂, v₂⟩ h
  have hk : k₁.val = k₂.val := by simpa [treeNodeToList] using congrArg List.length h
  have hk' : k₁ = k₂ := Fin.ext hk
  subst hk'
  exact Sigma.ext rfl (heq_of_eq (List.ofFn_injective h))

private def listToTreeNode {d : ℕ} (u : List Bool) (hu : u.length ≤ d) : TreeNode d :=
  ⟨⟨u.length, Nat.lt_succ_of_le hu⟩, fun i => u[i.val]⟩

private theorem treeNodeToList_listToTreeNode {d : ℕ} (u : List Bool) (hu : u.length ≤ d) :
    treeNodeToList (listToTreeNode u hu) = u := by
  apply List.ext_getElem (by simp [treeNodeToList, listToTreeNode])
  intro i hi₁ _; simp [treeNodeToList, listToTreeNode]

private theorem isStrictLinearOrder_postOrderLt_treeNode (d : ℕ) :
    IsStrictLinearOrder (fun t₁ t₂ : TreeNode d =>
      postOrderLt (treeNodeToList t₁) (treeNodeToList t₂)) := by
  refine ⟨fun t => postOrderLt_irrefl _, fun t₁ t₂ t₃ h1 h2 => postOrderLt_trans h1 h2,
    fun t₁ t₂ hne => ?_⟩
  rcases postOrderLt_trichotomy (treeNodeToList t₁) (treeNodeToList t₂) with h | h | h
  · exact absurd (treeNodeToList_injective h) hne
  · exact Or.inl h
  · exact Or.inr h

private theorem ofList_eq_iff_of_length {N : ℕ} {u v : List Bool}
    (hu : u.length = N) (hv : v.length = N) :
    BitString.ofList N u = BitString.ofList N v ↔ u = v := by
  constructor
  · intro h
    rw [← BitString.ofFn_ofList hu, ← BitString.ofFn_ofList hv, h]
  · intro h; rw [h]

private theorem evalDesc_eq_iff_action_eq {C : List Bool → List Bool} {N d : ℕ}
    {D₁ D₂ : HistreeDesc} (hD₁ : D₁.wellFormed N d = true) (hD₂ : D₂.wellFormed N d = true)
    {u : List Bool} (h1 : (evalDesc C N D₁ u).isSome = true)
    (h2 : (evalDesc C N D₂ u).isSome = true) :
    evalDesc C N D₁ u = evalDesc C N D₂ u ↔
      histreeAction C N D₁ u = histreeAction C N D₂ u := by
  obtain ⟨v₁, hv₁⟩ := Option.isSome_iff_exists.1 h1
  obtain ⟨v₂, hv₂⟩ := Option.isSome_iff_exists.1 h2
  have hl₁ := length_of_evalDesc_eq_some hD₁ hv₁
  have hl₂ := length_of_evalDesc_eq_some hD₂ hv₂
  simp only [histreeAction, hv₁, hv₂, Option.some.injEq, HistreeNodeAction.label.injEq,
    ofList_eq_iff_of_length hl₁ hl₂]

private theorem evalDesc_failed_self_none {C : List Bool → List Bool} {N : ℕ} {D : HistreeDesc}
    (hf : D.isFailed = true) : evalDesc C N D D.uPath = none := by
  apply Option.not_isSome_iff_eq_none.1
  intro hs
  rw [isSome_evalDesc_iff] at hs
  simp [hf, postOrderLt_irrefl] at hs

private theorem evalDesc_eq_of_histreeAction_eq {C : List Bool → List Bool} {N d : ℕ}
    {D₁ D₂ : HistreeDesc} (hD₁ : D₁.wellFormed N d = true) (hD₂ : D₂.wellFormed N d = true)
    {u : List Bool} (h : histreeAction C N D₁ u = histreeAction C N D₂ u) :
    evalDesc C N D₁ u = evalDesc C N D₂ u := by
  unfold histreeAction at h
  cases he1 : evalDesc C N D₁ u with
  | none =>
    cases he2 : evalDesc C N D₂ u with
    | none => rfl
    | some _ =>
      rw [he1, he2] at h
      dsimp only at h
      split_ifs at h
  | some v1 =>
    cases he2 : evalDesc C N D₂ u with
    | none =>
      rw [he1, he2] at h
      dsimp only at h
      split_ifs at h
    | some v2 =>
      rw [he1, he2] at h
      dsimp only at h
      have hv : v1 = v2 := (ofList_eq_iff_of_length (length_of_evalDesc_eq_some hD₁ he1)
        (length_of_evalDesc_eq_some hD₂ he2)).1 (HistreeNodeAction.label.inj h)
      rw [hv]

/-- `histreeAction` is injective on well-formed `HistreeDesc`s of height `d`. -/
private theorem histreeAction_injective {C : List Bool → List Bool} {N d : ℕ}
    {D₁ D₂ : HistreeDesc} (hD₁ : D₁.wellFormed N d = true) (hD₂ : D₂.wellFormed N d = true)
    (heq : ∀ t : TreeNode d,
      histreeAction C N D₁ (treeNodeToList t) = histreeAction C N D₂ (treeNodeToList t)) :
    D₁ = D₂ := by
  have hwf₁ := hD₁
  have hwf₂ := hD₂
  unfold HistreeDesc.wellFormed at hwf₁ hwf₂
  have hne_failed (A B : HistreeDesc) (hB : B.wellFormed N d = true)
      (hA_f : A.isFailed = false) (hB_f : B.isFailed = true)
      (hab : ∀ t : TreeNode d,
        histreeAction C N A (treeNodeToList t) = histreeAction C N B (treeNodeToList t)) :
      False := by
    unfold HistreeDesc.wellFormed at hB
    simp only [hB_f, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq] at hB
    have hu := hab (listToTreeNode B.uPath hB.1.1.1.1.2.le)
    rw [treeNodeToList_listToTreeNode] at hu
    simp only [histreeAction, evalDesc_of_isFailed_false hA_f, evalDesc_failed_self_none hB_f,
      hB_f, decide_true, Bool.and_true, ↓reduceIte] at hu
    cases hu
  cases hf₁ : D₁.isFailed <;> cases hf₂ : D₂.isFailed
  · simp only [hf₁, hf₂, Bool.not_false, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      List.isEmpty_iff] at hwf₁ hwf₂
    have hroot := heq (listToTreeNode [] (Nat.zero_le d))
    rw [treeNodeToList_listToTreeNode] at hroot
    simp only [histreeAction, evalDesc_of_isFailed_false hf₁, evalDesc_of_isFailed_false hf₂,
      ggmEval_nil, HistreeNodeAction.label.injEq,
      ofList_eq_iff_of_length hwf₁.1.1.1.1 hwf₂.1.1.1.1] at hroot
    cases D₁
    cases D₂
    simp_all
  · exact absurd (hne_failed D₁ D₂ hD₂ hf₁ hf₂ heq) id
  · exact absurd (hne_failed D₂ D₁ hD₁ hf₂ hf₁ fun t => (heq t).symm) id
  · simp only [hf₁, hf₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq, List.isEmpty_iff] at hwf₁ hwf₂
    have hu₁_eq : D₁.uPath = D₂.uPath := by
      have hu := heq (listToTreeNode D₁.uPath hwf₁.1.1.1.1.2.le)
      rw [treeNodeToList_listToTreeNode] at hu
      simp only [histreeAction, evalDesc_failed_self_none hf₁, hf₁, decide_true, Bool.and_true,
        ↓reduceIte] at hu
      cases h2 : evalDesc C N D₂ D₁.uPath with
      | some _ =>
        rw [h2] at hu
        cases hu
      | none =>
        rw [h2] at hu
        simp only [hf₂, Bool.true_and] at hu
        by_cases hEq : D₂.uPath = D₁.uPath
        · exact hEq.symm
        · simp [decide_eq_false hEq] at hu
    have hchild_eq (b : Bool) : (if b then D₁.vR else D₁.vL) = (if b then D₂.vR else D₂.vL) := by
      have h := heq (listToTreeNode (D₁.uPath ++ [b]) (by simp; omega))
      rw [treeNodeToList_listToTreeNode] at h
      have h1 := evalDesc_failed_child (C := C) (N := N) hf₁ b
      have h2 := evalDesc_failed_child (C := C) (N := N) hf₂ b
      rw [← hu₁_eq] at h2
      have hl1 : (if b then D₁.vR else D₁.vL).length = N := by cases b <;> simp [hwf₁]
      have hl2 : (if b then D₂.vR else D₂.vL).length = N := by cases b <;> simp [hwf₂]
      simp only [histreeAction, h1, h2, HistreeNodeAction.label.injEq,
        ofList_eq_iff_of_length hl1 hl2] at h
      exact h
    have hvL_eq : D₁.vL = D₂.vL := hchild_eq false
    have hvR_eq : D₁.vR = D₂.vR := hchild_eq true
    have hls_eq : D₁.leftSeeds = D₂.leftSeeds := by
      apply List.ext_getElem (by rw [hwf₁.1.1.1.2, hwf₂.1.1.1.2, hu₁_eq])
      intro idx hi₁ hi₂
      obtain ⟨k, hk, hgk, hck⟩ := exists_index_count_true_eq D₁.uPath idx (hwf₁.1.1.1.2 ▸ hi₁)
      have hlen_node : (D₁.uPath.take k ++ [false]).length ≤ d := by
        simp only [List.length_append, List.length_take, List.length_singleton,
          Nat.min_eq_left hk.le]
        omega
      have h := heq (listToTreeNode (D₁.uPath.take k ++ [false]) hlen_node)
      rw [treeNodeToList_listToTreeNode] at h
      have h1 := evalDesc_failed_leftSibling (C := C) (N := N) hf₁ hk hgk
      have h2 := evalDesc_failed_leftSibling (C := C) (N := N) hf₂ (hu₁_eq ▸ hk) (hu₁_eq ▸ hgk)
      rw [← hu₁_eq] at h2
      have hls₁ : (D₁.leftSeeds.getD idx []).length = N := by
        rw [List.getD_eq_getElem _ _ hi₁]
        rw [List.all_eq_true] at hwf₁
        exact of_decide_eq_true (hwf₁.1.1.2 _ (List.getElem_mem hi₁))
      have hls₂ : (D₂.leftSeeds.getD idx []).length = N := by
        rw [List.getD_eq_getElem _ _ hi₂]
        rw [List.all_eq_true] at hwf₂
        exact of_decide_eq_true (hwf₂.1.1.2 _ (List.getElem_mem hi₂))
      simp only [histreeAction, h1, h2, hck, HistreeNodeAction.label.injEq,
        ofList_eq_iff_of_length hls₁ hls₂] at h
      rwa [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂] at h
    cases D₁
    cases D₂
    simp_all

/-! ### 3. Polynomial-time `histreeDescLt` and `histreeBitsLt` -/

private structure HistreeDiffState where
  step : ℕ
  found : Bool
  rp : List Bool
  ae : List Bool
  al : List Bool

private enc_structure encHistreeDiffState : HistreeDiffState where
  step : encUnary, found : encBool, rp : encBits, ae : encBits, al : encBits

private def histreeDiffStep (C : List Bool → List Bool) (N : ℕ) (De Dl : HistreeDesc)
    (st : HistreeDiffState) : HistreeDiffState :=
  let k := st.step
  if st.found then { st with step := k + 1 }
  else if De.uPath.getD k false then
    let rp := De.uPath.take k ++ [false]
    let ae := De.leftSeeds.getD ((De.uPath.take k).count true) []
    let al := (evalDesc C N Dl rp).getD []
    if ae != al then ⟨k + 1, true, rp, ae, al⟩
    else { st with step := k + 1 }
  else { st with step := k + 1 }

private def histreeFindFirstDiff (C : List Bool → List Bool) (N : ℕ)
    (De Dl : HistreeDesc) : HistreeDiffState :=
  if !De.isFailed then
    let ae := De.rootSeed
    let al := (evalDesc C N Dl []).getD []
    if ae != al then ⟨0, true, [], ae, al⟩ else ⟨0, false, [], [], []⟩
  else
    let st := (histreeDiffStep C N De Dl)^[De.uPath.length] ⟨0, false, [], [], []⟩
    if st.found then st
    else
      let rpL := De.uPath ++ [false]
      let alL := (evalDesc C N Dl rpL).getD []
      if De.vL != alL then ⟨De.uPath.length, true, rpL, De.vL, alL⟩
      else
        let rpR := De.uPath ++ [true]
        let alR := (evalDesc C N Dl rpR).getD []
        if De.vR != alR then ⟨De.uPath.length, true, rpR, De.vR, alR⟩
        else ⟨De.uPath.length, false, [], [], []⟩

private structure HistreeDescentState where
  done : Bool
  pickEarly : Bool
  cur : List Bool
  ve : List Bool
  vl : List Bool

private enc_structure encHistreeDescentState : HistreeDescentState where
  done : encBool, pickEarly : encBool, cur : encBits, ve : encBits, vl : encBits

private def histreeDescentStep (C : List Bool → List Bool) (N d : ℕ)
    (st : HistreeDescentState) : HistreeDescentState :=
  if st.done || decide (d ≤ st.cur.length) then st
  else
    let ye := clampOut C N st.ve
    let yl := clampOut C N st.vl
    if ye == yl then
      { st with done := true, pickEarly := BitString.wordLt st.ve st.vl }
    else if ye.take N != yl.take N then
      { st with cur := st.cur ++ [false], ve := ye.take N, vl := yl.take N }
    else
      { st with cur := st.cur ++ [true], ve := ye.drop N, vl := yl.drop N }

/-- Polynomial-time strict linear order comparator on well-formed `HistreeDesc`s, parameterized by
a local leaf bit oracle `leafBit : List Bool → HistreeDesc → Bool` (evaluated via `evalDesc`). -/
def histreeDescLt (C : List Bool → List Bool) (N d : ℕ)
    (leafBit : List Bool → HistreeDesc → Bool) (D₁ D₂ : HistreeDesc) : Bool :=
  if !D₁.wellFormed N d || !D₂.wellFormed N d || D₁ == D₂ then false
  else
    let swapped := descStopLt D₂ D₁
    let De := if swapped then D₂ else D₁
    let Dl := if swapped then D₁ else D₂
    let diff := histreeFindFirstDiff C N De Dl
    let pickEarly : Bool :=
      if !diff.found then false
      else
        let final := (histreeDescentStep C N d)^[d] ⟨false, false, diff.rp, diff.ae, diff.al⟩
        if final.done then final.pickEarly
        else leafRankLt N (leafBit final.cur De) final.ve final.vl
    if swapped then !pickEarly else pickEarly

/-- Fixed-width bit-string strict linear order on `descBitLen N d`-bit encodings of `HistreeDesc`:
well-formed descriptions strictly precede malformed ones, distinct well-formed descriptions are
ordered by `histreeDescLt`, and equal fibers are tie-broken via `BitString.wordLt`. -/
def histreeBitsLt (C : List Bool → List Bool) (N d : ℕ)
    (leafBit : List Bool → HistreeDesc → Bool) (w₁ w₂ : List Bool) : Bool :=
  let D₁ := decodeDesc N d w₁
  let D₂ := decodeDesc N d w₂
  let wf₁ := D₁.wellFormed N d
  let wf₂ := D₂.wellFormed N d
  if wf₁ && !wf₂ then true
  else if !wf₁ && wf₂ then false
  else if wf₁ && wf₂ then
    if D₁ == D₂ then BitString.wordLt w₁ w₂
    else histreeDescLt C N d leafBit D₁ D₂
  else BitString.wordLt w₁ w₂

/-! ### Correctness of `histreeDescLt` via first-difference alignment -/

private theorem histreeDiffStep_iterate_step (C : List Bool → List Bool) (N : ℕ)
    (De Dl : HistreeDesc) (m : ℕ) (st : HistreeDiffState) :
    ((histreeDiffStep C N De Dl)^[m] st).step = st.step + m := by
  induction m generalizing st with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have h1 : (histreeDiffStep C N De Dl st).step = st.step + 1 := by
      unfold histreeDiffStep; dsimp only; split_ifs <;> rfl
    rw [ih, h1]; omega

private theorem histreeDiffStep_iterate_spec (C : List Bool → List Bool) (N : ℕ)
    (De Dl : HistreeDesc) (m : ℕ) :
    let st := (histreeDiffStep C N De Dl)^[m] ⟨0, false, [], [], []⟩
    (st.found = false ∧ ∀ k < m, De.uPath.getD k false = true →
        De.leftSeeds.getD ((De.uPath.take k).count true) [] =
          (evalDesc C N Dl (De.uPath.take k ++ [false])).getD []) ∨
    (st.found = true ∧ ∃ k < m, De.uPath.getD k false = true ∧
      st.rp = De.uPath.take k ++ [false] ∧
      st.ae = De.leftSeeds.getD ((De.uPath.take k).count true) [] ∧
      st.al = (evalDesc C N Dl st.rp).getD [] ∧
      st.ae ≠ st.al ∧
      ∀ k' < k, De.uPath.getD k' false = true →
        De.leftSeeds.getD ((De.uPath.take k').count true) [] =
          (evalDesc C N Dl (De.uPath.take k' ++ [false])).getD []) := by
  induction m with
  | zero => left; exact ⟨rfl, fun _ hk => by omega⟩
  | succ m ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    set st := (histreeDiffStep C N De Dl)^[m] ⟨0, false, [], [], []⟩
    have hstep : st.step = m := by
      simpa using histreeDiffStep_iterate_step C N De Dl m ⟨0, false, [], [], []⟩
    rcases ih with ⟨hf, hall⟩ | ⟨hf, k, hk, hgk, hrp, hae, hal, hne, hprev⟩
    · by_cases hgm : De.uPath.getD m false = true
      · by_cases hneq : De.leftSeeds.getD ((De.uPath.take m).count true) [] ≠
            (evalDesc C N Dl (De.uPath.take m ++ [false])).getD []
        · have hbt : (De.leftSeeds.getD ((De.uPath.take m).count true) [] !=
              (evalDesc C N Dl (De.uPath.take m ++ [false])).getD []) = true := bne_iff_ne.2 hneq
          have hres : histreeDiffStep C N De Dl st =
              ⟨m + 1, true, De.uPath.take m ++ [false],
                De.leftSeeds.getD ((De.uPath.take m).count true) [],
                (evalDesc C N Dl (De.uPath.take m ++ [false])).getD []⟩ := by
            unfold histreeDiffStep
            simp only [hf, Bool.false_eq_true, ↓reduceIte, hstep, hgm, hbt]
          rw [hres]
          exact Or.inr ⟨rfl, m, Nat.lt_succ_self m, hgm, rfl, rfl, rfl, hneq, hall⟩
        · push Not at hneq
          have hbf : (De.leftSeeds.getD ((De.uPath.take m).count true) [] !=
              (evalDesc C N Dl (De.uPath.take m ++ [false])).getD []) = false := by
            rw [hneq, bne_self_eq_false]
          have hres : histreeDiffStep C N De Dl st = { st with step := m + 1 } := by
            unfold histreeDiffStep
            simp only [hf, Bool.false_eq_true, ↓reduceIte, hstep, hgm, hbf]
          rw [hres]
          left
          refine ⟨hf, fun k hk hgk => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | rfl
          · exact hall k hlt hgk
          · exact hneq
      · have hgmf : De.uPath.getD m false = false := Bool.eq_false_iff.2 hgm
        have hres : histreeDiffStep C N De Dl st = { st with step := m + 1 } := by
          unfold histreeDiffStep
          simp only [hf, Bool.false_eq_true, ↓reduceIte, hstep, hgmf]
        rw [hres]
        left
        refine ⟨hf, fun k hk hgk => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | rfl
        · exact hall k hlt hgk
        · exact absurd hgk hgm
    · have hres : histreeDiffStep C N De Dl st = { st with step := st.step + 1 } := by
        unfold histreeDiffStep; simp only [hf, ↓reduceIte]
      rw [hres]
      exact Or.inr ⟨hf, k, Nat.lt_succ_of_lt hk, hgk, hrp, hae, hal, hne, hprev⟩

private theorem descStopLt_swap_false (D₁ D₂ : HistreeDesc) :
    let swapped := descStopLt D₂ D₁
    let De := if swapped then D₂ else D₁
    let Dl := if swapped then D₁ else D₂
    descStopLt Dl De = false := by
  dsimp only
  by_cases hsw : descStopLt D₂ D₁ = true
  · simp only [hsw, ↓reduceIte]
    unfold descStopLt at hsw ⊢
    cases h1 : D₁.isFailed <;> cases h2 : D₂.isFailed <;> simp_all [postOrderLt_asymm]
  · have hswf : descStopLt D₂ D₁ = false := Bool.eq_false_iff.2 hsw
    simp [hswf]

private theorem prefix_take_append_false_of_diff {u v : List Bool} {k : ℕ}
    (hku : k < u.length) (hkv : k < v.length)
    (hpref : ∀ j < k, u.getD j false = v.getD j false) (huk : u.getD k false = false) :
    (v.take k ++ [false]) <+: u := by
  refine ⟨u.drop (k + 1), ?_⟩
  apply List.ext_getElem (by simp [Nat.min_eq_left hkv.le]; omega)
  intro j hj₁ hj₂
  simp only [List.length_append, List.length_take, List.length_singleton,
    Nat.min_eq_left hkv.le] at hj₁
  by_cases hj : j < k
  · rw [List.getElem_append_left (by simp [Nat.min_eq_left hkv.le]; omega),
      List.getElem_append_left (by simp [Nat.min_eq_left hkv.le, hj]), List.getElem_take]
    have h := hpref j hj
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hj.trans hku),
      List.getElem?_eq_getElem (hj.trans hkv), Option.getD_some] using h.symm
  · by_cases hjeq : j = k
    · subst hjeq
      rw [List.getElem_append_left (by simp [Nat.min_eq_left hkv.le]),
        List.getElem_append_right (by simp [Nat.min_eq_left hkv.le])]
      simp only [List.length_take, Nat.min_eq_left hkv.le, Nat.sub_self, List.getElem_cons_zero]
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hku,
        Option.getD_some] using huk.symm
    · rw [List.getElem_append_right (by simp [Nat.min_eq_left hkv.le]; omega), List.getElem_drop]
      congr 1
      simp only [List.length_append, List.length_take, List.length_singleton,
        Nat.min_eq_left hkv.le]
      omega

private theorem postOrderLt_append_false_true (p π : List Bool) :
    postOrderLt (p ++ [false]) ((p ++ [true]) ++ π) = true := by
  have h1 : p ++ [false] = p ++ false :: [] := rfl
  have h2 : (p ++ [true]) ++ π = p ++ true :: π := by simp
  rw [h1, h2]
  unfold postOrderLt
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    List.all_eq_true, beq_iff_eq, Bool.not_eq_true']
  left
  refine ⟨p.length, by simp, fun j hj => ?_, ?_, ?_⟩
  · rw [List.getD_append _ _ _ _ hj, List.getD_append _ _ _ _ hj]
  · rw [List.getD_append_right _ _ _ _ le_rfl]
    simp
  · rw [List.getD_append_right _ _ _ _ le_rfl]
    simp

/-- Step invariant for `histreeDescentStep` iterated `m` times from a disagreeing node `rp`. -/
private theorem histreeDescentStep_iterate_inv {C : List Bool → List Bool} {N d : ℕ}
    {De Dl : HistreeDesc} {rp ae al : List Bool} (hrp_len : rp.length ≤ d)
    (he_rp : evalDesc C N De rp = some ae) (hl_rp : evalDesc C N Dl rp = some al)
    (hne_rp : ae ≠ al) (m : ℕ) :
    let st := (histreeDescentStep C N d)^[m] ⟨false, false, rp, ae, al⟩
    rp <+: st.cur ∧ st.cur.length ≤ d ∧
    (st.done = false → min d (rp.length + m) ≤ st.cur.length) ∧
    evalDesc C N De st.cur = some st.ve ∧
    evalDesc C N Dl st.cur = some st.vl ∧
    st.ve ≠ st.vl ∧
    (∀ u : List Bool, rp <+: u →
      (∃ k, rp.length ≤ k ∧ k < st.cur.length ∧
        st.cur.getD k false = true ∧ (st.cur.take k ++ [false]) <+: u) →
      evalDesc C N De u = evalDesc C N Dl u) ∧
    (st.done = true →
      st.cur.length < d ∧ clampOut C N st.ve = clampOut C N st.vl ∧
      st.pickEarly = BitString.wordLt st.ve st.vl) := by
  induction m with
  | zero =>
    refine ⟨List.prefix_rfl, hrp_len, fun _ => Nat.min_le_right _ _, he_rp, hl_rp, hne_rp,
      fun _ _ ⟨k, hge, hlt, _⟩ => by simp only [Function.iterate_zero, id_eq] at hlt; omega,
      fun h => Bool.noConfusion h⟩
  | succ m ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    set st := (histreeDescentStep C N d)^[m] ⟨false, false, rp, ae, al⟩
    obtain ⟨hpre, hlen, hprog, he, hl, hne, hleft, hdone⟩ := ih
    by_cases hstop : st.done = true ∨ d ≤ st.cur.length
    · have hbt : (st.done || decide (d ≤ st.cur.length)) = true :=
        hstop.elim (fun h1 => by simp [h1]) (fun h2 => by simp [h2])
      have hres : histreeDescentStep C N d st = st := by
        unfold histreeDescentStep
        simp only [hbt, ↓reduceIte]
      rw [hres]
      refine ⟨hpre, hlen, fun hnd => ?_, he, hl, hne, hleft, hdone⟩
      rcases hstop with h1 | h2
      · exact absurd (h1.symm.trans hnd) Bool.noConfusion
      · exact (Nat.min_le_left _ _).trans h2
    · push Not at hstop
      have hnd : st.done = false := Bool.eq_false_iff.2 hstop.1
      have hlt_d : st.cur.length < d := hstop.2
      have hbf : (st.done || decide (d ≤ st.cur.length)) = false := by
        simp [hnd, Nat.not_le_of_lt hlt_d]
      set ye := clampOut C N st.ve
      set yl := clampOut C N st.vl
      by_cases hye : ye = yl
      · have hres : histreeDescentStep C N d st =
            { st with done := true, pickEarly := BitString.wordLt st.ve st.vl } := by
          unfold histreeDescentStep
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          change (if (ye == yl) = true then _ else _) = _
          simp only [beq_iff_eq.2 hye, ↓reduceIte]
        rw [hres]
        exact ⟨hpre, hlen, fun h => Bool.noConfusion h, he, hl, hne, hleft,
          fun _ => ⟨hlt_d, hye, rfl⟩⟩
      · have hlen_next (b : Bool) : (st.cur ++ [b]).length ≤ d := by
          rw [List.length_append, List.length_singleton]
          omega
        have hprog_next (b : Bool) : min d (rp.length + (m + 1)) ≤ (st.cur ++ [b]).length := by
          have := hprog hnd
          rw [List.length_append, List.length_singleton]
          omega
        have heL : evalDesc C N De (st.cur ++ [false]) = some (ye.take N) :=
          evalDesc_append he [false]
        have hlL : evalDesc C N Dl (st.cur ++ [false]) = some (yl.take N) :=
          evalDesc_append hl [false]
        by_cases htk : ye.take N ≠ yl.take N
        · have hres : histreeDescentStep C N d st =
              { st with cur := st.cur ++ [false], ve := ye.take N, vl := yl.take N } := by
            unfold histreeDescentStep
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            change (if (ye == yl) = true then _ else if (ye.take N != yl.take N) = true then _
              else _) = _
            simp only [beq_eq_false_iff_ne.2 hye, Bool.false_eq_true, ↓reduceIte, bne_iff_ne.2 htk]
            rfl
          rw [hres]
          refine ⟨hpre.trans (List.prefix_append st.cur [false]), hlen_next false,
            fun _ => hprog_next false, heL, hlL, htk,
            fun u hu ⟨k, hge, hkl, hbit, hpre_u⟩ => ?_,
            fun h => Bool.noConfusion (hnd.symm.trans h)⟩
          have hkl' : k < st.cur.length := by
            simp only [List.length_append, List.length_singleton] at hkl
            rcases Nat.lt_succ_iff_lt_or_eq.1 hkl with h | rfl
            · exact h
            · rw [List.getD_append_right _ _ _ _ le_rfl] at hbit
              simp at hbit
          exact hleft u hu ⟨k, hge, hkl', by rwa [List.getD_append _ _ _ _ hkl'] at hbit,
            by rwa [List.take_append_of_le_length hkl'.le] at hpre_u⟩
        · push Not at htk
          have hbf2 : (ye.take N != yl.take N) = false := by rw [htk, bne_self_eq_false]
          have hres : histreeDescentStep C N d st =
              { st with cur := st.cur ++ [true], ve := ye.drop N, vl := yl.drop N } := by
            unfold histreeDescentStep
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            change (if (ye == yl) = true then _ else if (ye.take N != yl.take N) = true then _
              else _) = _
            simp only [beq_eq_false_iff_ne.2 hye, Bool.false_eq_true, ↓reduceIte, hbf2]
            rfl
          rw [hres]
          have hdp_ne : ye.drop N ≠ yl.drop N := fun hdp => hye (by
            rw [← List.take_append_drop N ye, ← List.take_append_drop N yl, htk, hdp])
          refine ⟨hpre.trans (List.prefix_append st.cur [true]), hlen_next true,
            fun _ => hprog_next true, evalDesc_append he [true], evalDesc_append hl [true],
            hdp_ne, fun u hu ⟨k, hge, hkl, hbit, hpre_u⟩ => ?_,
            fun h => Bool.noConfusion (hnd.symm.trans h)⟩
          simp only [List.length_append, List.length_singleton] at hkl
          rcases Nat.lt_succ_iff_lt_or_eq.1 hkl with hkl' | rfl
          · exact hleft u hu ⟨k, hge, hkl', by rwa [List.getD_append _ _ _ _ hkl'] at hbit,
              by rwa [List.take_append_of_le_length hkl'.le] at hpre_u⟩
          · rw [List.take_left] at hpre_u
            obtain ⟨π, rfl⟩ := hpre_u
            rw [evalDesc_append heL π, evalDesc_append hlL π, htk]

/-- Descending from a disagreeing node `rp` (`|rp| ≤ d`) where `De` and `Dl` disagree finds the
post-order-first node `u*` in `rp`'s subtree where `De` and `Dl` disagree, and computes the exact
local comparison at `u*`. -/
private theorem histreeDescent_spec {C : List Bool → List Bool} {N d : ℕ}
    {De Dl : HistreeDesc}
    {rp ae al : List Bool} (hrp_len : rp.length ≤ d)
    (he_rp : evalDesc C N De rp = some ae) (hl_rp : evalDesc C N Dl rp = some al)
    (hne_rp : ae ≠ al) :
    let final := (histreeDescentStep C N d)^[d] ⟨false, false, rp, ae, al⟩
    rp <+: final.cur ∧ final.cur.length ≤ d ∧
    evalDesc C N De final.cur = some final.ve ∧
    evalDesc C N Dl final.cur = some final.vl ∧
    final.ve ≠ final.vl ∧
    (∀ u : List Bool, rp <+: u → u.length ≤ d → postOrderLt u final.cur = true →
      evalDesc C N De u = evalDesc C N Dl u) ∧
    (final.done = true →
      final.cur.length < d ∧ final.pickEarly = BitString.wordLt final.ve final.vl) ∧
    (final.done = false → final.cur.length = d) := by
  dsimp only
  obtain ⟨hpre, hlen, hprog, he, hl, hne, hleft, hdone⟩ :=
    histreeDescentStep_iterate_inv hrp_len he_rp hl_rp hne_rp d
  set final := (histreeDescentStep C N d)^[d] ⟨false, false, rp, ae, al⟩
  have hnd_eq : final.done = false → final.cur.length = d := fun hnd => by
    have := hprog hnd
    have hmin : min d (rp.length + d) = d := Nat.min_eq_left (by omega)
    rw [hmin] at this
    omega
  refine ⟨hpre, hlen, he, hl, hne, fun u hu_pre hu_len hlt => ?_,
    fun hd => ⟨(hdone hd).1, (hdone hd).2.2⟩, hnd_eq⟩
  unfold postOrderLt at hlt
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    List.all_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hlt
  rcases hlt with ⟨k, hk, hpref, huk, hfk⟩ | ⟨hall, hlen_lt⟩
  · have hku : k < u.length := (Nat.lt_min.1 hk).1
    have hkf : k < final.cur.length := (Nat.lt_min.1 hk).2
    have hge_rp : rp.length ≤ k := by
      by_contra hlt_rp
      push Not at hlt_rp
      obtain ⟨πu, rfl⟩ := hu_pre
      obtain ⟨πf, hfeq⟩ := hpre
      have h1 : (rp ++ πu).getD k false = rp.getD k false := List.getD_append _ _ _ _ hlt_rp
      have h2 : final.cur.getD k false = rp.getD k false := by
        rw [← hfeq, List.getD_append _ _ _ _ hlt_rp]
      rw [h1] at huk
      rw [h2] at hfk
      exact Bool.noConfusion (huk.symm.trans hfk)
    exact hleft u hu_pre
      ⟨k, hge_rp, hkf, hfk, prefix_take_append_false_of_diff hku hkf hpref huk⟩
  · have hdone_t : final.done = true := by
      cases hd : final.done
      · have := hnd_eq hd
        omega
      · rfl
    have hcl := (hdone hdone_t).2.1
    have hpre_fu : final.cur <+: u := by
      refine ⟨u.drop final.cur.length, ?_⟩
      apply List.ext_getElem (by simp; omega)
      intro j hj₁ hj₂
      by_cases hj : j < final.cur.length
      · rw [List.getElem_append_left hj]
        have h := hall j (by simp [Nat.min_eq_right hlen_lt.le, hj])
        simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hj.trans hlen_lt),
          List.getElem?_eq_getElem hj, Option.getD_some] using h.symm
      · rw [List.getElem_append_right (Nat.le_of_not_lt hj), List.getElem_drop]
        congr 1
        omega
    obtain ⟨suf, rfl⟩ := hpre_fu
    cases suf with
    | nil => simp at hlen_lt
    | cons b rest =>
      have he_b : evalDesc C N De (final.cur ++ [b]) = some (ggmStep C N final.ve b) := by
        rw [evalDesc_append he [b]]
        rfl
      have hl_b : evalDesc C N Dl (final.cur ++ [b]) = some (ggmStep C N final.vl b) := by
        rw [evalDesc_append hl [b]]
        rfl
      have hstep_eq : ggmStep C N final.ve b = ggmStep C N final.vl b := by
        unfold ggmStep
        rw [hcl]
      have hcons : final.cur ++ b :: rest = (final.cur ++ [b]) ++ rest := by simp
      rw [hcons, evalDesc_append he_b rest, evalDesc_append hl_b rest, hstep_eq]

/-- On leaves of equal length `d`, `postOrderLt j' j = true` iff
`BitString.binaryValue j' < BitString.binaryValue j`. -/
theorem postOrderLt_iff_binaryValue_lt {j' j : List Bool} (hlen : j'.length = j.length) :
    postOrderLt j' j = true ↔ BitString.binaryValue j' < BitString.binaryValue j := by
  rw [← wordLt_iff_binaryValue_lt hlen]
  unfold postOrderLt BitString.wordLt
  simp [hlen]

/-- When `histreeFindFirstDiff` finds no disagreeing maximal root of `De` against a distinct `Dl`
with `descStopLt Dl De = false`, `De` must fail at `De.uPath`, `De` and `Dl` agree on every node
in `De`'s domain, and `Dl` assigns a label at `De.uPath`. -/
private theorem histreeFindFirstDiff_not_found_spec {C : List Bool → List Bool} {N d : ℕ}
    {De Dl : HistreeDesc} (hDe : De.wellFormed N d = true) (hDl : Dl.wellFormed N d = true)
    (hne : De ≠ Dl) (hle : descStopLt Dl De = false)
    (hfound : (histreeFindFirstDiff C N De Dl).found = false) :
    De.isFailed = true ∧ De.uPath.length < d ∧
    (∀ u : List Bool, (evalDesc C N De u).isSome = true →
      evalDesc C N De u = evalDesc C N Dl u) ∧
    ∃ vl, evalDesc C N Dl De.uPath = some vl := by
  have hagree : ∀ u : List Bool, (evalDesc C N De u).isSome = true →
      evalDesc C N De u = evalDesc C N Dl u := by
    intro u hs
    rcases evalDesc_isSome_root_prefix hs with ⟨hfe, _⟩ | ⟨hfe, hroot⟩
    · unfold histreeFindFirstDiff at hfound
      simp only [hfe, Bool.not_false, ↓reduceIte] at hfound
      have hroot_eq : De.rootSeed = (evalDesc C N Dl []).getD [] := by
        by_contra hne_r
        simp [bne_iff_ne.2 hne_r] at hfound
      have hDl_some := isSome_evalDesc_of_descStopLt_false hle
        (show (evalDesc C N De []).isSome = true by rw [evalDesc_of_isFailed_false hfe]; rfl)
      obtain ⟨al, hal⟩ := Option.isSome_iff_exists.1 hDl_some
      rw [hal, Option.getD_some] at hroot_eq
      have he0 : evalDesc C N De [] = some De.rootSeed := by
        rw [evalDesc_of_isFailed_false hfe, ggmEval_nil]
      rw [← List.nil_append u, evalDesc_append he0 u, evalDesc_append hal u, hroot_eq]
    · unfold histreeFindFirstDiff at hfound
      simp only [hfe, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfound
      rcases histreeDiffStep_iterate_spec C N De Dl De.uPath.length with
        ⟨hno_l, hall_l⟩ | ⟨hfound_l, _⟩
      · simp only [hno_l, Bool.false_eq_true, ↓reduceIte] at hfound
        have hvL_eq : De.vL = (evalDesc C N Dl (De.uPath ++ [false])).getD [] := by
          by_contra hne_v
          simp [bne_iff_ne.2 hne_v] at hfound
        simp only [hvL_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hfound
        have hvR_eq : De.vR = (evalDesc C N Dl (De.uPath ++ [true])).getD [] := by
          by_contra hne_v
          simp [bne_iff_ne.2 hne_v] at hfound
        have hroot_eq (p v : List Bool) (he0 : evalDesc C N De p = some v)
            (hget : v = (evalDesc C N Dl p).getD []) (π : List Bool) :
            evalDesc C N De (p ++ π) = evalDesc C N Dl (p ++ π) := by
          obtain ⟨al, hal⟩ := Option.isSome_iff_exists.1
            (isSome_evalDesc_of_descStopLt_false hle (by rw [he0]; rfl))
          rw [hal, Option.getD_some] at hget
          rw [evalDesc_append he0 π, evalDesc_append hal π, hget]
        rcases hroot with ⟨k, hk, hgk, ⟨π, rfl⟩⟩ | ⟨π, rfl⟩ | ⟨π, rfl⟩
        · exact hroot_eq _ _ (evalDesc_failed_leftSibling hfe hk hgk) (hall_l k hk hgk) π
        · exact hroot_eq _ _ (evalDesc_failed_child hfe false) hvL_eq π
        · exact hroot_eq _ _ (evalDesc_failed_child hfe true) hvR_eq π
      · simp [hfound_l] at hfound
  have hfe : De.isFailed = true := by
    cases hf : De.isFailed
    · exfalso
      apply hne
      exact histreeAction_injective hDe hDl fun t' => by
        have hs : (evalDesc C N De (treeNodeToList t')).isSome = true := by
          rw [evalDesc_of_isFailed_false hf]
          rfl
        have heq := hagree (treeNodeToList t') hs
        exact (evalDesc_eq_iff_action_eq hDe hDl hs (heq ▸ hs)).1 heq
    · rfl
  have hu_lt_d : De.uPath.length < d := by
    have hwf := hDe
    unfold HistreeDesc.wellFormed at hwf
    simp only [hfe, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq] at hwf
    exact hwf.1.1.1.1.2
  have hDl_some_u : (evalDesc C N Dl De.uPath).isSome = true := by
    rw [isSome_evalDesc_iff]
    cases hfl : Dl.isFailed
    · left
      rfl
    · right
      unfold descStopLt at hle
      simp only [hfe, hfl, Bool.true_and] at hle
      rcases postOrderLt_trichotomy De.uPath Dl.uPath with heq | hlt | hgt
      · exfalso
        apply hne
        exact histreeAction_injective hDe hDl fun t' => by
          by_cases hs : (evalDesc C N De (treeNodeToList t')).isSome = true
          · have heq' := hagree (treeNodeToList t') hs
            exact (evalDesc_eq_iff_action_eq hDe hDl hs (heq' ▸ hs)).1 heq'
          · have hne_e : evalDesc C N De (treeNodeToList t') = none :=
              Option.not_isSome_iff_eq_none.1 (by simpa using hs)
            have hne_l : evalDesc C N Dl (treeNodeToList t') = none := by
              apply Option.not_isSome_iff_eq_none.1
              intro hsl
              rw [isSome_evalDesc_iff, hfl, ← heq] at hsl
              rw [isSome_evalDesc_iff, hfe] at hs
              exact hs hsl
            simp [histreeAction, hne_e, hne_l, hfe, hfl, heq]
      · exact hlt
      · exact absurd (hgt.symm.trans hle) Bool.noConfusion
  exact ⟨hfe, hu_lt_d, hagree, Option.isSome_iff_exists.1 hDl_some_u⟩

/-- Helper for `histreeFindFirstDiff_found_spec`: when the first disagreement occurs at left
sibling `De.uPath.take k ++ [false]`, every node in `De`'s domain strictly post-order before it
and not under it agrees between `De` and `Dl`. -/
private theorem evalDesc_eq_before_leftSibling {C : List Bool → List Bool} {N : ℕ}
    {De Dl : HistreeDesc} (hle : descStopLt Dl De = false) (hfe : De.isFailed = true)
    {k : ℕ} (hk : k < De.uPath.length) (hgk : De.uPath.getD k false = true)
    (hprev_k : ∀ k' < k, De.uPath.getD k' false = true →
      De.leftSeeds.getD ((De.uPath.take k').count true) [] =
        (evalDesc C N Dl (De.uPath.take k' ++ [false])).getD [])
    {u : List Bool} (hs : (evalDesc C N De u).isSome = true)
    (hnp : ¬((De.uPath.take k ++ [false]) <+: u))
    (hlt : postOrderLt u (De.uPath.take k ++ [false]) = true) :
    evalDesc C N De u = evalDesc C N Dl u := by
  have huPath_pre : (De.uPath.take k ++ [true]) <+: De.uPath := by
    refine ⟨De.uPath.drop (k + 1), ?_⟩
    have hdrop := List.drop_eq_getElem_cons hk
    have hget : De.uPath[k] = true := by
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
        Option.getD_some] using hgk
    calc De.uPath.take k ++ [true] ++ De.uPath.drop (k + 1)
        = De.uPath.take k ++ (true :: De.uPath.drop (k + 1)) := by simp
      _ = De.uPath.take k ++ De.uPath.drop k := by rw [hdrop, hget]
      _ = De.uPath := List.take_append_drop k De.uPath
  have hcontra_right {r : List Bool} (hr : (De.uPath.take k ++ [true]) <+: r)
      (hru : postOrderLt r (De.uPath.take k ++ [false]) = true) : False := by
    obtain ⟨π, rfl⟩ := hr
    exact Bool.noConfusion
      ((postOrderLt_asymm (postOrderLt_append_false_true (De.uPath.take k) π)).symm.trans hru)
  rcases evalDesc_isSome_root_prefix hs with ⟨hbad, _⟩ | ⟨_, hroot⟩
  · exact absurd (hfe.symm.trans hbad) Bool.noConfusion
  · rcases hroot with ⟨k', hk', hgk', ⟨π, rfl⟩⟩ | hpreL | hpreR
    · by_cases hlt' : k' < k
      · have hek' := evalDesc_failed_leftSibling (C := C) (N := N) hfe hk' hgk'
        obtain ⟨alk', halk'⟩ := Option.isSome_iff_exists.1
          (isSome_evalDesc_of_descStopLt_false hle (by rw [hek']; rfl))
        have heq := hprev_k k' hlt' hgk'
        rw [halk', Option.getD_some] at heq
        rw [evalDesc_append hek' π, evalDesc_append halk' π, heq]
      · by_cases heqk : k' = k
        · subst heqk
          exact absurd (List.prefix_append _ π) hnp
        · have hgt' : k < k' := by omega
          have htake_k' : (De.uPath.take k').take (k + 1) = De.uPath.take k ++ [true] := by
            rw [List.take_take, Nat.min_eq_left hgt']
            obtain ⟨suf, hsuf⟩ := huPath_pre
            have hlen1 : (De.uPath.take k ++ [true]).length = k + 1 := by
              simp [Nat.min_eq_left hk.le]
            conv_lhs => rw [← hsuf]
            exact List.take_left' hlen1
          have h1 : De.uPath.take k ++ [true] <+: De.uPath.take k' :=
            ⟨(De.uPath.take k').drop (k + 1), by rw [← htake_k', List.take_append_drop]⟩
          exact absurd
            (hcontra_right (h1.trans ((List.prefix_append _ _).trans (List.prefix_append _ _))) hlt)
            id
    · exact absurd (hcontra_right (huPath_pre.trans ((List.prefix_append _ _).trans hpreL)) hlt) id
    · exact absurd (hcontra_right (huPath_pre.trans ((List.prefix_append _ _).trans hpreR)) hlt) id

/-- Convenience wrapper: when `descStopLt Dl De = false`, any node where `evalDesc C N De` returns
`some ae` also evaluates to `some al` under `Dl`. -/
private theorem exists_evalDesc_of_descStopLt_false {C : List Bool → List Bool} {N : ℕ}
    {De Dl : HistreeDesc} (hle : descStopLt Dl De = false) {u ae : List Bool}
    (he : evalDesc C N De u = some ae) :
    ∃ al, evalDesc C N Dl u = some al := by
  have hs : (evalDesc C N De u).isSome = true := by
    rw [he]
    rfl
  exact Option.isSome_iff_exists.1 (isSome_evalDesc_of_descStopLt_false hle hs)

/-- When `histreeFindFirstDiff` reports a disagreement `diff`, `diff.rp` has length at most `d`,
evaluates to `diff.ae ≠ diff.al` under `De` and `Dl`, and `De`/`Dl` agree on every earlier node
outside `diff.rp`'s subtree. -/
private theorem histreeFindFirstDiff_found_spec {C : List Bool → List Bool} {N d : ℕ}
    {De Dl : HistreeDesc} (hDe : De.wellFormed N d = true)
    (hle : descStopLt Dl De = false) (hfound : (histreeFindFirstDiff C N De Dl).found = true) :
    let diff := histreeFindFirstDiff C N De Dl
    diff.rp.length ≤ d ∧
    evalDesc C N De diff.rp = some diff.ae ∧
    evalDesc C N Dl diff.rp = some diff.al ∧
    diff.ae ≠ diff.al ∧
    ∀ u : List Bool, (evalDesc C N De u).isSome = true →
      ¬(diff.rp <+: u) → postOrderLt u diff.rp = true →
      evalDesc C N De u = evalDesc C N Dl u := by
  dsimp only
  unfold histreeFindFirstDiff at hfound ⊢
  by_cases hfe : De.isFailed = true
  · simp only [hfe, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfound ⊢
    have hu_lt_d : De.uPath.length < d := by
      have hwf := hDe
      unfold HistreeDesc.wellFormed at hwf
      simp only [hfe, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq] at hwf
      exact hwf.1.1.1.1.2
    rcases histreeDiffStep_iterate_spec C N De Dl De.uPath.length with
      ⟨hno_l, hall_l⟩ | ⟨hfound_l, k, hk, hgk, hrp, hae, hal, hne_a, hprev_k⟩
    · simp only [hno_l, Bool.false_eq_true, ↓reduceIte] at hfound ⊢
      have hagree_ls (k : ℕ) (hk : k < De.uPath.length) (hgk : De.uPath.getD k false = true)
          (π : List Bool) :
          evalDesc C N De ((De.uPath.take k ++ [false]) ++ π) =
            evalDesc C N Dl ((De.uPath.take k ++ [false]) ++ π) := by
        have hek := evalDesc_failed_leftSibling (C := C) (N := N) hfe hk hgk
        obtain ⟨alk, halk⟩ := exists_evalDesc_of_descStopLt_false hle hek
        have heq := hall_l k hk hgk
        rw [halk, Option.getD_some] at heq
        rw [evalDesc_append hek π, evalDesc_append halk π, heq]
      by_cases hvL : De.vL ≠ (evalDesc C N Dl (De.uPath ++ [false])).getD []
      · simp only [bne_iff_ne.2 hvL, ↓reduceIte]
        have he0 := evalDesc_failed_child (C := C) (N := N) hfe false
        obtain ⟨al0, hal0⟩ := exists_evalDesc_of_descStopLt_false hle he0
        have hlenL : (De.uPath ++ [false]).length ≤ d := by
          simp only [List.length_append, List.length_singleton]
          omega
        refine ⟨hlenL, by simpa using he0, by simp [hal0], by simpa [hal0] using hvL,
          fun u hs hnp hlt => ?_⟩
        rcases evalDesc_isSome_root_prefix hs with ⟨hbad, _⟩ | ⟨_, hroot⟩
        · exact absurd (hfe.symm.trans hbad) Bool.noConfusion
        · rcases hroot with ⟨k, hk, hgk, ⟨π, rfl⟩⟩ | hpreL | ⟨π, rfl⟩
          · exact hagree_ls k hk hgk π
          · exact absurd hpreL hnp
          · exact absurd
              ((postOrderLt_asymm (postOrderLt_append_false_true De.uPath π)).symm.trans hlt)
              Bool.noConfusion
      · push Not at hvL
        have hbfL : (De.vL != (evalDesc C N Dl (De.uPath ++ [false])).getD []) = false := by
          rw [hvL, bne_self_eq_false]
        simp only [hbfL, Bool.false_eq_true, ↓reduceIte] at hfound ⊢
        have hvR : De.vR ≠ (evalDesc C N Dl (De.uPath ++ [true])).getD [] := fun h => by
          simp [h] at hfound
        simp only [bne_iff_ne.2 hvR, ↓reduceIte]
        have he0 := evalDesc_failed_child (C := C) (N := N) hfe true
        obtain ⟨al0, hal0⟩ := exists_evalDesc_of_descStopLt_false hle he0
        have hlenR : (De.uPath ++ [true]).length ≤ d := by
          simp only [List.length_append, List.length_singleton]
          omega
        refine ⟨hlenR, by simpa using he0, by simp [hal0], by simpa [hal0] using hvR,
          fun u hs hnp _ => ?_⟩
        rcases evalDesc_isSome_root_prefix hs with ⟨hbad, _⟩ | ⟨_, hroot⟩
        · exact absurd (hfe.symm.trans hbad) Bool.noConfusion
        · rcases hroot with ⟨k, hk, hgk, ⟨π, rfl⟩⟩ | ⟨π, rfl⟩ | hpreR
          · exact hagree_ls k hk hgk π
          · have heL := evalDesc_failed_child (C := C) (N := N) hfe false
            obtain ⟨alL, halL⟩ := exists_evalDesc_of_descStopLt_false hle heL
            rw [halL, Option.getD_some] at hvL
            rw [evalDesc_append heL π, evalDesc_append halL π, hvL]
            rfl
          · exact absurd hpreR hnp
    · simp only [hfound_l, ↓reduceIte]
      have he0 := evalDesc_failed_leftSibling (C := C) (N := N) hfe hk hgk
      obtain ⟨al0, hal0⟩ := exists_evalDesc_of_descStopLt_false hle he0
      have hrp_len : (De.uPath.take k ++ [false]).length ≤ d := by
        simp only [List.length_append, List.length_take, List.length_singleton,
          Nat.min_eq_left hk.le]
        omega
      have he_rp : evalDesc C N De ((histreeDiffStep C N De Dl)^[De.uPath.length]
          ⟨0, false, [], [], []⟩).rp = some ((histreeDiffStep C N De Dl)^[De.uPath.length]
          ⟨0, false, [], [], []⟩).ae := by
        rw [hrp, hae]
        exact he0
      have hl_rp : evalDesc C N Dl ((histreeDiffStep C N De Dl)^[De.uPath.length]
          ⟨0, false, [], [], []⟩).rp = some ((histreeDiffStep C N De Dl)^[De.uPath.length]
          ⟨0, false, [], [], []⟩).al := by
        rw [hrp, hal, hrp, hal0]
        rfl
      refine ⟨hrp ▸ hrp_len, he_rp, hl_rp, hne_a, fun u hs hnp hlt => ?_⟩
      rw [hrp] at hnp hlt
      exact evalDesc_eq_before_leftSibling hle hfe hk hgk hprev_k hs hnp hlt
  · have hff : De.isFailed = false := Bool.eq_false_iff.2 hfe
    simp only [hff, Bool.not_false, ↓reduceIte] at hfound ⊢
    have hne_r : De.rootSeed ≠ (evalDesc C N Dl []).getD [] := fun h => by simp [h] at hfound
    simp only [bne_iff_ne.2 hne_r, ↓reduceIte]
    have he0 : evalDesc C N De [] = some De.rootSeed := by
      rw [evalDesc_of_isFailed_false hff, ggmEval_nil]
    obtain ⟨al0, hal0⟩ := exists_evalDesc_of_descStopLt_false hle he0
    refine ⟨Nat.zero_le d, he0, by simp [hal0], by simpa [hal0] using hne_r,
      fun _ _ hnp _ => absurd List.nil_prefix hnp⟩

/-- When `histreeFindFirstDiff` finds a root disagreement `diff`, the terminal node of
`histreeDescentStep^[d]` is the post-order-first disagreeing node between `De` and `Dl`. -/
private theorem histreeDescent_is_first_diff {C : List Bool → List Bool} {N d : ℕ}
    {De Dl : HistreeDesc} (hDe : De.wellFormed N d = true) (hDl : Dl.wellFormed N d = true)
    (hle : descStopLt Dl De = false) {rp ae al : List Bool}
    (hrp_len : rp.length ≤ d) (he_rp : evalDesc C N De rp = some ae)
    (hl_rp : evalDesc C N Dl rp = some al) (hne_rp : ae ≠ al)
    (hbefore_rp : ∀ u : List Bool, (evalDesc C N De u).isSome = true →
      ¬(rp <+: u) → postOrderLt u rp = true → evalDesc C N De u = evalDesc C N Dl u) :
    let final := (histreeDescentStep C N d)^[d] ⟨false, false, rp, ae, al⟩
    histreeAction C N De final.cur ≠ histreeAction C N Dl final.cur ∧
    ∀ u : List Bool, u.length ≤ d → postOrderLt u final.cur = true →
      histreeAction C N De u = histreeAction C N Dl u := by
  intro final
  obtain ⟨hpre_f, _, he_f, hl_f, hne_f, hsub_f, _, _⟩ :=
    histreeDescent_spec hrp_len he_rp hl_rp hne_rp
  constructor
  · intro hact
    have hse : (evalDesc C N De final.cur).isSome = true := by
      rw [he_f]
      rfl
    have hsl : (evalDesc C N Dl final.cur).isSome = true := by
      rw [hl_f]
      rfl
    have heq_ev := (evalDesc_eq_iff_action_eq hDe hDl hse hsl).2 hact
    exact hne_f (Option.some.inj (he_f.symm.trans (heq_ev.trans hl_f)))
  · intro u hu_len hlt_u
    have hsf : (evalDesc C N De final.cur).isSome = true := by
      rw [he_f]
      rfl
    have hs_e : (evalDesc C N De u).isSome = true := by
      rw [isSome_evalDesc_iff]
      exact ((isSome_evalDesc_iff final.cur).1 hsf).imp_right (postOrderLt_trans hlt_u)
    refine (evalDesc_eq_iff_action_eq hDe hDl hs_e
      (isSome_evalDesc_of_descStopLt_false hle hs_e)).1 ?_
    by_cases hpre_u : rp <+: u
    · exact hsub_f u hpre_u hu_len hlt_u
    · refine hbefore_rp u hs_e hpre_u ?_
      by_cases heq_rf : rp = final.cur
      · exact heq_rf ▸ hlt_u
      · obtain ⟨suf, hsuf⟩ := hpre_f
        have hpos : 0 < suf.length := List.length_pos_iff.2 fun h =>
          heq_rf (by simpa [h] using hsuf)
        have hfd : postOrderLt final.cur rp = true := by
          rw [← hsuf]
          unfold postOrderLt
          rw [Bool.or_eq_true]
          right
          simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
            decide_eq_true_eq]
          refine ⟨fun j hj => List.getD_append _ _ _ _ (by simp at hj; omega), ?_⟩
          simp
          omega
        exact postOrderLt_trans hlt_u hfd

/-- Symmetry helper for `actionLocalLt` when swapping two distinct `N`-bit labels. -/
private theorem actionLocalLt_swap_labels {N d : ℕ} {u ve vl : List Bool} {tb : Bool}
    (hve : ve.length = N) (hvl : vl.length = N) (hne : ve ≠ vl) (swapped : Bool) :
    (let cmp := if u.length == d then leafRankLt N tb ve vl else BitString.wordLt ve vl
     if swapped then !cmp else cmp) =
      actionLocalLt N d u tb
        (.label (BitString.ofList N (if swapped then vl else ve)))
        (.label (BitString.ofList N (if swapped then ve else vl))) := by
  have hne_bs : BitString.ofList N ve ≠ BitString.ofList N vl := fun h =>
    hne ((ofList_eq_iff_of_length hve hvl).1 h)
  cases swapped
  · by_cases hlen : u.length = d
    · simp only [hlen, beq_self_eq_true, ↓reduceIte, actionLocalLt, Bool.false_eq_true,
        BitString.ofFn_ofList hve, BitString.ofFn_ofList hvl]
    · simp only [beq_eq_false_iff_ne.2 hlen, Bool.false_eq_true, ↓reduceIte, actionLocalLt,
        BitString.ofFn_ofList hve, BitString.ofFn_ofList hvl]
  · by_cases hlen : u.length = d
    · simp only [hlen, beq_self_eq_true, ↓reduceIte, actionLocalLt,
        BitString.ofFn_ofList hve, BitString.ofFn_ofList hvl]
      simpa only [BitString.ofFn_ofList hve, BitString.ofFn_ofList hvl] using
        (isStrictLinearOrder_leafRankLt N tb).not_lt_eq_lt_swap hne_bs
    · simp only [beq_eq_false_iff_ne.2 hlen, Bool.false_eq_true, ↓reduceIte, actionLocalLt,
        BitString.ofFn_ofList hve, BitString.ofFn_ofList hvl]
      simpa only [BitString.ofFn_ofList hve, BitString.ofFn_ofList hvl] using
        (isStrictLinearOrder_wordLt N).not_lt_eq_lt_swap hne_bs

/-- Key alignment theorem: if `leafBit` depends only on strictly earlier leaves in `evalDesc`,
then `histreeDescLt` on well-formed `HistreeDesc`s agrees with `actionLocalLt` at the
post-order-first disagreeing node `t*`. -/
private theorem histreeDescLt_eq_actionLocalLt {C : List Bool → List Bool} {N d : ℕ}
    {leafBit : List Bool → HistreeDesc → Bool}
    (hleaf_hist : ∀ (j : List Bool) (D₁ D₂ : HistreeDesc),
      j.length = d →
      (∀ j' : List Bool, j'.length = d → BitString.binaryValue j' < BitString.binaryValue j →
        evalDesc C N D₁ j' = evalDesc C N D₂ j') →
      leafBit j D₁ = leafBit j D₂)
    {D₁ D₂ : HistreeDesc} (hD₁ : D₁.wellFormed N d = true) (hD₂ : D₂.wellFormed N d = true)
    (t : TreeNode d)
    (hdiff : histreeAction C N D₁ (treeNodeToList t) ≠ histreeAction C N D₂ (treeNodeToList t))
    (hprev : ∀ t' : TreeNode d, postOrderLt (treeNodeToList t') (treeNodeToList t) = true →
      histreeAction C N D₁ (treeNodeToList t') = histreeAction C N D₂ (treeNodeToList t')) :
    histreeDescLt C N d leafBit D₁ D₂ =
      actionLocalLt N d (treeNodeToList t) (leafBit (treeNodeToList t) D₁)
        (histreeAction C N D₁ (treeNodeToList t)) (histreeAction C N D₂ (treeNodeToList t)) := by
  have hne : D₁ ≠ D₂ := fun heq => hdiff (by rw [heq])
  unfold histreeDescLt
  simp only [hD₁, hD₂, Bool.not_true, Bool.false_or, beq_eq_false_iff_ne.2 hne]
  set swapped := descStopLt D₂ D₁
  set De := if swapped then D₂ else D₁
  set Dl := if swapped then D₁ else D₂
  have hle : descStopLt Dl De = false := descStopLt_swap_false D₁ D₂
  have hswap_props :
      De.wellFormed N d = true ∧ Dl.wellFormed N d = true ∧ De ≠ Dl ∧
      histreeAction C N De (treeNodeToList t) ≠ histreeAction C N Dl (treeNodeToList t) ∧
      ∀ u : List Bool, u.length ≤ d → postOrderLt u (treeNodeToList t) = true →
        histreeAction C N De u = histreeAction C N Dl u := by
    have hprev' (u : List Bool) (hu : u.length ≤ d)
        (hlt : postOrderLt u (treeNodeToList t) = true) :
        histreeAction C N D₁ u = histreeAction C N D₂ u := by
      have h := hprev (listToTreeNode u hu) (by rwa [treeNodeToList_listToTreeNode])
      rwa [treeNodeToList_listToTreeNode] at h
    cases hsw : swapped
    · exact ⟨by simpa [De, hsw] using hD₁, by simpa [Dl, hsw] using hD₂,
        by simpa [De, Dl, hsw] using hne, by simpa [De, Dl, hsw] using hdiff,
        fun u hu hlt => by simpa [De, Dl, hsw] using hprev' u hu hlt⟩
    · exact ⟨by simpa [De, hsw] using hD₂, by simpa [Dl, hsw] using hD₁,
        by simpa [De, Dl, hsw] using hne.symm, by simpa [De, Dl, hsw] using hdiff.symm,
        fun u hu hlt => by simpa [De, Dl, hsw] using (hprev' u hu hlt).symm⟩
  obtain ⟨hDe, hDl, hDeDl_ne, hdiff_ed, hprev_ed⟩ := hswap_props
  have huniq_first (u0 : List Bool) (hu0 : u0.length ≤ d)
      (hd0 : histreeAction C N De u0 ≠ histreeAction C N Dl u0)
      (hp0 : ∀ u : List Bool, u.length ≤ d → postOrderLt u u0 = true →
        histreeAction C N De u = histreeAction C N Dl u) : u0 = treeNodeToList t := by
    rcases postOrderLt_trichotomy u0 (treeNodeToList t) with heq | hlt | hgt
    · exact heq
    · exact absurd (hprev_ed u0 hu0 hlt) hd0
    · exact absurd (hp0 (treeNodeToList t) (length_treeNodeToList_le t) hgt) hdiff_ed
  set diff := histreeFindFirstDiff C N De Dl
  cases hfound : diff.found
  · obtain ⟨hfe, hu_lt_d, hagree_all_some, vl, hvl⟩ :=
      histreeFindFirstDiff_not_found_spec hDe hDl hDeDl_ne hle hfound
    have hDe_none_u := evalDesc_failed_self_none (C := C) (N := N) hfe
    have hu_eq : De.uPath = treeNodeToList t :=
      huniq_first De.uPath hu_lt_d.le (by simp [histreeAction, hDe_none_u, hvl, hfe]) fun u _ hlt =>
        let hs : (evalDesc C N De u).isSome = true := (isSome_evalDesc_iff u).2 (Or.inr hlt)
        let heq := hagree_all_some u hs
        (evalDesc_eq_iff_action_eq hDe hDl hs (heq ▸ hs)).1 heq
    simp only [Bool.not_false, ↓reduceIte]
    cases hsw : swapped
    · rw [show D₁ = De by simp [De, hsw], show D₂ = Dl by simp [Dl, hsw]]
      simp [← hu_eq, histreeAction, hDe_none_u, hfe, hvl, actionLocalLt]
    · rw [show D₁ = Dl by simp [Dl, hsw], show D₂ = De by simp [De, hsw]]
      simp [← hu_eq, histreeAction, hDe_none_u, hfe, hvl, actionLocalLt]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hrp_len, he_rp, hl_rp, hne_rp, hbefore_rp⟩ :=
      histreeFindFirstDiff_found_spec hDe hle hfound
    obtain ⟨_, hlen_f, he_f, hl_f, hne_f, _, hdone_f, hnd_f⟩ :=
      histreeDescent_spec hrp_len he_rp hl_rp hne_rp
    obtain ⟨hd_f, hp_f⟩ :=
      histreeDescent_is_first_diff hDe hDl hle hrp_len he_rp hl_rp hne_rp hbefore_rp
    set final := (histreeDescentStep C N d)^[d] ⟨false, false, diff.rp, diff.ae, diff.al⟩
    have hcur_eq : final.cur = treeNodeToList t := huniq_first final.cur hlen_f hd_f hp_f
    have hve_len : final.ve.length = N := length_of_evalDesc_eq_some hDe he_f
    have hvl_len : final.vl.length = N := length_of_evalDesc_eq_some hDl hl_f
    have hact_pair :
        histreeAction C N D₁ (treeNodeToList t) =
          .label (BitString.ofList N (if swapped then final.vl else final.ve)) ∧
        histreeAction C N D₂ (treeNodeToList t) =
          .label (BitString.ofList N (if swapped then final.ve else final.vl)) := by
      have hae : histreeAction C N De (treeNodeToList t) =
          .label (BitString.ofList N final.ve) := by
        simp [← hcur_eq, histreeAction, he_f]
      have hal : histreeAction C N Dl (treeNodeToList t) =
          .label (BitString.ofList N final.vl) := by
        simp [← hcur_eq, histreeAction, hl_f]
      cases hsw : swapped
      · exact ⟨by simpa [De, hsw] using hae, by simpa [Dl, hsw] using hal⟩
      · exact ⟨by simpa [Dl, hsw] using hal, by simpa [De, hsw] using hae⟩
    rw [hact_pair.1, hact_pair.2]
    have hswap := actionLocalLt_swap_labels (d := d) (u := treeNodeToList t)
      (tb := leafBit (treeNodeToList t) D₁) hve_len hvl_len hne_f swapped
    cases hdone_val : final.done
    · have hlen_t : (treeNodeToList t).length = d := hcur_eq ▸ hnd_f hdone_val
      have hleaf_eq : leafBit final.cur De = leafBit (treeNodeToList t) D₁ := by
        rw [hcur_eq]
        refine hleaf_hist (treeNodeToList t) De D₁ hlen_t fun j' hj' hbv => ?_
        have hpo := (postOrderLt_iff_binaryValue_lt (hj'.trans hlen_t.symm)).2 hbv
        have heq_ed := evalDesc_eq_of_histreeAction_eq hDe hDl (hprev_ed j' (hj' ▸ le_rfl) hpo)
        cases hsw : swapped
        · simp [De, hsw]
        · simpa [De, Dl, hsw] using heq_ed
      simpa only [Bool.false_eq_true, ↓reduceIte, hleaf_eq, hlen_t, beq_self_eq_true] using hswap
    · obtain ⟨hlt_d, hpick⟩ := hdone_f hdone_val
      have hlen_t : (treeNodeToList t).length ≠ d := by
        rw [← hcur_eq]
        omega
      simpa only [↓reduceIte, hpick, beq_eq_false_iff_ne.2 hlen_t, Bool.false_eq_true] using hswap

/-- Well-formed `HistreeDesc`s form a strict linear order under `histreeDescLt` whenever `leafBit`
depends only on strictly lex-earlier leaves. -/
theorem isStrictLinearOrder_histreeDescLt {C : List Bool → List Bool} {N d : ℕ}
    {leafBit : List Bool → HistreeDesc → Bool}
    (hleaf_hist : ∀ (j : List Bool) (D₁ D₂ : HistreeDesc),
      j.length = d →
      (∀ j' : List Bool, j'.length = d → BitString.binaryValue j' < BitString.binaryValue j →
        evalDesc C N D₁ j' = evalDesc C N D₂ j') →
      leafBit j D₁ = leafBit j D₂) :
    IsStrictLinearOrder (fun D₁ D₂ : {D : HistreeDesc // D.wellFormed N d = true} =>
      histreeDescLt C N d leafBit D₁.val D₂.val) := by
  classical
  let trace : {D : HistreeDesc // D.wellFormed N d = true} → TreeNode d → HistreeNodeAction N :=
    fun D t => histreeAction C N D.val (treeNodeToList t)
  have hinj : Function.Injective trace := fun D₁ D₂ h =>
    Subtype.ext (histreeAction_injective D₁.property D₂.property fun t => congrFun h t)
  let bitOfHist : TreeNode d → (TreeNode d → HistreeNodeAction N) → Bool := fun t h =>
    if hex : ∃ D : {D : HistreeDesc // D.wellFormed N d = true},
        ∀ t' : TreeNode d, postOrderLt (treeNodeToList t') (treeNodeToList t) = true →
          trace D t' = h t' then
      leafBit (treeNodeToList t) (Classical.choose hex).val
    else false
  have hbit_eq (D : {D : HistreeDesc // D.wellFormed N d = true}) (t : TreeNode d)
      (ht : (treeNodeToList t).length = d) :
      bitOfHist t (trace D) = leafBit (treeNodeToList t) D.val := by
    have hex : ∃ D' : {D : HistreeDesc // D.wellFormed N d = true},
        ∀ t' : TreeNode d, postOrderLt (treeNodeToList t') (treeNodeToList t) = true →
          trace D' t' = trace D t' := ⟨D, fun _ _ => rfl⟩
    dsimp only [bitOfHist]
    rw [dite_eq_left hex]
    have hspec := Classical.choose_spec hex
    apply hleaf_hist (treeNodeToList t) (Classical.choose hex).val D.val ht
    intro j' hj' hbv
    have hpo := (postOrderLt_iff_binaryValue_lt (hj'.trans ht.symm)).2 hbv
    have hact := hspec (listToTreeNode j' (hj' ▸ le_rfl)) (by rwa [treeNodeToList_listToTreeNode])
    dsimp only [trace] at hact
    rw [treeNodeToList_listToTreeNode] at hact
    exact evalDesc_eq_of_histreeAction_eq (Classical.choose hex).property D.property hact
  let localLt : TreeNode d → (TreeNode d → HistreeNodeAction N) →
      HistreeNodeAction N → HistreeNodeAction N → Bool :=
    fun t h a₁ a₂ => actionLocalLt N d (treeNodeToList t) (bitOfHist t h) a₁ a₂
  refine isStrictLinearOrder_firstDiff (isStrictLinearOrder_postOrderLt_treeNode d) trace hinj
    localLt (fun t h => isStrictLinearOrder_actionLocalLt N d (treeNodeToList t) (bitOfHist t h))
    (fun t h₁ h₂ a₁ a₂ hhist => ?_) (fun D => by simp [histreeDescLt]) (fun D₁ D₂ t hd hp => ?_)
  · dsimp only [localLt, bitOfHist]
    have hex_iff : (∃ D : {D : HistreeDesc // D.wellFormed N d = true},
        ∀ t' : TreeNode d, postOrderLt (treeNodeToList t') (treeNodeToList t) = true →
          trace D t' = h₁ t') ↔
      (∃ D : {D : HistreeDesc // D.wellFormed N d = true},
        ∀ t' : TreeNode d, postOrderLt (treeNodeToList t') (treeNodeToList t) = true →
          trace D t' = h₂ t') :=
      exists_congr fun D => forall₂_congr fun t' ht' => by rw [hhist t' ht']
    by_cases h1 : ∃ D : {D : HistreeDesc // D.wellFormed N d = true},
        ∀ t' : TreeNode d, postOrderLt (treeNodeToList t') (treeNodeToList t) = true →
          trace D t' = h₁ t'
    · have h2 := hex_iff.1 h1
      rw [dite_eq_left h1, dite_eq_left h2]
      by_cases hlen : (treeNodeToList t).length = d
      · congr 1
        apply hleaf_hist (treeNodeToList t) (Classical.choose h1).val (Classical.choose h2).val hlen
        intro j' hj' hbv
        have hpo := (postOrderLt_iff_binaryValue_lt (hj'.trans hlen.symm)).2 hbv
        have ha1 := Classical.choose_spec h1 (listToTreeNode j' (hj' ▸ le_rfl))
          (by rwa [treeNodeToList_listToTreeNode])
        have ha2 := Classical.choose_spec h2 (listToTreeNode j' (hj' ▸ le_rfl))
          (by rwa [treeNodeToList_listToTreeNode])
        have h12 := hhist (listToTreeNode j' (hj' ▸ le_rfl))
          (by rwa [treeNodeToList_listToTreeNode])
        have hact : histreeAction C N (Classical.choose h1).val j' =
            histreeAction C N (Classical.choose h2).val j' := by
          simpa only [trace, treeNodeToList_listToTreeNode] using (ha1.trans h12).trans ha2.symm
        exact evalDesc_eq_of_histreeAction_eq (Classical.choose h1).property
          (Classical.choose h2).property hact
      · cases a₁ <;> cases a₂ <;> simp [actionLocalLt, beq_eq_false_iff_ne.2 hlen]
    · have h2 : ¬(∃ D : {D : HistreeDesc // D.wellFormed N d = true},
        ∀ t' : TreeNode d, postOrderLt (treeNodeToList t') (treeNodeToList t) = true →
          trace D t' = h₂ t') := fun h => h1 (hex_iff.2 h)
      rw [dite_eq_right h1, dite_eq_right h2]
  · rw [histreeDescLt_eq_actionLocalLt hleaf_hist D₁.property D₂.property t hd hp]
    dsimp only [localLt, trace]
    by_cases hlen : (treeNodeToList t).length = d
    · rw [hbit_eq D₁ t hlen]
    · cases histreeAction C N D₁.val (treeNodeToList t) <;>
        cases histreeAction C N D₂.val (treeNodeToList t) <;>
        simp [actionLocalLt, beq_eq_false_iff_ne.2 hlen]

/-- Fixed-width `histreeBitsLt` is a strict linear order on `BitString (descBitLen N d)`. -/
theorem isStrictLinearOrder_histreeBitsLt {C : List Bool → List Bool} {N d : ℕ}
    {leafBit : List Bool → HistreeDesc → Bool}
    (hleaf_hist : ∀ (j : List Bool) (D₁ D₂ : HistreeDesc),
      j.length = d →
      (∀ j' : List Bool, j'.length = d → BitString.binaryValue j' < BitString.binaryValue j →
        evalDesc C N D₁ j' = evalDesc C N D₂ j') →
      leafBit j D₁ = leafBit j D₂) :
    IsStrictLinearOrder (fun w₁ w₂ : BitString (descBitLen N d) =>
      histreeBitsLt C N d leafBit (List.ofFn w₁) (List.ofFn w₂)) := by
  let proj : BitString (descBitLen N d) → Option {D : HistreeDesc // D.wellFormed N d = true} :=
    fun w =>
      let D := decodeDesc N d (List.ofFn w)
      if h : D.wellFormed N d = true then some ⟨D, h⟩ else none
  let ltOpt : Option {D : HistreeDesc // D.wellFormed N d = true} →
      Option {D : HistreeDesc // D.wellFormed N d = true} → Bool
    | some D₁, some D₂ => histreeDescLt C N d leafBit D₁.val D₂.val
    | some _, none => true
    | none, _ => false
  have hordD := isStrictLinearOrder_histreeDescLt (C := C) (N := N) (d := d) hleaf_hist
  have hordOpt : IsStrictLinearOrder ltOpt := by
    refine ⟨fun x => ?_, fun x y z hxy hyz => ?_, fun x y hne => ?_⟩
    · cases x with
      | none => rfl
      | some D => exact hordD.irrefl D
    · cases x <;> cases y <;> cases z <;> simp only [ltOpt] at hxy hyz ⊢
      all_goals first
        | exact hordD.trans hxy hyz
        | exact Bool.noConfusion hxy
        | exact Bool.noConfusion hyz
    · cases x with
      | none =>
        cases y with
        | none => exact absurd rfl hne
        | some _ => exact Or.inr rfl
      | some D₁ =>
        cases y with
        | none => exact Or.inl rfl
        | some D₂ => exact hordD.total fun h => hne (congrArg some h)
  have hpb :=
    isStrictLinearOrder_pullback hordOpt (isStrictLinearOrder_wordLt (descBitLen N d)) proj
  suffices heq : (fun w₁ w₂ : BitString (descBitLen N d) =>
      histreeBitsLt C N d leafBit (List.ofFn w₁) (List.ofFn w₂)) =
      (fun w₁ w₂ : BitString (descBitLen N d) =>
        ltOpt (proj w₁) (proj w₂) ||
          (decide (proj w₁ = proj w₂) && BitString.wordLt (List.ofFn w₁) (List.ofFn w₂))) by
    rw [heq]; exact hpb
  funext w₁ w₂
  unfold histreeBitsLt
  dsimp only [proj]
  by_cases h1 : (decodeDesc N d (List.ofFn w₁)).wellFormed N d = true <;>
    by_cases h2 : (decodeDesc N d (List.ofFn w₂)).wellFormed N d = true
  · simp only [h1, h2, Bool.not_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
      ↓reduceIte, dite_eq_left, ltOpt, Option.some.injEq, Subtype.mk.injEq]
    by_cases heqD : decodeDesc N d (List.ofFn w₁) = decodeDesc N d (List.ofFn w₂)
    · have hirr := hordD.irrefl ⟨decodeDesc N d (List.ofFn w₂), h2⟩
      simp [heqD, hirr]
    · simp [beq_eq_false_iff_ne.2 heqD, decide_eq_false heqD]
  · have h2f : (decodeDesc N d (List.ofFn w₂)).wellFormed N d = false := Bool.eq_false_iff.2 h2
    simp [h1, h2f, ltOpt]
  · have h1f : (decodeDesc N d (List.ofFn w₁)).wellFormed N d = false := Bool.eq_false_iff.2 h1
    simp [h1f, h2, ltOpt]
  · have h1f : (decodeDesc N d (List.ofFn w₁)).wellFormed N d = false := Bool.eq_false_iff.2 h1
    have h2f : (decodeDesc N d (List.ofFn w₂)).wellFormed N d = false := Bool.eq_false_iff.2 h2
    simp [h1f, h2f, ltOpt]

/-! ### Minimality characterization of `histreeBitsLt` -/

/-- At any minimum `w*` of `histreeBitsLt`, `D* := decodeDesc N d w*` is well-formed and minimal
under `histreeDescLt` among all well-formed `HistreeDesc`s. -/
theorem decodeDesc_min_histreeBitsLt {C : List Bool → List Bool} {N d : ℕ}
    {leafBit : List Bool → HistreeDesc → Bool}
    {wstar : BitString (descBitLen N d)}
    (hmin : ∀ w' : BitString (descBitLen N d),
      histreeBitsLt C N d leafBit (List.ofFn w') (List.ofFn wstar) = false) :
    let Dstar := decodeDesc N d (List.ofFn wstar)
    Dstar.wellFormed N d = true ∧
      ∀ D' : HistreeDesc, D'.wellFormed N d = true →
        histreeDescLt C N d leafBit D' Dstar = false := by
  intro Dstar
  have hwf_zero : (HistreeDesc.inRange (List.replicate N false)).wellFormed N d = true := by
    simp [HistreeDesc.wellFormed, HistreeDesc.inRange]
  have hlen_enc (D : HistreeDesc) (hD : D.wellFormed N d = true) :
      (encodeDesc N d D).length = descBitLen N d := length_encodeDesc hD
  have hwf_star : Dstar.wellFormed N d = true := by
    by_contra hbad
    have hf : Dstar.wellFormed N d = false := Bool.eq_false_iff.2 hbad
    let w0 : BitString (descBitLen N d) :=
      BitString.ofList (descBitLen N d) (encodeDesc N d (HistreeDesc.inRange (List.replicate N
        false)))
    have hdec0 : decodeDesc N d (List.ofFn w0) = HistreeDesc.inRange (List.replicate N false) := by
      rw [BitString.ofFn_ofList (hlen_enc _ hwf_zero)]
      simpa only [List.append_nil] using decodeDesc_encodeDesc_append hwf_zero []
    have h := hmin w0
    unfold histreeBitsLt at h; dsimp only at h
    rw [hdec0, hwf_zero, show decodeDesc N d (List.ofFn wstar) = Dstar from rfl, hf] at h
    simp at h
  refine ⟨hwf_star, fun D' hD' => ?_⟩
  by_cases heq : D' = Dstar
  · rw [heq]; simp [histreeDescLt]
  · let w' : BitString (descBitLen N d) := BitString.ofList (descBitLen N d) (encodeDesc N d D')
    have hdec' : decodeDesc N d (List.ofFn w') = D' := by
      rw [BitString.ofFn_ofList (hlen_enc D' hD')]
      simpa only [List.append_nil] using decodeDesc_encodeDesc_append hD' []
    have h := hmin w'
    unfold histreeBitsLt at h; dsimp only at h
    rw [hdec', hD', show decodeDesc N d (List.ofFn wstar) = Dstar from rfl, hwf_star] at h
    simpa [beq_eq_false_iff_ne.2 heq] using h

/-- Given a well-formed failed description `Dstar` with `Dstar.uPath = p ++ [false]` and a preimage
`s` of `Dstar.vL ++ Dstar.vR`, stepping back to `p` with `vL := s` produces a well-formed
description agreeing with `Dstar` on all nodes strictly post-order before `Dstar.uPath` and
evaluating to `some s` at `Dstar.uPath`. -/
private theorem exists_improved_desc_of_append_false {C : List Bool → List Bool} {N d : ℕ}
    {Dstar : HistreeDesc} {p s : List Bool}
    (hDstar : Dstar.wellFormed N d = true) (hfail : Dstar.isFailed = true)
    (hu : Dstar.uPath = p ++ [false]) (hs : s.length = N)
    (hgL : ggmStep C N s false = Dstar.vL) (hgR : ggmStep C N s true = Dstar.vR) :
    ∃ D' : HistreeDesc, D'.wellFormed N d = true ∧ evalDesc C N D' Dstar.uPath = some s ∧
      ∀ u : List Bool, postOrderLt u Dstar.uPath = true →
        evalDesc C N D' u = evalDesc C N Dstar u := by
  have hwf := hDstar
  unfold HistreeDesc.wellFormed at hwf
  simp only [hfail, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq, List.isEmpty_iff] at hwf
  obtain ⟨⟨⟨⟨⟨_, hu_lt⟩, hls_len⟩, hls_all⟩, _⟩, _⟩ := hwf
  let D' := HistreeDesc.failed p Dstar.leftSeeds s (List.replicate N false)
  have hcnt_p : p.count true = Dstar.uPath.count true := by
    rw [hu]
    simp [List.count_append]
  have hp_lt : p.length < d := by
    rw [hu] at hu_lt
    simp only [List.length_append, List.length_singleton] at hu_lt
    omega
  have hD' : D'.wellFormed N d = true := by
    unfold HistreeDesc.wellFormed
    dsimp only [D', HistreeDesc.failed]
    simp [hp_lt, hcnt_p, hls_len, hls_all, hs]
  have hD'_u : evalDesc C N D' Dstar.uPath = some s := by
    rw [hu]
    simpa [D', HistreeDesc.failed] using evalDesc_failed_child (C := C) (N := N) (D := D') rfl false
  refine ⟨D', hD', hD'_u, fun u hlt => ?_⟩
  have hs_star : (evalDesc C N Dstar u).isSome = true := (isSome_evalDesc_iff u).2 (Or.inr hlt)
  rcases evalDesc_isSome_root_prefix hs_star with ⟨hbad, _⟩ | ⟨_, hroot⟩
  · exact absurd (hfail.symm.trans hbad) Bool.noConfusion
  · rcases hroot with ⟨k, hk, hgk, ⟨π, rfl⟩⟩ | ⟨π, rfl⟩ | ⟨π, rfl⟩
    · have hk_p : k < p.length := by
        rw [hu] at hk hgk
        simp only [List.length_append, List.length_singleton] at hk
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
        · exact h
        · rw [List.getD_append_right _ _ _ _ le_rfl] at hgk
          simp at hgk
      have htk_eq : Dstar.uPath.take k = p.take k := by
        rw [hu, List.take_append_of_le_length hk_p.le]
      have hgk_p : p.getD k false = true := by rwa [hu, List.getD_append _ _ _ _ hk_p] at hgk
      have he1 := evalDesc_failed_leftSibling (C := C) (N := N) hfail hk hgk
      have he2 : evalDesc C N D' (p.take k ++ [false]) =
          some (Dstar.leftSeeds.getD ((p.take k).count true) []) :=
        evalDesc_failed_leftSibling (C := C) (N := N) (D := D') rfl hk_p hgk_p
      rw [htk_eq] at he1 ⊢
      rw [evalDesc_append he2 π, evalDesc_append he1 π]
    · have he1 := evalDesc_failed_child (C := C) (N := N) hfail false
      have he2 : evalDesc C N D' (Dstar.uPath ++ [false]) = some Dstar.vL := by
        rw [evalDesc_append hD'_u [false]]
        simp [ggmEval, hgL]
      rw [evalDesc_append he2 π, evalDesc_append he1 π]
      rfl
    · have he1 := evalDesc_failed_child (C := C) (N := N) hfail true
      have he2 : evalDesc C N D' (Dstar.uPath ++ [true]) = some Dstar.vR := by
        rw [evalDesc_append hD'_u [true]]
        simp [ggmEval, hgR]
      rw [evalDesc_append he2 π, evalDesc_append he1 π]
      rfl

/-- Twin of `exists_improved_desc_of_append_false` when `Dstar.uPath = p ++ [true]`, popping the
last left-sibling seed into `vL` and setting `vR := s`. -/
private theorem exists_improved_desc_of_append_true {C : List Bool → List Bool} {N d : ℕ}
    {Dstar : HistreeDesc} {p s : List Bool}
    (hDstar : Dstar.wellFormed N d = true) (hfail : Dstar.isFailed = true)
    (hu : Dstar.uPath = p ++ [true]) (hs : s.length = N)
    (hgL : ggmStep C N s false = Dstar.vL) (hgR : ggmStep C N s true = Dstar.vR) :
    ∃ D' : HistreeDesc, D'.wellFormed N d = true ∧ evalDesc C N D' Dstar.uPath = some s ∧
      ∀ u : List Bool, postOrderLt u Dstar.uPath = true →
        evalDesc C N D' u = evalDesc C N Dstar u := by
  have hwf := hDstar
  unfold HistreeDesc.wellFormed at hwf
  simp only [hfail, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq, List.isEmpty_iff] at hwf
  obtain ⟨⟨⟨⟨⟨_, hu_lt⟩, hls_len⟩, hls_all⟩, _⟩, _⟩ := hwf
  have hcnt_u : Dstar.uPath.count true = p.count true + 1 := by
    rw [hu]
    simp [List.count_append]
  have hls_pos : 0 < Dstar.leftSeeds.length := by omega
  let ls' := Dstar.leftSeeds.dropLast
  let vL' := Dstar.leftSeeds.getLast (List.ne_nil_of_length_pos hls_pos)
  let D' := HistreeDesc.failed p ls' vL' s
  have hp_lt : p.length < d := by
    rw [hu] at hu_lt
    simp only [List.length_append, List.length_singleton] at hu_lt
    omega
  have hls'_len : ls'.length = p.count true := by simp [ls', hls_len, hcnt_u]
  have hls'_all : ls'.all (fun r => decide (r.length = N)) = true := by
    rw [List.all_eq_true] at hls_all ⊢
    exact fun r hr => hls_all r (List.dropLast_subset _ hr)
  have hvL'_len : vL'.length = N := by
    rw [List.all_eq_true] at hls_all
    exact of_decide_eq_true (hls_all _ (List.getLast_mem _))
  have hD' : D'.wellFormed N d = true := by
    unfold HistreeDesc.wellFormed
    dsimp only [D', HistreeDesc.failed]
    simp [hp_lt, hls'_len, hls'_all, hvL'_len, hs]
  have hD'_u : evalDesc C N D' Dstar.uPath = some s := by
    rw [hu]
    simpa [D', HistreeDesc.failed] using evalDesc_failed_child (C := C) (N := N) (D := D') rfl true
  refine ⟨D', hD', hD'_u, fun u hlt => ?_⟩
  have hs_star : (evalDesc C N Dstar u).isSome = true := (isSome_evalDesc_iff u).2 (Or.inr hlt)
  rcases evalDesc_isSome_root_prefix hs_star with ⟨hbad, _⟩ | ⟨_, hroot⟩
  · exact absurd (hfail.symm.trans hbad) Bool.noConfusion
  · rcases hroot with ⟨k, hk, hgk, ⟨π, rfl⟩⟩ | ⟨π, rfl⟩ | ⟨π, rfl⟩
    · rw [hu] at hk
      simp only [List.length_append, List.length_singleton] at hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk_p | rfl
      · have htk_eq : Dstar.uPath.take k = p.take k := by
          rw [hu, List.take_append_of_le_length hk_p.le]
        have hgk_p : p.getD k false = true := by rwa [hu, List.getD_append _ _ _ _ hk_p] at hgk
        have hidx_lt : (p.take k).count true < ls'.length := by
          rw [hls'_len]
          have hget : p[k] = true := by
            simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_p,
              Option.getD_some] using hgk_p
          have hsplit : p = p.take k ++ true :: p.drop (k + 1) := by
            conv_lhs => rw [← List.take_append_drop k p, List.drop_eq_getElem_cons hk_p, hget]
          conv_rhs => rw [hsplit]
          simp [List.count_append]
        have hgetD_eq : ls'.getD ((p.take k).count true) [] =
            Dstar.leftSeeds.getD ((p.take k).count true) [] := by
          rw [List.getD_eq_getElem _ _ hidx_lt,
            List.getD_eq_getElem _ _ (by simp [ls'] at hidx_lt; omega)]
          exact List.getElem_dropLast hidx_lt
        have he1 := evalDesc_failed_leftSibling (C := C) (N := N) hfail
          (by rw [hu]; simp; omega) hgk
        have he2 : evalDesc C N D' (p.take k ++ [false]) =
            some (ls'.getD ((p.take k).count true) []) :=
          evalDesc_failed_leftSibling (C := C) (N := N) (D := D') rfl hk_p hgk_p
        rw [htk_eq] at he1 ⊢
        rw [evalDesc_append he2 π, evalDesc_append he1 π, hgetD_eq]
      · have htk_eq : Dstar.uPath.take p.length = p := by rw [hu, List.take_left]
        have he1 := evalDesc_failed_leftSibling (C := C) (N := N) hfail (by rw [hu]; simp) hgk
        have he2 : evalDesc C N D' (p ++ [false]) = some vL' :=
          evalDesc_failed_child (C := C) (N := N) (D := D') rfl false
        have hget_last : Dstar.leftSeeds.getD (p.count true) [] = vL' := by
          have hidx : p.count true = Dstar.leftSeeds.length - 1 := by omega
          rw [hidx, List.getD_eq_getElem _ _ (by omega)]
          exact (List.getLast_eq_getElem (List.ne_nil_of_length_pos hls_pos)).symm
        rw [htk_eq] at he1 ⊢
        rw [evalDesc_append he2 π, evalDesc_append he1 π, hget_last]
    · have he1 := evalDesc_failed_child (C := C) (N := N) hfail false
      have he2 : evalDesc C N D' (Dstar.uPath ++ [false]) = some Dstar.vL := by
        rw [evalDesc_append hD'_u [false]]
        simp [ggmEval, hgL]
      rw [evalDesc_append he2 π, evalDesc_append he1 π]
      rfl
    · have he1 := evalDesc_failed_child (C := C) (N := N) hfail true
      have he2 : evalDesc C N D' (Dstar.uPath ++ [true]) = some Dstar.vR := by
        rw [evalDesc_append hD'_u [true]]
        simp [ggmEval, hgR]
      rw [evalDesc_append he2 π, evalDesc_append he1 π]
      rfl

/-- If the minimum `D*` of `histreeDescLt` has `D*.isFailed = true`, then `D*.vL ++ D*.vR` is
guaranteed to lie outside `Range(C)`. -/
theorem histreeDescLt_min_failed_not_in_range {C : List Bool → List Bool} {N d : ℕ}
    (hC : ∀ x, x.length = N → (C x).length = 2 * N)
    {leafBit : List Bool → HistreeDesc → Bool}
    (hleaf_hist : ∀ (j : List Bool) (D₁ D₂ : HistreeDesc),
      j.length = d →
      (∀ j' : List Bool, j'.length = d → BitString.binaryValue j' < BitString.binaryValue j →
        evalDesc C N D₁ j' = evalDesc C N D₂ j') →
      leafBit j D₁ = leafBit j D₂)
    {Dstar : HistreeDesc} (hDstar : Dstar.wellFormed N d = true)
    (hmin : ∀ D' : HistreeDesc, D'.wellFormed N d = true →
      histreeDescLt C N d leafBit D' Dstar = false)
    (hfail : Dstar.isFailed = true) :
    (Dstar.vL ++ Dstar.vR).length = 2 * N ∧
      ∀ x : List Bool, x.length = N → C x ≠ Dstar.vL ++ Dstar.vR := by
  have hwf := hDstar
  unfold HistreeDesc.wellFormed at hwf
  simp only [hfail, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq, List.isEmpty_iff] at hwf
  obtain ⟨⟨⟨⟨⟨_, hu_lt⟩, _⟩, _⟩, hvL_len⟩, hvR_len⟩ := hwf
  refine ⟨by simp [hvL_len, hvR_len]; omega, fun s hs hCs => ?_⟩
  have hgL : ggmStep C N s false = Dstar.vL := by
    unfold ggmStep
    dsimp only
    rw [clampOut_eq (hC s hs), hCs, List.take_left' hvL_len]
    simp
  have hgR : ggmStep C N s true = Dstar.vR := by
    unfold ggmStep
    dsimp only
    rw [clampOut_eq (hC s hs), hCs, List.drop_left' hvL_len]
    simp
  have hcontra (D' : HistreeDesc) (hD' : D'.wellFormed N d = true)
      (hD'_u : evalDesc C N D' Dstar.uPath = some s)
      (hD'_lt : ∀ u : List Bool, postOrderLt u Dstar.uPath = true →
        evalDesc C N D' u = evalDesc C N Dstar u) : False := by
    have hnone := evalDesc_failed_self_none (C := C) (N := N) hfail
    let t0 : TreeNode d := listToTreeNode Dstar.uPath hu_lt.le
    have hdiff : histreeAction C N D' (treeNodeToList t0) ≠
        histreeAction C N Dstar (treeNodeToList t0) := by
      rw [treeNodeToList_listToTreeNode]
      simp [histreeAction, hD'_u, hnone, hfail]
    have hprev : ∀ t' : TreeNode d, postOrderLt (treeNodeToList t') (treeNodeToList t0) = true →
        histreeAction C N D' (treeNodeToList t') = histreeAction C N Dstar (treeNodeToList t') := by
      intro t' ht'
      rw [treeNodeToList_listToTreeNode] at ht'
      have hs_star : (evalDesc C N Dstar (treeNodeToList t')).isSome = true :=
        (isSome_evalDesc_iff _).2 (Or.inr ht')
      have heq := hD'_lt (treeNodeToList t') ht'
      exact (evalDesc_eq_iff_action_eq hD' hDstar (heq ▸ hs_star) hs_star).1 heq
    have hlt := histreeDescLt_eq_actionLocalLt hleaf_hist hD' hDstar t0 hdiff hprev
    rw [treeNodeToList_listToTreeNode] at hlt
    simp only [histreeAction, hD'_u, hnone, hfail, decide_true, Bool.and_true, actionLocalLt] at hlt
    exact Bool.noConfusion ((hmin D' hD').symm.trans hlt)
  cases hu : Dstar.uPath using List.reverseRecOn with
  | nil =>
    let D' := HistreeDesc.inRange s
    have hD' : D'.wellFormed N d = true := by
      simp [D', HistreeDesc.wellFormed, HistreeDesc.inRange, hs]
    refine hcontra D' hD'
      (by rw [hu, evalDesc_of_isFailed_false (D := D') rfl, ggmEval_nil]; rfl) fun u hlt => ?_
    rw [hu] at hlt
    cases u with
    | nil =>
      rw [postOrderLt_irrefl] at hlt
      exact Bool.noConfusion hlt
    | cons b rest =>
      have h1 : evalDesc C N D' (b :: rest) = some (ggmEval C N (ggmStep C N s b) rest) := by
        rw [evalDesc_of_isFailed_false (D := D') rfl]
        simp [D', HistreeDesc.inRange, ggmEval]
      have h2 : evalDesc C N Dstar (b :: rest) =
          some (ggmEval C N (if b then Dstar.vR else Dstar.vL) rest) := by
        have hc := evalDesc_failed_child (C := C) (N := N) hfail b
        rw [hu, List.nil_append] at hc
        exact evalDesc_append hc rest
      rw [h1, h2]
      cases b <;> simp [hgL, hgR]
  | append_singleton p b =>
    cases b
    · obtain ⟨D', hD', hD'_u, hD'_lt⟩ :=
        exists_improved_desc_of_append_false hDstar hfail hu hs hgL hgR
      exact hcontra D' hD' hD'_u hD'_lt
    · obtain ⟨D', hD', hD'_u, hD'_lt⟩ :=
        exists_improved_desc_of_append_true hDstar hfail hu hs hgL hgR
      exact hcontra D' hD' hD'_u hD'_lt

private theorem length_filter_range_getD_eq_count (l : List Bool) :
    ((List.range l.length).filter (fun k => l.getD k false)).length = l.count true := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l c ih =>
    rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
      List.length_append, List.count_append, List.count_singleton]
    have hfilt_eq : (List.range l.length).filter (fun k => (l ++ [c]).getD k false) =
        (List.range l.length).filter (fun k => l.getD k false) :=
      List.filter_congr fun k hk => by rw [List.getD_append _ _ _ _ (List.mem_range.1 hk)]
    rw [hfilt_eq, ih]
    cases c <;> simp

private theorem leftSeeds_of_inRange_getD (C : List Bool → List Bool) (N : ℕ)
    (r p : List Bool) {k : ℕ} (hk : k < p.length) (hgk : p.getD k false = true) :
    (((List.range p.length).filter (fun i => p.getD i false)).map
        (fun i => ggmEval C N r (p.take i ++ [false]))).getD ((p.take k).count true) [] =
      ggmEval C N r (p.take k ++ [false]) := by
  have hsplit_r : List.range p.length =
      List.range k ++ k :: (List.range (p.length - (k + 1))).map (· + (k + 1)) := by
    apply List.ext_getElem (by simp; omega)
    intro i hi₁ hi₂
    simp only [List.length_range] at hi₁
    rw [List.getElem_range]
    by_cases hik : i < k
    · rw [List.getElem_append_left (by simp [hik]), List.getElem_range]
    · by_cases hieq : i = k
      · subst hieq
        rw [List.getElem_append_right (by simp)]
        simp
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_range]
        obtain ⟨m, hm⟩ : ∃ m, i - k = m + 1 := ⟨i - k - 1, by omega⟩
        simp only [hm, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
        omega
  have hcnt_pre : ((List.range k).filter (fun i => p.getD i false)).length =
      (p.take k).count true := by
    have hlen_tk : (p.take k).length = k := by simp [Nat.min_eq_left hk.le]
    have hfeq : (List.range k).filter (fun i => p.getD i false) =
        (List.range (p.take k).length).filter (fun i => (p.take k).getD i false) := by
      rw [hlen_tk]
      refine List.filter_congr fun i hi => ?_
      rw [List.mem_range] at hi
      simp [List.getD_eq_getElem?_getD, hi, hi.trans hk]
    rw [hfeq]
    exact length_filter_range_getD_eq_count (p.take k)
  rw [hsplit_r, List.filter_append, List.filter_cons_of_pos (p := fun i => p.getD i false) hgk,
    List.map_append, List.map_cons]
  have hlen_pre : (((List.range k).filter (fun i => p.getD i false)).map
      (fun i => ggmEval C N r (p.take i ++ [false]))).length = (p.take k).count true := by
    rw [List.length_map]
    exact hcnt_pre
  rw [List.getD_append_right _ _ _ _ hlen_pre.le, hlen_pre, Nat.sub_self, List.getD_cons_zero]

/-- Given an in-range description `Dstar` and a leaf `p ++ [b]` of length `d` together with a
replacement `N`-bit leaf label `honest`, constructs a well-formed failed description `D'` that
agrees with `Dstar` on every node strictly post-order-earlier than `p ++ [b]` and evaluates to
`some honest` at `p ++ [b]`. -/
private theorem exists_failedWitness_of_inRange {C : List Bool → List Bool} {N d : ℕ}
    {Dstar : HistreeDesc} (hDstar : Dstar.wellFormed N d = true) (hnf : Dstar.isFailed = false)
    {p honest : List Bool} (hp_len : p.length = d - 1) (hd : 1 ≤ d) (hhon_len : honest.length = N)
    (b : Bool) :
    ∃ D' : HistreeDesc,
      D'.wellFormed N d = true ∧
      evalDesc C N D' (p ++ [b]) = some honest ∧
      ∀ u : List Bool, u.length ≤ d → postOrderLt u (p ++ [b]) = true →
        evalDesc C N D' u = evalDesc C N Dstar u := by
  have hwf := hDstar
  unfold HistreeDesc.wellFormed at hwf
  simp only [hnf, Bool.not_false, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hwf
  have hr_len : Dstar.rootSeed.length = N := hwf.1.1.1.1
  have hp_lt : p.length < d := by omega
  let ls : List (List Bool) :=
    ((List.range p.length).filter (fun k => p.getD k false)).map
      (fun k => ggmEval C N Dstar.rootSeed (p.take k ++ [false]))
  have hls_len : ls.length = p.count true := by
    simp only [ls, List.length_map]
    exact length_filter_range_getD_eq_count p
  have hls_all : ls.all (fun s => decide (s.length = N)) = true := by
    rw [List.all_eq_true]
    intro s hs
    simp only [ls, List.mem_map] at hs
    obtain ⟨k, _, rfl⟩ := hs
    exact decide_eq_true (length_ggmEval hr_len _)
  let vL' := if b then ggmEval C N Dstar.rootSeed (p ++ [false]) else honest
  let vR' := if b then honest else List.replicate N false
  let D' := HistreeDesc.failed p ls vL' vR'
  refine ⟨D', ?_, ?_, ?_⟩
  · unfold HistreeDesc.wellFormed
    dsimp only [D', HistreeDesc.failed, vL', vR']
    cases b <;> simp [hp_lt, hls_len, hls_all, hhon_len, length_ggmEval hr_len]
  · have hchild := evalDesc_failed_child (C := C) (N := N) (D := D') rfl b
    dsimp only [D', HistreeDesc.failed, vL', vR'] at hchild
    cases b <;> exact hchild
  · intro u hu_len hlt_j
    unfold postOrderLt at hlt_j
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      List.all_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hlt_j
    rcases hlt_j with ⟨k, hk, hpref, huk, hjk⟩ | ⟨_, hgt_d⟩
    · have hku : k < u.length := (Nat.lt_min.1 hk).1
      have hkj : k < (p ++ [b]).length := (Nat.lt_min.1 hk).2
      obtain ⟨π, rfl⟩ := prefix_take_append_false_of_diff hku hkj hpref huk
      simp only [List.length_append, List.length_singleton] at hkj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hkj with hk_p | rfl
      · have hgk_p : p.getD k false = true := by rwa [List.getD_append _ _ _ _ hk_p] at hjk
        rw [List.take_append_of_le_length hk_p.le]
        have he1 : evalDesc C N D' (p.take k ++ [false]) =
            some (ls.getD ((p.take k).count true) []) :=
          evalDesc_failed_leftSibling (C := C) (N := N) (D := D') rfl hk_p hgk_p
        rw [leftSeeds_of_inRange_getD C N Dstar.rootSeed p hk_p hgk_p] at he1
        rw [evalDesc_append he1 π, evalDesc_of_isFailed_false hnf, Option.some.injEq,
          ← ggmEval_append]
      · have hb_t : b = true := by
          rw [List.getD_append_right _ _ _ _ le_rfl] at hjk
          simpa using hjk
        rw [List.take_left]
        have he1 : evalDesc C N D' (p ++ [false]) =
            some (ggmEval C N Dstar.rootSeed (p ++ [false])) := by
          simpa [D', HistreeDesc.failed, vL', hb_t] using
            evalDesc_failed_child (C := C) (N := N) (D := D') rfl false
        rw [evalDesc_append he1 π, evalDesc_of_isFailed_false hnf, Option.some.injEq,
          ← ggmEval_append]
    · simp only [List.length_append, List.length_singleton] at hgt_d
      omega

/-- If the minimum `D*` of `histreeDescLt` has `D*.isFailed = false` (and `1 ≤ d`), then
`ggmEval C N D*.rootSeed j` equals the honest leaf `(leafBit j D* :: 0^(N-1)).take N` on every
`d`-bit leaf `j`. -/
theorem histreeDescLt_min_inRange_eval {C : List Bool → List Bool} {N d : ℕ} (hd : 1 ≤ d)
    {leafBit : List Bool → HistreeDesc → Bool}
    (hleaf_hist : ∀ (j : List Bool) (D₁ D₂ : HistreeDesc),
      j.length = d →
      (∀ j' : List Bool, j'.length = d → BitString.binaryValue j' < BitString.binaryValue j →
        evalDesc C N D₁ j' = evalDesc C N D₂ j') →
      leafBit j D₁ = leafBit j D₂)
    {Dstar : HistreeDesc} (hDstar : Dstar.wellFormed N d = true)
    (hmin : ∀ D' : HistreeDesc, D'.wellFormed N d = true →
      histreeDescLt C N d leafBit D' Dstar = false)
    (hnf : Dstar.isFailed = false) :
    ∀ j : List Bool, j.length = d →
      ggmEval C N Dstar.rootSeed j = (leafBit j Dstar :: List.replicate (N - 1) false).take N := by
  intro j hj
  by_contra hne
  have hwf := hDstar
  unfold HistreeDesc.wellFormed at hwf
  simp only [hnf, Bool.not_false, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hwf
  have hr_len : Dstar.rootSeed.length = N := hwf.1.1.1.1
  cases hj_rev : j using List.reverseRecOn with
  | nil =>
    simp [hj_rev] at hj
    omega
  | append_singleton p b =>
    have hp_len : p.length = d - 1 := by
      rw [hj_rev] at hj
      simp only [List.length_append, List.length_singleton] at hj
      omega
    let honest := (leafBit j Dstar :: List.replicate (N - 1) false).take N
    have hhon_len : honest.length = N := by
      simp only [honest, List.length_take, List.length_cons, List.length_replicate]
      omega
    obtain ⟨D', hD', hD'_j, hagree_lt⟩ :=
      exists_failedWitness_of_inRange (C := C) hDstar hnf hp_len hd hhon_len b
    rw [← hj_rev] at hD'_j hagree_lt
    have hDstar_j : evalDesc C N Dstar j = some (ggmEval C N Dstar.rootSeed j) :=
      evalDesc_of_isFailed_false hnf j
    let t0 : TreeNode d := listToTreeNode j hj.le
    have hdiff : histreeAction C N D' (treeNodeToList t0) ≠
        histreeAction C N Dstar (treeNodeToList t0) := by
      rw [treeNodeToList_listToTreeNode]
      simp only [histreeAction, hD'_j, hDstar_j, ne_eq, HistreeNodeAction.label.injEq,
        ofList_eq_iff_of_length hhon_len (length_ggmEval hr_len j)]
      exact fun h => hne h.symm
    have hprev : ∀ t' : TreeNode d, postOrderLt (treeNodeToList t') (treeNodeToList t0) = true →
        histreeAction C N D' (treeNodeToList t') = histreeAction C N Dstar (treeNodeToList t') := by
      intro t' ht'
      rw [treeNodeToList_listToTreeNode] at ht'
      have heq := hagree_lt (treeNodeToList t') (length_treeNodeToList_le t') ht'
      have hs_star : (evalDesc C N Dstar (treeNodeToList t')).isSome = true := by
        rw [evalDesc_of_isFailed_false hnf]
        rfl
      exact (evalDesc_eq_iff_action_eq hD' hDstar (heq ▸ hs_star) hs_star).1 heq
    have hlt := histreeDescLt_eq_actionLocalLt hleaf_hist hD' hDstar t0 hdiff hprev
    rw [treeNodeToList_listToTreeNode] at hlt
    have hbit_eq : leafBit j D' = leafBit j Dstar :=
      hleaf_hist j D' Dstar hj fun j' hj' hbv =>
        hagree_lt j' hj'.le ((postOrderLt_iff_binaryValue_lt (hj'.trans hj.symm)).2 hbv)
    simp only [histreeAction, hD'_j, hDstar_j, hbit_eq, actionLocalLt, hj, beq_self_eq_true,
      ↓reduceIte, BitString.ofFn_ofList hhon_len,
      BitString.ofFn_ofList (length_ggmEval hr_len j)] at hlt
    have hrank : leafRankLt N (leafBit j Dstar) honest (ggmEval C N Dstar.rootSeed j) = true := by
      unfold leafRankLt
      simp [honest, bne_iff_ne.2 hne]
    rw [hrank] at hlt
    exact Bool.noConfusion ((hmin D' hD').symm.trans hlt)

/-! ### 4. Two-tree strict linear order for Range Avoidance -/

/-- **Two-tree strict linear order** on `avoidWitnessLen N`-bit strings for a length-doubling map
`C : {0, 1}^N → {0, 1}^{2N}` [KortenPitassi2024]: lexicographic product of the Tree-1 and Tree-2
`Histree` strict linear orders. -/
def twoTreeOrderLt (C : List Bool → List Bool) (N : ℕ) (w₁ w₂ : List Bool) : Bool :=
  let L := descBitLen N (4 * N)
  let a₁ := w₁.take L
  let a₂ := w₂.take L
  let b₁ := w₁.drop L
  let b₂ := w₂.drop L
  histreeBitsLt C N (4 * N) (leafBit1 C N) a₁ a₂ ||
    (decide (a₁ = a₂) &&
      histreeBitsLt C N (4 * N) (leafBit2 C N (decodeDesc N (4 * N) a₁).rootSeed) b₁ b₂)

/-- Deterministic non-image extractor from a single `avoidWitnessLen N`-bit witness string. -/
def twoTreeExtract (C : List Bool → List Bool) (N : ℕ) (w : List Bool) : List Bool :=
  let L := descBitLen N (4 * N)
  let D₁ := decodeDesc N (4 * N) (w.take L)
  if D₁.isFailed then D₁.vL ++ D₁.vR
  else
    let D₂ := decodeDesc N (4 * N) (w.drop L)
    if D₂.isFailed then D₂.vL ++ D₂.vR
    else lexFirstNonImage C N D₂.rootSeed

private theorem leafBit1_hist (C : List Bool → List Bool) (N : ℕ) :
    ∀ (j : List Bool) (D₁ D₂ : HistreeDesc),
      j.length = 4 * N →
      (∀ j' : List Bool, j'.length = 4 * N → BitString.binaryValue j' < BitString.binaryValue j →
        evalDesc C N D₁ j' = evalDesc C N D₂ j') →
      leafBit1 C N j D₁ = leafBit1 C N j D₂ := by
  intro j D₁ D₂ hj hprev
  unfold leafBit1
  by_cases hv : validLeaf1 N j = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set y := j.take (2 * N)
    set u := (j.drop (2 * N)).take N
    set p := j.drop (3 * N)
    set r := u.count true
    by_cases hr0 : r = 0
    · simp [hr0]
    · simp only [beq_eq_false_iff_ne.2 hr0, Bool.false_eq_true, ↓reduceIte]
      have hy_len : y.length = 2 * N := by simp [y, hj]
      have hu_len : u.length = N := by simp [u, hj]; omega
      have hp_len : p.length = N := by simp [p, hj]; omega
      have hr_le : r ≤ N := hu_len ▸ List.count_le_length
      have hv' := hv; unfold validLeaf1 at hv'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv'
      have hu_eq : u = List.replicate (N - r) false ++ List.replicate r true := hv'.1.2
      have hj_split : j = y ++ u ++ p := by
        have h1 := (List.take_append_drop (2 * N) j).symm
        have h2 := (List.take_append_drop N (j.drop (2 * N))).symm
        have h3 : (j.drop (2 * N)).drop N = j.drop (3 * N) := by rw [List.drop_drop]; congr 1; omega
        rw [h1, h2, h3, List.append_assoc]
      have hchild (b : Bool) :
          let jb := y ++ (List.replicate (N - (r - 1)) false ++ List.replicate (r - 1) true) ++
            p.take (N - r) ++ [b] ++ List.replicate (r - 1) false
          jb.length = 4 * N ∧ BitString.binaryValue jb < BitString.binaryValue j := by
        intro jb
        have hjb_len : jb.length = 4 * N := by
          simp only [jb, List.length_append, List.length_replicate, List.length_take,
            List.length_singleton, hy_len, hp_len]; omega
        have ht_len : (p.take (N - r) ++ [b] ++ List.replicate (r - 1) false).length =
          p.length := by
          simp [hp_len]; omega
        refine ⟨hjb_len, ?_⟩
        have h1 : jb = y ++ (List.replicate (N - (r - 1)) false ++ List.replicate (r - 1) true) ++
            (p.take (N - r) ++ [b] ++ List.replicate (r - 1) false) := by
              simp [jb, List.append_assoc]
        rw [h1, hj_split, hu_eq]
        exact binaryValue_unary_step_lt (by omega) hr_le ht_len
      rw [hprev _ (hchild false).1 (hchild false).2, hprev _ (hchild true).1 (hchild true).2]
  · have hvf : validLeaf1 N j = false := Bool.eq_false_iff.2 hv
    simp [hvf]

private theorem leafBit2_hist (C : List Bool → List Bool) (N : ℕ) (r₁ : List Bool) :
    ∀ (j : List Bool) (D₁ D₂ : HistreeDesc),
      j.length = 4 * N →
      (∀ j' : List Bool, j'.length = 4 * N → BitString.binaryValue j' < BitString.binaryValue j →
        evalDesc C N D₁ j' = evalDesc C N D₂ j') →
      leafBit2 C N r₁ j D₁ = leafBit2 C N r₁ j D₂ := by
  intro j D₁ D₂ hj hprev
  unfold leafBit2
  by_cases hv : validLeaf2 N j = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set u := j.take (2 * N)
    set q := j.drop (2 * N)
    set r := u.count true
    by_cases hr0 : r = 0
    · simp [hr0]
    · simp only [beq_eq_false_iff_ne.2 hr0, Bool.false_eq_true, ↓reduceIte]
      have hu_len : u.length = 2 * N := by simp [u, hj]
      have hq_len : q.length = 2 * N := by simp [q, hj]; omega
      have hr_le : r ≤ 2 * N := hu_len ▸ List.count_le_length
      have hv' := hv; unfold validLeaf2 at hv'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv'
      have hu_eq : u = List.replicate (2 * N - r) false ++ List.replicate r true := hv'.1.2
      have hj_split : j = u ++ q := (List.take_append_drop (2 * N) j).symm
      have hchild (b : Bool) :
          let jb := (List.replicate (2 * N - (r - 1)) false ++ List.replicate (r - 1) true) ++
            q.take (2 * N - r) ++ [b] ++ List.replicate (r - 1) false
          jb.length = 4 * N ∧ BitString.binaryValue jb < BitString.binaryValue j := by
        intro jb
        have hjb_len : jb.length = 4 * N := by
          simp only [jb, List.length_append, List.length_replicate, List.length_take,
            List.length_singleton, hq_len]; omega
        have ht_len : (q.take (2 * N - r) ++ [b] ++ List.replicate (r - 1) false).length =
          q.length := by
          simp [hq_len]; omega
        refine ⟨hjb_len, ?_⟩
        have h1 : jb =
          [] ++ (List.replicate (2 * N - (r - 1)) false ++ List.replicate (r - 1) true) ++
            (q.take (2 * N - r) ++ [b] ++ List.replicate (r - 1) false) := by
          simp [jb, List.append_assoc]
        have h2 : j = [] ++ u ++ q := by simpa using hj_split
        rw [h1, h2, hu_eq]
        exact binaryValue_unary_step_lt (by omega) hr_le ht_len
      rw [hprev _ (hchild false).1 (hchild false).2, hprev _ (hchild true).1 (hchild true).2]
  · have hvf : validLeaf2 N j = false := Bool.eq_false_iff.2 hv
    simp [hvf]

/-- Equivalence splitting `BitString (avoidWitnessLen N)` into two `descBitLen N (4 * N)` halves. -/
private def splitAvoidWitness (N : ℕ) :
    BitString (avoidWitnessLen N) ≃
      BitString (descBitLen N (4 * N)) × BitString (descBitLen N (4 * N)) where
  toFun w :=
    (BitString.ofList (descBitLen N (4 * N)) ((List.ofFn w).take (descBitLen N (4 * N))),
     BitString.ofList (descBitLen N (4 * N)) ((List.ofFn w).drop (descBitLen N (4 * N))))
  invFun p := BitString.ofList (avoidWitnessLen N) (List.ofFn p.1 ++ List.ofFn p.2)
  left_inv w := by
    have hL : descBitLen N (4 * N) ≤ avoidWitnessLen N := by unfold avoidWitnessLen; omega
    have hlen1 : ((List.ofFn w).take (descBitLen N (4 * N))).length = descBitLen N (4 * N) := by
      simp only [List.length_take, List.length_ofFn, Nat.min_eq_left hL]
    have hlen2 : ((List.ofFn w).drop (descBitLen N (4 * N))).length = descBitLen N (4 * N) := by
      rw [List.length_drop, List.length_ofFn, avoidWitnessLen]; omega
    dsimp only
    rw [BitString.ofFn_ofList hlen1, BitString.ofFn_ofList hlen2, List.take_append_drop,
      BitString.ofList_ofFn]
  right_inv p := by
    have hlen : (List.ofFn p.1 ++ List.ofFn p.2).length = avoidWitnessLen N := by
      simp [avoidWitnessLen]; omega
    dsimp only
    rw [BitString.ofFn_ofList hlen, List.take_left' List.length_ofFn,
      List.drop_left' List.length_ofFn, BitString.ofList_ofFn, BitString.ofList_ofFn]

/-- **`twoTreeOrderLt` is a strict linear order** on `BitString (avoidWitnessLen N)` for every
map `C` and width `N`. -/
theorem isStrictLinearOrder_twoTreeOrderLt (C : List Bool → List Bool) (N : ℕ) :
    IsStrictLinearOrder (fun w₁ w₂ : BitString (avoidWitnessLen N) =>
      twoTreeOrderLt C N (List.ofFn w₁) (List.ofFn w₂)) := by
  have h1 := isStrictLinearOrder_histreeBitsLt (leafBit1_hist C N)
  have h2 := fun a : BitString (descBitLen N (4 * N)) =>
    isStrictLinearOrder_histreeBitsLt
      (leafBit2_hist C N (decodeDesc N (4 * N) (List.ofFn a)).rootSeed)
  have hprod := isStrictLinearOrder_lexProduct h1 h2
  have heq (w₁ w₂ : BitString (avoidWitnessLen N)) :
      twoTreeOrderLt C N (List.ofFn w₁) (List.ofFn w₂) =
        (histreeBitsLt C N (4 * N) (leafBit1 C N) (List.ofFn (splitAvoidWitness N w₁).1)
            (List.ofFn (splitAvoidWitness N w₂).1) ||
          (decide ((splitAvoidWitness N w₁).1 = (splitAvoidWitness N w₂).1) &&
            histreeBitsLt C N (4 * N)
              (leafBit2 C N (decodeDesc N (4 * N) (List.ofFn (splitAvoidWitness N w₁).1)).rootSeed)
              (List.ofFn (splitAvoidWitness N w₁).2) (List.ofFn (splitAvoidWitness N w₂).2))) := by
    have hL : descBitLen N (4 * N) ≤ avoidWitnessLen N := by
      unfold avoidWitnessLen
      omega
    have htk (w : BitString (avoidWitnessLen N)) :
        List.ofFn (splitAvoidWitness N w).1 = (List.ofFn w).take (descBitLen N (4 * N)) :=
      BitString.ofFn_ofList (by simp only [List.length_take, List.length_ofFn, Nat.min_eq_left hL])
    have hdp (w : BitString (avoidWitnessLen N)) :
        List.ofFn (splitAvoidWitness N w).2 = (List.ofFn w).drop (descBitLen N (4 * N)) :=
      BitString.ofFn_ofList (by
        rw [List.length_drop, List.length_ofFn, avoidWitnessLen]
        omega)
    have hdec_eq : decide ((splitAvoidWitness N w₁).1 = (splitAvoidWitness N w₂).1) =
        decide ((List.ofFn w₁).take (descBitLen N (4 * N)) =
          (List.ofFn w₂).take (descBitLen N (4 * N))) := by
      rw [← htk w₁, ← htk w₂]
      exact decide_eq_decide.2 ⟨fun h => congrArg List.ofFn h, fun h => List.ofFn_injective h⟩
    unfold twoTreeOrderLt
    dsimp only
    rw [htk w₁, htk w₂, hdp w₁, hdp w₂, hdec_eq]
  refine ⟨fun w => ?_, fun w₁ w₂ w₃ h12 h23 => ?_, fun w₁ w₂ hne => ?_⟩
  · dsimp only
    rw [heq]
    exact hprod.irrefl _
  · dsimp only at h12 h23 ⊢
    rw [heq] at h12 h23 ⊢
    exact hprod.trans h12 h23
  · dsimp only
    rw [heq w₁ w₂, heq w₂ w₁]
    exact hprod.total fun h => hne ((splitAvoidWitness N).injective h)

/-- Helper: if `r₁` computes the Tree-1 self-reduction faithfully on all `4 * N`-bit leaves, then
`inRangeViaG1 C N r₁ y = true ↔ ∃ x, x.length = N ∧ C x = y`. -/
private theorem inRangeViaG1_iff_of_leafBit1 {C : List Bool → List Bool} {N : ℕ} (hN : 1 ≤ N)
    (hC : ∀ x, x.length = N → (C x).length = 2 * N) {r₁ : List Bool} (_hr₁_len : r₁.length = N)
    (heval : ∀ j : List Bool, j.length = 4 * N →
      ggmEval C N r₁ j =
        (leafBit1 C N j (HistreeDesc.inRange r₁) :: List.replicate (N - 1) false).take N) :
    ∀ j : List Bool, j.length = 4 * N → validLeaf1 N j = true →
      (ggmEval C N r₁ j).getD 0 false =
        @decide (∃ suf : List Bool, suf.length = ((j.drop (2 * N)).take N).count true ∧
          C ((j.drop (3 * N)).take (N - ((j.drop (2 * N)).take N).count true) ++ suf) =
            j.take (2 * N)) (Classical.propDecidable _) := by
  intro j
  induction hbv : BitString.binaryValue j using Nat.strong_induction_on generalizing j with
  | _ v ih =>
    intro hj hval
    have htakeN : ∀ b : Bool, (b :: List.replicate (N - 1) false).take N =
        b :: List.replicate (N - 1) false := fun _ => List.take_of_length_le (by simp; omega)
    rw [heval j hj, htakeN, List.getD_cons_zero]
    rw [leafBit1_eq hC hj fun j' hj' hv' hlt' => by
      rw [evalDesc_of_isFailed_false (D := HistreeDesc.inRange r₁) rfl, Option.getD_some]
      exact ih (BitString.binaryValue j') (hbv ▸ hlt') j' rfl hj' hv']
    simp only [hval, ↓reduceIte]

private theorem lexFirstNonImage_spec_of_leafBit {C : List Bool → List Bool} {N : ℕ} (hN : 1 ≤ N)
    (hC : ∀ x, x.length = N → (C x).length = 2 * N) {r₁ r₂ : List Bool}
    (hr₁_len : r₁.length = N) (_hr₂_len : r₂.length = N)
    (heval1 : ∀ j : List Bool, j.length = 4 * N →
      ggmEval C N r₁ j =
        (leafBit1 C N j (HistreeDesc.inRange r₁) :: List.replicate (N - 1) false).take N)
    (heval2 : ∀ j : List Bool, j.length = 4 * N →
      ggmEval C N r₂ j =
        (leafBit2 C N r₁ j (HistreeDesc.inRange r₂) :: List.replicate (N - 1) false).take N) :
    (lexFirstNonImage C N r₂).length = 2 * N ∧
      ∀ x : List Bool, x.length = N → C x ≠ lexFirstNonImage C N r₂ := by
  have h1_leaf := inRangeViaG1_iff_of_leafBit1 hN hC hr₁_len heval1
  have hinRange_iff (y : List Bool) (hy : y.length = 2 * N) :
      inRangeViaG1 C N r₁ y = true ↔ ∃ x : List Bool, x.length = N ∧ C x = y :=
    inRangeViaG1_iff_of_validLeaf1 hC h1_leaf hy
  have h2_leaf : ∀ j : List Bool, j.length = 4 * N → validLeaf2 N j = true →
      (ggmEval C N r₂ j).getD 0 false =
        @decide (∃ suf : List Bool, suf.length = (j.take (2 * N)).count true ∧
          inRangeViaG1 C N r₁ ((j.drop (2 * N)).take (2 * N - (j.take (2 * N)).count true) ++
            suf) =
            false) (Classical.propDecidable _) := by
    intro j
    induction hbv : BitString.binaryValue j using Nat.strong_induction_on generalizing j with
    | _ v ih =>
      intro hj hval
      have htakeN : ∀ b : Bool, (b :: List.replicate (N - 1) false).take N =
          b :: List.replicate (N - 1) false := fun _ => List.take_of_length_le (by simp; omega)
      rw [heval2 j hj, htakeN, List.getD_cons_zero]
      rw [leafBit2_eq r₁ hj fun j' hj' hv' hlt' => by
        rw [evalDesc_of_isFailed_false (D := HistreeDesc.inRange r₂) rfl, Option.getD_some]
        exact ih (BitString.binaryValue j') (hbv ▸ hlt') j' rfl hj' hv']
      simp only [hval, ↓reduceIte]
  exact lexFirstNonImage_spec_of_validLeaf2 hN hC hinRange_iff h2_leaf

/-- **Master two-tree linear-order Range-Avoidance specification** [KortenPitassi2024]:
at the unique minimum `w*` of `twoTreeOrderLt C N` on `BitString (avoidWitnessLen N)` (`1 ≤ N`),
`twoTreeExtract C N (List.ofFn w*)` has length `2 * N` and lies outside the range of `C`. -/
theorem twoTreeExtract_min_spec {C : List Bool → List Bool} {N : ℕ} (hN : 1 ≤ N)
    (hC : ∀ x, x.length = N → (C x).length = 2 * N)
    {wstar : BitString (avoidWitnessLen N)}
    (hmin : ∀ w' : BitString (avoidWitnessLen N),
      twoTreeOrderLt C N (List.ofFn w') (List.ofFn wstar) = false) :
    (twoTreeExtract C N (List.ofFn wstar)).length = 2 * N ∧
      ∀ x : List Bool, x.length = N → C x ≠ twoTreeExtract C N (List.ofFn wstar) := by
  have hL : descBitLen N (4 * N) ≤ avoidWitnessLen N := by
    unfold avoidWitnessLen
    omega
  have htk (w : BitString (avoidWitnessLen N)) :
      List.ofFn (splitAvoidWitness N w).1 = (List.ofFn w).take (descBitLen N (4 * N)) :=
    BitString.ofFn_ofList (by simp [Nat.min_eq_left hL])
  have hdp (w : BitString (avoidWitnessLen N)) :
      List.ofFn (splitAvoidWitness N w).2 = (List.ofFn w).drop (descBitLen N (4 * N)) :=
    BitString.ofFn_ofList (by
      rw [List.length_drop, List.length_ofFn, avoidWitnessLen]
      omega)
  set astar := (splitAvoidWitness N wstar).1
  set bstar := (splitAvoidWitness N wstar).2
  have hmin_prod : ∀ q : BitString (descBitLen N (4 * N)) × BitString (descBitLen N (4 * N)),
      (histreeBitsLt C N (4 * N) (leafBit1 C N) (List.ofFn q.1) (List.ofFn astar) ||
        (decide (q.1 = astar) &&
          histreeBitsLt C N (4 * N)
            (leafBit2 C N (decodeDesc N (4 * N) (List.ofFn q.1)).rootSeed)
            (List.ofFn q.2) (List.ofFn bstar))) = false := by
    intro q
    let wq := (splitAvoidWitness N).symm q
    have hq_eq : splitAvoidWitness N wq = q := (splitAvoidWitness N).apply_symm_apply q
    have hw := hmin wq
    unfold twoTreeOrderLt at hw
    dsimp only at hw
    rw [← htk wq, ← htk wstar, ← hdp wq, ← hdp wstar, hq_eq] at hw
    have hdec : decide (List.ofFn q.1 = List.ofFn astar) = decide (q.1 = astar) :=
      decide_eq_decide.2 ⟨fun h => List.ofFn_injective h, congrArg List.ofFn⟩
    rwa [hdec] at hw
  obtain ⟨hmin1, hmin2⟩ := lexProduct_min_spec
    (ltA := fun x y : BitString (descBitLen N (4 * N)) =>
      histreeBitsLt C N (4 * N) (leafBit1 C N) (List.ofFn x) (List.ofFn y))
    (ltB := fun a x y : BitString (descBitLen N (4 * N)) =>
      histreeBitsLt C N (4 * N) (leafBit2 C N (decodeDesc N (4 * N) (List.ofFn a)).rootSeed)
        (List.ofFn x) (List.ofFn y))
    hmin_prod
  obtain ⟨hwf1, hD1_min⟩ := decodeDesc_min_histreeBitsLt hmin1
  obtain ⟨hwf2, hD2_min⟩ := decodeDesc_min_histreeBitsLt hmin2
  set D₁ := decodeDesc N (4 * N) (List.ofFn astar)
  set D₂ := decodeDesc N (4 * N) (List.ofFn bstar)
  unfold twoTreeExtract
  dsimp only
  rw [← htk wstar, ← hdp wstar]
  change (if D₁.isFailed then D₁.vL ++ D₁.vR
    else if D₂.isFailed then D₂.vL ++ D₂.vR
    else lexFirstNonImage C N D₂.rootSeed).length = 2 * N ∧ _
  have hinRange_eq (D : HistreeDesc) (hD : D.wellFormed N (4 * N) = true)
      (hf : D.isFailed = false) : D.rootSeed.length = N ∧ D = HistreeDesc.inRange D.rootSeed := by
    unfold HistreeDesc.wellFormed at hD
    simp only [hf, Bool.not_false, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      List.isEmpty_iff] at hD
    cases D
    dsimp only at hf hD
    obtain ⟨⟨⟨⟨hr, hup⟩, hls⟩, hvl⟩, hvr⟩ := hD
    exact ⟨hr, by simp [HistreeDesc.inRange, hf, hup, hls, hvl, hvr]⟩
  cases hf1 : D₁.isFailed
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hf2 : D₂.isFailed
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hr1, hD1_eq⟩ := hinRange_eq D₁ hwf1 hf1
      obtain ⟨hr2, hD2_eq⟩ := hinRange_eq D₂ hwf2 hf2
      have hev1 := histreeDescLt_min_inRange_eval (by omega : 1 ≤ 4 * N) (leafBit1_hist C N)
        hwf1 hD1_min hf1
      have hev2 := histreeDescLt_min_inRange_eval (by omega : 1 ≤ 4 * N)
        (leafBit2_hist C N D₁.rootSeed) hwf2 hD2_min hf2
      rw [hD1_eq] at hev1
      rw [hD2_eq] at hev2
      exact lexFirstNonImage_spec_of_leafBit hN hC hr1 hr2 hev1 hev2
    · simp only [↓reduceIte]
      exact histreeDescLt_min_failed_not_in_range hC (leafBit2_hist C N D₁.rootSeed)
        hwf2 hD2_min hf2
  · simp only [↓reduceIte]
    exact histreeDescLt_min_failed_not_in_range hC (leafBit1_hist C N) hwf1 hD1_min hf1

/-! ### 5. Polynomial-time computability of `twoTreeOrderLt` and `twoTreeExtract` -/

private theorem histreeDiffStep_iterate_found_false (C : List Bool → List Bool) (N : ℕ)
    (De Dl : HistreeDesc) (m : ℕ)
    (hf : ((histreeDiffStep C N De Dl)^[m] ⟨0, false, [], [], []⟩).found = false) :
    ((histreeDiffStep C N De Dl)^[m] ⟨0, false, [], [], []⟩).rp = [] ∧
    ((histreeDiffStep C N De Dl)^[m] ⟨0, false, [], [], []⟩).ae = [] ∧
    ((histreeDiffStep C N De Dl)^[m] ⟨0, false, [], [], []⟩).al = [] := by
  induction m with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply'] at hf ⊢
    unfold histreeDiffStep at hf ⊢
    dsimp only at hf ⊢
    split_ifs at hf ⊢ with h1 h2 h3
    · simp only [h1] at hf
      exact Bool.noConfusion hf
    · exact ih (Bool.eq_false_iff.2 h1)
    · exact ih (Bool.eq_false_iff.2 h1)

private theorem computableInPolyTime_histreeFindFirstDiff {γ π : Type} {encIn : γ ↪ List Bool}
    {encP : π ↪ List Bool} {par : γ → π} {N : γ → ℕ} {DeFn DlFn : γ → HistreeDesc}
    {C : π → List Bool → List Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hDe : ComputableInPolyTime DeFn encIn encHistreeDesc)
    (hDl : ComputableInPolyTime DlFn encIn encHistreeDesc)
    (hC : ComputableInPolyTime (fun p : π × List Bool => C p.1 p.2)
      (encProd encP encBits) encBits) :
    ComputableInPolyTime
      (fun a => histreeFindFirstDiff (C (par a)) (N a) (DeFn a) (DlFn a))
      encIn encHistreeDiffState := by
  let encDiffPar := encProd (encProd encP encUnary) (encProd encHistreeDesc encHistreeDesc)
  have hdiffStep : ComputableInPolyTime
      (fun p : ((π × ℕ) × (HistreeDesc × HistreeDesc)) × HistreeDiffState =>
        histreeDiffStep (C p.1.1.1) p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encProd encDiffPar encHistreeDiffState) encHistreeDiffState := by
    let encS := encProd encDiffPar encHistreeDiffState
    unfold histreeDiffStep
    have hev := computableInPolyTime_evalDesc (encIn := encS) (encP := encP) (C := C)
      (par := fun p : ((π × ℕ) × (HistreeDesc × HistreeDesc)) × HistreeDiffState => p.1.1.1)
      (N := fun p => p.1.1.2) (D := fun p => p.1.2.2)
      (node := fun p => p.1.2.1.uPath.take p.2.step ++ [false])
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hC
    exact ComputableInPolyTime.ite' (by fun_prop) (by fun_prop)
      (ComputableInPolyTime.ite' (by fun_prop)
        (ComputableInPolyTime.ite' (by fun_prop) (by fun_prop) (by fun_prop))
        (by fun_prop))
  have hdiffBound : PolyBounded (fun a => (encIn a).length)
      (fun a => 8 * (DeFn a).uPath.length + 4 * (N a) + 4 * (encHistreeDesc (DeFn a)).length +
        4 * (encHistreeDesc (DlFn a)).length + 32) := by
    have h1 := (by fun_prop : ComputableInPolyTime (fun a => (DeFn a).uPath.length)
      encIn encUnary).polyBounded
    exact (((((PolyBounded.const 8).mul h1).add ((PolyBounded.const 4).mul hN.polyBounded)).add
      ((PolyBounded.const 4).mul hDe.polyBounded_length)).add
      ((PolyBounded.const 4).mul hDl.polyBounded_length)).add (.const 32)
  have hdiffLoop : ComputableInPolyTime
      (fun a => (histreeDiffStep (C (par a)) (N a) (DeFn a) (DlFn a))^[(DeFn a).uPath.length]
        ⟨0, false, [], [], []⟩) encIn encHistreeDiffState := by
    refine ComputableInPolyTime.iterateWith (encPar := encDiffPar) (encState := encHistreeDiffState)
      (par := fun a => ((par a, N a), (DeFn a, DlFn a))) (count := fun a => (DeFn a).uPath.length)
      (init := fun _ => ⟨0, false, [], [], []⟩)
      (step := fun q st => histreeDiffStep (C q.1.1) q.1.2 q.2.1 q.2.2 st)
      ((hpar.prod hN).prod (hDe.prod hDl)) (by fun_prop) (by fun_prop) hdiffStep hdiffBound
      fun a i hi => ?_
    have hst_step := histreeDiffStep_iterate_step (C (par a)) (N a) (DeFn a) (DlFn a) i
      ⟨0, false, [], [], []⟩
    rcases histreeDiffStep_iterate_spec (C (par a)) (N a) (DeFn a) (DlFn a) i with
      ⟨hfd, _⟩ | ⟨_, k, _, _, hrp, hae, hal, _, _⟩
    · obtain ⟨hrp, hae, hal⟩ :=
        histreeDiffStep_iterate_found_false (C (par a)) (N a) (DeFn a) (DlFn a) i hfd
      simp only [encHistreeDiffState_apply, length_encProd, encUnary_apply, List.length_replicate,
        encBool_apply, List.length_singleton, encBits_apply, hrp, hae, hal, List.length_nil]
      rw [hst_step]
      dsimp only
      omega
    · have hrp_len : ((histreeDiffStep (C (par a)) (N a) (DeFn a) (DlFn a))^[i]
          ⟨0, false, [], [], []⟩).rp.length ≤ (DeFn a).uPath.length + 1 := by
        rw [hrp]
        simp
      have hae_len : ((histreeDiffStep (C (par a)) (N a) (DeFn a) (DlFn a))^[i]
          ⟨0, false, [], [], []⟩).ae.length ≤ (encHistreeDesc (DeFn a)).length := by
        rw [hae]
        have h1 : ((DeFn a).leftSeeds.getD (((DeFn a).uPath.take k).count true) []).length ≤
            (encList encBits (DeFn a).leftSeeds).length := by
          by_cases hidx : ((DeFn a).uPath.take k).count true < (DeFn a).leftSeeds.length
          · rw [List.getD_eq_getElem _ _ hidx]
            exact SizedListEncoding.length_elem_le (encA := encBits) (encL := encList encBits)
              (DeFn a).leftSeeds _ (List.getElem_mem hidx)
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hidx)]
            simp
        have h2 : (encList encBits (DeFn a).leftSeeds).length ≤
            (encHistreeDesc (DeFn a)).length := by
          simp only [encHistreeDesc_apply, length_encProd]
          omega
        omega
      have hal_len : ((histreeDiffStep (C (par a)) (N a) (DeFn a) (DlFn a))^[i]
          ⟨0, false, [], [], []⟩).al.length ≤ N a + (encHistreeDesc (DlFn a)).length := by
        rw [hal]
        cases hev : evalDesc (C (par a)) (N a) (DlFn a) _ with
        | none => simp
        | some v =>
          simp only [Option.getD_some]
          exact length_of_evalDesc_eq_some_le hev
      change (encHistreeDiffState
        ((histreeDiffStep (C (par a)) (N a) (DeFn a) (DlFn a))^[i] ⟨0, false, [], [], []⟩)).length
          ≤ _
      simp only [encHistreeDiffState_apply, length_encProd, encUnary_apply, List.length_replicate,
        encBool_apply, List.length_singleton, encBits_apply]
      rw [hst_step]
      dsimp only
      omega
  have hevRoot := computableInPolyTime_evalDesc hpar hN hDl (ComputableInPolyTime.const []) hC
  have hevL := computableInPolyTime_evalDesc hpar hN hDl
    (by fun_prop : ComputableInPolyTime (fun a => (DeFn a).uPath ++ [false]) encIn encBits) hC
  have hevR := computableInPolyTime_evalDesc hpar hN hDl
    (by fun_prop : ComputableInPolyTime (fun a => (DeFn a).uPath ++ [true]) encIn encBits) hC
  unfold histreeFindFirstDiff
  exact ComputableInPolyTime.ite' (by fun_prop)
    (ComputableInPolyTime.ite' (by fun_prop) (by fun_prop) (by fun_prop))
    (ComputableInPolyTime.ite' (by fun_prop) hdiffLoop
      (ComputableInPolyTime.ite' (by fun_prop) (by fun_prop)
        (ComputableInPolyTime.ite' (by fun_prop) (by fun_prop) (by fun_prop))))

private theorem computableInPolyTime_histreeDescentIterate {γ π : Type} {encIn : γ ↪ List Bool}
    {encP : π ↪ List Bool} {par : γ → π} {N d : γ → ℕ} {diffFn : γ → HistreeDiffState}
    {C : π → List Bool → List Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hdiff : ComputableInPolyTime diffFn encIn encHistreeDiffState)
    (hC : ComputableInPolyTime (fun p : π × List Bool => C p.1 p.2)
      (encProd encP encBits) encBits) :
    ComputableInPolyTime
      (fun a => (histreeDescentStep (C (par a)) (N a) (d a))^[d a]
        ⟨false, false, (diffFn a).rp, (diffFn a).ae, (diffFn a).al⟩)
      encIn encHistreeDescentState := by
  let encDescPar := encProd (encProd encP encUnary) encUnary
  have hdescStep : ComputableInPolyTime
      (fun p : ((π × ℕ) × ℕ) × HistreeDescentState =>
        histreeDescentStep (C p.1.1.1) p.1.1.2 p.1.2 p.2)
      (encProd encDescPar encHistreeDescentState) encHistreeDescentState := by
    let encS := encProd encDescPar encHistreeDescentState
    unfold histreeDescentStep
    have hclE := computableInPolyTime_clampOut (encIn := encS) (encP := encP) (C := C)
      (par := fun p : ((π × ℕ) × ℕ) × HistreeDescentState => p.1.1.1)
      (N := fun p => p.1.1.2) (v := fun p => p.2.ve)
      (by fun_prop) (by fun_prop) (by fun_prop) hC
    have hclL := computableInPolyTime_clampOut (encIn := encS) (encP := encP) (C := C)
      (par := fun p : ((π × ℕ) × ℕ) × HistreeDescentState => p.1.1.1)
      (N := fun p => p.1.1.2) (v := fun p => p.2.vl)
      (by fun_prop) (by fun_prop) (by fun_prop) hC
    exact ComputableInPolyTime.ite' (by fun_prop) (by fun_prop)
      (ComputableInPolyTime.ite' (by fun_prop) (by fun_prop)
        (ComputableInPolyTime.ite' (by fun_prop) (by fun_prop) (by fun_prop)))
  have hdescBound : PolyBounded (fun a => (encIn a).length)
      (fun a => 4 * (d a) + 4 * (N a) + 6 * (encHistreeDiffState (diffFn a)).length + 32) :=
    ((((PolyBounded.const 4).mul hd.polyBounded).add ((PolyBounded.const 4).mul hN.polyBounded)).add
      ((PolyBounded.const 6).mul hdiff.polyBounded_length)).add (.const 32)
  refine ComputableInPolyTime.iterateWith (encPar := encDescPar)
    (encState := encHistreeDescentState)
    (par := fun a => ((par a, N a), d a)) (count := d)
    (init := fun a => ⟨false, false, (diffFn a).rp, (diffFn a).ae, (diffFn a).al⟩)
    (step := fun q st => histreeDescentStep (C q.1.1) q.1.2 q.2 st)
    ((hpar.prod hN).prod hd) hd (by fun_prop) hdescStep hdescBound fun a i hi => ?_
  set diff := diffFn a
  have hlen_inv : ∀ m,
      let st := (histreeDescentStep (C (par a)) (N a) (d a))^[m]
        ⟨false, false, diff.rp, diff.ae, diff.al⟩
      st.cur.length ≤ diff.rp.length + m ∧
      st.ve.length ≤ max diff.ae.length (N a) ∧
      st.vl.length ≤ max diff.al.length (N a) := by
    intro m
    induction m with
    | zero => exact ⟨by simp, le_max_left _ _, le_max_left _ _⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      set st := (histreeDescentStep (C (par a)) (N a) (d a))^[m]
        ⟨false, false, diff.rp, diff.ae, diff.al⟩
      obtain ⟨h1, h2, h3⟩ := ih
      unfold histreeDescentStep
      dsimp only
      split_ifs
      · exact ⟨Nat.le_succ_of_le h1, h2, h3⟩
      · exact ⟨Nat.le_succ_of_le h1, h2, h3⟩
      · exact ⟨by simp only [List.length_append, List.length_singleton]; omega,
          by rw [List.length_take, length_clampOut]; omega,
          by rw [List.length_take, length_clampOut]; omega⟩
      · exact ⟨by simp only [List.length_append, List.length_singleton]; omega,
          by rw [List.length_drop, length_clampOut]; omega,
          by rw [List.length_drop, length_clampOut]; omega⟩
  obtain ⟨h1, h2, h3⟩ := hlen_inv i
  have hrp_e : diff.rp.length + diff.ae.length + diff.al.length ≤
      (encHistreeDiffState diff).length := by
    simp only [encHistreeDiffState_apply, length_encProd, encBits_apply]
    omega
  change (encHistreeDescentState ((histreeDescentStep (C (par a)) (N a) (d a))^[i]
    ⟨false, false, diff.rp, diff.ae, diff.al⟩)).length ≤ _
  simp only [encHistreeDescentState_apply, length_encProd, encBool_apply, List.length_singleton,
    encBits_apply]
  omega

private theorem computableInPolyTime_histreeBitsLt {γ π : Type} {encIn : γ ↪ List Bool}
    {encP : π ↪ List Bool} {par : γ → π} {N d : γ → ℕ} {w₁ w₂ : γ → List Bool}
    {C : π → List Bool → List Bool}
    {leafBit : π → List Bool → HistreeDesc → Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hw₁ : ComputableInPolyTime w₁ encIn encBits)
    (hw₂ : ComputableInPolyTime w₂ encIn encBits)
    (hC : ComputableInPolyTime (fun p : π × List Bool => C p.1 p.2)
      (encProd encP encBits) encBits)
    (hleaf : ComputableInPolyTime (fun p : π × (List Bool × HistreeDesc) =>
      leafBit p.1 p.2.1 p.2.2) (encProd encP (encProd encBits encHistreeDesc)) encBool) :
    ComputableInPolyTime
      (fun a => histreeBitsLt (C (par a)) (N a) (d a) (leafBit (par a)) (w₁ a) (w₂ a))
      encIn encBool := by
  have hD₁ : ComputableInPolyTime (fun a => decodeDesc (N a) (d a) (w₁ a)) encIn encHistreeDesc :=
    computableInPolyTime_decodeDesc hN hd hw₁
  have hD₂ : ComputableInPolyTime (fun a => decodeDesc (N a) (d a) (w₂ a)) encIn encHistreeDesc :=
    computableInPolyTime_decodeDesc hN hd hw₂
  have hwf₁ : ComputableInPolyTime (fun a => (decodeDesc (N a) (d a) (w₁ a)).wellFormed (N a) (d a))
      encIn encBool := by
    unfold HistreeDesc.wellFormed
    fun_prop
  have hwf₂ : ComputableInPolyTime (fun a => (decodeDesc (N a) (d a) (w₂ a)).wellFormed (N a) (d a))
      encIn encBool := by
    unfold HistreeDesc.wellFormed
    fun_prop
  have hsw : ComputableInPolyTime
      (fun a => descStopLt (decodeDesc (N a) (d a) (w₂ a)) (decodeDesc (N a) (d a) (w₁ a)))
      encIn encBool := by
    unfold descStopLt
    have hpo := computableInPolyTime_postOrderLt
      (by fun_prop : ComputableInPolyTime (fun a => (decodeDesc (N a) (d a) (w₂ a)).uPath) encIn
        encBits)
      (by fun_prop : ComputableInPolyTime (fun a => (decodeDesc (N a) (d a) (w₁ a)).uPath) encIn
        encBits)
    fun_prop
  let DeFn : γ → HistreeDesc := fun a =>
    if descStopLt (decodeDesc (N a) (d a) (w₂ a)) (decodeDesc (N a) (d a) (w₁ a)) then
      decodeDesc (N a) (d a) (w₂ a)
    else decodeDesc (N a) (d a) (w₁ a)
  let DlFn : γ → HistreeDesc := fun a =>
    if descStopLt (decodeDesc (N a) (d a) (w₂ a)) (decodeDesc (N a) (d a) (w₁ a)) then
      decodeDesc (N a) (d a) (w₁ a)
    else decodeDesc (N a) (d a) (w₂ a)
  have hDe : ComputableInPolyTime DeFn encIn encHistreeDesc :=
    ComputableInPolyTime.ite' hsw hD₂ hD₁
  have hDl : ComputableInPolyTime DlFn encIn encHistreeDesc :=
    ComputableInPolyTime.ite' hsw hD₁ hD₂
  let diffFn : γ → HistreeDiffState := fun a =>
    histreeFindFirstDiff (C (par a)) (N a) (DeFn a) (DlFn a)
  have hdiff : ComputableInPolyTime diffFn encIn encHistreeDiffState :=
    computableInPolyTime_histreeFindFirstDiff hpar hN hDe hDl hC
  let finalFn : γ → HistreeDescentState := fun a =>
    (histreeDescentStep (C (par a)) (N a) (d a))^[d a]
      ⟨false, false, (diffFn a).rp, (diffFn a).ae, (diffFn a).al⟩
  have hfinal : ComputableInPolyTime finalFn encIn encHistreeDescentState :=
    computableInPolyTime_histreeDescentIterate hpar hN hd hdiff hC
  have hdescLt : ComputableInPolyTime
      (fun a => histreeDescLt (C (par a)) (N a) (d a) (leafBit (par a))
        (decodeDesc (N a) (d a) (w₁ a)) (decodeDesc (N a) (d a) (w₂ a)))
      encIn encBool := by
    unfold histreeDescLt leafRankLt
    have hlb : ComputableInPolyTime (fun a => leafBit (par a) (finalFn a).cur (DeFn a))
        encIn encBool :=
      hleaf.comp (hpar.prod ((by fun_prop : ComputableInPolyTime
        (fun a => (finalFn a).cur) encIn encBits).prod hDe))
    have hhon : ComputableInPolyTime
        (fun a => (leafBit (par a) (finalFn a).cur (DeFn a) ::
          List.replicate (N a - 1) false).take (N a)) encIn encBits := by
      have hsingle : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits :=
        ComputableInPolyTime.of_eq fun _ => rfl
      have hrep : ComputableInPolyTime (fun a => List.replicate (N a - 1) false) encIn encBits := by
        fun_prop
      have hcons : ComputableInPolyTime
          (fun a => leafBit (par a) (finalFn a).cur (DeFn a) :: List.replicate (N a - 1) false)
          encIn encBits :=
        ComputableInPolyTime.of_enc_eq ((hsingle.comp hlb).bitsAppend hrep) fun _ => rfl
      exact hcons.bitsTakeWithInput hN
    have hpick : ComputableInPolyTime
        (fun a =>
          if !(diffFn a).found then false
          else if (finalFn a).done then (finalFn a).pickEarly
          else
            let honest := (leafBit (par a) (finalFn a).cur (DeFn a) ::
              List.replicate (N a - 1) false).take (N a)
            if (finalFn a).ve == honest then (finalFn a).vl != honest
            else if (finalFn a).vl == honest then false
            else BitString.wordLt (finalFn a).ve (finalFn a).vl)
        encIn encBool :=
      ComputableInPolyTime.ite' (by fun_prop) (ComputableInPolyTime.const false)
        (ComputableInPolyTime.ite' (by fun_prop) (by fun_prop)
          (ComputableInPolyTime.ite' (by fun_prop) (by fun_prop)
            (ComputableInPolyTime.ite' (by fun_prop) (ComputableInPolyTime.const false)
              (by fun_prop))))
    exact ComputableInPolyTime.ite' (by fun_prop) (ComputableInPolyTime.const false)
      (ComputableInPolyTime.ite' hsw (ComputableInPolyTime.bool_not.comp hpick) hpick)
  unfold histreeBitsLt
  exact ComputableInPolyTime.ite' (by fun_prop) (ComputableInPolyTime.const true)
    (ComputableInPolyTime.ite' (by fun_prop) (ComputableInPolyTime.const false)
      (ComputableInPolyTime.ite' (by fun_prop)
        (ComputableInPolyTime.ite' (by fun_prop) (by fun_prop) hdescLt)
        (by fun_prop)))

/-- **Polynomial-time computability of `twoTreeOrderLt`**, parametric in any polynomial-time
map `C : π → List Bool → List Bool`. -/
theorem computableInPolyTime_twoTreeOrderLt {γ π : Type} {encIn : γ ↪ List Bool}
    {encP : π ↪ List Bool} {par : γ → π} {N : γ → ℕ} {w₁ w₂ : γ → List Bool}
    {C : π → List Bool → List Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hw₁ : ComputableInPolyTime w₁ encIn encBits)
    (hw₂ : ComputableInPolyTime w₂ encIn encBits)
    (hC : ComputableInPolyTime (fun p : π × List Bool => C p.1 p.2)
      (encProd encP encBits) encBits) :
    ComputableInPolyTime (fun a => twoTreeOrderLt (C (par a)) (N a) (w₁ a) (w₂ a))
      encIn encBool := by
  have hL : ComputableInPolyTime (fun a => descBitLen (N a) (4 * N a)) encIn encUnary := by
    unfold descBitLen; fun_prop
  have ha₁ : ComputableInPolyTime (fun a => (w₁ a).take (descBitLen (N a) (4 * N a))) encIn encBits
    :=
    by fun_prop
  have ha₂ : ComputableInPolyTime (fun a => (w₂ a).take (descBitLen (N a) (4 * N a))) encIn encBits
    :=
    by fun_prop
  have hb₁ : ComputableInPolyTime (fun a => (w₁ a).drop (descBitLen (N a) (4 * N a))) encIn encBits
    :=
    by fun_prop
  have hb₂ : ComputableInPolyTime (fun a => (w₂ a).drop (descBitLen (N a) (4 * N a))) encIn encBits
    :=
    by fun_prop
  have hC1 : ComputableInPolyTime (fun p : (π × ℕ) × List Bool => C p.1.1 p.2)
      (encProd (encProd encP encUnary) encBits) encBits :=
    hC.comp ((by fun_prop : ComputableInPolyTime (fun p : (π × ℕ) × List Bool => p.1.1)
      (encProd (encProd encP encUnary) encBits) encP).prod (by fun_prop))
  have hleaf1 : ComputableInPolyTime
      (fun p : (π × ℕ) × (List Bool × HistreeDesc) => leafBit1 (C p.1.1) p.1.2 p.2.1 p.2.2)
      (encProd (encProd encP encUnary) (encProd encBits encHistreeDesc)) encBool :=
    computableInPolyTime_leafBit1
      (encIn := encProd (encProd encP encUnary) (encProd encBits encHistreeDesc))
      (encP := encP) (C := C)
      (par := fun p : (π × ℕ) × (List Bool × HistreeDesc) => p.1.1)
      (N := fun p => p.1.2) (j := fun p => p.2.1) (De := fun p => p.2.2)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hC
  have h1 := computableInPolyTime_histreeBitsLt (encIn := encIn) (encP := encProd encP encUnary)
    (C := fun q => C q.1) (leafBit := fun q => leafBit1 (C q.1) q.2)
    (hpar.prod hN) hN (by fun_prop : ComputableInPolyTime (fun a => 4 * N a) encIn encUnary)
    ha₁ ha₂ hC1 hleaf1
  have hC2 : ComputableInPolyTime (fun p : ((π × ℕ) × List Bool) × List Bool => C p.1.1.1 p.2)
      (encProd (encProd (encProd encP encUnary) encBits) encBits) encBits :=
    hC.comp ((by fun_prop : ComputableInPolyTime
      (fun p : ((π × ℕ) × List Bool) × List Bool => p.1.1.1)
      (encProd (encProd (encProd encP encUnary) encBits) encBits) encP).prod (by fun_prop))
  have hleaf2 : ComputableInPolyTime
      (fun p : ((π × ℕ) × List Bool) × (List Bool × HistreeDesc) =>
        leafBit2 (C p.1.1.1) p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encProd (encProd (encProd encP encUnary) encBits) (encProd encBits encHistreeDesc)) encBool
        :=
    computableInPolyTime_leafBit2
      (encIn := encProd (encProd (encProd encP encUnary) encBits) (encProd encBits encHistreeDesc))
      (encP := encP) (C := C)
      (par := fun p : ((π × ℕ) × List Bool) × (List Bool × HistreeDesc) => p.1.1.1)
      (N := fun p => p.1.1.2) (r₁ := fun p => p.1.2) (j := fun p => p.2.1) (De := fun p => p.2.2)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hC
  have hr₁ : ComputableInPolyTime
      (fun a => (decodeDesc (N a) (4 * N a) ((w₁ a).take (descBitLen (N a) (4 * N a)))).rootSeed)
      encIn encBits := by
    have hd1 := computableInPolyTime_decodeDesc hN (by fun_prop : ComputableInPolyTime
      (fun a => 4 * N a) encIn encUnary) ha₁
    fun_prop
  have h2 := computableInPolyTime_histreeBitsLt (encIn := encIn)
    (encP := encProd (encProd encP encUnary) encBits)
    (C := fun q => C q.1.1) (leafBit := fun q => leafBit2 (C q.1.1) q.1.2 q.2)
    ((hpar.prod hN).prod hr₁) hN
    (by fun_prop : ComputableInPolyTime (fun a => 4 * N a) encIn encUnary) hb₁ hb₂ hC2 hleaf2
  unfold twoTreeOrderLt
  exact h1.bool_or' ((ha₁.decide_eq' ha₂).bool_and' h2)

/-- **Polynomial-time computability of `twoTreeExtract`**, parametric in any polynomial-time
map `C : π → List Bool → List Bool`. -/
theorem computableInPolyTime_twoTreeExtract {γ π : Type} {encIn : γ ↪ List Bool}
    {encP : π ↪ List Bool} {par : γ → π} {N : γ → ℕ} {w : γ → List Bool}
    {C : π → List Bool → List Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits)
    (hC : ComputableInPolyTime (fun p : π × List Bool => C p.1 p.2)
      (encProd encP encBits) encBits) :
    ComputableInPolyTime (fun a => twoTreeExtract (C (par a)) (N a) (w a)) encIn encBits := by
  have hL : ComputableInPolyTime (fun a => descBitLen (N a) (4 * N a)) encIn encUnary := by
    unfold descBitLen; fun_prop
  have hD₁ : ComputableInPolyTime
      (fun a => decodeDesc (N a) (4 * N a) ((w a).take (descBitLen (N a) (4 * N a))))
      encIn encHistreeDesc :=
    computableInPolyTime_decodeDesc hN (by fun_prop) (by fun_prop)
  have hD₂ : ComputableInPolyTime
      (fun a => decodeDesc (N a) (4 * N a) ((w a).drop (descBitLen (N a) (4 * N a))))
      encIn encHistreeDesc :=
    computableInPolyTime_decodeDesc hN (by fun_prop) (by fun_prop)
  have hlex := computableInPolyTime_lexFirstNonImage hpar hN
    (by fun_prop : ComputableInPolyTime
      (fun a => (decodeDesc (N a) (4 * N a) ((w a).drop (descBitLen (N a) (4 * N a)))).rootSeed)
      encIn encBits) hC
  unfold twoTreeExtract
  exact ComputableInPolyTime.ite' (by fun_prop) (by fun_prop)
    (ComputableInPolyTime.ite' (by fun_prop) (by fun_prop) hlex)

end Cslib.Complexity
