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

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Tactic.PolyTime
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
  induction S using Finset.cons_induction with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | @cons a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨a, Finset.mem_singleton_self a, fun y hy =>
        Finset.mem_singleton.1 hy ▸ hirr a⟩
    · obtain ⟨m, hm, hmin⟩ := ih hs
      by_cases ham : lt a m = true
      · refine ⟨a, Finset.mem_cons_self a s, fun y hy => ?_⟩
        rcases Finset.mem_cons.1 hy with rfl | hy'
        · exact hirr y
        · exact Bool.eq_false_iff.2 fun hya =>
            Bool.noConfusion ((htrans y a m hya ham).symm.trans (hmin y hy'))
      · refine ⟨m, Finset.mem_cons_of_mem hm, fun y hy => ?_⟩
        rcases Finset.mem_cons.1 hy with rfl | hy'
        · exact Bool.eq_false_iff.2 ham
        · exact hmin y hy'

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
  have hne_bv : BitString.binaryValue (List.ofFn x) ≠ BitString.binaryValue (List.ofFn y) :=
    fun heq => hne (List.ofFn_injective
      (BitString.binaryValue_injective_of_length_eq (by simp) heq))
  exact (Nat.lt_or_gt_of_ne hne_bv).imp (hiff x y).2 (hiff y x).2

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
      obtain ⟨t, ht⟩ := Function.ne_iff.1 (hinj.ne hne)
      exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ t, ht⟩⟩
    obtain ⟨t, htS, htmin⟩ :=
      exists_minimal_of_irrefl_trans hT.irrefl (fun _ _ _ => hT.trans) S hSne
    refine ⟨t, (Finset.mem_filter.1 htS).2, fun t' ht' => by_contra fun hdiff => ?_⟩
    exact Bool.noConfusion
      ((htmin t' (Finset.mem_filter.2 ⟨Finset.mem_univ t', hdiff⟩)).symm.trans ht')
  refine ⟨hirr, fun x y z hxy hyz => ?_, fun x y hne => ?_⟩
  · have hnexy : x ≠ y := fun heq => Bool.noConfusion ((heq ▸ hxy).symm.trans (hirr y))
    have hneyz : y ≠ z := fun heq => Bool.noConfusion ((heq ▸ hyz).symm.trans (hirr z))
    obtain ⟨t₁, hd₁, hp₁⟩ := exists_firstDiff x y hnexy
    obtain ⟨t₂, hd₂, hp₂⟩ := exists_firstDiff y z hneyz
    rw [hspec x y t₁ hd₁ hp₁] at hxy
    rw [hspec y z t₂ hd₂ hp₂] at hyz
    by_cases heq : t₁ = t₂
    · subst heq
      rw [← hloc_hist t₁ (trace x) (trace y) (trace y t₁) (trace z t₁) hp₁] at hyz
      have hxz_loc := (hloc_ord t₁ (trace x)).trans hxy hyz
      rw [hspec x z t₁ ((hloc_ord t₁ (trace x)).ne_of_lt hxz_loc)
        fun t' ht' => (hp₁ t' ht').trans (hp₂ t' ht')]
      exact hxz_loc
    · rcases hT.total heq with h12 | h21
      · have hyz_eq : trace y t₁ = trace z t₁ := hp₂ t₁ h12
        rw [hspec x z t₁ (hyz_eq ▸ hd₁)
          (fun t' ht' => (hp₁ t' ht').trans (hp₂ t' (hT.trans ht' h12))), ← hyz_eq]
        exact hxy
      · have hxy_eq : trace x t₂ = trace y t₂ := hp₁ t₂ h21
        rw [hspec x z t₂ (hxy_eq.symm ▸ hd₂)
          (fun t' ht' => (hp₁ t' (hT.trans ht' h21)).trans (hp₂ t' ht')), hxy_eq,
          hloc_hist t₂ (trace x) (trace y) (trace y t₂) (trace z t₂)
            fun t' ht' => hp₁ t' (hT.trans ht' h21)]
        exact hyz
  · obtain ⟨t, hd, hp⟩ := exists_firstDiff x y hne
    rw [hspec x y t hd hp, hspec y x t hd.symm fun t' ht' => (hp t' ht').symm,
      hloc_hist t (trace y) (trace x) (trace y t) (trace x t) fun t' ht' => (hp t' ht').symm]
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
  let honest := (tb :: List.replicate (N - 1) false).take N
  have hbool : IsStrictLinearOrder (fun a b : Bool => !a && b) :=
    ⟨fun a => by cases a <;> rfl,
     fun a b c => by cases a <;> cases b <;> cases c <;> decide,
     fun a b => by cases a <;> cases b <;> decide⟩
  have hpb := isStrictLinearOrder_pullback hbool (isStrictLinearOrder_wordLt N)
    (fun x : BitString N => List.ofFn x != honest)
  suffices heq : (fun x y : BitString N => leafRankLt N tb (List.ofFn x) (List.ofFn y)) =
      (fun x y : BitString N =>
        (!(List.ofFn x != honest) && (List.ofFn y != honest)) ||
          (decide ((List.ofFn x != honest) = (List.ofFn y != honest)) &&
            BitString.wordLt (List.ofFn x) (List.ofFn y))) by
    rw [heq]
    exact hpb
  funext x y
  unfold leafRankLt
  dsimp only
  by_cases hx : List.ofFn x = honest <;> by_cases hy : List.ofFn y = honest
  · have hxy : x = y := List.ofFn_injective (hx.trans hy.symm)
    rw [hxy, (isStrictLinearOrder_wordLt N).irrefl]
    simp [honest, hy]
  · simp [honest, hx, bne_iff_ne.2 hy]
  · simp [honest, beq_eq_false_iff_ne.2 hx, bne_iff_ne.2 hx, hy]
  · simp [honest, beq_eq_false_iff_ne.2 hx, beq_eq_false_iff_ne.2 hy, bne_iff_ne.2 hx,
      bne_iff_ne.2 hy]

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
  have hV : IsStrictLinearOrder (fun v₁ v₂ : BitString N =>
      if u.length == d then leafRankLt N tb (List.ofFn v₁) (List.ofFn v₂)
      else BitString.wordLt (List.ofFn v₁) (List.ofFn v₂)) := by
    split_ifs
    · exact isStrictLinearOrder_leafRankLt N tb
    · exact isStrictLinearOrder_wordLt N
  refine ⟨fun a => ?_, fun a b c hab hbc => ?_, fun a b hne => ?_⟩
  · cases a with
    | label v => exact hV.irrefl v
    | fail | after => rfl
  · cases a <;> cases b <;> cases c <;> simp only [actionLocalLt] at hab hbc ⊢
    · exact hV.trans hab hbc
    all_goals first | exact Bool.noConfusion hab | exact Bool.noConfusion hbc
  · cases a <;> cases b
    · exact hV.total fun h => hne (congrArg HistreeNodeAction.label h)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hne
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact absurd rfl hne

private theorem actionLocalLt_of_length_ne {N d : ℕ} {u : List Bool} (hlen : u.length ≠ d)
    (b₁ b₂ : Bool) (a₁ a₂ : HistreeNodeAction N) :
    actionLocalLt N d u b₁ a₁ a₂ = actionLocalLt N d u b₂ a₁ a₂ := by
  cases a₁ <;> cases a₂ <;>
    simp only [actionLocalLt, beq_eq_false_iff_ne.2 hlen, Bool.false_eq_true, ↓reduceIte]

/-- Tree nodes of depth at most `d`, finite via `Σ k : Fin (d + 1), BitString k.1`. -/
private abbrev TreeNode (d : ℕ) := Σ k : Fin (d + 1), BitString k.val

private def treeNodeToList {d : ℕ} (t : TreeNode d) : List Bool := List.ofFn t.2

private theorem length_treeNodeToList_le {d : ℕ} (t : TreeNode d) :
    (treeNodeToList t).length ≤ d := by
  simp only [treeNodeToList, List.length_ofFn]
  exact Nat.lt_succ_iff.1 t.1.isLt

private def listToTreeNode {d : ℕ} (u : List Bool) (hu : u.length ≤ d) : TreeNode d :=
  ⟨⟨u.length, Nat.lt_succ_of_le hu⟩, fun i => u[i.val]⟩

private theorem treeNodeToList_listToTreeNode {d : ℕ} (u : List Bool) (hu : u.length ≤ d) :
    treeNodeToList (listToTreeNode u hu) = u := by
  apply List.ext_getElem (by simp [treeNodeToList, listToTreeNode])
  intro i _ _
  simp [treeNodeToList, listToTreeNode]

private theorem isStrictLinearOrder_postOrderLt_treeNode (d : ℕ) :
    IsStrictLinearOrder (fun t₁ t₂ : TreeNode d =>
      postOrderLt (treeNodeToList t₁) (treeNodeToList t₂)) := by
  refine ⟨fun _ => postOrderLt_irrefl _, fun _ _ _ h1 h2 => postOrderLt_trans h1 h2,
    fun t₁ t₂ hne => ?_⟩
  rcases postOrderLt_trichotomy (treeNodeToList t₁) (treeNodeToList t₂) with h | h | h
  · exfalso
    apply hne
    rcases t₁ with ⟨k₁, v₁⟩
    rcases t₂ with ⟨k₂, v₂⟩
    have hk : k₁ = k₂ := Fin.ext (by simpa [treeNodeToList] using congrArg List.length h)
    subst hk
    exact Sigma.ext rfl (heq_of_eq (List.ofFn_injective h))
  · exact Or.inl h
  · exact Or.inr h

private theorem ofList_eq_iff_of_length {N : ℕ} {u v : List Bool}
    (hu : u.length = N) (hv : v.length = N) :
    BitString.ofList N u = BitString.ofList N v ↔ u = v :=
  ⟨fun h => by rw [← BitString.ofFn_ofList hu, ← BitString.ofFn_ofList hv, h], fun h => by rw [h]⟩

private theorem evalDesc_eq_iff_action_eq {C : List Bool → List Bool} {N d : ℕ}
    {D₁ D₂ : HistreeDesc} (hD₁ : D₁.wellFormed N d = true) (hD₂ : D₂.wellFormed N d = true)
    {u : List Bool} (h1 : (evalDesc C N D₁ u).isSome = true)
    (h2 : (evalDesc C N D₂ u).isSome = true) :
    evalDesc C N D₁ u = evalDesc C N D₂ u ↔
      histreeAction C N D₁ u = histreeAction C N D₂ u := by
  obtain ⟨v₁, hv₁⟩ := Option.isSome_iff_exists.1 h1
  obtain ⟨v₂, hv₂⟩ := Option.isSome_iff_exists.1 h2
  simp only [histreeAction, hv₁, hv₂, Option.some.injEq, HistreeNodeAction.label.injEq,
    ofList_eq_iff_of_length (length_of_evalDesc_eq_some hD₁ hv₁)
      (length_of_evalDesc_eq_some hD₂ hv₂)]

private theorem histreeAction_eq_fail_iff {C : List Bool → List Bool} {N : ℕ}
    {D : HistreeDesc} {u : List Bool} :
    histreeAction C N D u = .fail ↔ D.isFailed = true ∧ D.uPath = u := by
  constructor
  · intro h
    unfold histreeAction at h
    cases he : evalDesc C N D u with
    | some _ =>
      rw [he] at h
      cases h
    | none =>
      rw [he] at h
      split_ifs at h with hc
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using hc
  · rintro ⟨hf, rfl⟩
    have hnone : evalDesc C N D D.uPath = none :=
      Option.not_isSome_iff_eq_none.1 fun hs => by
        rw [isSome_evalDesc_iff] at hs
        simp [hf, postOrderLt_irrefl] at hs
    simp [histreeAction, hnone, hf]

private theorem evalDesc_eq_of_histreeAction_eq {C : List Bool → List Bool} {N d : ℕ}
    {D₁ D₂ : HistreeDesc} (hD₁ : D₁.wellFormed N d = true) (hD₂ : D₂.wellFormed N d = true)
    {u : List Bool} (h : histreeAction C N D₁ u = histreeAction C N D₂ u) :
    evalDesc C N D₁ u = evalDesc C N D₂ u := by
  cases he1 : evalDesc C N D₁ u <;> cases he2 : evalDesc C N D₂ u
  · rfl
  · simp only [histreeAction, he1, he2] at h
    split_ifs at h
  · simp only [histreeAction, he1, he2] at h
    split_ifs at h
  · simp only [histreeAction, he1, he2, HistreeNodeAction.label.injEq] at h
    exact congrArg some ((ofList_eq_iff_of_length (length_of_evalDesc_eq_some hD₁ he1)
      (length_of_evalDesc_eq_some hD₂ he2)).1 h)

/-- `histreeAction` is injective on well-formed `HistreeDesc`s of height `d`. -/
private theorem histreeAction_injective {C : List Bool → List Bool} {N d : ℕ}
    {D₁ D₂ : HistreeDesc} (hD₁ : D₁.wellFormed N d = true) (hD₂ : D₂.wellFormed N d = true)
    (heq : ∀ u : List Bool, u.length ≤ d →
      histreeAction C N D₁ u = histreeAction C N D₂ u) :
    D₁ = D₂ := by
  have hev (u : List Bool) (hu : u.length ≤ d) : evalDesc C N D₁ u = evalDesc C N D₂ u :=
    evalDesc_eq_of_histreeAction_eq hD₁ hD₂ (heq u hu)
  have hfail_imp (A B : HistreeDesc) (hA : A.wellFormed N d = true) (hAf : A.isFailed = true)
      (hAB : ∀ u : List Bool, u.length ≤ d → histreeAction C N A u = histreeAction C N B u) :
      B.isFailed = true ∧ B.uPath = A.uPath := by
    unfold HistreeDesc.wellFormed at hA
    simp only [hAf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq] at hA
    exact histreeAction_eq_fail_iff.1 ((hAB A.uPath hA.1.1.1.1.2.le).symm.trans
      (histreeAction_eq_fail_iff.2 ⟨hAf, rfl⟩))
  have hwf₁ := hD₁
  have hwf₂ := hD₂
  unfold HistreeDesc.wellFormed at hwf₁ hwf₂
  cases hf₁ : D₁.isFailed <;> cases hf₂ : D₂.isFailed
  · simp only [hf₁, hf₂, Bool.not_false, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      List.isEmpty_iff] at hwf₁ hwf₂
    have hroot := hev [] (Nat.zero_le d)
    simp only [evalDesc_of_isFailed_false hf₁, evalDesc_of_isFailed_false hf₂,
      ggmEval_nil, Option.some.injEq] at hroot
    cases D₁
    cases D₂
    simp only [HistreeDesc.mk.injEq] at hroot hf₁ hf₂ hwf₁ hwf₂ ⊢
    exact ⟨hf₁.trans hf₂.symm, hroot, hwf₁.1.1.1.2.trans hwf₂.1.1.1.2.symm,
      hwf₁.1.1.2.trans hwf₂.1.1.2.symm, hwf₁.1.2.trans hwf₂.1.2.symm, hwf₁.2.trans hwf₂.2.symm⟩
  · exact Bool.noConfusion
      ((hfail_imp D₂ D₁ hD₂ hf₂ fun u hu => (heq u hu).symm).1.symm.trans hf₁)
  · exact Bool.noConfusion ((hfail_imp D₁ D₂ hD₁ hf₁ heq).1.symm.trans hf₂)
  · simp only [hf₁, hf₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq, List.isEmpty_iff] at hwf₁ hwf₂
    have hu_eq : D₁.uPath = D₂.uPath := (hfail_imp D₁ D₂ hD₁ hf₁ heq).2.symm
    have hchild (b : Bool) : (if b then D₁.vR else D₁.vL) = (if b then D₂.vR else D₂.vL) := by
      have h := hev (D₁.uPath ++ [b]) (by simp; omega)
      rwa [evalDesc_failed_child hf₁ b, hu_eq, evalDesc_failed_child hf₂ b,
        Option.some.injEq] at h
    have hvL_eq : D₁.vL = D₂.vL := hchild false
    have hvR_eq : D₁.vR = D₂.vR := hchild true
    have hls_eq : D₁.leftSeeds = D₂.leftSeeds := by
      apply List.ext_getElem (by rw [hwf₁.1.1.1.2, hwf₂.1.1.1.2, hu_eq])
      intro idx hi₁ hi₂
      obtain ⟨k, hk, hgk, hck⟩ := exists_index_count_true_eq D₁.uPath idx (hwf₁.1.1.1.2 ▸ hi₁)
      have h := hev (D₁.uPath.take k ++ [false]) (by simp [Nat.min_eq_left hk.le]; omega)
      rw [evalDesc_failed_leftSibling hf₁ hk hgk, hu_eq,
        evalDesc_failed_leftSibling hf₂ (hu_eq ▸ hk) (hu_eq ▸ hgk), ← hu_eq, hck,
        Option.some.injEq, List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂] at h
      exact h
    cases D₁
    cases D₂
    simp only [HistreeDesc.mk.injEq] at hf₁ hf₂ hwf₁ hwf₂ hu_eq hls_eq hvL_eq hvR_eq ⊢
    exact ⟨hf₁.trans hf₂.symm, hwf₁.1.1.1.1.1.trans hwf₂.1.1.1.1.1.symm, hu_eq, hls_eq, hvL_eq,
      hvR_eq⟩

/-! ### 3. Polynomial-time `histreeDescLt` and `histreeBitsLt` -/

/-- Polynomial-time strict linear order comparator on well-formed `HistreeDesc`s, parameterized by
a local leaf bit oracle `leafBit : List Bool → HistreeDesc → Bool` (evaluated via `evalDesc`). -/
def histreeDescLt (C : List Bool → List Bool) (N d : ℕ)
    (leafBit : List Bool → HistreeDesc → Bool) (D₁ D₂ : HistreeDesc) : Bool :=
  if !D₁.wellFormed N d || !D₂.wellFormed N d || D₁ == D₂ then false
  else
    let swapped := descStopLt D₂ D₁
    let De := if swapped then D₂ else D₁
    let Dl := if swapped then D₁ else D₂
    let diff := findFirstDiff C N De Dl
    let pickEarly : Bool :=
      if !diff.found then false
      else
        let final := (descentStep C N d)^[d] ⟨false, false, diff.rp, diff.ae, diff.al⟩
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

/-- On leaves of equal length `d`, `postOrderLt j' j = true` iff
`BitString.binaryValue j' < BitString.binaryValue j`. -/
theorem postOrderLt_iff_binaryValue_lt {j' j : List Bool} (hlen : j'.length = j.length) :
    postOrderLt j' j = true ↔ BitString.binaryValue j' < BitString.binaryValue j := by
  rw [← wordLt_iff_binaryValue_lt hlen]
  unfold postOrderLt BitString.wordLt
  simp [hlen]

/-- Key alignment theorem: if `leafBit` depends only on strictly earlier leaves in `evalDesc`,
then `histreeDescLt` on well-formed `HistreeDesc`s agrees with `actionLocalLt` at the
post-order-first disagreeing node `u`. -/
private theorem histreeDescLt_eq_actionLocalLt {C : List Bool → List Bool} {N d : ℕ}
    {leafBit : List Bool → HistreeDesc → Bool}
    (hleaf_hist : ∀ (j : List Bool) (D₁ D₂ : HistreeDesc),
      j.length = d →
      (∀ j' : List Bool, j'.length = d → BitString.binaryValue j' < BitString.binaryValue j →
        evalDesc C N D₁ j' = evalDesc C N D₂ j') →
      leafBit j D₁ = leafBit j D₂)
    {D₁ D₂ : HistreeDesc} (hD₁ : D₁.wellFormed N d = true) (hD₂ : D₂.wellFormed N d = true)
    {u : List Bool} (hu : u.length ≤ d)
    (hdiff : histreeAction C N D₁ u ≠ histreeAction C N D₂ u)
    (hprev : ∀ v : List Bool, v.length ≤ d → postOrderLt v u = true →
      histreeAction C N D₁ v = histreeAction C N D₂ v) :
    histreeDescLt C N d leafBit D₁ D₂ =
      actionLocalLt N d u (leafBit u D₁) (histreeAction C N D₁ u) (histreeAction C N D₂ u) := by
  have hne : D₁ ≠ D₂ := fun heq => hdiff (by rw [heq])
  wlog hle : descStopLt D₂ D₁ = false generalizing D₁ D₂
  · have hsw : descStopLt D₂ D₁ = true := Bool.eq_true_of_not_eq_false hle
    have hle' : descStopLt D₁ D₂ = false := by
      unfold descStopLt at hsw ⊢
      cases h1 : D₁.isFailed <;> cases h2 : D₂.isFailed
      · rfl
      · rfl
      · simp only [h2, Bool.false_and] at hsw
        exact Bool.noConfusion hsw
      · simp only [h1, h2, Bool.not_true, Bool.false_or, Bool.true_and] at hsw ⊢
        exact postOrderLt_asymm hsw
    have hswap : histreeDescLt C N d leafBit D₁ D₂ = !histreeDescLt C N d leafBit D₂ D₁ := by
      unfold histreeDescLt
      simp only [hD₁, hD₂, Bool.not_true, Bool.false_or, beq_eq_false_iff_ne.2 hne,
        beq_eq_false_iff_ne.2 hne.symm, hsw, hle', Bool.false_eq_true, ↓reduceIte]
    have hrec := this hD₂ hD₁ hdiff.symm (fun v hv hlt => (hprev v hv hlt).symm) hne.symm hle'
    rw [hswap, hrec,
      (isStrictLinearOrder_actionLocalLt N d u (leafBit u D₂)).not_lt_eq_lt_swap hdiff.symm]
    by_cases hlen : u.length = d
    · congr 1
      exact hleaf_hist u D₂ D₁ hlen fun j' hj' hbv =>
        evalDesc_eq_of_histreeAction_eq hD₂ hD₁
          (hprev j' (hj' ▸ le_rfl)
            ((postOrderLt_iff_binaryValue_lt (hj'.trans hlen.symm)).2 hbv)).symm
    · exact actionLocalLt_of_length_ne hlen _ _ _ _
  unfold histreeDescLt
  simp only [hD₁, hD₂, Bool.not_true, Bool.false_or, beq_eq_false_iff_ne.2 hne, hle,
    Bool.false_eq_true, ↓reduceIte]
  have huniq_first (u0 : List Bool) (hu0 : u0.length ≤ d)
      (hd0 : histreeAction C N D₁ u0 ≠ histreeAction C N D₂ u0)
      (hp0 : ∀ v : List Bool, v.length ≤ d → postOrderLt v u0 = true →
        histreeAction C N D₁ v = histreeAction C N D₂ v) : u0 = u := by
    rcases postOrderLt_trichotomy u0 u with heq | hlt | hgt
    · exact heq
    · exact absurd (hprev u0 hu0 hlt) hd0
    · exact absurd (hp0 u hu hgt) hdiff
  set diff := findFirstDiff C N D₁ D₂
  cases hfound : diff.found
  · obtain ⟨hfe, hu_lt_d, hagree_all_some, vl, hvl⟩ :=
      findFirstDiff_not_found_spec hD₁ hD₂ hne hle hfound
    have hfail_e : histreeAction C N D₁ D₁.uPath = .fail :=
      histreeAction_eq_fail_iff.2 ⟨hfe, rfl⟩
    have hlbl_l : histreeAction C N D₂ D₁.uPath = .label (BitString.ofList N vl) := by
      simp [histreeAction, hvl]
    have hu_eq : D₁.uPath = u :=
      huniq_first D₁.uPath hu_lt_d.le (by simp [hfail_e, hlbl_l]) fun v _ hlt =>
        let hs : (evalDesc C N D₁ v).isSome = true := (isSome_evalDesc_iff v).2 (Or.inr hlt)
        let heq := hagree_all_some v hs
        (evalDesc_eq_iff_action_eq hD₁ hD₂ hs (heq ▸ hs)).1 heq
    simp [← hu_eq, hfail_e, hlbl_l, actionLocalLt]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hrp_len, he_rp, hl_rp, hne_rp, hbefore_rp⟩ :=
      findFirstDiff_found_spec hD₁ hle hfound
    obtain ⟨hlen_f, he_f, hl_f, hne_f, hbefore_f, hdone_f, hnd_f⟩ :=
      descentStep_final_spec hrp_len he_rp hl_rp hne_rp hbefore_rp
    set final := (descentStep C N d)^[d] ⟨false, false, diff.rp, diff.ae, diff.al⟩
    have hcur_eq : final.cur = u :=
      huniq_first final.cur hlen_f
        (fun hact => hne_f (Option.some.inj
          (he_f.symm.trans ((evalDesc_eq_of_histreeAction_eq hD₁ hD₂ hact).trans hl_f))))
        (fun v hv hlt =>
          let ⟨hs_e, heq⟩ := hbefore_f v hv hlt
          (evalDesc_eq_iff_action_eq hD₁ hD₂ hs_e
            (isSome_evalDesc_of_descStopLt_false hle hs_e)).1 heq)
    have hve_len : final.ve.length = N := length_of_evalDesc_eq_some hD₁ he_f
    have hvl_len : final.vl.length = N := length_of_evalDesc_eq_some hD₂ hl_f
    have ha1 : histreeAction C N D₁ u = .label (BitString.ofList N final.ve) := by
      simp [← hcur_eq, histreeAction, he_f]
    have ha2 : histreeAction C N D₂ u = .label (BitString.ofList N final.vl) := by
      simp [← hcur_eq, histreeAction, hl_f]
    cases hdone_val : final.done
    · have hlen_t : u.length = d := hcur_eq ▸ hnd_f hdone_val
      simp only [ha1, ha2, actionLocalLt, hcur_eq, hlen_t, beq_self_eq_true, ↓reduceIte,
        Bool.false_eq_true, BitString.ofFn_ofList hve_len, BitString.ofFn_ofList hvl_len]
    · obtain ⟨hlt_d, _, hpick⟩ := hdone_f hdone_val
      have hlen_t : u.length ≠ d := by
        rw [← hcur_eq]
        omega
      simp only [ha1, ha2, actionLocalLt, hpick, beq_eq_false_iff_ne.2 hlen_t, Bool.false_eq_true,
        ↓reduceIte, BitString.ofFn_ofList hve_len, BitString.ofFn_ofList hvl_len]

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
    Subtype.ext (histreeAction_injective D₁.property D₂.property fun u hu => by
      simpa [trace, treeNodeToList_listToTreeNode] using congrFun h (listToTreeNode u hu))
  have hleaf_trace (D₁ D₂ : {D : HistreeDesc // D.wellFormed N d = true}) (t : TreeNode d)
      (ht : (treeNodeToList t).length = d)
      (h : ∀ t' : TreeNode d, postOrderLt (treeNodeToList t') (treeNodeToList t) = true →
        trace D₁ t' = trace D₂ t') :
      leafBit (treeNodeToList t) D₁.val = leafBit (treeNodeToList t) D₂.val :=
    hleaf_hist _ D₁.val D₂.val ht fun j' hj' hbv => by
      have hpo := (postOrderLt_iff_binaryValue_lt (hj'.trans ht.symm)).2 hbv
      have hact := h (listToTreeNode j' (hj' ▸ le_rfl)) (by rwa [treeNodeToList_listToTreeNode])
      dsimp only [trace] at hact
      rw [treeNodeToList_listToTreeNode] at hact
      exact evalDesc_eq_of_histreeAction_eq D₁.property D₂.property hact
  let bitOfHist : TreeNode d → (TreeNode d → HistreeNodeAction N) → Bool := fun t h =>
    if hex : ∃ D : {D : HistreeDesc // D.wellFormed N d = true},
        ∀ t' : TreeNode d, postOrderLt (treeNodeToList t') (treeNodeToList t) = true →
          trace D t' = h t' then
      leafBit (treeNodeToList t) (Classical.choose hex).val
    else false
  let localLt : TreeNode d → (TreeNode d → HistreeNodeAction N) →
      HistreeNodeAction N → HistreeNodeAction N → Bool :=
    fun t h a₁ a₂ => actionLocalLt N d (treeNodeToList t) (bitOfHist t h) a₁ a₂
  refine isStrictLinearOrder_firstDiff (isStrictLinearOrder_postOrderLt_treeNode d) trace hinj
    localLt (fun t h => isStrictLinearOrder_actionLocalLt N d (treeNodeToList t) (bitOfHist t h))
    (fun t h₁ h₂ a₁ a₂ hhist => ?_) (fun D => by simp [histreeDescLt]) (fun D₁ D₂ t hd hp => ?_)
  · by_cases hlen : (treeNodeToList t).length = d
    · dsimp only [localLt, bitOfHist]
      have hex_iff : (∃ D : {D : HistreeDesc // D.wellFormed N d = true},
          ∀ t' : TreeNode d, postOrderLt (treeNodeToList t') (treeNodeToList t) = true →
            trace D t' = h₁ t') ↔
        (∃ D : {D : HistreeDesc // D.wellFormed N d = true},
          ∀ t' : TreeNode d, postOrderLt (treeNodeToList t') (treeNodeToList t) = true →
            trace D t' = h₂ t') :=
        exists_congr fun _ => forall₂_congr fun t' ht' => by rw [hhist t' ht']
      by_cases h1 : ∃ D : {D : HistreeDesc // D.wellFormed N d = true},
          ∀ t' : TreeNode d, postOrderLt (treeNodeToList t') (treeNodeToList t) = true →
            trace D t' = h₁ t'
      · have h2 := hex_iff.1 h1
        rw [dite_eq_left h1, dite_eq_left h2]
        congr 1
        exact hleaf_trace _ _ t hlen fun t' ht' =>
          ((Classical.choose_spec h1 t' ht').trans (hhist t' ht')).trans
            (Classical.choose_spec h2 t' ht').symm
      · rw [dite_eq_right h1, dite_eq_right (mt hex_iff.2 h1)]
    · exact actionLocalLt_of_length_ne hlen _ _ a₁ a₂
  · rw [histreeDescLt_eq_actionLocalLt hleaf_hist D₁.property D₂.property
      (length_treeNodeToList_le t) hd fun v hv hlt => by
        simpa [trace, treeNodeToList_listToTreeNode] using
          hp (listToTreeNode v hv) (by rwa [treeNodeToList_listToTreeNode])]
    dsimp only [localLt, trace]
    by_cases hlen : (treeNodeToList t).length = d
    · have hex : ∃ D' : {D : HistreeDesc // D.wellFormed N d = true},
          ∀ t' : TreeNode d, postOrderLt (treeNodeToList t') (treeNodeToList t) = true →
            trace D' t' = trace D₁ t' := ⟨D₁, fun _ _ => rfl⟩
      rw [show bitOfHist t (trace D₁) = leafBit (treeNodeToList t) D₁.val from by
        dsimp only [bitOfHist]
        rw [dite_eq_left hex]
        exact hleaf_trace _ D₁ t hlen (Classical.choose_spec hex)]
    · exact actionLocalLt_of_length_ne hlen _ _ _ _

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
    · cases x <;> cases y
      · exact absurd rfl hne
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact hordD.total fun h => hne (congrArg some h)
  have hpb :=
    isStrictLinearOrder_pullback hordOpt (isStrictLinearOrder_wordLt (descBitLen N d)) proj
  suffices heq : (fun w₁ w₂ : BitString (descBitLen N d) =>
      histreeBitsLt C N d leafBit (List.ofFn w₁) (List.ofFn w₂)) =
      (fun w₁ w₂ : BitString (descBitLen N d) =>
        ltOpt (proj w₁) (proj w₂) ||
          (decide (proj w₁ = proj w₂) && BitString.wordLt (List.ofFn w₁) (List.ofFn w₂))) by
    rw [heq]
    exact hpb
  funext w₁ w₂
  unfold histreeBitsLt
  dsimp only [proj]
  by_cases h1 : (decodeDesc N d (List.ofFn w₁)).wellFormed N d = true <;>
    by_cases h2 : (decodeDesc N d (List.ofFn w₂)).wellFormed N d = true
  · simp only [h1, h2, Bool.not_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
      ↓reduceIte, dite_eq_left, ltOpt, Option.some.injEq, Subtype.mk.injEq]
    by_cases heqD : decodeDesc N d (List.ofFn w₁) = decodeDesc N d (List.ofFn w₂)
    · simp [heqD, hordD.irrefl ⟨decodeDesc N d (List.ofFn w₂), h2⟩]
    · simp [beq_eq_false_iff_ne.2 heqD, decide_eq_false heqD]
  · simp [h1, Bool.eq_false_iff.2 h2, ltOpt]
  · simp [Bool.eq_false_iff.2 h1, h2, ltOpt]
  · simp [Bool.eq_false_iff.2 h1, Bool.eq_false_iff.2 h2, ltOpt]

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
  have hex_dec (D : HistreeDesc) (hD : D.wellFormed N d = true) :
      ∃ w : BitString (descBitLen N d), decodeDesc N d (List.ofFn w) = D :=
    ⟨BitString.ofList (descBitLen N d) (encodeDesc N d D), by
      rw [BitString.ofFn_ofList (length_encodeDesc hD)]
      simpa only [List.append_nil] using decodeDesc_encodeDesc_append hD []⟩
  have hwf_star : Dstar.wellFormed N d = true := by
    by_contra hbad
    have hwf0 : (HistreeDesc.inRange (List.replicate N false)).wellFormed N d = true := by
      simp [HistreeDesc.wellFormed, HistreeDesc.inRange]
    obtain ⟨w0, hdec0⟩ := hex_dec _ hwf0
    have h := hmin w0
    simp [histreeBitsLt, hdec0, hwf0, show decodeDesc N d (List.ofFn wstar) = Dstar from rfl,
      Bool.eq_false_iff.2 hbad] at h
  refine ⟨hwf_star, fun D' hD' => ?_⟩
  by_cases heq : D' = Dstar
  · simp [heq, histreeDescLt]
  · obtain ⟨w', hdec'⟩ := hex_dec D' hD'
    have h := hmin w'
    unfold histreeBitsLt at h
    dsimp only at h
    rw [hdec', hD', show decodeDesc N d (List.ofFn wstar) = Dstar from rfl, hwf_star] at h
    simpa [beq_eq_false_iff_ne.2 heq] using h

private theorem not_actionLocalLt_of_min {C : List Bool → List Bool} {N d : ℕ}
    {leafBit : List Bool → HistreeDesc → Bool}
    (hleaf_hist : ∀ (j : List Bool) (D₁ D₂ : HistreeDesc),
      j.length = d →
      (∀ j' : List Bool, j'.length = d → BitString.binaryValue j' < BitString.binaryValue j →
        evalDesc C N D₁ j' = evalDesc C N D₂ j') →
      leafBit j D₁ = leafBit j D₂)
    {Dstar D' : HistreeDesc} (hDstar : Dstar.wellFormed N d = true)
    (hD' : D'.wellFormed N d = true)
    (hmin : histreeDescLt C N d leafBit D' Dstar = false)
    {u0 : List Bool} (hu0 : u0.length ≤ d)
    (hagree : ∀ u : List Bool, u.length ≤ d → postOrderLt u u0 = true →
      (evalDesc C N Dstar u).isSome = true ∧ evalDesc C N D' u = evalDesc C N Dstar u)
    (hbetter : actionLocalLt N d u0 (leafBit u0 D')
      (histreeAction C N D' u0) (histreeAction C N Dstar u0) = true) : False := by
  have hdiff : histreeAction C N D' u0 ≠ histreeAction C N Dstar u0 :=
    (isStrictLinearOrder_actionLocalLt N d u0 (leafBit u0 D')).ne_of_lt hbetter
  have hlt := histreeDescLt_eq_actionLocalLt hleaf_hist hD' hDstar hu0 hdiff fun u hu hlt =>
    let ⟨hs, heq⟩ := hagree u hu hlt
    (evalDesc_eq_iff_action_eq hD' hDstar (heq ▸ hs) hs).1 heq
  exact Bool.noConfusion (hmin.symm.trans (hlt.trans hbetter))

/-- Along any path `p` whose left siblings lie in the domain of a well-formed description `Dstar`,
collect those left-sibling evaluations into a `leftSeeds` list of `N`-bit strings. -/
private theorem exists_leftSeeds_of_isSome {C : List Bool → List Bool} {N d : ℕ}
    {Dstar : HistreeDesc} (hDstar : Dstar.wellFormed N d = true) {p : List Bool}
    (hleft : ∀ k < p.length, p.getD k false = true →
      (evalDesc C N Dstar (p.take k ++ [false])).isSome = true) :
    ∃ ls : List (List Bool),
      ls.length = p.count true ∧
      ls.all (fun s => decide (s.length = N)) = true ∧
      ∀ k < p.length, p.getD k false = true →
        evalDesc C N Dstar (p.take k ++ [false]) = some (ls.getD ((p.take k).count true) []) := by
  induction p using List.reverseRecOn with
  | nil => exact ⟨[], rfl, rfl, fun _ hk => nomatch hk⟩
  | append_singleton q c ih =>
    have hq_left (k : ℕ) (hk : k < q.length) (hg : q.getD k false = true) :
        (evalDesc C N Dstar (q.take k ++ [false])).isSome = true := by
      have hk' : k < (q ++ [c]).length := by
        simp only [List.length_append, List.length_singleton]
        omega
      simpa [List.take_append_of_le_length hk.le] using
        hleft k hk' (by rwa [List.getD_append _ _ _ _ hk])
    obtain ⟨ls, hlen, hall, hget⟩ := ih hq_left
    cases c
    · refine ⟨ls, by simp [hlen, List.count_append], hall, fun k hk hg => ?_⟩
      have hkq : k < q.length := by
        simp only [List.length_append, List.length_singleton] at hk
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
        · exact h
        · simp at hg
      rw [List.take_append_of_le_length hkq.le]
      exact hget k hkq (by rwa [List.getD_append _ _ _ _ hkq] at hg)
    · have hq_end : (evalDesc C N Dstar (q ++ [false])).isSome = true := by
        simpa [List.take_left] using hleft q.length (by simp) (by simp)
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hq_end
      refine ⟨ls ++ [v], by simp [hlen, List.count_append],
        by simp [hall, length_of_evalDesc_eq_some hDstar hv], fun k hk hg => ?_⟩
      simp only [List.length_append, List.length_singleton] at hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hkq | rfl
      · have hgq : q.getD k false = true := by rwa [List.getD_append _ _ _ _ hkq] at hg
        have hlt_cnt : (q.take k).count true < ls.length := by
          have hget_k : q[k] = true := by
            simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkq,
              Option.getD_some] using hgq
          rw [hlen]
          conv_rhs => rw [← List.take_append_drop k q, List.drop_eq_getElem_cons hkq, hget_k]
          simp [List.count_append]
        rw [List.take_append_of_le_length hkq.le, List.getD_append _ _ _ _ hlt_cnt]
        exact hget k hkq hgq
      · simp [hlen, hv]

/-- Construct a well-formed failed description at `p` overriding child `p ++ [b]` to `val` while
matching `Dstar` on every node strictly post-order before `p ++ [b]` outside the proper subtree of
`p ++ [b]`. -/
private theorem exists_failed_override {C : List Bool → List Bool} {N d : ℕ}
    {Dstar : HistreeDesc} {p val : List Bool} {ls : List (List Bool)} (b : Bool)
    (hDstar : Dstar.wellFormed N d = true) (hp_lt : p.length < d) (hval : val.length = N)
    (hls_len : ls.length = p.count true)
    (hls_all : ls.all (fun s => decide (s.length = N)) = true)
    (hls_eq : ∀ k < p.length, p.getD k false = true →
      evalDesc C N Dstar (p.take k ++ [false]) = some (ls.getD ((p.take k).count true) []))
    (hvL_dom : b = true → (evalDesc C N Dstar (p ++ [false])).isSome = true) :
    ∃ D' : HistreeDesc,
      D'.wellFormed N d = true ∧
      evalDesc C N D' (p ++ [b]) = some val ∧
      ∀ u : List Bool, postOrderLt u (p ++ [b]) = true →
        (∀ c : Bool, ¬((p ++ [b] ++ [c]) <+: u)) →
        evalDesc C N D' u = evalDesc C N Dstar u := by
  let vL' := if b then (evalDesc C N Dstar (p ++ [false])).getD [] else val
  let vR' := if b then val else List.replicate N false
  have hvL_eq (hb : b = true) : evalDesc C N Dstar (p ++ [false]) = some vL' := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hvL_dom hb)
    simp [vL', hb, hv]
  let D' := HistreeDesc.failed p ls vL' vR'
  have hD' : D'.wellFormed N d = true := by
    unfold HistreeDesc.wellFormed
    cases hb : b
    · simp [D', HistreeDesc.failed, vL', vR', hb, hp_lt, hls_len, hls_all, hval]
    · simp [D', HistreeDesc.failed, vR', hb, hp_lt, hls_len, hls_all, hval,
        length_of_evalDesc_eq_some hDstar (hvL_eq hb)]
  have hD'_pb : evalDesc C N D' (p ++ [b]) = some val := by
    have hch := evalDesc_failed_child (C := C) (N := N) (D := D') rfl b
    cases b <;> simpa [D', HistreeDesc.failed, vL', vR'] using hch
  refine ⟨D', hD', hD'_pb, fun u hlt hnc => ?_⟩
  have hpb_lt_p : postOrderLt (p ++ [b]) p = true := by
    have h := congrArg Option.isSome hD'_pb
    simpa [D', HistreeDesc.failed, isSome_evalDesc_iff] using h
  have hs' : (evalDesc C N D' u).isSome = true :=
    (isSome_evalDesc_iff u).2 (Or.inr (postOrderLt_trans hlt hpb_lt_p))
  have hnot_self (π : List Bool) (h : postOrderLt (p ++ [b] ++ π) (p ++ [b]) = true)
      (hnc' : ∀ c : Bool, ¬((p ++ [b] ++ [c]) <+: p ++ [b] ++ π)) : False := by
    cases π with
    | nil => exact Bool.noConfusion ((postOrderLt_irrefl _).symm.trans (by simpa using h))
    | cons c rest => exact hnc' c ⟨rest, by simp [List.append_assoc]⟩
  rcases evalDesc_isSome_root_prefix hs' with ⟨hbad, _⟩ | ⟨_, hroot⟩
  · exact Bool.noConfusion hbad
  · dsimp only [D', HistreeDesc.failed] at hroot
    rcases hroot with ⟨k, hk, hgk, ⟨π, rfl⟩⟩ | ⟨π, rfl⟩ | ⟨π, rfl⟩
    · have he1 : evalDesc C N D' (p.take k ++ [false]) =
          some (ls.getD ((p.take k).count true) []) :=
        evalDesc_failed_leftSibling (C := C) (N := N) (D := D') rfl hk hgk
      rw [evalDesc_append he1 π, evalDesc_append (hls_eq k hk hgk) π]
    · cases b
      · exact (hnot_self π hlt hnc).elim
      · have he1 : evalDesc C N D' (p ++ [false]) = some vL' := by
          simpa [D', HistreeDesc.failed] using
            evalDesc_failed_child (C := C) (N := N) (D := D') rfl false
        rw [evalDesc_append he1 π, evalDesc_append (hvL_eq rfl) π]
    · cases b
      · have hgt : postOrderLt (p ++ [false]) (p ++ [true] ++ π) = true := by
          have h := congrArg Option.isSome (evalDesc_failed_leftSibling (C := C) (N := N)
            (D := HistreeDesc.failed (p ++ [true] ++ π) [] [] []) rfl (k := p.length)
            (by simp [HistreeDesc.failed]) (by simp [HistreeDesc.failed, List.append_assoc]))
          simpa [HistreeDesc.failed, isSome_evalDesc_iff, List.append_assoc, List.take_left] using h
        exact Bool.noConfusion ((postOrderLt_asymm hgt).symm.trans hlt)
      · exact (hnot_self π hlt hnc).elim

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
  have hv_len : (Dstar.vL ++ Dstar.vR).length = 2 * N := by
    simp only [List.length_append, hvL_len, hvR_len]
    omega
  refine ⟨hv_len, fun s hs hCs => ?_⟩
  have hgStep (c : Bool) : ggmStep C N s c = if c then Dstar.vR else Dstar.vL := by
    unfold ggmStep
    rw [clampOut_eq (hC s hs), hCs]
    cases c <;> simp [List.take_left' hvL_len, List.drop_left' hvL_len]
  have hchild_agree (D' : HistreeDesc) (hD'_u : evalDesc C N D' Dstar.uPath = some s)
      (c : Bool) (π : List Bool) :
      evalDesc C N D' ((Dstar.uPath ++ [c]) ++ π) =
        evalDesc C N Dstar ((Dstar.uPath ++ [c]) ++ π) := by
    have h1 : evalDesc C N D' (Dstar.uPath ++ [c]) = some (if c then Dstar.vR else Dstar.vL) := by
      rw [evalDesc_append hD'_u [c]]
      simp [ggmEval, hgStep c]
    rw [evalDesc_append h1 π, evalDesc_append (evalDesc_failed_child hfail c) π]
  have hfail_act : histreeAction C N Dstar Dstar.uPath = .fail :=
    histreeAction_eq_fail_iff.2 ⟨hfail, rfl⟩
  obtain ⟨D', hD', hD'_u, hagree_nc⟩ :
      ∃ D' : HistreeDesc, D'.wellFormed N d = true ∧ evalDesc C N D' Dstar.uPath = some s ∧
        ∀ u : List Bool, postOrderLt u Dstar.uPath = true →
          (∀ c : Bool, ¬((Dstar.uPath ++ [c]) <+: u)) →
          evalDesc C N D' u = evalDesc C N Dstar u := by
    cases hu : Dstar.uPath using List.reverseRecOn with
    | nil =>
      refine ⟨HistreeDesc.inRange s, by simp [HistreeDesc.wellFormed, HistreeDesc.inRange, hs],
        by rw [evalDesc_of_isFailed_false rfl, ggmEval_nil]; rfl, fun u hlt hnc => ?_⟩
      cases u with
      | nil => exact Bool.noConfusion ((postOrderLt_irrefl []).symm.trans hlt)
      | cons c rest => exact absurd ⟨rest, rfl⟩ (hnc c)
    | append_singleton p b =>
      have hp_lt : p.length < d := by
        rw [hu] at hu_lt
        simp only [List.length_append, List.length_singleton] at hu_lt
        omega
      obtain ⟨ls, hls_len, hls_all, hls_eq⟩ := exists_leftSeeds_of_isSome (C := C) (p := p) hDstar
        fun k hk hgk => by
          have hk_u : k < Dstar.uPath.length := by
            simp only [hu, List.length_append, List.length_singleton]
            omega
          have h := evalDesc_failed_leftSibling (C := C) (N := N) hfail hk_u
            (by rwa [hu, List.getD_append _ _ _ _ hk])
          simpa [hu, List.take_append_of_le_length hk.le] using congrArg Option.isSome h
      exact exists_failed_override (C := C) (Dstar := Dstar) b hDstar hp_lt hs hls_len hls_all
        hls_eq fun hb => by
          subst hb
          have h := evalDesc_failed_leftSibling (C := C) (N := N) hfail (k := p.length)
            (by simp [hu]) (by simp [hu])
          simpa [hu, List.take_left] using congrArg Option.isSome h
  have hbet : actionLocalLt N d Dstar.uPath (leafBit Dstar.uPath D')
      (histreeAction C N D' Dstar.uPath) (histreeAction C N Dstar Dstar.uPath) = true := by
    rw [hfail_act]
    simp [histreeAction, hD'_u, actionLocalLt]
  refine not_actionLocalLt_of_min hleaf_hist hDstar hD' (hmin D' hD') hu_lt.le
    (fun u _ hlt => ?_) hbet
  refine ⟨(isSome_evalDesc_iff u).2 (Or.inr hlt), ?_⟩
  by_cases hch : ∃ c : Bool, (Dstar.uPath ++ [c]) <+: u
  · obtain ⟨c, π, rfl⟩ := hch
    exact hchild_agree D' hD'_u c π
  · exact hagree_nc u hlt fun c hc => hch ⟨c, hc⟩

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
    have hp_lt : p.length < d := by
      rw [hj_rev] at hj
      simp only [List.length_append, List.length_singleton] at hj
      omega
    obtain ⟨ls, hls_len, hls_all, hls_eq⟩ := exists_leftSeeds_of_isSome (C := C) hDstar
      fun _ _ _ => (isSome_evalDesc_iff _).2 (Or.inl hnf)
    let honest := (leafBit j Dstar :: List.replicate (N - 1) false).take N
    have hhon_len : honest.length = N := by
      simp only [honest, List.length_take, List.length_cons, List.length_replicate]
      omega
    obtain ⟨D', hD', hD'_j, hagree_nc⟩ := exists_failed_override (C := C) (Dstar := Dstar) b
      hDstar hp_lt hhon_len hls_len hls_all hls_eq
      fun _ => (isSome_evalDesc_iff _).2 (Or.inl hnf)
    rw [← hj_rev] at hD'_j hagree_nc
    have hagree (u : List Bool) (hu : u.length ≤ d) (hlt : postOrderLt u j = true) :
        evalDesc C N D' u = evalDesc C N Dstar u :=
      hagree_nc u hlt fun c ⟨π, hπ⟩ => by
        have hlen := congrArg List.length hπ
        simp only [List.length_append, List.length_singleton, hj] at hlen
        omega
    have hbit_eq : leafBit j D' = leafBit j Dstar :=
      hleaf_hist j D' Dstar hj fun j' hj' hbv =>
        hagree j' hj'.le ((postOrderLt_iff_binaryValue_lt (hj'.trans hj.symm)).2 hbv)
    refine not_actionLocalLt_of_min hleaf_hist hDstar hD' (hmin D' hD') hj.le
      (fun u hu hlt => ⟨(isSome_evalDesc_iff u).2 (Or.inl hnf), hagree u hu hlt⟩) ?_
    simp [histreeAction, hD'_j, evalDesc_of_isFailed_false hnf, hbit_eq, actionLocalLt, hj,
      BitString.ofFn_ofList hhon_len, BitString.ofFn_ofList (length_ggmEval hr_len j),
      leafRankLt, honest, bne_iff_ne.2 hne]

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
  cases hv : validLeaf1 N j
  · simp only [Bool.not_false, ↓reduceIte]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set y := j.take (2 * N)
    set u := (j.drop (2 * N)).take N
    set p := j.drop (3 * N)
    set r := u.count true
    by_cases hr0 : r = 0
    · simp only [hr0, beq_self_eq_true, ↓reduceIte]
    · simp only [beq_eq_false_iff_ne.2 hr0, Bool.false_eq_true, ↓reduceIte]
      have hy_len : y.length = 2 * N := by
        simp only [y, List.length_take, hj]
        omega
      have hu_len : u.length = N := by
        simp only [u, List.length_take, List.length_drop, hj]
        omega
      have hp_len : p.length = N := by
        simp only [p, List.length_drop, hj]
        omega
      have hr_le : r ≤ N := hu_len ▸ List.count_le_length
      have hv' := hv
      unfold validLeaf1 at hv'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv'
      have hu_eq : u = List.replicate (N - r) false ++ List.replicate r true := hv'.1.2
      have hj_split : j = y ++ u ++ p := by
        rw [List.append_assoc, show p = (j.drop (2 * N)).drop N by
          rw [List.drop_drop, show 2 * N + N = 3 * N by omega],
          List.take_append_drop, List.take_append_drop]
      have hchild (b : Bool) :
          let jb := y ++ (List.replicate (N - (r - 1)) false ++ List.replicate (r - 1) true) ++
            p.take (N - r) ++ [b] ++ List.replicate (r - 1) false
          jb.length = 4 * N ∧ BitString.binaryValue jb < BitString.binaryValue j := by
        refine ⟨by
          simp only [List.length_append, List.length_replicate, List.length_take,
            List.length_singleton, hy_len, hp_len]
          omega, ?_⟩
        rw [hj_split, hu_eq]
        simpa only [List.append_assoc] using
          binaryValue_unary_step_lt (K := N) (r := r) (head := y)
            (tail₁ := p.take (N - r) ++ [b] ++ List.replicate (r - 1) false) (tail₂ := p)
            (by omega) hr_le (by
              simp only [List.length_append, List.length_take, List.length_singleton,
                List.length_replicate, hp_len]
              omega)
      rw [hprev _ (hchild false).1 (hchild false).2, hprev _ (hchild true).1 (hchild true).2]

private theorem leafBit2_hist (C : List Bool → List Bool) (N : ℕ) (r₁ : List Bool) :
    ∀ (j : List Bool) (D₁ D₂ : HistreeDesc),
      j.length = 4 * N →
      (∀ j' : List Bool, j'.length = 4 * N → BitString.binaryValue j' < BitString.binaryValue j →
        evalDesc C N D₁ j' = evalDesc C N D₂ j') →
      leafBit2 C N r₁ j D₁ = leafBit2 C N r₁ j D₂ := by
  intro j D₁ D₂ hj hprev
  unfold leafBit2
  cases hv : validLeaf2 N j
  · simp only [Bool.not_false, ↓reduceIte]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set u := j.take (2 * N)
    set q := j.drop (2 * N)
    set r := u.count true
    by_cases hr0 : r = 0
    · simp only [hr0, beq_self_eq_true, ↓reduceIte]
    · simp only [beq_eq_false_iff_ne.2 hr0, Bool.false_eq_true, ↓reduceIte]
      have hu_len : u.length = 2 * N := by
        simp only [u, List.length_take, hj]
        omega
      have hq_len : q.length = 2 * N := by
        simp only [q, List.length_drop, hj]
        omega
      have hr_le : r ≤ 2 * N := hu_len ▸ List.count_le_length
      have hv' := hv
      unfold validLeaf2 at hv'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv'
      have hu_eq : u = List.replicate (2 * N - r) false ++ List.replicate r true := hv'.1.2
      have hj_split : j = u ++ q := (List.take_append_drop (2 * N) j).symm
      have hchild (b : Bool) :
          let jb := (List.replicate (2 * N - (r - 1)) false ++ List.replicate (r - 1) true) ++
            q.take (2 * N - r) ++ [b] ++ List.replicate (r - 1) false
          jb.length = 4 * N ∧ BitString.binaryValue jb < BitString.binaryValue j := by
        refine ⟨by
          simp only [List.length_append, List.length_replicate, List.length_take,
            List.length_singleton, hq_len]
          omega, ?_⟩
        rw [hj_split, hu_eq]
        simpa only [List.nil_append, List.append_assoc] using
          binaryValue_unary_step_lt (K := 2 * N) (r := r) (head := [])
            (tail₁ := q.take (2 * N - r) ++ [b] ++ List.replicate (r - 1) false) (tail₂ := q)
            (by omega) hr_le (by
              simp only [List.length_append, List.length_take, List.length_singleton,
                List.length_replicate, hq_len]
              omega)
      rw [hprev _ (hchild false).1 (hchild false).2, hprev _ (hchild true).1 (hchild true).2]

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
      rw [List.length_drop, List.length_ofFn, avoidWitnessLen]
      omega
    dsimp only
    rw [BitString.ofFn_ofList hlen1, BitString.ofFn_ofList hlen2, List.take_append_drop,
      BitString.ofList_ofFn]
  right_inv p := by
    have hlen : (List.ofFn p.1 ++ List.ofFn p.2).length = avoidWitnessLen N := by
      simp [avoidWitnessLen]
      omega
    dsimp only
    rw [BitString.ofFn_ofList hlen, List.take_left' List.length_ofFn,
      List.drop_left' List.length_ofFn, BitString.ofList_ofFn, BitString.ofList_ofFn]

private theorem ofFn_splitAvoidWitness {N : ℕ} (w : BitString (avoidWitnessLen N)) :
    List.ofFn (splitAvoidWitness N w).1 = (List.ofFn w).take (descBitLen N (4 * N)) ∧
    List.ofFn (splitAvoidWitness N w).2 = (List.ofFn w).drop (descBitLen N (4 * N)) := by
  have hL : descBitLen N (4 * N) ≤ avoidWitnessLen N := by
    unfold avoidWitnessLen
    omega
  exact ⟨BitString.ofFn_ofList (by simp [Nat.min_eq_left hL]),
    BitString.ofFn_ofList (by rw [List.length_drop, List.length_ofFn, avoidWitnessLen]; omega)⟩

private theorem twoTreeOrderLt_eq_split (C : List Bool → List Bool) {N : ℕ}
    (w₁ w₂ : BitString (avoidWitnessLen N)) :
    twoTreeOrderLt C N (List.ofFn w₁) (List.ofFn w₂) =
      (histreeBitsLt C N (4 * N) (leafBit1 C N) (List.ofFn (splitAvoidWitness N w₁).1)
          (List.ofFn (splitAvoidWitness N w₂).1) ||
        (decide ((splitAvoidWitness N w₁).1 = (splitAvoidWitness N w₂).1) &&
          histreeBitsLt C N (4 * N)
            (leafBit2 C N (decodeDesc N (4 * N) (List.ofFn (splitAvoidWitness N w₁).1)).rootSeed)
            (List.ofFn (splitAvoidWitness N w₁).2) (List.ofFn (splitAvoidWitness N w₂).2))) := by
  have h1 := ofFn_splitAvoidWitness w₁
  have h2 := ofFn_splitAvoidWitness w₂
  have hdec : decide ((splitAvoidWitness N w₁).1 = (splitAvoidWitness N w₂).1) =
      decide ((List.ofFn w₁).take (descBitLen N (4 * N)) =
        (List.ofFn w₂).take (descBitLen N (4 * N))) := by
    rw [← h1.1, ← h2.1]
    exact decide_eq_decide.2 ⟨congrArg List.ofFn, fun h => List.ofFn_injective h⟩
  unfold twoTreeOrderLt
  dsimp only
  rw [h1.1, h2.1, h1.2, h2.2, hdec]

/-- **`twoTreeOrderLt` is a strict linear order** on `BitString (avoidWitnessLen N)` for every
map `C` and width `N`. -/
theorem isStrictLinearOrder_twoTreeOrderLt (C : List Bool → List Bool) (N : ℕ) :
    IsStrictLinearOrder (fun w₁ w₂ : BitString (avoidWitnessLen N) =>
      twoTreeOrderLt C N (List.ofFn w₁) (List.ofFn w₂)) := by
  have hprod := isStrictLinearOrder_lexProduct
    (isStrictLinearOrder_histreeBitsLt (leafBit1_hist C N))
    fun a : BitString (descBitLen N (4 * N)) =>
      isStrictLinearOrder_histreeBitsLt
        (leafBit2_hist C N (decodeDesc N (4 * N) (List.ofFn a)).rootSeed)
  refine ⟨fun w => ?_, fun w₁ w₂ w₃ h12 h23 => ?_, fun w₁ w₂ hne => ?_⟩
  · dsimp only
    rw [twoTreeOrderLt_eq_split]
    exact hprod.irrefl _
  · dsimp only at h12 h23 ⊢
    rw [twoTreeOrderLt_eq_split] at h12 h23 ⊢
    exact hprod.trans h12 h23
  · dsimp only
    rw [twoTreeOrderLt_eq_split, twoTreeOrderLt_eq_split]
    exact hprod.total fun h => hne ((splitAvoidWitness N).injective h)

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
  set astar := (splitAvoidWitness N wstar).1
  set bstar := (splitAvoidWitness N wstar).2
  obtain ⟨hmin1, hmin2⟩ := lexProduct_min_spec
    (ltA := fun x y : BitString (descBitLen N (4 * N)) =>
      histreeBitsLt C N (4 * N) (leafBit1 C N) (List.ofFn x) (List.ofFn y))
    (ltB := fun a x y : BitString (descBitLen N (4 * N)) =>
      histreeBitsLt C N (4 * N) (leafBit2 C N (decodeDesc N (4 * N) (List.ofFn a)).rootSeed)
        (List.ofFn x) (List.ofFn y))
    fun q => by
      simpa only [twoTreeOrderLt_eq_split, (splitAvoidWitness N).apply_symm_apply] using
        hmin ((splitAvoidWitness N).symm q)
  obtain ⟨hwf1, hD1_min⟩ := decodeDesc_min_histreeBitsLt hmin1
  obtain ⟨hwf2, hD2_min⟩ := decodeDesc_min_histreeBitsLt hmin2
  set D₁ := decodeDesc N (4 * N) (List.ofFn astar)
  set D₂ := decodeDesc N (4 * N) (List.ofFn bstar)
  unfold twoTreeExtract
  dsimp only
  rw [← (ofFn_splitAvoidWitness wstar).1, ← (ofFn_splitAvoidWitness wstar).2]
  change (if D₁.isFailed then D₁.vL ++ D₁.vR
    else if D₂.isFailed then D₂.vL ++ D₂.vR
    else lexFirstNonImage C N D₂.rootSeed).length = 2 * N ∧ _
  cases hf1 : D₁.isFailed
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hf2 : D₂.isFailed
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hleaf_ind (D : HistreeDesc) (hf : D.isFailed = false)
          (val target : List Bool → Bool) (lb : List Bool → HistreeDesc → Bool)
          (heval : ∀ j : List Bool, j.length = 4 * N →
            ggmEval C N D.rootSeed j = (lb j D :: List.replicate (N - 1) false).take N)
          (hstep : ∀ j : List Bool, j.length = 4 * N →
            (∀ j' : List Bool, j'.length = 4 * N → val j' = true →
              BitString.binaryValue j' < BitString.binaryValue j →
              ((evalDesc C N D j').getD []).getD 0 false = target j') →
            lb j D = if val j then target j else false) :
          ∀ j : List Bool, j.length = 4 * N → val j = true →
            (ggmEval C N D.rootSeed j).getD 0 false = target j := by
        intro j
        induction hbv : BitString.binaryValue j using Nat.strong_induction_on generalizing j with
        | _ v ih =>
          intro hj hval
          have htakeN (b : Bool) : (b :: List.replicate (N - 1) false).take N =
              b :: List.replicate (N - 1) false := List.take_of_length_le (by simp; omega)
          rw [heval j hj, htakeN, List.getD_cons_zero, hstep j hj fun j' hj' hv' hlt' => by
            rw [evalDesc_of_isFailed_false hf, Option.getD_some]
            exact ih (BitString.binaryValue j') (hbv ▸ hlt') j' rfl hj' hv']
          simp only [hval, ↓reduceIte]
      have h1_leaf := hleaf_ind D₁ hf1 (validLeaf1 N) _ (leafBit1 C N)
        (histreeDescLt_min_inRange_eval (by omega : 1 ≤ 4 * N) (leafBit1_hist C N) hwf1 hD1_min hf1)
        fun _ hj h => leafBit1_eq hC hj h
      have h2_leaf := hleaf_ind D₂ hf2 (validLeaf2 N) _ (leafBit2 C N D₁.rootSeed)
        (histreeDescLt_min_inRange_eval (by omega : 1 ≤ 4 * N) (leafBit2_hist C N D₁.rootSeed)
          hwf2 hD2_min hf2)
        fun _ hj h => leafBit2_eq D₁.rootSeed hj h
      exact lexFirstNonImage_spec_of_validLeaf2 hN hC
        (fun _ hy => inRangeViaG1_iff_of_validLeaf1 hC h1_leaf hy) h2_leaf
    · simp only [↓reduceIte]
      exact histreeDescLt_min_failed_not_in_range hC (leafBit2_hist C N D₁.rootSeed)
        hwf2 hD2_min hf2
  · simp only [↓reduceIte]
    exact histreeDescLt_min_failed_not_in_range hC (leafBit1_hist C N) hwf1 hD1_min hf1

/-! ### 5. Polynomial-time computability of `twoTreeOrderLt` and `twoTreeExtract` -/

@[local fun_prop]
private theorem computableInPolyTime_wellFormed {γ : Type} {encIn : γ ↪ List Bool}
    {N d : γ → ℕ} {D : γ → HistreeDesc}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hD : ComputableInPolyTime D encIn encHistreeDesc) :
    ComputableInPolyTime (fun a => (D a).wellFormed (N a) (d a)) encIn encBool := by
  unfold HistreeDesc.wellFormed
  exact ComputableInPolyTime.ite' (by fun_prop) (by fun_prop) (by fun_prop)

@[local fun_prop]
private theorem computableInPolyTime_descStopLt {γ : Type} {encIn : γ ↪ List Bool}
    {D₁ D₂ : γ → HistreeDesc}
    (hD₁ : ComputableInPolyTime D₁ encIn encHistreeDesc)
    (hD₂ : ComputableInPolyTime D₂ encIn encHistreeDesc) :
    ComputableInPolyTime (fun a => descStopLt (D₁ a) (D₂ a)) encIn encBool := by
  unfold descStopLt
  fun_prop

@[local fun_prop]
private theorem computableInPolyTime_leafRankLt {γ : Type} {encIn : γ ↪ List Bool}
    {N : γ → ℕ} {tb : γ → Bool} {a₁ a₂ : γ → List Bool}
    (hN : ComputableInPolyTime N encIn encUnary)
    (htb : ComputableInPolyTime tb encIn encBool)
    (ha₁ : ComputableInPolyTime a₁ encIn encBits)
    (ha₂ : ComputableInPolyTime a₂ encIn encBits) :
    ComputableInPolyTime (fun a => leafRankLt (N a) (tb a) (a₁ a) (a₂ a)) encIn encBool := by
  unfold leafRankLt
  exact ComputableInPolyTime.ite' (by fun_prop) (by fun_prop)
    (ComputableInPolyTime.ite' (by fun_prop) (by fun_prop) (by fun_prop))

@[local fun_prop]
private theorem computableInPolyTime_descBitLen {γ : Type} {encIn : γ ↪ List Bool}
    {N d : γ → ℕ}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary) :
    ComputableInPolyTime (fun a => descBitLen (N a) (d a)) encIn encUnary := by
  unfold descBitLen
  fun_prop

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
  let DeFn : γ → HistreeDesc := fun a =>
    if descStopLt (decodeDesc (N a) (d a) (w₂ a)) (decodeDesc (N a) (d a) (w₁ a)) then
      decodeDesc (N a) (d a) (w₂ a)
    else decodeDesc (N a) (d a) (w₁ a)
  let DlFn : γ → HistreeDesc := fun a =>
    if descStopLt (decodeDesc (N a) (d a) (w₂ a)) (decodeDesc (N a) (d a) (w₁ a)) then
      decodeDesc (N a) (d a) (w₁ a)
    else decodeDesc (N a) (d a) (w₂ a)
  have hDe : ComputableInPolyTime DeFn encIn encHistreeDesc := by
    unfold DeFn
    exact ComputableInPolyTime.ite' (by fun_prop) (by fun_prop) (by fun_prop)
  have hDl : ComputableInPolyTime DlFn encIn encHistreeDesc := by
    unfold DlFn
    exact ComputableInPolyTime.ite' (by fun_prop) (by fun_prop) (by fun_prop)
  let diffFn : γ → RootDiffState := fun a => findFirstDiff (C (par a)) (N a) (DeFn a) (DlFn a)
  have hdiff : ComputableInPolyTime diffFn encIn encRootDiffState :=
    computableInPolyTime_findFirstDiff hpar hN hDe hDl hC
  let finalFn : γ → DescentState := fun a =>
    (descentStep (C (par a)) (N a) (d a))^[d a]
      ⟨false, false, (diffFn a).rp, (diffFn a).ae, (diffFn a).al⟩
  have hfinal : ComputableInPolyTime finalFn encIn encDescentState :=
    computableInPolyTime_descentIterate hpar hN hd hdiff hC
  have _ : ComputableInPolyTime (fun a => leafBit (par a) (finalFn a).cur (DeFn a))
      encIn encBool :=
    hleaf.comp (g := fun a => (par a, ((finalFn a).cur, DeFn a))) (by fun_prop)
  have hdescLt : ComputableInPolyTime
      (fun a => histreeDescLt (C (par a)) (N a) (d a) (leafBit (par a))
        (decodeDesc (N a) (d a) (w₁ a)) (decodeDesc (N a) (d a) (w₂ a)))
      encIn encBool := by
    unfold histreeDescLt
    have hpick : ComputableInPolyTime
        (fun a => if !(diffFn a).found then false
          else if (finalFn a).done then (finalFn a).pickEarly
          else leafRankLt (N a) (leafBit (par a) (finalFn a).cur (DeFn a))
            (finalFn a).ve (finalFn a).vl) encIn encBool := by
      polytime
    exact ComputableInPolyTime.ite' (by fun_prop) (by fun_prop)
      (ComputableInPolyTime.ite' (by fun_prop) (by fun_prop) hpick)
  unfold histreeBitsLt
  exact ComputableInPolyTime.ite' (by fun_prop) (by fun_prop)
    (ComputableInPolyTime.ite' (by fun_prop) (by fun_prop)
      (ComputableInPolyTime.ite' (by fun_prop)
        (ComputableInPolyTime.ite' (by fun_prop) (by fun_prop) hdescLt) (by fun_prop)))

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
  have _ := computableInPolyTime_histreeBitsLt (encIn := encIn) (encP := encProd encP encUnary)
    (par := fun a => (par a, N a)) (N := N) (d := fun a => 4 * N a)
    (w₁ := fun a => (w₁ a).take (descBitLen (N a) (4 * N a)))
    (w₂ := fun a => (w₂ a).take (descBitLen (N a) (4 * N a)))
    (C := fun q => C q.1) (leafBit := fun q => leafBit1 (C q.1) q.2)
    (by fun_prop) hN (by fun_prop) (by fun_prop) (by fun_prop)
    (hC.comp (g := fun p : (π × ℕ) × List Bool => (p.1.1, p.2)) (by fun_prop))
    (computableInPolyTime_leafBit1 (encP := encP) (C := C)
      (par := fun p : (π × ℕ) × (List Bool × HistreeDesc) => p.1.1)
      (N := fun p => p.1.2) (j := fun p => p.2.1) (De := fun p => p.2.2)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hC)
  have _ := computableInPolyTime_histreeBitsLt (encIn := encIn)
    (encP := encProd (encProd encP encUnary) encBits)
    (par := fun a => ((par a, N a),
      (decodeDesc (N a) (4 * N a) ((w₁ a).take (descBitLen (N a) (4 * N a)))).rootSeed))
    (N := N) (d := fun a => 4 * N a)
    (w₁ := fun a => (w₁ a).drop (descBitLen (N a) (4 * N a)))
    (w₂ := fun a => (w₂ a).drop (descBitLen (N a) (4 * N a)))
    (C := fun q => C q.1.1) (leafBit := fun q => leafBit2 (C q.1.1) q.1.2 q.2)
    (by fun_prop) hN (by fun_prop) (by fun_prop) (by fun_prop)
    (hC.comp (g := fun p : ((π × ℕ) × List Bool) × List Bool => (p.1.1.1, p.2)) (by fun_prop))
    (computableInPolyTime_leafBit2 (encP := encP) (C := C)
      (par := fun p : ((π × ℕ) × List Bool) × (List Bool × HistreeDesc) => p.1.1.1)
      (N := fun p => p.1.1.2) (r₁ := fun p => p.1.2) (j := fun p => p.2.1) (De := fun p => p.2.2)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hC)
  polytime [twoTreeOrderLt]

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
  have _ := computableInPolyTime_lexFirstNonImage hpar hN
    (by fun_prop : ComputableInPolyTime
      (fun a => (decodeDesc (N a) (4 * N a) ((w a).drop (descBitLen (N a) (4 * N a)))).rootSeed)
      encIn encBits) hC
  polytime [twoTreeExtract]

end Cslib.Complexity
