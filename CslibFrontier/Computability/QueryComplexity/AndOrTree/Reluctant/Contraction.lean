/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.AndOrTree.Reluctant.Simulation
import CslibFrontier.Foundations.Data.Finset.Update
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-step weighted-cost contraction for lazy NAND-tree simulation

This module proves the exact two-value potential contraction `expect_weightedCost_simTree_le` for
the deterministic lazy simulation `simTree` from `AndOrTree.Reluctant.Simulation`
[SaksWigderson1986].

## Main results

* `Cslib.QueryComplexity.NandTree.expect_weightedCost_simTree_le`: exact one-step weighted-cost
  contraction `weightedCost (2 * b) (a + b / 2) ≤ weightedCost a b`.

## References

* [M. Saks, A. Wigderson, *Probabilistic Boolean decision trees and the complexity of evaluating
  game trees*][SaksWigderson1986]
-/

public section

namespace Cslib.QueryComplexity.NandTree

open DecisionTree Finset
open scoped BigOperators

/-! ### Exact two-value potential proof of the one-step weighted-cost contraction -/

/-- Coins `r` agreeing with `r₀` on every `y q = true` pair that has already been touched.
Pairs with `y q = false` or `seen q = .unseen` remain unconstrained (uniformly averaged). -/
private def agreeSet {d : ℕ} (y : (Fin d → Bool) → Bool)
    (seen : (Fin d → Bool) → PairState) (r₀ : (Fin d → Bool) → Bool) :
    Finset ((Fin d → Bool) → Bool) :=
  univ.filter fun r => ∀ q, y q = true → seen q ≠ .unseen → r q = r₀ q

private theorem agreeSet_nonempty {d : ℕ} (y : (Fin d → Bool) → Bool)
    (seen : (Fin d → Bool) → PairState) (r₀ : (Fin d → Bool) → Bool) :
    (agreeSet y seen r₀).Nonempty :=
  ⟨r₀, mem_filter.2 ⟨mem_univ r₀, fun _ _ _ => rfl⟩⟩

private theorem agreeSet_unseen {d : ℕ} (y r₀ : (Fin d → Bool) → Bool) :
    agreeSet y (fun _ => .unseen) r₀ = univ := by
  ext r
  simp only [agreeSet, mem_filter, mem_univ, ne_eq, not_true_eq_false, IsEmpty.forall_iff,
    implies_true, and_self]

/-- Updating `seen` at a coordinate `q` with `y q = false` does not change `agreeSet`. -/
private theorem agreeSet_update_of_y_false {d : ℕ} {y r₀ : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} {q : Fin d → Bool} (hyq : y q = false) (st : PairState) :
    agreeSet y (Function.update seen q st) r₀ = agreeSet y seen r₀ := by
  ext r
  simp only [agreeSet, mem_filter, mem_univ, true_and]
  refine forall_congr' fun q' => ?_
  by_cases h : q' = q
  · subst h
    simp only [hyq, Bool.false_eq_true, false_implies]
  · simp only [Function.update_of_ne h]

/-- Updating `seen` from a non-unseen state to another non-unseen state preserves `agreeSet`. -/
private theorem agreeSet_update_of_ne_unseen {d : ℕ} {y r₀ : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} {q : Fin d → Bool} (hne : seen q ≠ .unseen)
    {st : PairState} (hst : st ≠ .unseen) :
    agreeSet y (Function.update seen q st) r₀ = agreeSet y seen r₀ := by
  ext r
  simp only [agreeSet, mem_filter, mem_univ, true_and]
  refine forall_congr' fun q' => ?_
  by_cases h : q' = q
  · subst h
    simp only [Function.update_self, hne, hst, ne_eq, not_false_eq_true, forall_const]
  · simp only [Function.update_of_ne h]

/-- Updating a coin vector at an unconstrained coordinate preserves membership in `agreeSet`. -/
private theorem update_mem_agreeSet_of_free {d : ℕ} {y r₀ r : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} {q : Fin d → Bool}
    (hfree : y q = false ∨ seen q = .unseen) (hr : r ∈ agreeSet y seen r₀) (v : Bool) :
    Function.update r q v ∈ agreeSet y seen r₀ := by
  refine mem_filter.2 ⟨mem_univ _, fun q' hy' hne' => ?_⟩
  by_cases h : q' = q
  · subst h
    rcases hfree with hyf | hun
    · rw [hyf] at hy'
      cases hy'
    · exact absurd hun hne'
  · rw [Function.update_of_ne h]
    exact (mem_filter.1 hr).2 q' hy' hne'

private theorem agreeSet_filter_nonempty_of_free {d : ℕ} {y r₀ : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} {q : Fin d → Bool}
    (hfree : y q = false ∨ seen q = .unseen) (v : Bool) :
    ((agreeSet y seen r₀).filter (fun r => r q = v)).Nonempty := by
  obtain ⟨r₁, hr₁⟩ := agreeSet_nonempty y seen r₀
  exact ⟨Function.update r₁ q v,
    mem_filter.2 ⟨update_mem_agreeSet_of_free hfree hr₁ v, Function.update_self ..⟩⟩

/-- Filtering `agreeSet` on an unconstrained coordinate `q` splits it into two equal halves
indexed by `r q = s` and `r q = !s`. -/
private theorem expect_agreeSet_split {d : ℕ} {y r₀ : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} {q : Fin d → Bool}
    (hfree : y q = false ∨ seen q = .unseen) (s : Bool)
    (f : ((Fin d → Bool) → Bool) → ℝ) :
    𝔼 r ∈ agreeSet y seen r₀, f r =
      ((𝔼 r ∈ (agreeSet y seen r₀).filter (fun r => r q = s), f r) +
        (𝔼 r ∈ (agreeSet y seen r₀).filter (fun r => r q = !s), f r)) / 2 := by
  set S := agreeSet y seen r₀
  set S₁ := S.filter (fun r => r q = s)
  set S₂ := S.filter (fun r => r q = !s)
  have hinv : ∀ r : (Fin d → Bool) → Bool,
      Function.update (Function.update r q (!r q)) q (!(Function.update r q (!r q) q)) = r := by
    intro r
    funext q'
    by_cases h : q' = q
    · subst h
      simp only [Function.update_self, Bool.not_not]
    · simp only [Function.update_of_ne h]
  have hcard : #S₁ = #S₂ := by
    refine card_nbij' (fun r => Function.update r q (!r q)) (fun r => Function.update r q (!r q))
      (fun r hr => ?_) (fun r hr => ?_) (fun r _ => hinv r) (fun r _ => hinv r)
    · obtain ⟨hrS, hrq⟩ := mem_filter.1 hr
      exact mem_filter.2 ⟨update_mem_agreeSet_of_free hfree hrS (!r q), by
        dsimp only
        rw [Function.update_self, hrq]⟩
    · obtain ⟨hrS, hrq⟩ := mem_filter.1 hr
      exact mem_filter.2 ⟨update_mem_agreeSet_of_free hfree hrS (!r q), by
        dsimp only
        rw [Function.update_self, hrq, Bool.not_not]⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [disjoint_left]
    intro r hr₁ hr₂
    have h1 := (mem_filter.1 hr₁).2
    have h2 := (mem_filter.1 hr₂).2
    rw [h1] at h2
    cases s <;> cases h2
  have hunion : S₁ ∪ S₂ = S := by
    ext r
    simp only [S₁, S₂, mem_union, mem_filter]
    constructor
    · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
    · intro hr
      cases hrq : r q <;> cases s <;> simp only [Bool.not_true, Bool.not_false, hr, true_and,
        or_true, true_or]
  have hSpos : (0 : ℝ) < (#S₁ : ℝ) :=
    Nat.cast_pos.2 (card_pos.2 (agreeSet_filter_nonempty_of_free hfree s))
  have hScard : (#S : ℝ) = 2 * (#S₁ : ℝ) := by
    rw [← hunion, card_union_of_disjoint hdisj, ← hcard]
    push_cast
    ring
  simp only [expect_eq_sum_div_card]
  rw [← hunion, sum_union hdisj, hunion, hScard, ← hcard]
  field_simp

/-- On an unseen `y q = true` coordinate, filtering `agreeSet y seen r₀` by `r q = v` equals
`agreeSet y (Function.update seen q st) (Function.update r₀ q v)` for any `st ≠ .unseen`. -/
private theorem agreeSet_filter_eq_update {d : ℕ} {y r₀ : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} {q : Fin d → Bool} (hyq : y q = true)
    (hun : seen q = .unseen) (v : Bool) {st : PairState} (hst : st ≠ .unseen) :
    (agreeSet y seen r₀).filter (fun r => r q = v) =
      agreeSet y (Function.update seen q st) (Function.update r₀ q v) := by
  ext r
  simp only [agreeSet, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hall, hrq⟩ q' hy' hne'
    by_cases h : q' = q
    · subst h
      rw [Function.update_self]
      exact hrq
    · rw [Function.update_of_ne h] at hne' ⊢
      exact hall q' hy' hne'
  · intro hall
    refine ⟨fun q' hy' hne' => ?_, ?_⟩
    · by_cases h : q' = q
      · subst h
        exact absurd hun hne'
      · have hne'' : Function.update seen q st q' ≠ .unseen := by
          rw [Function.update_of_ne h]
          exact hne'
        have := hall q' hy' hne''
        rwa [Function.update_of_ne h] at this
    · have hst' : Function.update seen q st q ≠ .unseen := by
        rw [Function.update_self]
        exact hst
      have := hall q hyq hst'
      rwa [Function.update_self] at this

/-- Per-pair potential: `b / 2` on a pending `y q = true` pair, and `0` otherwise. -/
private noncomputable def pairPot (b : ℝ) (yVal : Bool) : PairState → ℝ
  | .unseen => 0
  | .seenFirst _ => if yVal then b / 2 else 0
  | .seenBoth _ => 0

private noncomputable def totalPot {d : ℕ} (b : ℝ) (y : (Fin d → Bool) → Bool)
    (seen : (Fin d → Bool) → PairState) : ℝ :=
  ∑ q : Fin d → Bool, pairPot b (y q) (seen q)

private theorem totalPot_nonneg {d : ℕ} {b : ℝ} (hb : 0 ≤ b) (y : (Fin d → Bool) → Bool)
    (seen : (Fin d → Bool) → PairState) : 0 ≤ totalPot b y seen := by
  refine sum_nonneg fun q _ => ?_
  cases seen q with
  | unseen => exact le_refl 0
  | seenFirst _ =>
    simp only [pairPot]
    split_ifs <;> linarith
  | seenBoth _ => exact le_refl 0

private theorem totalPot_unseen {d : ℕ} (b : ℝ) (y : (Fin d → Bool) → Bool) :
    totalPot b y (fun _ => .unseen) = 0 := by
  simp only [totalPot, pairPot, sum_const_zero]

private theorem totalPot_update {d : ℕ} (b : ℝ) (y : (Fin d → Bool) → Bool)
    (seen : (Fin d → Bool) → PairState) (q : Fin d → Bool) (st : PairState) :
    totalPot b y (Function.update seen q st) =
      totalPot b y seen - pairPot b (y q) (seen q) + pairPot b (y q) st := by
  rw [totalPot, totalPot,
    Finset.sum_apply_update_eq_add_sub_of_mem (mem_univ q) (fun q' s => pairPot b (y q') s)]
  ring

/-- On a `y q = false` coordinate, averaging a two-value indicator on `r q = v` over `agreeSet`
gives `(c₁ + c₂) / 2`. -/
private theorem expect_agreeSet_ite_of_y_false {d : ℕ} {y r₀ : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} {q : Fin d → Bool} (hyq : y q = false)
    (v : Bool) (c₁ c₂ : ℝ) :
    𝔼 r ∈ agreeSet y seen r₀, (if r q = v then c₁ else c₂) = (c₁ + c₂) / 2 := by
  rw [expect_agreeSet_split (Or.inl hyq) v]
  have h1 : 𝔼 r ∈ (agreeSet y seen r₀).filter (fun r => r q = v),
      (if r q = v then c₁ else c₂) = c₁ := by
    trans (𝔼 _r ∈ (agreeSet y seen r₀).filter (fun r => r q = v), c₁)
    · exact expect_congr rfl fun r hr => by simp only [(mem_filter.1 hr).2, ↓reduceIte]
    · exact expect_const (agreeSet_filter_nonempty_of_free (Or.inl hyq) v) c₁
  have h2 : 𝔼 r ∈ (agreeSet y seen r₀).filter (fun r => r q = !v),
      (if r q = v then c₁ else c₂) = c₂ := by
    have hne_v : ∀ r ∈ (agreeSet y seen r₀).filter (fun r => r q = !v), r q ≠ v := by
      intro r hr hEq
      have hns := (mem_filter.1 hr).2
      rw [hEq] at hns
      revert hns
      cases v <;> decide
    trans (𝔼 _r ∈ (agreeSet y seen r₀).filter (fun r => r q = !v), c₂)
    · exact expect_congr rfl fun r hr => by simp only [hne_v r hr, ↓reduceIte]
    · exact expect_const (agreeSet_filter_nonempty_of_free (Or.inl hyq) (!v)) c₂
  rw [h1, h2]

private theorem weightedCost_node_liftInput_of_y_false {d : ℕ} {a b : ℝ} {p : Fin (d + 1) → Bool}
    {t₀ t₁ : DecisionTree (Fin (d + 1) → Bool) Bool} {y r : (Fin d → Bool) → Bool}
    (hyq : y (Fin.init p) = false) :
    weightedCost a b (.node p t₀ t₁) (liftInput y r) = b + weightedCost a b t₁ (liftInput y r) := by
  have hbit : liftInput y r p = true := by
    simp only [liftInput, hyq, Bool.false_eq_true, ↓reduceIte]
  simp only [weightedCost_node, hbit, ↓reduceIte]

private theorem simTreeAux_step_of_y_false {d : ℕ} {a b : ℝ} {p : Fin (d + 1) → Bool}
    {t₀ t₁ : DecisionTree (Fin (d + 1) → Bool) Bool} {y r₀ : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} {st : PairState}
    {stepCost : ((Fin d → Bool) → Bool) → ℝ} (hyq : y (Fin.init p) = false)
    (hok' : StateOk y r₀ (Function.update seen (Fin.init p) st))
    (hsim : ∀ r, weightedCost (2 * b) (a + b / 2) (simTreeAux r seen (.node p t₀ t₁)) y =
      stepCost r +
        weightedCost (2 * b) (a + b / 2)
          (simTreeAux r (Function.update seen (Fin.init p) st) t₁) y)
    (havg : 𝔼 r ∈ agreeSet y seen r₀, stepCost r = b)
    (ih₁ : ∀ r₀' seen', StateOk y r₀' seen' →
      𝔼 r ∈ agreeSet y seen' r₀', weightedCost (2 * b) (a + b / 2) (simTreeAux r seen' t₁) y ≤
        (𝔼 r ∈ agreeSet y seen' r₀', weightedCost a b t₁ (liftInput y r)) + totalPot b y seen') :
    𝔼 r ∈ agreeSet y seen r₀,
        weightedCost (2 * b) (a + b / 2) (simTreeAux r seen (.node p t₀ t₁)) y ≤
      (𝔼 r ∈ agreeSet y seen r₀, weightedCost a b (.node p t₀ t₁) (liftInput y r)) +
        totalPot b y seen := by
  have hset : agreeSet y (Function.update seen (Fin.init p) st) r₀ = agreeSet y seen r₀ :=
    agreeSet_update_of_y_false hyq st
  have hpot : totalPot b y (Function.update seen (Fin.init p) st) = totalPot b y seen := by
    rw [totalPot_update, hyq]
    cases seen (Fin.init p) <;> cases st <;>
      simp only [pairPot, Bool.false_eq_true, ↓reduceIte, sub_zero, add_zero]
  have hih := ih₁ r₀ (Function.update seen (Fin.init p) st) hok'
  rw [hset, hpot] at hih
  calc 𝔼 r ∈ agreeSet y seen r₀,
          weightedCost (2 * b) (a + b / 2) (simTreeAux r seen (.node p t₀ t₁)) y
      = (𝔼 r ∈ agreeSet y seen r₀, stepCost r) +
          𝔼 r ∈ agreeSet y seen r₀,
            weightedCost (2 * b) (a + b / 2)
              (simTreeAux r (Function.update seen (Fin.init p) st) t₁) y := by
        rw [expect_congr rfl fun r _ => hsim r, expect_add_distrib]
    _ = b + 𝔼 r ∈ agreeSet y seen r₀,
          weightedCost (2 * b) (a + b / 2)
            (simTreeAux r (Function.update seen (Fin.init p) st) t₁) y := by rw [havg]
    _ ≤ b + ((𝔼 r ∈ agreeSet y seen r₀, weightedCost a b t₁ (liftInput y r)) +
          totalPot b y seen) := by linarith
    _ = (𝔼 r ∈ agreeSet y seen r₀, weightedCost a b (.node p t₀ t₁) (liftInput y r)) +
          totalPot b y seen := by
        rw [expect_congr rfl fun r _ => weightedCost_node_liftInput_of_y_false hyq,
          expect_add_distrib, expect_const (agreeSet_nonempty y seen r₀)]
        ring

private theorem simTreeAux_step_unseen_false {d : ℕ} {a b : ℝ} {p : Fin (d + 1) → Bool}
    {t₀ t₁ : DecisionTree (Fin (d + 1) → Bool) Bool} {y r₀ : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} (hok : StateOk y r₀ seen)
    (hsq : seen (Fin.init p) = .unseen) (hyq : y (Fin.init p) = false)
    (ih₁ : ∀ r₀' seen', StateOk y r₀' seen' →
      𝔼 r ∈ agreeSet y seen' r₀', weightedCost (2 * b) (a + b / 2) (simTreeAux r seen' t₁) y ≤
        (𝔼 r ∈ agreeSet y seen' r₀', weightedCost a b t₁ (liftInput y r)) + totalPot b y seen') :
    𝔼 r ∈ agreeSet y seen r₀,
        weightedCost (2 * b) (a + b / 2) (simTreeAux r seen (.node p t₀ t₁)) y ≤
      (𝔼 r ∈ agreeSet y seen r₀, weightedCost a b (.node p t₀ t₁) (liftInput y r)) +
        totalPot b y seen := by
  let q := Fin.init p
  let s := p (Fin.last d)
  refine simTreeAux_step_of_y_false hyq
    (st := .seenFirst s) (stepCost := fun r => if r q = s then (0 : ℝ) else 2 * b)
    (stateOk_update_seenFirst hok q s fun h => Bool.noConfusion (hyq.symm.trans h))
    (fun r => ?_) ?_ ih₁
  · dsimp only [simTreeAux]
    rw [show seen (Fin.init p) = .unseen from hsq]
    by_cases hrs : r q = s
    · simp only [show r (Fin.init p) = p (Fin.last d) from hrs, ↓reduceIte, zero_add, q, s]
    · simp only [show ¬ r (Fin.init p) = p (Fin.last d) from hrs, ↓reduceIte, weightedCost_node,
        show y (Fin.init p) = false from hyq, Bool.false_eq_true, q, s]
  · rw [expect_agreeSet_ite_of_y_false hyq s 0 (2 * b)]
    ring

private theorem simTreeAux_step_unseen_true_eq {d : ℕ} {a b : ℝ} {p : Fin (d + 1) → Bool}
    {t₀ t₁ : DecisionTree (Fin (d + 1) → Bool) Bool} {y r₀ : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} (hok : StateOk y r₀ seen)
    (hsq : seen (Fin.init p) = .unseen) (hyq : y (Fin.init p) = true)
    (ih₁ : ∀ r₀' seen', StateOk y r₀' seen' →
      𝔼 r ∈ agreeSet y seen' r₀', weightedCost (2 * b) (a + b / 2) (simTreeAux r seen' t₁) y ≤
        (𝔼 r ∈ agreeSet y seen' r₀', weightedCost a b t₁ (liftInput y r)) + totalPot b y seen') :
    let q := Fin.init p
    let s := p (Fin.last d)
    let seen₁ := Function.update seen q (.seenFirst s)
    let r₁ := Function.update r₀ q s
    𝔼 r ∈ agreeSet y seen₁ r₁,
        weightedCost (2 * b) (a + b / 2) (simTreeAux r seen (.node p t₀ t₁)) y ≤
      (𝔼 r ∈ agreeSet y seen₁ r₁, weightedCost a b (.node p t₀ t₁) (liftInput y r)) -
        b / 2 + totalPot b y seen := by
  intro q s seen₁ r₁
  have hok₁ : StateOk y r₁ seen₁ :=
    stateOk_update_seenFirst (stateOk_update_coin_of_unseen hok hsq s) q s
      fun _ => Function.update_self ..
  have hpot₁ : totalPot b y seen₁ = totalPot b y seen + b / 2 := by
    rw [totalPot_update, hsq, hyq]
    simp only [pairPot, ↓reduceIte, sub_zero]
  have hr_eq : ∀ r ∈ agreeSet y seen₁ r₁, r q = s := fun r hr => by
    have hne1 : seen₁ q ≠ .unseen := by simp [seen₁]
    have h1 := (mem_filter.1 hr).2 q hyq hne1
    dsimp only [r₁] at h1
    rwa [Function.update_self] at h1
  have hsim₁ : ∀ r ∈ agreeSet y seen₁ r₁,
      weightedCost (2 * b) (a + b / 2) (simTreeAux r seen (.node p t₀ t₁)) y =
        weightedCost (2 * b) (a + b / 2) (simTreeAux r seen₁ t₁) y := fun r hr => by
    dsimp only [simTreeAux]
    rw [show seen (Fin.init p) = .unseen from hsq]
    simp only [show r (Fin.init p) = p (Fin.last d) from hr_eq r hr, ↓reduceIte, seen₁, q, s]
  have hA₁ : ∀ r ∈ agreeSet y seen₁ r₁,
      weightedCost a b (.node p t₀ t₁) (liftInput y r) =
        b + weightedCost a b t₁ (liftInput y r) := fun r hr => by
    have hbit : liftInput y r p = true := by
      simp only [liftInput, show y (Fin.init p) = true from hyq,
        show r (Fin.init p) = p (Fin.last d) from hr_eq r hr, beq_self_eq_true, ↓reduceIte]
    simp only [weightedCost_node, hbit, ↓reduceIte]
  rw [expect_congr rfl hsim₁, expect_congr rfl hA₁, expect_add_distrib,
    expect_const (agreeSet_nonempty y seen₁ r₁)]
  have hih₁ := ih₁ r₁ seen₁ hok₁
  rw [hpot₁] at hih₁
  linarith

private theorem simTreeAux_step_unseen_true_ne {d : ℕ} {a b : ℝ} {p : Fin (d + 1) → Bool}
    {t₀ t₁ : DecisionTree (Fin (d + 1) → Bool) Bool} {y r₀ : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} (hok : StateOk y r₀ seen)
    (hsq : seen (Fin.init p) = .unseen) (hyq : y (Fin.init p) = true)
    (ih₀ : ∀ r₀' seen', StateOk y r₀' seen' →
      𝔼 r ∈ agreeSet y seen' r₀', weightedCost (2 * b) (a + b / 2) (simTreeAux r seen' t₀) y ≤
        (𝔼 r ∈ agreeSet y seen' r₀', weightedCost a b t₀ (liftInput y r)) + totalPot b y seen') :
    let q := Fin.init p
    let s := p (Fin.last d)
    let seen₂ := Function.update seen q (.seenBoth true)
    let r₂ := Function.update r₀ q (!s)
    𝔼 r ∈ agreeSet y seen₂ r₂,
        weightedCost (2 * b) (a + b / 2) (simTreeAux r seen (.node p t₀ t₁)) y ≤
      (𝔼 r ∈ agreeSet y seen₂ r₂, weightedCost a b (.node p t₀ t₁) (liftInput y r)) +
        b / 2 + totalPot b y seen := by
  intro q s seen₂ r₂
  have hok₂ : StateOk y r₂ seen₂ :=
    stateOk_update_seenBoth (stateOk_update_coin_of_unseen hok hsq (!s)) q true hyq.symm
  have hpot₂ : totalPot b y seen₂ = totalPot b y seen := by
    rw [totalPot_update, hsq, hyq]
    simp only [pairPot, sub_zero, add_zero]
  have hr_ne : ∀ r ∈ agreeSet y seen₂ r₂, r q ≠ s := fun r hr hEq => by
    have hne2 : seen₂ q ≠ .unseen := by simp [seen₂]
    have hns := (mem_filter.1 hr).2 q hyq hne2
    dsimp only [r₂] at hns
    rw [Function.update_self, hEq] at hns
    revert hns
    cases s <;> decide
  have hsim₂ : ∀ r ∈ agreeSet y seen₂ r₂,
      weightedCost (2 * b) (a + b / 2) (simTreeAux r seen (.node p t₀ t₁)) y =
        (a + b / 2) + weightedCost (2 * b) (a + b / 2) (simTreeAux r seen₂ t₀) y := fun r hr => by
    dsimp only [simTreeAux]
    rw [show seen (Fin.init p) = .unseen from hsq]
    simp only [show ¬ r (Fin.init p) = p (Fin.last d) from hr_ne r hr, ↓reduceIte,
      weightedCost_node, show y (Fin.init p) = true from hyq, seen₂, q]
  have hA₂ : ∀ r ∈ agreeSet y seen₂ r₂,
      weightedCost a b (.node p t₀ t₁) (liftInput y r) =
        a + weightedCost a b t₀ (liftInput y r) := fun r hr => by
    have hbit : liftInput y r p = false := by
      simp only [liftInput, show y (Fin.init p) = true from hyq, ↓reduceIte]
      exact beq_eq_false_iff_ne.2 (Ne.symm (hr_ne r hr))
    simp only [weightedCost_node, hbit, Bool.false_eq_true, ↓reduceIte]
  rw [expect_congr rfl hsim₂, expect_add_distrib, expect_const (agreeSet_nonempty y seen₂ r₂),
    expect_congr rfl hA₂, expect_add_distrib, expect_const (agreeSet_nonempty y seen₂ r₂)]
  have hih₂ := ih₀ r₂ seen₂ hok₂
  rw [hpot₂] at hih₂
  linarith

private theorem simTreeAux_step_seenFirst_eq {d : ℕ} {a b : ℝ} (hb : 0 ≤ b) {p : Fin (d + 1) → Bool}
    {t₀ t₁ : DecisionTree (Fin (d + 1) → Bool) Bool} {y r₀ : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} (hok : StateOk y r₀ seen) {s₀ : Bool}
    (hsq : seen (Fin.init p) = .seenFirst s₀) (hss₀ : p (Fin.last d) = s₀)
    (ih₁ : 𝔼 r ∈ agreeSet y seen r₀, weightedCost (2 * b) (a + b / 2) (simTreeAux r seen t₁) y ≤
      (𝔼 r ∈ agreeSet y seen r₀, weightedCost a b t₁ (liftInput y r)) + totalPot b y seen) :
    𝔼 r ∈ agreeSet y seen r₀,
        weightedCost (2 * b) (a + b / 2) (simTreeAux r seen (.node p t₀ t₁)) y ≤
      (𝔼 r ∈ agreeSet y seen r₀, weightedCost a b (.node p t₀ t₁) (liftInput y r)) +
        totalPot b y seen := by
  have hsim (r : (Fin d → Bool) → Bool) :
      weightedCost (2 * b) (a + b / 2) (simTreeAux r seen (.node p t₀ t₁)) y =
        weightedCost (2 * b) (a + b / 2) (simTreeAux r seen t₁) y := by
    dsimp only [simTreeAux]
    rw [hsq]
    simp only [hss₀, ↓reduceIte]
  have hA : ∀ r ∈ agreeSet y seen r₀,
      weightedCost a b (.node p t₀ t₁) (liftInput y r) =
        b + weightedCost a b t₁ (liftInput y r) := fun r hr => by
    have hbit : liftInput y r p = true := by
      simp only [liftInput]
      cases hyq : y (Fin.init p) with
      | false => rfl
      | true =>
        have hrq : r (Fin.init p) = r₀ (Fin.init p) :=
          (mem_filter.1 hr).2 (Fin.init p) hyq (fun h => PairState.noConfusion (hsq.symm.trans h))
        have hr0 : r₀ (Fin.init p) = s₀ := hok.1 (Fin.init p) s₀ hsq hyq
        simp only [↓reduceIte, hss₀, hrq.trans hr0, beq_self_eq_true]
    simp only [weightedCost_node, hbit, ↓reduceIte]
  rw [expect_congr rfl fun r _ => hsim r, expect_congr rfl hA, expect_add_distrib,
    expect_const (agreeSet_nonempty y seen r₀)]
  linarith

private theorem simTreeAux_step_seenFirst_ne_false {d : ℕ} {a b : ℝ} {p : Fin (d + 1) → Bool}
    {t₀ t₁ : DecisionTree (Fin (d + 1) → Bool) Bool} {y r₀ : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} (hok : StateOk y r₀ seen) {s₀ : Bool}
    (hsq : seen (Fin.init p) = .seenFirst s₀) (hss₀ : p (Fin.last d) ≠ s₀)
    (hyq : y (Fin.init p) = false)
    (ih₁ : ∀ r₀' seen', StateOk y r₀' seen' →
      𝔼 r ∈ agreeSet y seen' r₀', weightedCost (2 * b) (a + b / 2) (simTreeAux r seen' t₁) y ≤
        (𝔼 r ∈ agreeSet y seen' r₀', weightedCost a b t₁ (liftInput y r)) + totalPot b y seen') :
    𝔼 r ∈ agreeSet y seen r₀,
        weightedCost (2 * b) (a + b / 2) (simTreeAux r seen (.node p t₀ t₁)) y ≤
      (𝔼 r ∈ agreeSet y seen r₀, weightedCost a b (.node p t₀ t₁) (liftInput y r)) +
        totalPot b y seen := by
  let q := Fin.init p
  refine simTreeAux_step_of_y_false hyq
    (st := .seenBoth false) (stepCost := fun r => if r q = s₀ then (2 * b : ℝ) else 0)
    (stateOk_update_seenBoth hok q false hyq.symm) (fun r => ?_) ?_ ih₁
  · dsimp only [simTreeAux]
    rw [show seen (Fin.init p) = .seenFirst s₀ from hsq]
    simp only [hss₀, ↓reduceIte]
    by_cases hrs₀ : r q = s₀
    · simp only [show r (Fin.init p) = s₀ from hrs₀, ↓reduceIte, weightedCost_node,
        show y (Fin.init p) = false from hyq, Bool.false_eq_true, q]
    · simp only [show ¬ r (Fin.init p) = s₀ from hrs₀, ↓reduceIte, zero_add, q]
  · rw [expect_agreeSet_ite_of_y_false hyq s₀ (2 * b) 0]
    ring

private theorem simTreeAux_step_seenFirst_ne_true {d : ℕ} {a b : ℝ} {p : Fin (d + 1) → Bool}
    {t₀ t₁ : DecisionTree (Fin (d + 1) → Bool) Bool} {y r₀ : (Fin d → Bool) → Bool}
    {seen : (Fin d → Bool) → PairState} (hok : StateOk y r₀ seen) {s₀ : Bool}
    (hsq : seen (Fin.init p) = .seenFirst s₀) (hss₀ : p (Fin.last d) ≠ s₀)
    (hyq : y (Fin.init p) = true)
    (ih₀ : ∀ r₀' seen', StateOk y r₀' seen' →
      𝔼 r ∈ agreeSet y seen' r₀', weightedCost (2 * b) (a + b / 2) (simTreeAux r seen' t₀) y ≤
        (𝔼 r ∈ agreeSet y seen' r₀', weightedCost a b t₀ (liftInput y r)) + totalPot b y seen') :
    𝔼 r ∈ agreeSet y seen r₀,
        weightedCost (2 * b) (a + b / 2) (simTreeAux r seen (.node p t₀ t₁)) y ≤
      (𝔼 r ∈ agreeSet y seen r₀, weightedCost a b (.node p t₀ t₁) (liftInput y r)) +
        totalPot b y seen := by
  let q := Fin.init p
  set seen' := Function.update seen q (.seenBoth true)
  have hok' : StateOk y r₀ seen' := stateOk_update_seenBoth hok q true hyq.symm
  have hset : agreeSet y seen' r₀ = agreeSet y seen r₀ :=
    agreeSet_update_of_ne_unseen
      (fun h => PairState.noConfusion (hsq.symm.trans h)) (fun h => by cases h)
  have hpot : totalPot b y seen' = totalPot b y seen - b / 2 := by
    rw [totalPot_update, hsq, hyq]
    simp only [pairPot, ↓reduceIte, add_zero]
  have hr_eq : ∀ r ∈ agreeSet y seen r₀, r q = s₀ := fun r hr => by
    have hrq := (mem_filter.1 hr).2 q hyq (fun h => PairState.noConfusion (hsq.symm.trans h))
    exact hrq.trans (hok.1 q s₀ hsq hyq)
  have hsim : ∀ r ∈ agreeSet y seen r₀,
      weightedCost (2 * b) (a + b / 2) (simTreeAux r seen (.node p t₀ t₁)) y =
        (a + b / 2) + weightedCost (2 * b) (a + b / 2) (simTreeAux r seen' t₀) y := fun r hr => by
    dsimp only [simTreeAux]
    rw [show seen (Fin.init p) = .seenFirst s₀ from hsq]
    simp only [hss₀, show r (Fin.init p) = s₀ from hr_eq r hr, ↓reduceIte, weightedCost_node,
      show y (Fin.init p) = true from hyq, seen', q]
  have hA : ∀ r ∈ agreeSet y seen r₀,
      weightedCost a b (.node p t₀ t₁) (liftInput y r) =
        a + weightedCost a b t₀ (liftInput y r) := fun r hr => by
    have hbit : liftInput y r p = false := by
      simp only [liftInput, show y (Fin.init p) = true from hyq,
        show r (Fin.init p) = s₀ from hr_eq r hr, ↓reduceIte]
      exact beq_eq_false_iff_ne.2 hss₀
    simp only [weightedCost_node, hbit, Bool.false_eq_true, ↓reduceIte]
  rw [expect_congr rfl hsim, expect_add_distrib, expect_const (agreeSet_nonempty y seen r₀),
    expect_congr rfl hA, expect_add_distrib, expect_const (agreeSet_nonempty y seen r₀)]
  have hih := ih₀ r₀ seen' hok'
  rw [hset, hpot] at hih
  linarith

private theorem simTreeAux_step_seenBoth_false {d : ℕ} {a b : ℝ} (hb : 0 ≤ b)
    {p : Fin (d + 1) → Bool} {t₀ t₁ : DecisionTree (Fin (d + 1) → Bool) Bool}
    {y r₀ : (Fin d → Bool) → Bool} {seen : (Fin d → Bool) → PairState} (hok : StateOk y r₀ seen)
    {yVal : Bool} (hsq : seen (Fin.init p) = .seenBoth yVal) (hyq : y (Fin.init p) = false)
    (ih₁ : 𝔼 r ∈ agreeSet y seen r₀, weightedCost (2 * b) (a + b / 2) (simTreeAux r seen t₁) y ≤
      (𝔼 r ∈ agreeSet y seen r₀, weightedCost a b t₁ (liftInput y r)) + totalPot b y seen) :
    𝔼 r ∈ agreeSet y seen r₀,
        weightedCost (2 * b) (a + b / 2) (simTreeAux r seen (.node p t₀ t₁)) y ≤
      (𝔼 r ∈ agreeSet y seen r₀, weightedCost a b (.node p t₀ t₁) (liftInput y r)) +
        totalPot b y seen := by
  have hyVal : yVal = y (Fin.init p) := hok.2 (Fin.init p) yVal hsq
  have hsim (r : (Fin d → Bool) → Bool) :
      weightedCost (2 * b) (a + b / 2) (simTreeAux r seen (.node p t₀ t₁)) y =
        weightedCost (2 * b) (a + b / 2) (simTreeAux r seen t₁) y := by
    dsimp only [simTreeAux]
    rw [hsq]
    simp only [hyVal, hyq, Bool.false_eq_true, ↓reduceIte]
  rw [expect_congr rfl fun r _ => hsim r,
    expect_congr rfl fun r _ => weightedCost_node_liftInput_of_y_false hyq,
    expect_add_distrib, expect_const (agreeSet_nonempty y seen r₀)]
  linarith

private theorem simTreeAux_step_seenBoth_true {d : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {p : Fin (d + 1) → Bool} {t₀ t₁ : DecisionTree (Fin (d + 1) → Bool) Bool}
    {y r₀ : (Fin d → Bool) → Bool} {seen : (Fin d → Bool) → PairState} (hok : StateOk y r₀ seen)
    {yVal : Bool} (hsq : seen (Fin.init p) = .seenBoth yVal) (hyq : y (Fin.init p) = true)
    (ih₀ : 𝔼 r ∈ agreeSet y seen r₀, weightedCost (2 * b) (a + b / 2) (simTreeAux r seen t₀) y ≤
      (𝔼 r ∈ agreeSet y seen r₀, weightedCost a b t₀ (liftInput y r)) + totalPot b y seen)
    (ih₁ : 𝔼 r ∈ agreeSet y seen r₀, weightedCost (2 * b) (a + b / 2) (simTreeAux r seen t₁) y ≤
      (𝔼 r ∈ agreeSet y seen r₀, weightedCost a b t₁ (liftInput y r)) + totalPot b y seen) :
    𝔼 r ∈ agreeSet y seen r₀,
        weightedCost (2 * b) (a + b / 2) (simTreeAux r seen (.node p t₀ t₁)) y ≤
      (𝔼 r ∈ agreeSet y seen r₀, weightedCost a b (.node p t₀ t₁) (liftInput y r)) +
        totalPot b y seen := by
  have hyVal : yVal = y (Fin.init p) := hok.2 (Fin.init p) yVal hsq
  have hr_eq : ∀ r ∈ agreeSet y seen r₀, r (Fin.init p) = r₀ (Fin.init p) := fun r hr =>
    (mem_filter.1 hr).2 (Fin.init p) hyq (fun h => PairState.noConfusion (hsq.symm.trans h))
  set bit : Bool := (p (Fin.last d) == r₀ (Fin.init p))
  have hbit : ∀ r ∈ agreeSet y seen r₀, liftInput y r p = bit := fun r hr => by
    simp only [liftInput, hyq, hr_eq r hr, ↓reduceIte, bit]
  have hsim : ∀ r ∈ agreeSet y seen r₀,
      weightedCost (2 * b) (a + b / 2) (simTreeAux r seen (.node p t₀ t₁)) y =
        weightedCost (2 * b) (a + b / 2)
          (simTreeAux r seen (if bit = true then t₁ else t₀)) y := fun r hr => by
    dsimp only [simTreeAux]
    rw [hsq]
    simp only [hyVal, hyq, hr_eq r hr, ↓reduceIte, bit, apply_ite (simTreeAux r seen)]
  have hA : ∀ r ∈ agreeSet y seen r₀,
      weightedCost a b (.node p t₀ t₁) (liftInput y r) =
        (if bit = true then b else a) +
          weightedCost a b (if bit = true then t₁ else t₀) (liftInput y r) := fun r hr => by
    simp only [weightedCost_node, hbit r hr]
    cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte]
  rw [expect_congr rfl hsim, expect_congr rfl hA, expect_add_distrib,
    expect_const (agreeSet_nonempty y seen r₀)]
  cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith

private theorem expect_weightedCost_simTreeAux_le {d : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (A : DecisionTree (Fin (d + 1) → Bool) Bool) (y r₀ : (Fin d → Bool) → Bool)
    (seen : (Fin d → Bool) → PairState) (hok : StateOk y r₀ seen) :
    𝔼 r ∈ agreeSet y seen r₀, weightedCost (2 * b) (a + b / 2) (simTreeAux r seen A) y ≤
      (𝔼 r ∈ agreeSet y seen r₀, weightedCost a b A (liftInput y r)) + totalPot b y seen := by
  induction A generalizing seen r₀ with
  | leaf c =>
    simp only [simTreeAux, weightedCost_leaf, expect_const_zero, zero_add]
    exact totalPot_nonneg hb y seen
  | node p t₀ t₁ ih₀ ih₁ =>
    cases hsq : seen (Fin.init p) with
    | unseen =>
      cases hyq : y (Fin.init p) with
      | false => exact simTreeAux_step_unseen_false hok hsq hyq ih₁
      | true =>
        have hH₁ := agreeSet_filter_eq_update (r₀ := r₀) hyq hsq (p (Fin.last d))
          (st := .seenFirst (p (Fin.last d))) (fun h => by cases h)
        have hH₂ := agreeSet_filter_eq_update (r₀ := r₀) hyq hsq (!(p (Fin.last d)))
          (st := .seenBoth true) (fun h => by cases h)
        have h1 := simTreeAux_step_unseen_true_eq (t₀ := t₀) hok hsq hyq ih₁
        have h2 := simTreeAux_step_unseen_true_ne (t₁ := t₁) hok hsq hyq ih₀
        rw [expect_agreeSet_split (Or.inr hsq) (p (Fin.last d)),
          expect_agreeSet_split (Or.inr hsq) (p (Fin.last d)), hH₁, hH₂]
        linarith
    | seenFirst s₀ =>
      by_cases hss₀ : p (Fin.last d) = s₀
      · exact simTreeAux_step_seenFirst_eq hb hok hsq hss₀ (ih₁ r₀ seen hok)
      · cases hyq : y (Fin.init p) with
        | false => exact simTreeAux_step_seenFirst_ne_false hok hsq hss₀ hyq ih₁
        | true => exact simTreeAux_step_seenFirst_ne_true hok hsq hss₀ hyq ih₀
    | seenBoth yVal =>
      cases hyq : y (Fin.init p) with
      | false => exact simTreeAux_step_seenBoth_false hb hok hsq hyq (ih₁ r₀ seen hok)
      | true =>
        exact simTreeAux_step_seenBoth_true ha hb hok hsq hyq (ih₀ r₀ seen hok) (ih₁ r₀ seen hok)

/-- **One-step weighted-cost contraction for deterministic trees**: averaging over uniform coins
`r`, the lazy simulation `simTree A r` with weights `(2 * b, a + b / 2)` costs at most `A` on
`liftInput y r` with weights `(a, b)` [SaksWigderson1986]. -/
theorem expect_weightedCost_simTree_le {d : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (A : DecisionTree (Fin (d + 1) → Bool) Bool) (y : (Fin d → Bool) → Bool) :
    𝔼 r, weightedCost (2 * b) (a + b / 2) (simTree A r) y ≤
      𝔼 r, weightedCost a b A (liftInput y r) := by
  have h := expect_weightedCost_simTreeAux_le ha hb A y (fun _ => false) (fun _ => .unseen)
    (stateOk_unseen y _)
  rw [agreeSet_unseen, totalPot_unseen, add_zero] at h
  simpa only [simTree_eq_simTreeAux] using h

end Cslib.QueryComplexity.NandTree
