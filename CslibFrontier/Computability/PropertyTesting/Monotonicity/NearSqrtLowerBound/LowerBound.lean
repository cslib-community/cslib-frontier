/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.PCP.LocalTest
public import CslibFrontier.Computability.PropertyTesting.Monotonicity.Basic
public import CslibFrontier.Computability.PropertyTesting.Monotonicity.NearSqrtLowerBound.Distance
public import CslibFrontier.Computability.PropertyTesting.Monotonicity.NearSqrtLowerBound.Indistinguishability
public import CslibFrontier.Computability.QueryComplexity.Randomized
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.PCP.LocalTest.DecisionTree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive Two-Sided `Ω(n ^ (1 / 2 - c))` Monotonicity Testing Lower Bound (`arXiv:2511.04558`)

This module closes the proof of Chen, Chen, Cui, Pires, and Stockwell
[ChenChenCuiPiresStockwell2025] (STOC 2026 Best Paper), combining the constant-distance NO
distribution (`Distance.lean`) with the closed-form adaptive indistinguishability bound
(`Indistinguishability.lean`) via majority amplification and Yao averaging:

1. **Sequential decision-tree composition and majority amplification (`dtBind`, `majorityTree`,
   `majority_error_le`):**
   Repeating any bounded-error randomized decision tree `2 * m + 1` times and taking majority vote
   produces a deterministic decision tree of depth at most `(2 * m + 1) * d` per coin sequence with
   two-sided error at most `(2 / 3) * (8 / 9) ^ m`.
2. **Yao averaging (`exists_det_tree_advantage_ge`):**
   For `n ≥ 36` and any level `ℓ : ℕ`, choosing `ampHalf ℓ = 6 * (144 * ℓ + 6)` drives two-sided
   error below `noDistConst ℓ / 4`, yielding a single deterministic tree `T` of depth at most
   `ampTrials ℓ * μ.depth` with distinguishing advantage at least `noDistConst ℓ / 2` between
   `D_yes` and `D_no`.
3. **Fixed-level adaptive lower bound (`adaptive_monotonicity_lower_fixedLevel`, Theorem 17):**
   For every `ℓ ≥ 1`, there exist constants `ε, C > 0` and `N₀ : ℕ` such that every two-sided
   adaptive `RandomizedDecisionTree (BitString n) Bool` distinguishing monotone functions from
   `ε`-far functions satisfies
   `C * n ^ (1 / 2 - 1 / (4 * ℓ + 2)) / (Nat.log 2 n + 1) ≤ μ.depth`.
4. **Main adaptive `Ω(n ^ (1 / 2 - c))` lower bound (`adaptive_monotonicity_nearSqrt_lower`,
   Theorem 1) and non-adaptive `PCP.LocalTest` corollary
   (`nonadaptive_localTest_monotonicity_nearSqrt_lower`):**
   For every `c > 0`, choosing `ℓ = ⌈1 / (2 * c)⌉₊ + 1` yields `ε > 0` and `N₀` such that every
   two-sided adaptive monotonicity tester (and every non-adaptive `PCP.LocalTest`) makes at least
   `n ^ (1 / 2 - c)` queries for all `n ≥ N₀`.

## Main definitions

* `Cslib.BitString.NearSqrtMono.dtBind`: sequential composition of deterministic decision trees.
* `Cslib.BitString.NearSqrtMono.majorityTree`: sequential majority vote over `K` decision trees.
* `Cslib.BitString.NearSqrtMono.ampHalf`, `ampTrials`: explicit amplification parameters for level
  `ℓ`.

## Main results

* `Cslib.BitString.NearSqrtMono.majority_error_le`: `(2 / 3) * (8 / 9) ^ m` error bound for
  `2 * m + 1` independent trials.
* `Cslib.BitString.NearSqrtMono.exists_det_tree_advantage_ge`: Yao averaging extraction of a
  deterministic tree with advantage `≥ noDistConst ℓ / 2`.
* `Cslib.BitString.NearSqrtMono.adaptive_monotonicity_lower_fixedLevel`: **Theorem 17** of
  [ChenChenCuiPiresStockwell2025].
* `Cslib.BitString.NearSqrtMono.adaptive_monotonicity_nearSqrt_lower`: **Theorem 1** of
  [ChenChenCuiPiresStockwell2025].
* `Cslib.BitString.NearSqrtMono.nonadaptive_localTest_monotonicity_nearSqrt_lower`: non-adaptive
  `PCP.LocalTest` corollary.

## References

* [M. Chen, X. Chen, H. Cui, W. Pires, and J. Stockwell, *Boolean Function Monotonicity Testing
  Requires (Almost) `n ^ (1 / 2)` Queries*][ChenChenCuiPiresStockwell2025]
-/

public section

namespace Cslib.BitString.NearSqrtMono

open Finset Function Convexity
open scoped BigOperators

/-! ### Part 1: Sequential decision-tree composition and majority vote -/

/-- Sequentially compose a deterministic decision tree `t` with a continuation `k` on its output. -/
@[expose] def dtBind {ι α β : Type*} :
    DecisionTree ι α → (α → DecisionTree ι β) → DecisionTree ι β
  | .leaf a, k => k a
  | .node x t₀ t₁, k => .node x (dtBind t₀ k) (dtBind t₁ k)

/-- Evaluating `dtBind t k` runs `t` and feeds its output to `k`. -/
@[simp, scoped grind =]
theorem eval_dtBind {ι α β : Type*} (t : DecisionTree ι α) (k : α → DecisionTree ι β)
    (f : ι → Bool) :
    (dtBind t k).eval f = (k (t.eval f)).eval f := by
  induction t with
  | leaf a => rfl
  | node x t₀ t₁ ih₀ ih₁ =>
    simp only [dtBind, DecisionTree.eval_node]
    cases f x <;> simp [ih₀, ih₁]

/-- Depth bound for sequential composition: if every continuation has depth at most `d`, then
`(dtBind t k).depth ≤ t.depth + d`. -/
theorem depth_dtBind_le {ι α β : Type*} (t : DecisionTree ι α) (k : α → DecisionTree ι β) {d : ℕ}
    (hk : ∀ a, (k a).depth ≤ d) :
    (dtBind t k).depth ≤ t.depth + d := by
  induction t with
  | leaf a => simpa [dtBind] using hk a
  | node x t₀ t₁ ih₀ ih₁ =>
    simp only [dtBind, DecisionTree.depth_node]
    have hmax : max (dtBind t₀ k).depth (dtBind t₁ k).depth ≤ max t₀.depth t₁.depth + d :=
      max_le (ih₀.trans (Nat.add_le_add_right (le_max_left _ _) d))
        (ih₁.trans (Nat.add_le_add_right (le_max_right _ _) d))
    omega

/-- Auxiliary sequential runner counting `true` outputs of a list of Boolean decision trees and
testing whether the total reaches `thresh`. -/
@[expose] def countTrueTree {ι : Type*} :
    List (DecisionTree ι Bool) → ℕ → ℕ → DecisionTree ι Bool
  | [], thresh, acc => .leaf (decide (thresh ≤ acc))
  | t :: rest, thresh, acc =>
    dtBind t fun b => countTrueTree rest thresh (acc + if b then 1 else 0)

/-- Evaluation of `countTrueTree` checks whether `acc` plus the count of `true` outputs reaches
`thresh`. -/
@[simp, scoped grind =]
theorem eval_countTrueTree {ι : Type*} (ts : List (DecisionTree ι Bool)) (thresh acc : ℕ)
    (f : ι → Bool) :
    (countTrueTree ts thresh acc).eval f =
      decide (thresh ≤ acc + (ts.filter fun t => t.eval f).length) := by
  induction ts generalizing acc with
  | nil => simp [countTrueTree]
  | cons t rest ih =>
    simp only [countTrueTree, eval_dtBind, ih, List.filter_cons]
    cases h : t.eval f <;> simp [Nat.add_assoc, Nat.add_comm]

/-- Depth of `countTrueTree` is at most the sum of component depths. -/
theorem depth_countTrueTree_le {ι : Type*} (ts : List (DecisionTree ι Bool)) (thresh acc : ℕ) :
    (countTrueTree ts thresh acc).depth ≤ (ts.map DecisionTree.depth).sum := by
  induction ts generalizing acc with
  | nil => simp [countTrueTree]
  | cons t rest ih =>
    simp only [countTrueTree, List.map_cons, List.sum_cons]
    exact depth_dtBind_le t _ fun b => ih (acc + if b then 1 else 0)

/-- Deterministic majority decision tree running `K` trees sequentially and accepting iff at least
`K / 2 + 1` of them output `true`. -/
@[expose] def majorityTree {ι : Type*} {K : ℕ} (ts : Fin K → DecisionTree ι Bool) :
    DecisionTree ι Bool :=
  countTrueTree (List.ofFn ts) (K / 2 + 1) 0

/-- Evaluation of `majorityTree ts` returns `decide (K / 2 + 1 ≤ #{j | (ts j).eval f = true})`. -/
theorem eval_majorityTree {ι : Type*} {K : ℕ} (ts : Fin K → DecisionTree ι Bool) (f : ι → Bool) :
    (majorityTree ts).eval f = decide (K / 2 + 1 ≤ #{j : Fin K | (ts j).eval f = true}) := by
  simp only [majorityTree, eval_countTrueTree, Nat.zero_add]
  have hlen : ((List.ofFn ts).filter fun t => t.eval f).length =
      #{j : Fin K | (ts j).eval f = true} := by
    have hnd : ((List.finRange K).filter fun j => (ts j).eval f).Nodup :=
      (List.nodup_finRange K).filter _
    have hset : ((List.finRange K).filter fun j => (ts j).eval f).toFinset =
        univ.filter fun j : Fin K => (ts j).eval f = true := by
      ext j; simp
    rw [List.ofFn_eq_map, List.filter_map, List.length_map]
    change ((List.finRange K).filter fun j => (ts j).eval f).length = _
    rw [← hset, List.toFinset_card_of_nodup hnd]
  rw [hlen]

/-- If every component tree has depth at most `d`, then `(majorityTree ts).depth ≤ K * d`. -/
theorem depth_majorityTree_le {ι : Type*} {K d : ℕ} (ts : Fin K → DecisionTree ι Bool)
    (hd : ∀ j : Fin K, (ts j).depth ≤ d) :
    (majorityTree ts).depth ≤ K * d := by
  refine (depth_countTrueTree_le (List.ofFn ts) (K / 2 + 1) 0).trans ?_
  have hle : ∀ x ∈ (List.ofFn ts).map DecisionTree.depth, x ≤ d := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ht
    exact hd j
  have hsum := List.sum_le_length_nsmul ((List.ofFn ts).map DecisionTree.depth) d hle
  simpa [List.length_map, List.length_ofFn, smul_eq_mul] using hsum

/-! ### Part 2: Exponential Markov majority amplification and Yao averaging -/

/-- **General odd-trial majority amplification**: if a single trial errs (`P a`) with probability
at most `1 / 3`, then across `2 * m + 1` independent trials at least `m + 1` trials err with
probability at most `(2 / 3) * (8 / 9) ^ m`. -/
theorem majority_error_le {α : Type*} [Fintype α] (w : α → ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a : α, w a = 1) (P : α → Prop) [DecidablePred P]
    (hp : ∑ a : α, w a * (if P a then (1 : ℝ) else 0) ≤ 1 / 3) (m : ℕ) :
    ∑ τ : Fin (2 * m + 1) → α, (∏ j : Fin (2 * m + 1), w (τ j)) *
        (if m + 1 ≤ #{j : Fin (2 * m + 1) | P (τ j)} then (1 : ℝ) else 0) ≤
      (2 / 3 : ℝ) * (8 / 9 : ℝ) ^ m := by
  have hsingle : ∑ a : α, w a * (if P a then (2 : ℝ) else 1) ≤ 4 / 3 := by
    have hsplit : ∀ a : α, w a * (if P a then (2 : ℝ) else 1) =
        w a + w a * (if P a then (1 : ℝ) else 0) := fun a => by split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, hw1]
    linarith
  have hterm : ∀ τ : Fin (2 * m + 1) → α,
      (2 : ℝ) ^ (m + 1) * ((∏ j : Fin (2 * m + 1), w (τ j)) *
        (if m + 1 ≤ #{j : Fin (2 * m + 1) | P (τ j)} then (1 : ℝ) else 0)) ≤
      ∏ j : Fin (2 * m + 1), w (τ j) * (if P (τ j) then (2 : ℝ) else 1) := fun τ => by
    have hpeq : ∏ j : Fin (2 * m + 1), w (τ j) * (if P (τ j) then (2 : ℝ) else 1) =
        (∏ j : Fin (2 * m + 1), w (τ j)) * (2 : ℝ) ^ #{j : Fin (2 * m + 1) | P (τ j)} := by
      rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
        mul_one]
    rw [hpeq]
    have hw_nn : 0 ≤ ∏ j : Fin (2 * m + 1), w (τ j) := Finset.prod_nonneg fun j _ => hw0 (τ j)
    by_cases hmaj : m + 1 ≤ #{j : Fin (2 * m + 1) | P (τ j)}
    · rw [ite_eq_left hmaj, mul_one, mul_comm ((2 : ℝ) ^ (m + 1))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hmaj) hw_nn
    · rw [ite_eq_right hmaj, mul_zero, mul_zero]
      exact mul_nonneg hw_nn (by positivity)
  have hsum_le :
      (2 : ℝ) ^ (m + 1) * ∑ τ : Fin (2 * m + 1) → α, (∏ j : Fin (2 * m + 1), w (τ j)) *
          (if m + 1 ≤ #{j : Fin (2 * m + 1) | P (τ j)} then (1 : ℝ) else 0) ≤
        (4 / 3 : ℝ) ^ (2 * m + 1) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ τ : Fin (2 * m + 1) → α,
              ∏ j : Fin (2 * m + 1), w (τ j) * (if P (τ j) then (2 : ℝ) else 1) :=
            Finset.sum_le_sum fun τ _ => hterm τ
      _ = (∑ a : α, w a * (if P a then (2 : ℝ) else 1)) ^ (2 * m + 1) := by
            rw [← Fintype.prod_sum (fun (_ : Fin (2 * m + 1)) (a : α) =>
                w a * (if P a then (2 : ℝ) else 1)),
              Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (4 / 3 : ℝ) ^ (2 * m + 1) :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun a _ =>
              mul_nonneg (hw0 a) (by split_ifs <;> norm_num)) hsingle _
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
  rw [← le_div_iff₀' h2pos] at hsum_le
  refine hsum_le.trans_eq ?_
  have hpow : (4 / 3 : ℝ) ^ (2 * m + 1) = (4 / 3 : ℝ) * ((16 / 9 : ℝ) ^ m) := by
    rw [pow_succ', pow_mul]; norm_num
  rw [hpow, pow_succ', show (8 / 9 : ℝ) ^ m = (16 / 9 : ℝ) ^ m / (2 : ℝ) ^ m by
    rw [← div_pow]; norm_num]
  field_simp
  ring

/-- Explicit half-amplification parameter `m = 6 * (144 * ℓ + 6)` sufficient to drive two-sided
error below `noDistConst ℓ / 4`. -/
@[expose] def ampHalf (ℓ : ℕ) : ℕ := 6 * (144 * ℓ + 6)

/-- Number of independent majority trials `2 * ampHalf ℓ + 1`. -/
@[expose] def ampTrials (ℓ : ℕ) : ℕ := 2 * ampHalf ℓ + 1

/-- At `m = ampHalf ℓ`, the amplified error is at most `noDistConst ℓ / 4`. -/
theorem amp_error_le_noDistConst_div_four (ℓ : ℕ) :
    (2 / 3 : ℝ) * (8 / 9 : ℝ) ^ (ampHalf ℓ) ≤ noDistConst ℓ / 4 := by
  have h89 : (8 / 9 : ℝ) ^ 6 ≤ 1 / 2 := by norm_num
  have hpow : (8 / 9 : ℝ) ^ (ampHalf ℓ) ≤ (1 / 2 : ℝ) ^ (144 * ℓ + 6) := by
    rw [ampHalf, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h89 _
  calc (2 / 3 : ℝ) * (8 / 9 : ℝ) ^ (ampHalf ℓ)
      ≤ (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ (144 * ℓ + 6) :=
        mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = noDistConst ℓ / 4 := by
        unfold noDistConst
        rw [pow_add, one_div_pow, one_div_pow]
        norm_num
        ring

/-- Finite averaging lemma: if `W` is a probability distribution on a finite type `α` and
`c ≤ ∑ a, W a * f a`, then some `a : α` satisfies `c ≤ f a`. -/
theorem exists_ge_of_weighted_sum_ge {α : Type*} [Fintype α] {W f : α → ℝ} {c : ℝ}
    (hW0 : ∀ a, 0 ≤ W a) (hW1 : ∑ a : α, W a = 1) (havg : c ≤ ∑ a : α, W a * f a) :
    ∃ a : α, c ≤ f a := by
  by_contra! hlt
  have hpos : ∃ a : α, 0 < W a := by
    by_contra! hall
    have h0 : ∑ a : α, W a = 0 := Finset.sum_eq_zero fun a _ => le_antisymm (hall a) (hW0 a)
    linarith
  obtain ⟨a₀, ha₀⟩ := hpos
  have hstrict : ∑ a : α, W a * f a < ∑ a : α, W a * c :=
    Finset.sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left (hlt a).le (hW0 a))
      ⟨a₀, mem_univ _, mul_lt_mul_of_pos_left (hlt a₀) ha₀⟩
  rw [← Finset.sum_mul, hW1, one_mul] at hstrict
  linarith

/-- Majority amplification of a two-sided `RandomizedDecisionTree (BitString n) Bool` over
`ampTrials ℓ` independent draws: produces a product distribution over deterministic trees of depth
at most `ampTrials ℓ * μ.depth` accepting every monotone function with probability at least
`1 - noDistConst ℓ / 4` and accepting every `noDistConst ℓ`-far function with probability at most
`noDistConst ℓ / 4`. -/
theorem majority_amplified_bounds {n ℓ : ℕ} (μ : RandomizedDecisionTree (BitString n) Bool)
    (hcomplete : ∀ g : BitString n → Bool, Monotone g → μ.errorProb (fun _ => true) g ≤ 1 / 3)
    (hsound : ∀ f : BitString n → Bool, noDistConst ℓ ≤ relDistMonotone f →
      μ.errorProb (fun _ => false) f ≤ 1 / 3) :
    let Supp := {t : DecisionTree (BitString n) Bool // t ∈ μ.weights.support}
    let W : (Fin (ampTrials ℓ) → Supp) → ℝ := fun τ => ∏ j : Fin (ampTrials ℓ), μ.weights (τ j).val
    let treeOf : (Fin (ampTrials ℓ) → Supp) → DecisionTree (BitString n) Bool :=
      fun τ => majorityTree fun j => (τ j).val
    (∀ τ, 0 ≤ W τ) ∧ (∑ τ, W τ = 1) ∧ (∀ τ, (treeOf τ).depth ≤ ampTrials ℓ * μ.depth) ∧
    (∀ g : BitString n → Bool, Monotone g →
      1 - noDistConst ℓ / 4 ≤ ∑ τ, W τ * (if (treeOf τ).eval g = true then (1 : ℝ) else 0)) ∧
    (∀ f : BitString n → Bool, noDistConst ℓ ≤ relDistMonotone f →
      ∑ τ, W τ * (if (treeOf τ).eval f = true then (1 : ℝ) else 0) ≤ noDistConst ℓ / 4) := by
  classical
  dsimp only
  let Supp := {t : DecisionTree (BitString n) Bool // t ∈ μ.weights.support}
  let w : Supp → ℝ := fun t => μ.weights t.val
  have hw0 : ∀ t : Supp, 0 ≤ w t := fun t => μ.weights_nonneg t.val
  have hw1 : ∑ t : Supp, w t = 1 := by
    rw [Finset.univ_eq_attach,
      Finset.sum_attach (s := μ.weights.support) (f := fun t => μ.weights t)]
    simpa [Finsupp.sum] using μ.total
  have herr : ∀ (b : Bool) (h : BitString n → Bool),
      ∑ t : Supp, w t * (if t.val.eval h = b then (1 : ℝ) else 0) =
        μ.errorProb (fun _ => !b) h := fun b h => by
    rw [RandomizedDecisionTree.errorProb_eq_sum, Finsupp.sum, ← Finset.sum_attach μ.weights.support]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [w]; cases b <;> cases t.val.eval h <;> simp
  let m := ampHalf ℓ
  let K := ampTrials ℓ
  let W : (Fin K → Supp) → ℝ := fun τ => ∏ j : Fin K, w (τ j)
  have hW1 : ∑ τ : Fin K → Supp, W τ = 1 := by
    simp only [W]
    rw [← Fintype.prod_sum (fun (_ : Fin K) (t : Supp) => w t),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, hw1, one_pow]
  have hKhalf : K / 2 + 1 = m + 1 := by simp only [K, ampTrials, m]; omega
  refine ⟨fun τ => Finset.prod_nonneg fun j _ => hw0 (τ j), hW1, fun τ =>
    depth_majorityTree_le (fun j => (τ j).val) fun j =>
      RandomizedDecisionTree.depth_le_depth (τ j).property, fun g hg => ?_, fun f hf => ?_⟩
  · have hfail := majority_error_le w hw0 hw1 (fun t : Supp => t.val.eval g = false)
      (by simpa [Bool.not_false] using (herr false g).le.trans (hcomplete g hg)) m
    have hiff : ∀ τ : Fin K → Supp,
        ((majorityTree fun j => (τ j).val).eval g = false) ↔
          m + 1 ≤ #{j : Fin K | (τ j).val.eval g = false} := fun τ => by
      simp only [eval_majorityTree, decide_eq_false_iff_not, hKhalf]
      have hsum : #{j : Fin K | (τ j).val.eval g = true} +
          #{j : Fin K | (τ j).val.eval g = false} = 2 * m + 1 := by
        have := card_filter_add_card_filter_not (s := (univ : Finset (Fin K)))
          (fun j => (τ j).val.eval g = true)
        have hfl : (univ.filter fun j : Fin K => ¬ (τ j).val.eval g = true) =
            univ.filter fun j : Fin K => (τ j).val.eval g = false := by
          ext j; cases (τ j).val.eval g <;> simp
        rw [hfl, card_univ, Fintype.card_fin] at this
        simpa [K, ampTrials, m] using this
      omega
    have hcomp :
        (∑ τ : Fin K → Supp,
            W τ * (if (majorityTree fun j => (τ j).val).eval g = true then (1 : ℝ) else 0)) +
          (∑ τ : Fin K → Supp,
            W τ * (if (majorityTree fun j => (τ j).val).eval g = false then (1 : ℝ) else 0)) =
        1 := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ τ : Fin K → Supp,
          W τ * (if (majorityTree fun j => (τ j).val).eval g = true then (1 : ℝ) else 0) +
            W τ * (if (majorityTree fun j => (τ j).val).eval g = false then (1 : ℝ) else 0) =
          W τ := fun τ => by cases (majorityTree fun j => (τ j).val).eval g <;> simp
      simp_rw [hpt]; exact hW1
    have hle : ∑ τ : Fin K → Supp,
        W τ * (if (majorityTree fun j => (τ j).val).eval g = false then (1 : ℝ) else 0) ≤
        noDistConst ℓ / 4 := by
      have heq : (∑ τ : Fin K → Supp,
            W τ * (if (majorityTree fun j => (τ j).val).eval g = false then (1 : ℝ) else 0)) =
          ∑ τ : Fin K → Supp, W τ *
            (if m + 1 ≤ #{j : Fin K | (τ j).val.eval g = false} then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun τ _ => by rw [if_congr (hiff τ) rfl rfl]
      rw [heq]; exact hfail.trans (amp_error_le_noDistConst_div_four ℓ)
    linarith
  · have hfail := majority_error_le w hw0 hw1 (fun t : Supp => t.val.eval f = true)
      (by simpa [Bool.not_true] using (herr true f).le.trans (hsound f hf)) m
    have heq : (∑ τ : Fin K → Supp,
          W τ * (if (majorityTree fun j => (τ j).val).eval f = true then (1 : ℝ) else 0)) =
        ∑ τ : Fin K → Supp, W τ *
          (if m + 1 ≤ #{j : Fin K | (τ j).val.eval f = true} then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun τ _ => by simp only [eval_majorityTree, hKhalf, decide_eq_true_eq]
    rw [heq]; exact hfail.trans (amp_error_le_noDistConst_div_four ℓ)

/-- **Yao averaging after majority amplification**: any bounded-error two-sided adaptive
`RandomizedDecisionTree (BitString n) Bool` distinguishing monotone functions from
`noDistConst ℓ`-far functions yields a single deterministic `DecisionTree (BitString n) Bool` of
depth at most `ampTrials ℓ * μ.depth` achieving distinguishing advantage at least
`noDistConst ℓ / 2` between `D_yes` and `D_no`. -/
theorem exists_det_tree_advantage_ge {n ℓ : ℕ} (hn : 36 ≤ n)
    (μ : RandomizedDecisionTree (BitString n) Bool)
    (hcomplete : ∀ g : BitString n → Bool, Monotone g → μ.errorProb (fun _ => true) g ≤ 1 / 3)
    (hsound : ∀ f : BitString n → Bool, noDistConst ℓ ≤ relDistMonotone f →
      μ.errorProb (fun _ => false) f ≤ 1 / 3) :
    let r := Nat.sqrt n
    ∃ T : DecisionTree (BitString n) Bool, T.depth ≤ ampTrials ℓ * μ.depth ∧
      noDistConst ℓ / 2 ≤
        (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
            if T.eval (yesInstance M c) = true then (1 : ℝ) else 0) -
          (𝔼 M : MultiplexerTree n r ℓ, 𝔼 s : Fin n, 𝔼 b : LeafBits (2 ^ r) ℓ,
            if T.eval (noInstance M s b) = true then (1 : ℝ) else 0) := by
  classical
  dsimp only
  let r := Nat.sqrt n
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let Supp := {t : DecisionTree (BitString n) Bool // t ∈ μ.weights.support}
  let K := ampTrials ℓ
  let W : (Fin K → Supp) → ℝ := fun τ => ∏ j : Fin K, μ.weights (τ j).val
  let treeOf (τ : Fin K → Supp) : DecisionTree (BitString n) Bool :=
    majorityTree fun j => (τ j).val
  have ⟨hW0, hW1, hdepth, hmono_acc, hfar_acc⟩ := majority_amplified_bounds μ hcomplete hsound
  dsimp only at hW0 hW1 hdepth hmono_acc hfar_acc
  have hyes_avg : 1 - noDistConst ℓ / 4 ≤
      ∑ τ : Fin K → Supp, W τ *
        (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
          if (treeOf τ).eval (yesInstance M c) = true then (1 : ℝ) else 0) := by
    have hcomm : (∑ τ : Fin K → Supp, W τ *
          (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
            if (treeOf τ).eval (yesInstance M c) = true then (1 : ℝ) else 0)) =
        𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
          ∑ τ : Fin K → Supp, W τ *
            (if (treeOf τ).eval (yesInstance M c) = true then (1 : ℝ) else 0) := by
      simp_rw [Finset.mul_expect, ← Finset.expect_sum_comm]
    rw [hcomm]
    calc 1 - noDistConst ℓ / 4
        = 𝔼 _M : MultiplexerTree n r ℓ, 𝔼 _c : LeafBits (2 ^ r) ℓ, (1 - noDistConst ℓ / 4) := by
            simp
      _ ≤ _ := Finset.expect_le_expect fun M _ => Finset.expect_le_expect fun c _ =>
            hmono_acc (yesInstance M c) (monotone_yesInstance M c)
  have hno_avg :
      (∑ τ : Fin K → Supp, W τ *
          (𝔼 M : MultiplexerTree n r ℓ, 𝔼 s : Fin n, 𝔼 b : LeafBits (2 ^ r) ℓ,
            if (treeOf τ).eval (noInstance M s b) = true then (1 : ℝ) else 0)) ≤
        1 - 3 * noDistConst ℓ / 4 := by
    have hcomm : (∑ τ : Fin K → Supp, W τ *
          (𝔼 M : MultiplexerTree n r ℓ, 𝔼 s : Fin n, 𝔼 b : LeafBits (2 ^ r) ℓ,
            if (treeOf τ).eval (noInstance M s b) = true then (1 : ℝ) else 0)) =
        𝔼 M : MultiplexerTree n r ℓ, 𝔼 s : Fin n, 𝔼 b : LeafBits (2 ^ r) ℓ,
          ∑ τ : Fin K → Supp, W τ *
            (if (treeOf τ).eval (noInstance M s b) = true then (1 : ℝ) else 0) := by
      simp_rw [Finset.mul_expect, ← Finset.expect_sum_comm]
    rw [hcomm]
    have hpt : ∀ (M : MultiplexerTree n r ℓ) (s : Fin n) (b : LeafBits (2 ^ r) ℓ),
        (∑ τ : Fin K → Supp, W τ *
            (if (treeOf τ).eval (noInstance M s b) = true then (1 : ℝ) else 0)) ≤
          1 + noDistConst ℓ / 4 -
            if noDistConst ℓ ≤ relDistMonotone (noInstance M s b) then (1 : ℝ) else 0 := by
      intro M s b
      by_cases hf : noDistConst ℓ ≤ relDistMonotone (noInstance M s b)
      · rw [ite_eq_left hf]; linarith [hfar_acc (noInstance M s b) hf]
      · rw [ite_eq_right hf, sub_zero]
        have hle1 : ∑ τ : Fin K → Supp, W τ *
            (if (treeOf τ).eval (noInstance M s b) = true then (1 : ℝ) else 0) ≤ 1 := by
          calc _ ≤ ∑ τ : Fin K → Supp, W τ := Finset.sum_le_sum fun τ _ => by
                split_ifs <;> linarith [hW0 τ]
            _ = 1 := hW1
        linarith [noDistConst_pos ℓ]
    have hfar := prob_far_noInstance_ge (ℓ := ℓ) hn
    dsimp only at hfar
    calc _ ≤ 𝔼 M : MultiplexerTree n r ℓ, 𝔼 s : Fin n, 𝔼 b : LeafBits (2 ^ r) ℓ,
              (1 + noDistConst ℓ / 4 -
                if noDistConst ℓ ≤ relDistMonotone (noInstance M s b) then (1 : ℝ) else 0) :=
            Finset.expect_le_expect fun M _ => Finset.expect_le_expect fun s _ =>
              Finset.expect_le_expect fun b _ => hpt M s b
      _ = 1 + noDistConst ℓ / 4 -
            𝔼 M : MultiplexerTree n r ℓ, 𝔼 s : Fin n, 𝔼 b : LeafBits (2 ^ r) ℓ,
              if noDistConst ℓ ≤ relDistMonotone (noInstance M s b) then (1 : ℝ) else 0 := by
            simp_rw [Finset.expect_sub_distrib, Fintype.expect_const]
      _ ≤ 1 - 3 * noDistConst ℓ / 4 := by linarith
  have havg : noDistConst ℓ / 2 ≤ ∑ τ : Fin K → Supp, W τ *
      ((𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
          if (treeOf τ).eval (yesInstance M c) = true then (1 : ℝ) else 0) -
        (𝔼 M : MultiplexerTree n r ℓ, 𝔼 s : Fin n, 𝔼 b : LeafBits (2 ^ r) ℓ,
          if (treeOf τ).eval (noInstance M s b) = true then (1 : ℝ) else 0)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]; linarith
  obtain ⟨τ, hτ⟩ := exists_ge_of_weighted_sum_ge hW0 hW1 havg
  exact ⟨treeOf τ, hdepth τ, hτ⟩

/-! ### Part 3: Elementary polylog-vs-polynomial dominance lemmas -/

/-- Elementary `ℕ` exponential dominance: `B * (s + 1) ≤ 2 ^ s` for all `s ≥ 2 * B + 2`. -/
theorem mul_succ_le_two_pow {B s : ℕ} (hs : 2 * B + 2 ≤ s) : B * (s + 1) ≤ 2 ^ s := by
  have hbase : ∀ b : ℕ, b * (2 * b + 3) ≤ 2 ^ (2 * b + 2) := fun b => by
    induction b with
    | zero => simp
    | succ b ih =>
      have h4 : 2 ^ (2 * (b + 1) + 2) = 4 * 2 ^ (2 * b + 2) := by
        rw [show 2 * (b + 1) + 2 = (2 * b + 2) + 2 by omega, pow_add]; ring
      rw [h4]
      rcases eq_or_ne b 0 with rfl | hb
      · norm_num
      · have hb1 : 1 ≤ b := by omega
        nlinarith
  obtain ⟨d, rfl⟩ : ∃ d, s = (2 * B + 2) + d := ⟨s - (2 * B + 2), by omega⟩
  induction d with
  | zero => simpa using hbase B
  | succ d ih =>
    calc B * (2 * B + 2 + (d + 1) + 1)
        ≤ 2 * (B * (2 * B + 2 + d + 1)) := by nlinarith
      _ ≤ 2 * 2 ^ (2 * B + 2 + d) := Nat.mul_le_mul_left 2 (ih (by omega))
      _ = 2 ^ (2 * B + 2 + (d + 1)) := by
          rw [show 2 * B + 2 + (d + 1) = (2 * B + 2 + d) + 1 by omega, pow_succ']

/-- Elementary `ℕ` polynomial-vs-exponential dominance: for all `A` and `p ≥ 1`, eventually
`A * (m + 1) ^ p ≤ 2 ^ m`. -/
theorem exists_mul_pow_le_two_pow (A : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    ∃ M : ℕ, ∀ m ≥ M, A * (m + 1) ^ p ≤ 2 ^ m := by
  let B := A + 2 * p + 1
  refine ⟨2 * p * (2 * B + 2), fun m hm => ?_⟩
  set s := m / (2 * p)
  have hs : 2 * B + 2 ≤ s := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact hm)
  have hBs : B * (s + 1) ≤ 2 ^ s := mul_succ_le_two_pow hs
  have hm_lt : m + 1 ≤ 2 * p * (s + 1) := by
    have hlt := Nat.lt_div_mul_add (a := m) (b := 2 * p) (by omega)
    dsimp only [s] at hlt ⊢
    calc m + 1 ≤ m / (2 * p) * (2 * p) + 2 * p := hlt
      _ = 2 * p * (m / (2 * p) + 1) := by ring
  have hm_le : m + 1 ≤ 2 ^ s :=
    hm_lt.trans ((Nat.mul_le_mul_right (s + 1) (by omega : 2 * p ≤ B)).trans hBs)
  have hA_le : A ≤ (2 ^ s) ^ p := by
    have h1 : A ≤ 2 ^ s :=
      (calc A ≤ B * 1 := by dsimp only [B]; omega
        _ ≤ B * (s + 1) := Nat.mul_le_mul_left B (by omega)).trans hBs
    exact h1.trans (Nat.le_self_pow (by omega) (2 ^ s))
  calc A * (m + 1) ^ p
      ≤ (2 ^ s) ^ p * (2 ^ s) ^ p := Nat.mul_le_mul hA_le (Nat.pow_le_pow_left hm_le p)
    _ = 2 ^ (2 * p * s) := by rw [← pow_mul, ← pow_add, show s * p + s * p = 2 * p * s by ring]
    _ ≤ 2 ^ m := Nat.pow_le_pow_right Nat.two_pos (Nat.mul_div_le m (2 * p))

/-- For any positive real `C` and `δ`, eventually `(Nat.log 2 n + 1 : ℝ) ≤ C * n ^ δ`. -/
theorem exists_log_le_mul_rpow {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, (Nat.log 2 n + 1 : ℝ) ≤ C * (n : ℝ) ^ δ := by
  let p : ℕ := Nat.ceil (1 / δ) + 1
  have hp1 : 1 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hinv_le : (1 : ℝ) / (p : ℝ) ≤ δ := by
    rw [div_le_iff₀ hp_pos]
    have hc : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil _
    have h1 : 1 / δ ≤ (p : ℝ) := hc.trans (by push_cast [p]; linarith)
    linarith [(div_le_iff₀ hδ).1 h1]
  let A : ℕ := Nat.ceil (C⁻¹ ^ p) + 1
  obtain ⟨M, hM⟩ := exists_mul_pow_le_two_pow A hp1
  refine ⟨max 2 (2 ^ M), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hm_ge : M ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).2 ((le_max_right _ _).trans hn)
  have hpow_nat : A * (Nat.log 2 n + 1) ^ p ≤ n :=
    (hM (Nat.log 2 n) hm_ge).trans (Nat.pow_log_le_self 2 (by omega))
  have hpow_real : (A : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ p ≤ (n : ℝ) := by
    exact_mod_cast hpow_nat
  have hCinv : C⁻¹ ^ p ≤ (A : ℝ) := (Nat.le_ceil _).trans (by push_cast [A]; linarith)
  have hbase : ((Nat.log 2 n + 1 : ℝ) / C) ^ p ≤ (n : ℝ) := by
    rw [div_eq_mul_inv, mul_pow, mul_comm]
    calc C⁻¹ ^ p * (Nat.log 2 n + 1 : ℝ) ^ p
        ≤ (A : ℝ) * (Nat.log 2 n + 1 : ℝ) ^ p := mul_le_mul_of_nonneg_right hCinv (by positivity)
      _ ≤ (n : ℝ) := by simpa [Nat.cast_add, Nat.cast_one] using hpow_real
  have hroot : (Nat.log 2 n + 1 : ℝ) / C ≤ (n : ℝ) ^ ((1 : ℝ) / (p : ℝ)) := by
    have hr := Real.rpow_le_rpow (by positivity) hbase (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))
    rw [← Real.rpow_natCast ((Nat.log 2 n + 1 : ℝ) / C) p, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hr
    exact hr
  have hrpow : (n : ℝ) ^ ((1 : ℝ) / (p : ℝ)) ≤ (n : ℝ) ^ δ :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hinv_le
  linarith [(div_le_iff₀ hC).1 (hroot.trans hrpow)]

/-! ### Part 4: Algebraic bounds for the two advantage terms and main lower bounds -/

/-- Algebraic bound on Term 1 (the dangerous-set fraction) in `adaptive_tree_advantage_le`. -/
theorem dangerous_set_term_le {n ℓ q : ℕ} {ε C' : ℝ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (hC'pos : 0 < C') (h2C'le1 : 2 * C' ≤ 1) (hC'def : C' = ε / ((4 : ℝ) ^ (2 * ℓ - 1) * 4096))
    (hq_real : (q : ℝ) ≤
      C' * (n : ℝ) ^ ((1 / 2 : ℝ) - 1 / (4 * (ℓ : ℝ) + 2)) / (Nat.log 2 n + 1 : ℝ)) :
    let r := Nat.sqrt n
    let t := 4 * (Nat.log 2 n + 1)
    ((4 : ℝ) ^ (2 * ℓ - 1) * ((64 * r * t : ℕ) : ℝ) *
      (2 * (q : ℝ)) ^ (1 + 1 / (2 * (ℓ : ℝ)))) / (n : ℝ) ≤ ε / 8 := by
  dsimp only
  let r := Nat.sqrt n
  let t := 4 * (Nat.log 2 n + 1)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hr_le : (r : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq : ((r : ℕ) : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) := by
      exact_mod_cast (by simpa [sq] using Nat.sqrt_le n : r ^ 2 ≤ n)
    have hr := Real.rpow_le_rpow (by positivity) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hr
    norm_num at hr; exact hr
  set β : ℝ := 1 + 1 / (2 * (ℓ : ℝ))
  have hβ1 : 1 ≤ β := by
    have : (0 : ℝ) ≤ 1 / (2 * (ℓ : ℝ)) := by positivity
    linarith
  have hexp_prod : ((1 / 2 : ℝ) - 1 / (4 * (ℓ : ℝ) + 2)) * β = 1 / 2 := by
    dsimp only [β]
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
    field_simp; ring
  have h2q_le : 2 * (q : ℝ) ≤
      (2 * C') * ((n : ℝ) ^ ((1 / 2 : ℝ) - 1 / (4 * (ℓ : ℝ) + 2))) / (Nat.log 2 n + 1 : ℝ) :=
    calc 2 * (q : ℝ)
        ≤ 2 * (C' * (n : ℝ) ^ ((1 / 2 : ℝ) - 1 / (4 * (ℓ : ℝ) + 2)) / (Nat.log 2 n + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hq_real (by norm_num)
      _ = (2 * C') * ((n : ℝ) ^ ((1 / 2 : ℝ) - 1 / (4 * (ℓ : ℝ) + 2))) / (Nat.log 2 n + 1 : ℝ) := by
          ring
  have hLge1 : (1 : ℝ) ≤ (Nat.log 2 n + 1 : ℝ) := by
    have : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
    linarith
  have h2q_rpow : (2 * (q : ℝ)) ^ β ≤
      (2 * C') * (n : ℝ) ^ (1 / 2 : ℝ) / (Nat.log 2 n + 1 : ℝ) := by
    have hC'β : (2 * C') ^ β ≤ 2 * C' := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (by positivity) h2C'le1 hβ1
    have hLβ : (Nat.log 2 n + 1 : ℝ) ≤ (Nat.log 2 n + 1 : ℝ) ^ β := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hLge1 hβ1
    calc (2 * (q : ℝ)) ^ β
        ≤ ((2 * C') * ((n : ℝ) ^ ((1 / 2 : ℝ) - 1 / (4 * (ℓ : ℝ) + 2))) /
            (Nat.log 2 n + 1 : ℝ)) ^ β :=
          Real.rpow_le_rpow (by positivity) h2q_le (by positivity)
      _ = (2 * C') ^ β * (n : ℝ) ^ (1 / 2 : ℝ) / (Nat.log 2 n + 1 : ℝ) ^ β := by
          rw [Real.div_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul (by positivity), hexp_prod]
      _ ≤ (2 * C') * (n : ℝ) ^ (1 / 2 : ℝ) / (Nat.log 2 n + 1 : ℝ) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right hC'β (by positivity)) (by positivity) hLβ
  have hrn_half : (r : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) :=
    calc (r : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)
        ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hr_le (by positivity)
      _ = (n : ℝ) := by rw [← Real.rpow_add hnpos]; norm_num
  have hcast : ((64 * r * t : ℕ) : ℝ) = 256 * (r : ℝ) * (Nat.log 2 n + 1 : ℝ) := by
    push_cast [t]; ring
  rw [hcast]
  calc ((4 : ℝ) ^ (2 * ℓ - 1) * (256 * (r : ℝ) * (Nat.log 2 n + 1 : ℝ)) *
          (2 * (q : ℝ)) ^ β) / (n : ℝ)
      ≤ ((4 : ℝ) ^ (2 * ℓ - 1) * (256 * (r : ℝ) * (Nat.log 2 n + 1 : ℝ)) *
          ((2 * C') * (n : ℝ) ^ (1 / 2 : ℝ) / (Nat.log 2 n + 1 : ℝ))) / (n : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left h2q_rpow (by positivity)) (by positivity)
    _ = (4 : ℝ) ^ (2 * ℓ - 1) * (512 * C') * ((r : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ)) := by
        have hLpos : (Nat.log 2 n + 1 : ℝ) ≠ 0 := by positivity
        field_simp; ring
    _ ≤ (4 : ℝ) ^ (2 * ℓ - 1) * (512 * C') * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one hnpos).2 hrn_half) (by positivity)
    _ = ε / 8 := by rw [hC'def]; field_simp; ring

/-- Algebraic bound on Term 2 (the bad-outcome probability) in `adaptive_tree_advantage_le`. -/
theorem bad_outcome_term_le {n ℓ q : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hε : 0 < ε)
    (hq : q ≤ Nat.sqrt n) (hN2 : 4 * (2 * ℓ + 1 : ℝ) / ε ≤ (n : ℝ)) :
    let t := 4 * (Nat.log 2 n + 1)
    (((2 * ℓ + 1) * q ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ t ≤ ε / 4 := by
  dsimp only
  let t := 4 * (Nat.log 2 n + 1)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_lt_pow : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hn4_le : (n : ℝ) ^ 4 ≤ (2 : ℝ) ^ t := by
    have : n ^ 4 ≤ 2 ^ t := by
      rw [show t = (Nat.log 2 n + 1) * 4 by omega, pow_mul]
      exact Nat.pow_le_pow_left hn_lt_pow.le 4
    exact_mod_cast this
  have hq2_le : (q : ℝ) ^ 2 ≤ (n : ℝ) := by
    have : q ^ 2 ≤ n :=
      (Nat.pow_le_pow_left hq 2).trans (by simpa [sq] using Nat.sqrt_le n)
    exact_mod_cast this
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_le_n3 : (n : ℝ) ≤ (n : ℝ) ^ 3 :=
    calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (n : ℝ) ^ 3 := pow_le_pow_right₀ hn_ge1 (by decide)
  calc (((2 * ℓ + 1) * q ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ t
      ≤ ((2 * ℓ + 1 : ℝ) * (n : ℝ)) / (n : ℝ) ^ 4 := by
        push_cast
        exact div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hq2_le (by positivity)) (by positivity) hn4_le
    _ = (2 * ℓ + 1 : ℝ) / (n : ℝ) ^ 3 := by field_simp
    _ ≤ (2 * ℓ + 1 : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hnpos hn_le_n3
    _ ≤ ε / 4 := by
        rw [div_le_iff₀ hnpos]
        linarith [(div_le_iff₀ hε).1 hN2]

/-- **Theorem 17** ([Chen et al., Section 4][ChenChenCuiPiresStockwell2025]): for every fixed level
`ℓ ≥ 1`, there exist `ε, C > 0` and `N₀ : ℕ` such that for all `n ≥ N₀`, every two-sided adaptive
`RandomizedDecisionTree (BitString n) Bool` distinguishing monotone functions from `ε`-far
functions makes at least `C * n ^ (1 / 2 - 1 / (4 * ℓ + 2)) / (Nat.log 2 n + 1)` queries. -/
theorem adaptive_monotonicity_lower_fixedLevel {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ (ε C : ℝ) (N₀ : ℕ), 0 < ε ∧ 0 < C ∧
      ∀ n ≥ N₀, ∀ μ : RandomizedDecisionTree (BitString n) Bool,
        (∀ g : BitString n → Bool, Monotone g → μ.errorProb (fun _ => true) g ≤ 1 / 3) →
        (∀ f : BitString n → Bool, ε ≤ relDistMonotone f →
          μ.errorProb (fun _ => false) f ≤ 1 / 3) →
        C * (n : ℝ) ^ ((1 / 2 : ℝ) - 1 / (4 * (ℓ : ℝ) + 2)) / (Nat.log 2 n + 1 : ℝ) ≤
          (μ.depth : ℝ) := by
  let ε := noDistConst ℓ
  have hε : 0 < ε := noDistConst_pos ℓ
  let C' : ℝ := ε / ((4 : ℝ) ^ (2 * ℓ - 1) * 4096)
  have hC'pos : 0 < C' := by positivity
  have hC'4 : C' ≤ 1 / 4 := by
    have hε1 : ε ≤ 1 / 24 := by
      unfold ε noDistConst
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (144 * ℓ) := one_le_pow₀ (by norm_num)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h4ge : (1 : ℝ) ≤ (4 : ℝ) ^ (2 * ℓ - 1) := one_le_pow₀ (by norm_num)
    have : C' ≤ 1 / (24 * 4096) := by
      unfold C'; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 24 * ε ≤ 1 := by linarith
      nlinarith
    linarith
  let K := ampTrials ℓ
  have hKpos : (0 : ℝ) < (K : ℝ) := by unfold K ampTrials; positivity
  let C : ℝ := C' / (K : ℝ)
  obtain ⟨N₁, hN₁⟩ := exists_log_le_mul_rpow (C := (1 : ℝ) / 16) (δ := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)
  let N₂ := Nat.ceil ((4 * (2 * ℓ + 1 : ℝ)) / ε) + 36
  refine ⟨ε, C, max (max N₁ N₂) 64, hε, by positivity, fun n hn μ hcomplete hsound => ?_⟩
  have hn36 : 36 ≤ n := by omega
  have hn64 : 64 ≤ n := (le_max_right _ _).trans hn
  have hnN1 : N₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hnN2 : N₂ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  by_contra hlt
  push Not at hlt
  obtain ⟨T, hTd, hadv⟩ := exists_det_tree_advantage_ge (ℓ := ℓ) hn36 μ hcomplete hsound
  let r := Nat.sqrt n
  let q := K * μ.depth
  let t := 4 * (Nat.log 2 n + 1)
  have h8r : 8 ≤ r := Nat.le_sqrt.2 (by omega)
  have hr_ge : (n : ℝ) ^ (1 / 2 : ℝ) < (r : ℝ) + 1 := by
    have hsq : (n : ℝ) < ((r + 1 : ℕ) : ℝ) ^ (2 : ℕ) := by
      exact_mod_cast (by simpa [sq] using Nat.lt_succ_sqrt n : n < (r + 1) ^ 2)
    have hr := Real.rpow_lt_rpow (by positivity) hsq (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hr
    norm_num at hr; simpa [Nat.cast_add, Nat.cast_one] using hr
  have htr : t ≤ r / 2 := by
    have hlog := hN₁ n hnN1
    have ht_real : (t : ℝ) = 4 * (Nat.log 2 n + 1 : ℝ) := by push_cast [t]; ring
    have : 4 * t ≤ r + 1 := by
      have : (4 * t : ℝ) ≤ (r : ℝ) + 1 := by linarith
      exact_mod_cast this
    omega
  have hq_real : (q : ℝ) ≤
      C' * (n : ℝ) ^ ((1 / 2 : ℝ) - 1 / (4 * (ℓ : ℝ) + 2)) / (Nat.log 2 n + 1 : ℝ) := by
    have hq_eq : (q : ℝ) = (K : ℝ) * (μ.depth : ℝ) := by push_cast [q]; ring
    rw [hq_eq]
    calc (K : ℝ) * (μ.depth : ℝ)
        ≤ (K : ℝ) * (C * (n : ℝ) ^ ((1 / 2 : ℝ) - 1 / (4 * (ℓ : ℝ) + 2)) /
            (Nat.log 2 n + 1 : ℝ)) := mul_le_mul_of_nonneg_left hlt.le hKpos.le
      _ = C' * (n : ℝ) ^ ((1 / 2 : ℝ) - 1 / (4 * (ℓ : ℝ) + 2)) / (Nat.log 2 n + 1 : ℝ) := by
          unfold C; field_simp
  have hq_le_r : q ≤ r / 2 := by
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hexp_le : (1 / 2 : ℝ) - 1 / (4 * (ℓ : ℝ) + 2) ≤ 1 / 2 := by
      have : (0 : ℝ) < 4 * (ℓ : ℝ) + 2 := by positivity
      linarith [div_pos one_pos this]
    have h1log : (1 : ℝ) ≤ (Nat.log 2 n + 1 : ℝ) := by
      have : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
      linarith
    have hq4 : (q : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) / 4 :=
      calc (q : ℝ)
          ≤ C' * (n : ℝ) ^ (1 / 2 : ℝ) / 1 :=
            hq_real.trans (div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le) hC'pos.le)
              zero_lt_one h1log)
        _ = C' * (n : ℝ) ^ (1 / 2 : ℝ) := div_one _
        _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hC'4 (Real.rpow_nonneg (by positivity) _)
        _ = (n : ℝ) ^ (1 / 2 : ℝ) / 4 := by ring
    have : 4 * q ≤ r + 1 := by
      have : (4 * q : ℝ) ≤ (r : ℝ) + 1 := by linarith
      exact_mod_cast this
    omega
  have hub := adaptive_tree_advantage_le (n := n) (ℓ := ℓ) (t := t) (q := q)
    (by omega) hℓ (by omega) htr hq_le_r T hTd
  have hterm1 := dangerous_set_term_le (by omega : 1 ≤ n) hℓ hC'pos (by linarith) rfl hq_real
  have hN2_bound : 4 * (2 * ℓ + 1 : ℝ) / ε ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil ((4 * (2 * ℓ + 1 : ℝ)) / ε) ≤ n))
  have hterm2 := bad_outcome_term_le (by omega : 1 ≤ n) hε (by omega : q ≤ r) hN2_bound
  dsimp only at hadv hub hterm1 hterm2
  linarith

/-- **Theorem 1** ([Chen et al., Section 1][ChenChenCuiPiresStockwell2025]): for every `c > 0`,
there exist a constant distance parameter `ε > 0` and threshold `N₀ : ℕ` such that for all
`n ≥ N₀`, every adaptive two-sided `RandomizedDecisionTree (BitString n) Bool` accepting monotone
functions with probability `≥ 2 / 3` and rejecting `ε`-far functions with probability `≥ 2 / 3`
has query complexity at least `n ^ (1 / 2 - c)`. -/
theorem adaptive_monotonicity_nearSqrt_lower {c : ℝ} (hc : 0 < c) :
    ∃ (ε : ℝ) (N₀ : ℕ), 0 < ε ∧
      ∀ n ≥ N₀, ∀ μ : RandomizedDecisionTree (BitString n) Bool,
        (∀ g : BitString n → Bool, Monotone g → μ.errorProb (fun _ => true) g ≤ 1 / 3) →
        (∀ f : BitString n → Bool, ε ≤ relDistMonotone f →
          μ.errorProb (fun _ => false) f ≤ 1 / 3) →
        (n : ℝ) ^ ((1 / 2 : ℝ) - c) ≤ (μ.depth : ℝ) := by
  let ℓ : ℕ := Nat.ceil (1 / (2 * c)) + 1
  have hℓ : 1 ≤ ℓ := by omega
  have hgap : 0 < c - 1 / (4 * (ℓ : ℝ) + 2) := by
    have hc1 : 1 / (2 * c) ≤ (Nat.ceil (1 / (2 * c)) : ℝ) := Nat.le_ceil _
    have hℓ_gt : 1 / (2 * c) < (ℓ : ℝ) := by push_cast [ℓ]; linarith
    have h1 : 1 < 2 * c * (ℓ : ℝ) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * c)).1 hℓ_gt
      linarith
    have h2 : 1 / (4 * (ℓ : ℝ) + 2) < c := by
      rw [div_lt_iff₀ (by positivity)]
      have : 0 < 2 * c := by positivity
      nlinarith
    linarith
  obtain ⟨ε, C, N₁, hε, hC, hfixed⟩ := adaptive_monotonicity_lower_fixedLevel hℓ
  obtain ⟨N₂, hN₂⟩ := exists_log_le_mul_rpow hC hgap
  refine ⟨ε, max (max N₁ N₂) 1, hε, fun n hn μ hcomplete hsound => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hnN1 : N₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hnN2 : N₂ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hlb := hfixed n hnN1 μ hcomplete hsound
  have hlog := hN₂ n hnN2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hstep : (n : ℝ) ^ ((1 / 2 : ℝ) - c) ≤
      C * (n : ℝ) ^ ((1 / 2 : ℝ) - 1 / (4 * (ℓ : ℝ) + 2)) / (Nat.log 2 n + 1 : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    calc (n : ℝ) ^ ((1 / 2 : ℝ) - c) * (Nat.log 2 n + 1 : ℝ)
        ≤ (n : ℝ) ^ ((1 / 2 : ℝ) - c) * (C * (n : ℝ) ^ (c - 1 / (4 * (ℓ : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = C * ((n : ℝ) ^ ((1 / 2 : ℝ) - c) * (n : ℝ) ^ (c - 1 / (4 * (ℓ : ℝ) + 2))) := by ring
      _ = C * (n : ℝ) ^ ((1 / 2 : ℝ) - 1 / (4 * (ℓ : ℝ) + 2)) := by
          rw [← Real.rpow_add hn_pos]; congr 2; ring
  exact hstep.trans hlb

/-- **Non-adaptive `PCP.LocalTest` corollary**: for every `c > 0`, there exist `ε > 0` and `N₀ : ℕ`
such that for all `n ≥ N₀`, every non-adaptive Boolean `PCP.LocalTest` on `BitString n` accepting
monotone functions with probability `≥ 2 / 3` and `ε`-far functions with probability `≤ 1 / 3`
has query complexity `(n : ℝ) ^ (1 / 2 - c) ≤ Fintype.card Q`. -/
theorem nonadaptive_localTest_monotonicity_nearSqrt_lower {c : ℝ} (hc : 0 < c) :
    ∃ (ε : ℝ) (N₀ : ℕ), 0 < ε ∧
      ∀ n ≥ N₀, ∀ {R Q : Type*} [Fintype R] [Nonempty R] [Fintype Q]
        (T : PCP.LocalTest (BitString n) R Q Bool),
        (∀ g : BitString n → Bool, Monotone g → (2 / 3 : ℝ) ≤ T.acceptProb g) →
        (∀ f : BitString n → Bool, ε ≤ relDistMonotone f → T.acceptProb f ≤ 1 / 3) →
        (n : ℝ) ^ ((1 / 2 : ℝ) - c) ≤ (Fintype.card Q : ℝ) := by
  classical
  obtain ⟨ε, N₀, hε, hadapt⟩ := adaptive_monotonicity_nearSqrt_lower hc
  refine ⟨ε, N₀, hε, fun n hn R Q _ _ _ T hcomplete hsound => ?_⟩
  let _ : FinEnum Q := FinEnum.ofEquiv (Fin (Fintype.card Q)) (Fintype.equivFin Q)
  have hRpos : (0 : ℝ) < (Fintype.card R : ℝ) := by exact_mod_cast Fintype.card_pos (α := R)
  let μR : StdSimplex ℝ R := StdSimplex.ofFintype (fun _ => (Fintype.card R : ℝ)⁻¹)
    (fun _ => by positivity) (by simp [hRpos.ne'])
  let μ : RandomizedDecisionTree (BitString n) Bool :=
    StdSimplex.map (fun r => T.decisionTree r) μR
  have hdepth : μ.depth ≤ Fintype.card Q := by
    rw [RandomizedDecisionTree.depth_le_iff]
    intro t ht
    obtain ⟨r, -, rfl⟩ := StdSimplex.exists_of_mem_support_map ht
    exact (T.depth_decisionTree_le r).trans_eq FinEnum.card_eq_fintypeCard
  have herr_true : ∀ g : BitString n → Bool,
      μ.errorProb (fun _ => true) g ≤ 1 - T.acceptProb g := fun g => by
    have hmap := StdSimplex.errorProb_map_le (fun r : R => (T.decisionTree r).eval g = true)
      (fun t : DecisionTree (BitString n) Bool => t.eval g = true) (fun r => T.decisionTree r) μR
      (fun _ h => h)
    refine hmap.trans_eq ?_
    rw [StdSimplex.errorProb_eq_sum, T.acceptProb_eq_expect_decisionTree g,
      Fintype.expect_eq_sum_div_card, Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
    simp only [μR, StdSimplex.weights_ofFintype]
    have hsum : (∑ r : R, (Fintype.card R : ℝ)⁻¹ *
          if (T.decisionTree r).eval g = true then (0 : ℝ) else 1) +
        (∑ r : R, if (T.decisionTree r).eval g = true then (1 : ℝ) else 0) /
          (Fintype.card R : ℝ) = 1 := by
      rw [div_eq_inv_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      have hpt : ∀ r : R,
          (Fintype.card R : ℝ)⁻¹ * (if (T.decisionTree r).eval g = true then (0 : ℝ) else 1) +
            (Fintype.card R : ℝ)⁻¹ * (if (T.decisionTree r).eval g = true then (1 : ℝ) else 0) =
          (Fintype.card R : ℝ)⁻¹ := fun r => by split_ifs <;> ring
      simp_rw [hpt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hRpos.ne']
    linarith
  have herr_false : ∀ f : BitString n → Bool,
      μ.errorProb (fun _ => false) f ≤ T.acceptProb f := fun f => by
    have hmap := StdSimplex.errorProb_map_le (fun r : R => (T.decisionTree r).eval f = false)
      (fun t : DecisionTree (BitString n) Bool => t.eval f = false) (fun r => T.decisionTree r) μR
      (fun _ h => h)
    refine hmap.trans_eq ?_
    rw [StdSimplex.errorProb_eq_sum, T.acceptProb_eq_expect_decisionTree f,
      Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum,
      Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
    simp only [μR, StdSimplex.weights_ofFintype]
    refine Finset.sum_congr rfl fun r _ => ?_
    cases (T.decisionTree r).eval f <;> simp
  have hlb := hadapt n hn μ (fun g hg => (herr_true g).trans (by linarith [hcomplete g hg]))
    (fun f hf => (herr_false f).trans (hsound f hf))
  exact hlb.trans (by exact_mod_cast hdepth)

/-! ### Inline executable check and non-vacuity witness -/

private example :
    let ts : Fin 3 → DecisionTree (BitString 2) Bool :=
      ![.node ![false, false] (.leaf false) (.leaf true),
        .node ![true, false] (.leaf false) (.leaf true),
        .node ![true, true] (.leaf false) (.leaf true)]
    (majorityTree ts).eval (fun x => x 0) = true ∧
    (majorityTree ts).eval (fun _ => false) = false ∧
    (majorityTree ts).depth ≤ 3 := by
  decide

private example (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : RandomizedDecisionTree (BitString n) Bool,
      (∀ g : BitString n → Bool, Monotone g → μ.errorProb (fun _ => true) g ≤ 1 / 3) ∧
      (∀ f : BitString n → Bool, ε ≤ relDistMonotone f →
        μ.errorProb (fun _ => false) f ≤ 1 / 3) := by
  classical
  let allPts : List (BitString n) := (Finset.univ : Finset (BitString n)).toList
  let T : DecisionTree (BitString n) Bool :=
    DecisionTree.queryAll (fun f => decide (Monotone f)) allPts fun _ => false
  have heval : ∀ f : BitString n → Bool, T.eval f = decide (Monotone f) := fun f => by
    have hfun : (fun x => if x ∈ allPts then f x else false) = f :=
      funext fun x => by simp [allPts]
    dsimp only [T]
    rw [DecisionTree.eval_queryAll, hfun]
  let μ : RandomizedDecisionTree (BitString n) Bool := StdSimplex.single T
  refine ⟨μ, fun g hg => ?_, fun f hf => ?_⟩
  · have h0 : μ.errorProb (fun _ => true) g = 0 :=
      StdSimplex.errorProb_single_of_pos (by simp [heval g, hg])
    linarith
  · have hnot : ¬ Monotone f := fun hm => by
      have h0 : relDistMonotone f = 0 := relDistMonotone_of_monotone hm
      linarith
    have h0 : μ.errorProb (fun _ => false) f = 0 :=
      StdSimplex.errorProb_single_of_pos (by simp [heval f, hnot])
    linarith

end Cslib.BitString.NearSqrtMono
