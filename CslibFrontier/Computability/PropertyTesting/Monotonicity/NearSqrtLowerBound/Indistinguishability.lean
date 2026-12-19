/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.DecisionTree.Leaves
public import CslibFrontier.Computability.PropertyTesting.Monotonicity.NearSqrtLowerBound.Outcome
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Sqrt
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive Indistinguishability for Multilevel Talagrand Functions (`arXiv:2511.04558`)

This module formalizes Section 4.2 and the main adaptive indistinguishability bound of Chen, Chen,
Cui, Pires, and Stockwell [ChenChenCuiPiresStockwell2025], building on the stronger-oracle outcomes,
dangerous-set bounds, and safe likelihood ratios in `Outcome.lean`.

## Proof overview

1. **Bipartite double-counting ratio bound (Section 4.2, Claim 28):**
   A pure-`ℕ` double-counting argument (`card_avoid_delta_le`) shows that avoiding a subset
   `Δ ⊆ A` of size `≥ 16 * r * t` while still falsifying all `R` (`|R| ≤ r / 2`) shrinks the number
   of valid `r`-tuples by at least `2 ^ t`.
2. **Middle-band pruning and prefix execution (`pruneToMiddleBand`, `runPrefix`):**
   Any deterministic `DecisionTree (BitString n) Bool` can be pruned to middle-band queries without
   increasing depth or changing evaluation on any multilevel Talagrand function
   (`eval_pruneToMiddleBand_eq`).
3. **Single-step and multi-step bad-outcome probability (Lemmas 27 and 20):**
   At each step `k < q`, turning bad from a good outcome forces activation of some edge in a
   candidate set of size at most `(2 * ℓ + 1) * |Q|` (`exists_activated_cand_of_not_good`), each of
   probability at most `2 ^ (-t)` via Claim 28 (`prob_consistent_and_edgeActivated_le`), giving
   `step_bad_prob_le` (Lemma 27) and `prob_not_good_finalOutcome_le` (Lemma 20).
4. **Main adaptive indistinguishability bound (`adaptive_tree_advantage_le`):**
   Combining the good-accepting outcome partition (`goodAcc_outcome_sum_bounds`), Lemma 15
   (`yes_sub_no_consistent_le`), Lemma 19 (`card_totalDangerousSet_le_of_good`), and Lemma 20 yields
   a closed-form non-asymptotic upper bound on the distinguishing advantage of any adaptive
   deterministic `DecisionTree (BitString n) Bool` of depth at most `q`.

## Main definitions

* `Cslib.BitString.NearSqrtMono.pruneToMiddleBand`: middle-band pruning of a decision tree.
* `Cslib.BitString.NearSqrtMono.runPrefix`: `k`-step prefix trace of a decision tree on an oracle.

## Main results

* `Cslib.BitString.NearSqrtMono.card_avoid_delta_le`: Claim 28 bipartite double-counting ratio.
* `Cslib.BitString.NearSqrtMono.step_bad_prob_le`: Lemma 27 single-step bad-outcome bound.
* `Cslib.BitString.NearSqrtMono.prob_not_good_finalOutcome_le`: Lemma 20 bad-outcome whp bound.
* `Cslib.BitString.NearSqrtMono.adaptive_tree_advantage_le`: closed-form adaptive distinguishing
  advantage bound between `D_yes` and `D_no`.

## References

* [M. Chen, X. Chen, H. Cui, W. Pires, and J. Stockwell, *Boolean Function Monotonicity Testing
  Requires (Almost) `n ^ (1 / 2)` Queries*][ChenChenCuiPiresStockwell2025]
-/

public section

namespace Cslib.BitString.NearSqrtMono

open Finset Function
open scoped BigOperators

/-! ### Part 1: Bipartite double-counting ratio bound (Section 4.2, Claim 28) -/

/-- Elementary binomial lower bound: for `t ≤ m`, `m ^ t ≤ t ^ t * m.choose t`. -/
theorem pow_le_pow_mul_choose {m t : ℕ} (ht : t ≤ m) :
    m ^ t ≤ t ^ t * m.choose t := by
  have hfact_pos : 0 < t.factorial := Nat.factorial_pos t
  refine Nat.le_of_mul_le_mul_right ?_ hfact_pos
  have hdesc : ∀ k ≤ t, m ^ k * ∏ i ∈ range k, (t - i) ≤ t ^ k * ∏ i ∈ range k, (m - i) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [pow_succ, pow_succ, Finset.prod_range_succ, Finset.prod_range_succ]
      have hterm : m * (t - k) ≤ t * (m - k) := by
        have hkt : k ≤ t := by omega
        have hkm : k ≤ m := by omega
        zify [hkt, hkm]
        nlinarith
      calc m ^ k * m * ((∏ i ∈ range k, (t - i)) * (t - k))
          = (m ^ k * ∏ i ∈ range k, (t - i)) * (m * (t - k)) := by ring
        _ ≤ (t ^ k * ∏ i ∈ range k, (m - i)) * (t * (m - k)) :=
            Nat.mul_le_mul (ih (by omega)) hterm
        _ = t ^ k * t * ((∏ i ∈ range k, (m - i)) * (m - k)) := by ring
  have hprod_t : ∏ i ∈ range t, (t - i) = t.factorial := by
    rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
  have hprod_m : ∏ i ∈ range t, (m - i) = m.choose t * t.factorial := by
    rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  have h := hdesc t le_rfl
  rw [hprod_t, hprod_m] at h
  linarith

/-- Upper degree bound in the Claim 28 bipartite graph: each `v' ∈ U'` with exactly `t` coordinates
in `Δ` agrees outside `Δ` with at most `n ^ t` tuples in `V`. -/
theorem card_avoid_delta_graph_upper {n r t : ℕ} (Δ : Finset (Fin n))
    (U' V : Finset (Fin r → Fin n))
    (hU' : ∀ v' ∈ U', #{m : Fin r | v' m ∈ Δ} = t) :
    #{p ∈ U' ×ˢ V | ∀ m : Fin r, p.1 m ∉ Δ → p.1 m = p.2 m} ≤ #U' * n ^ t := by
  classical
  have hdeg_up : ∀ v' ∈ U', #{v ∈ V | ∀ m : Fin r, v' m ∉ Δ → v' m = v m} ≤ n ^ t := by
    intro v' hv'
    set S : Finset (Fin r) := univ.filter fun m => v' m ∈ Δ
    have hScard : #S = t := hU' v' hv'
    have hinj : Set.InjOn (fun (v : Fin r → Fin n) (m : S) => v m.val)
        (V.filter fun v => ∀ m : Fin r, v' m ∉ Δ → v' m = v m) := by
      intro v₁ hv₁ v₂ hv₂ heq
      funext m
      by_cases hm : v' m ∈ Δ
      · exact congrFun heq ⟨m, mem_filter.2 ⟨mem_univ m, hm⟩⟩
      · exact ((mem_filter.1 (mem_coe.1 hv₁)).2 m hm).symm.trans
          ((mem_filter.1 (mem_coe.1 hv₂)).2 m hm)
    calc #{v ∈ V | ∀ m : Fin r, v' m ∉ Δ → v' m = v m}
        ≤ #(univ : Finset (S → Fin n)) :=
          card_le_card_of_injOn (fun v m => v m.val) (fun _ _ => mem_univ _) hinj
      _ = n ^ t := by simp [Fintype.card_fin, hScard]
  calc #{p ∈ U' ×ˢ V | ∀ m : Fin r, p.1 m ∉ Δ → p.1 m = p.2 m}
      = ∑ v' ∈ U', #{v ∈ V | ∀ m : Fin r, v' m ∉ Δ → v' m = v m} := by
        simp_rw [card_filter, Finset.sum_product]
    _ ≤ ∑ _v' ∈ U', n ^ t := Finset.sum_le_sum hdeg_up
    _ = #U' * n ^ t := by rw [Finset.sum_const, smul_eq_mul]

/-- Lower degree bound in the Claim 28 bipartite graph: each tuple `v ∈ V` avoiding `Δ` has at least
`(r / 2).choose t * #Δ ^ t` neighbors in `U'` obtained by overwriting `t` non-witness slots with
coordinates from `Δ`. -/
theorem card_avoid_delta_deg_lower {n r t : ℕ} (hr : 1 ≤ r) (b : Bool)
    (A Δ : Finset (Fin n)) (hΔA : Δ ⊆ A) (R : Finset (BitString n)) (hR : #R ≤ r / 2)
    {v : Fin r → Fin n} (hvA : ∀ m, v m ∈ A \ Δ) (hvR : ∀ z ∈ R, ∃ m, z (v m) ≠ b) :
    let U' : Finset (Fin r → Fin n) := univ.filter fun u =>
      ((∀ m, u m ∈ A) ∧ ∀ z ∈ R, ∃ m, z (u m) ≠ b) ∧ #{m : Fin r | u m ∈ Δ} = t
    (r / 2).choose t * #Δ ^ t ≤ #{v' ∈ U' | ∀ m : Fin r, v' m ∉ Δ → v' m = v m} := by
  classical
  dsimp only
  let wit : BitString n → Fin r := fun z =>
    if hz : z ∈ R then (hvR z hz).choose else ⟨0, hr⟩
  let W : Finset (Fin r) := R.image wit
  have hW_card : #W ≤ r / 2 := card_image_le.trans hR
  let free : Finset (Fin r) := univ \ W
  have hfree_card : r / 2 ≤ #free := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  let Pairs := (free.powersetCard t).sigma fun T =>
    (univ : Finset (T → {i : Fin n // i ∈ Δ}))
  let build : (Σ T : Finset (Fin r), T → {i : Fin n // i ∈ Δ}) → (Fin r → Fin n) :=
    fun p m => if hm : m ∈ p.1 then (p.2 ⟨m, hm⟩).val else v m
  have hdom_of : ∀ (T : Finset (Fin r)) (g : T → {i : Fin n // i ∈ Δ}),
      univ.filter (fun m : Fin r => build ⟨T, g⟩ m ∈ Δ) = T := fun T g => by
    ext m
    simp only [mem_filter, mem_univ, true_and, build]
    by_cases hm : m ∈ T
    · simp [hm, (g ⟨m, hm⟩).property]
    · simp [hm, (mem_sdiff.1 (hvA m)).2]
  have hmap : ∀ p ∈ Pairs,
      build p ∈ (univ.filter fun u : Fin r → Fin n =>
        ((∀ m, u m ∈ A) ∧ ∀ z ∈ R, ∃ m, z (u m) ≠ b) ∧ #{m : Fin r | u m ∈ Δ} = t).filter
        fun v' => ∀ m : Fin r, v' m ∉ Δ → v' m = v m := by
    intro ⟨T, g⟩ hp
    obtain ⟨hTsub, hTcard⟩ := mem_powersetCard.1 (mem_sigma.1 hp).1
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ⟨⟨fun m => ?_, fun z hz => ?_⟩,
      by rw [hdom_of T g, hTcard]⟩⟩, fun m hm => ?_⟩
    · dsimp only [build]
      split_ifs with h
      · exact hΔA (g ⟨m, h⟩).property
      · exact (mem_sdiff.1 (hvA m)).1
    · refine ⟨wit z, ?_⟩
      have hwT : wit z ∉ T := fun ht => (mem_sdiff.1 (hTsub ht)).2 (mem_image.2 ⟨z, hz, rfl⟩)
      have hbw : build ⟨T, g⟩ (wit z) = v (wit z) := by simp [build, hwT]
      rw [hbw]
      simpa [wit, dite_eq_left hz] using (hvR z hz).choose_spec
    · by_cases h : m ∈ T
      · simp only [build, dite_eq_left h] at hm
        exact absurd (g ⟨m, h⟩).property hm
      · simp only [build, dite_eq_right h]
  have hinj : Set.InjOn build Pairs := by
    intro ⟨T₁, g₁⟩ _ ⟨T₂, g₂⟩ _ heq
    have hTeq : T₁ = T₂ := by rw [← hdom_of T₁ g₁, ← hdom_of T₂ g₂, heq]
    subst hTeq
    congr 1
    funext ⟨m, hm⟩
    have hm_eq := congrFun heq m
    simp only [build, dite_eq_left hm] at hm_eq
    exact Subtype.ext hm_eq
  have hPairs_card : #Pairs = (#free).choose t * #Δ ^ t := by
    rw [card_sigma]
    calc ∑ T ∈ free.powersetCard t, #(univ : Finset (T → {i : Fin n // i ∈ Δ}))
        = ∑ _T ∈ free.powersetCard t, #Δ ^ t := Finset.sum_congr rfl fun T hT => by
          simp [Fintype.card_coe, (mem_powersetCard.1 hT).2]
      _ = (#free).choose t * #Δ ^ t := by rw [Finset.sum_const, card_powersetCard, smul_eq_mul]
  calc (r / 2).choose t * #Δ ^ t
      ≤ (#free).choose t * #Δ ^ t := Nat.mul_le_mul_right _ (Nat.choose_le_choose t hfree_card)
    _ = #Pairs := hPairs_card.symm
    _ ≤ _ := card_le_card_of_injOn build (fun p hp => hmap p (mem_coe.1 hp)) hinj

/-- **Claim 28** ([Chen et al., Section 4.2][ChenChenCuiPiresStockwell2025]): avoiding a subset
`Δ ⊆ A` of size `≥ 16 * r * t` while falsifying every string in `R` (`#R ≤ r / 2`) shrinks the
number of valid `r`-tuples by a factor of at least `2 ^ t`. -/
theorem card_avoid_delta_le {n r t : ℕ} (hr : 4 ≤ r) (hrn : n < (r + 1) ^ 2)
    (ht1 : 1 ≤ t) (htr : t ≤ r / 2) (b : Bool)
    (A Δ : Finset (Fin n)) (hΔA : Δ ⊆ A) (hΔ : 16 * r * t ≤ #Δ)
    (R : Finset (BitString n)) (hR : #R ≤ r / 2) :
    2 ^ t * #{v : Fin r → Fin n | (∀ m, v m ∈ A \ Δ) ∧ ∀ z ∈ R, ∃ m, z (v m) ≠ b} ≤
      #{v : Fin r → Fin n | (∀ m, v m ∈ A) ∧ ∀ z ∈ R, ∃ m, z (v m) ≠ b} := by
  classical
  let U : Finset (Fin r → Fin n) :=
    univ.filter fun v => (∀ m, v m ∈ A) ∧ ∀ z ∈ R, ∃ m, z (v m) ≠ b
  let V : Finset (Fin r → Fin n) :=
    univ.filter fun v => (∀ m, v m ∈ A \ Δ) ∧ ∀ z ∈ R, ∃ m, z (v m) ≠ b
  let U' : Finset (Fin r → Fin n) :=
    univ.filter fun u => ((∀ m, u m ∈ A) ∧ ∀ z ∈ R, ∃ m, z (u m) ≠ b) ∧ #{m : Fin r | u m ∈ Δ} = t
  let G : Finset ((Fin r → Fin n) × (Fin r → Fin n)) :=
    (U' ×ˢ V).filter fun p => ∀ m : Fin r, p.1 m ∉ Δ → p.1 m = p.2 m
  have hG_upper : #G ≤ #U' * n ^ t :=
    card_avoid_delta_graph_upper Δ U' V fun v' hv' => (mem_filter.1 hv').2.2
  have hG_lower : #V * ((r / 2).choose t * #Δ ^ t) ≤ #G :=
    calc #V * ((r / 2).choose t * #Δ ^ t)
        = ∑ _v ∈ V, (r / 2).choose t * #Δ ^ t := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ V, #{v' ∈ U' | ∀ m : Fin r, v' m ∉ Δ → v' m = v m} :=
          Finset.sum_le_sum fun v hv => by
            obtain ⟨hvA, hvR⟩ := (mem_filter.1 hv).2
            exact card_avoid_delta_deg_lower (by omega) b A Δ hΔA R hR hvA hvR
      _ = #G := by simp_rw [G, card_filter, Finset.sum_product_right]
  have hU'_le : #U' ≤ #U :=
    card_le_card fun u hu => mem_filter.2 ⟨mem_univ u, (mem_filter.1 hu).2.1⟩
  have hdouble : #V * ((r / 2).choose t * #Δ ^ t) ≤ #U * n ^ t :=
    hG_lower.trans (hG_upper.trans (Nat.mul_le_mul_right _ hU'_le))
  have h2n_le : 2 * n ≤ (r / 2) * (16 * r) := by
    have h1 : r - 1 ≤ 2 * (r / 2) := by omega
    have h2 : 2 * (r + 1) ^ 2 ≤ 8 * (r - 1) * r := by
      have : (r - 1) + 1 = r := by omega
      nlinarith
    have h3 : 8 * (r - 1) * r ≤ (r / 2) * (16 * r) := by nlinarith
    omega
  have hmain : (2 * n) ^ t * t ^ t * #V ≤ n ^ t * t ^ t * #U :=
    calc (2 * n) ^ t * t ^ t * #V
        ≤ ((r / 2) * (16 * r)) ^ t * t ^ t * #V :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2n_le t))
      _ = (r / 2) ^ t * (16 * r * t) ^ t * #V := by ring
      _ ≤ (t ^ t * (r / 2).choose t) * #Δ ^ t * #V :=
          Nat.mul_le_mul_right _
            (Nat.mul_le_mul (pow_le_pow_mul_choose htr) (Nat.pow_le_pow_left hΔ t))
      _ = t ^ t * (#V * ((r / 2).choose t * #Δ ^ t)) := by ring
      _ ≤ t ^ t * (#U * n ^ t) := Nat.mul_le_mul_left _ hdouble
      _ = n ^ t * t ^ t * #U := by ring
  have hΔn : #Δ ≤ n := (card_le_univ Δ).trans_eq (Fintype.card_fin n)
  have hnpos : 0 < n := by nlinarith
  have hnt_pos : 0 < n ^ t * t ^ t := Nat.mul_pos (Nat.pow_pos hnpos) (Nat.pow_pos (by omega))
  refine Nat.le_of_mul_le_mul_right ?_ hnt_pos
  calc 2 ^ t * #V * (n ^ t * t ^ t) = (2 * n) ^ t * t ^ t * #V := by rw [mul_pow]; ring
    _ ≤ n ^ t * t ^ t * #U := hmain
    _ = #U * (n ^ t * t ^ t) := by ring

/-! ### Part 2: Middle-band pruning and prefix traces -/

/-- Prune a decision tree on `BitString n` by hardcoding outputs outside the middle band
`[n / 2 - r, n / 2 + r]` (`true` above, `false` below). -/
@[expose] def pruneToMiddleBand (n r : ℕ) :
    DecisionTree (BitString n) Bool → DecisionTree (BitString n) Bool
  | .leaf b => .leaf b
  | .node x t₀ t₁ =>
    if n / 2 + r < weight x then pruneToMiddleBand n r t₁
    else if weight x < n / 2 - r then pruneToMiddleBand n r t₀
    else .node x (pruneToMiddleBand n r t₀) (pruneToMiddleBand n r t₁)

/-- Pruning never increases decision tree depth. -/
theorem depth_pruneToMiddleBand_le (n r : ℕ) (T : DecisionTree (BitString n) Bool) :
    (pruneToMiddleBand n r T).depth ≤ T.depth := by
  induction T with
  | leaf b => exact le_rfl
  | node x t₀ t₁ ih₀ ih₁ =>
    simp only [pruneToMiddleBand, DecisionTree.depth_node]
    split_ifs
    · exact ih₁.trans ((le_max_right _ _).trans (Nat.le_succ _))
    · exact ih₀.trans ((le_max_left _ _).trans (Nat.le_succ _))
    · simp only [DecisionTree.depth_node]
      exact Nat.add_le_add_right (max_le_max ih₀ ih₁) 1

/-- Every query remaining in `pruneToMiddleBand n r T` lies in `inMiddleBand n r`. -/
theorem inMiddleBand_of_mem_allQueries_prune (n r : ℕ) (T : DecisionTree (BitString n) Bool) :
    ∀ x ∈ (pruneToMiddleBand n r T).allQueries, inMiddleBand n r x := by
  induction T with
  | leaf b => simp [pruneToMiddleBand, DecisionTree.allQueries]
  | node y t₀ t₁ ih₀ ih₁ =>
    simp only [pruneToMiddleBand]
    split_ifs with h1 h2
    · exact ih₁
    · exact ih₀
    · intro x hx
      simp only [DecisionTree.allQueries, mem_insert, mem_union] at hx
      rcases hx with rfl | hx0 | hx1
      · exact ⟨by omega, by omega⟩
      · exact ih₀ x hx0
      · exact ih₁ x hx1

/-- Pruning preserves evaluation on every multilevel Talagrand function `multilevelTalagrand`. -/
theorem eval_pruneToMiddleBand_eq {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ)
    (H : LeafId (2 ^ r) ℓ → BitString n → Bool) (T : DecisionTree (BitString n) Bool) :
    (pruneToMiddleBand n r T).eval (multilevelTalagrand M H) =
      T.eval (multilevelTalagrand M H) := by
  induction T with
  | leaf b => rfl
  | node x t₀ t₁ ih₀ ih₁ =>
    simp only [pruneToMiddleBand, DecisionTree.eval_node]
    split_ifs with h1 h2
    · rw [multilevelTalagrand_of_gt M H h1, Bool.cond_true, ih₁]
    · rw [multilevelTalagrand_of_lt M H h2, Bool.cond_false, ih₀]
    · simp only [DecisionTree.eval_node]
      cases multilevelTalagrand M H x <;> simp [ih₀, ih₁]

/-- Run `k` steps of a deterministic decision tree `T` on oracle `f`, returning the set of queried
points so far together with the remaining subtree. -/
@[expose] def runPrefix {n : ℕ} : ℕ → DecisionTree (BitString n) Bool → (BitString n → Bool) →
    Finset (BitString n) × DecisionTree (BitString n) Bool
  | 0, T, _ => (∅, T)
  | _ + 1, .leaf b, _ => (∅, .leaf b)
  | k + 1, .node x t₀ t₁, f =>
    let res := runPrefix k (cond (f x) t₁ t₀) f
    (insert x res.1, res.2)

/-- All queries visited or remaining in `runPrefix k T f` belong to `T.allQueries`. -/
theorem runPrefix_subset_allQueries {n : ℕ} :
    ∀ (k : ℕ) (T : DecisionTree (BitString n) Bool) (f : BitString n → Bool),
      (runPrefix k T f).1 ⊆ T.allQueries ∧ (runPrefix k T f).2.allQueries ⊆ T.allQueries
  | 0, _, _ => ⟨empty_subset _, subset_rfl⟩
  | _ + 1, .leaf _, _ => ⟨empty_subset _, subset_rfl⟩
  | k + 1, .node x t₀ t₁, f => by
    simp only [runPrefix, DecisionTree.allQueries]
    cases f x <;> simp only [Bool.cond_false, Bool.cond_true]
    · have ih := runPrefix_subset_allQueries k t₀ f
      exact ⟨insert_subset_insert x (ih.1.trans subset_union_left),
        ih.2.trans (subset_union_left.trans (subset_insert x _))⟩
    · have ih := runPrefix_subset_allQueries k t₁ f
      exact ⟨insert_subset_insert x (ih.1.trans subset_union_right),
        ih.2.trans (subset_union_right.trans (subset_insert x _))⟩

/-- `runPrefix k T f` makes at most `min k T.depth` queries. -/
theorem card_runPrefix_le {n : ℕ} :
    ∀ (k : ℕ) (T : DecisionTree (BitString n) Bool) (f : BitString n → Bool),
      #(runPrefix k T f).1 ≤ k ∧ #(runPrefix k T f).1 ≤ T.depth
  | 0, _, _ => ⟨le_rfl, Nat.zero_le _⟩
  | _ + 1, .leaf _, _ => ⟨Nat.zero_le _, le_rfl⟩
  | k + 1, .node x t₀ t₁, f => by
    simp only [runPrefix, DecisionTree.depth_node]
    cases f x <;> simp only [Bool.cond_false, Bool.cond_true]
    · have ih := card_runPrefix_le k t₀ f
      exact ⟨(card_insert_le _ _).trans (Nat.add_le_add_right ih.1 1),
        (card_insert_le _ _).trans (Nat.add_le_add_right (ih.2.trans (le_max_left _ _)) 1)⟩
    · have ih := card_runPrefix_le k t₁ f
      exact ⟨(card_insert_le _ _).trans (Nat.add_le_add_right ih.1 1),
        (card_insert_le _ _).trans (Nat.add_le_add_right (ih.2.trans (le_max_right _ _)) 1)⟩

/-- Agreement on the first `k` queries implies identical `runPrefix k` trace and subtree. -/
theorem runPrefix_eq_of_agree {n : ℕ} :
    ∀ (k : ℕ) (T : DecisionTree (BitString n) Bool) {f g : BitString n → Bool},
      (∀ x ∈ (runPrefix k T f).1, g x = f x) → runPrefix k T g = runPrefix k T f
  | 0, _, _, _, _ => rfl
  | _ + 1, .leaf _, _, _, _ => rfl
  | k + 1, .node x t₀ t₁, f, g, h => by
    simp only [runPrefix] at h ⊢
    have hx : g x = f x := h x (mem_insert_self x _)
    rw [hx]
    have hrest : ∀ y ∈ (runPrefix k (cond (f x) t₁ t₀) f).1, g y = f y :=
      fun y hy => h y (mem_insert_of_mem hy)
    rw [runPrefix_eq_of_agree k (cond (f x) t₁ t₀) hrest]

/-- Running at least `T.depth` steps visits all of `T.queries f` and reaches `.leaf (T.eval f)`. -/
theorem runPrefix_of_depth_le {n : ℕ} :
    ∀ (k : ℕ) (T : DecisionTree (BitString n) Bool) (f : BitString n → Bool),
      T.depth ≤ k → (runPrefix k T f).1 = T.queries f ∧ (runPrefix k T f).2 = .leaf (T.eval f)
  | k, .leaf b, _, _ => by cases k <;> simp [runPrefix, DecisionTree.queries, DecisionTree.eval]
  | 0, .node _ _ _, _, h => by simp [DecisionTree.depth_node] at h
  | k + 1, .node x t₀ t₁, f, h => by
    simp only [DecisionTree.depth_node] at h
    simp only [runPrefix, DecisionTree.queries_node, DecisionTree.eval_node]
    cases hfx : f x <;> simp only [Bool.cond_false, Bool.cond_true]
    · have ih := runPrefix_of_depth_le k t₀ f
        (le_trans (le_max_left _ _) (Nat.le_of_succ_le_succ h))
      exact ⟨congrArg (insert x) ih.1, ih.2⟩
    · have ih := runPrefix_of_depth_le k t₁ f
        (le_trans (le_max_right _ _) (Nat.le_of_succ_le_succ h))
      exact ⟨congrArg (insert x) ih.1, ih.2⟩

/-- One-step query update for `runPrefix`: at step `k + 1`, either the remaining subtree is a leaf
(no new query) or a node `x` (inserting `x`). -/
theorem runPrefix_succ_queries {n : ℕ} :
    ∀ (k : ℕ) (T : DecisionTree (BitString n) Bool) (f : BitString n → Bool),
      (runPrefix (k + 1) T f).1 =
        match (runPrefix k T f).2 with
        | .leaf _ => (runPrefix k T f).1
        | .node x _ _ => insert x (runPrefix k T f).1
  | 0, .leaf _, _ => rfl
  | 0, .node _ _ _, _ => rfl
  | _ + 1, .leaf _, _ => rfl
  | k + 1, .node y t₀ t₁, f => by
    simp only [runPrefix]
    have ih := runPrefix_succ_queries k (cond (f y) t₁ t₀) f
    rw [ih]
    cases (runPrefix k (cond (f y) t₁ t₀) f).2 with
    | leaf b => rfl
    | node x s₀ s₁ => exact insert_comm y x _

/-! ### Part 3: Single-step and multi-step bad-outcome bounds (Lemmas 27 and 20) -/

/-- Deterministic necessity for Lemma 27: if `(M, yesLeafFn c)` is consistent with a good outcome
`O` on `Q` (`r ≤ K'`) and inserting middle-band query `x` makes the outcome bad, then `x` activates
some edge `e` with nonempty `O.posSet e` where `x` eliminates at least `K'` common coordinates. -/
theorem exists_activated_cand_of_not_good {n r ℓ K' : ℕ} (hℓ : 1 ≤ ℓ) (hrK : r ≤ K')
    {M M₀ : MultiplexerTree n r ℓ} {c c₀ : LeafBits (2 ^ r) ℓ} {Q : Finset (BitString n)}
    (hgood : IsGoodOutcome hℓ K' (outcomeOf hℓ M₀ (yesLeafFn c₀) Q))
    {x : BitString n} (hx_mid : inMiddleBand n r x)
    (hcon : outcomeConsistent hℓ M (yesLeafFn c) (outcomeOf hℓ M₀ (yesLeafFn c₀) Q))
    (hbad : ¬ IsGoodOutcome hℓ K' (outcomeOf hℓ M (yesLeafFn c) (insert x Q))) :
    let O := outcomeOf hℓ M₀ (yesLeafFn c₀) Q
    ∃ e : EdgeId (2 ^ r) ℓ, (O.posSet e).Nonempty ∧
      K' ≤ #{i ∈ commonCoords (O.posSet e) (targetBit e.1.val) | x i ≠ targetBit e.1.val} ∧
      edgeActivated M e x := by
  classical
  dsimp only
  set O := outcomeOf hℓ M₀ (yesLeafFn c₀) Q
  have hOeq : outcomeOf hℓ M (yesLeafFn c) Q = O :=
    (outcomeOf_eq_iff_consistent hℓ M M₀ (yesLeafFn c) (yesLeafFn c₀) Q).2 hcon
  have hleaf_const : ∀ u : LeafId (2 ^ r) ℓ,
      ∀ a ∈ (outcomeOf hℓ M (yesLeafFn c) (insert x Q)).posSet (leafEdge hℓ u),
      ∀ b ∈ (outcomeOf hℓ M (yesLeafFn c) (insert x Q)).posSet (leafEdge hℓ u),
        (outcomeOf hℓ M (yesLeafFn c) (insert x Q)).leafVal u a =
          (outcomeOf hℓ M (yesLeafFn c) (insert x Q)).leafVal u b := fun u a ha b hb => by
    have ha' := mem_filter.1 ha
    have hb' := mem_filter.1 hb
    simp only [outcomeOf, ha'.1, ha'.2, hb'.1, hb'.2, and_self, ↓reduceIte, yesLeafFn_apply]
  have hnot1 : ¬ ∀ e : EdgeId (2 ^ r) ℓ,
      ((outcomeOf hℓ M (yesLeafFn c) (insert x Q)).posSet e).Nonempty →
        n / 2 ≤ #(commonCoords ((outcomeOf hℓ M (yesLeafFn c) (insert x Q)).posSet e)
          (targetBit e.1.val)) +
          #((outcomeOf hℓ M (yesLeafFn c) (insert x Q)).posSet e) * K' :=
    fun h => hbad ⟨h, hleaf_const⟩
  push Not at hnot1
  obtain ⟨e, hne', hlt⟩ := hnot1
  have hpos_ins : (outcomeOf hℓ M (yesLeafFn c) (insert x Q)).posSet e =
      if pointPos M x e then insert x (O.posSet e) else O.posSet e := by
    have hPe : (outcomeOf hℓ M (yesLeafFn c) Q).posSet e = O.posSet e :=
      congrFun (congrArg QueryOutcome.posSet hOeq) e
    rw [← hPe]
    ext y
    simp only [outcomeOf, mem_filter, mem_insert]
    by_cases hpx : pointPos M x e
    · simp only [hpx, ↓reduceIte, mem_insert, mem_filter]
      exact ⟨fun ⟨hy, hp⟩ => hy.elim (fun h => Or.inl h) (fun h => Or.inr ⟨h, hp⟩),
        fun h => h.elim (fun hy => ⟨Or.inl hy, hy ▸ hpx⟩) (fun ⟨hy, hp⟩ => ⟨Or.inr hy, hp⟩)⟩
    · simp only [hpx, ↓reduceIte, mem_filter]
      exact ⟨fun ⟨hy, hp⟩ => ⟨hy.elim (fun h => absurd (h ▸ hp) hpx) id, hp⟩,
        fun ⟨hy, hp⟩ => ⟨Or.inr hy, hp⟩⟩
  by_cases hpx : pointPos M x e
  · rw [ite_eq_left hpx] at hpos_ins
    by_cases hneO : (O.posSet e).Nonempty
    · by_cases hxO : x ∈ O.posSet e
      · rw [insert_eq_of_mem hxO] at hpos_ins
        rw [hpos_ins] at hlt
        exact absurd (hgood.1 e hneO) (not_le_of_gt hlt)
      · refine ⟨e, hneO, ?_, (pointPos_neg_sound M x).1 e hpx⟩
        have hgeO := hgood.1 e hneO
        have hA_eq : commonCoords (insert x (O.posSet e)) (targetBit e.1.val) =
            commonCoords (O.posSet e) (targetBit e.1.val) \
              (commonCoords (O.posSet e) (targetBit e.1.val)).filter
                (fun i => x i ≠ targetBit e.1.val) := by
          ext i
          simp only [commonCoords, mem_sdiff, mem_filter, mem_univ, true_and, mem_insert]
          refine ⟨fun h => ⟨fun y hy => h y (Or.inr hy), fun ⟨_, hne⟩ => hne (h x (Or.inl rfl))⟩,
            fun ⟨h1, h2⟩ y hy => hy.elim (fun hyx => ?_) (h1 y)⟩
          subst hyx
          by_contra hne
          exact h2 ⟨h1, hne⟩
        have hcard_ins : #(insert x (O.posSet e)) = #(O.posSet e) + 1 := card_insert_of_notMem hxO
        have hcard_A : #(commonCoords (insert x (O.posSet e)) (targetBit e.1.val)) +
            #{i ∈ commonCoords (O.posSet e) (targetBit e.1.val) | x i ≠ targetBit e.1.val} =
            #(commonCoords (O.posSet e) (targetBit e.1.val)) := by
          rw [hA_eq]
          finset_card [commonCoords (O.posSet e) (targetBit e.1.val),
            (commonCoords (O.posSet e) (targetBit e.1.val)).filter
              (fun i => x i ≠ targetBit e.1.val)]
        have hmul : (#(O.posSet e) + 1) * K' = #(O.posSet e) * K' + K' := by ring
        rw [hpos_ins, hcard_ins, hmul] at hlt
        omega
    · rw [not_nonempty_iff_eq_empty] at hneO
      rw [hpos_ins, hneO, insert_empty_eq, card_singleton, one_mul] at hlt
      have hcount : n / 2 - r ≤ #(commonCoords {x} (targetBit e.1.val)) := by
        have heq : commonCoords {x} (targetBit e.1.val) =
            univ.filter fun i : Fin n => x i = targetBit e.1.val := by
          ext i
          simp [commonCoords]
        rw [heq]
        cases targetBit e.1.val
        · rw [card_filter_eq_false_eq_card_sub_weight, Fintype.card_fin]
          have := hx_mid.2
          omega
        · exact hx_mid.1
      omega
  · rw [ite_eq_right hpx] at hpos_ins
    rw [hpos_ins] at hne' hlt
    exact absurd (hgood.1 e hne') (not_le_of_gt hlt)

open scoped Classical in
/-- Single-edge ratio bound from Claim 28 (`card_avoid_delta_le`): among uniformly random edge
labels `v : Fin r → Fin n` consistent with `O` at edge `e`, at most a `1 / 2 ^ t` fraction also
activate `e` on `x` whenever `x` removes at least `16 * r * t` common coordinates. -/
theorem expect_edgeLabelConsistent_and_activated_le {n r ℓ t : ℕ} (hr : 4 ≤ r)
    (hrn : n < (r + 1) ^ 2) (ht1 : 1 ≤ t) (htr : t ≤ r / 2)
    (O : QueryOutcome n r ℓ) (e : EdgeId (2 ^ r) ℓ) (hR : #(O.negSet e) ≤ r / 2)
    {x : BitString n}
    (hΔcard : 16 * r * t ≤
      #{i ∈ commonCoords (O.posSet e) (targetBit e.1.val) | x i ≠ targetBit e.1.val}) :
    (𝔼 v : Fin r → Fin n,
        if edgeLabelConsistent e v O ∧ ∀ m, x (v m) = targetBit e.1.val then (1 : ℝ) else 0) ≤
      (1 / (2 : ℝ) ^ t) *
        (𝔼 v : Fin r → Fin n, if edgeLabelConsistent e v O then (1 : ℝ) else 0) := by
  let A := commonCoords (O.posSet e) (targetBit e.1.val)
  let Δ := A.filter fun i => x i ≠ targetBit e.1.val
  have hratio_nat := card_avoid_delta_le hr hrn ht1 htr (targetBit e.1.val) A Δ
    (filter_subset _ _) hΔcard (O.negSet e) hR
  have hU_iff : ∀ v : Fin r → Fin n, edgeLabelConsistent e v O ↔
      (∀ m, v m ∈ A) ∧ ∀ z ∈ O.negSet e, ∃ m, z (v m) ≠ targetBit e.1.val := fun v => by
    simp only [edgeLabelConsistent, A, commonCoords, mem_filter, mem_univ, true_and, not_forall]
    exact and_congr ⟨fun h m y hy => h y hy m, fun h y hy m => h m y hy⟩ Iff.rfl
  have hV_iff : ∀ v : Fin r → Fin n,
      (edgeLabelConsistent e v O ∧ ∀ m, x (v m) = targetBit e.1.val) ↔
      (∀ m, v m ∈ A \ Δ) ∧ ∀ z ∈ O.negSet e, ∃ m, z (v m) ≠ targetBit e.1.val := fun v => by
    rw [hU_iff v]; simp only [mem_sdiff, Δ, mem_filter]
    exact ⟨fun ⟨⟨hA, hR'⟩, hx'⟩ => ⟨fun m => ⟨hA m, fun h => h.2 (hx' m)⟩, hR'⟩,
      fun ⟨hAD, hR'⟩ => ⟨⟨fun m => (hAD m).1, hR'⟩,
        fun m => by_contra fun hne => (hAD m).2 ⟨(hAD m).1, hne⟩⟩⟩
  simp_rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole]
  have hΔn : #Δ ≤ n := (card_le_univ Δ).trans_eq (Fintype.card_fin n)
  have hnpos : 0 < n := by nlinarith
  have : Nonempty (Fin n) := ⟨⟨0, hnpos⟩⟩
  have hcard_pos : (0 : ℝ) < Fintype.card (Fin r → Fin n) := by
    exact_mod_cast Fintype.card_pos (α := Fin r → Fin n)
  have hV_eq :
      #{v : Fin r → Fin n | edgeLabelConsistent e v O ∧ ∀ m, x (v m) = targetBit e.1.val} =
      #{v : Fin r → Fin n |
        (∀ m, v m ∈ A \ Δ) ∧ ∀ z ∈ O.negSet e, ∃ m, z (v m) ≠ targetBit e.1.val} :=
    congrArg card (filter_congr fun v _ => hV_iff v)
  have hU_eq : #{v : Fin r → Fin n | edgeLabelConsistent e v O} =
      #{v : Fin r → Fin n |
        (∀ m, v m ∈ A) ∧ ∀ z ∈ O.negSet e, ∃ m, z (v m) ≠ targetBit e.1.val} :=
    congrArg card (filter_congr fun v _ => hU_iff v)
  rw [hV_eq, hU_eq, one_div_mul_eq_div, div_div, div_le_div_iff₀ hcard_pos (by positivity)]
  have hr_real : (2 : ℝ) ^ t *
      (#{v : Fin r → Fin n |
        (∀ m, v m ∈ A \ Δ) ∧ ∀ z ∈ O.negSet e, ∃ m, z (v m) ≠ targetBit e.1.val} : ℝ) ≤
      (#{v : Fin r → Fin n |
        (∀ m, v m ∈ A) ∧ ∀ z ∈ O.negSet e, ∃ m, z (v m) ≠ targetBit e.1.val} : ℝ) := by
    exact_mod_cast hratio_nat
  nlinarith

open scoped Classical in
/-- Per-edge conditional probability bound from Claim 28 (`card_avoid_delta_le`) and product
factorization of `MultiplexerTree`: if `x` eliminates at least `16 * r * t` coordinates from
`commonCoords (O.posSet e) (targetBit e.1)`, then
`Pr_yes[consistent O ∧ edgeActivated M e x] ≤ (1 / 2 ^ t) * Pr_yes[consistent O]`. -/
theorem prob_consistent_and_edgeActivated_le {n r ℓ t : ℕ} (hℓ : 1 ≤ ℓ) (hr : 4 ≤ r)
    (hrn : n < (r + 1) ^ 2) (ht1 : 1 ≤ t) (htr : t ≤ r / 2)
    (O : QueryOutcome n r ℓ) (e : EdgeId (2 ^ r) ℓ) (hR : #(O.negSet e) ≤ r / 2)
    {x : BitString n}
    (hΔcard : 16 * r * t ≤
      #{i ∈ commonCoords (O.posSet e) (targetBit e.1.val) | x i ≠ targetBit e.1.val}) :
    (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
        if outcomeConsistent hℓ M (yesLeafFn c) O ∧ edgeActivated M e x then (1 : ℝ) else 0) ≤
      (1 / (2 : ℝ) ^ t) *
        (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
          if outcomeConsistent hℓ M (yesLeafFn c) O then (1 : ℝ) else 0) := by
  have hratio_e := expect_edgeLabelConsistent_and_activated_le hr hrn ht1 htr O e hR hΔcard
  let fE : EdgeId (2 ^ r) ℓ → (Fin r → Fin n) → ℝ :=
    fun e' v => if edgeLabelConsistent e' v O then 1 else 0
  let fE' : EdgeId (2 ^ r) ℓ → (Fin r → Fin n) → ℝ := fun e' v =>
    if edgeLabelConsistent e' v O ∧ (e' = e → ∀ m, x (v m) = targetBit e'.1.val) then 1 else 0
  have hprodL : ∀ M : MultiplexerTree n r ℓ,
      (∏ e' : EdgeId (2 ^ r) ℓ, fE' e' (M.label e')) =
        if (∀ e', edgeLabelConsistent e' (M.label e') O) ∧ edgeActivated M e x then 1 else 0 :=
    fun M => by
      rw [Fintype.prod_boole]
      refine if_congr ⟨fun h => ⟨fun e' => (h e').1, (h e).2 rfl⟩,
        fun ⟨h1, h2⟩ e' => ⟨h1 e', fun he' => he' ▸ h2⟩⟩ rfl rfl
  have hprodR : ∀ M : MultiplexerTree n r ℓ,
      (∏ e' : EdgeId (2 ^ r) ℓ, fE e' (M.label e')) =
        if ∀ e', edgeLabelConsistent e' (M.label e') O then 1 else 0 :=
    fun M => Fintype.prod_boole
  have hfactor (f : EdgeId (2 ^ r) ℓ → (Fin r → Fin n) → ℝ) :
      (∏ e' : EdgeId (2 ^ r) ℓ, 𝔼 v : Fin r → Fin n, f e' v) *
          (𝔼 c : LeafBits (2 ^ r) ℓ, if leafConsistent hℓ (yesLeafFn c) O then (1 : ℝ) else 0) =
        𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
          (∏ e' : EdgeId (2 ^ r) ℓ, f e' (M.label e')) *
            if leafConsistent hℓ (yesLeafFn c) O then (1 : ℝ) else 0 := by
    rw [← expect_prod_multiplexerTree (f := f), Finset.expect_mul]
    exact Finset.expect_congr rfl fun M _ => Finset.mul_expect _ _ _
  have hL : (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
        if outcomeConsistent hℓ M (yesLeafFn c) O ∧ edgeActivated M e x then (1 : ℝ) else 0) =
      (∏ e' : EdgeId (2 ^ r) ℓ, 𝔼 v : Fin r → Fin n, fE' e' v) *
        (𝔼 c : LeafBits (2 ^ r) ℓ, if leafConsistent hℓ (yesLeafFn c) O then (1 : ℝ) else 0) := by
    rw [hfactor fE']
    refine Finset.expect_congr rfl fun M _ => Finset.expect_congr rfl fun c _ => ?_
    rw [hprodL M]
    unfold outcomeConsistent
    by_cases h1 : (∀ e', edgeLabelConsistent e' (M.label e') O) ∧ edgeActivated M e x <;>
      by_cases h2 : leafConsistent hℓ (yesLeafFn c) O <;> simp_all
  have hR_eq : (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
        if outcomeConsistent hℓ M (yesLeafFn c) O then (1 : ℝ) else 0) =
      (∏ e' : EdgeId (2 ^ r) ℓ, 𝔼 v : Fin r → Fin n, fE e' v) *
        (𝔼 c : LeafBits (2 ^ r) ℓ, if leafConsistent hℓ (yesLeafFn c) O then (1 : ℝ) else 0) := by
    rw [hfactor fE]
    refine Finset.expect_congr rfl fun M _ => Finset.expect_congr rfl fun c _ => ?_
    rw [hprodR M]
    unfold outcomeConsistent
    by_cases h1 : ∀ e', edgeLabelConsistent e' (M.label e') O <;>
      by_cases h2 : leafConsistent hℓ (yesLeafFn c) O <;> simp_all
  rw [hL, hR_eq, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num)
  rw [← Finset.mul_prod_erase univ (fun e' => 𝔼 v : Fin r → Fin n, fE' e' v) (mem_univ e),
    ← Finset.mul_prod_erase univ (fun e' => 𝔼 v : Fin r → Fin n, fE e' v) (mem_univ e)]
  have hsame : ∏ e' ∈ univ.erase e, (𝔼 v : Fin r → Fin n, fE' e' v) =
      ∏ e' ∈ univ.erase e, (𝔼 v : Fin r → Fin n, fE e' v) :=
    Finset.prod_congr rfl fun e' he' => by simp [fE', fE, (mem_erase.1 he').1]
  rw [hsame, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (by simpa [fE', fE] using hratio_e)
    (Finset.prod_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => by
      dsimp only [fE]; split_ifs <;> norm_num)

open scoped Classical in
/-- Single-step bad probability bound (**Lemma 27** of [ChenChenCuiPiresStockwell2025]): given a
good outcome `O` on `Q` (`#Q ≤ r / 2`) and next middle-band query `x`, the probability under `D_yes`
of being consistent with `O` and becoming bad after inserting `x` is at most
`((2 * ℓ + 1) * #Q / 2 ^ t) * Pr_yes[O]`. -/
theorem step_bad_prob_le {n r ℓ t : ℕ} (hℓ : 1 ≤ ℓ) (hr : 4 ≤ r) (hrn : n < (r + 1) ^ 2)
    (ht1 : 1 ≤ t) (htr : t ≤ r / 2)
    (M₀ : MultiplexerTree n r ℓ) (c₀ : LeafBits (2 ^ r) ℓ)
    {Q : Finset (BitString n)} (hQr : #Q ≤ r / 2)
    (hgood : IsGoodOutcome hℓ (16 * r * t) (outcomeOf hℓ M₀ (yesLeafFn c₀) Q))
    {x : BitString n} (hx_mid : inMiddleBand n r x) :
    let K' := 16 * r * t
    let O := outcomeOf hℓ M₀ (yesLeafFn c₀) Q
    (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
        if outcomeConsistent hℓ M (yesLeafFn c) O ∧
            ¬ IsGoodOutcome hℓ K' (outcomeOf hℓ M (yesLeafFn c) (insert x Q))
        then (1 : ℝ) else 0) ≤
      (((2 * ℓ + 1) * #Q : ℕ) : ℝ) / (2 : ℝ) ^ t *
        (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
          if outcomeConsistent hℓ M (yesLeafFn c) O then (1 : ℝ) else 0) := by
  dsimp only
  let K' := 16 * r * t
  let O := outcomeOf hℓ M₀ (yesLeafFn c₀) Q
  let Cand : Finset (EdgeId (2 ^ r) ℓ) := univ.filter fun e =>
    (O.posSet e).Nonempty ∧ K' ≤ #{i ∈ commonCoords (O.posSet e) (targetBit e.1.val) |
      x i ≠ targetBit e.1.val}
  have hCand_card : #Cand ≤ (2 * ℓ + 1) * #Q :=
    (card_le_card fun e he => mem_filter.2 ⟨mem_univ e, (mem_filter.1 he).2.1⟩).trans
      (card_nonempty_posSet_le hℓ M₀ (yesLeafFn c₀) Q)
  have hunion : ∀ (M : MultiplexerTree n r ℓ) (c : LeafBits (2 ^ r) ℓ),
      (if outcomeConsistent hℓ M (yesLeafFn c) O ∧
          ¬ IsGoodOutcome hℓ K' (outcomeOf hℓ M (yesLeafFn c) (insert x Q))
        then (1 : ℝ) else 0) ≤
        ∑ e ∈ Cand, if outcomeConsistent hℓ M (yesLeafFn c) O ∧ edgeActivated M e x
          then (1 : ℝ) else 0 := fun M c => by
    by_cases h : outcomeConsistent hℓ M (yesLeafFn c) O ∧
        ¬ IsGoodOutcome hℓ K' (outcomeOf hℓ M (yesLeafFn c) (insert x Q))
    · rw [ite_eq_left h]
      have hrK : r ≤ K' := by
        calc r = r * 1 := (mul_one r).symm
          _ ≤ r * (16 * t) := Nat.mul_le_mul_left r (by omega)
          _ = 16 * r * t := by ring
      obtain ⟨e, hne, hΔ, hact⟩ :=
        exists_activated_cand_of_not_good hℓ hrK hgood hx_mid h.1 h.2
      exact (le_of_eq (ite_eq_left (And.intro h.1 hact)).symm).trans
        (single_le_sum (f := fun e' =>
            if outcomeConsistent hℓ M (yesLeafFn c) O ∧ edgeActivated M e' x then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num)
          (mem_filter.2 ⟨mem_univ e, hne, hΔ⟩))
    · rw [ite_eq_right h]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  calc _ ≤ 𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
            ∑ e ∈ Cand, if outcomeConsistent hℓ M (yesLeafFn c) O ∧ edgeActivated M e x
              then (1 : ℝ) else 0 :=
          Finset.expect_le_expect fun M _ => Finset.expect_le_expect fun c _ => hunion M c
    _ = ∑ e ∈ Cand, 𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
          if outcomeConsistent hℓ M (yesLeafFn c) O ∧ edgeActivated M e x then (1 : ℝ) else 0 := by
          simp_rw [Finset.expect_sum_comm]
    _ ≤ ∑ _e ∈ Cand, (1 / (2 : ℝ) ^ t) *
          (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
            if outcomeConsistent hℓ M (yesLeafFn c) O then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun e he => prob_consistent_and_edgeActivated_le hℓ hr hrn ht1 htr O e
            ((card_filter_le _ _).trans hQr) (mem_filter.1 he).2.2
    _ = (#Cand : ℝ) / (2 : ℝ) ^ t *
          (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
            if outcomeConsistent hℓ M (yesLeafFn c) O then (1 : ℝ) else 0) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_one_div]
    _ ≤ (((2 * ℓ + 1) * #Q : ℕ) : ℝ) / (2 : ℝ) ^ t *
          (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
            if outcomeConsistent hℓ M (yesLeafFn c) O then (1 : ℝ) else 0) := by
          refine mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by exact_mod_cast hCand_card) (by positivity))
            (Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => by
              split_ifs <;> norm_num)

open scoped Classical in
/-- Per-outcome single-step bad-transition bound: conditioned on reaching a realized step-`k`
outcome `O = stepO k M₀ c₀`, the probability of transitioning from good to bad at step `k + 1` is
at most `((2 * ℓ + 1) * q / 2 ^ t) * Pr_yes[stepO k = O]`. -/
theorem prob_step_becomes_bad_given_outcome_le {n r ℓ t q : ℕ} (hℓ : 1 ≤ ℓ) (hr : 4 ≤ r)
    (hrn : n < (r + 1) ^ 2) (ht1 : 1 ≤ t) (htr : t ≤ r / 2) (hq : q ≤ r / 2)
    (T : DecisionTree (BitString n) Bool) (hTd : T.depth ≤ q)
    (hTmid : ∀ x ∈ T.allQueries, inMiddleBand n r x) (k : ℕ)
    (M₀ : MultiplexerTree n r ℓ) (c₀ : LeafBits (2 ^ r) ℓ) :
    let K' := 16 * r * t
    let stepO (j : ℕ) (M : MultiplexerTree n r ℓ) (c : LeafBits (2 ^ r) ℓ) :=
      outcomeOf hℓ M (yesLeafFn c) (runPrefix j T (yesInstance M c)).1
    let O := stepO k M₀ c₀
    (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
        if stepO k M c = O ∧ IsGoodOutcome hℓ K' O ∧ ¬ IsGoodOutcome hℓ K' (stepO (k + 1) M c)
        then (1 : ℝ) else 0) ≤
      (((2 * ℓ + 1) * q : ℕ) : ℝ) / (2 : ℝ) ^ t *
        (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
          if stepO k M c = O then (1 : ℝ) else 0) := by
  dsimp only
  let K' := 16 * r * t
  let stepO (j : ℕ) (M : MultiplexerTree n r ℓ) (c : LeafBits (2 ^ r) ℓ) : QueryOutcome n r ℓ :=
    outcomeOf hℓ M (yesLeafFn c) (runPrefix j T (yesInstance M c)).1
  by_cases hgO : IsGoodOutcome hℓ K' (stepO k M₀ c₀)
  · have hiff : ∀ (M : MultiplexerTree n r ℓ) (c : LeafBits (2 ^ r) ℓ),
        stepO k M c = stepO k M₀ c₀ ↔
          outcomeConsistent hℓ M (yesLeafFn c) (stepO k M₀ c₀) := fun M c => by
      constructor
      · intro heq
        have hQeq : (runPrefix k T (yesInstance M c)).1 = (runPrefix k T (yesInstance M₀ c₀)).1 :=
          congrArg QueryOutcome.queries heq
        dsimp only [stepO] at heq; rw [hQeq] at heq
        exact (outcomeOf_eq_iff_consistent hℓ M M₀ (yesLeafFn c) (yesLeafFn c₀) _).1 heq
      · intro hcon
        have hpre : runPrefix k T (yesInstance M c) = runPrefix k T (yesInstance M₀ c₀) :=
          runPrefix_eq_of_agree k T fun y hy =>
            multilevelTalagrand_eq_of_outcomeConsistent hℓ hcon hy
        dsimp only [stepO]; rw [hpre]
        exact (outcomeOf_eq_iff_consistent hℓ M M₀ (yesLeafFn c) (yesLeafFn c₀) _).2 hcon
    cases ht : (runPrefix k T (yesInstance M₀ c₀)).2 with
    | leaf b =>
      have h0 : ∀ (M : MultiplexerTree n r ℓ) (c : LeafBits (2 ^ r) ℓ),
          ¬ (stepO k M c = stepO k M₀ c₀ ∧ IsGoodOutcome hℓ K' (stepO k M₀ c₀) ∧
            ¬ IsGoodOutcome hℓ K' (stepO (k + 1) M c)) := fun M c ⟨heq, hg, hnb⟩ => by
        have hpre : runPrefix k T (yesInstance M c) = runPrefix k T (yesInstance M₀ c₀) :=
          runPrefix_eq_of_agree k T fun y hy =>
            multilevelTalagrand_eq_of_outcomeConsistent hℓ ((hiff M c).1 heq) hy
        have hq1 := runPrefix_succ_queries k T (yesInstance M c)
        rw [hpre, ht] at hq1
        have : stepO (k + 1) M c = stepO k M c := by dsimp only [stepO]; rw [hq1, hpre]
        rw [this, heq] at hnb; exact hnb hg
      dsimp only [stepO, K'] at h0
      simp only [h0, ↓reduceIte, Finset.expect_const_zero]
      exact mul_nonneg (by positivity)
        (Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => by
          split_ifs <;> norm_num)
    | node x s₀ s₁ =>
      have hx_mid : inMiddleBand n r x := hTmid x ((runPrefix_subset_allQueries k T _).2
        (by rw [ht]; exact mem_insert_self x _))
      have hQ_le : #(runPrefix k T (yesInstance M₀ c₀)).1 ≤ q :=
        (card_runPrefix_le k T _).2.trans hTd
      have hstep := step_bad_prob_le hℓ hr hrn ht1 htr M₀ c₀ (hQ_le.trans hq) hgO hx_mid
      have hL_le : (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
          if stepO k M c = stepO k M₀ c₀ ∧ IsGoodOutcome hℓ K' (stepO k M₀ c₀) ∧
            ¬ IsGoodOutcome hℓ K' (stepO (k + 1) M c) then (1 : ℝ) else 0) ≤
        (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
          if outcomeConsistent hℓ M (yesLeafFn c) (stepO k M₀ c₀) ∧
            ¬ IsGoodOutcome hℓ K' (outcomeOf hℓ M (yesLeafFn c)
              (insert x (runPrefix k T (yesInstance M₀ c₀)).1))
          then (1 : ℝ) else 0) :=
        Finset.expect_le_expect fun M _ => Finset.expect_le_expect fun c _ => by
          by_cases h : stepO k M c = stepO k M₀ c₀ ∧ IsGoodOutcome hℓ K' (stepO k M₀ c₀) ∧
              ¬ IsGoodOutcome hℓ K' (stepO (k + 1) M c)
          · have hcon := (hiff M c).1 h.1
            have hpre :
                runPrefix k T (yesInstance M c) = runPrefix k T (yesInstance M₀ c₀) :=
              runPrefix_eq_of_agree k T fun y hy =>
                multilevelTalagrand_eq_of_outcomeConsistent hℓ hcon hy
            have hq1 := runPrefix_succ_queries k T (yesInstance M c)
            rw [hpre, ht] at hq1
            have hnb : ¬ IsGoodOutcome hℓ K' (outcomeOf hℓ M (yesLeafFn c)
                (insert x (runPrefix k T (yesInstance M₀ c₀)).1)) := by
              simpa [stepO, hq1, hpre] using h.2.2
            simp [h, hcon, hnb]
          · rw [ite_eq_right h]; split_ifs <;> norm_num
      have hR_eq : (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
          if outcomeConsistent hℓ M (yesLeafFn c) (stepO k M₀ c₀) then (1 : ℝ) else 0) =
        (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
          if stepO k M c = stepO k M₀ c₀ then (1 : ℝ) else 0) :=
        Finset.expect_congr rfl fun M _ => Finset.expect_congr rfl fun c _ => by
          simp only [hiff M c]
      refine hL_le.trans (hstep.trans ?_)
      rw [hR_eq]
      refine mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left (2 * ℓ + 1) hQ_le)
          (by positivity))
        (Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => by
          split_ifs <;> norm_num)
  · dsimp only [stepO, K'] at hgO
    simp only [hgO, false_and, and_false, ↓reduceIte, Finset.expect_const_zero]
    exact mul_nonneg (by positivity)
      (Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num)

open scoped Classical in
/-- Single-step bad-transition probability at step `k` of a middle-band decision tree `T` of depth
at most `q ≤ r / 2`. -/
theorem prob_step_becomes_bad_le {n r ℓ t q : ℕ} (hℓ : 1 ≤ ℓ) (hr : 4 ≤ r)
    (hrn : n < (r + 1) ^ 2) (hn : 0 < n) (ht1 : 1 ≤ t) (htr : t ≤ r / 2) (hq : q ≤ r / 2)
    (T : DecisionTree (BitString n) Bool) (hTd : T.depth ≤ q)
    (hTmid : ∀ x ∈ T.allQueries, inMiddleBand n r x) (k : ℕ) :
    let K' := 16 * r * t
    let stepO (j : ℕ) (M : MultiplexerTree n r ℓ) (c : LeafBits (2 ^ r) ℓ) :=
      outcomeOf hℓ M (yesLeafFn c) (runPrefix j T (yesInstance M c)).1
    (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
        if IsGoodOutcome hℓ K' (stepO k M c) ∧ ¬ IsGoodOutcome hℓ K' (stepO (k + 1) M c)
        then (1 : ℝ) else 0) ≤
      (((2 * ℓ + 1) * q : ℕ) : ℝ) / (2 : ℝ) ^ t := by
  dsimp only
  let K' := 16 * r * t
  let stepO (j : ℕ) (M : MultiplexerTree n r ℓ) (c : LeafBits (2 ^ r) ℓ) : QueryOutcome n r ℓ :=
    outcomeOf hℓ M (yesLeafFn c) (runPrefix j T (yesInstance M c)).1
  let Realized : Finset (QueryOutcome n r ℓ) :=
    (univ : Finset (MultiplexerTree n r ℓ × LeafBits (2 ^ r) ℓ)).image fun p => stepO k p.1 p.2
  have hpart : ∀ (M : MultiplexerTree n r ℓ) (c : LeafBits (2 ^ r) ℓ),
      (if IsGoodOutcome hℓ K' (stepO k M c) ∧ ¬ IsGoodOutcome hℓ K' (stepO (k + 1) M c)
        then (1 : ℝ) else 0) =
      ∑ O ∈ Realized,
        if stepO k M c = O ∧ IsGoodOutcome hℓ K' O ∧ ¬ IsGoodOutcome hℓ K' (stepO (k + 1) M c)
        then (1 : ℝ) else 0 := fun M c => by
    rw [Finset.sum_eq_single (stepO k M c)]
    · simp
    · intro O _ hne; simp [hne.symm]
    · intro hmem; exact absurd (mem_image.2 ⟨(M, c), mem_univ _, rfl⟩) hmem
  have hperO : ∀ O ∈ Realized,
      (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
          if stepO k M c = O ∧ IsGoodOutcome hℓ K' O ∧ ¬ IsGoodOutcome hℓ K' (stepO (k + 1) M c)
          then (1 : ℝ) else 0) ≤
        (((2 * ℓ + 1) * q : ℕ) : ℝ) / (2 : ℝ) ^ t *
          (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
            if stepO k M c = O then (1 : ℝ) else 0) := fun O hO => by
    obtain ⟨⟨M₀, c₀⟩, -, rfl⟩ := mem_image.1 hO
    exact prob_step_becomes_bad_given_outcome_le hℓ hr hrn ht1 htr hq T hTd hTmid k M₀ c₀
  calc _ = ∑ O ∈ Realized, 𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
            if stepO k M c = O ∧ IsGoodOutcome hℓ K' O ∧ ¬ IsGoodOutcome hℓ K' (stepO (k + 1) M c)
            then (1 : ℝ) else 0 := by
          rw [Finset.expect_congr rfl fun M _ => Finset.expect_congr rfl fun c _ => hpart M c]
          simp_rw [Finset.expect_sum_comm]
    _ ≤ ∑ O ∈ Realized, (((2 * ℓ + 1) * q : ℕ) : ℝ) / (2 : ℝ) ^ t *
          (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
            if stepO k M c = O then (1 : ℝ) else 0) := Finset.sum_le_sum hperO
    _ = (((2 * ℓ + 1) * q : ℕ) : ℝ) / (2 : ℝ) ^ t *
          (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
            ∑ O ∈ Realized, if stepO k M c = O then (1 : ℝ) else 0) := by
          rw [← Finset.mul_sum]; congr 1
          simp_rw [Finset.expect_sum_comm]
    _ = (((2 * ℓ + 1) * q : ℕ) : ℝ) / (2 : ℝ) ^ t := by
          have h1 : ∀ (M : MultiplexerTree n r ℓ) (c : LeafBits (2 ^ r) ℓ),
              (∑ O ∈ Realized, if stepO k M c = O then (1 : ℝ) else 0) = 1 := fun M c => by
            rw [Finset.sum_eq_single (stepO k M c)]
            · simp
            · intro O _ hne; simp [hne.symm]
            · intro hmem; exact absurd (mem_image.2 ⟨(M, c), mem_univ _, rfl⟩) hmem
          have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
          simp_rw [h1, Fintype.expect_const, mul_one]

open scoped Classical in
/-- **Lemma 20** ([Chen et al., Section 4.2][ChenChenCuiPiresStockwell2025]): running a middle-band
decision tree `T` of depth `≤ q ≤ r / 2` on `D_yes` fails to end in a good outcome with probability
at most `(2 * ℓ + 1) * q ^ 2 / 2 ^ t`. -/
theorem prob_not_good_finalOutcome_le {n r ℓ t q : ℕ} (hℓ : 1 ≤ ℓ) (hr : 4 ≤ r)
    (hrn : n < (r + 1) ^ 2) (hn : 0 < n) (ht1 : 1 ≤ t) (htr : t ≤ r / 2) (hq : q ≤ r / 2)
    (T : DecisionTree (BitString n) Bool) (hTd : T.depth ≤ q)
    (hTmid : ∀ x ∈ T.allQueries, inMiddleBand n r x) :
    let K' := 16 * r * t
    (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
        if ¬ IsGoodOutcome hℓ K' (outcomeOf hℓ M (yesLeafFn c) (T.queries (yesInstance M c)))
        then (1 : ℝ) else 0) ≤
      (((2 * ℓ + 1) * q ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ t := by
  dsimp only
  let K' := 16 * r * t
  let stepO (k : ℕ) (M : MultiplexerTree n r ℓ) (c : LeafBits (2 ^ r) ℓ) : QueryOutcome n r ℓ :=
    outcomeOf hℓ M (yesLeafFn c) (runPrefix k T (yesInstance M c)).1
  have hgood0 : ∀ (M : MultiplexerTree n r ℓ) (c : LeafBits (2 ^ r) ℓ),
      IsGoodOutcome hℓ K' (stepO 0 M c) := fun M c =>
    ⟨fun e he => by simp [stepO, runPrefix, outcomeOf] at he,
     fun u x hx => by simp [stepO, runPrefix, outcomeOf] at hx⟩
  have hfinal_eq : ∀ (M : MultiplexerTree n r ℓ) (c : LeafBits (2 ^ r) ℓ),
      stepO q M c = outcomeOf hℓ M (yesLeafFn c) (T.queries (yesInstance M c)) := fun M c => by
    simp only [stepO, (runPrefix_of_depth_le q T (yesInstance M c) hTd).1]
  have hfirst : ∀ (M : MultiplexerTree n r ℓ) (c : LeafBits (2 ^ r) ℓ),
      (if ¬ IsGoodOutcome hℓ K' (stepO q M c) then (1 : ℝ) else 0) ≤
        ∑ k ∈ range q,
          if IsGoodOutcome hℓ K' (stepO k M c) ∧ ¬ IsGoodOutcome hℓ K' (stepO (k + 1) M c)
          then (1 : ℝ) else 0 := fun M c => by
    by_cases hbad : ¬ IsGoodOutcome hℓ K' (stepO q M c)
    · rw [ite_eq_left hbad]
      have hex : ∃ k ∈ range q,
          IsGoodOutcome hℓ K' (stepO k M c) ∧ ¬ IsGoodOutcome hℓ K' (stepO (k + 1) M c) := by
        by_contra hnone; push Not at hnone
        have hall : ∀ m ≤ q, IsGoodOutcome hℓ K' (stepO m M c) := fun m => by
          induction m with
          | zero => intro _; exact hgood0 M c
          | succ m ih => intro hm; exact hnone m (mem_range.2 (by omega)) (ih (by omega))
        exact hbad (hall q le_rfl)
      obtain ⟨k, hk, hkb⟩ := hex
      exact (le_of_eq (ite_eq_left hkb).symm).trans
        (single_le_sum (f := fun j =>
            if IsGoodOutcome hℓ K' (stepO j M c) ∧ ¬ IsGoodOutcome hℓ K' (stepO (j + 1) M c)
            then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hk)
    · rw [ite_eq_right hbad]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  calc (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
          if ¬ IsGoodOutcome hℓ K' (outcomeOf hℓ M (yesLeafFn c) (T.queries (yesInstance M c)))
          then (1 : ℝ) else 0)
      = 𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
          if ¬ IsGoodOutcome hℓ K' (stepO q M c) then (1 : ℝ) else 0 :=
        Finset.expect_congr rfl fun M _ => Finset.expect_congr rfl fun c _ => by rw [hfinal_eq M c]
    _ ≤ 𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
          ∑ k ∈ range q,
            if IsGoodOutcome hℓ K' (stepO k M c) ∧ ¬ IsGoodOutcome hℓ K' (stepO (k + 1) M c)
            then (1 : ℝ) else 0 :=
        Finset.expect_le_expect fun M _ => Finset.expect_le_expect fun c _ => hfirst M c
    _ = ∑ k ∈ range q, 𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
          if IsGoodOutcome hℓ K' (stepO k M c) ∧ ¬ IsGoodOutcome hℓ K' (stepO (k + 1) M c)
          then (1 : ℝ) else 0 := by
        simp_rw [Finset.expect_sum_comm]
    _ ≤ ∑ _k ∈ range q, (((2 * ℓ + 1) * q : ℕ) : ℝ) / (2 : ℝ) ^ t :=
        Finset.sum_le_sum fun k _ => prob_step_becomes_bad_le hℓ hr hrn hn ht1 htr hq T hTd hTmid k
    _ = (((2 * ℓ + 1) * q ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ t := by
        rw [Finset.sum_const, card_range, nsmul_eq_mul, mul_div_assoc']; push_cast; ring

/-! ### Part 4: Main adaptive indistinguishability bound -/

/-- Final decision-tree outcome consistency characterization: `(M, H)` generates the same final
stronger-oracle outcome on `T` as `(M₀, H₀)` iff `(M, H)` is `outcomeConsistent` with it. -/
theorem finalOutcome_eq_iff_consistent {n r ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (T : DecisionTree (BitString n) Bool)
    (M M₀ : MultiplexerTree n r ℓ) (H H₀ : LeafId (2 ^ r) ℓ → BitString n → Bool) :
    outcomeOf hℓ M H (T.queries (multilevelTalagrand M H)) =
        outcomeOf hℓ M₀ H₀ (T.queries (multilevelTalagrand M₀ H₀)) ↔
      outcomeConsistent hℓ M H (outcomeOf hℓ M₀ H₀ (T.queries (multilevelTalagrand M₀ H₀))) := by
  constructor
  · intro heq
    have hQeq : T.queries (multilevelTalagrand M H) = T.queries (multilevelTalagrand M₀ H₀) :=
      congrArg QueryOutcome.queries heq
    rw [hQeq] at heq
    exact (outcomeOf_eq_iff_consistent hℓ M M₀ H H₀ _).1 heq
  · intro hcon
    have hagree : ∀ y ∈ T.queries (multilevelTalagrand M₀ H₀),
        multilevelTalagrand M H y = multilevelTalagrand M₀ H₀ y :=
      fun y hy => multilevelTalagrand_eq_of_outcomeConsistent hℓ hcon hy
    rw [T.queries_eq_of_forall_mem_queries hagree]
    exact (outcomeOf_eq_iff_consistent hℓ M M₀ H H₀ _).2 hcon

open scoped Classical in
/-- The finite set of good accepting outcomes realized by decision tree `T` over `D_yes`. -/
@[expose] noncomputable def goodAccOutcomes {n r ℓ : ℕ} (hℓ : 1 ≤ ℓ) (K' : ℕ)
    (T : DecisionTree (BitString n) Bool) : Finset (QueryOutcome n r ℓ) :=
  ((univ : Finset (MultiplexerTree n r ℓ × LeafBits (2 ^ r) ℓ)).filter fun p =>
      T.eval (yesInstance p.1 p.2) = true ∧
        IsGoodOutcome hℓ K'
          (outcomeOf hℓ p.1 (yesLeafFn p.2) (T.queries (yesInstance p.1 p.2)))).image
    fun p => outcomeOf hℓ p.1 (yesLeafFn p.2) (T.queries (yesInstance p.1 p.2))

open scoped Classical in
/-- YES-distribution partition bounds over `goodAccOutcomes hℓ K' T`: the YES acceptance probability
is bounded by the sum over good accepting outcomes plus the bad-outcome probability, and the sum of
outcome probabilities over `goodAccOutcomes hℓ K' T` is at most `1`. -/
theorem goodAcc_yes_bounds {n r ℓ K' : ℕ} (hn : 0 < n) (hℓ : 1 ≤ ℓ)
    (T : DecisionTree (BitString n) Bool) :
    (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
        if T.eval (yesInstance M c) = true then (1 : ℝ) else 0) ≤
      (∑ O ∈ goodAccOutcomes hℓ K' T, 𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
          if outcomeConsistent hℓ M (yesLeafFn c) O then (1 : ℝ) else 0) +
        (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
          if ¬ IsGoodOutcome hℓ K'
              (outcomeOf hℓ M (yesLeafFn c) (T.queries (yesInstance M c))) then (1 : ℝ) else 0) ∧
    (∑ O ∈ goodAccOutcomes hℓ K' T, 𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
        if outcomeConsistent hℓ M (yesLeafFn c) O then (1 : ℝ) else 0) ≤ 1 := by
  let finalO (M : MultiplexerTree n r ℓ) (H : LeafId (2 ^ r) ℓ → BitString n → Bool) :=
    outcomeOf hℓ M H (T.queries (multilevelTalagrand M H))
  have huniq : ∀ (M : MultiplexerTree n r ℓ) (c : LeafBits (2 ^ r) ℓ)
      (O : QueryOutcome n r ℓ), O ∈ goodAccOutcomes hℓ K' T →
        (outcomeConsistent hℓ M (yesLeafFn c) O ↔ finalO M (yesLeafFn c) = O) := by
    intro M c O hO
    obtain ⟨⟨M₀, c₀⟩, _, rfl⟩ := mem_image.1 hO
    exact (finalOutcome_eq_iff_consistent hℓ T M M₀ (yesLeafFn c) (yesLeafFn c₀)).symm
  constructor
  · have hpt : ∀ (M : MultiplexerTree n r ℓ) (c : LeafBits (2 ^ r) ℓ),
        (if T.eval (yesInstance M c) = true then (1 : ℝ) else 0) ≤
          (∑ O ∈ goodAccOutcomes hℓ K' T,
              if outcomeConsistent hℓ M (yesLeafFn c) O then (1 : ℝ) else 0) +
            (if ¬ IsGoodOutcome hℓ K' (finalO M (yesLeafFn c)) then (1 : ℝ) else 0) := fun M c => by
      by_cases hacc : T.eval (yesInstance M c) = true
      · rw [ite_eq_left hacc]
        by_cases hgd : IsGoodOutcome hℓ K' (finalO M (yesLeafFn c))
        · have hmem : finalO M (yesLeafFn c) ∈ goodAccOutcomes hℓ K' T :=
            mem_image.2 ⟨(M, c), mem_filter.2 ⟨mem_univ _, hacc, hgd⟩, rfl⟩
          have hcon : outcomeConsistent hℓ M (yesLeafFn c) (finalO M (yesLeafFn c)) :=
            (finalOutcome_eq_iff_consistent hℓ T M M (yesLeafFn c) (yesLeafFn c)).1 rfl
          rw [ite_eq_right (not_not.2 hgd), add_zero]
          exact (le_of_eq (ite_eq_left hcon).symm).trans
            (single_le_sum
              (f := fun O => if outcomeConsistent hℓ M (yesLeafFn c) O then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hmem)
        · rw [ite_eq_left hgd]
          linarith [Finset.sum_nonneg (s := goodAccOutcomes hℓ K' T)
            (f := fun O => if outcomeConsistent hℓ M (yesLeafFn c) O then (1 : ℝ) else 0)
            fun _ _ => by split_ifs <;> norm_num]
      · rw [ite_eq_right hacc]
        exact add_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
          (by split_ifs <;> norm_num)
    calc _ ≤ 𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
              ((∑ O ∈ goodAccOutcomes hℓ K' T,
                  if outcomeConsistent hℓ M (yesLeafFn c) O then (1 : ℝ) else 0) +
                (if ¬ IsGoodOutcome hℓ K' (finalO M (yesLeafFn c)) then (1 : ℝ) else 0)) :=
          Finset.expect_le_expect fun M _ => Finset.expect_le_expect fun c _ => hpt M c
      _ = _ := by
          simp_rw [Finset.expect_add_distrib, Finset.expect_sum_comm]
          rfl
  · have hpt : ∀ (M : MultiplexerTree n r ℓ) (c : LeafBits (2 ^ r) ℓ),
        (∑ O ∈ goodAccOutcomes hℓ K' T,
          if outcomeConsistent hℓ M (yesLeafFn c) O then (1 : ℝ) else 0) ≤ 1 := by
      intro M c
      have hsum_eq :
          (∑ O ∈ goodAccOutcomes hℓ K' T,
              if outcomeConsistent hℓ M (yesLeafFn c) O then (1 : ℝ) else 0) =
          ∑ O ∈ goodAccOutcomes hℓ K' T, if finalO M (yesLeafFn c) = O then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun O hO => if_congr (huniq M c O hO) rfl rfl
      rw [hsum_eq]
      by_cases hm : finalO M (yesLeafFn c) ∈ goodAccOutcomes hℓ K' T
      · rw [Finset.sum_eq_single (finalO M (yesLeafFn c))]
        · simp
        · intro O _ hne
          simp [hne.symm]
        · intro h
          exact absurd hm h
      · rw [Finset.sum_eq_zero fun O hO =>
          ite_eq_right (fun h : finalO M (yesLeafFn c) = O => hm (h ▸ hO))]
        norm_num
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    calc _ = 𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
              ∑ O ∈ goodAccOutcomes hℓ K' T,
                if outcomeConsistent hℓ M (yesLeafFn c) O then (1 : ℝ) else 0 := by
            simp_rw [← Finset.expect_sum_comm]
      _ ≤ 𝔼 _M : MultiplexerTree n r ℓ, 𝔼 _c : LeafBits (2 ^ r) ℓ, (1 : ℝ) :=
            Finset.expect_le_expect fun M _ => Finset.expect_le_expect fun c _ => hpt M c
      _ = 1 := by simp

open scoped Classical in
/-- NO-distribution partition bound over `goodAccOutcomes hℓ K' T`: the sum of NO-consistency
probabilities over `goodAccOutcomes hℓ K' T` is at most the NO acceptance probability. -/
theorem goodAcc_no_sum_le {n r ℓ K' : ℕ} (hℓ : 1 ≤ ℓ) (T : DecisionTree (BitString n) Bool) :
    (∑ O ∈ goodAccOutcomes hℓ K' T, 𝔼 M : MultiplexerTree n r ℓ, 𝔼 s : Fin n,
        𝔼 b : LeafBits (2 ^ r) ℓ,
          if outcomeConsistent hℓ M (noLeafFn s b) O then (1 : ℝ) else 0) ≤
      𝔼 M : MultiplexerTree n r ℓ, 𝔼 s : Fin n, 𝔼 b : LeafBits (2 ^ r) ℓ,
        if T.eval (noInstance M s b) = true then (1 : ℝ) else 0 := by
  let finalO (M : MultiplexerTree n r ℓ) (H : LeafId (2 ^ r) ℓ → BitString n → Bool) :=
    outcomeOf hℓ M H (T.queries (multilevelTalagrand M H))
  have huniq : ∀ (M : MultiplexerTree n r ℓ) (s : Fin n) (b : LeafBits (2 ^ r) ℓ)
      (O : QueryOutcome n r ℓ), O ∈ goodAccOutcomes hℓ K' T →
        (outcomeConsistent hℓ M (noLeafFn s b) O ↔ finalO M (noLeafFn s b) = O) := by
    intro M s b O hO
    obtain ⟨⟨M₀, c₀⟩, _, rfl⟩ := mem_image.1 hO
    exact (finalOutcome_eq_iff_consistent hℓ T M M₀ (noLeafFn s b) (yesLeafFn c₀)).symm
  have hpt : ∀ (M : MultiplexerTree n r ℓ) (s : Fin n) (b : LeafBits (2 ^ r) ℓ),
      (∑ O ∈ goodAccOutcomes hℓ K' T,
          if outcomeConsistent hℓ M (noLeafFn s b) O then (1 : ℝ) else 0) ≤
        if T.eval (noInstance M s b) = true then (1 : ℝ) else 0 := fun M s b => by
    have hsum_eq :
        (∑ O ∈ goodAccOutcomes hℓ K' T,
            if outcomeConsistent hℓ M (noLeafFn s b) O then (1 : ℝ) else 0) =
        ∑ O ∈ goodAccOutcomes hℓ K' T, if finalO M (noLeafFn s b) = O then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun O hO => if_congr (huniq M s b O hO) rfl rfl
    rw [hsum_eq]
    by_cases hm : finalO M (noLeafFn s b) ∈ goodAccOutcomes hℓ K' T
    · obtain ⟨⟨M₀, c₀⟩, hmem, heq⟩ := mem_image.1 hm
      have hcon :=
        (finalOutcome_eq_iff_consistent hℓ T M M₀ (noLeafFn s b) (yesLeafFn c₀)).1 heq.symm
      have heval : T.eval (noInstance M s b) = true := by
        have heq_ev : T.eval (noInstance M s b) = T.eval (yesInstance M₀ c₀) :=
          T.eval_eq_of_forall_mem_queries fun y hy =>
            multilevelTalagrand_eq_of_outcomeConsistent hℓ hcon hy
        rw [heq_ev]
        exact (mem_filter.1 hmem).2.1
      rw [Finset.sum_eq_single (finalO M (noLeafFn s b)), ite_eq_left rfl, ite_eq_left heval]
      · intro O _ hne
        simp [hne.symm]
      · intro h
        exact absurd hm h
    · rw [Finset.sum_eq_zero fun O hO =>
        ite_eq_right (fun h : finalO M (noLeafFn s b) = O => hm (h ▸ hO))]
      split_ifs <;> norm_num
  calc _ = 𝔼 M : MultiplexerTree n r ℓ, 𝔼 s : Fin n, 𝔼 b : LeafBits (2 ^ r) ℓ,
            ∑ O ∈ goodAccOutcomes hℓ K' T,
              if outcomeConsistent hℓ M (noLeafFn s b) O then (1 : ℝ) else 0 := by
          simp_rw [← Finset.expect_sum_comm]
    _ ≤ 𝔼 M : MultiplexerTree n r ℓ, 𝔼 s : Fin n, 𝔼 b : LeafBits (2 ^ r) ℓ,
          if T.eval (noInstance M s b) = true then (1 : ℝ) else 0 :=
        Finset.expect_le_expect fun M _ => Finset.expect_le_expect fun s _ =>
          Finset.expect_le_expect fun b _ => hpt M s b

/-- **Main adaptive indistinguishability bound** ([Chen et al., §4][ChenChenCuiPiresStockwell2025]):
for any `n ≥ 16` (`r = Nat.sqrt n`), `ℓ ≥ 1`, `1 ≤ t ≤ r / 2`, `q ≤ r / 2`, and any deterministic
adaptive `DecisionTree (BitString n) Bool` of depth at most `q`, the distinguishing advantage
between `D_yes` and `D_no` is bounded explicitly by the dangerous-set fraction plus the bad-outcome
probability `(2 * ℓ + 1) * q ^ 2 / 2 ^ t`. -/
theorem adaptive_tree_advantage_le {n ℓ t q : ℕ} (hn : 16 ≤ n) (hℓ : 1 ≤ ℓ)
    (ht1 : 1 ≤ t) (htr : t ≤ Nat.sqrt n / 2) (hq : q ≤ Nat.sqrt n / 2)
    (T : DecisionTree (BitString n) Bool) (hTd : T.depth ≤ q) :
    let r := Nat.sqrt n
    (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
        if T.eval (yesInstance M c) = true then (1 : ℝ) else 0) -
      (𝔼 M : MultiplexerTree n r ℓ, 𝔼 s : Fin n, 𝔼 b : LeafBits (2 ^ r) ℓ,
        if T.eval (noInstance M s b) = true then (1 : ℝ) else 0) ≤
      ((4 : ℝ) ^ (2 * ℓ - 1) * ((64 * r * t : ℕ) : ℝ) *
          (2 * (q : ℝ)) ^ (1 + 1 / (2 * (ℓ : ℝ)))) / (n : ℝ) +
        (((2 * ℓ + 1) * q ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ t := by
  classical
  dsimp only
  let r := Nat.sqrt n
  have hr4 : 4 ≤ r := Nat.le_sqrt.2 (by omega)
  have hrn : n < (r + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt n
  let T' := pruneToMiddleBand n r T
  have hT'd : T'.depth ≤ q := (depth_pruneToMiddleBand_le n r T).trans hTd
  have hT'mid : ∀ x ∈ T'.allQueries, inMiddleBand n r x :=
    inMiddleBand_of_mem_allQueries_prune n r T
  have heval_yes : ∀ (M : MultiplexerTree n r ℓ) (c : LeafBits (2 ^ r) ℓ),
      T.eval (yesInstance M c) = T'.eval (yesInstance M c) :=
    fun M c => (eval_pruneToMiddleBand_eq M (yesLeafFn c) T).symm
  have heval_no : ∀ (M : MultiplexerTree n r ℓ) (s : Fin n) (b : LeafBits (2 ^ r) ℓ),
      T.eval (noInstance M s b) = T'.eval (noInstance M s b) :=
    fun M s b => (eval_pruneToMiddleBand_eq M (noLeafFn s b) T).symm
  simp_rw [heval_yes, heval_no]
  let K' := 16 * r * t
  let GoodAcc := goodAccOutcomes (r := r) hℓ K' T'
  let δ : ℝ := ((4 : ℝ) ^ (2 * ℓ - 1) * ((64 * r * t : ℕ) : ℝ) *
      (2 * (q : ℝ)) ^ (1 + 1 / (2 * (ℓ : ℝ)))) / (n : ℝ)
  have ⟨hyes_split, hsum_yes_le⟩ := goodAcc_yes_bounds (r := r) (ℓ := ℓ) (K' := K') (by omega) hℓ T'
  have hsum_no_le := goodAcc_no_sum_le (r := r) (ℓ := ℓ) (K' := K') hℓ T'
  have hperO : ∀ O ∈ GoodAcc,
      (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
          if outcomeConsistent hℓ M (yesLeafFn c) O then (1 : ℝ) else 0) -
        (𝔼 M : MultiplexerTree n r ℓ, 𝔼 s : Fin n, 𝔼 b : LeafBits (2 ^ r) ℓ,
          if outcomeConsistent hℓ M (noLeafFn s b) O then (1 : ℝ) else 0) ≤
        δ * (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
          if outcomeConsistent hℓ M (yesLeafFn c) O then (1 : ℝ) else 0) := fun O hO => by
    obtain ⟨⟨M₀, c₀⟩, hmem, rfl⟩ := mem_image.1 hO
    obtain ⟨_, _, hgd⟩ := mem_filter.1 hmem
    have hlike := yes_sub_no_consistent_le (by omega : 0 < n) hℓ
      (outcomeOf hℓ M₀ (yesLeafFn c₀) (T'.queries (yesInstance M₀ c₀))) hgd.2
    refine hlike.trans (mul_le_mul_of_nonneg_right ?_
      (Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num))
    have hQmid : ∀ x ∈ T'.queries (yesInstance M₀ c₀), inMiddleBand n r x :=
      fun x hx => hT'mid x (T'.queries_subset_allQueries _ hx)
    have hQcard : #(T'.queries (yesInstance M₀ c₀)) ≤ q := (T'.card_queries_le_depth _).trans hT'd
    have hD := card_totalDangerousSet_le_of_good hℓ M₀ (yesLeafFn c₀) hQmid
      (by dsimp only [K']; nlinarith) hgd
    have h4K : 4 * K' = 64 * r * t := by dsimp only [K']; ring
    rw [h4K] at hD
    refine div_le_div_of_nonneg_right (hD.trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hQcard) (by norm_num)) (by positivity))
      (by positivity)
  have hsum_diff : (∑ O ∈ GoodAcc, 𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
        if outcomeConsistent hℓ M (yesLeafFn c) O then (1 : ℝ) else 0) -
      (∑ O ∈ GoodAcc, 𝔼 M : MultiplexerTree n r ℓ, 𝔼 s : Fin n, 𝔼 b : LeafBits (2 ^ r) ℓ,
        if outcomeConsistent hℓ M (noLeafFn s b) O then (1 : ℝ) else 0) ≤ δ := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ O ∈ GoodAcc, δ * (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
              if outcomeConsistent hℓ M (yesLeafFn c) O then (1 : ℝ) else 0) :=
            Finset.sum_le_sum hperO
      _ = δ * ∑ O ∈ GoodAcc, 𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
            if outcomeConsistent hℓ M (yesLeafFn c) O then (1 : ℝ) else 0 :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hsum_yes_le (by positivity)
      _ = δ := mul_one δ
  have hbad := prob_not_good_finalOutcome_le hℓ hr4 hrn (by omega) ht1 htr hq T' hT'd hT'mid
  dsimp only at hbad
  dsimp only [GoodAcc, δ, K', r] at hyes_split hsum_no_le hsum_diff hbad ⊢
  linarith

end Cslib.BitString.NearSqrtMono
