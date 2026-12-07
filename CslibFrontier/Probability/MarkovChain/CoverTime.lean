/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MarkovChain.RandomWalk
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Commute time and cover time of simple random walks on finite graphs

This module extends `Cslib.Probability.MarkovChain.RandomWalk` with the classical **commute-time**
and **cover-time** upper bounds of Aleliunas–Karp–Lipton–Lovász–Rackoff [AleliunasEtAl1979]
(see also [LevinPeres2017], Chapter 10):

1. **Exact finite-set visit survival and cover time (`visitSurvival`, `visitTime`,
   `coverSurvival`, `coverTime`):**
   For any Markov chain `P : MarkovChain V` and finite target set `S : Finset V`,
   `visitSurvival P S t x` is the exact probability `P_x(τ_S > t)` that the chain started at `x`
   has not visited all vertices of `S` by time `t`, and
   `visitTime P S x := ∑' t, visitSurvival P S t x`
   is the exact expected visit time `E_x[τ_S]` in `ℝ≥0∞`. Setting `S = Finset.univ` defines the
   exact cover survival `coverSurvival P t s` and expected cover time `coverTime P s`.
   Conditioning on the first visit to `v` gives the subadditivity bound
   `visitTime P (insert v S) x ≤ hittingTime P v x + visitTime P S v` (`visitTime_insert_le`).
2. **Sharp adjacent-edge commute-time bound (`commuteTime_randomWalk_le_of_adj`):**
   On any finite connected simple graph `G` with `m = #G.edgeFinset` edges and adjacent vertices
   `u ~ v`, the real harmonic potential `φ(x) := (E_x[τ_v] - E_x[τ_u]) / (2 * m)` satisfies
   `(L φ)(x) = [x = u] - [x = v]` directly from `hittingTime_eq_of_ne` and
   `degree_add_sum_hittingTime_randomWalk`. Evaluating the Dirichlet energy
   `∑ x, φ x * (L φ) x = (1 / 2) ∑_{x ~ y} (φ x - φ y) ^ 2` gives
   `(φ u - φ v) ^ 2 ≤ φ u - φ v`, hence
   `commuteTime (randomWalk G) u v = E_u[τ_v] + E_v[τ_u] ≤ 2 * #G.edgeFinset`.
3. **Aleliunas–Karp–Lipton–Lovász–Rackoff cover-time bound (`coverTime_randomWalk_le`):**
   Every connected finite simple graph admits a spanning-tree Euler tour from any start vertex `s`
   visiting every vertex and pairing its `|V| - 1` undirected tree edges into matched forward and
   reverse traversals. Applying `visitTime_insert_le` along the tour and
   `commuteTime_randomWalk_le_of_adj` to each paired edge gives
   `coverTime (randomWalk G) s ≤ 2 * #G.edgeFinset * (Fintype.card V - 1)`.

## Main definitions

* `Cslib.Probability.MarkovChain.commuteTime`: expected commute time `E_u[τ_v] + E_v[τ_u]`.
* `Cslib.Probability.MarkovChain.visitSurvival`, `Cslib.Probability.MarkovChain.visitTime`:
  survival probability `P_x(τ_S > t)` and expected time `E_x[τ_S]` to visit all vertices of `S`.
* `Cslib.Probability.MarkovChain.coverSurvival`, `Cslib.Probability.MarkovChain.coverTime`:
  cover survival `P_s(τ_cov > t)` and expected cover time `E_s[τ_cov]`.

## Main results

* `Cslib.Probability.MarkovChain.visitTime_insert_le`: subadditivity
  `E_x[τ_{insert v S}] ≤ E_x[τ_v] + E_v[τ_S]`.
* `Cslib.Probability.MarkovChain.mul_coverSurvival_le_coverTime`: Markov's inequality
  `(t + 1) * P_s(τ_cov > t) ≤ E_s[τ_cov]`.
* `Cslib.Probability.MarkovChain.commuteTime_randomWalk_le_of_adj`:
  `E_u[τ_v] + E_v[τ_u] ≤ 2 * |E|` for every edge `{u, v}` of a connected simple graph
  [AleliunasEtAl1979], [LevinPeres2017].
* `Cslib.Probability.MarkovChain.coverTime_randomWalk_le`:
  `E_s[τ_cov] ≤ 2 * |E| * (|V| - 1)` for every connected simple graph and start vertex `s`
  [AleliunasEtAl1979].

## References

* [R. Aleliunas, R. M. Karp, R. J. Lipton, L. Lovász, C. Rackoff, *Random Walks, Universal
  Traversal Sequences, and the Complexity of Maze Problems*][AleliunasEtAl1979]
* [D. A. Levin, Y. Peres, *Markov Chains and Mixing Times*, Chapter 10][LevinPeres2017]
-/

public section

namespace Cslib.Probability.MarkovChain

open Finset SimpleGraph
open scoped ENNReal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Part 1: Commute time, finite-set visit time, and cover time -/

/-- The **expected commute time** between `u` and `v`: the expected number of steps from `u` to
hit `v` plus the expected number of steps from `v` to hit `u`. -/
@[expose] noncomputable def commuteTime (P : MarkovChain V) (u v : V) : ℝ≥0∞ :=
  hittingTime P v u + hittingTime P u v

/-- `visitSurvival P S t x` is the probability `P_x(τ_S > t)` that the chain started at `x` has
not visited every vertex of `S` by time `t`. -/
@[expose] noncomputable def visitSurvival (P : MarkovChain V) : Finset V → ℕ → V → ℝ≥0∞
  | S, 0, x => if S.erase x = ∅ then 0 else 1
  | S, t + 1, x => if S.erase x = ∅ then 0 else ∑ y, P x y * visitSurvival P (S.erase x) t y

/-- The **expected visit time** `E_x[τ_S] = ∑' t, P_x(τ_S > t)` to visit every vertex of `S`
starting from `x`. -/
@[expose] noncomputable def visitTime (P : MarkovChain V) (S : Finset V) (x : V) : ℝ≥0∞ :=
  ∑' t, visitSurvival P S t x

/-- `coverSurvival P t s` is the probability `P_s(τ_cov > t)` that the chain started at `s` has not
visited all vertices of `V` by time `t`. -/
@[expose] noncomputable def coverSurvival (P : MarkovChain V) (t : ℕ) (s : V) : ℝ≥0∞ :=
  visitSurvival P Finset.univ t s

/-- The **expected cover time** `E_s[τ_cov] = ∑' t, P_s(τ_cov > t)` of `P` from start state `s`. -/
@[expose] noncomputable def coverTime (P : MarkovChain V) (s : V) : ℝ≥0∞ :=
  visitTime P Finset.univ s

section VisitTimeAPI

variable {P : MarkovChain V}

theorem visitSurvival_of_erase_eq_empty {S : Finset V} {x : V} (h : S.erase x = ∅) (t : ℕ) :
    visitSurvival P S t x = 0 := by
  cases t <;> simp [visitSurvival, h]

@[simp]
theorem visitSurvival_empty (t : ℕ) (x : V) : visitSurvival P ∅ t x = 0 :=
  visitSurvival_of_erase_eq_empty (by simp) t

@[simp]
theorem visitSurvival_singleton_self (x : V) (t : ℕ) : visitSurvival P {x} t x = 0 :=
  visitSurvival_of_erase_eq_empty (by simp) t

theorem visitSurvival_insert_self (S : Finset V) (t : ℕ) (x : V) :
    visitSurvival P (insert x S) t x = visitSurvival P S t x := by
  cases t <;> simp [visitSurvival]

theorem visitTime_insert_self (S : Finset V) (x : V) :
    visitTime P (insert x S) x = visitTime P S x := by
  simp only [visitTime, visitSurvival_insert_self]

@[simp]
theorem visitTime_empty (x : V) : visitTime P ∅ x = 0 := by
  simp [visitTime]

@[simp]
theorem visitTime_singleton_self (x : V) : visitTime P {x} x = 0 := by
  simp [visitTime]

theorem visitSurvival_le_one : ∀ (t : ℕ) (S : Finset V) (x : V), visitSurvival P S t x ≤ 1
  | 0, S, x => by unfold visitSurvival; split_ifs <;> simp
  | t + 1, S, x => by
    unfold visitSurvival
    split_ifs
    · exact zero_le
    · calc ∑ y, P x y * visitSurvival P (S.erase x) t y
          ≤ ∑ y, P x y * 1 :=
            sum_le_sum fun y _ => mul_le_mul_right (visitSurvival_le_one t _ y) _
        _ = 1 := by simp [sum_apply P x]

theorem visitSurvival_mono :
    ∀ (t : ℕ) {S₁ S₂ : Finset V}, S₁ ⊆ S₂ → ∀ x : V,
      visitSurvival P S₁ t x ≤ visitSurvival P S₂ t x
  | 0, S₁, S₂, hsub, x => by
    unfold visitSurvival
    split_ifs with h1 h2 h3
    · exact le_rfl
    · exact zero_le
    · exfalso; exact h1 (Finset.subset_empty.mp (h3 ▸ Finset.erase_subset_erase x hsub))
    · exact le_rfl
  | t + 1, S₁, S₂, hsub, x => by
    unfold visitSurvival
    split_ifs with h1 h2 h3
    · exact le_rfl
    · exact zero_le
    · exfalso; exact h1 (Finset.subset_empty.mp (h3 ▸ Finset.erase_subset_erase x hsub))
    · exact sum_le_sum fun y _ =>
        mul_le_mul_right (visitSurvival_mono t (Finset.erase_subset_erase x hsub) y) _

theorem visitTime_mono {S₁ S₂ : Finset V} (hsub : S₁ ⊆ S₂) (x : V) :
    visitTime P S₁ x ≤ visitTime P S₂ x :=
  tsum_le_tsum fun t => visitSurvival_mono t hsub x

theorem visitSurvival_succ_le :
    ∀ (t : ℕ) (S : Finset V) (x : V), visitSurvival P S (t + 1) x ≤ visitSurvival P S t x
  | 0, S, x => by
    unfold visitSurvival
    split_ifs with h
    · exact le_rfl
    · calc ∑ y, P x y * visitSurvival P (S.erase x) 0 y
          ≤ ∑ y, P x y * 1 :=
            sum_le_sum fun y _ => mul_le_mul_right (visitSurvival_le_one 0 _ y) _
        _ = 1 := by simp [sum_apply P x]
  | t + 1, S, x => by
    unfold visitSurvival
    split_ifs with h
    · exact le_rfl
    · exact sum_le_sum fun y _ => mul_le_mul_right (visitSurvival_succ_le t _ y) _

theorem visitSurvival_antitone (S : Finset V) (x : V) :
    Antitone fun t => visitSurvival P S t x :=
  antitone_nat_of_succ_le fun t => visitSurvival_succ_le t S x

/-- Visiting a singleton set `{v}` agrees identically with `survival P v`. -/
theorem visitSurvival_singleton (v : V) :
    ∀ (t : ℕ) (x : V), visitSurvival P {v} t x = survival P v t x
  | 0, x => by
    by_cases h : x = v
    · subst h; simp [visitSurvival, survival_self]
    · have hne : ({v} : Finset V).erase x ≠ ∅ := by
        rw [Finset.erase_eq_of_notMem (by simp [h])]; simp
      simp only [visitSurvival, hne, ↓reduceIte, survival_zero_of_ne h]
  | t + 1, x => by
    by_cases h : x = v
    · subst h; simp [visitSurvival, survival_self]
    · have her : ({v} : Finset V).erase x = {v} := Finset.erase_eq_of_notMem (by simp [h])
      simp only [visitSurvival, her, (Finset.singleton_nonempty _).ne_empty, ↓reduceIte,
          survival_succ_of_ne h]
      exact sum_congr rfl fun y _ => by rw [visitSurvival_singleton v t y]

private theorem sum_range_survival_le_hittingTime (v : V) :
    ∀ (N : ℕ) (x : V), ∑ t ∈ range N, survival P v t x ≤ hittingTime P v x
  | 0, _ => by simp
  | N + 1, x => by
    by_cases h : x = v
    · subst h; simp [survival_self]
    · rw [sum_range_succ', survival_zero_of_ne h, add_comm, hittingTime_eq_of_ne h]
      simp_rw [survival_succ_of_ne h]
      rw [sum_comm]
      gcongr with y
      rw [← mul_sum]
      exact mul_le_mul_right (sum_range_survival_le_hittingTime v N y) _

private theorem tsum_survival_le_hittingTime (v x : V) :
    ∑' t, survival P v t x ≤ hittingTime P v x :=
  ENNReal.tsum_le_of_sum_range_le fun N => sum_range_survival_le_hittingTime v N x

/-- Expected visit time of `{v}` is at most the expected hitting time of `v`. -/
theorem visitTime_singleton_le (v x : V) : visitTime P {v} x ≤ hittingTime P v x := by
  simp only [visitTime, visitSurvival_singleton]
  exact tsum_survival_le_hittingTime v x

/-- When all hitting times of `v` are finite, expected visit time of `{v}` equals `hittingTime`. -/
theorem visitTime_singleton_of_forall_ne_top {v : V} (hfin : ∀ y : V, hittingTime P v y ≠ ⊤)
    (x : V) : visitTime P {v} x = hittingTime P v x := by
  refine le_antisymm (visitTime_singleton_le v x) ?_
  set M := univ.sup fun y => hittingTime P v y
  have hM_ne_top : M ≠ ⊤ := (Finset.sup_lt_iff ENNReal.zero_lt_top).mpr
    (fun y _ => (hfin y).lt_top) |>.ne
  have hbound : ∀ (N : ℕ) (y : V),
      hittingTime P v y ≤ (∑ t ∈ range N, survival P v t y) + survival P v N y * M := by
    intro N
    induction N with
    | zero =>
      intro y
      by_cases hy : y = v
      · subst hy; simp
      · rw [range_zero, sum_empty, zero_add, survival_zero_of_ne hy, one_mul]
        exact Finset.le_sup (f := fun z => hittingTime P v z) (mem_univ y)
    | succ N ih =>
      intro y
      by_cases hy : y = v
      · subst hy; simp
      · calc hittingTime P v y
            = 1 + ∑ z, P y z * hittingTime P v z := hittingTime_eq_of_ne hy
          _ ≤ 1 + ∑ z, P y z * ((∑ t ∈ range N, survival P v t z) + survival P v N z * M) := by
              gcongr with z
              exact ih z
          _ = (1 + ∑ t ∈ range N, ∑ z, P y z * survival P v t z) +
                (∑ z, P y z * survival P v N z) * M := by
              simp_rw [mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul, mul_sum]
              rw [sum_comm, add_assoc]
          _ = (∑ t ∈ range (N + 1), survival P v t y) + survival P v (N + 1) y * M := by
              rw [sum_range_succ', survival_zero_of_ne hy, add_comm (∑ t ∈ range N, _)]
              simp_rw [survival_succ_of_ne hy]
  have hle_add : ∀ N : ℕ, hittingTime P v x ≤ visitTime P {v} x + M * M / (N + 1 : ℕ) := by
    intro N
    have hsum_le_vt : ∑ t ∈ range N, survival P v t x ≤ visitTime P {v} x := by
      rw [visitTime]
      simp_rw [visitSurvival_singleton]
      exact sum_le_tsum _
    have h1 : hittingTime P v x ≤ visitTime P {v} x + survival P v N x * M :=
      (hbound N x).trans (add_le_add_left hsum_le_vt _)
    have hN0 : ((N + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    have hsurv_le : survival P v N x ≤ M / (N + 1 : ℕ) := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl hN0) (Or.inl (ENNReal.natCast_ne_top _)), mul_comm]
      have hmk : ((N + 1 : ℕ) : ℝ≥0∞) * survival P v N x ≤ hittingTime P v x := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          mul_survival_le_hittingTime (P := P) v N x
      have hxM : hittingTime P v x ≤ M :=
        Finset.le_sup (f := fun z => hittingTime P v z) (mem_univ x)
      exact hmk.trans hxM
    refine h1.trans (add_le_add_right ?_ _)
    calc survival P v N x * M
        ≤ (M / (N + 1 : ℕ)) * M := mul_le_mul_left hsurv_le M
      _ = M * M / (N + 1 : ℕ) := by rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hMM_ne_top : M * M ≠ ⊤ := ENNReal.mul_ne_top hM_ne_top hM_ne_top
  obtain ⟨N, hN⟩ := exists_nat_gt ((M * M / ε).toReal)
  have hε0 : (ε : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hε.ne'
  have hN0 : ((N + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  have hdiv_lt : M * M / (N + 1 : ℕ) ≤ ε := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl hN0) (Or.inl (ENNReal.natCast_ne_top _))]
    have hdiv_top : M * M / ε ≠ ⊤ := ENNReal.div_ne_top hMM_ne_top hε0
    have hle_N : M * M / ε ≤ (N + 1 : ℕ) := by
      rw [← ENNReal.ofReal_toReal hdiv_top]
      calc ENNReal.ofReal (M * M / ε).toReal
          ≤ ENNReal.ofReal (N : ℝ) := ENNReal.ofReal_le_ofReal hN.le
        _ = (N : ℝ≥0∞) := ENNReal.ofReal_natCast N
        _ ≤ (N + 1 : ℕ) := by exact_mod_cast Nat.le_succ N
    calc M * M = (M * M / ε) * ε := (ENNReal.div_mul_cancel hε0 ENNReal.coe_ne_top).symm
      _ ≤ (N + 1 : ℕ) * ε := mul_le_mul_left hle_N _
      _ = ε * (N + 1 : ℕ) := mul_comm _ _
  exact (hle_add N).trans (add_le_add_right hdiv_lt _)

/-- **Markov's inequality for cover time**: `(t + 1) * P_s(τ_cov > t) ≤ E_s[τ_cov]`. -/
theorem mul_coverSurvival_le_coverTime (t : ℕ) (s : V) :
    (t + 1 : ℝ≥0∞) * coverSurvival P t s ≤ coverTime P s := by
  calc (t + 1 : ℝ≥0∞) * coverSurvival P t s
      = ∑ i ∈ range (t + 1), coverSurvival P t s := by simp
    _ ≤ ∑ i ∈ range (t + 1), coverSurvival P i s :=
        sum_le_sum fun i hi =>
          visitSurvival_antitone Finset.univ s (Nat.lt_succ_iff.1 (mem_range.1 hi))
    _ ≤ coverTime P s := sum_le_tsum _

private theorem firstHit_self_zero (x : V) : firstHit P x 0 x = 1 := by
  have h := sum_firstHit_add_survival (P := P) x 0 x
  simpa [survival_self] using h

/-- Stepwise strong-Markov survival decomposition for inserting a vertex `v` into `S`. -/
private theorem visitSurvival_insert_le_add_sum (S : Finset V) (v : V) :
    ∀ (t : ℕ) (x : V), visitSurvival P (insert v S) t x ≤
      survival P v t x + ∑ j ∈ range (t + 1), firstHit P v j x * visitSurvival P S (t - j) v
  | 0, x => by
    rcases eq_or_ne x v with rfl | hx
    · simp [firstHit_self_zero, visitSurvival_insert_self]
    · exact survival_zero_of_ne hx ▸ le_add_right (visitSurvival_le_one 0 _ x)
  | t + 1, x => by
    rcases eq_or_ne x v with rfl | hxv
    · simp [sum_range_succ', firstHit_self_zero, firstHit_self_succ, visitSurvival_insert_self]
    · have hne : (insert v S).erase x ≠ ∅ := by
        intro hemp
        have hv : v ∈ (insert v S).erase x :=
          Finset.mem_erase.mpr ⟨hxv.symm, Finset.mem_insert_self v S⟩
        rw [hemp] at hv; exact Finset.notMem_empty v hv
      calc visitSurvival P (insert v S) (t + 1) x
          = ∑ y, P x y * visitSurvival P ((insert v S).erase x) t y := by
            simp [visitSurvival, hne]
        _ ≤ ∑ y, P x y * visitSurvival P (insert v S) t y :=
            sum_le_sum fun y _ =>
              mul_le_mul_right (visitSurvival_mono t (Finset.erase_subset x _) y) _
        _ ≤ ∑ y, P x y * (survival P v t y +
              ∑ j ∈ range (t + 1), firstHit P v j y * visitSurvival P S (t - j) v) :=
            sum_le_sum fun y _ =>
              mul_le_mul_right (visitSurvival_insert_le_add_sum S v t y) _
        _ = survival P v (t + 1) x +
              ∑ j ∈ range (t + 2), firstHit P v j x * visitSurvival P S (t + 1 - j) v := by
            rw [survival_succ_of_ne hxv, sum_range_succ', firstHit_zero_of_ne hxv, zero_mul,
              add_zero]
            simp_rw [firstHit_succ_of_ne hxv, Nat.add_sub_add_right, sum_mul]
            rw [sum_comm, ← sum_add_distrib]
            refine sum_congr rfl fun y _ => ?_
            simp_rw [mul_assoc, ← mul_sum, ← mul_add]

/-- **Subadditivity of finite-set visit time**: to visit every vertex of `insert v S` from `x`,
one can first hit `v` from `x` and then visit all of `S` from `v`. -/
theorem visitTime_insert_le (S : Finset V) (v x : V) :
    visitTime P (insert v S) x ≤ hittingTime P v x + visitTime P S v := by
  have hcauchy : (∑' j, firstHit P v j x) * ∑' n, visitSurvival P S n v =
      ∑' n, ∑ k ∈ range (n + 1), firstHit P v k x * visitSurvival P S (n - k) v := by
    simp_rw [← Nat.sum_antidiagonal_eq_sum_range_succ fun k l =>
        firstHit P v k x * visitSurvival P S l v,
      ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    rw [← tsum_prod' (f := fun p : ℕ × ℕ => firstHit P v p.1 x * visitSurvival P S p.2 v),
      ← HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq, tsum_sigma']
    exact tsum_congr fun _ =>
      Finset.tsum_subtype _ fun ij : ℕ × ℕ => firstHit P v ij.1 x * visitSurvival P S ij.2 v
  calc visitTime P (insert v S) x
      ≤ ∑' t, (survival P v t x +
          ∑ j ∈ range (t + 1), firstHit P v j x * visitSurvival P S (t - j) v) :=
        tsum_le_tsum fun t => visitSurvival_insert_le_add_sum S v t x
    _ = (∑' t, survival P v t x) + (∑' j, firstHit P v j x) * visitTime P S v := by
        rw [tsum_add, visitTime, hcauchy]
    _ ≤ hittingTime P v x + 1 * visitTime P S v :=
        add_le_add (tsum_survival_le_hittingTime v x)
          (mul_le_mul_left (tsum_firstHit_le_one v x) _)
    _ = hittingTime P v x + visitTime P S v := by rw [one_mul]

/-- Consecutive vertex pairs along a vertex list `l`. -/
private def stepPairs : List V → List (V × V)
  | [] | [_] => []
  | a :: b :: t => (a, b) :: stepPairs (b :: t)

private theorem visitTime_toFinset_le_sum_stepPairs :
    ∀ (l : List V) (s : V), l.head? = some s →
      visitTime P l.toFinset s ≤ ((stepPairs l).map fun e => hittingTime P e.2 e.1).sum
  | [], _, h => by cases h
  | [a], s, h => by
    injection h with hEq; subst hEq; simp [stepPairs]
  | a :: b :: t, s, h => by
    injection h with hEq; subst hEq
    have hmem : b ∈ (b :: t).toFinset := List.mem_toFinset.mpr (List.mem_cons_self ..)
    calc visitTime P (a :: b :: t).toFinset a
        = visitTime P (insert a (b :: t).toFinset) a := by simp
      _ = visitTime P (b :: t).toFinset a := visitTime_insert_self _ a
      _ = visitTime P (insert b (b :: t).toFinset) a := by rw [Finset.insert_eq_of_mem hmem]
      _ ≤ hittingTime P b a + visitTime P (b :: t).toFinset b := visitTime_insert_le _ b a
      _ ≤ hittingTime P b a + ((stepPairs (b :: t)).map fun e => hittingTime P e.2 e.1).sum :=
          add_le_add_right (visitTime_toFinset_le_sum_stepPairs (b :: t) b rfl) _
      _ = ((stepPairs (a :: b :: t)).map fun e => hittingTime P e.2 e.1).sum := by
          simp [stepPairs]

end VisitTimeAPI

/-! ### Part 2: Sharp adjacent-edge commute-time bound via the harmonic potential -/

section CommuteTime

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Harmonic potential equation** for the simple random walk hitting time `h_v(x) = E_x[τ_v]`:
for every vertex `x` of a finite connected graph `G`,
`deg(x) * h_v(x) - ∑_{y ~ x} h_v(y) = deg(x) - (if x = v then 2 * |E| else 0)`. -/
private theorem laplacian_hittingTime_toReal (hG : G.Connected) (v x : V) :
    (G.degree x : ℝ) * (hittingTime (randomWalk G) v x).toReal -
      ∑ y ∈ G.neighborFinset x, (hittingTime (randomWalk G) v y).toReal =
      (G.degree x : ℝ) - if x = v then 2 * (#G.edgeFinset : ℝ) else 0 := by
  have hne_top (y : V) : hittingTime (randomWalk G) v y ≠ ⊤ := hittingTime_randomWalk_ne_top hG v y
  by_cases hxv : x = v
  · subst hxv
    simp only [hittingTime_self, ENNReal.toReal_zero, mul_zero, zero_sub, ↓reduceIte]
    rcases (G.degree x).eq_zero_or_pos with hd0 | hdpos
    · have hemp : G.neighborFinset x = ∅ := by
        rw [← Finset.card_eq_zero, card_neighborFinset_eq_degree, hd0]
      have hedge0 : #G.edgeFinset = 0 := by
        have hsum := G.sum_degrees_eq_twice_card_edges
        have hall : ∀ y : V, G.degree y = 0 := fun y => by
          by_contra hdy
          have hpos : 0 < G.degree y := Nat.pos_of_ne_zero hdy
          obtain ⟨z, hz⟩ := Finset.card_pos.mp
            (show 0 < (G.neighborFinset y).card by rwa [G.card_neighborFinset_eq_degree])
          have hyz : G.Adj y z := (mem_neighborFinset G y z).mp hz
          obtain ⟨p⟩ := hG x y
          cases p with
          | nil => exact (Nat.ne_of_gt hyz.degree_pos_left) hd0
          | @cons _ w _ hxw _ => exact (Nat.ne_of_gt hxw.degree_pos_left) hd0
        have h0 : ∑ y : V, G.degree y = 0 := Finset.sum_eq_zero fun y _ => hall y
        omega
      simp [hemp, hd0, hedge0]
    · have hdeg_eq := degree_add_sum_hittingTime_randomWalk hG hdpos
      have hsum_ne : ∑ u ∈ G.neighborFinset x, hittingTime (randomWalk G) x u ≠ ⊤ :=
        (ENNReal.sum_lt_top.mpr fun u _ => (hne_top u).lt_top).ne
      have hreal := congrArg ENNReal.toReal hdeg_eq
      rw [ENNReal.toReal_add (ENNReal.natCast_ne_top _) hsum_ne, ENNReal.toReal_natCast,
        ENNReal.toReal_sum (fun u _ => hne_top u), ENNReal.toReal_mul, ENNReal.toReal_ofNat,
        ENNReal.toReal_natCast] at hreal
      linarith
  · simp only [hxv, ↓reduceIte, sub_zero]
    have hdpos : 0 < G.degree x := by
      obtain ⟨p⟩ := hG x v
      cases p with
      | nil => exact absurd rfl hxv
      | @cons _ y _ hxy _ => exact hxy.degree_pos_left
    have hstep := hittingTime_eq_of_ne (P := randomWalk G) hxv
    have hdeg_ne : (G.degree x : ℝ≥0∞) ≠ 0 := by exact_mod_cast hdpos.ne'
    have hdeg_top : (G.degree x : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hmul : (G.degree x : ℝ≥0∞) * hittingTime (randomWalk G) v x =
        (G.degree x : ℝ≥0∞) + ∑ y ∈ G.neighborFinset x, hittingTime (randomWalk G) v y := by
      rw [hstep, mul_add, mul_one, mul_sum]
      congr 1
      rw [← sum_filter_add_sum_filter_not univ (G.Adj x),
        sum_eq_zero (s := univ.filter fun y => ¬ G.Adj x y) fun y hy => by
          simp [randomWalk_apply_of_not_adj hdpos (mem_filter.1 hy).2],
        add_zero, ← neighborFinset_eq_filter]
      refine sum_congr rfl fun y hy => ?_
      rw [randomWalk_apply_of_adj ((mem_neighborFinset G x y).1 hy), ← mul_assoc,
        ENNReal.mul_inv_cancel hdeg_ne hdeg_top, one_mul]
    have hsum_ne : ∑ y ∈ G.neighborFinset x, hittingTime (randomWalk G) v y ≠ ⊤ :=
      (ENNReal.sum_lt_top.mpr fun y _ => (hne_top y).lt_top).ne
    have hreal := congrArg ENNReal.toReal hmul
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_add hdeg_top hsum_ne, ENNReal.toReal_natCast,
      ENNReal.toReal_sum (fun y _ => hne_top y)] at hreal
    linarith

omit [DecidableEq V] in
/-- Discrete Green / Dirichlet energy identity for any real vertex function `φ` on `G`:
`∑ x, φ x * (deg x * φ x - ∑_{y ~ x} φ y) = (1 / 2) * ∑ x, ∑_{y ~ x} (φ x - φ y) ^ 2`. -/
private theorem sum_dirichlet_energy (φ : V → ℝ) :
    ∑ x : V, φ x * ((G.degree x : ℝ) * φ x - ∑ y ∈ G.neighborFinset x, φ y) =
      (1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ G.neighborFinset x, (φ x - φ y) ^ 2 := by
  have h1 : ∀ x : V, φ x * ((G.degree x : ℝ) * φ x - ∑ y ∈ G.neighborFinset x, φ y) =
      ∑ y ∈ G.neighborFinset x, φ x * (φ x - φ y) := fun x => by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, card_neighborFinset_eq_degree,
      nsmul_eq_mul, Finset.mul_sum]
    ring
  have hsym : ∑ x : V, ∑ y ∈ G.neighborFinset x, φ x * (φ x - φ y) =
      ∑ x : V, ∑ y ∈ G.neighborFinset x, φ y * (φ y - φ x) := by
    have hrew (f : V → V → ℝ) :
        ∑ x : V, ∑ y ∈ G.neighborFinset x, f x y =
          ∑ x : V, ∑ y : V, if G.Adj x y then f x y else 0 :=
      sum_congr rfl fun x _ => by
        rw [neighborFinset_eq_filter, Finset.sum_filter]
    rw [hrew, hrew, Finset.sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases h : G.Adj y x
    · simp [h, h.symm]
    · have h' : ¬ G.Adj x y := fun hxy => h hxy.symm
      simp [h, h']
  have hadd :
      (∑ x : V, ∑ y ∈ G.neighborFinset x, φ x * (φ x - φ y)) +
        (∑ x : V, ∑ y ∈ G.neighborFinset x, φ y * (φ y - φ x)) =
      ∑ x : V, ∑ y ∈ G.neighborFinset x, (φ x - φ y) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    ring
  simp_rw [h1]
  linarith

/-- **Adjacent-Edge Commute-Time Theorem** [AleliunasEtAl1979], [LevinPeres2017]:
for every edge `{u, v}` of a finite connected simple graph `G`, the expected commute time between
`u` and `v` under the simple random walk satisfies `E_u[τ_v] + E_v[τ_u] ≤ 2 * |E|`. -/
theorem commuteTime_randomWalk_le_of_adj (hG : G.Connected) {u v : V} (huv : G.Adj u v) :
    commuteTime (randomWalk G) u v ≤ 2 * #G.edgeFinset := by
  have hm_pos_nat : 0 < #G.edgeFinset := by
    have hdeg := huv.degree_pos_left
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hle : G.degree u ≤ ∑ x : V, G.degree x :=
      Finset.single_le_sum (f := fun x => G.degree x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
    omega
  have hm_pos : (0 : ℝ) < 2 * (#G.edgeFinset : ℝ) := by positivity
  let M : ℝ := 2 * (#G.edgeFinset : ℝ)
  let φ : V → ℝ := fun x =>
    ((hittingTime (randomWalk G) v x).toReal - (hittingTime (randomWalk G) u x).toReal) / M
  have hlap : ∀ x : V, (G.degree x : ℝ) * φ x - ∑ y ∈ G.neighborFinset x, φ y =
      (if x = u then (1 : ℝ) else 0) - (if x = v then (1 : ℝ) else 0) := fun x => by
    have hv := laplacian_hittingTime_toReal hG v x
    have hu := laplacian_hittingTime_toReal hG u x
    have hsub : (G.degree x : ℝ) * ((hittingTime (randomWalk G) v x).toReal -
          (hittingTime (randomWalk G) u x).toReal) -
        ∑ y ∈ G.neighborFinset x, ((hittingTime (randomWalk G) v y).toReal -
          (hittingTime (randomWalk G) u y).toReal) =
        (if x = u then M else 0) - (if x = v then M else 0) := by
      rw [Finset.sum_sub_distrib]
      dsimp only [M]
      linarith
    have hdiv : (G.degree x : ℝ) * φ x - ∑ y ∈ G.neighborFinset x, φ y =
        ((G.degree x : ℝ) * ((hittingTime (randomWalk G) v x).toReal -
            (hittingTime (randomWalk G) u x).toReal) -
          ∑ y ∈ G.neighborFinset x, ((hittingTime (randomWalk G) v y).toReal -
            (hittingTime (randomWalk G) u y).toReal)) / M := by
      simp only [φ]
      rw [← Finset.sum_div]
      ring
    rw [hdiv, hsub]
    have hMne : M ≠ 0 := hm_pos.ne'
    split_ifs <;> field_simp [hMne] <;> ring
  have henergy_eq : ∑ x : V, φ x * ((G.degree x : ℝ) * φ x - ∑ y ∈ G.neighborFinset x, φ y) =
      φ u - φ v := by
    simp_rw [hlap, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsq_le : (φ u - φ v) ^ 2 ≤ φ u - φ v := by
    have hterm_nonneg : ∀ x : V, 0 ≤ ∑ y ∈ G.neighborFinset x, (φ x - φ y) ^ 2 := fun x =>
      Finset.sum_nonneg fun y _ => sq_nonneg _
    have huv_ne : u ≠ v := huv.ne
    have hsub_pair : ({u, v} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    have hsum_ge :
        (∑ y ∈ G.neighborFinset u, (φ u - φ y) ^ 2) +
          (∑ y ∈ G.neighborFinset v, (φ v - φ y) ^ 2) ≤
        ∑ x : V, ∑ y ∈ G.neighborFinset x, (φ x - φ y) ^ 2 := by
      calc (∑ y ∈ G.neighborFinset u, (φ u - φ y) ^ 2) +
            (∑ y ∈ G.neighborFinset v, (φ v - φ y) ^ 2)
          = ∑ x ∈ ({u, v} : Finset V), ∑ y ∈ G.neighborFinset x, (φ x - φ y) ^ 2 := by
            rw [Finset.sum_pair huv_ne]
        _ ≤ ∑ x : V, ∑ y ∈ G.neighborFinset x, (φ x - φ y) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_pair fun x _ _ => hterm_nonneg x
    have hu_ge : (φ u - φ v) ^ 2 ≤ ∑ y ∈ G.neighborFinset u, (φ u - φ y) ^ 2 :=
      Finset.single_le_sum (f := fun y => (φ u - φ y) ^ 2) (fun _ _ => sq_nonneg _)
        ((mem_neighborFinset G u v).mpr huv)
    have hv_ge : (φ v - φ u) ^ 2 ≤ ∑ y ∈ G.neighborFinset v, (φ v - φ y) ^ 2 :=
      Finset.single_le_sum (f := fun y => (φ v - φ y) ^ 2) (fun _ _ => sq_nonneg _)
        ((mem_neighborFinset G v u).mpr huv.symm)
    have hsym_sq : (φ v - φ u) ^ 2 = (φ u - φ v) ^ 2 := by ring
    calc (φ u - φ v) ^ 2
        ≤ (1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ G.neighborFinset x, (φ x - φ y) ^ 2 := by linarith
      _ = ∑ x : V, φ x * ((G.degree x : ℝ) * φ x - ∑ y ∈ G.neighborFinset x, φ y) :=
          (sum_dirichlet_energy φ).symm
      _ = φ u - φ v := henergy_eq
  have hdiff_le_one : φ u - φ v ≤ 1 := by nlinarith
  have hdiff_eq : φ u - φ v =
      ((hittingTime (randomWalk G) v u).toReal + (hittingTime (randomWalk G) u v).toReal) / M := by
    simp only [φ, hittingTime_self, ENNReal.toReal_zero, sub_zero, zero_sub]
    ring
  rw [hdiff_eq, div_le_one hm_pos] at hdiff_le_one
  have hfin1 : hittingTime (randomWalk G) v u ≠ ⊤ := hittingTime_randomWalk_ne_top hG v u
  have hfin2 : hittingTime (randomWalk G) u v ≠ ⊤ := hittingTime_randomWalk_ne_top hG u v
  have hfin_comm : commuteTime (randomWalk G) u v ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩
  rw [← ENNReal.ofReal_toReal hfin_comm,
    show (2 : ℝ≥0∞) * #G.edgeFinset = ENNReal.ofReal M by
      simp [M, ENNReal.ofReal_mul]]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [commuteTime, ENNReal.toReal_add hfin1 hfin2]
  exact hdiff_le_one

end CommuteTime

/-! ### Part 3: Spanning-tree Euler tour and AKLLR cover-time theorem -/

section CoverTimeBound

variable {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
private theorem stepPairs_splice {pre post : List V} {p x : V} :
    List.Perm (stepPairs (pre ++ [p, x, p] ++ post))
      ((p, x) :: (x, p) :: stepPairs (pre ++ [p] ++ post)) := by
  induction pre with
  | nil =>
    cases post with
    | nil => simp [stepPairs]
    | cons q tl =>
      simp only [List.nil_append, List.cons_append, stepPairs]
      exact List.Perm.refl _
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [List.cons_append, List.nil_append, stepPairs] at ih ⊢
      exact (List.Perm.cons (a, p) ih).trans (by
        refine (List.Perm.swap (p, x) (a, p) _).trans ?_
        exact List.Perm.cons (p, x) (List.Perm.swap (x, p) (a, p) _))
    | cons b tl' =>
      simp only [List.cons_append, stepPairs] at ih ⊢
      exact (List.Perm.cons (a, b) ih).trans (by
        refine (List.Perm.swap (p, x) (a, b) _).trans ?_
        exact List.Perm.cons (p, x) (List.Perm.swap (x, p) (a, b) _))

omit [Fintype V] [DecidableRel G.Adj] in
/-- Any `G`-connected finite subset `S` of size `≥ 2` containing `s` has a non-cut vertex `x ≠ s`
(a vertex maximizing induced distance from `s`) with a neighbor `p ∈ S.erase x` such that
`S.erase x` remains `G`-connected. -/
private theorem exists_nonCutVertex_of_connected {S : Finset V} (hcard : 2 ≤ S.card)
    (hconn : ∀ a ∈ S, ∀ b ∈ S, ∃ p : G.Walk a b, ∀ z ∈ p.support, z ∈ S) {s : V} (hs : s ∈ S) :
    ∃ x ∈ S, ∃ p ∈ S.erase x, x ≠ s ∧ G.Adj p x ∧
      ∀ a ∈ S.erase x, ∀ b ∈ S.erase x, ∃ q : G.Walk a b, ∀ z ∈ q.support, z ∈ S.erase x := by
  classical
  have hex_len : ∀ a ∈ S, ∃ l, ∃ p : G.Walk a s, (∀ z ∈ p.support, z ∈ S) ∧ p.length = l :=
    fun a ha => let ⟨p, hp⟩ := hconn a ha s hs; ⟨p.length, p, hp, rfl⟩
  let d : V → ℕ := fun a => if ha : a ∈ S then Nat.find (hex_len a ha) else 0
  have hd_spec (a : V) (ha : a ∈ S) :
      ∃ p : G.Walk a s, (∀ z ∈ p.support, z ∈ S) ∧ p.length = d a := by
    simp only [d, ha, ↓reduceDIte]
    exact Nat.find_spec (hex_len a ha)
  have hd_min (a : V) (ha : a ∈ S) (p : G.Walk a s) (hp : ∀ z ∈ p.support, z ∈ S) :
      d a ≤ p.length := by
    simp only [d, ha, ↓reduceDIte]
    exact Nat.find_min' (hex_len a ha) ⟨p, hp, rfl⟩
  obtain ⟨x, hxS, hxmax⟩ := Finset.exists_max_image S d ⟨s, hs⟩
  have hx_ne_s : x ≠ s := by
    intro hxs
    have hds : d s = 0 := Nat.eq_zero_of_le_zero (hd_min s hs .nil (by simp [hs]))
    obtain ⟨y, hyS, hys⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) s
    obtain ⟨py, _, hpy_len⟩ := hd_spec y hyS
    have hdy_pos : 0 < d y := by
      rw [← hpy_len]
      cases py with
      | nil => exact absurd rfl hys
      | cons _ _ => simp
    have hle := hxmax y hyS
    rw [hxs, hds] at hle
    omega
  obtain ⟨px, hpx_S, _⟩ := hd_spec x hxS
  cases px with
  | nil => exact absurd rfl hx_ne_s
  | @cons _ p _ hxp _ =>
    have hconn_to_s : ∀ y ∈ S.erase x, ∃ q : G.Walk y s, ∀ z ∈ q.support, z ∈ S.erase x := by
      intro y hyS'
      obtain ⟨hy_ne_x, hyS⟩ := Finset.mem_erase.mp hyS'
      obtain ⟨qy, hqy_S, hqy_len⟩ := hd_spec y hyS
      refine ⟨qy, fun z hz => Finset.mem_erase.mpr ⟨?_, hqy_S z hz⟩⟩
      intro hzx
      rw [hzx] at hz
      have hlen_split := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec qy hz)
      rw [SimpleGraph.Walk.length_append] at hlen_split
      have htake_pos : 0 < (qy.takeUntil x hz).length := by
        cases htk : qy.takeUntil x hz with
        | nil => exact absurd rfl hy_ne_x
        | cons _ _ => simp
      have hdx_le := hd_min x hxS (qy.dropUntil x hz) fun w hw =>
        hqy_S w (SimpleGraph.Walk.support_dropUntil_subset_support qy hz hw)
      have hdy_le := hxmax y hyS
      omega
    refine ⟨x, hxS, p, Finset.mem_erase.mpr ⟨hxp.ne.symm, hpx_S p (by simp)⟩, hx_ne_s, hxp.symm,
      fun a ha b hb => ?_⟩
    obtain ⟨qa, hqa⟩ := hconn_to_s a ha
    obtain ⟨qb, hqb⟩ := hconn_to_s b hb
    refine ⟨qa.append qb.reverse, fun z hz => ?_⟩
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
    rcases hz with h1 | h2
    · exact hqa z h1
    · exact hqb z (by
        simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using
          List.mem_of_mem_tail h2)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Every nonempty `G`-connected subset `S : Finset V` with basepoint `s ∈ S` admits a closed
Euler tour `vs` starting at `s`, covering `S`, whose consecutive steps are a permutation of
`es ++ es.map Prod.swap` for a list `es` of `S.card - 1` edges of `G`. -/
private theorem exists_eulerTour_of_connected :
    ∀ (k : ℕ) (S : Finset V), S.card = k + 1 →
      (∀ a ∈ S, ∀ b ∈ S, ∃ p : G.Walk a b, ∀ z ∈ p.support, z ∈ S) →
      ∀ s ∈ S, ∃ (vs : List V) (es : List (V × V)),
        vs.head? = some s ∧ (∀ v ∈ S, v ∈ vs) ∧ es.length = k ∧
        (∀ e ∈ es, G.Adj e.1 e.2) ∧ List.Perm (stepPairs vs) (es ++ es.map Prod.swap)
  | 0, S, hcard, _, s, hs => by
    have hS : S = {s} := (Finset.card_eq_one.mp hcard).elim fun a ha => by
      rw [ha] at hs
      simp only [Finset.mem_singleton] at hs
      subst hs
      exact ha
    refine ⟨[s], [], rfl, fun v hv => by
      rw [hS] at hv
      simpa using hv, rfl, (fun _ h => by cases h), List.Perm.refl _⟩
  | k + 1, S, hcard, hconn, s, hs => by
    classical
    obtain ⟨x, hxS, p, hpS', hx_ne_s, hpx, hconn'⟩ :=
      exists_nonCutVertex_of_connected (by omega) hconn hs
    have hcard' : (S.erase x).card = k + 1 := by
      rw [Finset.card_erase_of_mem hxS, hcard]
      omega
    obtain ⟨vs', es', hhead', hcov', hlen', hadj', hperm'⟩ :=
      exists_eulerTour_of_connected k (S.erase x) hcard' hconn' s
        (Finset.mem_erase.mpr ⟨hx_ne_s.symm, hs⟩)
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem (hcov' p hpS')
    have hsplit' : vs' = pre ++ [p] ++ post := by
      simpa only [List.append_assoc, List.singleton_append] using hsplit
    refine ⟨pre ++ [p, x, p] ++ post, (p, x) :: es', ?_, ?_, by simp [hlen'], ?_, ?_⟩
    · cases pre with
      | nil => simpa [hsplit] using hhead'
      | cons a tl => simpa [hsplit] using hhead'
    · intro v hv
      by_cases hvx : v = x
      · subst hvx
        simp
      · have hv' : v ∈ pre ++ [p] ++ post :=
          hsplit' ▸ hcov' v (Finset.mem_erase.mpr ⟨hvx, hv⟩)
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv' ⊢
        rcases hv' with (h1 | rfl) | h2
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inr h2
    · intro e he
      rcases List.mem_cons.mp he with rfl | htl
      · exact hpx
      · exact hadj' e htl
    · have h1 := hsplit' ▸ stepPairs_splice (pre := pre) (post := post) (p := p) (x := x)
      refine h1.trans <| (List.Perm.cons (p, x) (List.Perm.cons (x, p) hperm')).trans ?_
      simp only [List.cons_append, List.map_cons, Prod.swap_prod_mk]
      exact List.Perm.cons (p, x) List.perm_middle.symm

/-- **Aleliunas–Karp–Lipton–Lovász–Rackoff Cover Time Theorem** [AleliunasEtAl1979]:
on any finite connected simple graph `G` with `n = Fintype.card V` vertices and
`m = #G.edgeFinset` edges, the expected cover time of the simple random walk from any start vertex
`s` is at most `2 * m * (n - 1)`. -/
theorem coverTime_randomWalk_le (hG : G.Connected) (s : V) :
    coverTime (randomWalk G) s ≤ 2 * (#G.edgeFinset : ℝ≥0∞) * (Fintype.card V - 1 : ℕ) := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
  have hcard : (Finset.univ : Finset V).card = (Fintype.card V - 1) + 1 := by
    rw [Finset.card_univ]; omega
  obtain ⟨vs, es, hhead, hcov, hlen, hadj, hperm⟩ :=
    exists_eulerTour_of_connected (G := G) (Fintype.card V - 1) Finset.univ hcard
      (fun a _ b _ => let ⟨p⟩ := hG a b; ⟨p, fun _ _ => Finset.mem_univ _⟩) s (Finset.mem_univ s)
  have huniv : Finset.univ ⊆ vs.toFinset := fun v _ =>
    List.mem_toFinset.mpr (hcov v (Finset.mem_univ v))
  have hsum_perm : ((stepPairs vs).map fun e => hittingTime (randomWalk G) e.2 e.1).sum =
      (es.map fun e => commuteTime (randomWalk G) e.1 e.2).sum := by
    rw [(hperm.map _).sum_eq, List.map_append, List.sum_append, List.map_map]
    clear hperm hhead hcov hlen hadj huniv
    induction es with
    | nil => simp
    | cons e tl ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
      rw [← ih, commuteTime]
      ac_rfl
  have hsum_le : (es.map fun e => commuteTime (randomWalk G) e.1 e.2).sum ≤
      es.length * (2 * (#G.edgeFinset : ℝ≥0∞)) := by
    clear hperm hhead hcov hlen huniv hsum_perm
    induction es with
    | nil => simp
    | cons e tl ih =>
      have he := commuteTime_randomWalk_le_of_adj hG (hadj e (List.mem_cons_self ..))
      have htl := ih fun e' he' => hadj e' (List.mem_cons_of_mem _ he')
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul]
      exact (add_le_add he htl).trans_eq (add_comm _ _)
  calc coverTime (randomWalk G) s
      = visitTime (randomWalk G) Finset.univ s := rfl
    _ ≤ visitTime (randomWalk G) vs.toFinset s := visitTime_mono huniv s
    _ ≤ ((stepPairs vs).map fun e => hittingTime (randomWalk G) e.2 e.1).sum :=
        visitTime_toFinset_le_sum_stepPairs vs s hhead
    _ = (es.map fun e => commuteTime (randomWalk G) e.1 e.2).sum := hsum_perm
    _ ≤ es.length * (2 * (#G.edgeFinset : ℝ≥0∞)) := hsum_le
    _ = 2 * (#G.edgeFinset : ℝ≥0∞) * (Fintype.card V - 1 : ℕ) := by rw [hlen, mul_comm]

end CoverTimeBound

end Cslib.Probability.MarkovChain
