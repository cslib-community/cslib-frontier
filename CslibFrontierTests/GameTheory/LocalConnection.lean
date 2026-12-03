/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BallPath
import CslibFrontier.GameTheory.NetworkFormation.LocalConnection.Exercises
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests and boundary witnesses for the local connection game

Ordinary `module` client exercising `Cslib.GameTheory.LocalConnection` through its public API:

* **Disconnection boundary (`Fin 3`):** the empty profile `fun _ => ∅` has
  `SimpleGraph.dist 0 1 = 0` under Mathlib's junk convention, yet `socialECost α = ⊤`, so it is
  neither a pure Nash equilibrium nor socially optimal for any `α`.
* **Sharpness of `|V| ≥ 3` in `isStableNetwork_top_iff`:** on `Fin 2`, `⊤ = starGraph 0` is stable
  at `α = 5 > 1`, whereas on `Fin 3` it is unstable.
* **Star and clique equilibria and optima (`Fin 4`, `α = 1` and `α = 3`):** both
  `starCenterProfile` and `starLeafProfile` are pure Nash equilibria for `α ≥ 1`, and
  `networkCost_one_starGraph_div_top` evaluates to `7 / 6 < 4 / 3` on `Fin 4`.
* **Price of stability strictly above `1` (`Fin 3`, `α = 3 / 2`):** every pure Nash equilibrium on
  `Fin 3` at `α = 3 / 2` has real social cost `11`, strictly exceeding the optimal complete-graph
  cost `21 / 2` (exact price of stability `22 / 21`).
* **Odd-diameter sharpness on `P₄` (`Fin 4`, `α = 2`):** `path4Profile` (`0 — 1 — 2 — 3`, with
  `1` sponsoring `{0, 2}` and `2` sponsoring `{3}`) is a pure Nash equilibrium of diameter `3`,
  witnessing `2 * √2 < 3 = √(4 · 2 + 1)` (tightness of `IsPureNash.diam_le_sqrt_four_mul_add_one`
  and the odd-parity `+ 1` term omitted in [TardosWexler2007], Theorem 19.5).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.LocalConnection

open Finset SimpleGraph Cslib.GameTheory.LocalConnection
open scoped ENNReal

/-! ### 1. Disconnection boundary on `Fin 3` -/

/-- The empty strategy profile on `Fin 3`, forming `⊥`. -/
abbrev emptyThree : Profile (Fin 3) :=
  fun _ => ∅

/-- Mathlib's `SimpleGraph.dist` returns `0` on unreachable vertices of `emptyThree`. -/
theorem dist_emptyThree_zero : (formedGraph emptyThree).dist 0 1 = 0 := by
  simp only [formedGraph_empty, dist_bot]

/-- `socialECost` evaluates to `⊤` on the disconnected profile `emptyThree`. -/
theorem socialECost_emptyThree_eq_top (α : ℝ) : socialECost α emptyThree = ⊤ := by
  rw [socialECost_eq_top_iff]
  simp only [formedGraph_empty, not_connected_bot, not_false_eq_true]

/-- For every `α : ℝ` (in particular `α > 0`), the empty profile on `Fin 3` is not a pure Nash
equilibrium. -/
theorem not_isPureNash_emptyThree (α : ℝ) : ¬ IsPureNash α emptyThree :=
  fun hs => hs.socialECost_ne_top (socialECost_emptyThree_eq_top α)

/-- For every `α : ℝ`, the empty profile on `Fin 3` is not socially optimal. -/
theorem not_isSocialOptimum_emptyThree (α : ℝ) : ¬ IsSocialOptimum α emptyThree := by
  intro hopt
  have hle := hopt (starCenterProfile 0)
  rw [socialECost_emptyThree_eq_top α, top_le_iff, socialECost_eq_top_iff,
    formedGraph_starCenterProfile] at hle
  exact hle (connected_starGraph 0)

/-! ### 2. Sharpness of `3 ≤ Fintype.card V` for clique stability -/

/-- On `Fin 2`, `⊤` coincides with `starGraph 0` and remains stable at `α = 5 > 1`. -/
theorem isStableNetwork_top_fin2_five : IsStableNetwork 5 (⊤ : SimpleGraph (Fin 2)) := by
  have htop_eq : (⊤ : SimpleGraph (Fin 2)) = starGraph 0 := by
    ext u v
    fin_cases u <;> fin_cases v <;> simp
  rw [htop_eq]
  exact isStableNetwork_starGraph (by norm_num) 0

/-- On `Fin 3`, `⊤` is not stable at `α = 5 > 1`. -/
theorem not_isStableNetwork_top_fin3_five : ¬ IsStableNetwork 5 (⊤ : SimpleGraph (Fin 3)) := by
  rw [isStableNetwork_top_iff (by norm_num) (by decide)]
  norm_num

/-! ### 3. Star and clique equilibria at `α = 1`, `α = 3 / 2`, and `α = 3` -/

example : IsPureNash 1 (starCenterProfile (0 : Fin 4)) :=
  isPureNash_starCenterProfile (by norm_num) 0

example : IsPureNash 1 (starLeafProfile (0 : Fin 4)) :=
  isPureNash_starLeafProfile (by norm_num) 0

example : IsPureNash 1 (completeProfile : Profile (Fin 4)) :=
  isPureNash_completeProfile (by norm_num) (by norm_num)

example : IsSocialOptimum 3 (starCenterProfile (0 : Fin 4)) :=
  isSocialOptimum_starCenterProfile (by norm_num) 0

example :
    networkCost 1 (starGraph (0 : Fin 4)) / networkCost 1 (⊤ : SimpleGraph (Fin 4)) = 7 / 6 := by
  rw [networkCost_one_starGraph_div_top (by decide) 0]
  simp only [Fintype.card_fin]
  norm_num

/-! ### 4. Strict `PoS > 1` witness on `Fin 3` for `1 < α < 2` (`α = 3 / 2`) -/

/-- On `Fin 3` at `α = 3 / 2`, the optimal complete-graph profile has social cost `21 / 2`. -/
theorem socialCost_completeProfile_fin3 :
    socialCost (3 / 2) (completeProfile : Profile (Fin 3)) = 21 / 2 := by
  rw [noDoubleEdges_completeProfile.socialCost_eq_networkCost, formedGraph_completeProfile,
    networkCost_top]
  simp only [Fintype.card_fin]
  norm_num

/-- On `Fin 3` at `α = 3 / 2`, **every** pure Nash equilibrium `s` has social cost `11`, strictly
exceeding the optimal cost `21 / 2` (exact price of stability `22 / 21 > 1`). -/
theorem socialCost_eq_eleven_of_isPureNash_fin3 {s : Profile (Fin 3)}
    (hs : IsPureNash (3 / 2) s) :
    socialCost (3 / 2) s = 11 := by
  let G := formedGraph s
  have hc : G.Connected := hs.connected
  have hm_ge : 2 ≤ G.edgeSet.ncard := hc.card_sub_one_le_ncard_edgeSet
  have hm_le : G.edgeSet.ncard ≤ 3 := by
    rw [ncard_edgeSet_eq_card_edgeFinset]
    exact G.card_edgeFinset_le_card_choose_two.trans (by decide)
  have hm_ne3 : G.edgeSet.ncard ≠ 3 := by
    intro h3
    rw [ncard_edgeSet_eq_card_edgeFinset] at h3
    have htop_card : #(⊤ : SimpleGraph (Fin 3)).edgeFinset = 3 := by
      rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
      decide
    have hG_top : G = ⊤ := by
      rw [← edgeFinset_inj]
      exact eq_of_subset_of_card_le (edgeFinset_mono le_top) (by omega)
    have hstab : IsStableNetwork (3 / 2) (⊤ : SimpleGraph (Fin 3)) := ⟨s, hG_top, hs⟩
    have hle1 := (isStableNetwork_top_iff (by norm_num) (by decide)).mp hstab
    linarith
  have hm2 : G.edgeSet.ncard = 2 := by omega
  have hlow := two_mul_card_mul_le_sum_dist_add_two_mul_edges hc.preconnected
  rw [Fintype.card_fin, hm2] at hlow
  have hup : (∑ u : Fin 3, ∑ v : Fin 3, G.dist u v) + 2 * 2 ≤ 12 := by
    have hadj_sum : 2 * 2 = ∑ u : Fin 3, ∑ v : Fin 3, if G.Adj u v then 1 else 0 := by
      have hdeg := G.sum_degrees_eq_twice_card_edges
      rw [← ncard_edgeSet_eq_card_edgeFinset, hm2] at hdeg
      rw [← hdeg]
      refine sum_congr rfl fun u _ => ?_
      rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter]
    have h12 : (12 : ℕ) = ∑ u : Fin 3, ∑ v : Fin 3, if u ≠ v then 2 else 0 := by decide
    rw [hadj_sum, h12, ← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    by_cases huv : u = v
    · subst huv
      simp only [SimpleGraph.dist_self, SimpleGraph.irrefl, ↓reduceIte, ne_eq, not_true_eq_false,
        le_refl]
    · simp only [ne_eq, huv, not_false_eq_true, ↓reduceIte]
      by_cases hadj : G.Adj u v
      · simp only [hadj, ↓reduceIte, dist_eq_one_iff_adj.mpr hadj, le_refl]
      · simp only [hadj, ↓reduceIte, add_zero]
        obtain ⟨p, hp, hplen⟩ := (hc u v).exists_path_of_dist
        have hlt : p.length < 3 := by simpa only [Fintype.card_fin] using hp.length_lt
        omega
  have hdist8 : (∑ u : Fin 3, ∑ v : Fin 3, G.dist u v) = 8 := by omega
  rw [hs.socialCost_eq_networkCost (by norm_num), networkCost_def, hm2]
  have hcast : (∑ u : Fin 3, ∑ v : Fin 3, (G.dist u v : ℝ)) =
      ((∑ u : Fin 3, ∑ v : Fin 3, G.dist u v : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast, hdist8]
  norm_num

/-! ### 5. `P₄` at `α = 2`: diameter `3 > 2√2` pure NE (`Theorem 19.5` parity witness) -/

/-- The four-vertex path profile has diameter three, attained between its endpoints. -/
theorem diam_pathFourProfile : (formedGraph path4Profile).diam = 3 := by
  have hd : (pathGraph 4).ediam = 3 := by
    refine le_antisymm (ediam_le_of_edist_le fun i j => ?_) ?_
    · rw [edist_pathGraph]
      exact_mod_cast (show (j : ℕ) - i + (i - j) ≤ 3 by have := i.isLt; have := j.isLt; omega)
    · have h := edist_le_ediam (G := pathGraph 4) (u := 0) (v := 3)
      rw [edist_pathGraph] at h
      norm_num at h ⊢
      exact h
  rw [formedGraph_path4Profile, SimpleGraph.diam, hd]
  rfl

/-- On `path4Profile`, `2 * √2 < diam` (witnessing the odd-diameter `+ 1` parity gap in
[TardosWexler2007], Theorem 19.5), while `diam = √(4 · 2 + 1)` with equality. -/
theorem two_mul_sqrt_two_lt_diam_pathFourProfile :
    2 * Real.sqrt 2 < ((formedGraph path4Profile).diam : ℝ) := by
  rw [diam_pathFourProfile, Nat.cast_ofNat]
  have hlt_sq : (2 * Real.sqrt 2) ^ 2 < (3 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg 2]

theorem diam_pathFourProfile_eq_sqrt_nine :
    ((formedGraph path4Profile).diam : ℝ) = Real.sqrt (4 * 2 + 1) := by
  rw [diam_pathFourProfile]
  have h9 : (4 * 2 + 1 : ℝ) = (3 : ℝ) ^ 2 := by norm_num
  rw [h9, Real.sqrt_sq (by norm_num)]
  norm_num

/-- At the threshold price two, the internally sponsored four-vertex path is a pure equilibrium. -/
theorem isPureNash_two_pathFourProfile : IsPureNash 2 path4Profile :=
  isPureNash_path4Profile le_rfl

/-- The four players' costs in the threshold equilibrium are `6, 8, 6, 6`. -/
example (u : Fin 4) : playerCost 2 path4Profile u = (![6, 8, 6, 6] : Fin 4 → ℝ) u := by
  rw [playerCost_def, formedGraph_path4Profile, Fin.sum_univ_four]
  fin_cases u <;> norm_num [SimpleGraph.dist, edist_pathGraph, path4Profile]

end CslibFrontierTests.GameTheory.LocalConnection
