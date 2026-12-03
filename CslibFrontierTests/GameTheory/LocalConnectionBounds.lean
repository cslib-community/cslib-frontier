/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BallPath
import CslibFrontier.GameTheory.NetworkFormation.LocalConnection.Exercises
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Checked witnesses for local connection bounds (`LocalConnection.Bounds`)

These examples apply the local connection bounds through public cost equations and check the
purchases of the concrete strategy profiles.

1. **Small-`α` regime separation (`Fin 3`, `α = 1 / 2` and `α = 3 / 2`):** `completeProfile` is
   a pure NE at `α = 1 / 2` while `starCenterProfile 0` is not (Exercise 19.3 uniqueness of `K_n`),
   and for `α = 3 / 2`, `⊤` is uniquely socially optimal (`Exercise 19.1`) while stars are pure
   NEs bounded by `PoA ≤ 4 / 3`.
2. **Four-cycle `C_4` (`Fin 4`, `α = 2`):** a diameter-`2` graph that is neither complete nor a
   star, socially optimal at `α = 2` with social cost `24` (Exercise 19.2).
3. **Internal-sponsored 4-path `P_4` (`Fin 4`, `α = 3`):** a non-star tree pure Nash equilibrium
   with `socialCost 3 path4Profile = 29 > 27 = OPT`, exercising strict star uniqueness for
   `α > 2` (Exercise 19.1), tree `PoA ≤ 5` (FLMPS Theorem 2), tightened Lemma 19.4 (`3d - 1`),
   and the `O(√α)` corollaries (`3√(4α + 1) - 1` and `6√α + 2`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.LocalConnectionBounds

open Finset SimpleGraph Cslib.GameTheory.LocalConnection
open scoped ENNReal

/-! ### 1. Small-`α` regime separation on `Fin 3` (`α = 1 / 2` vs `α = 3 / 2`) -/

/-- For `α = 1 / 2 < 1`, `completeProfile` on `Fin 3` is a pure Nash equilibrium and socially
optimal, whereas `starCenterProfile 0` is not a pure NE (since `formedGraph ≠ ⊤`). -/
theorem fin3_alpha_half_equilibria :
    IsPureNash (1 / 2 : ℝ) (completeProfile : Profile (Fin 3)) ∧
      IsSocialOptimum (1 / 2 : ℝ) (completeProfile : Profile (Fin 3)) ∧
      ¬ IsPureNash (1 / 2 : ℝ) (starCenterProfile (0 : Fin 3)) := by
  have hcNE := isPureNash_completeProfile (V := Fin 3) (α := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨hcNE, hcNE.isSocialOptimum_of_lt_one (by norm_num) (by norm_num), fun hs => ?_⟩
  have htop := hs.formedGraph_eq_top_of_lt_one (by norm_num) (by norm_num)
  have hadj : (formedGraph (starCenterProfile (0 : Fin 3))).Adj 1 2 := by
    rw [htop]
    decide
  rw [formedGraph_starCenterProfile, starGraph_adj] at hadj
  exact absurd hadj (by decide)

/-- Strict uniqueness of `⊤` at `α = 3 / 2 < 2` rejects `starGraph 0` on `Fin 3`, while
`starCenterProfile 0` satisfies `PoA ≤ 4 / 3` against `completeProfile`. -/
theorem fin3_alpha_three_halves_opt_and_poa :
    IsOptimalNetwork (3 / 2 : ℝ) (⊤ : SimpleGraph (Fin 3)) ∧
      ¬ IsOptimalNetwork (3 / 2 : ℝ) (starGraph (0 : Fin 3)) ∧
      socialCost (3 / 2 : ℝ) (starCenterProfile (0 : Fin 3)) ≤
        (4 / 3) * socialCost (3 / 2 : ℝ) (completeProfile : Profile (Fin 3)) := by
  have hopt_top : IsOptimalNetwork (3 / 2 : ℝ) (⊤ : SimpleGraph (Fin 3)) :=
    (isOptimalNetwork_iff_eq_top_of_lt_two (V := Fin 3) (by norm_num) (by norm_num)).mpr rfl
  have hnot_star : ¬ IsOptimalNetwork (3 / 2 : ℝ) (starGraph (0 : Fin 3)) := by
    rw [isOptimalNetwork_iff_eq_top_of_lt_two (by norm_num) (by norm_num)]
    intro h
    have hadj : (starGraph (0 : Fin 3)).Adj 1 2 := by
      rw [h]
      decide
    rw [starGraph_adj] at hadj
    exact absurd hadj (by decide)
  have hstar_ne := isPureNash_starCenterProfile (α := 3 / 2) (by norm_num) (0 : Fin 3)
  have htop_conn : (formedGraph (completeProfile : Profile (Fin 3))).Connected := by
    rw [formedGraph_completeProfile]
    exact connected_top
  exact ⟨hopt_top, hnot_star,
    hstar_ne.socialCost_le_four_thirds_mul_of_lt_two (by norm_num) (by norm_num) htop_conn⟩

/-! ### 2. Four-cycle `C_4` at `α = 2` (`Exercise 19.2`) -/

/-- Directed 4-cycle profile `0 → 1 → 2 → 3 → 0` on `Fin 4`: forms `C_4` (diameter `2`, `4` edges,
neither complete nor a tree/star). -/
def cycle4Profile : Profile (Fin 4)
  | 0 => LinkSet.ofFinset 0 {1}
  | 1 => LinkSet.ofFinset 1 {2}
  | 2 => LinkSet.ofFinset 2 {3}
  | 3 => LinkSet.ofFinset 3 {0}

private theorem cycle4_adj_succ (i : Fin 4) : (formedGraph cycle4Profile).Adj i (i + 1) := by
  rw [formedGraph_adj]
  left
  fin_cases i <;> simp [cycle4Profile]

theorem connected_cycle4Profile : (formedGraph cycle4Profile).Connected := by
  have hr0 : ∀ v : Fin 4, (formedGraph cycle4Profile).Reachable 0 v := by
    intro v
    fin_cases v
    · exact Reachable.rfl
    · exact (cycle4_adj_succ 0).reachable
    · exact (cycle4_adj_succ 0).reachable.trans (cycle4_adj_succ 1).reachable
    · exact (cycle4_adj_succ 3).symm.reachable
  exact ⟨fun u v => (hr0 u).symm.trans (hr0 v)⟩

theorem diam_cycle4Profile (u v : Fin 4) : (formedGraph cycle4Profile).dist u v ≤ 2 := by
  have hcases : v = u ∨ v = u + 1 ∨ v = (u + 1) + 1 ∨ u = v + 1 := by
    fin_cases u <;> fin_cases v <;> decide
  rcases hcases with rfl | rfl | rfl | rfl
  · simp
  · rw [dist_eq_one_iff_adj.mpr (cycle4_adj_succ u)]; omega
  · have ha := dist_eq_one_iff_adj.mpr (cycle4_adj_succ u)
    have hb := dist_eq_one_iff_adj.mpr (cycle4_adj_succ (u + 1))
    exact (connected_cycle4Profile.dist_triangle (v := u + 1)).trans (by omega)
  · rw [dist_eq_one_iff_adj.mpr (cycle4_adj_succ v).symm]; omega

/-- `C_4` is neither `⊤` nor any star `starGraph r`, yet is socially optimal at `α = 2` with
`socialCost 2 cycle4Profile = 24` (`Exercise 19.2`). -/
theorem cycle4Profile_optimal_at_two :
    IsOptimalNetwork 2 (formedGraph cycle4Profile) ∧
      IsSocialOptimum 2 cycle4Profile ∧
      socialCost 2 cycle4Profile = 24 ∧
      formedGraph cycle4Profile ≠ ⊤ ∧
      ∀ r : Fin 4, formedGraph cycle4Profile ≠ starGraph r := by
  have hopt_net : IsOptimalNetwork 2 (formedGraph cycle4Profile) :=
    isOptimalNetwork_two_iff.mpr ⟨connected_cycle4Profile, diam_cycle4Profile⟩
  have hnd : NoDoubleEdges cycle4Profile := fun u v huv hvu => by
    fin_cases u <;> fin_cases v <;> simp [cycle4Profile] at huv hvu
  have hopt_prof : IsSocialOptimum 2 cycle4Profile :=
    hnd.isSocialOptimum_iff_isOptimalNetwork.mpr hopt_net
  have hsc : socialCost 2 cycle4Profile = 24 := by
    have hopt_eq : socialCost 2 cycle4Profile = networkCost 2 (⊤ : SimpleGraph (Fin 4)) := by
      have he1 := hopt_prof completeProfile
      have he2 := (isSocialOptimum_completeProfile (V := Fin 4) (α := 2)
        (by norm_num) (by norm_num)) cycle4Profile
      have heq := le_antisymm he1 he2
      have htop_conn : (formedGraph (completeProfile : Profile (Fin 4))).Connected := by
        rw [formedGraph_completeProfile]
        exact connected_top
      rw [socialECost_eq_ofReal_of_connected (by norm_num) connected_cycle4Profile,
        socialECost_eq_ofReal_of_connected (by norm_num) htop_conn,
        ENNReal.ofReal_eq_ofReal_iff (socialCost_nonneg (by norm_num) _)
          (socialCost_nonneg (by norm_num) _)] at heq
      rwa [noDoubleEdges_completeProfile.socialCost_eq_networkCost,
        formedGraph_completeProfile] at heq
    rw [hopt_eq, networkCost_top, Fintype.card_fin, show Nat.choose 4 2 = 6 by decide]
    norm_num
  have hne_top : formedGraph cycle4Profile ≠ ⊤ := by
    intro h
    have hadj : (formedGraph cycle4Profile).Adj 0 2 := by rw [h]; decide
    rw [formedGraph_adj] at hadj
    simp [cycle4Profile] at hadj
  have hne_star : ∀ r : Fin 4, formedGraph cycle4Profile ≠ starGraph r := by
    intro r hr
    fin_cases r
    · have hadj : (formedGraph cycle4Profile).Adj 0 2 := by
        have : ¬ (starGraph (0 : Fin 4)).Adj 1 2 := by rw [starGraph_adj]; decide
        have ha : (formedGraph cycle4Profile).Adj 1 2 := cycle4_adj_succ 1
        rw [hr] at ha
        exact absurd ha this
      rw [formedGraph_adj] at hadj
      simp [cycle4Profile] at hadj
    · have ha : (formedGraph cycle4Profile).Adj 2 3 := cycle4_adj_succ 2
      rw [hr, starGraph_adj] at ha
      exact absurd ha (by decide)
    · have ha : (formedGraph cycle4Profile).Adj 0 3 := (cycle4_adj_succ 3).symm
      rw [hr, starGraph_adj] at ha
      exact absurd ha (by decide)
    · have ha : (formedGraph cycle4Profile).Adj 0 1 := cycle4_adj_succ 0
      rw [hr, starGraph_adj] at ha
      exact absurd ha (by decide)
  exact ⟨hopt_net, hopt_prof, hsc, hne_top, hne_star⟩

/-! ### 3. Internal-sponsored `P₄` (`α = 3`): suboptimal tree equilibrium (`SC = 29 > 27`) -/

theorem isTree_internalPath4 : (formedGraph path4Profile).IsTree :=
  formedGraph_path4Profile ▸ isTree_pathGraph_add_one 3

/-- At `α = 3 > 2`, `path4Profile` is a genuine non-star tree pure Nash equilibrium whose social
cost `29` strictly exceeds `OPT = 27 = networkCost 3 (starGraph 0)`. -/
theorem isPureNash_three_internalPath4 :
    IsPureNash 3 path4Profile ∧
      socialCost 3 path4Profile = 29 ∧
      socialCost 3 (starCenterProfile (0 : Fin 4)) = 27 ∧
      ¬ IsOptimalNetwork 3 (formedGraph path4Profile) := by
  refine ⟨isPureNash_path4Profile (by norm_num), ?_, ?_, ?_⟩
  · have hcost (u : Fin 4) : playerCost 3 path4Profile u = (![6, 10, 7, 6] : Fin 4 → ℝ) u := by
      rw [playerCost_def, formedGraph_path4Profile, Fin.sum_univ_four]
      fin_cases u <;> norm_num [SimpleGraph.dist, edist_pathGraph, path4Profile]
    rw [socialCost_def, Fin.sum_univ_four, hcost, hcost, hcost, hcost]
    norm_num
  · rw [(noDoubleEdges_starCenterProfile (0 : Fin 4)).socialCost_eq_networkCost,
      formedGraph_starCenterProfile, networkCost_starGraph, Fintype.card_fin]
    norm_num
  · rw [formedGraph_path4Profile, isOptimalNetwork_iff_exists_starGraph_of_two_lt (by norm_num)]
    exact fun ⟨r, hr⟩ => pathGraph_four_ne_starGraph r hr

/-- Concrete instantiation of tree `PoA ≤ 5`, tightened Lemma 19.4 (`3d - 1 = 8`), and
`PoA ≤ 3√(4α + 1) - 1 ≤ 6√α + 2` on `path4Profile` at `α = 3`. -/
theorem fin4_internalPath4_poa_bounds :
    socialCost 3 path4Profile ≤ 5 * socialCost 3 (starCenterProfile (0 : Fin 4)) ∧
      socialCost 3 path4Profile ≤
        (3 * ((formedGraph path4Profile).diam : ℝ) - 1) *
          socialCost 3 (starCenterProfile (0 : Fin 4)) ∧
      socialECost 3 path4Profile ≤
        ENNReal.ofReal (3 * Real.sqrt (4 * 3 + 1) - 1) *
          socialECost 3 (starCenterProfile (0 : Fin 4)) ∧
      socialECost 3 path4Profile ≤
        ENNReal.ofReal (6 * Real.sqrt 3 + 2) *
          socialECost 3 (starCenterProfile (0 : Fin 4)) := by
  have hs := isPureNash_three_internalPath4.1
  have hstar_conn : (formedGraph (starCenterProfile (0 : Fin 4))).Connected := by
    rw [formedGraph_starCenterProfile]
    exact connected_starGraph 0
  exact ⟨hs.socialCost_le_five_mul_of_isTree (by norm_num) isTree_internalPath4 hstar_conn,
    hs.socialCost_le_three_diam_sub_one_mul (by norm_num) hstar_conn,
    hs.socialECost_le_three_mul_sqrt_four_add_one_sub_one_mul (by norm_num) _,
    hs.socialECost_le_six_mul_sqrt_add_two_mul (by norm_num) _⟩

end CslibFrontierTests.GameTheory.LocalConnectionBounds
