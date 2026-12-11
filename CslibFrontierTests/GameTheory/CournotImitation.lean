/-
Copyright (c) 2026 Matthew Doty, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Nick L. Leppelmeier
-/

module
-- upstream: local-only (tests)

import CslibFrontier.GameTheory.Evolutionary.CournotImitation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Checked instances for Vega-Redondo (1997) Cournot imitation dynamics

Concrete linear-demand constant-marginal-cost Cournot oligopoly examples on finite output grids:

1. **Linear duopoly (`n = 2`, `P(Q) = 7 - Q`, `C(q) = q`, `Γ = {0, 1, 2, 3, 4}`):**
   verifies `q^W = 3`, `q^CN = 2`, `q^W ≠ q^CN`, strict relative-profit advantage at `(3, 2)` and
   `(3, 4)`, non-absorption of mixed profiles vs. absorption of `(3, 3)`, and stochastic stability
   of the monomorphic Walrasian profile `(3, 3)` (while `(2, 2)` is not stochastically stable).
2. **Linear triopoly (`n = 3`, `P(Q) = 13 - Q`, `C(q) = q`, `Γ = {0, 1, 2, 3, 4, 5}`):**
   verifies `q^W = 4`, `q^CN = 3`, `q^W ≠ q^CN`, strict relative-profit advantage at `(4, 3, 3)`,
   and unique stochastic stability of `(4, 4, 4)`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.CournotImitation

open Cslib.GameTheory Cslib.GameTheory.CournotOligopoly Cslib.Probability.MarkovChain Filter
open scoped Topology

/-! ### 1. Linear duopoly (`n = 2`, `P(Q) = 7 - Q`, `C(q) = q`, `Γ = {0, 1, 2, 3, 4}`) -/

private noncomputable def duopolyGrid : Finset ℝ := {0, 1, 2, 3, 4}

private theorem duopolyGrid_nonempty : duopolyGrid.Nonempty := ⟨0, by simp [duopolyGrid]⟩

private theorem duopolyGrid_nonneg : ∀ q ∈ duopolyGrid, 0 ≤ q := by
  intro q hq
  simp only [duopolyGrid, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num

private noncomputable def linDuopoly : CournotOligopoly :=
  linearCournot 2 le_rfl duopolyGrid duopolyGrid_nonempty duopolyGrid_nonneg 7 1 1 one_pos

private theorem three_mem_duopolyGrid : (3 : ℝ) ∈ duopolyGrid := by simp [duopolyGrid]

private theorem two_mem_duopolyGrid : (2 : ℝ) ∈ duopolyGrid := by simp [duopolyGrid]

private theorem four_mem_duopolyGrid : (4 : ℝ) ∈ duopolyGrid := by simp [duopolyGrid]

private theorem linDuopoly_isWalrasian : linDuopoly.IsWalrasianOutput 3 := by
  have hmem : ((7 : ℝ) - 1) / (1 * ((2 : ℕ) : ℝ)) ∈ duopolyGrid := by
    rw [show ((7 : ℝ) - 1) / (1 * ((2 : ℕ) : ℝ)) = 3 by norm_num]
    exact three_mem_duopolyGrid
  have hW := isWalrasianOutput_linearCournot (n := 2) le_rfl duopolyGrid_nonempty
    duopolyGrid_nonneg (a := 7) (b := 1) (c := 1) one_pos hmem
  rw [show ((7 : ℝ) - 1) / (1 * ((2 : ℕ) : ℝ)) = 3 by norm_num] at hW
  exact hW

private theorem linDuopoly_isCournotNash : linDuopoly.IsSymmetricCournotNash 2 := by
  have hmem : ((7 : ℝ) - 1) / (1 * (((2 : ℕ) : ℝ) + 1)) ∈ duopolyGrid := by
    rw [show ((7 : ℝ) - 1) / (1 * (((2 : ℕ) : ℝ) + 1)) = 2 by norm_num]
    exact two_mem_duopolyGrid
  have hCN := isSymmetricCournotNash_linearCournot (n := 2) le_rfl duopolyGrid_nonempty
    duopolyGrid_nonneg (a := 7) (b := 1) (c := 1) one_pos hmem
  rw [show ((7 : ℝ) - 1) / (1 * (((2 : ℕ) : ℝ) + 1)) = 2 by norm_num] at hCN
  exact hCN

/-- In `linDuopoly`, `q^W = 3` is Walrasian, `q^CN = 2` is symmetric Cournot–Nash, and
`q^W ≠ q^CN`. -/
example :
    linDuopoly.IsWalrasianOutput 3 ∧
      linDuopoly.IsSymmetricCournotNash 2 ∧
      (3 : ℝ) ≠ 2 :=
  ⟨linDuopoly_isWalrasian, linDuopoly_isCournotNash, by norm_num⟩

/-- Relative-profit advantage in `linDuopoly`: at `(3, 2)` and `(3, 4)`, the Walrasian firm
earns strictly higher profit than its competitor. -/
example :
    let q3 : linDuopoly.Output := ⟨3, three_mem_duopolyGrid⟩
    let q2 : linDuopoly.Output := ⟨2, two_mem_duopolyGrid⟩
    let q4 : linDuopoly.Output := ⟨4, four_mem_duopolyGrid⟩
    let s23 : linDuopoly.State := ![q3, q2]
    let s43 : linDuopoly.State := ![q3, q4]
    linDuopoly.profit s23 (1 : Fin 2) < linDuopoly.profit s23 (0 : Fin 2) ∧
      linDuopoly.profit s43 (1 : Fin 2) < linDuopoly.profit s43 (0 : Fin 2) := by
  intro q3 q2 q4 s23 s43
  refine ⟨?_, ?_⟩
  · refine linDuopoly.profit_lt_walrasian_of_two_output linDuopoly_isWalrasian
      two_mem_duopolyGrid (by norm_num) ?_ (i₀ := (0 : Fin 2)) (j₀ := (1 : Fin 2)) rfl rfl
    intro i
    have hlt : i.val < 2 := i.isLt
    have hi : i.val = 0 ∨ i.val = 1 := by omega
    rcases hi with h0 | h1
    · have : i = (0 : Fin 2) := Fin.ext h0
      rw [this]
      left
      rfl
    · have : i = (1 : Fin 2) := Fin.ext h1
      rw [this]
      right
      rfl
  · refine linDuopoly.profit_lt_walrasian_of_two_output linDuopoly_isWalrasian
      four_mem_duopolyGrid (by norm_num) ?_ (i₀ := (0 : Fin 2)) (j₀ := (1 : Fin 2)) rfl rfl
    intro i
    have hlt : i.val < 2 := i.isLt
    have hi : i.val = 0 ∨ i.val = 1 := by omega
    rcases hi with h0 | h1
    · have : i = (0 : Fin 2) := Fin.ext h0
      rw [this]
      left
      rfl
    · have : i = (1 : Fin 2) := Fin.ext h1
      rw [this]
      right
      rfl

/-- Unperturbed imitation in `linDuopoly`: `(3, 3)` is absorbing, `(3, 2)` is not absorbing, and
Vega-Redondo's theorem uniquely selects `(3, 3)` over `(2, 2)` as `ε → 0⁺`. -/
example :
    let q3 : linDuopoly.Output := ⟨3, three_mem_duopolyGrid⟩
    let q2 : linDuopoly.Output := ⟨2, two_mem_duopolyGrid⟩
    let w : linDuopoly.State := linDuopoly.monomorphic q3
    let c : linDuopoly.State := linDuopoly.monomorphic q2
    let s23 : linDuopoly.State := ![q3, q2]
    (linDuopoly.unperturbedChain (1 / 2) (by norm_num) (by norm_num) w = PMF.pure w) ∧
      (linDuopoly.unperturbedChain (1 / 2) (by norm_num) (by norm_num) s23 ≠ PMF.pure s23) ∧
      (∃ π : ℝ → PMF linDuopoly.State,
        (∀ ε ∈ Set.Ioo 0 1,
          (linDuopoly.perturbedChain (1 / 2) (by norm_num) (by norm_num) ε).IsStationary
            (π ε)) ∧
        Tendsto (fun ε => (π ε w).toReal) (𝓝[>] 0) (𝓝 1) ∧
        IsStochasticallyStable π w ∧
        ¬ IsStochasticallyStable π c) := by
  intro q3 q2 w c s23
  refine ⟨linDuopoly.unperturbedChain_monomorphic_eq_pure (1 / 2) (by norm_num) (by norm_num) q3,
    ?_, ?_⟩
  · intro h
    rw [linDuopoly.unperturbedChain_eq_pure_iff] at h
    rcases h with ⟨q, hq⟩
    have h0 : (3 : ℝ) = (q : ℝ) := congrArg (fun f => (f (0 : Fin 2) : ℝ)) hq
    have h1 : (2 : ℝ) = (q : ℝ) := congrArg (fun f => (f (1 : Fin 2) : ℝ)) hq
    linarith
  · obtain ⟨π, hstat, htend, hiff⟩ := linDuopoly.exists_unique_stationary_vegaRedondo
      linDuopoly_isWalrasian (1 / 2) (by norm_num) (by norm_num)
    refine ⟨π, hstat, htend, (hiff w).2 rfl, fun hc => ?_⟩
    have hcw : c = w := (hiff c).1 hc
    have h0 : (2 : ℝ) = 3 := congrArg (fun f => (f (0 : Fin 2) : ℝ)) hcw
    norm_num at h0

/-! ### 2. Linear triopoly (`n = 3`, `P(Q) = 13 - Q`, `C(q) = q`, `Γ = {0, 1, 2, 3, 4, 5}`) -/

private noncomputable def triopolyGrid : Finset ℝ := {0, 1, 2, 3, 4, 5}

private theorem triopolyGrid_nonempty : triopolyGrid.Nonempty := ⟨0, by simp [triopolyGrid]⟩

private theorem triopolyGrid_nonneg : ∀ q ∈ triopolyGrid, 0 ≤ q := by
  intro q hq
  simp only [triopolyGrid, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private noncomputable def linTriopoly : CournotOligopoly :=
  linearCournot 3 (by decide) triopolyGrid triopolyGrid_nonempty triopolyGrid_nonneg 13 1 1
    one_pos

private theorem four_mem_triopolyGrid : (4 : ℝ) ∈ triopolyGrid := by simp [triopolyGrid]

private theorem three_mem_triopolyGrid : (3 : ℝ) ∈ triopolyGrid := by simp [triopolyGrid]

private theorem linTriopoly_isWalrasian : linTriopoly.IsWalrasianOutput 4 := by
  have hmem : ((13 : ℝ) - 1) / (1 * ((3 : ℕ) : ℝ)) ∈ triopolyGrid := by
    rw [show ((13 : ℝ) - 1) / (1 * ((3 : ℕ) : ℝ)) = 4 by norm_num]
    exact four_mem_triopolyGrid
  have hW := isWalrasianOutput_linearCournot (n := 3) (by decide) triopolyGrid_nonempty
    triopolyGrid_nonneg (a := 13) (b := 1) (c := 1) one_pos hmem
  rw [show ((13 : ℝ) - 1) / (1 * ((3 : ℕ) : ℝ)) = 4 by norm_num] at hW
  exact hW

private theorem linTriopoly_isCournotNash : linTriopoly.IsSymmetricCournotNash 3 := by
  have hmem : ((13 : ℝ) - 1) / (1 * (((3 : ℕ) : ℝ) + 1)) ∈ triopolyGrid := by
    rw [show ((13 : ℝ) - 1) / (1 * (((3 : ℕ) : ℝ) + 1)) = 3 by norm_num]
    exact three_mem_triopolyGrid
  have hCN := isSymmetricCournotNash_linearCournot (n := 3) (by decide) triopolyGrid_nonempty
    triopolyGrid_nonneg (a := 13) (b := 1) (c := 1) one_pos hmem
  rw [show ((13 : ℝ) - 1) / (1 * (((3 : ℕ) : ℝ) + 1)) = 3 by norm_num] at hCN
  exact hCN

/-- In `linTriopoly`, `q^W = 4 ≠ 3 = q^CN`, `(4, 3, 3)` gives strict relative-profit advantage
to the Walrasian firm, and `(4, 4, 4)` is the unique stochastically stable state. -/
example :
    let q4 : linTriopoly.Output := ⟨4, four_mem_triopolyGrid⟩
    let q3 : linTriopoly.Output := ⟨3, three_mem_triopolyGrid⟩
    let s433 : linTriopoly.State := ![q4, q3, q3]
    linTriopoly.IsWalrasianOutput 4 ∧
      linTriopoly.IsSymmetricCournotNash 3 ∧
      (4 : ℝ) ≠ 3 ∧
      linTriopoly.profit s433 (1 : Fin 3) < linTriopoly.profit s433 (0 : Fin 3) ∧
      ∃ π : ℝ → PMF linTriopoly.State,
        (∀ ε ∈ Set.Ioo 0 1,
          (linTriopoly.perturbedChain (1 / 2) (by norm_num) (by norm_num) ε).IsStationary
            (π ε)) ∧
        ∀ s : linTriopoly.State,
          IsStochasticallyStable π s ↔ s = linTriopoly.monomorphic q4 := by
  intro q4 q3 s433
  refine ⟨linTriopoly_isWalrasian, linTriopoly_isCournotNash, by norm_num, ?_, ?_⟩
  · refine linTriopoly.profit_lt_walrasian_of_two_output linTriopoly_isWalrasian
      three_mem_triopolyGrid (by norm_num) ?_ (i₀ := (0 : Fin 3)) (j₀ := (1 : Fin 3)) rfl rfl
    intro i
    have hlt : i.val < 3 := i.isLt
    have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases hi with h0 | h1 | h2
    · have : i = (0 : Fin 3) := Fin.ext h0
      rw [this]
      left
      rfl
    · have : i = (1 : Fin 3) := Fin.ext h1
      rw [this]
      right
      rfl
    · have : i = (2 : Fin 3) := Fin.ext h2
      rw [this]
      right
      rfl
  · obtain ⟨π, hstat, -, hiff⟩ := linTriopoly.exists_unique_stationary_vegaRedondo
      linTriopoly_isWalrasian (1 / 2) (by norm_num) (by norm_num)
    exact ⟨π, hstat, hiff⟩

end CslibFrontierTests.GameTheory.CournotImitation
