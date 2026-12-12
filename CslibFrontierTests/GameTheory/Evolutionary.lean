/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.GameTheory.Evolutionary.Basic
import CslibFrontier.GameTheory.Evolutionary.CournotImitation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Evolutionarily stable strategies: model-boundary and cited exercise witnesses

Ordinary `module` client of `CslibFrontier.GameTheory.Evolutionary.Basic` exercising:
* Boundary `hawkDove 0 0`: no ESS exists (`0 < V` is necessary).
* Prisoner's Dilemma ([Suri2007], Exercise 29.1): pure Defect `![0, 1]` is the unique ESS.
* Rock–Paper–Scissors (witness for [Suri2007], Exercise 29.4): symmetric Nash equilibrium
  `![1 / 3, 1 / 3, 1 / 3]` and no ESS.
* Model boundaries: asymmetric game (`G.B ≠ G.Aᵀ`) where `IsESS` holds while `¬ IsNash`,
  empty strategy set (`Empty`, no ESS), and singleton strategy set (`Fin 1`, unique ESS).
* Vega-Redondo (1997) Cournot imitation (`CslibFrontier.GameTheory.Evolutionary.CournotImitation`):
  linear duopoly (`n = 2`, `q^W = 3 ≠ 2 = q^CN`) and triopoly (`n = 3`, `q^W = 4 ≠ 3 = q^CN`),
  relative-profit advantage, absorbing / minimal closed monomorphic classes, almost-sure absorption,
  and unique stochastic stability of the monomorphic Walrasian profile.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.Evolutionary

open Cslib.GameTheory Cslib.GameTheory.BimatrixGame Matrix

private theorem isMixedStrategy_fin2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1) :
    IsMixedStrategy ![a, b] :=
  isMixedStrategy_iff.2 ⟨fun i => by fin_cases i <;> simpa, by simpa [Fin.sum_univ_two] using h⟩

private theorem isMixedStrategy_fin3 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + b + c = 1) : IsMixedStrategy ![a, b, c] :=
  isMixedStrategy_iff.2 ⟨fun i => by fin_cases i <;> simpa,
    by simpa [Fin.sum_univ_three] using h⟩

/-- Boundary `V = C = 0`: `hawkDove 0 0` is the zero game and has no ESS (`0 < V` is necessary). -/
example : ¬ ∃ s, (hawkDove 0 0).IsESS s := by
  rw [exists_isESS_fin_two_iff]
  norm_num [hawkDove_A]

/-- Prisoner's Dilemma (Exercise 29.1): pure Defect `![0, 1]` is the unique ESS. -/
private def prisonersDilemma : BimatrixGame (Fin 2) (Fin 2) :=
  ⟨!![3, 0; 5, 1], !![3, 0; 5, 1]ᵀ⟩

example {s : Fin 2 → ℝ} : prisonersDilemma.IsESS s ↔ s = ![0, 1] := by
  rw [isESS_fin_two_iff]
  simp only [prisonersDilemma, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
  constructor
  · rintro ⟨hs, ⟨-, h | ⟨h, -⟩⟩ | ⟨h0, -⟩ | ⟨-, h, -⟩⟩
    · linarith
    · linarith
    · have hsum := hs.sum_eq_one
      rw [Fin.sum_univ_two, h0, zero_add] at hsum
      ext i
      fin_cases i
      · exact h0
      · exact hsum
    · linarith
  · rintro rfl
    refine ⟨isMixedStrategy_fin2 le_rfl zero_le_one (by norm_num),
      Or.inr (Or.inl ⟨rfl, Or.inl (by norm_num)⟩)⟩

/-- Rock–Paper–Scissors (Exercise 29.4): symmetric Nash equilibrium with no ESS. -/
private def rps : BimatrixGame (Fin 3) (Fin 3) :=
  ⟨!![0, -1, 1; 1, 0, -1; -1, 1, 0], !![0, -1, 1; 1, 0, -1; -1, 1, 0]ᵀ⟩

private theorem rps_payoff₁_skew (x y : Fin 3 → ℝ) :
    rps.payoff₁ x y + rps.payoff₁ y x = 0 := by
  simp only [payoff₁_eq_dotProduct, rps, dotProduct, mulVec, Fin.sum_univ_three, of_apply,
    cons_val', cons_val_zero, cons_val_one, cons_val_two, cons_val_fin_one, tail_cons, vecHead]
  ring

private theorem rps_payoff₁_uniform_left (s : Fin 3 → ℝ) :
    rps.payoff₁ ![1 / 3, 1 / 3, 1 / 3] s = 0 := by
  simp only [payoff₁_eq_dotProduct, rps, dotProduct, mulVec, Fin.sum_univ_three, of_apply,
    cons_val', cons_val_zero, cons_val_one, cons_val_two, cons_val_fin_one, tail_cons, vecHead]
  ring

example : rps.IsNash ![1 / 3, 1 / 3, 1 / 3] ![1 / 3, 1 / 3, 1 / 3] ∧ ∀ s, ¬ rps.IsESS s := by
  have hmix := isMixedStrategy_fin3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : (1 / 3 : ℝ) + 1 / 3 + 1 / 3 = 1)
  refine ⟨?_, ?_⟩
  · refine isNash_iff.2
      ⟨isBestResponse₁_iff.2 ⟨hmix, fun i _ => isPureBestResponse₁_iff.2 fun i' => ?_⟩,
        isBestResponse₂_iff.2 ⟨hmix, fun j _ => isPureBestResponse₂_iff.2 fun j' => ?_⟩⟩
    · fin_cases i <;> fin_cases i' <;> norm_num [rps, mulVec, dotProduct, Fin.sum_univ_three]
    · fin_cases j <;> fin_cases j' <;> norm_num [rps, vecMul, dotProduct, Fin.sum_univ_three]
  · intro s h
    have hcond := (isESS_iff_forall_lt_or.1 h).2
    have hself : rps.payoff₁ s s = 0 := by linarith [rps_payoff₁_skew s s]
    have hlt : ∀ t, IsMixedStrategy t → t ≠ s → rps.payoff₁ t s < 0 := fun t ht hne => by
      rcases hcond t ht hne with h1 | ⟨h1, h2⟩
      · linarith
      · have hskew := rps_payoff₁_skew t s
        have hself_t : rps.payoff₁ t t = 0 := by linarith [rps_payoff₁_skew t t]
        linarith
    by_cases hs : s = ![1 / 3, 1 / 3, 1 / 3]
    · subst hs
      have hmix1 : IsMixedStrategy ![1, 0, 0] :=
        isMixedStrategy_fin3 zero_le_one le_rfl le_rfl (by norm_num)
      have hne : (![1, 0, 0] : Fin 3 → ℝ) ≠ ![1 / 3, 1 / 3, 1 / 3] := fun heq => by
        have h0 := congrFun heq 0
        norm_num at h0
      have h0 := hlt ![1, 0, 0] hmix1 hne
      have hzero : rps.payoff₁ ![1, 0, 0] ![1 / 3, 1 / 3, 1 / 3] = 0 := by
        linarith [rps_payoff₁_skew ![1, 0, 0] ![1 / 3, 1 / 3, 1 / 3],
          rps_payoff₁_uniform_left ![1, 0, 0]]
      linarith
    · have h0 := hlt ![1 / 3, 1 / 3, 1 / 3] hmix (Ne.symm hs)
      linarith [rps_payoff₁_uniform_left s]

/-- Asymmetric boundary (`G.B ≠ G.Aᵀ`): `![1, 0]` is an ESS yet not a Nash equilibrium. -/
private def asymGame : BimatrixGame (Fin 2) (Fin 2) :=
  ⟨!![2, 0; 0, 2], !![0, 1; 0, 0]⟩

example : asymGame.IsESS ![1, 0] ∧ ¬ asymGame.IsNash ![1, 0] ![1, 0] := by
  refine ⟨?_, ?_⟩
  · rw [isESS_fin_two_iff]
    refine ⟨isMixedStrategy_fin2 zero_le_one le_rfl (by norm_num), Or.inl ⟨rfl, Or.inl ?_⟩⟩
    norm_num [asymGame]
  · intro h
    have hbr := (isBestResponse₂_iff.1 (isNash_iff.1 h).2).2 0 (by norm_num)
    have h1 := (isPureBestResponse₂_iff.1 hbr) 1
    norm_num [asymGame, vecMul, dotProduct, Fin.sum_univ_two] at h1

/-- Degenerate strategy-set boundaries: `Empty` has no ESS; `Fin 1` has a unique ESS. -/
example (G : BimatrixGame Empty Empty) (s : Empty → ℝ) : ¬ G.IsESS s :=
  fun h => Empty.elim h.isMixedStrategy.exists_pos.choose

example (G : BimatrixGame (Fin 1) (Fin 1)) : G.IsESS (fun _ => 1) := by
  rw [isESS_iff_forall_lt_or]
  refine ⟨isMixedStrategy_iff.2 ⟨fun _ => zero_le_one, by simp⟩, fun t ht hne => ?_⟩
  exfalso
  apply hne
  ext i
  fin_cases i
  simpa using ht.sum_eq_one

section CournotImitation

open CournotOligopoly Cslib.Probability.MarkovChain Cslib.Probability.PMF Filter
open scoped Topology unitInterval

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
  · refine linDuopoly.profit_lt_walrasian_of_two_output linDuopoly_isWalrasian (q := 2)
      (by norm_num) ?_ (i₀ := (0 : Fin 2)) (j₀ := (1 : Fin 2)) rfl rfl
    intro i
    change Fin 2 at i
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · refine linDuopoly.profit_lt_walrasian_of_two_output linDuopoly_isWalrasian (q := 4)
      (by norm_num) ?_ (i₀ := (0 : Fin 2)) (j₀ := (1 : Fin 2)) rfl rfl
    intro i
    change Fin 2 at i
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- API checks for `imitateStep_apply`, `unperturbedChain_apply`, `perturbedChain_apply`,
`mutCount`/`mutCost`, `le_minResistance_iff`, `IsMinimalClosedClass`, and
`tendsto_unperturbedChain_monomorphic` in `linDuopoly`. -/
example :
    let q3 : linDuopoly.Output := ⟨3, three_mem_duopolyGrid⟩
    let w : linDuopoly.State := linDuopoly.monomorphic q3
    linDuopoly.unperturbedChain (1 / 2) (by norm_num) (by norm_num) w =
        piFintype (linDuopoly.imitateStep (1 / 2) (by norm_num) (by norm_num) w) ∧
      linDuopoly.imitateStep (1 / 2) (by norm_num) (by norm_num) w (0 : Fin 2) =
        (coin ⟨1 / 2, by norm_num, by norm_num⟩).bind (fun keep =>
          if keep then PMF.pure (w (0 : Fin 2))
          else (uniformOfFinset (linDuopoly.bestFirms w) (linDuopoly.bestFirms_nonempty w)).map w) ∧
      (linDuopoly.perturbedChain (1 / 2) (by norm_num) (by norm_num) (1 / 4) w w).toReal =
        (∏ i : Fin 2,
          ((1 - (1 / 4 : ℝ)) *
            (linDuopoly.imitateStep (1 / 2) (by norm_num) (by norm_num) w i (w i)).toReal +
            (1 / 4 : ℝ) * (linDuopoly.grid.card : ℝ)⁻¹)) ∧
      linDuopoly.mutCount w w = 0 ∧
      linDuopoly.mutCost w w = 0 ∧
      linDuopoly.mutCount w w ≤ linDuopoly.numFirms ∧
      (0 : ℕ∞) ≤ minResistance linDuopoly.mutCost w w ∧
      IsMinimalClosedClass (linDuopoly.unperturbedChain (1 / 2) (by norm_num) (by norm_num)) {w} ∧
      Tendsto (fun t : ℕ =>
        ((linDuopoly.unperturbedChain (1 / 2) (by norm_num) (by norm_num) ^ t) w).toOuterMeasure
          {s' | linDuopoly.IsMonomorphic s'}) atTop (𝓝 1) := by
  intro q3 w
  refine ⟨linDuopoly.unperturbedChain_apply (1 / 2) (by norm_num) (by norm_num) w,
    linDuopoly.imitateStep_apply (1 / 2) (by norm_num) (by norm_num) w (0 : Fin 2),
    linDuopoly.perturbedChain_apply (1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) w w,
    ?_, ?_, linDuopoly.mutCount_le_numFirms w w, ?_, ?_, ?_⟩
  · exact (linDuopoly.mutCount_eq_zero_iff w w).2 fun _ => Or.inl rfl
  · exact (linDuopoly.mutCost_eq_zero_iff w w).2 fun _ => Or.inl rfl
  · rw [le_minResistance_iff]
    intro _ _
    exact zero_le
  · exact (linDuopoly.isMinimalClosed_unperturbedChain_iff (1 / 2) (by norm_num) (by norm_num)
      {w}).2 ⟨q3, rfl⟩
  · exact linDuopoly.tendsto_unperturbedChain_monomorphic (1 / 2) (by norm_num) (by norm_num) w

/-- Unperturbed and perturbed imitation in `linDuopoly`: `(3, 3)` is absorbing, `(3, 2)` is not
absorbing, and Vega-Redondo's theorem uniquely selects `(3, 3)` over `(2, 2)` as `ε → 0⁺`. -/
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
  · refine linTriopoly.profit_lt_walrasian_of_two_output linTriopoly_isWalrasian (q := 3)
      (by norm_num) ?_ (i₀ := (0 : Fin 3)) (j₀ := (1 : Fin 3)) rfl rfl
    intro i
    change Fin 3 at i
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
  · obtain ⟨π, hstat, -, hiff⟩ := linTriopoly.exists_unique_stationary_vegaRedondo
      linTriopoly_isWalrasian (1 / 2) (by norm_num) (by norm_num)
    exact ⟨π, hstat, hiff⟩

end CournotImitation

end CslibFrontierTests.GameTheory.Evolutionary
