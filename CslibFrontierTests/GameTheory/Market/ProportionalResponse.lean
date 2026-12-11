/-
Copyright (c) 2026 Matthew Doty, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Nick L. Leppelmeier
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.GameTheory.Market.ProportionalResponse
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for Shmyrev's program and proportional response dynamics

Exercises `CslibFrontier.GameTheory.Market.ProportionalResponse` via its public API on two
concrete `2 × 2` unit-supply linear Fisher markets:

1. **Asymmetric positive-utility `2 × 2` Fisher market (`prMarket2x2`):**
   * Verifies `IsNonDegenerate` and `IsShmyrevKKT` for the equilibrium bid matrix
     `bStar = ![![2, 0], ![0, 1]]` and prices `pStar = ![2, 1]`.
   * Checks global minimization `IsMinOn (shmyrevObjective prMarket2x2) (bidPolytope prMarket2x2)
     bStar`, equilibrium equivalence `prMarket2x2.IsEquilibrium xStar pStar`, and fixed-point
     invariance `proportionalResponseStep prMarket2x2 bStar = bStar`.
   * Evaluates explicit proportional response iterates from `uniformBids prMarket2x2 =
     ![![1, 1], ![1 / 2, 1 / 2]]` at `t = 1` (`![![4 / 3, 2 / 3], ![1 / 3, 2 / 3]]`) and `t = 2`
     (`![![32 / 21, 10 / 21], ![1 / 6, 5 / 6]]`), and checks `IsOMDStep` optimality at `η = 1`.
   * Evaluates `bidKL bStar (uniformBids prMarket2x2) = 3 * Real.log 2`, per-step monotonicity, and
     the Birnbaum–Devanur–Xiao `O(1/T)` bound `(3 * Real.log 2) / T`.
2. **Boundary zero-utility `2 × 2` Fisher market (`zeroUtilMarket2x2`):**
   * Verifies `uniformBids`, `bidPolytope` invariance, explicit iterate at `t = 1`, and `KL / T`
     convergence when buyer `0` places zero utility on good `1`.
-/

public section

namespace CslibFrontierTests.GameTheory.Market.ProportionalResponse

open Cslib.GameTheory.Market
open Cslib.GameTheory.Market.LinearFisherMarket
open Cslib.MachineLearning.OnlineLearning.OCO
open Finset

section Asymmetric2x2

/-- Asymmetric `2 × 2` unit-supply linear Fisher market with budgets `![2, 1]` and utilities
`![![2, 1], ![1, 2]]`. -/
def prMarket2x2 : LinearFisherMarket (Fin 2) (Fin 2) :=
  unitSupply ![2, 1] ![![2, 1], ![1, 2]]
    (fun i => by fin_cases i <;> norm_num)
    (fun i g => by fin_cases i <;> fin_cases g <;> norm_num)

theorem prMarket2x2_nondegenerate : prMarket2x2.IsNonDegenerate :=
  ⟨fun i => by fin_cases i <;> norm_num [prMarket2x2, unitSupply_budget],
   fun _ => by norm_num [prMarket2x2, unitSupply_supply],
   fun i => by
     fin_cases i
     · exact ⟨0, by norm_num [prMarket2x2, unitSupply_utility]⟩
     · exact ⟨1, by norm_num [prMarket2x2, unitSupply_utility]⟩,
   fun g => by
     fin_cases g
     · exact ⟨0, by norm_num [prMarket2x2, unitSupply_utility]⟩
     · exact ⟨1, by norm_num [prMarket2x2, unitSupply_utility]⟩⟩

/-- Exact equilibrium bid matrix `b* = ![![2, 0], ![0, 1]]` for `prMarket2x2`. -/
def prBidStar : Fin 2 → Fin 2 → ℝ := ![![2, 0], ![0, 1]]

/-- Exact equilibrium allocation `x* = ![![1, 0], ![0, 1]]` for `prMarket2x2`. -/
def prAllocStar : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]

/-- Exact equilibrium price vector `p* = ![2, 1]` for `prMarket2x2`. -/
def prPriceStar : Fin 2 → ℝ := ![2, 1]

theorem shmyrevPrice_prBidStar : shmyrevPrice prBidStar = prPriceStar := by
  ext g
  rw [shmyrevPrice_eq_sum, Fin.sum_univ_two]
  fin_cases g <;> simp [prBidStar, prPriceStar]

theorem prBidStar_mem_bidPolytope : prBidStar ∈ bidPolytope prMarket2x2 := by
  refine ⟨fun i g => by fin_cases i <;> fin_cases g <;> norm_num [prBidStar],
    fun i => by fin_cases i <;> simp [prBidStar, prMarket2x2, Fin.sum_univ_two],
    fun i g hu => by
      fin_cases i <;> fin_cases g <;>
        norm_num [prMarket2x2, unitSupply_utility] at hu⟩

theorem prBidStar_isShmyrevKKT : prMarket2x2.IsShmyrevKKT prBidStar := by
  refine ⟨prBidStar_mem_bidPolytope,
    fun g => by
      rw [shmyrevPrice_prBidStar]
      fin_cases g <;> norm_num [prPriceStar],
    fun i g hpos g' => ?_⟩
  rw [shmyrevPrice_prBidStar]
  fin_cases i <;> fin_cases g <;> fin_cases g' <;>
    first
    | (norm_num [prBidStar] at hpos; done)
    | norm_num [prBidStar, prPriceStar, prMarket2x2, unitSupply_utility]

theorem prBidStar_isMinOn_and_isEquilibrium :
    IsMinOn (shmyrevObjective prMarket2x2) (bidPolytope prMarket2x2) prBidStar ∧
      prMarket2x2.IsEquilibrium prAllocStar prPriceStar ∧
      proportionalResponseStep prMarket2x2 prBidStar = prBidStar := by
  have hmin : IsMinOn (shmyrevObjective prMarket2x2) (bidPolytope prMarket2x2) prBidStar :=
    prBidStar_isShmyrevKKT.isMinOn
  have heq_div : prMarket2x2.IsEquilibrium
      (fun i g => prBidStar i g / shmyrevPrice prBidStar g) (shmyrevPrice prBidStar) :=
    (isMinOn_shmyrevObjective_iff_isEquilibrium prMarket2x2_nondegenerate
      (fun _ => by simp [prMarket2x2]) prBidStar).mp ⟨prBidStar_mem_bidPolytope, hmin⟩
  have hx_eq : (fun i g => prBidStar i g / shmyrevPrice prBidStar g) = prAllocStar := by
    rw [shmyrevPrice_prBidStar]
    ext i g
    fin_cases i <;> fin_cases g <;> norm_num [prBidStar, prPriceStar, prAllocStar]
  rw [hx_eq, shmyrevPrice_prBidStar] at heq_div
  have hfp :=
    prBidStar_isShmyrevKKT.proportionalResponseStep_eq prMarket2x2_nondegenerate.budget_pos
  exact ⟨hmin, heq_div, hfp⟩

theorem uniformBids_prMarket2x2 :
    uniformBids prMarket2x2 = ![![1, 1], ![1 / 2, 1 / 2]] := by
  ext i g
  have hcard : ∀ j : Fin 2,
      (Finset.univ.filter fun h : Fin 2 => 0 < prMarket2x2.utility j h).card = 2 := by
    intro j
    fin_cases j <;>
      · simp only [Finset.card_eq_two]
        refine ⟨0, 1, by decide, ?_⟩
        ext h
        fin_cases h <;> norm_num [prMarket2x2, unitSupply_utility]
  fin_cases i <;> fin_cases g <;>
    · rw [uniformBids_apply_of_pos (by norm_num [prMarket2x2, unitSupply_utility]), hcard]
      norm_num [prMarket2x2, unitSupply_budget]

private theorem shmyrevPrice_step0 :
    shmyrevPrice (uniformBids prMarket2x2) = ![3 / 2, 3 / 2] := by
  rw [uniformBids_prMarket2x2]
  ext g
  rw [shmyrevPrice_eq_sum, Fin.sum_univ_two]
  fin_cases g <;>
    · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num

theorem prMarket2x2_iter_one :
    proportionalResponse prMarket2x2 (uniformBids prMarket2x2) 1 =
      ![![4 / 3, 2 / 3], ![1 / 3, 2 / 3]] := by
  rw [proportionalResponse_succ, proportionalResponse_zero]
  ext i g
  have hZ : ∀ j : Fin 2, 0 < ∑ h : Fin 2,
      prMarket2x2.utility j h * uniformBids prMarket2x2 j h /
        shmyrevPrice (uniformBids prMarket2x2) h := by
    intro j
    rw [Fin.sum_univ_two, shmyrevPrice_step0, uniformBids_prMarket2x2]
    fin_cases j <;> norm_num [prMarket2x2, unitSupply_utility]
  rw [proportionalResponseStep_apply_of_pos g (hZ i)]
  rw [Fin.sum_univ_two, shmyrevPrice_step0, uniformBids_prMarket2x2]
  fin_cases i <;> fin_cases g <;>
    norm_num [prMarket2x2, unitSupply_budget, unitSupply_utility]

private theorem shmyrevPrice_step1 :
    shmyrevPrice (proportionalResponse prMarket2x2 (uniformBids prMarket2x2) 1) =
      ![5 / 3, 4 / 3] := by
  rw [prMarket2x2_iter_one]
  ext g
  rw [shmyrevPrice_eq_sum, Fin.sum_univ_two]
  fin_cases g <;>
    · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num

theorem prMarket2x2_iter_two :
    proportionalResponse prMarket2x2 (uniformBids prMarket2x2) 2 =
      ![![32 / 21, 10 / 21], ![1 / 6, 5 / 6]] := by
  rw [proportionalResponse_succ]
  ext i g
  have hZ : ∀ j : Fin 2, 0 < ∑ h : Fin 2,
      prMarket2x2.utility j h *
          proportionalResponse prMarket2x2 (uniformBids prMarket2x2) 1 j h /
        shmyrevPrice (proportionalResponse prMarket2x2 (uniformBids prMarket2x2) 1) h := by
    intro j
    rw [Fin.sum_univ_two, shmyrevPrice_step1, prMarket2x2_iter_one]
    fin_cases j <;> norm_num [prMarket2x2, unitSupply_utility]
  rw [proportionalResponseStep_apply_of_pos g (hZ i)]
  rw [Fin.sum_univ_two, shmyrevPrice_step1, prMarket2x2_iter_one]
  fin_cases i <;> fin_cases g <;>
    norm_num [prMarket2x2, unitSupply_budget, unitSupply_utility]

theorem prMarket2x2_step0_isOMDStep :
    IsOMDStep {v : EuclideanSpace ℝ (Fin 2 × Fin 2) | ofBidSpace v ∈ bidPolytope prMarket2x2}
      bidNegEntropyGrad 1 (shmyrevGradEuc prMarket2x2 (toBidSpace (uniformBids prMarket2x2)))
      (toBidSpace (uniformBids prMarket2x2))
      (toBidSpace (proportionalResponse prMarket2x2 (uniformBids prMarket2x2) 1)) := by
  rw [proportionalResponse_succ, proportionalResponse_zero]
  exact isOMDStep_proportionalResponseStep_of_pos
    (uniformBids_mem_bidPolytope prMarket2x2_nondegenerate.buyer_nonsatiated)
    fun i g hu => uniformBids_pos_of_utility_pos (prMarket2x2_nondegenerate.budget_pos i) hu

theorem bidKL_prBidStar_uniformBids :
    bidKL prBidStar (uniformBids prMarket2x2) = 3 * Real.log 2 := by
  have hu₀ := uniformBids_mem_bidPolytope prMarket2x2_nondegenerate.buyer_nonsatiated
  rw [bidKL_eq_sum_mul_log_div fun i => by rw [prBidStar_mem_bidPolytope.2.1 i, hu₀.2.1 i],
    uniformBids_prMarket2x2]
  simp only [Fin.sum_univ_two, prBidStar, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, zero_mul, add_zero, zero_add]
  norm_num [Real.log_inv]
  ring

theorem prMarket2x2_monotone_steps :
    shmyrevObjective prMarket2x2 (proportionalResponse prMarket2x2 (uniformBids prMarket2x2) 2) ≤
      shmyrevObjective prMarket2x2
        (proportionalResponse prMarket2x2 (uniformBids prMarket2x2) 1) ∧
    shmyrevObjective prMarket2x2
        (proportionalResponse prMarket2x2 (uniformBids prMarket2x2) 1) ≤
      shmyrevObjective prMarket2x2 (uniformBids prMarket2x2) := by
  have hb₀ := uniformBids_mem_bidPolytope prMarket2x2_nondegenerate.buyer_nonsatiated
  have h1 : shmyrevObjective prMarket2x2
        (proportionalResponse prMarket2x2 (uniformBids prMarket2x2) 1) ≤
      shmyrevObjective prMarket2x2 (uniformBids prMarket2x2) := by
    rw [proportionalResponse_succ, proportionalResponse_zero]
    exact shmyrevObjective_proportionalResponseStep_le hb₀
  have h2 : shmyrevObjective prMarket2x2
        (proportionalResponse prMarket2x2 (uniformBids prMarket2x2) 2) ≤
      shmyrevObjective prMarket2x2
        (proportionalResponse prMarket2x2 (uniformBids prMarket2x2) 1) := by
    rw [proportionalResponse_succ]
    exact shmyrevObjective_proportionalResponseStep_le
      (proportionalResponse_mem_bidPolytope hb₀ 1)
  exact ⟨h2, h1⟩

theorem prMarket2x2_convergence_bound {T : ℕ} (hT : 0 < T) :
    shmyrevObjective prMarket2x2 (proportionalResponse prMarket2x2 (uniformBids prMarket2x2) T) -
        shmyrevObjective prMarket2x2 prBidStar ≤
      3 * Real.log 2 / (T : ℝ) := by
  have htot : prMarket2x2.toFisherMarket.totalBudget = 3 := by
    rw [FisherMarket.totalBudget_eq_sum, toFisherMarket_budget, Fin.sum_univ_two]
    norm_num [prMarket2x2, unitSupply_budget]
  have hbound := shmyrevObjective_proportionalResponse_uniformBids_le
    prMarket2x2_nondegenerate.buyer_nonsatiated prBidStar_mem_bidPolytope hT
  simpa only [htot, Fintype.card_fin, Nat.cast_ofNat] using hbound

theorem prMarket2x2_convergence_T2 :
    shmyrevObjective prMarket2x2 (proportionalResponse prMarket2x2 (uniformBids prMarket2x2) 2) -
        shmyrevObjective prMarket2x2 prBidStar ≤
      3 * Real.log 2 / 2 := by
  simpa only [Nat.cast_ofNat] using prMarket2x2_convergence_bound (T := 2) (by norm_num)

end Asymmetric2x2

section ZeroUtilityBoundary

/-- Boundary `2 × 2` unit-supply linear Fisher market where buyer `0` has zero marginal utility
for good `1`. -/
def zeroUtilMarket2x2 : LinearFisherMarket (Fin 2) (Fin 2) :=
  unitSupply ![2, 1] ![![2, 0], ![1, 3]]
    (fun i => by fin_cases i <;> norm_num)
    (fun i g => by fin_cases i <;> fin_cases g <;> norm_num)

theorem zeroUtilMarket2x2_nondegenerate : zeroUtilMarket2x2.IsNonDegenerate :=
  ⟨fun i => by fin_cases i <;> norm_num [zeroUtilMarket2x2, unitSupply_budget],
   fun _ => by norm_num [zeroUtilMarket2x2, unitSupply_supply],
   fun i => by
     fin_cases i
     · exact ⟨0, by norm_num [zeroUtilMarket2x2, unitSupply_utility]⟩
     · exact ⟨1, by norm_num [zeroUtilMarket2x2, unitSupply_utility]⟩,
   fun g => by
     fin_cases g
     · exact ⟨0, by norm_num [zeroUtilMarket2x2, unitSupply_utility]⟩
     · exact ⟨1, by norm_num [zeroUtilMarket2x2, unitSupply_utility]⟩⟩

theorem uniformBids_zeroUtilMarket2x2 :
    uniformBids zeroUtilMarket2x2 = ![![2, 0], ![1 / 2, 1 / 2]] := by
  ext i g
  have hcard : ∀ j : Fin 2,
      (Finset.univ.filter fun h : Fin 2 => 0 < zeroUtilMarket2x2.utility j h).card =
        if j = 0 then 1 else 2 := by
    intro j
    fin_cases j
    · dsimp only
      rw [ite_eq_left (by decide), Finset.card_eq_one]
      refine ⟨0, ?_⟩
      ext h
      fin_cases h <;> norm_num [zeroUtilMarket2x2, unitSupply_utility]
    · dsimp only
      rw [ite_eq_right (by decide), Finset.card_eq_two]
      refine ⟨0, 1, by decide, ?_⟩
      ext h
      fin_cases h <;> norm_num [zeroUtilMarket2x2, unitSupply_utility]
  fin_cases i <;> fin_cases g
  · rw [uniformBids_apply_of_pos (by norm_num [zeroUtilMarket2x2, unitSupply_utility]), hcard]
    dsimp only
    rw [ite_eq_left (by decide)]
    norm_num [zeroUtilMarket2x2, unitSupply_budget]
  · rw [uniformBids_apply_of_nonpos (by norm_num [zeroUtilMarket2x2, unitSupply_utility])]
    norm_num
  · rw [uniformBids_apply_of_pos (by norm_num [zeroUtilMarket2x2, unitSupply_utility]), hcard]
    dsimp only
    rw [ite_eq_right (by decide)]
    norm_num [zeroUtilMarket2x2, unitSupply_budget]
  · rw [uniformBids_apply_of_pos (by norm_num [zeroUtilMarket2x2, unitSupply_utility]), hcard]
    dsimp only
    rw [ite_eq_right (by decide)]
    norm_num [zeroUtilMarket2x2, unitSupply_budget]

private theorem shmyrevPrice_zeroUtil_step0 :
    shmyrevPrice (uniformBids zeroUtilMarket2x2) = ![5 / 2, 1 / 2] := by
  rw [uniformBids_zeroUtilMarket2x2]
  ext g
  rw [shmyrevPrice_eq_sum, Fin.sum_univ_two]
  fin_cases g <;>
    · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num

theorem zeroUtilMarket2x2_iter_one :
    proportionalResponse zeroUtilMarket2x2 (uniformBids zeroUtilMarket2x2) 1 =
      ![![2, 0], ![1 / 16, 15 / 16]] := by
  rw [proportionalResponse_succ, proportionalResponse_zero]
  ext i g
  have hZ : ∀ j : Fin 2, 0 < ∑ h : Fin 2,
      zeroUtilMarket2x2.utility j h * uniformBids zeroUtilMarket2x2 j h /
        shmyrevPrice (uniformBids zeroUtilMarket2x2) h := by
    intro j
    rw [Fin.sum_univ_two, shmyrevPrice_zeroUtil_step0, uniformBids_zeroUtilMarket2x2]
    fin_cases j <;> norm_num [zeroUtilMarket2x2, unitSupply_utility]
  rw [proportionalResponseStep_apply_of_pos g (hZ i)]
  rw [Fin.sum_univ_two, shmyrevPrice_zeroUtil_step0, uniformBids_zeroUtilMarket2x2]
  fin_cases i <;> fin_cases g <;>
    norm_num [zeroUtilMarket2x2, unitSupply_budget, unitSupply_utility]

theorem zeroUtilMarket2x2_convergence_bound {T : ℕ} (hT : 0 < T) :
    shmyrevObjective zeroUtilMarket2x2
          (proportionalResponse zeroUtilMarket2x2 (uniformBids zeroUtilMarket2x2) T) -
        shmyrevObjective zeroUtilMarket2x2 prBidStar ≤
      Real.log 2 / (T : ℝ) := by
  have hbStar_mem : prBidStar ∈ bidPolytope zeroUtilMarket2x2 :=
    ⟨fun i g => by fin_cases i <;> fin_cases g <;> norm_num [prBidStar],
     fun i => by fin_cases i <;> simp [prBidStar, zeroUtilMarket2x2, Fin.sum_univ_two],
     fun i g hu => by
       fin_cases i <;> fin_cases g <;>
         first
         | (norm_num [zeroUtilMarket2x2, unitSupply_utility] at hu; done)
         | norm_num [prBidStar]⟩
  have hsupp : ∀ i g, 0 < prBidStar i g → 0 < uniformBids zeroUtilMarket2x2 i g := by
    intro i g hpos
    rw [uniformBids_zeroUtilMarket2x2]
    fin_cases i <;> fin_cases g <;>
      first | (norm_num [prBidStar] at hpos; done) | norm_num
  have hKL : bidKL prBidStar (uniformBids zeroUtilMarket2x2) = Real.log 2 := by
    have hu₀ := uniformBids_mem_bidPolytope zeroUtilMarket2x2_nondegenerate.buyer_nonsatiated
    rw [bidKL_eq_sum_mul_log_div fun i => by rw [hbStar_mem.2.1 i, hu₀.2.1 i],
      uniformBids_zeroUtilMarket2x2]
    simp only [Fin.sum_univ_two, prBidStar, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, zero_mul, add_zero, zero_add]
    norm_num [Real.log_one]
  have hbase := shmyrevObjective_proportionalResponse_le_div
    (uniformBids_mem_bidPolytope zeroUtilMarket2x2_nondegenerate.buyer_nonsatiated)
    hbStar_mem hsupp hT
  simpa only [hKL] using hbase

end ZeroUtilityBoundary

section PublicApiEquations

theorem prBidStar_isEquilibrium_direct :
    prMarket2x2.IsEquilibrium (fun i g => prBidStar i g / shmyrevPrice prBidStar g)
      (shmyrevPrice prBidStar) :=
  prBidStar_isShmyrevKKT.isEquilibrium fun _ => by simp [prMarket2x2]

theorem proportionalResponseStep_zeroFallback (g : Fin 2) :
    proportionalResponseStep prMarket2x2 ![![0, 0], ![1, 0]] 0 g = 0 := by
  have hZ : ∑ h : Fin 2, prMarket2x2.utility 0 h * (![![0, 0], ![1, 0]] 0 h) /
      shmyrevPrice ![![0, 0], ![1, 0]] h = 0 := by
    rw [Fin.sum_univ_two]
    norm_num
  rw [proportionalResponseStep_apply_of_sum_eq_zero g hZ]
  fin_cases g <;> norm_num

theorem public_api_equations_test :
    toBidSpace prBidStar (0, 0) = 2 ∧
    ofBidSpace (toBidSpace prBidStar) 0 0 = 2 ∧
    bidNegEntropy (toBidSpace prBidStar) = 2 * Real.log 2 ∧
    bidNegEntropyGrad (toBidSpace prBidStar) (0, 0) = Real.log 2 + 1 ∧
    shmyrevGradEuc prMarket2x2 (toBidSpace prBidStar) (0, 0) =
      1 + Real.log 2 - Real.log 2 ∧
    bidKL prBidStar prBidStar = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [toBidSpace_apply]
    norm_num [prBidStar]
  · rw [ofBidSpace_apply, toBidSpace_apply]
    norm_num [prBidStar]
  · rw [bidNegEntropy_eq, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, toBidSpace_apply, prBidStar]
    norm_num [Real.log_one]
  · rw [bidNegEntropyGrad_apply, toBidSpace_apply]
    norm_num [prBidStar]
  · rw [shmyrevGradEuc_apply, ofBidSpace_toBidSpace, shmyrevPrice_prBidStar]
    norm_num [prPriceStar, prMarket2x2, unitSupply_utility]
  · rw [bidKL_eq]
    simp only [Fin.sum_univ_two, prBidStar]
    norm_num [Real.log_one]

end PublicApiEquations

end CslibFrontierTests.GameTheory.Market.ProportionalResponse
