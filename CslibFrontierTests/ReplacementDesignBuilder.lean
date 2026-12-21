/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate

import CslibFrontier.Init
import CslibFrontier.Computability.PolyTime.LinearAlgebra.ReplacementDesignBuilder
import CslibFrontier.Computability.Complexity.FineGrained.ReplacementParams
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.NormNum

/-!
# Concrete tests for replacement design builder and parameter schedule (Lemmas 4.7–4.8)

Computational (`rfl` / `decide`), specification-bridge, and `fun_prop` synthesis tests for
`withNeutralScopesList` and `buildReplacementDesignData` ([OpenAI2026ETH], §4.6, Lemma 4.7),
together with a small-`n` negative control and concrete feasible point for Lemma 4.8.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ReplacementDesignBuilder

open Finset Polynomial Cslib.BitString Cslib.LinearAlgebra Turing.MultiTapeTM

/-- Sample raw 2-scope family on 4 variables (`b₀ = 1`). -/
abbrev rawScopes : List (List ℕ) := [[0, 2], [1, 3]]
/-- Neutral-augmented 6-scope family (`b = 2`, `M = 8`). -/
abbrev augScopes : List (List ℕ) := withNeutralScopesList rawScopes 4
/-- Balanced variable schedule on `n_free = 4, Q = 2, r = 2`. -/
abbrev sampleVarSched : List (List ℕ) := [[0, 0], [0, 1], [1, 0], [1, 1]]
/-- Balanced factor schedule on `augScopes` mapping the 8 incidences to distinct labels. -/
abbrev sampleScopeSched : List (List ℕ) := [[0, 1], [0, 0], [1, 1], [1, 0], [1, 1], [1, 0]]
/-- Design output with relaxed parameters `(n_free = 4, D = 16, Q = 2, r = 2, A₀ = 1, R = 2)`. -/
abbrev sampleData : ReplacementDesignData :=
  buildReplacementDesignData 4 16 2 2 1 2 augScopes sampleVarSched sampleScopeSched

private def dotRow (row vals : List ℤ) : ℤ :=
  ((List.range row.length).map fun j => row.getD j 0 * vals.getD j 0).sum
private def evalReplRow (table : List (List ℤ)) (t : ℤ) (ξ : List ℤ) : ℤ :=
  ((List.range ξ.length).map fun i => evalCoeffList t (table.getD i []) * ξ.getD i 0).sum

/-! ### 1. Neutral-singleton scope augmentation and `withNeutralScope` agreement -/
example : augScopes = [[0, 2], [1, 3], [0], [1], [2], [3]] ∧
    scopeIncidencesList 4 augScopes =
      [(0, 0), (0, 2), (1, 1), (1, 3), (2, 0), (3, 1), (4, 2), (5, 3)] ∧
    normalizeScopeSchedules 4 2 2 [[0, 2], [9]] [[1, 1], [1, 1]] = [[1, 1], [0, 0]] :=
  ⟨rfl, rfl, rfl⟩

example : (∀ v : Fin 4, varIncidence univ (listScopeFamily 4 augScopes) v = 2) ∧
    totalIncidence univ (listScopeFamily 4 augScopes) = 8 :=
  ⟨fun v => by rw [varIncidence_listScopeFamily_withNeutralScopesList]; revert v; decide,
   by rw [totalIncidence_listScopeFamily_withNeutralScopesList]; decide⟩

/-! ### 2. Concrete construction: groups, truncation, `T = 0` identity, restricted kernel -/
example : incidenceLabelsList 4 2 2 augScopes sampleVarSched sampleScopeSched =
      [8, 9, 2, 3, 12, 6, 13, 7] ∧
    sampleData.varGroups = [[[0, 1], [2, 3]], [[0, 2], [1, 3]]] ∧
    sampleData.factorGroups = sampleScopeSched ∧ sampleData.copyCount = 1 ∧
    sampleData.denom = 2 ∧ sampleData.placements.Nodup ∧
    sampleData.measurementMatrix.length = 9 ∧
    decide ((buildReplacementDesignData 4 5 2 2 1 2 augScopes sampleVarSched sampleScopeSched) ≠
      sampleData) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, by decide, rfl, rfl⟩

example :
    (sampleData.incidences.all fun (f, v) =>
      let tbl := sampleData.lookupReplacementRow f v
      decide (tbl.length = 4) && tbl.all (fun row => decide (row.length = 2)) &&
        (List.range 4).all fun i =>
          decide (evalCoeffList 0 (tbl.getD i []) = if i = v then sampleData.denom else 0)) = true ∧
    (((sampleData.groupMeasurementMatrices.getD 0 []).getD 0 []).all fun r_row =>
      decide (dotRow r_row [1, -1] = 0)) = true ∧
    evalReplRow (sampleData.lookupReplacementRow 2 0) 0 [1, -1, 0, 0] = 2 ∧
    evalReplRow (sampleData.lookupReplacementRow 2 0) 1 [1, -1, 0, 0] = 0 ∧
    (buildReplacementDesignData 4 1 0 2 0 1 [[0]] [[]] [[]]).measurementMatrix = [] ∧
    (buildReplacementDesignData 4 4 2 0 1 2 [[0]] [[]] [[]]).copyCount = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 3. Nonvacuous semantic bridge with relaxed parameters (`b₀ = 1`, `τ = 9 / 4`)

This exercises the constructor's relaxed hypotheses, not the full numerical regime of Lemma 4.7:
here `R = Q`, `τ > 1 / 2`, and the lemma's size hypotheses do not hold. -/
example : ∃ D : ReplacementDesign (listScopeFamily 4 augScopes) 2 2 1 2 (9 / 4),
    sampleData.Refines augScopes D := by
  have hbal : BalancedSchedule (by decide : 1 ≤ 2) 4 2 augScopes sampleVarSched sampleScopeSched :=
    (balancedSchedule_iff_exec (by decide) 4 2 augScopes sampleVarSched sampleScopeSched).mpr
      (by decide)
  have hb₀ : ∀ v : Fin 4, varIncidence univ (listScopeFamily 4 rawScopes) v ≤ 1 := by decide
  have htail : binomTailProb 2 2 1 2 ≤ (9 / 4 : ℚ) / ((2 : ℚ) * ((1 + 1 : ℕ) : ℚ)) := by
    have hcard : (#(measurementIndices 2 2 1 2) : ℚ) =
        ((2 ^ (2 * 2) : ℕ) : ℚ) * binomTailProb 2 2 1 2 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        card_measurementIndices_cast_eq 2 2 1 2 (by decide)
    have h9 : #(measurementIndices 2 2 1 2) = 9 := by rw [card_measurementIndices_eq]; rfl
    rw [h9] at hcard; push_cast at hcard ⊢; linarith
  exact exists_replacementDesign_withNeutralScopesList (D_cap := 16) rawScopes sampleVarSched
    sampleScopeSched (by decide) (by decide) (by decide) (by decide) (by norm_num) (by omega)
    hb₀ htail hbal

/-! ### 4. Compositional `fun_prop` synthesis and unary-encoding guards -/
example : ComputableInPolyTime
    (fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (List (List ℕ) × List (List ℕ) × List (List ℕ)) =>
      let d := buildReplacementDesignData p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2.1 p.2.1.2.2
        (withNeutralScopesList p.2.2.1 p.1.1) p.2.2.2.1 p.2.2.2.2
      (d.varGroups, d.groupMeasurementMatrices, d.denom, d.lookupReplacementRow 0 0))
    (encProd (encProd encUnary (encProd encUnary encUnary))
      (encProd (encProd encUnary (encProd encUnary encUnary))
        (encProd (encList (encList encNat))
          (encProd (encList (encList encNat)) (encList (encList encNat))))))
    (encProd (encList (encList (encList encNat)))
      (encProd (encList (encList (encList (encList encIntBin))))
        (encProd encIntBin (encList (encList encIntBin))))) := by fun_prop

example : True := by
  fail_if_success
    have : ComputableInPolyTime (fun n : ℕ => withNeutralScopesList [] n)
      encNat (encList (encList encNat)) := by fun_prop (config := { maxSteps := 32 })
  fail_if_success
    have : ComputableInPolyTime (fun D : ℕ => buildReplacementDesignData 1 D 1 2 0 1 [] [] [])
      encNat encReplacementDesignData := by fun_prop (config := { maxSteps := 32 })
  trivial

/-! ### 5. Replacement parameter schedule: negative control and concrete feasible point -/

section Params

open Cslib.Complexity.SubexponentialSAT Cslib.Complexity.SubexponentialSAT.ReplacementParams

-- At `n = 20` (`λ = 5`, `ν = 3`), `numGroups 20 = 0 < 2`, so `Feasible 1 20 1 1 20` fails.
example : numGroups 20 = 0 ∧ numNodes 20 = 0 ∧ ¬Feasible 1 20 1 1 20 := by
  have hcl20 : Nat.clog 2 20 = 5 :=
    le_antisymm ((Nat.clog_le_iff_le_pow one_lt_two).mpr (by norm_num))
      (Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt one_lt_two).mpr (by norm_num)))
  have hcl5 : Nat.clog 2 5 = 3 :=
    le_antisymm ((Nat.clog_le_iff_le_pow one_lt_two).mpr (by norm_num))
      (Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt one_lt_two).mpr (by norm_num)))
  have hsq5 : (5 : ℕ).sqrt = 2 :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))
  have hr : numGroups 20 = 0 := by unfold numGroups; rw [hcl20, hcl5, hsq5]; norm_num
  have hQ : numNodes 20 = 0 := by unfold numNodes; rw [hcl20, hcl5]
  exact ⟨hr, hQ, fun hf => by have := hf.two_le_numGroups; omega⟩

-- At `n = 2 ^ (2 ^ 50)` and `β = b = w = 1`, `Feasible` holds and `rowCost 1 n < 1 / 3`.
example : ∃ m n : ℕ, m = 2 ^ 50 ∧ n = 2 ^ m ∧ numGroups n = 13421 ∧
    numNodes n = 175921860444 ∧ rowBound 1 n = 134217728 ∧
    Feasible 1 n 1 1 n ∧ rowCost 1 n < 1 / 3 := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 2 ^ 50 := ⟨2 ^ 50, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 ^ m := ⟨2 ^ m, rfl⟩
  have hcl_n : Nat.clog 2 n = 2 ^ 50 := by rw [hn, Nat.clog_pow 2 m one_lt_two, hm]
  have hcl_cl : Nat.clog 2 (Nat.clog 2 n) = 50 := by
    rw [hcl_n]; exact Nat.clog_pow 2 50 one_lt_two
  have hr_eq : numGroups n = 13421 := by
    unfold numGroups; rw [hcl_cl, hcl_n]
    have hsq : (2 ^ 50 : ℕ).sqrt = 2 ^ 25 :=
      le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num)))
        (Nat.le_sqrt.mpr (by norm_num))
    rw [hsq]; norm_num
  have hQ_eq : numNodes n = 175921860444 := by unfold numNodes; rw [hcl_cl, hcl_n]; norm_num
  have hR_eq : rowBound 1 n = 134217728 := by
    unfold rowBound; rw [hcl_n]
    have hsq : (2 ^ 50 - 1 : ℕ).sqrt = 2 ^ 25 - 1 :=
      le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num)))
        (Nat.le_sqrt.mpr (by norm_num))
    simp only [show (2 ^ 50 : ℕ) ≠ 0 by positivity, ↓reduceIte, hsq]; norm_num
  have hr : 2 ≤ numGroups n := by rw [hr_eq]; norm_num
  have hR : 32 ≤ rowBound 1 n := by rw [hR_eq]; norm_num
  have hRQ : 6 * rowBound 1 n ≤ numNodes n := by rw [hR_eq, hQ_eq]; norm_num
  have hsub := interval_subset_range (β := 1) hr (by omega) (by omega)
  have hrc := rowCost_le hr hR hRQ
  have hrc_lt : rowCost 1 n < 1 / 3 := hrc.trans_lt <| by
    rw [hcl_cl, hcl_n, show ((2 ^ 50 : ℕ) : ℝ) = ((2 : ℝ) ^ 25) ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)]; norm_num
  refine ⟨m, n, hm, hn, hr_eq, hQ_eq, hR_eq, {
    twenty_le := by
      rw [hn]; exact (by norm_num : 20 ≤ 2 ^ 5).trans
        (Nat.pow_le_pow_right two_pos (by rw [hm]; norm_num))
    two_le_numGroups := hr
    thirtyTwo_le_rowBound := hR
    six_mul_rowBound_le_numNodes := hRQ
    tau_pos := by unfold tau; rw [hr_eq, hcl_n]; positivity
    tau_le_half := by unfold tau; rw [hr_eq, hcl_n]; norm_num
    auxDim_le := auxDim_le_two_pow n
    aux_balance := (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (auxDim_le_two_pow n) 2)).trans <| by
      rw [show 4 = 2 ^ 2 from rfl, ← pow_mul, ← pow_add, hn]
      exact Nat.pow_le_pow_right two_pos (by rw [Nat.clog_pow 2 m one_lt_two, hm]; norm_num)
    var_balance := by
      rw [hQ_eq, hr_eq, hn]; exact (by norm_num : 2 * 175921860444 * 13421 ^ 2 ≤ 2 ^ 66).trans
        (Nat.pow_le_pow_right two_pos (by rw [hm]; norm_num))
    card_interval_eq := card_interval (by omega)
    interval_subset := hsub
    mem_interval_of_close := fun k hk =>
      ⟨mem_interval_of_abs_sub_le hr hR (by omega) hk,
        Nat.lt_succ_iff.mp (mem_range.mp (hsub (mem_interval_of_abs_sub_le hr hR (by omega) hk)))⟩
    binomTail_lt := binomTail_lt_tailBudget le_rfl hr hR hRQ le_rfl (by rw [hcl_n]; norm_num)
    rowCost_bound := hrc }, hrc_lt⟩

end Params

end CslibFrontierTests.ReplacementDesignBuilder
