/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.FineGrained.ReplacementScheduleDesign
import CslibFrontier.Computability.Complexity.FineGrained.SparseBranchAsymptotics
import CslibFrontier.Init
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Replacement Schedule Design and Sparse Branch Asymptotics Witnesses

Consolidated concrete replacement design and sparse branching asymptotics witnesses.
-/

set_option linter.privateModule false
section
noncomputable section

namespace Cslib.Complexity.SubexponentialSAT.ReplacementScheduleDesignTests

open Finset
open scoped BigOperators
open Cslib.LinearAlgebra Cslib.ReplacementCounting
open Cslib.Complexity.SubexponentialSAT.ReplacementParams

/-- Rational-to-real identity check for `tauRat`, `threeTermExponent_eq_rowCost`, and
`notMem_interval_iff`. -/
example (β n : ℕ) :
    (tauRat n : ℝ) = tau n ∧
      threeTermExponent (numGroups n) (numNodes n) (rowBound β n) (auxDim n) (tau n) =
        rowCost β n :=
  ⟨cast_tauRat n, threeTermExponent_eq_rowCost β n⟩

/-- Singleton-scope family on `Fin n`, where factor `f : Fin n` has scope `{f}` (`b = 1, w = 1,
M = n`). -/
def singletonScope (n : ℕ) (f : Fin n) : Finset (Fin n) :=
  {f}

theorem sum_card_singletonScope (n : ℕ) :
    (∑ f : Fin n, #(singletonScope n f)) = n := by
  simp [singletonScope]

theorem var_deg_singletonScope (n : ℕ) (v : Fin n) :
    #{f : Fin n | v ∈ singletonScope n f} ≤ 1 := by
  have hEq : univ.filter (fun f : Fin n => v ∈ singletonScope n f) = {v} := by
    ext f
    simp [singletonScope, eq_comm]
  rw [hEq, card_singleton]

/-- Nonvacuous concrete witness at `n = 2 ^ (2 ^ 50)` and `β = b = w = 1`:
`Feasible 1 n 1 1 n` holds with `rowCost 1 n < 1 / 3`, and `Feasible.exists_replacementDesign` +
`Feasible.toCountingDesign` + `Feasible.domainExaminationBound_le_mul_exp_rowCost` produce a
concrete schedule `ReplacementDesign` and induced `Cslib.ReplacementCounting.Design` satisfying the
subexponential domain-examination bound. -/
example :
    ∃ m n : ℕ,
      m = 2 ^ 50 ∧
      n = 2 ^ m ∧
      rowCost 1 n < 1 / 3 ∧
      ∃ (hF : Feasible 1 n 1 1 (∑ f : Fin n, #(singletonScope n f)))
        (D : ReplacementDesign (singletonScope n) (numNodes n) (numGroups n)
          (intervalStart 1 n) (rowBound 1 n) (tauRat n)),
        let C := hF.toCountingDesign D univ
        (∑ t : Fin (numNodes n),
            (#{p : Finset (Fin n) × Finset (Fin n) | #p.1 ≤ 0 ∧ p.2 ⊆ p.1} : ℝ) *
              (2 * (#(C.measurementBox t) : ℝ) *
                ∑ g : Fin (numGroups n), (Fintype.card (C.LocalCube t g) : ℝ))) ≤
          2 * (numNodes n : ℝ) * (numGroups n : ℝ) *
            Real.exp ((0 + 4) * (n : ℝ) * rowCost 1 n) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 2 ^ 50 := ⟨2 ^ 50, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 ^ m := ⟨2 ^ m, rfl⟩
  have hcl_n : Nat.clog 2 n = 2 ^ 50 := by
    rw [hn, Nat.clog_pow 2 m one_lt_two, hm]
  have hcl_cl : Nat.clog 2 (Nat.clog 2 n) = 50 := by
    rw [hcl_n]
    exact Nat.clog_pow 2 50 one_lt_two
  have hr_eq : numGroups n = 13421 := by
    unfold numGroups
    rw [hcl_cl, hcl_n]
    have hsq : (2 ^ 50 : ℕ).sqrt = 2 ^ 25 :=
      le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num)))
        (Nat.le_sqrt.mpr (by norm_num))
    rw [hsq]
    norm_num
  have hQ_eq : numNodes n = 175921860444 := by
    unfold numNodes
    rw [hcl_cl, hcl_n]
    norm_num
  have hR_eq : rowBound 1 n = 134217728 := by
    unfold rowBound
    rw [hcl_n]
    have hsq : (2 ^ 50 - 1 : ℕ).sqrt = 2 ^ 25 - 1 :=
      le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num)))
        (Nat.le_sqrt.mpr (by norm_num))
    simp only [show (2 ^ 50 : ℕ) ≠ 0 by positivity, ↓reduceIte, hsq]
    norm_num
  have hr : 2 ≤ numGroups n := by rw [hr_eq]; norm_num
  have hR : 32 ≤ rowBound 1 n := by rw [hR_eq]; norm_num
  have hRQ : 6 * rowBound 1 n ≤ numNodes n := by rw [hR_eq, hQ_eq]; norm_num
  have hsub := interval_subset_range (β := 1) hr (by omega) (by omega)
  have hrc := rowCost_le hr hR hRQ
  have hrc_lt : rowCost 1 n < 1 / 3 := hrc.trans_lt <| by
    rw [hcl_cl, hcl_n, show ((2 ^ 50 : ℕ) : ℝ) = ((2 : ℝ) ^ 25) ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)]
    norm_num
  have hF : Feasible 1 n 1 1 (∑ f : Fin n, #(singletonScope n f)) := by
    rw [sum_card_singletonScope]
    exact {
      twenty_le := by
        rw [hn]
        exact (by norm_num : 20 ≤ 2 ^ 5).trans
          (Nat.pow_le_pow_right two_pos (by rw [hm]; norm_num))
      two_le_numGroups := hr
      thirtyTwo_le_rowBound := hR
      six_mul_rowBound_le_numNodes := hRQ
      tau_pos := by unfold tau; rw [hr_eq, hcl_n]; positivity
      tau_le_half := by unfold tau; rw [hr_eq, hcl_n]; norm_num
      auxDim_le := auxDim_le_two_pow n
      aux_balance :=
        (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (auxDim_le_two_pow n) 2)).trans <| by
          rw [show 4 = 2 ^ 2 from rfl, ← pow_mul, ← pow_add, hn]
          exact Nat.pow_le_pow_right two_pos
            (by rw [Nat.clog_pow 2 m one_lt_two, hm]; norm_num)
      var_balance := by
        rw [hQ_eq, hr_eq, hn]
        exact (by norm_num : 2 * 175921860444 * 13421 ^ 2 ≤ 2 ^ 66).trans
          (Nat.pow_le_pow_right two_pos (by rw [hm]; norm_num))
      card_interval_eq := card_interval (by omega)
      interval_subset := hsub
      mem_interval_of_close := fun k hk =>
        ⟨mem_interval_of_abs_sub_le hr hR (by omega) hk,
          Nat.lt_succ_iff.mp
            (mem_range.mp (hsub (mem_interval_of_abs_sub_le hr hR (by omega) hk)))⟩
      binomTail_lt := binomTail_lt_tailBudget le_rfl hr hR hRQ le_rfl (by rw [hcl_n]; norm_num)
      rowCost_bound := hrc
    }
  obtain ⟨D⟩ := hF.exists_replacementDesign (singletonScope n) le_rfl le_rfl
    (var_deg_singletonScope n)
    (fun f => by simp [singletonScope])
    (by rw [sum_card_singletonScope, one_mul])
  refine ⟨m, n, hm, hn, hrc_lt, hF, D, ?_⟩
  have hq : ((0 : ℕ) : ℝ) ≤ (0 : ℝ) * (n : ℝ) * ((rowBound 1 n : ℝ) / numNodes n) := by
    simp only [Nat.cast_zero, zero_mul, le_refl]
  exact (hF.domainExaminationBound_le_mul_exp_rowCost D univ le_rfl hq).1

end Cslib.Complexity.SubexponentialSAT.ReplacementScheduleDesignTests

end
end

namespace Cslib.Complexity.SubexponentialSAT.SparseBranchAsymptoticsTests

open Finset
open Cslib.BitString
open Cslib.LinearAlgebra
open Cslib.Logic.PL
open Cslib.Complexity.SubexponentialSAT
open Cslib.Complexity.SubexponentialSAT.ReplacementParams

-- 1. Concrete check of `mul_iter_clog_sq_div_sqrt_clog_le_interpolationScale`,
--    `div_sqrt_clog_le_interpolationScale`, and
--    `two_mul_numNodes_mul_numGroups_le_interpolationScale` at `n = 16384`.
example :
    (16384 : ℝ) * (Nat.clog 2 (Nat.clog 2 16384) : ℝ) ^ 2 / Real.sqrt (Nat.clog 2 16384) ≤
      16 * interpolationScale 16384 ∧
    ((16384 / (Nat.clog 2 16384).sqrt : ℕ) : ℝ) ≤ 32 * interpolationScale 16384 ∧
    2 * (numNodes 16384 : ℝ) * (numGroups 16384 : ℝ) ≤ interpolationScale 16384 :=
  ⟨mul_iter_clog_sq_div_sqrt_clog_le_interpolationScale le_rfl,
    div_sqrt_clog_le_interpolationScale le_rfl,
    two_mul_numNodes_mul_numGroups_le_interpolationScale le_rfl le_rfl⟩

-- 2. Nonvacuous end-to-end check of
--    `CNF.exists_branch_schedule_and_examBound_parityRowSystem_of_le_clog_pow` at `k = 3`,
--    `C_B = 1`, `β_B = 1` on `emptyCNF n` (`n ≥ N₁`).
/-- Empty CNF on `n` variables for nonvacuous test instantiation. -/
def emptyCNF (n : ℕ) : CNF (Fin n) := []

/-- Canonical free-variable equivalence on `emptyCNF n` (`heavyVars = ∅`). -/
def emptyCNFEquiv (n b₀ : ℕ) :
    ↥(univ \ heavyVars univ
      (univ : Finset (Fin ([] : List (Fin (emptyCNF n).length → Bool)).length))
      (fun j => equationScope ((emptyCNF n).parityRowSystem [] j)) b₀) ≃ Fin n where
  toFun v := v.val
  invFun v := ⟨v, by
    have h0 :
        heavyVars (univ : Finset (Fin n))
          (univ : Finset (Fin ([] : List (Fin (emptyCNF n).length → Bool)).length))
          (fun j => equationScope ((emptyCNF n).parityRowSystem [] j)) b₀ = ∅ := by
      ext u
      simp [heavyVars, varIncidence, emptyCNF]
    rw [h0]
    exact mem_sdiff.mpr ⟨mem_univ v, notMem_empty v⟩⟩
  left_inv v := by ext; rfl
  right_inv v := rfl

example :
    ∃ N₁ : ℕ, 16384 ≤ N₁ ∧
      ∀ n ≥ N₁,
        let φ := emptyCNF n
        let W := initialRowWeightBound 1 φ.length
        let b₀ := CNF.parityBranchThreshold 3 W (Fintype.card (Fin n))
        let S := heavyVars univ
          (univ : Finset (Fin ([] : List (Fin φ.length → Bool)).length))
          (fun j => equationScope (φ.parityRowSystem [] j)) b₀
        ∀ b : Fin n → Bool,
          ∃ (hF : Feasible (2 * 1 + 5) n (b₀ + 1) (max (3 * (W * 2 ^ 3)) 1)
              (∑ f : {j : Fin ([] : List (Fin φ.length → Bool)).length //
                  j ∈ (univ : Finset (Fin ([] : List (Fin φ.length → Bool)).length))} ⊕ Fin n,
                #(branchAugmentedScope S (emptyCNFEquiv n b₀) univ (φ.parityRowSystem []) b f)))
            (D : ReplacementDesign
              (branchAugmentedScope S (emptyCNFEquiv n b₀) univ (φ.parityRowSystem []) b)
              (numNodes n) (numGroups n) (intervalStart (2 * 1 + 5) n)
              (rowBound (2 * 1 + 5) n) (tauRat n)),
            let d := 3 * (([] : List (Fin φ.length → Bool)).length +
              2 * (branchPrecision (Fintype.card (Fin n)) - 1))
            let q := (d * rowBound (2 * 1 + 5) n) / numNodes n
            let C := hF.toCountingDesign D univ
            (∑ t : Fin (numNodes n),
                (#{p : Finset (Fin n) × Finset (Fin n) | #p.1 ≤ q ∧ p.2 ⊆ p.1} : ℝ) *
                  (2 * (#(C.measurementBox t) : ℝ) *
                    ∑ g : Fin (numGroups n), (Fintype.card (C.LocalCube t g) : ℝ))) ≤
              (2 : ℝ) ^ ((CNF.parityBranchExamScaleCoeff 3 1 : ℝ) *
                interpolationScale (Fintype.card (Fin n))) := by
  obtain ⟨N₁, hN₁, hsched⟩ :=
    CNF.exists_branch_schedule_and_examBound_parityRowSystem_of_le_clog_pow 3 1 1
  refine ⟨N₁, hN₁, fun n hn => ?_⟩
  intro φ W b₀ S b
  have hk : ∀ c ∈ φ, c.length ≤ 3 := by simp [φ, emptyCNF]
  have hcard : N₁ ≤ Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hn
  have hm : φ.length ≤ 1 * Fintype.card (Fin n) := by simp [φ, emptyCNF]
  have hB : 1 ≤ 1 * Nat.clog 2 (Fintype.card (Fin n)) ^ 1 := by
    rw [Fintype.card_fin, one_mul, pow_one]
    have : 2 ^ 0 < n := by omega
    exact (Nat.lt_clog_iff_pow_lt one_lt_two).mpr this
  have hW : ∀ r ∈ ([] : List (Fin φ.length → Bool)), weight r ≤ W := by simp
  have hlen : ([] : List (Fin φ.length → Bool)).length ≤ 6 * Fintype.card (Fin n) := by simp
  obtain ⟨hF, D, hexam⟩ :=
    (hsched hk hcard hm hB le_rfl hW hlen (emptyCNFEquiv n b₀)).2.1 b
  exact ⟨hF, D, hexam univ⟩

end Cslib.Complexity.SubexponentialSAT.SparseBranchAsymptoticsTests
