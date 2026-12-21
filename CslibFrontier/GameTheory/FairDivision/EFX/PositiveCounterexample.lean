/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.FairDivision.Indivisible.Basic
public import Mathlib.Data.Fin.VecNotation
import CslibFrontier.Tactic.CheckNatIntervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# A positive four-agent EFX counterexample

Theorem 1 of [MahabadiRamakrishnanTarnawski2026], submission PDF pp. 3 and 7,
gives eight goods with strictly positive additive valuations for which no complete allocation
is both EFX and Pareto optimal. The finite certificate checks every ownership assignment.
-/

public section

namespace Cslib.GameTheory.FairDivision.Indivisible.PositiveCounterexample

open Finset

/-- Theorem 1's table, with goods ordered `x,y,a,b,c,d,p,q`. -/
@[expose] def valuation : AdditiveValuation 4 8 ℕ where
  weight := ![![7, 6, 3, 3, 1, 1, 2, 1], ![6, 7, 1, 3, 3, 1, 1, 2],
    ![7, 6, 1, 1, 3, 3, 2, 1], ![6, 7, 3, 1, 1, 3, 1, 2]]
  weight_nonneg _ _ := Nat.zero_le _

/-- All of Theorem 1's item values are strictly positive. -/
theorem values_pos (i : Fin 4) (g : Fin 8) : 0 < valuation.weight i g := by
  fin_cases i <;> fin_cases g <;> decide

private abbrev Allocation := Fin 8 → Fin 4

private def allocation (n : ℕ) : Allocation :=
  fun g => ⟨n / 4 ^ (g : ℕ) % 4, Nat.mod_lt _ (by decide)⟩

private def witnesses : List Allocation :=
  [![0, 2, 3, 1, 1, 3, 2, 1],
    ![2, 0, 3, 1, 1, 3, 0, 3],
    ![1, 3, 0, 0, 2, 2, 0, 1],
    ![1, 3, 0, 0, 2, 2, 2, 1],
    ![0, 2, 3, 1, 1, 3, 2, 3],
    ![2, 0, 3, 1, 1, 3, 0, 1],
    ![3, 1, 0, 0, 2, 2, 0, 3],
    ![3, 1, 0, 0, 2, 2, 2, 3],
    ![0, 1, 3, 0, 2, 2, 2, 3],
    ![0, 1, 3, 0, 2, 2, 3, 3],
    ![0, 1, 3, 1, 2, 2, 3, 3],
    ![0, 1, 3, 1, 2, 3, 2, 3],
    ![0, 2, 3, 1, 1, 3, 0, 3],
    ![0, 3, 0, 1, 2, 2, 2, 1],
    ![0, 3, 3, 1, 1, 2, 2, 1],
    ![0, 3, 3, 1, 1, 2, 2, 2],
    ![1, 3, 0, 0, 2, 2, 2, 3],
    ![2, 0, 3, 1, 1, 3, 2, 1],
    ![2, 0, 3, 1, 1, 3, 2, 3],
    ![2, 1, 0, 0, 1, 3, 3, 3],
    ![2, 1, 0, 0, 2, 3, 0, 3],
    ![2, 1, 3, 0, 1, 3, 0, 3],
    ![2, 3, 0, 0, 1, 2, 0, 1],
    ![2, 3, 0, 1, 1, 3, 0, 1]]

private def utility (a : Allocation) (i j : Fin 4) : ℕ :=
  ∑ g, if a g = j then valuation.weight i g else 0

private def verified (n : ℕ) : Prop :=
  let a := allocation n
  -- Inspect the owner of the good directly, so each relevant removal is tested once.
  (∀ i g, i ≠ a g → utility a i (a g) - valuation.weight i g ≤ utility a i i) →
    witnesses.any (fun b => decide
      ((∀ i, utility a i i ≤ utility b i i) ∧ ∃ i, utility a i i < utility b i i)) = true

private instance (n : ℕ) : Decidable (verified n) := by
  unfold verified
  infer_instance

check_nat_intervals verified_all for verified with 256 blocks of depth 8

/-- Theorem 1 of [MahabadiRamakrishnanTarnawski2026], submission PDF p. 3.
No allocation for the positive four-agent instance is both EFX and Pareto optimal. -/
theorem not_isEFX_and_isParetoOptimal (A : BundleAllocation 4 8) :
    ¬ (valuation.toMonotoneValuation.IsEFX A ∧
      valuation.toMonotoneValuation.IsParetoOptimal A) := by
  rintro ⟨hefx, hcomplete, hoptimal⟩
  have hmem := BundleAllocation.mem_completeAllocationList_iff.mpr hcomplete
  rw [BundleAllocation.completeAllocationList, List.mem_map] at hmem
  obtain ⟨a, _, rfl⟩ := hmem
  have hfair (i : Fin 4) (g : Fin 8) (_ : i ≠ a g) :
      utility a i (a g) - valuation.weight i g ≤ utility a i i := by
    have hg : g ∈ (BundleAllocation.ofAssignment a).bundle (a g) :=
      BundleAllocation.mem_ofAssignment.mpr rfl
    have hr := valuation.bundleVal_sdiff_singleton_add (i := i) hg
    have h := hefx i (a g) g hg
    simp only [AdditiveValuation.toMonotoneValuation_val,
      AdditiveValuation.bundleVal_ofAssignment] at hr h
    unfold utility
    omega
  have hc := verified_all (finFunctionFinEquiv a)
  change verified (finFunctionFinEquiv a).val at hc
  unfold verified at hc
  have hid : allocation (finFunctionFinEquiv a).val = a :=
    finFunctionFinEquiv.symm_apply_apply a
  rw [hid] at hc
  obtain ⟨b, _, hb⟩ := List.any_eq_true.mp (hc hfair)
  obtain ⟨hweak, i, hstrict⟩ := of_decide_eq_true hb
  exact hoptimal ⟨BundleAllocation.ofAssignment b, BundleAllocation.isComplete_ofAssignment b,
    by simpa only [AdditiveValuation.toMonotoneValuation_val,
      AdditiveValuation.bundleVal_ofAssignment, utility] using hweak,
    i, by simpa only [AdditiveValuation.toMonotoneValuation_val,
      AdditiveValuation.bundleVal_ofAssignment, utility] using hstrict⟩

end Cslib.GameTheory.FairDivision.Indivisible.PositiveCounterexample
