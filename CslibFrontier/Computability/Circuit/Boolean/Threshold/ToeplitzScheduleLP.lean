/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primal-dual optimality and Tauberian root dichotomy for `k`-step Toeplitz schedule LPs

This module solves the family of `k`-step lower-triangular Toeplitz block-schedule linear programs
arising in all-depth threshold circuit wire bounds ([ImpagliazzoPaturiSaks1997], [ChenTell2019]),
determines their exact asymptotic decay rate via the unique characteristic root `r > 1`,
establishes a Tauberian root dichotomy for Abel-summation weight profiles, and specializes the
theory to the Fibonacci schedule of [ImpagliazzoPaturiSaks1997] matching the parity circuit
exponent `1 / (F_{d+1} - 1)` in
`CslibFrontier/Computability/Circuit/Boolean/Threshold/Parity.lean`.

## Overview

Given `k ≥ 1`, a positive scale `s > 0`, and nonnegative step weights `α : Fin k → ℝ` with
`∑ j, α j > 1`, define the renewal sequence `u_0 = 1`, `u_m = ∑_{j < min(k, m)} α_j u_{m - 1 - j}`,
its partial sums `S_m = ∑_{i ≤ m} u_i`, and for `m ≥ 1` (representing `d - 1` constraints at depth
`d = m + 1 ≥ 2`) the Toeplitz operator
`L_ℓ(A) = s * (A_ℓ - ∑_{j : j + 1 ≤ ℓ} α_j A_{ℓ - (j + 1)})`.

1. **Exact primal-dual value (`isLeast_minFeasible`, `isGreatest_maxFeasible`):**
   Both the minimization LP (`L_ℓ(A) ≤ ε`, `A_{m-1} = 1`) and the monotone maximization LP
   (`ε ≤ L_ℓ(A)`, `0 ≤ A_0 ≤ ... ≤ A_{m-1} ≤ 1`) attain the same optimum `ε^*(m) = s / S_{m-1}`
   at the primal schedule `A_ℓ^* = S_ℓ / S_{m-1}`, certified by the nonnegative dual multipliers
   `y_ℓ = u_{m-1-ℓ} / S_{m-1}` summing to `1` with `∑ y_ℓ L_ℓ(A) = ε^*(m) A_{m-1}`.
2. **Characteristic root & asymptotic rate (`existsUnique_charRoot`, `tendsto_inv_optVal_rpow`):**
   The characteristic equation `∑_{j=0}^{k-1} α_j / r^{j+1} = 1` has a unique root `r > 1`.
   The partial sums obey `r^{m+1} / r^k ≤ S_m < r^{m+1} / (r - 1)` for every `m`, whence
   `(ε^*(m + 1)⁻¹)^{1 / (m + 1)} → r` as `m → ∞`.
3. **Abel-summation weights & Tauberian dichotomy (`tendsto_abelCharRoot_one_iff`):**
   For any non-increasing sequence `c : ℕ → ℝ≥0` with `c 0 > 1` converging to `c_∞`, the
   `k`-truncated Abel weights produce a non-increasing sequence of roots
   `r_k ∈ (1, c 0 / (c 0 - 1)]`
   of `(r - 1) ∑_{j=0}^{k-1} c_j / r^{j+1} = 1`, satisfying `r_k → 1 ↔ c_∞ ≥ 1`, with explicit
   lower bound `r_k > 1 + (1 - c_∞) / (2 J c 0)` when `c_∞ < 1`, and the geometric specialization
   `c_j = 3 / 2^{j+1}` giving `r_1 = 3` and `r_k ∈ (2 + 2 / 4^k, 2 + 3 / 4^k)` for `k ≥ 2`.
4. **IPS97 Fibonacci specialization (`ips97_isLeast_minFeasible`, `ips97_tendsto_goldenRatio`):**
   Setting `k = 2`, `s = 1`, `α = (1, 1)` recovers `u_m = F_{m+1}`, `S_m = F_{m+3} - 1`, exact LP
   value `ε_IPS(d) = 1 / (F_{d+1} - 1)`, characteristic root `Real.goldenRatio`, and
   `((F_{m+3} - 1) : ℝ)^{1 / (m + 1)} → Real.goldenRatio`.

## Main definitions

* `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.renewalSeq`: the `k`-step renewal sequence `u_m`.
* `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.renewalPartialSum`: partial sums
  `S_m = ∑_{i ≤ m} u_i`.
* `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.toeplitzOp`: the Toeplitz schedule linear operator.
* `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.optSchedule`,
  `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.dualMultiplier`,
  `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.optVal`: exact primal/dual certificates and LP value.
* `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.minFeasible`,
  `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.maxFeasible`: primal/dual Toeplitz LP feasible sets.
* `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.charFun`: characteristic function
  `∑_j α_j / r^{j+1}`.
* `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.abelAlpha`,
  `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.abelCharFn`,
  `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.abelCharRoot`: Abel-summation weights, characteristic
  function, and unique root `r_k > 1`.
* `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.ipsAlpha`: the IPS97 weight vector `(1, 1)`.
* `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.geomWeight`: the geometric profile `3 / 2^{j+1}`.

## Main results

* `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.dual_telescoping`: exact dual-multiplier telescoping
  identity `∑ y_ℓ L_ℓ(A) = ε^*(m) A_{m-1}`.
* `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.isLeast_minFeasible`,
  `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.isGreatest_maxFeasible`: exact primal-dual LP value.
* `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.existsUnique_charRoot`: existence and uniqueness of
  the characteristic root `r > 1`.
* `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.pow_div_le_renewalPartialSum`,
  `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.renewalPartialSum_lt_pow_div`: sharp finite-`m`
  exponential sandwich `r^{m+1} / r^k ≤ S_m < r^{m+1} / (r - 1)`.
* `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.tendsto_inv_optVal_rpow`: asymptotic growth rate
  `(ε^*(m+1)⁻¹)^{1 / (m+1)} → r`.
* `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.toeplitzOp_abelAlpha`: exact Abel summation form of
  `toeplitzOp`.
* `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.abelCharRoot_gt_of_eventually_le`,
  `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.tendsto_abelCharRoot_one_iff`: quantitative lower
  bound and Tauberian root dichotomy `r_k → 1 ↔ c_∞ ≥ 1`.
* `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.abelCharRoot_geom_one`,
  `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.abelCharRoot_geom_bounds`: sharp geometric root
  enclosure `r_1 = 3` and `r_k ∈ (2 + 2 / 4^k, 2 + 3 / 4^k)` for `k ≥ 2`.
* `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.optVal_ipsAlpha`,
  `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.ips97_isLeast_minFeasible`,
  `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.ips97_isGreatest_maxFeasible`,
  `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.ips97_tendsto_goldenRatio`: exact Fibonacci
  primal-dual optimality and golden-ratio asymptotics for the IPS97 schedule LP.

## References

* [R. Impagliazzo, R. Paturi, M. E. Saks, *Size--Depth Tradeoffs for Threshold
  Circuits*][ImpagliazzoPaturiSaks1997]
* [L. Chen, R. Tell, *Bootstrapping Results for Threshold Circuits "Just Beyond" Known Lower
  Bounds*][ChenTell2019]
-/

public section

namespace Cslib.Circuits.Boolean.Threshold.ToeplitzLP

open Finset Filter Topology

/-! ### 1. Renewal sequence, partial sums, and Toeplitz operator -/

/-- The `k`-step renewal sequence `u_0 = 1`, `u_{m+1} = ∑_{j : j ≤ m} α_j u_{m - j}` for step
weights `α : Fin k → ℝ` (where `α j` is the weight at lag `j + 1`). -/
@[expose] noncomputable def renewalSeq {k : ℕ} (α : Fin k → ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => ∑ j : Fin k, if j.val ≤ m then α j * renewalSeq α (m - j.val) else 0
termination_by m => m
decreasing_by omega

@[simp]
theorem renewalSeq_zero {k : ℕ} (α : Fin k → ℝ) : renewalSeq α 0 = 1 := by
  simp only [renewalSeq]

theorem renewalSeq_succ {k : ℕ} (α : Fin k → ℝ) (m : ℕ) :
    renewalSeq α (m + 1) =
      ∑ j : Fin k, if j.val ≤ m then α j * renewalSeq α (m - j.val) else 0 := by
  rw [renewalSeq]

/-- Partial sums `S_m = ∑_{i=0}^m u_i` of the `k`-step renewal sequence. -/
@[expose] noncomputable def renewalPartialSum {k : ℕ} (α : Fin k → ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ range (m + 1), renewalSeq α i

@[simp]
theorem renewalPartialSum_zero {k : ℕ} (α : Fin k → ℝ) : renewalPartialSum α 0 = 1 := by
  simp only [renewalPartialSum, zero_add, range_one, sum_singleton, renewalSeq_zero]

theorem renewalPartialSum_succ {k : ℕ} (α : Fin k → ℝ) (m : ℕ) :
    renewalPartialSum α (m + 1) = renewalPartialSum α m + renewalSeq α (m + 1) := by
  simp only [renewalPartialSum, sum_range_succ]

theorem renewalSeq_nonneg {k : ℕ} {α : Fin k → ℝ} (hα : ∀ j, 0 ≤ α j) :
    ∀ m, 0 ≤ renewalSeq α m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp only [renewalSeq_zero, zero_le_one]
    | succ m =>
      rw [renewalSeq_succ]
      refine sum_nonneg fun j _ => ?_
      split_ifs with h
      · exact mul_nonneg (hα j) (ih (m - j.val) (by omega))
      · exact le_rfl

theorem one_le_renewalPartialSum {k : ℕ} {α : Fin k → ℝ} (hα : ∀ j, 0 ≤ α j) (m : ℕ) :
    1 ≤ renewalPartialSum α m := by
  induction m with
  | zero => simp only [renewalPartialSum_zero, le_rfl]
  | succ m ih =>
    rw [renewalPartialSum_succ]
    linarith [renewalSeq_nonneg hα (m + 1)]

theorem renewalPartialSum_pos {k : ℕ} {α : Fin k → ℝ} (hα : ∀ j, 0 ≤ α j) (m : ℕ) :
    0 < renewalPartialSum α m :=
  lt_of_lt_of_le zero_lt_one (one_le_renewalPartialSum hα m)

theorem renewalPartialSum_mono {k : ℕ} {α : Fin k → ℝ} (hα : ∀ j, 0 ≤ α j) :
    Monotone (renewalPartialSum α) := by
  refine monotone_nat_of_le_succ fun m => ?_
  rw [renewalPartialSum_succ]
  linarith [renewalSeq_nonneg hα (m + 1)]

/-- Exact recurrence for the partial sums: `S_m = 1 + ∑_{j : j + 1 ≤ m} α_j S_{m - (j + 1)}`. -/
theorem renewalPartialSum_recurrence {k : ℕ} (α : Fin k → ℝ) (m : ℕ) :
    renewalPartialSum α m =
      1 + ∑ j : Fin k,
        if j.val + 1 ≤ m then α j * renewalPartialSum α (m - (j.val + 1)) else 0 := by
  induction m with
  | zero =>
    have h0 : ∀ j : Fin k, ¬ (j.val + 1 ≤ 0) := fun j => by omega
    simp only [renewalPartialSum_zero, h0, ↓reduceIte, sum_const_zero, add_zero]
  | succ m ih =>
    rw [renewalPartialSum_succ, ih, renewalSeq_succ, add_assoc, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    by_cases h1 : j.val + 1 ≤ m
    · have h2 : j.val ≤ m := by omega
      have h3 : j.val + 1 ≤ m + 1 := by omega
      have hsub : m + 1 - (j.val + 1) = (m - (j.val + 1)) + 1 := by omega
      have hsub' : m - j.val = (m - (j.val + 1)) + 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte, hsub, hsub', renewalPartialSum_succ, mul_add]
    · by_cases h2 : j.val ≤ m
      · have h3 : j.val + 1 ≤ m + 1 := by omega
        have hzero : m + 1 - (j.val + 1) = 0 := by omega
        have hzero' : m - j.val = 0 := by omega
        simp only [h1, h2, h3, ↓reduceIte, zero_add, hzero, hzero',
          renewalSeq_zero, renewalPartialSum_zero]
      · have h3 : ¬ (j.val + 1 ≤ m + 1) := by omega
        simp only [h1, h2, h3, ↓reduceIte, add_zero]

/-- The `ℓ`-th Toeplitz schedule linear form
`L_ℓ(A) = s * (A_ℓ - ∑_{j : j + 1 ≤ ℓ} α_j A_{ℓ - (j + 1)})`. -/
@[expose] noncomputable def toeplitzOp {k m : ℕ} (s : ℝ) (α : Fin k → ℝ) (A : Fin m → ℝ)
    (ℓ : Fin m) : ℝ :=
  s * (A ℓ -
    ∑ j : Fin k, if h : j.val + 1 ≤ ℓ.val then α j * A ⟨ℓ.val - (j.val + 1), by omega⟩ else 0)

/-! ### 2. Exact primal-dual LP optimality -/

/-- Optimal primal schedule `A_ℓ^* = S_ℓ / S_{m - 1}` for `m ≥ 1`. -/
@[expose] noncomputable def optSchedule {k : ℕ} (α : Fin k → ℝ) (m : ℕ) (ℓ : Fin m) : ℝ :=
  renewalPartialSum α ℓ.val / renewalPartialSum α (m - 1)

/-- Optimal dual multipliers `y_ℓ = u_{m - 1 - ℓ} / S_{m - 1}` for `m ≥ 1`. -/
@[expose] noncomputable def dualMultiplier {k : ℕ} (α : Fin k → ℝ) (m : ℕ) (ℓ : Fin m) : ℝ :=
  renewalSeq α (m - 1 - ℓ.val) / renewalPartialSum α (m - 1)

/-- Exact primal-dual optimal value `ε^*(m) = s / S_{m - 1}`. -/
@[expose] noncomputable def optVal {k : ℕ} (s : ℝ) (α : Fin k → ℝ) (m : ℕ) : ℝ :=
  s / renewalPartialSum α (m - 1)

/-- Feasible objective values for the minimization Toeplitz LP `P_min`. -/
@[expose] def minFeasible {k : ℕ} (s : ℝ) (α : Fin k → ℝ) (m : ℕ) (hm : 0 < m) : Set ℝ :=
  {ε : ℝ | ∃ A : Fin m → ℝ, (∀ ℓ, toeplitzOp s α A ℓ ≤ ε) ∧ A ⟨m - 1, by omega⟩ = 1}

/-- Feasible objective values for the monotone maximization Toeplitz LP `P_max`. -/
@[expose] def maxFeasible {k : ℕ} (s : ℝ) (α : Fin k → ℝ) (m : ℕ) (hm : 0 < m) : Set ℝ :=
  {ε : ℝ | ∃ A : Fin m → ℝ, (∀ ℓ, ε ≤ toeplitzOp s α A ℓ) ∧
    (∀ ℓ, 0 ≤ A ℓ) ∧ Monotone A ∧ A ⟨m - 1, by omega⟩ ≤ 1}

theorem optSchedule_pos {k : ℕ} {α : Fin k → ℝ} (hα : ∀ j, 0 ≤ α j) (m : ℕ) (ℓ : Fin m) :
    0 < optSchedule α m ℓ :=
  div_pos (renewalPartialSum_pos hα ℓ.val) (renewalPartialSum_pos hα (m - 1))

theorem optSchedule_mono {k : ℕ} {α : Fin k → ℝ} (hα : ∀ j, 0 ≤ α j) (m : ℕ) :
    Monotone (optSchedule α m) := fun _ _ hij =>
  div_le_div_of_nonneg_right (renewalPartialSum_mono hα hij) (renewalPartialSum_pos hα (m - 1)).le

theorem optSchedule_last {k : ℕ} {α : Fin k → ℝ} (hα : ∀ j, 0 ≤ α j) {m : ℕ} (hm : 0 < m) :
    optSchedule α m ⟨m - 1, by omega⟩ = 1 :=
  div_self (renewalPartialSum_pos hα (m - 1)).ne'

theorem toeplitzOp_optSchedule {k : ℕ} (α : Fin k → ℝ) (s : ℝ) (m : ℕ) (ℓ : Fin m) :
    toeplitzOp s α (optSchedule α m) ℓ = optVal s α m := by
  simp only [toeplitzOp, optSchedule, optVal]
  have hsum :
      (∑ j : Fin k,
        if h : j.val + 1 ≤ ℓ.val then
          α j * (renewalPartialSum α (ℓ.val - (j.val + 1)) / renewalPartialSum α (m - 1))
        else 0) =
      (∑ j : Fin k,
        if j.val + 1 ≤ ℓ.val then α j * renewalPartialSum α (ℓ.val - (j.val + 1)) else 0) /
        renewalPartialSum α (m - 1) := by
    rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hsum, ← sub_div]
  have hrec := renewalPartialSum_recurrence α ℓ.val
  have hdiff :
      renewalPartialSum α ℓ.val -
        (∑ j : Fin k,
          if j.val + 1 ≤ ℓ.val then α j * renewalPartialSum α (ℓ.val - (j.val + 1)) else 0) = 1 :=
    by linarith
  rw [hdiff]
  ring

theorem dualMultiplier_nonneg {k : ℕ} {α : Fin k → ℝ} (hα : ∀ j, 0 ≤ α j) (m : ℕ) (ℓ : Fin m) :
    0 ≤ dualMultiplier α m ℓ :=
  div_nonneg (renewalSeq_nonneg hα _) (renewalPartialSum_pos hα (m - 1)).le

theorem sum_dualMultiplier {k : ℕ} {α : Fin k → ℝ} (hα : ∀ j, 0 ≤ α j) {m : ℕ} (hm : 0 < m) :
    ∑ ℓ : Fin m, dualMultiplier α m ℓ = 1 := by
  simp only [dualMultiplier, ← sum_div]
  have hrev :
      ∑ ℓ : Fin m, renewalSeq α (m - 1 - ℓ.val) = renewalPartialSum α (m - 1) := by
    rw [renewalPartialSum, show m - 1 + 1 = m by omega, ← Fin.sum_univ_eq_sum_range]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun ℓ => ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]
    congr 1
    omega
  rw [hrev, div_self (renewalPartialSum_pos hα (m - 1)).ne']

private theorem shift_sum_fin {m : ℕ} (d : ℕ) (f : Fin m → ℝ) (g : ℕ → ℝ) :
    (∑ ℓ : Fin m,
        if h : d ≤ ℓ.val then g (m - 1 - ℓ.val) * f ⟨ℓ.val - d, by omega⟩ else 0) =
      ∑ t : Fin m,
        if t.val + d < m then g (m - 1 - (t.val + d)) * f t else 0 := by
  by_cases hdm : d ≤ m
  · let F : ℕ → ℝ := fun x => if h : x < m then f ⟨x, h⟩ else 0
    have hlhs :
        (∑ ℓ : Fin m,
          if h : d ≤ ℓ.val then g (m - 1 - ℓ.val) * f ⟨ℓ.val - d, by omega⟩ else 0) =
        ∑ ℓ ∈ Ico d m, g (m - 1 - ℓ) * F (ℓ - d) := by
      have hconv :
          (∑ ℓ : Fin m,
            if h : d ≤ ℓ.val then g (m - 1 - ℓ.val) * f ⟨ℓ.val - d, by omega⟩ else 0) =
          ∑ x ∈ range m, if h : x < m then
            if h2 : d ≤ x then g (m - 1 - x) * f ⟨x - d, by omega⟩ else 0 else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine sum_congr rfl fun ℓ _ => by simp only [ℓ.isLt, ↓reduceDIte]
      rw [hconv, ← sum_range_add_sum_Ico _ hdm]
      have h0 : ∑ x ∈ range d, (if h : x < m then
          if h2 : d ≤ x then g (m - 1 - x) * f ⟨x - d, by omega⟩ else 0 else 0) = 0 := by
        refine sum_eq_zero fun x hx => ?_
        rw [mem_range] at hx
        split_ifs <;> [omega; rfl; rfl]
      rw [h0, zero_add]
      refine sum_congr rfl fun x hx => ?_
      rw [mem_Ico] at hx
      have h1 : x < m := hx.2
      have h2 : d ≤ x := hx.1
      have h3 : x - d < m := by omega
      simp only [F, h1, h2, h3, ↓reduceDIte]
    have hrhs :
        (∑ t : Fin m,
          if t.val + d < m then g (m - 1 - (t.val + d)) * f t else 0) =
        ∑ t ∈ range (m - d), g (m - 1 - (t + d)) * F t := by
      have hconv :
          (∑ t : Fin m,
            if t.val + d < m then g (m - 1 - (t.val + d)) * f t else 0) =
          ∑ x ∈ range m, if h : x < m then
            if x + d < m then g (m - 1 - (x + d)) * f ⟨x, h⟩ else 0 else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine sum_congr rfl fun t _ => by simp only [t.isLt, ↓reduceDIte, Fin.eta]
      rw [hconv, ← sum_range_add_sum_Ico _ (Nat.sub_le m d)]
      have h0 : ∑ x ∈ Ico (m - d) m, (if h : x < m then
          if x + d < m then g (m - 1 - (x + d)) * f ⟨x, h⟩ else 0 else 0) = 0 := by
        refine sum_eq_zero fun x hx => ?_
        rw [mem_Ico] at hx
        split_ifs <;> [omega; rfl; rfl]
      rw [h0, add_zero]
      refine sum_congr rfl fun x hx => ?_
      rw [mem_range] at hx
      have h1 : x < m := by omega
      have h2 : x + d < m := by omega
      simp only [F, h1, h2, ↓reduceDIte, ↓reduceIte]
    rw [hlhs, hrhs, sum_Ico_eq_sum_range]
    refine sum_congr rfl fun t _ => ?_
    rw [Nat.add_sub_cancel_left, add_comm d t]
  · have h1 : ∀ ℓ : Fin m, ¬ (d ≤ ℓ.val) := fun ℓ => by omega
    have h2 : ∀ t : Fin m, ¬ (t.val + d < m) := fun t => by omega
    simp only [h1, h2, ↓reduceDIte, ↓reduceIte]

private theorem raw_dual_telescoping {k m : ℕ} (hm : 0 < m) (α : Fin k → ℝ) (A : Fin m → ℝ) :
    ∑ ℓ : Fin m, renewalSeq α (m - 1 - ℓ.val) *
        (A ℓ - ∑ j : Fin k,
          if h : j.val + 1 ≤ ℓ.val then α j * A ⟨ℓ.val - (j.val + 1), by omega⟩ else 0) =
      A ⟨m - 1, by omega⟩ := by
  have hexp :
      (∑ ℓ : Fin m, renewalSeq α (m - 1 - ℓ.val) *
        (A ℓ - ∑ j : Fin k,
          if h : j.val + 1 ≤ ℓ.val then α j * A ⟨ℓ.val - (j.val + 1), by omega⟩ else 0)) =
      (∑ ℓ : Fin m, renewalSeq α (m - 1 - ℓ.val) * A ℓ) -
        ∑ j : Fin k, α j * ∑ ℓ : Fin m,
          if h : j.val + 1 ≤ ℓ.val then
            renewalSeq α (m - 1 - ℓ.val) * A ⟨ℓ.val - (j.val + 1), by omega⟩
          else 0 := by
    simp_rw [mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    refine sum_congr rfl fun ℓ _ => ?_
    split_ifs <;> ring
  have hshift :
      (∑ j : Fin k, α j * ∑ ℓ : Fin m,
        if h : j.val + 1 ≤ ℓ.val then
          renewalSeq α (m - 1 - ℓ.val) * A ⟨ℓ.val - (j.val + 1), by omega⟩
        else 0) =
      ∑ t : Fin m, (∑ j : Fin k,
        if t.val + (j.val + 1) < m then
          α j * renewalSeq α (m - 1 - (t.val + (j.val + 1)))
        else 0) * A t := by
    simp_rw [shift_sum_fin]
    calc
      (∑ j : Fin k, α j * ∑ t : Fin m,
          if t.val + (j.val + 1) < m then
            renewalSeq α (m - 1 - (t.val + (j.val + 1))) * A t
          else 0)
        = ∑ j : Fin k, ∑ t : Fin m,
          (if t.val + (j.val + 1) < m then
            α j * renewalSeq α (m - 1 - (t.val + (j.val + 1)))
          else 0) * A t := by
            refine sum_congr rfl fun j _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun t _ => ?_
            split_ifs <;> ring
      _ = _ := by rw [sum_comm]; simp_rw [sum_mul]
  rw [hexp, hshift, ← sum_sub_distrib, sum_eq_single (⟨m - 1, by omega⟩ : Fin m)]
  · have hzero : m - 1 - (m - 1) = 0 := by omega
    have hfalse : ∀ j : Fin k, ¬ (m - 1 + (j.val + 1) < m) := fun j => by omega
    simp only [hzero, renewalSeq_zero, one_mul, hfalse, ↓reduceIte, sum_const_zero, zero_mul,
      sub_zero]
  · intro t _ ht
    have hlt : t.val < m - 1 := by
      have : t.val ≠ m - 1 := fun h => ht (Fin.ext h)
      omega
    have heq : m - 1 - t.val = (m - 2 - t.val) + 1 := by omega
    rw [← sub_mul, heq, renewalSeq_succ]
    have hmatch :
        (∑ j : Fin k, if j.val ≤ m - 2 - t.val then
          α j * renewalSeq α (m - 2 - t.val - j.val) else 0) =
        ∑ j : Fin k, if t.val + (j.val + 1) < m then
          α j * renewalSeq α (m - 1 - (t.val + (j.val + 1))) else 0 := by
      refine sum_congr rfl fun j _ => ?_
      have hiff : j.val ≤ m - 2 - t.val ↔ t.val + (j.val + 1) < m := by omega
      by_cases hj : j.val ≤ m - 2 - t.val
      · simp only [hj, hiff.mp hj, ↓reduceIte]
        congr 2; omega
      · simp only [hj, mt hiff.mpr hj, ↓reduceIte]
    rw [hmatch, sub_self, zero_mul]
  · intro h; exact absurd (mem_univ _) h

/-- Exact dual-multiplier telescoping identity:
`∑ ℓ, dualMultiplier α m ℓ * toeplitzOp s α A ℓ = optVal s α m * A_{m-1}` for every `A`. -/
theorem dual_telescoping {k m : ℕ} (hm : 0 < m) (s : ℝ) (α : Fin k → ℝ) (A : Fin m → ℝ) :
    ∑ ℓ : Fin m, dualMultiplier α m ℓ * toeplitzOp s α A ℓ =
      optVal s α m * A ⟨m - 1, by omega⟩ := by
  simp only [dualMultiplier, toeplitzOp, optVal]
  have hfactor :
      (∑ ℓ : Fin m,
        renewalSeq α (m - 1 - ℓ.val) / renewalPartialSum α (m - 1) *
          (s * (A ℓ - ∑ j : Fin k,
            if h : j.val + 1 ≤ ℓ.val then α j * A ⟨ℓ.val - (j.val + 1), by omega⟩ else 0))) =
      s / renewalPartialSum α (m - 1) *
        ∑ ℓ : Fin m, renewalSeq α (m - 1 - ℓ.val) *
          (A ℓ - ∑ j : Fin k,
            if h : j.val + 1 ≤ ℓ.val then α j * A ⟨ℓ.val - (j.val + 1), by omega⟩ else 0) := by
    rw [mul_sum]
    refine sum_congr rfl fun ℓ _ => by ring
  rw [hfactor, raw_dual_telescoping hm α A]

/-- Exact primal-dual optimality for the minimization Toeplitz LP `P_min`. -/
theorem isLeast_minFeasible {k m : ℕ} (hm : 0 < m) {s : ℝ} {α : Fin k → ℝ}
    (hα : ∀ j, 0 ≤ α j) :
    IsLeast (minFeasible s α m hm) (optVal s α m) := by
  refine ⟨⟨optSchedule α m, fun ℓ => (toeplitzOp_optSchedule α s m ℓ).le,
    optSchedule_last hα hm⟩, ?_⟩
  rintro ε ⟨A, hle, hlast⟩
  have hsum :
      ∑ ℓ : Fin m, dualMultiplier α m ℓ * toeplitzOp s α A ℓ ≤
        ∑ ℓ : Fin m, dualMultiplier α m ℓ * ε :=
    sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (hle ℓ) (dualMultiplier_nonneg hα m ℓ)
  rw [dual_telescoping hm s α A, hlast, mul_one, ← sum_mul, sum_dualMultiplier hα hm,
    one_mul] at hsum
  exact hsum

/-- Exact primal-dual optimality for the monotone maximization Toeplitz LP `P_max`. -/
theorem isGreatest_maxFeasible {k m : ℕ} (hm : 0 < m) {s : ℝ} (hs : 0 < s) {α : Fin k → ℝ}
    (hα : ∀ j, 0 ≤ α j) :
    IsGreatest (maxFeasible s α m hm) (optVal s α m) := by
  refine ⟨⟨optSchedule α m, fun ℓ => (toeplitzOp_optSchedule α s m ℓ).ge,
    fun ℓ => (optSchedule_pos hα m ℓ).le, optSchedule_mono hα m,
    (optSchedule_last hα hm).le⟩, ?_⟩
  rintro ε ⟨A, hge, _, _, hlast⟩
  have hsum :
      ∑ ℓ : Fin m, dualMultiplier α m ℓ * ε ≤
        ∑ ℓ : Fin m, dualMultiplier α m ℓ * toeplitzOp s α A ℓ :=
    sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (hge ℓ) (dualMultiplier_nonneg hα m ℓ)
  rw [← sum_mul, sum_dualMultiplier hα hm, one_mul, dual_telescoping hm s α A] at hsum
  have hopt_pos : 0 < optVal s α m := div_pos hs (renewalPartialSum_pos hα (m - 1))
  exact hsum.trans (mul_le_of_le_one_right hopt_pos.le hlast)

/-! ### 3. Characteristic root, exponential sandwich, and asymptotic rate -/

/-- Characteristic function `g(r) = ∑_{j=0}^{k-1} α_j / r^{j+1}` for `r > 0`. -/
@[expose] noncomputable def charFun {k : ℕ} (α : Fin k → ℝ) (r : ℝ) : ℝ :=
  ∑ j : Fin k, α j / r ^ (j.val + 1)

theorem charFun_one {k : ℕ} (α : Fin k → ℝ) : charFun α 1 = ∑ j : Fin k, α j := by
  simp only [charFun, one_pow, div_one]

theorem charFun_strictAntiOn {k : ℕ} {α : Fin k → ℝ} (hα : ∀ j, 0 ≤ α j)
    (hsum : 0 < ∑ j : Fin k, α j) :
    StrictAntiOn (charFun α) (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hpos_ex : ∃ j₀ : Fin k, 0 < α j₀ := by
    by_contra h
    push Not at h
    have hle : ∑ j : Fin k, α j ≤ 0 := sum_nonpos fun j _ => h j
    linarith
  obtain ⟨j₀, hj₀⟩ := hpos_ex
  refine sum_lt_sum (fun j _ => ?_) ⟨j₀, mem_univ j₀, ?_⟩
  · exact div_le_div_of_nonneg_left (hα j) (pow_pos hr₁ _)
      (pow_le_pow_left₀ (le_of_lt hr₁) (le_of_lt hlt) _)
  · exact div_lt_div_of_pos_left hj₀ (pow_pos hr₁ _)
      (pow_lt_pow_left₀ hlt (le_of_lt hr₁) (Nat.succ_ne_zero _))

theorem charFun_continuousOn {k : ℕ} (α : Fin k → ℝ) :
    ContinuousOn (charFun α) (Set.Ioi 0) := by
  unfold charFun
  refine Finset.induction_on univ ?_ ?_
  · simp only [sum_empty]; exact continuousOn_const
  · intro a s ha hs
    simp only [sum_insert ha]
    exact (continuousOn_const.div (continuousOn_pow (a.val + 1)) fun r hr =>
      pow_ne_zero _ (ne_of_gt hr)).add hs

/-- Existence and uniqueness of the characteristic root `r > 1` solving `charFun α r = 1`. -/
theorem existsUnique_charRoot {k : ℕ} {α : Fin k → ℝ} (hα : ∀ j, 0 ≤ α j)
    (hsum : 1 < ∑ j : Fin k, α j) :
    ∃! r : ℝ, 1 < r ∧ charFun α r = 1 := by
  set R : ℝ := ∑ j : Fin k, α j + 1
  have hR1 : 1 < R := by linarith
  have hRpos : 0 < R := by linarith
  have hsub : Set.Icc (1 : ℝ) R ⊆ Set.Ioi 0 := fun x hx => lt_of_lt_of_le zero_lt_one hx.1
  have hcont : ContinuousOn (charFun α) (Set.Icc 1 R) := (charFun_continuousOn α).mono hsub
  have hR_le : charFun α R ≤ (∑ j : Fin k, α j) / R := by
    rw [charFun, sum_div]
    refine sum_le_sum fun j _ => ?_
    exact div_le_div_of_nonneg_left (hα j) hRpos (le_self_pow₀ hR1.le (Nat.succ_ne_zero _))
  have hR_lt : charFun α R < 1 :=
    lt_of_le_of_lt hR_le ((div_lt_one hRpos).mpr (by dsimp only [R]; linarith))
  have h1_mem : (1 : ℝ) ∈ Set.Icc (charFun α R) (charFun α 1) := by
    rw [charFun_one]
    exact ⟨hR_lt.le, hsum.le⟩
  obtain ⟨r, hrIcc, hr_eq⟩ := intermediate_value_Icc' hR1.le hcont h1_mem
  have hr1 : 1 < r := by
    rcases eq_or_lt_of_le hrIcc.1 with rfl | hlt
    · rw [charFun_one] at hr_eq; linarith
    · exact hlt
  refine ⟨r, ⟨hr1, hr_eq⟩, ?_⟩
  rintro r' ⟨hr'1, hr'_eq⟩
  have hanti := charFun_strictAntiOn hα (by linarith)
  exact hanti.injOn (lt_trans zero_lt_one hr'1) (lt_trans zero_lt_one hr1) (hr'_eq.trans hr_eq.symm)

theorem renewalSeq_le_pow {k : ℕ} {α : Fin k → ℝ} (hα : ∀ j, 0 ≤ α j)
    {r : ℝ} (hr : 1 < r) (hroot : charFun α r = 1) :
    ∀ m, renewalSeq α m ≤ r ^ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp only [renewalSeq_zero, pow_zero, le_rfl]
    | succ m =>
      rw [renewalSeq_succ]
      have hr0 : 0 < r := by linarith
      calc
        ∑ j : Fin k, (if j.val ≤ m then α j * renewalSeq α (m - j.val) else 0)
          ≤ ∑ j : Fin k, α j * (r ^ (m + 1) / r ^ (j.val + 1)) := by
            refine sum_le_sum fun j _ => ?_
            split_ifs with h
            · have hpow : r ^ (m - j.val) = r ^ (m + 1) / r ^ (j.val + 1) := by
                rw [eq_div_iff (pow_ne_zero _ hr0.ne'), ← pow_add]
                congr 1; omega
              rw [← hpow]
              exact mul_le_mul_of_nonneg_left (ih (m - j.val) (by omega)) (hα j)
            · exact mul_nonneg (hα j) (by positivity)
        _ = r ^ (m + 1) * charFun α r := by
            rw [charFun, mul_sum]
            refine sum_congr rfl fun j _ => by ring
        _ = r ^ (m + 1) := by rw [hroot, mul_one]

/-- Sharp upper bound on renewal partial sums: `S_m < r^{m + 1} / (r - 1)`. -/
theorem renewalPartialSum_lt_pow_div {k : ℕ} {α : Fin k → ℝ} (hα : ∀ j, 0 ≤ α j)
    {r : ℝ} (hr : 1 < r) (hroot : charFun α r = 1) (m : ℕ) :
    renewalPartialSum α m < r ^ (m + 1) / (r - 1) := by
  have hle : renewalPartialSum α m ≤ ∑ i ∈ range (m + 1), r ^ i :=
    sum_le_sum fun i _ => renewalSeq_le_pow hα hr hroot i
  rw [geom_sum_eq (ne_of_gt hr)] at hle
  have hlt : (r ^ (m + 1) - 1) / (r - 1) < r ^ (m + 1) / (r - 1) :=
    div_lt_div_of_pos_right (by linarith) (by linarith)
  exact lt_of_le_of_lt hle hlt

/-- Sharp lower bound on renewal partial sums: `r^{m + 1} / r^k ≤ S_m`. -/
theorem pow_div_le_renewalPartialSum {k : ℕ} {α : Fin k → ℝ} (hα : ∀ j, 0 ≤ α j)
    {r : ℝ} (hr : 1 < r) (hroot : charFun α r = 1) :
    ∀ m, r ^ (m + 1) / r ^ k ≤ renewalPartialSum α m := by
  intro m
  have hr0 : 0 < r := by linarith
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hmk : m + 1 ≤ k
    · have hle1 : r ^ (m + 1) / r ^ k ≤ 1 :=
        (div_le_one (pow_pos hr0 k)).mpr (pow_le_pow_right₀ hr.le hmk)
      exact hle1.trans (one_le_renewalPartialSum hα m)
    · rw [renewalPartialSum_recurrence]
      have hge :
          r ^ (m + 1) / r ^ k ≤
            ∑ j : Fin k, if j.val + 1 ≤ m then
              α j * renewalPartialSum α (m - (j.val + 1))
            else 0 := by
        calc
          r ^ (m + 1) / r ^ k = (r ^ (m + 1) / r ^ k) * charFun α r := by rw [hroot, mul_one]
          _ = ∑ j : Fin k, α j * (r ^ (m - (j.val + 1) + 1) / r ^ k) := by
              rw [charFun, mul_sum]
              refine sum_congr rfl fun j _ => ?_
              have hj : j.val + 1 ≤ m := by omega
              have hsplit : r ^ (m + 1) = r ^ (m - (j.val + 1) + 1) * r ^ (j.val + 1) := by
                rw [← pow_add]; congr 1; omega
              rw [hsplit]
              field_simp [pow_ne_zero _ hr0.ne']
          _ ≤ ∑ j : Fin k, if j.val + 1 ≤ m then
                α j * renewalPartialSum α (m - (j.val + 1))
              else 0 := by
              refine sum_le_sum fun j _ => ?_
              have hj : j.val + 1 ≤ m := by omega
              simp only [hj, ↓reduceIte]
              exact mul_le_mul_of_nonneg_left (ih (m - (j.val + 1)) (by omega)) (hα j)
      linarith

private theorem tendsto_const_rpow_inv_nat {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m : ℕ => c ^ ((m + 1 : ℝ)⁻¹)) atTop (nhds 1) := by
  have hinv : Tendsto (fun m : ℕ => ((m + 1 : ℝ)⁻¹)) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hcont : ContinuousAt (fun x : ℝ => c ^ x) 0 := Real.continuousAt_const_rpow hc.ne'
  simpa only [Function.comp_def, Real.rpow_zero] using hcont.tendsto.comp hinv

private theorem rpow_mul_pow_inv {c r : ℝ} (hc : 0 ≤ c) (hr : 0 < r) (m : ℕ) :
    (c * r ^ (m + 1)) ^ ((m + 1 : ℝ)⁻¹) = c ^ ((m + 1 : ℝ)⁻¹) * r := by
  rw [Real.mul_rpow hc (pow_nonneg hr.le _), ← Real.rpow_natCast r (m + 1),
    ← Real.rpow_mul hr.le, Nat.cast_add, Nat.cast_one,
    mul_inv_cancel₀ (by positivity : (m : ℝ) + 1 ≠ 0), Real.rpow_one]

/-- Exact asymptotic growth rate of the inverse optimal LP value:
`(optVal s α (m + 1)⁻¹)^{1 / (m + 1)} → r` as `m → ∞`, where `r > 1` is the characteristic root. -/
theorem tendsto_inv_optVal_rpow {k : ℕ} {s : ℝ} (hs : 0 < s) {α : Fin k → ℝ}
    (hα : ∀ j, 0 ≤ α j) {r : ℝ} (hr : 1 < r) (hroot : charFun α r = 1) :
    Tendsto (fun m : ℕ => (optVal s α (m + 1))⁻¹ ^ ((m + 1 : ℝ)⁻¹)) atTop (nhds r) := by
  have hr0 : 0 < r := by linarith
  have hc1 : 0 < (s * r ^ k)⁻¹ := by positivity
  have hc2 : 0 < (s * (r - 1))⁻¹ := by
    have : 0 < r - 1 := by linarith
    positivity
  have hlow : ∀ m : ℕ, (s * r ^ k)⁻¹ ^ ((m + 1 : ℝ)⁻¹) * r ≤
      (optVal s α (m + 1))⁻¹ ^ ((m + 1 : ℝ)⁻¹) := by
    intro m
    have hinv_eq : (optVal s α (m + 1))⁻¹ = renewalPartialSum α m / s := by
      simp only [optVal, Nat.add_sub_cancel, inv_div]
    have hle : (s * r ^ k)⁻¹ * r ^ (m + 1) ≤ (optVal s α (m + 1))⁻¹ := by
      rw [hinv_eq]
      have h1 := div_le_div_of_nonneg_right (pow_div_le_renewalPartialSum hα hr hroot m) hs.le
      have heq : r ^ (m + 1) / r ^ k / s = (s * r ^ k)⁻¹ * r ^ (m + 1) := by rw [mul_inv]; ring
      linarith
    rw [← rpow_mul_pow_inv hc1.le hr0 m]
    exact Real.rpow_le_rpow (by positivity) hle (by positivity)
  have hhigh : ∀ m : ℕ, (optVal s α (m + 1))⁻¹ ^ ((m + 1 : ℝ)⁻¹) ≤
      (s * (r - 1))⁻¹ ^ ((m + 1 : ℝ)⁻¹) * r := by
    intro m
    have hinv_eq : (optVal s α (m + 1))⁻¹ = renewalPartialSum α m / s := by
      simp only [optVal, Nat.add_sub_cancel, inv_div]
    have hle : (optVal s α (m + 1))⁻¹ ≤ (s * (r - 1))⁻¹ * r ^ (m + 1) := by
      rw [hinv_eq]
      have h1 := div_le_div_of_nonneg_right (renewalPartialSum_lt_pow_div hα hr hroot m).le hs.le
      have heq : r ^ (m + 1) / (r - 1) / s = (s * (r - 1))⁻¹ * r ^ (m + 1) := by rw [mul_inv]; ring
      linarith
    have hnn : 0 ≤ (optVal s α (m + 1))⁻¹ := by
      rw [hinv_eq]; exact div_nonneg (renewalPartialSum_pos hα m).le hs.le
    rw [← rpow_mul_pow_inv hc2.le hr0 m]
    exact Real.rpow_le_rpow hnn hle (by positivity)
  have htl : Tendsto (fun m : ℕ => (s * r ^ k)⁻¹ ^ ((m + 1 : ℝ)⁻¹) * r) atTop (nhds r) := by
    simpa only [one_mul] using (tendsto_const_rpow_inv_nat hc1).mul_const r
  have htu : Tendsto (fun m : ℕ => (s * (r - 1))⁻¹ ^ ((m + 1 : ℝ)⁻¹) * r) atTop (nhds r) := by
    simpa only [one_mul] using (tendsto_const_rpow_inv_nat hc2).mul_const r
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le htl htu hlow hhigh

/-! ### 4. Abel-summation specialization and Tauberian root dichotomy -/

/-- `k`-truncated Abel-summation Toeplitz weights associated with a non-increasing sequence
`c : ℕ → ℝ` (0-indexed: `c 0` corresponds to `c_1`). -/
@[expose] noncomputable def abelAlpha (c : ℕ → ℝ) (k : ℕ) (j : Fin k) : ℝ :=
  if j.val + 1 < k then (c j.val - c (j.val + 1)) / (c 0 - 1) else c j.val / (c 0 - 1)

/-- Abel-summation characteristic function `f_k(r) = (r - 1) * ∑_{j=0}^{k-1} c_j / r^{j+1}`. -/
@[expose] noncomputable def abelCharFn (c : ℕ → ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  (r - 1) * ∑ j : Fin k, c j.val / r ^ (j.val + 1)

theorem abelAlpha_nonneg {c : ℕ → ℝ} (hc_anti : Antitone c) (hc_nn : ∀ j, 0 ≤ c j)
    (hc0 : 1 < c 0) (k : ℕ) (j : Fin k) :
    0 ≤ abelAlpha c k j := by
  have hs : 0 < c 0 - 1 := by linarith
  simp only [abelAlpha]
  split_ifs with h
  · exact div_nonneg (sub_nonneg.mpr (hc_anti (Nat.le_succ j.val))) hs.le
  · exact div_nonneg (hc_nn j.val) hs.le

private theorem sum_abel_diff (c : ℕ → ℝ) (p : ℕ) :
    (∑ j : Fin (p + 1), if j.val + 1 < p + 1 then c j.val - c (j.val + 1) else c j.val) = c 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j + 1 < p + 1 then c j - c (j + 1) else c j)]
  induction p with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, lt_self_iff_false, ↓reduceIte]
  | succ p ih =>
    rw [sum_range_succ, sum_range_succ]
    have h1 : ∑ x ∈ range p, (if x + 1 < p + 1 + 1 then c x - c (x + 1) else c x) =
        ∑ x ∈ range p, (if x + 1 < p + 1 then c x - c (x + 1) else c x) := by
      refine sum_congr rfl fun x hx => ?_
      rw [mem_range] at hx
      simp only [show x + 1 < p + 1 + 1 by omega, show x + 1 < p + 1 by omega, ↓reduceIte]
    rw [sum_range_succ] at ih
    have hp1 : p + 1 < p + 1 + 1 := by omega
    have hp2 : ¬ (p + 1 < p + 1) := lt_irrefl _
    have hp3 : ¬ (p + 1 + 1 < p + 1 + 1) := lt_irrefl _
    simp only [hp1, hp2, hp3, ↓reduceIte] at ih ⊢
    linarith

theorem sum_abelAlpha {c : ℕ → ℝ} {k : ℕ} (hk : 0 < k) :
    ∑ j : Fin k, abelAlpha c k j = c 0 / (c 0 - 1) := by
  cases k with
  | zero => omega
  | succ p =>
    simp only [abelAlpha]
    have hdiv :
        (∑ j : Fin (p + 1),
          if j.val + 1 < p + 1 then (c j.val - c (j.val + 1)) / (c 0 - 1)
          else c j.val / (c 0 - 1)) =
        (∑ j : Fin (p + 1),
          if j.val + 1 < p + 1 then c j.val - c (j.val + 1) else c j.val) / (c 0 - 1) := by
      rw [sum_div]
      refine sum_congr rfl fun j _ => ?_
      split_ifs <;> rfl
    rw [hdiv, sum_abel_diff c p]

theorem one_lt_sum_abelAlpha {c : ℕ → ℝ} (hc0 : 1 < c 0) {k : ℕ} (hk : 0 < k) :
    1 < ∑ j : Fin k, abelAlpha c k j := by
  rw [sum_abelAlpha hk, one_lt_div (by linarith : 0 < c 0 - 1)]
  linarith

private theorem abel_telescoping (c B : ℕ → ℝ) (ℓ : ℕ) :
    ∀ p : ℕ, p ≤ ℓ →
      (∑ j ∈ range (p + 1), c j * (B (ℓ + 1 - j) - B (ℓ - j))) =
        c 0 * B (ℓ + 1) - (∑ j ∈ range p, (c j - c (j + 1)) * B (ℓ - j)) -
          c p * B (ℓ - p) := by
  intro p hp
  induction p with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, Nat.sub_zero, range_zero, sum_empty]
    ring
  | succ p ih =>
    rw [sum_range_succ, ih (by omega), sum_range_succ]
    have hsub : ℓ + 1 - (p + 1) = ℓ - p := by omega
    rw [hsub]
    ring

private theorem abel_sum_identity (c B : ℕ → ℝ) (hB0 : B 0 = 0) (k ℓ : ℕ) (hk : 0 < k) :
    (∑ j ∈ range (min k (ℓ + 1)), c j * (B (ℓ + 1 - j) - B (ℓ - j))) - B (ℓ + 1) =
      (c 0 - 1) * B (ℓ + 1) -
        ∑ j : Fin k,
          if j.val + 1 ≤ ℓ then
            (if j.val + 1 < k then c j.val - c (j.val + 1) else c j.val) * B (ℓ - j.val)
          else 0 := by
  set n := min k (ℓ + 1)
  have hn_eq : n = (n - 1) + 1 := by
    have : 0 < n := Nat.lt_min.mpr ⟨hk, Nat.succ_pos ℓ⟩
    omega
  have hlhs :
      (∑ j ∈ range n, c j * (B (ℓ + 1 - j) - B (ℓ - j))) =
        c 0 * B (ℓ + 1) - (∑ j ∈ range (n - 1), (c j - c (j + 1)) * B (ℓ - j)) -
          c (n - 1) * B (ℓ - (n - 1)) := by
    conv_lhs => rw [hn_eq]
    exact abel_telescoping c B ℓ (n - 1) (by omega)
  have hrhs :
      (∑ j : Fin k,
        if j.val + 1 ≤ ℓ then
          (if j.val + 1 < k then c j.val - c (j.val + 1) else c j.val) * B (ℓ - j.val)
        else 0) =
      (∑ j ∈ range (n - 1), (c j - c (j + 1)) * B (ℓ - j)) + c (n - 1) * B (ℓ - (n - 1)) := by
    rw [Fin.sum_univ_eq_sum_range (fun j =>
      if j + 1 ≤ ℓ then (if j + 1 < k then c j - c (j + 1) else c j) * B (ℓ - j) else 0)]
    by_cases hlk : ℓ + 1 ≤ k
    · have hnm : n = ℓ + 1 := min_eq_right hlk
      rw [hnm, Nat.add_sub_cancel, Nat.sub_self, hB0, mul_zero, add_zero]
      rw [← sum_range_add_sum_Ico _ (by omega : ℓ ≤ k)]
      have hzero : ∑ j ∈ Ico ℓ k, (if j + 1 ≤ ℓ then
          (if j + 1 < k then c j - c (j + 1) else c j) * B (ℓ - j) else 0) = 0 := by
        refine sum_eq_zero fun j hj => ?_
        rw [mem_Ico] at hj
        simp only [show ¬ (j + 1 ≤ ℓ) by omega, ↓reduceIte]
      rw [hzero, add_zero]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      simp only [show j + 1 ≤ ℓ by omega, show j + 1 < k by omega, ↓reduceIte]
    · have hnm : n = k := min_eq_left (by omega)
      rw [hnm]
      cases k with
      | zero => omega
      | succ p =>
        rw [sum_range_succ, Nat.add_sub_cancel]
        have hlast_le : p + 1 ≤ ℓ := by omega
        have hlast_lt : ¬ (p + 1 < p + 1) := lt_irrefl _
        simp only [hlast_le, hlast_lt, ↓reduceIte]
        congr 1
        refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        simp only [show j + 1 ≤ ℓ by omega, show j + 1 < p + 1 by omega, ↓reduceIte]
  linarith

/-- Exact Abel-summation identity for `toeplitzOp (c 0 - 1) (abelAlpha c k)`. -/
theorem toeplitzOp_abelAlpha {c : ℕ → ℝ} (hc0 : 1 < c 0) {k m : ℕ} (hk : 0 < k)
    (A : Fin m → ℝ) (ℓ : Fin m) :
    toeplitzOp (c 0 - 1) (abelAlpha c k) A ℓ =
      (∑ j ∈ range (min k (ℓ.val + 1)),
        c j * (A ⟨ℓ.val - j, by omega⟩ -
          if h : j < ℓ.val then A ⟨ℓ.val - j - 1, by omega⟩ else 0)) - A ℓ := by
  have hs : c 0 - 1 ≠ 0 := by linarith
  let B : ℕ → ℝ := fun i => if h : 0 < i ∧ i ≤ m then A ⟨i - 1, by omega⟩ else 0
  have hB0 : B 0 = 0 := by simp only [B, lt_self_iff_false, false_and, ↓reduceDIte]
  have hB_succ : ∀ i (hi : i < m), B (i + 1) = A ⟨i, hi⟩ := fun i hi => by
    simp only [B, Nat.succ_pos, Nat.succ_le_of_lt hi, and_self, ↓reduceDIte, Nat.add_sub_cancel]
  have h1 := abel_sum_identity c B hB0 k ℓ.val hk
  have hBl : B (ℓ.val + 1) = A ℓ := by simpa only [Fin.eta] using hB_succ ℓ.val ℓ.isLt
  have hlhs_eq :
      (∑ j ∈ range (min k (ℓ.val + 1)), c j * (B (ℓ.val + 1 - j) - B (ℓ.val - j))) =
        ∑ j ∈ range (min k (ℓ.val + 1)),
          c j * (A ⟨ℓ.val - j, by omega⟩ -
            if h : j < ℓ.val then A ⟨ℓ.val - j - 1, by omega⟩ else 0) := by
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    have hB1 : B (ℓ.val + 1 - j) = A ⟨ℓ.val - j, by omega⟩ := by
      have hp : ℓ.val + 1 - j = (ℓ.val - j) + 1 := by omega
      rw [hp]; exact hB_succ (ℓ.val - j) (by omega)
    have hB2 : B (ℓ.val - j) = if h : j < ℓ.val then A ⟨ℓ.val - j - 1, by omega⟩ else 0 := by
      by_cases hlt : j < ℓ.val
      · simp only [hlt, ↓reduceDIte]
        calc
          B (ℓ.val - j) = B ((ℓ.val - j - 1) + 1) := by congr 1; omega
          _ = A ⟨ℓ.val - j - 1, by omega⟩ := hB_succ (ℓ.val - j - 1) (by omega)
      · simp only [hlt, ↓reduceDIte]
        have h0 : ℓ.val - j = 0 := by omega
        rw [h0, hB0]
    rw [hB1, hB2]
  have hrhs_eq :
      toeplitzOp (c 0 - 1) (abelAlpha c k) A ℓ =
        (c 0 - 1) * B (ℓ.val + 1) -
          ∑ j : Fin k,
            if j.val + 1 ≤ ℓ.val then
              (if j.val + 1 < k then c j.val - c (j.val + 1) else c j.val) * B (ℓ.val - j.val)
            else 0 := by
    rw [toeplitzOp, hBl, mul_sub, mul_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j.val + 1 ≤ ℓ.val
    · have hBj : B (ℓ.val - j.val) = A ⟨ℓ.val - (j.val + 1), by omega⟩ := by
        have hp : ℓ.val - j.val = (ℓ.val - (j.val + 1)) + 1 := by omega
        rw [hp]; exact hB_succ (ℓ.val - (j.val + 1)) (by omega)
      simp only [hj, ↓reduceDIte, ↓reduceIte, hBj, abelAlpha]
      split_ifs <;> field_simp [hs]
    · simp only [hj, ↓reduceDIte, ↓reduceIte, mul_zero]
  rw [hrhs_eq, ← h1, hlhs_eq, hBl]

/-- Exact algebraic relation `f_k(r) = c_0 - (c_0 - 1) g_k(r)` for `r ≠ 0` and `k ≥ 1`. -/
theorem abelCharFn_eq {c : ℕ → ℝ} (hc0 : 1 < c 0) {k : ℕ} (hk : 0 < k) {r : ℝ} (hr : r ≠ 0) :
    abelCharFn c k r = c 0 - (c 0 - 1) * charFun (abelAlpha c k) r := by
  have hs : c 0 - 1 ≠ 0 := by linarith
  have hmul :
      (c 0 - 1) * charFun (abelAlpha c k) r =
        ∑ j : Fin k,
          (if j.val + 1 < k then c j.val - c (j.val + 1) else c j.val) / r ^ (j.val + 1) := by
    rw [charFun, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [abelAlpha]
    split_ifs <;> field_simp [hs]
  have hexp :
      abelCharFn c k r =
        (∑ j : Fin k, c j.val / r ^ j.val) - ∑ j : Fin k, c j.val / r ^ (j.val + 1) := by
    rw [abelCharFn, sub_mul, one_mul, mul_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [pow_succ']
    field_simp [hr, pow_ne_zero _ hr]
  have hshift :
      (∑ j : Fin k, c j.val / r ^ j.val) =
        c 0 + ∑ j : Fin k, if j.val + 1 < k then c (j.val + 1) / r ^ (j.val + 1) else 0 := by
    cases k with
    | zero => omega
    | succ p =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, div_one]
      congr 1
      conv_rhs => rw [Fin.sum_univ_castSucc]
      have hlast : ¬ ((Fin.last p).val + 1 < p + 1) := by simp only [Fin.val_last]; omega
      simp only [hlast, ↓reduceIte, add_zero]
      refine sum_congr rfl fun j _ => ?_
      simp only [Fin.val_succ, Fin.val_castSucc]
      have hlt : j.val + 1 < p + 1 := by omega
      simp only [hlt, ↓reduceIte]
  have hcombine :
      (∑ j : Fin k, if j.val + 1 < k then c (j.val + 1) / r ^ (j.val + 1) else 0) -
        (∑ j : Fin k, c j.val / r ^ (j.val + 1)) =
      -(∑ j : Fin k,
        (if j.val + 1 < k then c j.val - c (j.val + 1) else c j.val) / r ^ (j.val + 1)) := by
    rw [← sum_sub_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hmul, hexp, hshift]
  linarith

theorem abelCharFn_strictMonoOn {c : ℕ → ℝ} (hc_anti : Antitone c) (hc_nn : ∀ j, 0 ≤ c j)
    (hc0 : 1 < c 0) {k : ℕ} (hk : 0 < k) :
    StrictMonoOn (abelCharFn c k) (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [abelCharFn_eq hc0 hk (ne_of_gt hr₁), abelCharFn_eq hc0 hk (ne_of_gt hr₂)]
  have hanti := charFun_strictAntiOn (abelAlpha_nonneg hc_anti hc_nn hc0 k)
    (lt_trans zero_lt_one (one_lt_sum_abelAlpha hc0 hk)) hr₁ hr₂ hlt
  have hs : 0 < c 0 - 1 := by linarith
  nlinarith

/-- Unique characteristic root `r_k > 1` of `abelCharFn c k r = 1` for a non-increasing
nonnegative sequence `c` with `c 0 > 1` and truncation order `k ≥ 1`. -/
@[expose] noncomputable def abelCharRoot (c : ℕ → ℝ) (hc_anti : Antitone c)
    (hc_nn : ∀ j, 0 ≤ c j) (hc0 : 1 < c 0) (k : ℕ) (hk : 0 < k) : ℝ :=
  (existsUnique_charRoot (abelAlpha_nonneg hc_anti hc_nn hc0 k)
    (one_lt_sum_abelAlpha hc0 hk)).exists.choose

theorem one_lt_abelCharRoot {c : ℕ → ℝ} (hc_anti : Antitone c) (hc_nn : ∀ j, 0 ≤ c j)
    (hc0 : 1 < c 0) {k : ℕ} (hk : 0 < k) :
    1 < abelCharRoot c hc_anti hc_nn hc0 k hk :=
  ((existsUnique_charRoot (abelAlpha_nonneg hc_anti hc_nn hc0 k)
    (one_lt_sum_abelAlpha hc0 hk)).exists.choose_spec).1

theorem abelCharFn_abelCharRoot {c : ℕ → ℝ} (hc_anti : Antitone c) (hc_nn : ∀ j, 0 ≤ c j)
    (hc0 : 1 < c 0) {k : ℕ} (hk : 0 < k) :
    abelCharFn c k (abelCharRoot c hc_anti hc_nn hc0 k hk) = 1 := by
  unfold abelCharRoot
  have hspec := (existsUnique_charRoot (abelAlpha_nonneg hc_anti hc_nn hc0 k)
    (one_lt_sum_abelAlpha hc0 hk)).exists.choose_spec
  have hne : (existsUnique_charRoot (abelAlpha_nonneg hc_anti hc_nn hc0 k)
    (one_lt_sum_abelAlpha hc0 hk)).exists.choose ≠ 0 := by linarith [hspec.1]
  rw [abelCharFn_eq hc0 hk hne, hspec.2]
  ring

theorem abelCharRoot_le {c : ℕ → ℝ} (hc_anti : Antitone c) (hc_nn : ∀ j, 0 ≤ c j)
    (hc0 : 1 < c 0) {k : ℕ} (hk : 0 < k) :
    abelCharRoot c hc_anti hc_nn hc0 k hk ≤ c 0 / (c 0 - 1) := by
  have hr1 : 1 < abelCharRoot c hc_anti hc_nn hc0 k hk := one_lt_abelCharRoot hc_anti hc_nn hc0 hk
  have hr0 : 0 < abelCharRoot c hc_anti hc_nn hc0 k hk := by linarith
  have hspec : charFun (abelAlpha c k) (abelCharRoot c hc_anti hc_nn hc0 k hk) = 1 :=
    ((existsUnique_charRoot (abelAlpha_nonneg hc_anti hc_nn hc0 k)
      (one_lt_sum_abelAlpha hc0 hk)).exists.choose_spec).2
  have hle : (1 : ℝ) ≤ (∑ j : Fin k, abelAlpha c k j) / abelCharRoot c hc_anti hc_nn hc0 k hk := by
    rw [← hspec, charFun, sum_div]
    refine sum_le_sum fun j _ => ?_
    exact div_le_div_of_nonneg_left (abelAlpha_nonneg hc_anti hc_nn hc0 k j) hr0
      (le_self_pow₀ hr1.le (Nat.succ_ne_zero _))
  rw [sum_abelAlpha hk, le_div_iff₀ hr0, one_mul] at hle
  exact hle

theorem abelCharRoot_eq_of_abelCharFn_eq {c : ℕ → ℝ} (hc_anti : Antitone c)
    (hc_nn : ∀ j, 0 ≤ c j) (hc0 : 1 < c 0) {k : ℕ} (hk : 0 < k)
    {r : ℝ} (hr1 : 1 < r) (heq : abelCharFn c k r = 1) :
    abelCharRoot c hc_anti hc_nn hc0 k hk = r := by
  have hmono := abelCharFn_strictMonoOn hc_anti hc_nn hc0 hk
  exact hmono.injOn (lt_trans zero_lt_one (one_lt_abelCharRoot hc_anti hc_nn hc0 hk))
    (lt_trans zero_lt_one hr1) ((abelCharFn_abelCharRoot hc_anti hc_nn hc0 hk).trans heq.symm)

theorem abelCharRoot_antitone {c : ℕ → ℝ} (hc_anti : Antitone c) (hc_nn : ∀ j, 0 ≤ c j)
    (hc0 : 1 < c 0) :
    Antitone (fun k : ℕ => abelCharRoot c hc_anti hc_nn hc0 (k + 1) (Nat.succ_pos k)) := by
  refine antitone_nat_of_succ_le fun k => ?_
  set r₁ := abelCharRoot c hc_anti hc_nn hc0 (k + 1) (Nat.succ_pos k)
  set r₂ := abelCharRoot c hc_anti hc_nn hc0 (k + 2) (Nat.succ_pos (k + 1))
  have hr₁ : 1 < r₁ := one_lt_abelCharRoot hc_anti hc_nn hc0 (Nat.succ_pos k)
  have hr₂ : 1 < r₂ := one_lt_abelCharRoot hc_anti hc_nn hc0 (Nat.succ_pos (k + 1))
  have hstep : abelCharFn c (k + 1) r₁ ≤ abelCharFn c (k + 2) r₁ := by
    simp only [abelCharFn, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, mul_add]
    have hnn : 0 ≤ (r₁ - 1) * (c (k + 1) / r₁ ^ (k + 2)) := by
      have : 0 < r₁ - 1 := by linarith
      have : 0 < r₁ := by linarith
      have := hc_nn (k + 1)
      positivity
    linarith
  have hstep' : abelCharFn c (k + 2) r₂ ≤ abelCharFn c (k + 2) r₁ := by
    rw [abelCharFn_abelCharRoot hc_anti hc_nn hc0 (Nat.succ_pos (k + 1)),
      ← abelCharFn_abelCharRoot hc_anti hc_nn hc0 (Nat.succ_pos k)]
    exact hstep
  have hmono := abelCharFn_strictMonoOn hc_anti hc_nn hc0 (Nat.succ_pos (k + 1))
  exact (hmono.le_iff_le (lt_trans zero_lt_one hr₂) (lt_trans zero_lt_one hr₁)).mp hstep'

private theorem geom_tail_sum_le_one {r : ℝ} (hr : 1 < r) (J M : ℕ) :
    (r - 1) * ∑ j ∈ range M, (1 : ℝ) / r ^ (J + j + 1) ≤ 1 := by
  have hr0 : 0 < r := by linarith
  have hsub : 0 < r - 1 := by linarith
  have hfact :
      (∑ j ∈ range M, (1 : ℝ) / r ^ (J + j + 1)) =
        (1 / r ^ (J + 1)) * ∑ j ∈ range M, r⁻¹ ^ j := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [inv_pow, one_div, one_div, ← mul_inv, ← pow_add]
    congr 2; omega
  rw [hfact, geom_sum_eq (inv_ne_one.mpr hr.ne')]
  have hsimp :
      (r - 1) * (1 / r ^ (J + 1) * ((r⁻¹ ^ M - 1) / (r⁻¹ - 1))) =
        (1 - r⁻¹ ^ M) / r ^ J := by
    have hinv_sub : r⁻¹ - 1 = -(r - 1) / r := by field_simp [hr0.ne']; ring
    rw [hinv_sub, pow_succ]
    field_simp [hr0.ne', hsub.ne']
    ring
  rw [hsimp]
  have hnum : 1 - r⁻¹ ^ M ≤ 1 := by
    have : 0 ≤ r⁻¹ ^ M := by positivity
    linarith
  exact (div_le_one (pow_pos hr0 J)).mpr (hnum.trans (one_le_pow₀ hr.le))

/-- Quantitative lower bound on `abelCharRoot`: whenever `c_j ≤ (1 + c_∞) / 2` for all `j ≥ J`
(with `J ≥ 1`), every root obeys `1 + (1 - c_∞) / (2 * J * c 0) < r_k`. -/
theorem abelCharRoot_gt_of_eventually_le {c : ℕ → ℝ} (hc_anti : Antitone c)
    (hc_nn : ∀ j, 0 ≤ c j) (hc0 : 1 < c 0) {c_inf : ℝ}
    {J : ℕ} (hJ : 1 ≤ J) (hJ_bound : ∀ j, J ≤ j → c j ≤ (1 + c_inf) / 2)
    {k : ℕ} (hk : 0 < k) :
    1 + (1 - c_inf) / (2 * (J : ℝ) * c 0) < abelCharRoot c hc_anti hc_nn hc0 k hk := by
  set r := abelCharRoot c hc_anti hc_nn hc0 k hk
  set δ : ℝ := (1 - c_inf) / 2
  have hr1 : 1 < r := one_lt_abelCharRoot hc_anti hc_nn hc0 hk
  have hr0 : 0 < r := by linarith
  have hsub : 0 < r - 1 := by linarith
  have hhead_tail :
      abelCharFn c k r ≤
        (r - 1) * (∑ j ∈ range J, c 0 / r ^ (j + 1)) +
          (1 - δ) * ((r - 1) * ∑ j ∈ range (max k J - J), (1 : ℝ) / r ^ (J + j + 1)) := by
    rw [abelCharFn, Fin.sum_univ_eq_sum_range (fun j => c j / r ^ (j + 1))]
    have hle_max : ∑ j ∈ range k, c j / r ^ (j + 1) ≤
        ∑ j ∈ range (max k J), c j / r ^ (j + 1) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left k J)) fun j _ _ =>
        div_nonneg (hc_nn j) (pow_nonneg hr0.le _)
    have hsplit : ∑ j ∈ range (max k J), c j / r ^ (j + 1) =
        (∑ j ∈ range J, c j / r ^ (j + 1)) +
          ∑ j ∈ range (max k J - J), c (J + j) / r ^ (J + j + 1) := by
      have hm : max k J = J + (max k J - J) := by omega
      conv_lhs => rw [hm, sum_range_add]
    have hhead : ∑ j ∈ range J, c j / r ^ (j + 1) ≤ ∑ j ∈ range J, c 0 / r ^ (j + 1) :=
      sum_le_sum fun j _ =>
        div_le_div_of_nonneg_right (hc_anti (Nat.zero_le j)) (pow_nonneg hr0.le _)
    have htail : ∑ j ∈ range (max k J - J), c (J + j) / r ^ (J + j + 1) ≤
        (1 - δ) * ∑ j ∈ range (max k J - J), (1 : ℝ) / r ^ (J + j + 1) := by
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      have h1 : c (J + j) ≤ 1 - δ := by
        have := hJ_bound (J + j) (by omega)
        dsimp only [δ]; linarith
      have heq : (1 - δ) * ((1 : ℝ) / r ^ (J + j + 1)) = (1 - δ) / r ^ (J + j + 1) := by ring
      rw [heq]
      exact div_le_div_of_nonneg_right h1 (pow_nonneg hr0.le _)
    have htot :
        ∑ j ∈ range k, c j / r ^ (j + 1) ≤
          (∑ j ∈ range J, c 0 / r ^ (j + 1)) +
            (1 - δ) * ∑ j ∈ range (max k J - J), (1 : ℝ) / r ^ (J + j + 1) := by
      calc
        ∑ j ∈ range k, c j / r ^ (j + 1)
          ≤ ∑ j ∈ range (max k J), c j / r ^ (j + 1) := hle_max
        _ = (∑ j ∈ range J, c j / r ^ (j + 1)) +
              ∑ j ∈ range (max k J - J), c (J + j) / r ^ (J + j + 1) := hsplit
        _ ≤ _ := add_le_add hhead htail
    have hmul := mul_le_mul_of_nonneg_left htot hsub.le
    linarith
  have h1 : (r - 1) * (∑ j ∈ range J, c 0 / r ^ (j + 1)) < (r - 1) * (J : ℝ) * c 0 := by
    have hlt_each : ∑ j ∈ range J, c 0 / r ^ (j + 1) < ∑ _j ∈ range J, c 0 :=
      sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega)) fun j _ =>
        div_lt_self (by linarith) (one_lt_pow₀ hr1 (Nat.succ_ne_zero j))
    rw [sum_const, card_range, nsmul_eq_mul] at hlt_each
    nlinarith
  have h1δ : 0 ≤ 1 - δ := by
    have := hJ_bound J le_rfl
    have := hc_nn J
    dsimp only [δ]; linarith
  have h2 := mul_le_of_le_one_right h1δ (geom_tail_sum_le_one hr1 J (max k J - J))
  have hval := abelCharFn_abelCharRoot hc_anti hc_nn hc0 hk
  have hden : 0 < 2 * (J : ℝ) * c 0 := by
    have hJpos : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
    positivity
  have hfin : (1 - c_inf) / 2 < (r - 1) * (J : ℝ) * c 0 := by dsimp only [δ] at *; linarith
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ hden]
  linarith

private theorem abelCharFn_ge_of_ge_one {c : ℕ → ℝ} (hc1 : ∀ j, 1 ≤ c j) {η : ℝ} (hη : 0 < η)
    (k : ℕ) :
    (c 0 - 1) * η / (1 + η) + (1 - (1 + η)⁻¹ ^ (k + 1)) ≤ abelCharFn c (k + 1) (1 + η) := by
  have hsplit :
      η * ((c 0 - 1) / (1 + η)) + η * ∑ j : Fin (k + 1), (1 : ℝ) / (1 + η) ^ (j.val + 1) ≤
        abelCharFn c (k + 1) (1 + η) := by
    rw [abelCharFn, show (1 + η) - 1 = η by ring, ← mul_add,
      Fin.sum_univ_succ, Fin.sum_univ_succ]
    refine mul_le_mul_of_nonneg_left ?_ hη.le
    simp only [Fin.val_zero, zero_add, pow_one, Fin.val_succ]
    have htail :
        ∑ j : Fin k, (1 : ℝ) / (1 + η) ^ (j.val + 1 + 1) ≤
          ∑ j : Fin k, c (j.val + 1) / (1 + η) ^ (j.val + 1 + 1) :=
      sum_le_sum fun j _ => div_le_div_of_nonneg_right (hc1 _) (by positivity)
    have hhead : (c 0 - 1) / (1 + η) + 1 / (1 + η) = c 0 / (1 + η) := by ring
    linarith
  have hgeom :
      η * ∑ j : Fin (k + 1), (1 : ℝ) / (1 + η) ^ (j.val + 1) = 1 - (1 + η)⁻¹ ^ (k + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (1 : ℝ) / (1 + η) ^ (j + 1))]
    have hfact :
        (∑ j ∈ range (k + 1), (1 : ℝ) / (1 + η) ^ (j + 1)) =
          (1 + η)⁻¹ * ∑ j ∈ range (k + 1), (1 + η)⁻¹ ^ j := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [inv_pow, one_div, pow_succ', mul_inv]
    have hne : (1 + η)⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr (inv_ne_one.mpr (by linarith))
    rw [hfact, geom_sum_eq (inv_ne_one.mpr (by linarith : (1 + η) ≠ 1))]
    field_simp [show (1 + η) ≠ 0 by linarith, hη.ne', hne]
    ring
  have heq : η * ((c 0 - 1) / (1 + η)) = (c 0 - 1) * η / (1 + η) := by ring
  linarith

/-- Tauberian root dichotomy: for any non-increasing nonnegative sequence `c` with `c 0 > 1`
converging to `c_inf`, the sequence of truncated roots `abelCharRoot c ... (k + 1)` converges to
`1` if and only if `1 ≤ c_inf`. -/
theorem tendsto_abelCharRoot_one_iff {c : ℕ → ℝ} (hc_anti : Antitone c)
    (hc_nn : ∀ j, 0 ≤ c j) (hc0 : 1 < c 0) {c_inf : ℝ} (hc_lim : Tendsto c atTop (nhds c_inf)) :
    Tendsto (fun k : ℕ => abelCharRoot c hc_anti hc_nn hc0 (k + 1) (Nat.succ_pos k))
      atTop (nhds 1) ↔ 1 ≤ c_inf := by
  constructor
  · intro hr_lim
    by_contra hlt
    push Not at hlt
    have hev : ∀ᶠ j in atTop, c j < (1 + c_inf) / 2 :=
      hc_lim.eventually (gt_mem_nhds (by linarith))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨J₀, hJ₀⟩ := hev
    set J := max 1 J₀
    have hJ_bound : ∀ j, J ≤ j → c j ≤ (1 + c_inf) / 2 := fun j hj =>
      (hJ₀ j (le_trans (le_max_right 1 J₀) hj)).le
    have hgap : ∀ k : ℕ, 1 + (1 - c_inf) / (2 * (J : ℝ) * c 0) ≤
        abelCharRoot c hc_anti hc_nn hc0 (k + 1) (Nat.succ_pos k) := fun k =>
      (abelCharRoot_gt_of_eventually_le hc_anti hc_nn hc0 (le_max_left 1 J₀) hJ_bound
        (Nat.succ_pos k)).le
    have hlim_ge := ge_of_tendsto hr_lim (Eventually.of_forall hgap)
    have hpos : 0 < (1 - c_inf) / (2 * (J : ℝ) * c 0) := by
      have hJpos : (0 : ℝ) < J := by exact_mod_cast (lt_of_lt_of_le zero_lt_one (le_max_left 1 J₀))
      have : 0 < 1 - c_inf := by linarith
      positivity
    linarith
  · intro hc_ge
    rw [Metric.tendsto_atTop]
    intro ε hε
    set η : ℝ := ε / 2
    have hη : 0 < η := by dsimp only [η]; linarith
    have hpow_lim : Tendsto (fun k : ℕ => (1 + η)⁻¹ ^ (k + 1)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ (by linarith))).comp (tendsto_add_atTop_nat 1)
    have hpos_rhs : 0 < (c 0 - 1) * η / (1 + η) := by
      have : 0 < c 0 - 1 := by linarith
      positivity
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hpow_lim.eventually (gt_mem_nhds hpos_rhs))
    have hcj_ge : ∀ j, 1 ≤ c j := fun j =>
      hc_ge.trans (le_of_tendsto hc_lim (eventually_atTop.mpr ⟨j, fun _ hn => hc_anti hn⟩))
    refine ⟨K, fun k hk => ?_⟩
    set r := abelCharRoot c hc_anti hc_nn hc0 (k + 1) (Nat.succ_pos k)
    have hr1 : 1 < r := one_lt_abelCharRoot hc_anti hc_nn hc0 (Nat.succ_pos k)
    have hfk_gt : abelCharFn c (k + 1) r < abelCharFn c (k + 1) (1 + η) := by
      rw [abelCharFn_abelCharRoot hc_anti hc_nn hc0 (Nat.succ_pos k)]
      linarith [abelCharFn_ge_of_ge_one hcj_ge hη k, hK k hk]
    have hmono := abelCharFn_strictMonoOn hc_anti hc_nn hc0 (Nat.succ_pos k)
    have hr_lt : r < 1 + η :=
      (hmono.lt_iff_lt (lt_trans zero_lt_one hr1) (Set.mem_Ioi.mpr (by linarith))).mp hfk_gt
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    dsimp only [η] at hr_lt
    linarith

/-- Explicit geometric profile `c_j = 3 / 2^{j+1}` (0-indexed: `c 0 = 3 / 2 > 1`). -/
@[expose] noncomputable def geomWeight (j : ℕ) : ℝ :=
  3 / 2 ^ (j + 1)

theorem geomWeight_antitone : Antitone geomWeight := fun _ _ hij =>
  div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hij 1))

theorem geomWeight_nonneg (j : ℕ) : 0 ≤ geomWeight j := by
  unfold geomWeight; positivity

theorem one_lt_geomWeight_zero : 1 < geomWeight 0 := by
  unfold geomWeight; norm_num

private theorem abelCharFn_geomWeight (k : ℕ) {r : ℝ} (hr : 1 < r) :
    abelCharFn geomWeight k r = 3 * (r - 1) * (1 - (2 * r)⁻¹ ^ k) / (2 * r - 1) := by
  have h2r : 0 < 2 * r := by linarith
  have h2r1 : 0 < 2 * r - 1 := by linarith
  have hne : (2 * r)⁻¹ ≠ 1 := inv_ne_one.mpr (by linarith)
  rw [abelCharFn, Fin.sum_univ_eq_sum_range (fun j => geomWeight j / r ^ (j + 1))]
  have hfact :
      (∑ j ∈ range k, geomWeight j / r ^ (j + 1)) =
        (3 * (2 * r)⁻¹) * ∑ j ∈ range k, (2 * r)⁻¹ ^ j := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [geomWeight, inv_pow, mul_pow]
    rw [pow_succ', pow_succ']
    field_simp [show (2 : ℝ) ≠ 0 by norm_num, (by linarith : r ≠ 0)]
  rw [hfact, geom_sum_eq hne]
  have hinv_sub : (2 * r)⁻¹ - 1 = -(2 * r - 1) / (2 * r) := by field_simp [h2r.ne']; ring
  rw [hinv_sub]
  field_simp [h2r.ne', h2r1.ne']
  ring

theorem abelCharRoot_geom_one :
    abelCharRoot geomWeight geomWeight_antitone geomWeight_nonneg one_lt_geomWeight_zero 1
      Nat.one_pos = 3 := by
  refine abelCharRoot_eq_of_abelCharFn_eq _ _ _ _ (by norm_num) ?_
  rw [abelCharFn_geomWeight 1 (by norm_num)]
  norm_num

private theorem mul_four_inv_pow_le_eighth {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) * (4 : ℝ)⁻¹ ^ k ≤ 1 / 8 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    have hstep : ((m + 1 : ℕ) : ℝ) * ((4 : ℝ)⁻¹ ^ m * (4 : ℝ)⁻¹) ≤ (m : ℝ) * (4 : ℝ)⁻¹ ^ m := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      have hpow : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ m := by positivity
      have : ((m + 1 : ℕ) : ℝ) * (4 : ℝ)⁻¹ ≤ m := by push_cast; linarith
      nlinarith
    exact hstep.trans ih

private theorem one_add_four_inv_pow_lt {k : ℕ} (hk : 2 ≤ k) :
    (1 + (4 : ℝ)⁻¹ ^ k) ^ k < 3 / 2 := by
  have hinv_le1 : (4 : ℝ)⁻¹ ^ k ≤ 1 := by
    rw [inv_pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have h1sub : (7 / 8 : ℝ) ≤ (1 - (4 : ℝ)⁻¹ ^ k) ^ k := by
    have hbern := one_add_mul_le_pow (a := -((4 : ℝ)⁻¹ ^ k)) (by linarith) k
    have h1 : 1 + (k : ℝ) * -((4 : ℝ)⁻¹ ^ k) = 1 - (k : ℝ) * (4 : ℝ)⁻¹ ^ k := by ring
    have h2 : (1 + -((4 : ℝ)⁻¹ ^ k)) ^ k = (1 - (4 : ℝ)⁻¹ ^ k) ^ k := by ring
    linarith [mul_four_inv_pow_le_eighth hk]
  have hprod_nn : 0 ≤ (1 + (4 : ℝ)⁻¹ ^ k) * (1 - (4 : ℝ)⁻¹ ^ k) :=
    mul_nonneg (by positivity) (by linarith)
  have hprod_lt : (1 + (4 : ℝ)⁻¹ ^ k) * (1 - (4 : ℝ)⁻¹ ^ k) < 1 := by
    have hsq : (0 : ℝ) < ((4 : ℝ)⁻¹ ^ k) ^ 2 := by positivity
    nlinarith
  have hpow_lt : ((1 + (4 : ℝ)⁻¹ ^ k) * (1 - (4 : ℝ)⁻¹ ^ k)) ^ k < 1 :=
    pow_lt_one₀ hprod_nn hprod_lt (by omega)
  rw [mul_pow] at hpow_lt
  nlinarith

/-- Sharp geometric root enclosure: for all `k ≥ 2`,
`2 + 2 / 4^k < r_k < 2 + 3 / 4^k` for `geomWeight j = 3 / 2^{j+1}`. -/
theorem abelCharRoot_geom_bounds {k : ℕ} (hk : 2 ≤ k) :
    2 + 2 / (4 : ℝ) ^ k <
        abelCharRoot geomWeight geomWeight_antitone geomWeight_nonneg one_lt_geomWeight_zero k
          (by omega) ∧
      abelCharRoot geomWeight geomWeight_antitone geomWeight_nonneg one_lt_geomWeight_zero k
          (by omega) <
        2 + 3 / (4 : ℝ) ^ k := by
  have hk0 : 0 < k := by omega
  set r :=
    abelCharRoot geomWeight geomWeight_antitone geomWeight_nonneg one_lt_geomWeight_zero k hk0
  have hr1 : 1 < r := one_lt_abelCharRoot _ _ _ hk0
  have hfk : abelCharFn geomWeight k r = 1 := abelCharFn_abelCharRoot _ _ _ hk0
  rw [abelCharFn_geomWeight k hr1, div_eq_one_iff_eq (by linarith : 2 * r - 1 ≠ 0)] at hfk
  have hdiff : r - 2 = 3 * (r - 1) * (2 * r)⁻¹ ^ k := by linarith
  have hr2 : 2 < r := by
    have : 0 < 3 * (r - 1) * (2 * r)⁻¹ ^ k := by
      have : 0 < r - 1 := by linarith
      have : 0 < 2 * r := by linarith
      positivity
    linarith
  constructor
  · set a : ℝ := 2 + 2 / (4 : ℝ) ^ k
    have h4k : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
    have ha1 : 1 < a := by
      have : (0 : ℝ) < 2 / (4 : ℝ) ^ k := by positivity
      dsimp only [a]; linarith
    have hfa_lt : abelCharFn geomWeight k a < abelCharFn geomWeight k r := by
      rw [abelCharFn_abelCharRoot _ _ _ hk0, abelCharFn_geomWeight k ha1,
        div_lt_one (by linarith : 0 < 2 * a - 1)]
      have h2a : (2 * a) ^ k = (4 : ℝ) ^ k * (1 + (4 : ℝ)⁻¹ ^ k) ^ k := by
        rw [← mul_pow]; congr 1
        dsimp only [a]; rw [inv_pow]; field_simp [h4k.ne']; ring
      have hpsi : 2 / (4 : ℝ) ^ k < 3 * (a - 1) * (2 * a)⁻¹ ^ k := by
        rw [inv_pow, h2a, mul_inv]
        have ha_sub : 1 < a - 1 := by
          have : (0 : ℝ) < 2 / (4 : ℝ) ^ k := by positivity
          dsimp only [a]; linarith
        have hpos_p : 0 < (1 + (4 : ℝ)⁻¹ ^ k) ^ k := by positivity
        have h1 : 2 < 3 * (a - 1) * ((1 + (4 : ℝ)⁻¹ ^ k) ^ k)⁻¹ := by
          rw [lt_mul_inv_iff₀ hpos_p]
          nlinarith [one_add_four_inv_pow_lt hk]
        have h2 := div_lt_div_of_pos_right h1 h4k
        have heq : 3 * (a - 1) * ((1 + (4 : ℝ)⁻¹ ^ k) ^ k)⁻¹ / (4 : ℝ) ^ k =
            3 * (a - 1) * (((4 : ℝ) ^ k)⁻¹ * ((1 + (4 : ℝ)⁻¹ ^ k) ^ k)⁻¹) := by ring
        linarith
      have ha_eq : a - 2 = 2 / (4 : ℝ) ^ k := by dsimp only [a]; ring
      linarith
    have hmono := abelCharFn_strictMonoOn geomWeight_antitone geomWeight_nonneg
      one_lt_geomWeight_zero hk0
    exact (hmono.lt_iff_lt (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith))).mp
      hfa_lt
  · set t : ℝ := (r - 2) / 2
    have ht : 0 < t := by dsimp only [t]; linarith
    have h1t_gt : 1 + 2 * t < (1 + t) ^ k :=
      lt_of_lt_of_le (by nlinarith : 1 + 2 * t < (1 + t) ^ 2) (pow_le_pow_right₀ (by linarith) hk)
    have h2r_eq : 2 * r = 4 * (1 + t) := by dsimp only [t]; ring
    have hr1_eq : r - 1 = 1 + 2 * t := by dsimp only [t]; ring
    have hlt : 3 * (r - 1) * (2 * r)⁻¹ ^ k < 3 / (4 : ℝ) ^ k := by
      rw [h2r_eq, hr1_eq, inv_pow, mul_pow, mul_inv]
      have hpos2 : (0 : ℝ) < (1 + t) ^ k := by positivity
      have hfrac : (1 + 2 * t) * ((1 + t) ^ k)⁻¹ < 1 := by
        rw [mul_inv_lt_iff₀ hpos2, one_mul]; exact h1t_gt
      have hmul : 3 * (1 + 2 * t) * (((4 : ℝ) ^ k)⁻¹ * ((1 + t) ^ k)⁻¹) =
          (3 / (4 : ℝ) ^ k) * ((1 + 2 * t) * ((1 + t) ^ k)⁻¹) := by ring
      rw [hmul]
      exact mul_lt_of_lt_one_right (by positivity) hfrac
    linarith

/-! ### 5. IPS97 Fibonacci specialization -/

/-- The 2-step IPS97 weight vector `α = (1, 1)` producing the Fibonacci schedule LP. -/
@[expose] def ipsAlpha : Fin 2 → ℝ := fun _ => 1

theorem ipsAlpha_nonneg (j : Fin 2) : 0 ≤ ipsAlpha j := by
  simp only [ipsAlpha, zero_le_one]

theorem sum_ipsAlpha : ∑ j : Fin 2, ipsAlpha j = 2 := by
  simp only [ipsAlpha, Fin.sum_univ_two]
  norm_num

theorem renewalSeq_ipsAlpha : ∀ m : ℕ, renewalSeq ipsAlpha m = (Nat.fib (m + 1) : ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      rw [renewalSeq_zero]
      have h1 : Nat.fib 1 = 1 := by decide
      rw [show (0 : ℕ) + 1 = 1 by rfl, h1, Nat.cast_one]
    | succ m =>
      cases m with
      | zero =>
        rw [renewalSeq_succ, Fin.sum_univ_two]
        have h2 : Nat.fib 2 = 1 := by decide
        have hfalse : ¬ ((1 : ℕ) ≤ 0) := by omega
        simp only [ipsAlpha, Fin.val_zero, Fin.val_one, le_refl, hfalse, ↓reduceIte,
          one_mul, Nat.sub_zero, renewalSeq_zero, add_zero]
        rw [show (0 : ℕ) + 1 + 1 = 2 by rfl, h2, Nat.cast_one]
      | succ m =>
        rw [renewalSeq_succ, Fin.sum_univ_two]
        have h0 : (0 : ℕ) ≤ m + 1 := Nat.zero_le _
        have h1 : (1 : ℕ) ≤ m + 1 := Nat.le_add_left 1 m
        simp only [ipsAlpha, Fin.val_zero, Fin.val_one, h0, h1, ↓reduceIte, one_mul,
          Nat.sub_zero, Nat.add_sub_cancel]
        rw [ih (m + 1) (by omega), ih m (by omega)]
        have hfibR : (Nat.fib (m + 3) : ℝ) = (Nat.fib (m + 1) : ℝ) + (Nat.fib (m + 2) : ℝ) := by
          exact_mod_cast Nat.fib_add_two (n := m + 1)
        linarith

theorem renewalPartialSum_ipsAlpha (m : ℕ) :
    renewalPartialSum ipsAlpha m = (Nat.fib (m + 3) : ℝ) - 1 := by
  induction m with
  | zero =>
    rw [renewalPartialSum_zero]
    have h3 : Nat.fib 3 = 2 := by decide
    rw [h3]; norm_num
  | succ m ih =>
    rw [renewalPartialSum_succ, ih, renewalSeq_ipsAlpha]
    have hfib : (Nat.fib (m + 4) : ℝ) = (Nat.fib (m + 2) : ℝ) + (Nat.fib (m + 3) : ℝ) := by
      exact_mod_cast Nat.fib_add_two (n := m + 2)
    linarith

/-- Exact IPS97 LP optimal value `ε_IPS(d) = 1 / (F_{d+1} - 1)` for all depths `d ≥ 2`. -/
theorem optVal_ipsAlpha {d : ℕ} (hd : 2 ≤ d) :
    optVal 1 ipsAlpha (d - 1) = ((Nat.fib (d + 1) : ℝ) - 1)⁻¹ := by
  rw [optVal, renewalPartialSum_ipsAlpha, one_div]
  have hidx : d - 1 - 1 + 3 = d + 1 := by omega
  rw [hidx]

theorem optSchedule_ipsAlpha {d : ℕ} (hd : 2 ≤ d) (ℓ : Fin (d - 1)) :
    optSchedule ipsAlpha (d - 1) ℓ =
      ((Nat.fib (ℓ.val + 3) : ℝ) - 1) / ((Nat.fib (d + 1) : ℝ) - 1) := by
  rw [optSchedule, renewalPartialSum_ipsAlpha, renewalPartialSum_ipsAlpha]
  have hidx : d - 1 - 1 + 3 = d + 1 := by omega
  rw [hidx]

theorem dualMultiplier_ipsAlpha {d : ℕ} (hd : 2 ≤ d) (ℓ : Fin (d - 1)) :
    dualMultiplier ipsAlpha (d - 1) ℓ =
      (Nat.fib (d - 1 - ℓ.val) : ℝ) / ((Nat.fib (d + 1) : ℝ) - 1) := by
  rw [dualMultiplier, renewalSeq_ipsAlpha, renewalPartialSum_ipsAlpha]
  have h1 : d - 1 - 1 - ℓ.val + 1 = d - 1 - ℓ.val := by omega
  have h2 : d - 1 - 1 + 3 = d + 1 := by omega
  rw [h1, h2]

/-- Exact Fibonacci primal-dual optimality for the IPS97 single-layer block-schedule minimization LP
for every depth `d ≥ 2`. -/
theorem ips97_isLeast_minFeasible {d : ℕ} (hd : 2 ≤ d) :
    IsLeast (minFeasible 1 ipsAlpha (d - 1) (by omega)) (((Nat.fib (d + 1) : ℝ) - 1)⁻¹) := by
  rw [← optVal_ipsAlpha hd]
  exact isLeast_minFeasible (by omega) ipsAlpha_nonneg

/-- Exact Fibonacci primal-dual optimality for the IPS97 monotone maximization LP for every
depth `d ≥ 2`. -/
theorem ips97_isGreatest_maxFeasible {d : ℕ} (hd : 2 ≤ d) :
    IsGreatest (maxFeasible 1 ipsAlpha (d - 1) (by omega)) (((Nat.fib (d + 1) : ℝ) - 1)⁻¹) := by
  rw [← optVal_ipsAlpha hd]
  exact isGreatest_maxFeasible (by omega) zero_lt_one ipsAlpha_nonneg

/-- The golden ratio `φ = (1 + √5) / 2` is the unique characteristic root `> 1` of the IPS97
Fibonacci schedule LP. -/
theorem charFun_ipsAlpha_goldenRatio : charFun ipsAlpha Real.goldenRatio = 1 := by
  set φ : ℝ := Real.goldenRatio
  have hφ : φ ≠ 0 := Real.goldenRatio_pos.ne'
  have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  rw [charFun, Fin.sum_univ_two]
  simp only [ipsAlpha, Fin.val_zero, Fin.val_one, zero_add, pow_one]
  rw [show (1 + 1 : ℕ) = 2 by rfl]
  field_simp [hφ]
  linarith

/-- Exact golden-ratio asymptotic limit for the inverse IPS97 optimal exponent:
`((F_{m+3} - 1) : ℝ)^{1 / (m + 1)} → Real.goldenRatio` as `m → ∞`. -/
theorem ips97_tendsto_goldenRatio :
    Tendsto (fun m : ℕ => ((Nat.fib (m + 3) : ℝ) - 1) ^ ((m + 1 : ℝ)⁻¹))
      atTop (nhds Real.goldenRatio) := by
  have hlim := tendsto_inv_optVal_rpow zero_lt_one ipsAlpha_nonneg
    Real.one_lt_goldenRatio charFun_ipsAlpha_goldenRatio
  refine hlim.congr fun m => ?_
  have hopt : (optVal 1 ipsAlpha (m + 1))⁻¹ = (Nat.fib (m + 3) : ℝ) - 1 := by
    rw [optVal, Nat.add_sub_cancel, renewalPartialSum_ipsAlpha, one_div, inv_inv]
  rw [hopt]

end Cslib.Circuits.Boolean.Threshold.ToeplitzLP
