/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.QuantumOracle
public import Mathlib.Algebra.Order.BigOperators.Expect
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Measure-and-Reprogram Lemma in the Quantum Random Oracle Model

This module formalizes the **Measure-and-Reprogram** bound of Don, Fehr, Majenz, and Schaffner
([DFMS2019], CRYPTO 2019, locator not verified) in the sequential unitary `QuantumOracleAlg` model
(`CslibFrontier/Crypto/Quantum/QROM/QuantumOracle.lean`) over any finite query domain `ι`,
response register `V`, workspace `W`, and oracle alphabet `α`:

1. **Suffix execution (`runFrom`)** and **single-query reprogramming branches (`mrBranchBefore`,
   `mrBranchAfter`)**: execute the remaining oracle steps after projecting onto `{x₀}` at query `t`,
   reprogramming either before or after query `t`.
2. **Exact telescoping identity (`dfms19_telescope_runAt`, `dfms19_telescope`)**: decomposes
   `A.run step (Function.update H x₀ Θ)` as `A.run step H` plus the `q` reprogram-before-`t`
   branches minus the `q` reprogram-after-`t` branches via `valueOracle_complQueryProj_eq`.
3. **Measure-and-reprogram simulator (`mrSimProb`) and pointwise bound (`dfms19_pointwise_le`)**:
   bounds `Pr[A^{H'} ∈ mrAcc x₀ Θ]` by `(2q + 1)² * mrSimProb ... H Θ x₀` via the triangle
   inequality and Cauchy–Schwarz across the `2q + 1` simulation branches.
4. **Measure-and-reprogram expectation bound (`dfms19_measure_and_reprogram`)**: using the
   coordinate-resampling involution `(H, Θ) ↦ (Function.update H x₀ Θ, H x₀)`, bounds the expected
   real-QROM winning probability by `(2q + 1)²` times the expected simulator sum over `x₀ : ι`.
5. **Single-round Fiat–Shamir soundness corollary (`dfms19_fiat_shamir_soundness`)**: proves
   **non-adaptive false-statement soundness** `(2q + 1)² * ε` from statistical challenge soundness
   `∀ x₀, Pr_Θ[∃ z, pred x₀ Θ z = true] ≤ ε` (not adaptive multi-round online extraction).

**Model scope:** Inherits the purely unitary sequential single-query oracle model of
`QuantumOracleAlg` (no parallel query rounds, intermediate measurements, or quantum advice), with
a single final classical readout `(outX, outZ)` after query `A.queries`.

## Main definitions

* `Cslib.Crypto.QROM.runFrom`: suffix execution of `k` oracle steps from query index `t`.
* `Cslib.Crypto.QROM.mrAcc`: acceptance outcomes matching readout `x₀` and predicate `pred x₀ Θ`.
* `Cslib.Crypto.QROM.mrBranchBefore`, `Cslib.Crypto.QROM.mrBranchAfter`: the two single-query
  measurement-and-reprogramming branches at step `t`.
* `Cslib.Crypto.QROM.mrSimProb`: average acceptance probability over the `2q + 1` simulator
  branches.

## Main results

* `Cslib.Crypto.QROM.dfms19_telescope_runAt`, `Cslib.Crypto.QROM.dfms19_telescope`: exact
  state-vector telescoping identity for single-point oracle reprogramming.
* `Cslib.Crypto.QROM.dfms19_pointwise_le`: pointwise `(2q + 1)²` Cauchy–Schwarz bound on the
  reprogrammed oracle execution.
* `Cslib.Crypto.QROM.dfms19_measure_and_reprogram`: expected measure-and-reprogram bound
  ([DFMS2019], locator not verified).
* `Cslib.Crypto.QROM.dfms19_fiat_shamir_soundness`: non-adaptive single-round Fiat–Shamir QROM
  false-statement soundness corollary.

## References

* [J. Don, S. Fehr, C. Majenz, C. Schaffner,
  *Security of the Fiat–Shamir Transformation in the Quantum Random-Oracle Model*][DFMS2019],
  CRYPTO 2019 (locator not verified).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Quantum
open scoped BigOperators

/-! ### Suffix execution (`runFrom`) -/

section RunFrom

variable {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]

/-- Execute `k` oracle steps of `A` against oracle `H` starting from query index `t`, applying
`A.unitary (t + 1) ∘ O_H`, ..., `A.unitary (t + k) ∘ O_H` to the intermediate state `ψ`. -/
@[expose] noncomputable def runFrom
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (t : ℕ) :
    ℕ → ValueState ι V W → ValueState ι V W
  | 0, ψ => ψ
  | k + 1, ψ => A.unitary (t + k + 1) (valueOracle step H (runFrom step A H t k ψ))

/-- Executing zero suffix steps returns the input state unchanged. -/
@[simp] theorem runFrom_zero
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (t : ℕ) (ψ : ValueState ι V W) :
    runFrom step A H t 0 ψ = ψ :=
  rfl

/-- Unfolding `k + 1` suffix steps applies `A.unitary (t + k + 1) ∘ valueOracle step H`. -/
theorem runFrom_succ
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (t k : ℕ) (ψ : ValueState ι V W) :
    runFrom step A H t (k + 1) ψ =
      A.unitary (t + k + 1) (valueOracle step H (runFrom step A H t k ψ)) :=
  rfl

/-- `runFrom` preserves Euclidean norms. -/
theorem norm_runFrom
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (t k : ℕ) (ψ : ValueState ι V W) :
    ‖runFrom step A H t k ψ‖ = ‖ψ‖ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [runFrom_succ, LinearIsometry.norm_map, LinearIsometryEquiv.norm_map, ih]

end RunFrom

/-! ### Measure-and-Reprogram Branches and Exact Telescoping Identity -/

section Telescope

variable {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]

/-- Reprogram-before-`t` simulator branch: runs `A` against `H` up to query `t`, projects onto
query `x₀`, answers query `t` with the reprogrammed oracle `Function.update H x₀ Θ`, and runs the
remaining suffix against `Function.update H x₀ Θ`. -/
@[expose] noncomputable def mrBranchBefore
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (x₀ : ι) (Θ : α) (t : ℕ) :
    ValueState ι V W :=
  runFrom step A (Function.update H x₀ Θ) (t + 1) (A.queries - (t + 1))
    (A.unitary (t + 1)
      (valueOracle step (Function.update H x₀ Θ) (setQueryProj {x₀} (A.runAt step H t))))

/-- Reprogram-after-`t` simulator branch: runs `A` against `H` up to query `t`, projects onto
query `x₀`, answers query `t` with `H`, and runs the remaining suffix against
`Function.update H x₀ Θ`. -/
@[expose] noncomputable def mrBranchAfter
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (x₀ : ι) (Θ : α) (t : ℕ) :
    ValueState ι V W :=
  runFrom step A (Function.update H x₀ Θ) (t + 1) (A.queries - (t + 1))
    (A.unitary (t + 1)
      (valueOracle step H (setQueryProj {x₀} (A.runAt step H t))))

private theorem valueOracle_update_sub_eq
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (H : ι → α) (x₀ : ι) (Θ : α) (ψ : ValueState ι V W) :
    valueOracle step (Function.update H x₀ Θ) ψ - valueOracle step H ψ =
      valueOracle step (Function.update H x₀ Θ) (setQueryProj {x₀} ψ) -
        valueOracle step H (setQueryProj {x₀} ψ) := by
  have hagree : ∀ i ∉ ({x₀} : Finset ι), Function.update H x₀ Θ i = H i :=
    fun i hi => Function.update_of_ne (by simpa only [mem_singleton] using hi) _ _
  conv_lhs =>
    rw [← setQueryProj_add_complQueryProj {x₀} ψ, map_add, map_add,
      valueOracle_complQueryProj_eq step hagree ψ]
  abel

/-- **Step-`k` DFMS19 Telescoping Identity**: decomposes `A.runAt step (Function.update H x₀ Θ) k`
into `A.runAt step H k` plus the difference of the `k` reprogram-before and reprogram-after
projection branches on `{x₀}`. -/
theorem dfms19_telescope_runAt
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (x₀ : ι) (Θ : α) (k : ℕ) :
    A.runAt step (Function.update H x₀ Θ) k =
      A.runAt step H k +
        ∑ t ∈ range k,
          runFrom step A (Function.update H x₀ Θ) (t + 1) (k - (t + 1))
            (A.unitary (t + 1) (valueOracle step (Function.update H x₀ Θ)
              (setQueryProj {x₀} (A.runAt step H t)))) -
        ∑ t ∈ range k,
          runFrom step A (Function.update H x₀ Θ) (t + 1) (k - (t + 1))
            (A.unitary (t + 1) (valueOracle step H
              (setQueryProj {x₀} (A.runAt step H t)))) := by
  let H' := Function.update H x₀ Θ
  let B : ℕ → ValueState ι V W := fun t =>
    A.unitary (t + 1) (valueOracle step H' (setQueryProj {x₀} (A.runAt step H t)))
  let C : ℕ → ValueState ι V W := fun t =>
    A.unitary (t + 1) (valueOracle step H (setQueryProj {x₀} (A.runAt step H t)))
  change A.runAt step H' k =
    A.runAt step H k +
      ∑ t ∈ range k, runFrom step A H' (t + 1) (k - (t + 1)) (B t) -
      ∑ t ∈ range k, runFrom step A H' (t + 1) (k - (t + 1)) (C t)
  induction k with
  | zero =>
    simp only [QuantumOracleAlg.runAt, runValue, range_zero, sum_empty, add_zero, sub_zero]
  | succ k ih =>
    have hstep :
        A.unitary (k + 1) (valueOracle step H' (A.runAt step H k)) =
          A.runAt step H (k + 1) + (B k - C k) := by
      have hsub := congrArg (A.unitary (k + 1))
        (valueOracle_update_sub_eq step H x₀ Θ (A.runAt step H k))
      rw [map_sub, map_sub] at hsub
      exact eq_add_of_sub_eq' hsub
    have hsum_step (f : ℕ → ValueState ι V W) :
        A.unitary (k + 1) (valueOracle step H'
            (∑ t ∈ range k, runFrom step A H' (t + 1) (k - (t + 1)) (f t))) =
          ∑ t ∈ range k, runFrom step A H' (t + 1) (k + 1 - (t + 1)) (f t) := by
      rw [map_sum, map_sum]
      refine sum_congr rfl fun t ht => ?_
      have hlt : t < k := mem_range.mp ht
      rw [show k + 1 - (t + 1) = k - (t + 1) + 1 by omega, runFrom_succ,
        show t + 1 + (k - (t + 1)) + 1 = k + 1 by omega]
    change A.unitary (k + 1) (valueOracle step H' (A.runAt step H' k)) = _
    rw [ih, map_sub, map_add, map_sub, map_add, hstep, hsum_step B, hsum_step C,
      sum_range_succ, sum_range_succ]
    simp only [Nat.sub_self, runFrom_zero]
    abel

/-- **Exact DFMS19 Telescoping Identity**: rewriting the reprogrammed execution
`A.run step (Function.update H x₀ Θ)` in terms of `A.run step H` and the `2 * A.queries`
query-projection branches (`mrBranchBefore`, `mrBranchAfter`) on `{x₀}`. -/
theorem dfms19_telescope
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (x₀ : ι) (Θ : α) :
    A.run step (Function.update H x₀ Θ) =
      A.run step H +
        ∑ t ∈ range A.queries, mrBranchBefore step A H x₀ Θ t -
        ∑ t ∈ range A.queries, mrBranchAfter step A H x₀ Θ t :=
  dfms19_telescope_runAt step A H x₀ Θ A.queries

end Telescope

/-! ### Measure-and-Reprogram Simulator and Pointwise Bound -/

section Simulator

variable {ι V W α Z : Type*} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]

/-- Output acceptance event conditioned on reading out `x₀ : ι` via `outX` and satisfying
`pred x₀ Θ (outZ p) = true`. -/
@[expose] def mrAcc
    (outX : ι × V × W → ι) (outZ : ι × V × W → Z) (pred : ι → α → Z → Bool)
    (x₀ : ι) (Θ : α) : Finset (ι × V × W) :=
  univ.filter fun p => outX p = x₀ ∧ pred x₀ Θ (outZ p) = true

/-- Measure-and-reprogram simulator acceptance probability `mrSimProb` at readout `x₀` and
reprogrammed value `Θ`, averaging `measureProb · (mrAcc outX outZ pred x₀ Θ)` uniformly across the
`2 * A.queries + 1` branches (`A.run step H` plus `mrBranchBefore` and `mrBranchAfter` for each
`t ∈ range A.queries`). -/
@[expose] noncomputable def mrSimProb
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (outX : ι × V × W → ι) (outZ : ι × V × W → Z)
    (pred : ι → α → Z → Bool) (H : ι → α) (Θ : α) (x₀ : ι) : ℝ :=
  ((2 * A.queries + 1 : ℕ) : ℝ)⁻¹ *
    (measureProb (A.run step H) (mrAcc outX outZ pred x₀ Θ) +
      ∑ t ∈ range A.queries,
        measureProb (mrBranchBefore step A H x₀ Θ t) (mrAcc outX outZ pred x₀ Θ) +
      ∑ t ∈ range A.queries,
        measureProb (mrBranchAfter step A H x₀ Θ t) (mrAcc outX outZ pred x₀ Θ))

/-- `mrSimProb` is always nonnegative. -/
theorem mrSimProb_nonneg
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (outX : ι × V × W → ι) (outZ : ι × V × W → Z)
    (pred : ι → α → Z → Bool) (H : ι → α) (Θ : α) (x₀ : ι) :
    0 ≤ mrSimProb step A outX outZ pred H Θ x₀ := by
  unfold mrSimProb
  refine mul_nonneg (by positivity) ?_
  refine add_nonneg (add_nonneg (measureProb_nonneg _ _) ?_) ?_ <;>
    exact sum_nonneg fun _ _ => measureProb_nonneg _ _

/-- Triangle-inequality norm bound for the DFMS19 telescoping decomposition restricted to any
outcome set `acc`. -/
theorem dfms19_norm_restrict_le
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (x₀ : ι) (Θ : α) (acc : Finset (ι × V × W)) :
    ‖restrictOutcomes acc (A.run step (Function.update H x₀ Θ))‖ ≤
      ‖restrictOutcomes acc (A.run step H)‖ +
        ∑ t ∈ range A.queries, ‖restrictOutcomes acc (mrBranchBefore step A H x₀ Θ t)‖ +
        ∑ t ∈ range A.queries, ‖restrictOutcomes acc (mrBranchAfter step A H x₀ Θ t)‖ := by
  let R := restrictOutcomes acc
  have htel :
      R (A.run step (Function.update H x₀ Θ)) =
        R (A.run step H) +
          ∑ t ∈ range A.queries, R (mrBranchBefore step A H x₀ Θ t) -
          ∑ t ∈ range A.queries, R (mrBranchAfter step A H x₀ Θ t) := by
    have ht := congrArg R (dfms19_telescope step A H x₀ Θ)
    simpa only [map_sub, map_add, map_sum] using ht
  calc
    ‖R (A.run step (Function.update H x₀ Θ))‖
        ≤ ‖R (A.run step H) + ∑ t ∈ range A.queries, R (mrBranchBefore step A H x₀ Θ t)‖ +
            ‖∑ t ∈ range A.queries, R (mrBranchAfter step A H x₀ Θ t)‖ := by
          rw [htel]
          exact norm_sub_le _ _
    _ ≤ ‖R (A.run step H)‖ + ‖∑ t ∈ range A.queries, R (mrBranchBefore step A H x₀ Θ t)‖ +
          ‖∑ t ∈ range A.queries, R (mrBranchAfter step A H x₀ Θ t)‖ := by
        gcongr
        exact norm_add_le _ _
    _ ≤ ‖R (A.run step H)‖ + ∑ t ∈ range A.queries, ‖R (mrBranchBefore step A H x₀ Θ t)‖ +
          ∑ t ∈ range A.queries, ‖R (mrBranchAfter step A H x₀ Θ t)‖ := by
        gcongr <;> exact norm_sum_le _ _

/-- **Pointwise DFMS19 Bound**: for every `H`, `x₀`, and `Θ`, the acceptance probability of
`A` with `H` reprogrammed at `x₀` to `Θ` is at most `(2 * A.queries + 1)²` times
`mrSimProb step A outX outZ pred H Θ x₀`. -/
theorem dfms19_pointwise_le
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (outX : ι × V × W → ι) (outZ : ι × V × W → Z)
    (pred : ι → α → Z → Bool) (H : ι → α) (x₀ : ι) (Θ : α) :
    measureProb (A.run step (Function.update H x₀ Θ)) (mrAcc outX outZ pred x₀ Θ) ≤
      ((2 * A.queries + 1 : ℕ) : ℝ) ^ 2 * mrSimProb step A outX outZ pred H Θ x₀ := by
  let q := A.queries
  let acc := mrAcc outX outZ pred x₀ Θ
  let R := restrictOutcomes acc
  let b : Unit ⊕ (Fin q ⊕ Fin q) → ℝ := fun
    | Sum.inl () => ‖R (A.run step H)‖
    | Sum.inr (Sum.inl t) => ‖R (mrBranchBefore step A H x₀ Θ (t : ℕ))‖
    | Sum.inr (Sum.inr t) => ‖R (mrBranchAfter step A H x₀ Θ (t : ℕ))‖
  have htri : ‖R (A.run step (Function.update H x₀ Θ))‖ ≤ ∑ i, b i := by
    have hsum_b :
        ∑ i, b i =
          ‖R (A.run step H)‖ +
            ∑ t ∈ range q, ‖R (mrBranchBefore step A H x₀ Θ t)‖ +
            ∑ t ∈ range q, ‖R (mrBranchAfter step A H x₀ Θ t)‖ := by
      simp only [b, Fintype.sum_sum_type, Fintype.sum_unique]
      rw [Fin.sum_univ_eq_sum_range (fun t => ‖R (mrBranchBefore step A H x₀ Θ t)‖) q,
        Fin.sum_univ_eq_sum_range (fun t => ‖R (mrBranchAfter step A H x₀ Θ t)‖) q,
        add_assoc]
    exact hsum_b ▸ dfms19_norm_restrict_le step A H x₀ Θ acc
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Unit ⊕ (Fin q ⊕ Fin q)))) (f := b)
  have hcard :
      (univ : Finset (Unit ⊕ (Fin q ⊕ Fin q))).card = 2 * q + 1 := by
    simp only [card_univ, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    ring
  have hsq_b :
      ∑ i, b i ^ 2 =
        measureProb (A.run step H) acc +
          ∑ t ∈ range q, measureProb (mrBranchBefore step A H x₀ Θ t) acc +
          ∑ t ∈ range q, measureProb (mrBranchAfter step A H x₀ Θ t) acc := by
    simp only [b, Fintype.sum_sum_type, Fintype.sum_unique]
    rw [Fin.sum_univ_eq_sum_range (fun t => ‖R (mrBranchBefore step A H x₀ Θ t)‖ ^ 2) q,
      Fin.sum_univ_eq_sum_range (fun t => ‖R (mrBranchAfter step A H x₀ Θ t)‖ ^ 2) q]
    simp only [norm_restrictOutcomes_sq, R, add_assoc]
  have hmul_sim :
      ((2 * q + 1 : ℕ) : ℝ) * mrSimProb step A outX outZ pred H Θ x₀ =
        ∑ i, b i ^ 2 := by
    rw [hsq_b, mrSimProb]
    have hne : ((2 * q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    change ((2 * q + 1 : ℕ) : ℝ) * (((2 * q + 1 : ℕ) : ℝ)⁻¹ * _) = _
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  calc
    measureProb (A.run step (Function.update H x₀ Θ)) acc
        = ‖R (A.run step (Function.update H x₀ Θ))‖ ^ 2 :=
      (norm_restrictOutcomes_sq acc _).symm
    _ ≤ (∑ i, b i) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ ((2 * q + 1 : ℕ) : ℝ) * ∑ i, b i ^ 2 := by
      simpa only [hcard] using hcs
    _ = ((2 * q + 1 : ℕ) : ℝ) ^ 2 * mrSimProb step A outX outZ pred H Θ x₀ := by
      rw [← hmul_sim, sq, mul_assoc]

end Simulator

/-! ### Expected Measure-and-Reprogram Bound and Non-Adaptive Fiat–Shamir Soundness -/

section MainTheorems

variable {ι V W α Z : Type*} [Fintype ι] [Fintype V] [Fintype W] [Fintype α] [DecidableEq ι]

omit [Fintype α] in
private theorem measureProb_filter_pred_eq_sum
    (ψ : ValueState ι V W) (outX : ι × V × W → ι) (outZ : ι × V × W → Z)
    (pred : ι → α → Z → Bool) (H : ι → α) :
    measureProb ψ (univ.filter fun p => pred (outX p) (H (outX p)) (outZ p) = true) =
      ∑ x₀ : ι, measureProb ψ (mrAcc outX outZ pred x₀ (H x₀)) := by
  simp only [measureProb, mrAcc, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_eq_single (outX p)]
  · simp only [true_and]
  · intro x₀ _ hx₀
    simp only [Ne.symm hx₀, false_and, ↓reduceIte]
  · intro hp
    exact absurd (mem_univ (outX p)) hp

private theorem dfms19_expect_update_swap [Nonempty α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (outX : ι × V × W → ι) (outZ : ι × V × W → Z)
    (pred : ι → α → Z → Bool) (x₀ : ι) :
    (𝔼 H : ι → α, measureProb (A.run step H) (mrAcc outX outZ pred x₀ (H x₀))) =
      𝔼 hΘ : (ι → α) × α,
        measureProb (A.run step (Function.update hΘ.1 x₀ hΘ.2))
          (mrAcc outX outZ pred x₀ hΘ.2) := by
  let swap : (ι → α) × α → (ι → α) × α := fun p => (Function.update p.1 x₀ p.2, p.1 x₀)
  have hswap : Function.Involutive swap := by
    rintro ⟨H, Θ⟩
    simp only [swap, Function.update_self, Function.update_idem, Function.update_eq_self]
  let e : Equiv.Perm ((ι → α) × α) := Function.Involutive.toPerm swap hswap
  calc
    (𝔼 H : ι → α, measureProb (A.run step H) (mrAcc outX outZ pred x₀ (H x₀)))
        = 𝔼 p : (ι → α) × α,
            measureProb (A.run step p.1) (mrAcc outX outZ pred x₀ (p.1 x₀)) :=
      (Fintype.expect_comp_fst
        (fun H : ι → α => measureProb (A.run step H) (mrAcc outX outZ pred x₀ (H x₀)))).symm
    _ = 𝔼 hΘ : (ι → α) × α,
          measureProb (A.run step (Function.update hΘ.1 x₀ hΘ.2))
            (mrAcc outX outZ pred x₀ hΘ.2) := by
      refine Fintype.expect_equiv e _ _ fun ⟨H, Θ⟩ => ?_
      simp only [e, Function.Involutive.coe_toPerm, swap, Function.update_idem,
        Function.update_eq_self]

/-- **DFMS19 Measure-and-Reprogram Bound ([DFMS2019], locator not verified)**:
for any `q`-query quantum oracle algorithm `A`, output readouts `outX`, `outZ`, and classical
predicate `pred`, the expected acceptance probability over a uniformly random oracle `H : ι → α`
is at most `(2q + 1)²` times the expected sum over `x₀ : ι` of the simulator probability
`mrSimProb step A outX outZ pred H Θ x₀` for uniform `(H, Θ) : (ι → α) × α`. -/
theorem dfms19_measure_and_reprogram
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (outX : ι × V × W → ι) (outZ : ι × V × W → Z)
    (pred : ι → α → Z → Bool) :
    (𝔼 H : ι → α,
      measureProb (A.run step H)
        (univ.filter fun p => pred (outX p) (H (outX p)) (outZ p) = true)) ≤
      ((2 * A.queries + 1 : ℕ) : ℝ) ^ 2 *
        (𝔼 hΘ : (ι → α) × α, ∑ x₀ : ι, mrSimProb step A outX outZ pred hΘ.1 hΘ.2 x₀) := by
  rcases isEmpty_or_nonempty α with hα | _
  · have hrhs :
        (𝔼 hΘ : (ι → α) × α,
          ∑ x₀ : ι, mrSimProb step A outX outZ pred hΘ.1 hΘ.2 x₀) = 0 := by
      have : IsEmpty ((ι → α) × α) := inferInstance
      simp only [univ_eq_empty, expect_empty]
    have hlhs :
        (𝔼 H : ι → α,
          measureProb (A.run step H)
            (univ.filter fun p => pred (outX p) (H (outX p)) (outZ p) = true)) = 0 := by
      rcases isEmpty_or_nonempty ι with hι | hι
      · have hzero (H : ι → α) :
            measureProb (A.run step H)
              (univ.filter fun p => pred (outX p) (H (outX p)) (outZ p) = true) = 0 := by
          have hemptyH :
              (univ.filter fun p : ι × V × W =>
                pred (outX p) (H (outX p)) (outZ p) = true) = ∅ := by
            ext p
            exact hι.elim p.1
          rw [hemptyH, measureProb, sum_empty]
        simp_rw [hzero]
        exact expect_const_zero univ
      · obtain ⟨x₀⟩ := hι
        have : IsEmpty (ι → α) := ⟨fun H => hα.elim (H x₀)⟩
        simp only [univ_eq_empty, expect_empty]
    rw [hlhs, hrhs, mul_zero]
  · have hsplit :
        (𝔼 H : ι → α,
          measureProb (A.run step H)
            (univ.filter fun p => pred (outX p) (H (outX p)) (outZ p) = true)) =
          ∑ x₀ : ι,
            𝔼 H : ι → α, measureProb (A.run step H) (mrAcc outX outZ pred x₀ (H x₀)) := by
      simp_rw [measureProb_filter_pred_eq_sum]
      exact Finset.expect_sum_comm _ _ _
    rw [hsplit]
    calc
      ∑ x₀ : ι, 𝔼 H : ι → α, measureProb (A.run step H) (mrAcc outX outZ pred x₀ (H x₀))
          = ∑ x₀ : ι,
              𝔼 hΘ : (ι → α) × α,
                measureProb (A.run step (Function.update hΘ.1 x₀ hΘ.2))
                  (mrAcc outX outZ pred x₀ hΘ.2) :=
        sum_congr rfl fun x₀ _ => dfms19_expect_update_swap step A outX outZ pred x₀
      _ ≤ ∑ x₀ : ι,
            𝔼 hΘ : (ι → α) × α,
              ((2 * A.queries + 1 : ℕ) : ℝ) ^ 2 *
                mrSimProb step A outX outZ pred hΘ.1 hΘ.2 x₀ :=
        sum_le_sum fun x₀ _ => expect_le_expect fun hΘ _ =>
          dfms19_pointwise_le step A outX outZ pred hΘ.1 x₀ hΘ.2
      _ = ((2 * A.queries + 1 : ℕ) : ℝ) ^ 2 *
            (𝔼 hΘ : (ι → α) × α, ∑ x₀ : ι, mrSimProb step A outX outZ pred hΘ.1 hΘ.2 x₀) := by
        rw [← Finset.expect_sum_comm]
        simp_rw [← mul_sum, ← Finset.mul_expect]

omit [Fintype α] in
private noncomputable def dfms19Weight
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (outX : ι × V × W → ι) (H : ι → α) (x₀ : ι) : ℝ :=
  ((2 * A.queries + 1 : ℕ) : ℝ)⁻¹ *
    (measureProb (A.run step H) (univ.filter fun p => outX p = x₀) +
      2 * ∑ t ∈ range A.queries, ‖setQueryProj {x₀} (A.runAt step H t)‖ ^ 2)

omit [Fintype α] in
private theorem dfms19Weight_sum_eq_one
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ = 1)
    (outX : ι × V × W → ι) (H : ι → α) :
    ∑ x₀ : ι, dfms19Weight step A outX H x₀ = 1 := by
  have hrun_part :
      ∑ x₀ : ι, measureProb (A.run step H) (univ.filter fun p => outX p = x₀) = 1 := by
    simp only [measureProb, sum_filter]
    rw [sum_comm]
    have hpt (p : ι × V × W) :
        (∑ x₀ : ι, if outX p = x₀ then ‖(A.run step H).ofLp p‖ ^ 2 else 0) =
          ‖(A.run step H).ofLp p‖ ^ 2 := by
      rw [sum_eq_single (outX p)
        (fun x₀ _ hx₀ => by simp only [Ne.symm hx₀, ↓reduceIte])
        (fun hp => absurd (mem_univ (outX p)) hp)]
      simp only [↓reduceIte]
    simp_rw [hpt, ← EuclideanSpace.norm_sq_eq, A.norm_run, hinit, one_pow]
  have hproj_part (t : ℕ) :
      ∑ x₀ : ι, ‖setQueryProj {x₀} (A.runAt step H t)‖ ^ 2 = 1 := by
    have hterm (x₀ : ι) :
        ‖setQueryProj {x₀} (A.runAt step H t)‖ ^ 2 =
          ‖querySlice x₀ (A.runAt step H t)‖ ^ 2 := by
      rw [norm_sq_setQueryProj, sum_singleton]
    simp_rw [hterm, sum_sq_norm_querySlice, A.norm_runAt, hinit, one_pow]
  simp only [dfms19Weight, ← mul_sum, sum_add_distrib, hrun_part]
  have hsum_t :
      ∑ x₀ : ι, ∑ t ∈ range A.queries, ‖setQueryProj {x₀} (A.runAt step H t)‖ ^ 2 =
        (A.queries : ℝ) := by
    rw [sum_comm]
    simp_rw [hproj_part]
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [hsum_t]
  have hpos : ((2 * A.queries + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [show (1 : ℝ) + 2 * (A.queries : ℝ) = ((2 * A.queries + 1 : ℕ) : ℝ) by
    push_cast
    ring]
  exact inv_mul_cancel₀ hpos

omit [Fintype α] in
open Classical in
private theorem dfms19_mrSimProb_le_bad_mul_weight
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (outX : ι × V × W → ι) (outZ : ι × V × W → Z)
    (pred : ι → α → Z → Bool) (H : ι → α) (Θ : α) (x₀ : ι) :
    mrSimProb step A outX outZ pred H Θ x₀ ≤
      (if ∃ z : Z, pred x₀ Θ z = true then (1 : ℝ) else 0) * dfms19Weight step A outX H x₀ := by
  let bad : ℝ := if ∃ z : Z, pred x₀ Θ z = true then 1 else 0
  have hacc_le (ψ : ValueState ι V W) {S : Finset (ι × V × W)}
      (hS : mrAcc outX outZ pred x₀ Θ ⊆ S) :
      measureProb ψ (mrAcc outX outZ pred x₀ Θ) ≤ bad * measureProb ψ S := by
    by_cases h : ∃ z : Z, pred x₀ Θ z = true
    · simp only [bad, h, ↓reduceIte, one_mul]
      exact measureProb_mono ψ hS
    · have hempty : mrAcc outX outZ pred x₀ Θ = ∅ := by
        ext p
        simp only [mrAcc, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
        exact fun _ hp => h ⟨outZ p, hp⟩
      simp only [bad, h, ↓reduceIte, zero_mul, hempty, measureProb, sum_empty, le_rfl]
  have h0 : measureProb (A.run step H) (mrAcc outX outZ pred x₀ Θ) ≤
      bad * measureProb (A.run step H) (univ.filter fun p => outX p = x₀) :=
    hacc_le (A.run step H) fun p hp => by
      simp only [mrAcc, mem_filter, mem_univ, true_and] at hp ⊢
      exact hp.1
  have hbranch_sum (f : ℕ → ValueState ι V W)
      (hnorm : ∀ t, ‖f t‖ = ‖setQueryProj {x₀} (A.runAt step H t)‖) :
      ∑ t ∈ range A.queries, measureProb (f t) (mrAcc outX outZ pred x₀ Θ) ≤
        bad * ∑ t ∈ range A.queries, ‖setQueryProj {x₀} (A.runAt step H t)‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun t _ => ?_
    rw [← hnorm t, ← measureProb_univ]
    exact hacc_le _ (subset_univ _)
  have hb_sum := hbranch_sum (mrBranchBefore step A H x₀ Θ) fun t => by
    simp only [mrBranchBefore, norm_runFrom, LinearIsometry.norm_map, LinearIsometryEquiv.norm_map]
  have ha_sum := hbranch_sum (mrBranchAfter step A H x₀ Θ) fun t => by
    simp only [mrBranchAfter, norm_runFrom, LinearIsometry.norm_map, LinearIsometryEquiv.norm_map]
  have hsum_le :
      measureProb (A.run step H) (mrAcc outX outZ pred x₀ Θ) +
        ∑ t ∈ range A.queries,
          measureProb (mrBranchBefore step A H x₀ Θ t) (mrAcc outX outZ pred x₀ Θ) +
        ∑ t ∈ range A.queries,
          measureProb (mrBranchAfter step A H x₀ Θ t) (mrAcc outX outZ pred x₀ Θ) ≤
        bad * (measureProb (A.run step H) (univ.filter fun p => outX p = x₀) +
          2 * ∑ t ∈ range A.queries, ‖setQueryProj {x₀} (A.runAt step H t)‖ ^ 2) := by
    linarith
  unfold mrSimProb dfms19Weight
  refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_
  change _ = bad * _
  ring

open Classical in
/-- **Single-Round Fiat–Shamir QROM Soundness Corollary**:
for any `q`-query quantum algorithm `A` with unit initial state (`‖A.init‖ = 1`), if the classical
predicate `pred` satisfies statistical challenge soundness
`∀ x₀ : ι, (𝔼 Θ : α, (if ∃ z : Z, pred x₀ Θ z = true then (1 : ℝ) else 0)) ≤ ε`, then
`Pr_H[pred (outX p) (H (outX p)) (outZ p) = true] ≤ (2q + 1)² * ε`.

This theorem establishes **non-adaptive false-statement soundness** from challenge soundness
(e.g., bounding the cheating probability on a false statement in a single-round Fiat–Shamir
protocol where `x₀` is the first message, `H(x₀)` is the challenge, and `z` is the response); it
does not provide adaptive multi-round online witness extraction. -/
theorem dfms19_fiat_shamir_soundness
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ = 1)
    (outX : ι × V × W → ι) (outZ : ι × V × W → Z)
    (pred : ι → α → Z → Bool) {ε : ℝ}
    (hsound : ∀ x₀ : ι,
      (𝔼 Θ : α, (if ∃ z : Z, pred x₀ Θ z = true then (1 : ℝ) else 0)) ≤ ε) :
    (𝔼 H : ι → α,
      measureProb (A.run step H)
        (univ.filter fun p => pred (outX p) (H (outX p)) (outZ p) = true)) ≤
      ((2 * A.queries + 1 : ℕ) : ℝ) ^ 2 * ε := by
  have hι : Nonempty ι := by
    by_contra hempty
    have : IsEmpty ι := not_nonempty_iff.mp hempty
    have h0 : ‖A.init‖ ^ 2 = 0 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact sum_eq_zero fun p _ => IsEmpty.elim inferInstance p.1
    rw [hinit, one_pow] at h0
    norm_num at h0
  obtain ⟨x₀_wit⟩ := hι
  have hε : 0 ≤ ε :=
    (expect_nonneg fun Θ _ => by split_ifs <;> norm_num).trans (hsound x₀_wit)
  rcases isEmpty_or_nonempty α with hα | _
  · have : IsEmpty (ι → α) := ⟨fun H => hα.elim (H x₀_wit)⟩
    simp only [univ_eq_empty, expect_empty]
    positivity
  · have hsim_bound (H : ι → α) :
        (𝔼 Θ : α, ∑ x₀ : ι, mrSimProb step A outX outZ pred H Θ x₀) ≤ ε := by
      have hw_nn (x₀ : ι) : 0 ≤ dfms19Weight step A outX H x₀ := by
        unfold dfms19Weight
        exact mul_nonneg (by positivity) (add_nonneg (measureProb_nonneg _ _)
          (mul_nonneg zero_le_two (sum_nonneg fun _ _ => sq_nonneg _)))
      calc
        (𝔼 Θ : α, ∑ x₀ : ι, mrSimProb step A outX outZ pred H Θ x₀)
            = ∑ x₀ : ι, 𝔼 Θ : α, mrSimProb step A outX outZ pred H Θ x₀ :=
          Finset.expect_sum_comm _ _ _
        _ ≤ ∑ x₀ : ι, 𝔼 Θ : α,
              ((if ∃ z : Z, pred x₀ Θ z = true then (1 : ℝ) else 0) *
                dfms19Weight step A outX H x₀) :=
          sum_le_sum fun x₀ _ => expect_le_expect fun Θ _ =>
            dfms19_mrSimProb_le_bad_mul_weight step A outX outZ pred H Θ x₀
        _ = ∑ x₀ : ι,
              (𝔼 Θ : α, (if ∃ z : Z, pred x₀ Θ z = true then (1 : ℝ) else 0)) *
                dfms19Weight step A outX H x₀ :=
          sum_congr rfl fun x₀ _ => by rw [Finset.expect_mul]
        _ ≤ ∑ x₀ : ι, ε * dfms19Weight step A outX H x₀ :=
          sum_le_sum fun x₀ _ => mul_le_mul_of_nonneg_right (hsound x₀) (hw_nn x₀)
        _ = ε := by rw [← mul_sum, dfms19Weight_sum_eq_one step A hinit outX H, mul_one]
    have hprod_bound :
        (𝔼 hΘ : (ι → α) × α, ∑ x₀ : ι, mrSimProb step A outX outZ pred hΘ.1 hΘ.2 x₀) ≤ ε := by
      rw [Fintype.expect_prod_type]
      exact (expect_le_expect fun H _ => hsim_bound H).trans (by rw [Fintype.expect_const])
    exact (dfms19_measure_and_reprogram step A outX outZ pred).trans
      (mul_le_mul_of_nonneg_left hprod_bound (by positivity))

end MainTheorems

/-! ### Non-Degenerate Finite Witnesses -/

section Witness

private theorem valueOracle_addStep_ket {ι V W : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι] [DecidableEq V] [DecidableEq W]
    [AddGroup V] (H : ι → V) (i₀ : ι) (v₀ : V) (w₀ : W) :
    valueOracle addStep H (ket (i₀, v₀, w₀)) = ket (i₀, v₀ + H i₀, w₀) := by
  ext ⟨i, v, w⟩
  simp only [valueOracle_apply, ket_apply]
  by_cases h : i = i₀ ∧ w = w₀
  · rcases h with ⟨rfl, rfl⟩
    have hslice :
        (WithLp.toLp 2 fun v' : V =>
          if (i, v', w) = (i, v₀, w) then (1 : ℂ) else 0) = ket v₀ := by
      ext v'
      simp only [ket_apply, Prod.mk.injEq, true_and, and_true]
    rw [hslice, addStep_ket, ket_apply]
    simp only [Prod.mk.injEq, true_and, and_true]
  · have hneq (v' v₁ : V) : (i, v', w) ≠ (i₀, v₁, w₀) := fun heq =>
      h ⟨(Prod.mk.inj heq).1, (Prod.mk.inj (Prod.mk.inj heq).2).2⟩
    have hzero :
        (WithLp.toLp 2 fun v' : V =>
          if (i, v', w) = (i₀, v₀, w₀) then (1 : ℂ) else 0) = 0 := by
      ext v'
      simp only [hneq v' v₀, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply]
    rw [hzero, map_zero]
    simp only [hneq v (v₀ + H i₀), ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply]

-- Zero-query boundary witness: `(2 * 0 + 1)² = 1` on `Fin 2 → Fin 2`.
private example (H : Fin 2 → Fin 2) (x₀ : Fin 2) (Θ : Fin 2) :
    let A : QuantumOracleAlg (Fin 2) (Fin 2) Unit :=
      { queries := 0, init := ket ((0 : Fin 2), (0 : Fin 2), ())
        unitary := fun _ => LinearIsometry.id }
    measureProb (A.run addStep (Function.update H x₀ Θ))
        (mrAcc Prod.fst (fun _ => ()) (fun _ y _ => decide (y = 1)) x₀ Θ) ≤
      ((2 * A.queries + 1 : ℕ) : ℝ) ^ 2 *
        mrSimProb addStep A Prod.fst (fun _ => ()) (fun _ y _ => decide (y = 1)) H Θ x₀ :=
  dfms19_pointwise_le addStep _ _ _ _ H x₀ Θ

-- Concrete 1-query `addStep` non-vacuity witness on `ι = Fin 2`, `α = Fin 16`:
-- challenge soundness `ε = 1 / 16`, real acceptance `1 / 16 > 0`, DFMS19 bound `9 / 16 < 1`.
private example :
    ∃ (A : QuantumOracleAlg (Fin 2) (Fin 16) Unit)
      (outX : Fin 2 × Fin 16 × Unit → Fin 2)
      (outZ : Fin 2 × Fin 16 × Unit → Fin 16)
      (pred : Fin 2 → Fin 16 → Fin 16 → Bool),
      A.queries = 1 ∧ ‖A.init‖ = 1 ∧
        (∀ x₀ : Fin 2,
          (𝔼 Θ : Fin 16, (if ∃ z : Fin 16, pred x₀ Θ z = true then (1 : ℝ) else 0)) ≤
            (1 : ℝ) / 16) ∧
        0 < (𝔼 H : Fin 2 → Fin 16,
          measureProb (A.run addStep H)
            (univ.filter fun p => pred (outX p) (H (outX p)) (outZ p) = true)) ∧
        (𝔼 H : Fin 2 → Fin 16,
          measureProb (A.run addStep H)
            (univ.filter fun p => pred (outX p) (H (outX p)) (outZ p) = true)) ≤
          ((2 * A.queries + 1 : ℕ) : ℝ) ^ 2 * ((1 : ℝ) / 16) ∧
        ((2 * A.queries + 1 : ℕ) : ℝ) ^ 2 * ((1 : ℝ) / 16) < 1 := by
  let A : QuantumOracleAlg (Fin 2) (Fin 16) Unit :=
    { queries := 1
      init := ket ((0 : Fin 2), (0 : Fin 16), ())
      unitary := fun _ => LinearIsometry.id }
  let outX : Fin 2 × Fin 16 × Unit → Fin 2 := Prod.fst
  let outZ : Fin 2 × Fin 16 × Unit → Fin 16 := fun (_, v, _) => v
  let pred : Fin 2 → Fin 16 → Fin 16 → Bool := fun _ θ z => decide (z = 0 ∧ θ = 0)
  have hsound : ∀ x₀ : Fin 2,
      (𝔼 Θ : Fin 16, (if ∃ z : Fin 16, pred x₀ Θ z = true then (1 : ℝ) else 0)) ≤
        (1 : ℝ) / 16 := by
    intro x₀
    have hsimp (Θ : Fin 16) :
        (if ∃ z : Fin 16, pred x₀ Θ z = true then (1 : ℝ) else 0) =
          if Θ = 0 then (1 : ℝ) else 0 := by
      have hiff : (∃ z : Fin 16, pred x₀ Θ z = true) ↔ Θ = 0 := by
        simp only [pred, decide_eq_true_eq, exists_and_right, exists_eq, true_and]
      simp only [hiff]
    simp_rw [hsimp, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte, Nat.cast_ofNat, le_refl]
  have hlhs_eq :
      (𝔼 H : Fin 2 → Fin 16,
        measureProb (A.run addStep H)
          (univ.filter fun p => pred (outX p) (H (outX p)) (outZ p) = true)) =
        (1 : ℝ) / 16 := by
    have hpt (H : Fin 2 → Fin 16) :
        measureProb (A.run addStep H)
            (univ.filter fun p => pred (outX p) (H (outX p)) (outZ p) = true) =
          if H 0 = 0 then (1 : ℝ) else 0 := by
      have hrun : A.run addStep H = ket ((0 : Fin 2), H 0, ()) := by
        change A.runAt addStep H 1 = _
        simp only [QuantumOracleAlg.runAt, runValue, A, LinearIsometry.id_apply,
          valueOracle_addStep_ket, zero_add]
      rw [hrun, measureProb_ket]
      simp only [outX, outZ, pred, mem_filter, mem_univ, true_and, decide_eq_true_eq, and_self]
    simp_rw [hpt, Fin.expect_univ_cons, Fin.cons_zero, Fintype.expect_const,
      Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte, Nat.cast_ofNat]
  have hbound := dfms19_fiat_shamir_soundness addStep A (norm_ket _) outX outZ pred
    (ε := (1 : ℝ) / 16) (fun x₀ => by convert hsound x₀)
  refine ⟨A, outX, outZ, pred, rfl, norm_ket _, hsound, ?_, hbound, ?_⟩
  · rw [hlhs_eq]
    norm_num
  · norm_num [A]

end Witness

end Cslib.Crypto.QROM
