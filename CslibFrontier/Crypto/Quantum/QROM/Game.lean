/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Quantum.QROM.O2HCore

/-!
# Canonical `Game` Wrapper and `Game.advantage` O2H Bridges for the QROM

This module connects sequential unitary quantum oracle executions
(`Cslib.Crypto.QROM.QuantumOracleAlg`) to the library's canonical Boolean security game type
`Cslib.Crypto.Game` (`PMF Bool`) and its distinguishing advantage `Game.advantage : ℝ≥0`:

* `quantumRunGame`: measures the final computational-basis state of `A.run step H` via
  `Cslib.Quantum.measure` and tests membership in a final acceptance set `acc`.
* `coe_succProbability_quantumRunGame` and `coe_succProbability_bind_quantumRunGame`: identify
  the real-valued game success probabilities with `measureProb` and its `μ`-expectation.
* `advantage_quantumGame_le_of_semiclassical_o2h` and `advantage_quantumGame_le_of_standard_o2h`:
  lift `O2HCore.o2h_semiclassical_standard` and `O2HCore.o2h_standard` directly into canonical
  `Game.advantage` (`ℝ≥0`) inequalities.

## Main definitions

* `Cslib.Crypto.QROM.quantumRunGame`: Born-rule Boolean `Game` of a `QuantumOracleAlg`.

## Main results

* `Cslib.Crypto.QROM.coe_succProbability_quantumRunGame`,
  `Cslib.Crypto.QROM.coe_succProbability_bind_quantumRunGame`: exact `measureProb` evaluation of
  quantum games.
* `Cslib.Crypto.QROM.advantage_quantumGame_le_of_semiclassical_o2h`,
  `Cslib.Crypto.QROM.advantage_quantumGame_le_of_standard_o2h`: canonical `Game.advantage` lifts
  of semi-classical and standard O2H.
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib.Quantum Cslib.Crypto Cslib.Probability
open scoped BigOperators ENNReal NNReal

variable {Ω Z ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]

/-- Canonical Boolean security `Game` (`PMF Bool`) obtained by running a sequential unitary
quantum oracle algorithm `A` against `H`, measuring its final state in the computational basis via
`Cslib.Quantum.measure`, and testing membership in `acc`. Returns `PMF.pure false` when
`‖A.init‖ ≠ 1`. -/
@[expose] noncomputable def quantumRunGame [DecidableEq ι] [DecidableEq V] [DecidableEq W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W)) : Game :=
  if h : ‖A.init‖ = 1 then
    (Cslib.Quantum.measure (A.run step H) ((A.norm_run step H).trans h)).map
      (fun p => decide (p ∈ acc))
  else
    PMF.pure false

/-- For a unit initial state, the real-valued success probability of `quantumRunGame` equals
`measureProb (A.run step H) acc`. -/
theorem coe_succProbability_quantumRunGame [DecidableEq ι] [DecidableEq V] [DecidableEq W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ = 1) (H : ι → α)
    (acc : Finset (ι × V × W)) :
    (Game.succProbability (quantumRunGame step A H acc) : ℝ) =
      measureProb (A.run step H) acc := by
  have hrun : ‖A.run step H‖ = 1 := (A.norm_run step H).trans hinit
  have hmap : (quantumRunGame step A H acc) true =
      (Cslib.Quantum.measure (A.run step H) hrun).toOuterMeasure (acc : Set (ι × V × W)) := by
    rw [quantumRunGame, dite_eq_left_of_eq_true (eq_true hinit), PMF.map_apply,
      PMF.toOuterMeasure_apply]
    refine tsum_congr fun p => ?_
    by_cases hp : p ∈ acc <;> simp [Set.indicator, hp]
  rw [Game.coe_succProbability, hmap, Cslib.Quantum.measure_toOuterMeasure_apply,
    ENNReal.toReal_ofReal (measureProb_nonneg _ _)]

/-- When `A` makes `0` oracle queries, `quantumRunGame` is independent of the oracle table. -/
theorem quantumRunGame_eq_of_queries_zero [DecidableEq ι] [DecidableEq V] [DecidableEq W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hq : A.queries = 0) (G H : ι → α)
    (acc : Finset (ι × V × W)) :
    quantumRunGame step A G acc = quantumRunGame step A H acc := by
  simp only [quantumRunGame, QuantumOracleAlg.run, QuantumOracleAlg.runAt, hq, runValue]

/-- Real-valued success probability of a `μ`-averaged `quantumRunGame`. -/
theorem coe_succProbability_bind_quantumRunGame [Fintype Ω]
    [DecidableEq ι] [DecidableEq V] [DecidableEq W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (G : Ω → ι → α) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W))
    (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ = 1) :
    (Game.succProbability
      (μ.bind fun ω => quantumRunGame step (A (z ω)) (G ω) (acc (z ω))) : ℝ) =
      ∑ ω : Ω, (μ ω).toReal * measureProb ((A (z ω)).run step (G ω)) (acc (z ω)) := by
  rw [Game.coe_succProbability, Cslib.Probability.PMF.bind_apply_toReal]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hmem : ω ∈ μ.support
  · rw [← Game.coe_succProbability, coe_succProbability_quantumRunGame _ _ (hinit ω hmem)]
  · have h0 : μ ω = 0 := by simpa [PMF.mem_support_iff] using hmem
    simp [h0]

/-- **Semi-classical O2H lifted to canonical `Game.advantage` (`ℝ≥0`)**:
reprogramming `H ω` to `G ω` on `S ω` changes the distinguishing advantage of `q`-query
sequential unitary algorithms by at most `2 * √(q * E_μ[P_find])`. -/
theorem advantage_quantumGame_le_of_semiclassical_o2h [Fintype Ω]
    [DecidableEq ι] [DecidableEq V] [DecidableEq W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (G H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (q : ℕ)
    (hq : ∀ ω ∈ μ.support, (A (z ω)).queries ≤ q)
    (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ = 1)
    (hagree : ∀ ω ∈ μ.support, ∀ i ∉ S ω, G ω i = H ω i) :
    (Game.advantage
      (μ.bind fun ω => quantumRunGame step (A (z ω)) (G ω) (acc (z ω)))
      (μ.bind fun ω => quantumRunGame step (A (z ω)) (H ω) (acc (z ω))) : ℝ) ≤
      2 * Real.sqrt ((q : ℝ) *
        ∑ ω : Ω, (μ ω).toReal * semiClassicalFindProb step (A (z ω)) (H ω) (S ω)) := by
  rw [Game.coe_advantage, coe_succProbability_bind_quantumRunGame step μ G z A acc hinit,
    coe_succProbability_bind_quantumRunGame step μ H z A acc hinit]
  exact o2h_semiclassical_standard step μ G H S z A acc q hq
    (fun ω hω => (hinit ω hω).le) hagree

/-- **Standard O2H lifted to canonical `Game.advantage` (`ℝ≥0`)**:
reprogramming `H ω` to `G ω` on `S ω` changes the distinguishing advantage of `q`-query
sequential unitary algorithms by at most `2 * q * √(E_μ[extractProb])`. -/
theorem advantage_quantumGame_le_of_standard_o2h [Fintype Ω]
    [DecidableEq ι] [DecidableEq V] [DecidableEq W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (G H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (q : ℕ)
    (hq : ∀ ω ∈ μ.support, (A (z ω)).queries ≤ q)
    (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ = 1)
    (hagree : ∀ ω ∈ μ.support, ∀ i ∉ S ω, G ω i = H ω i) :
    (Game.advantage
      (μ.bind fun ω => quantumRunGame step (A (z ω)) (G ω) (acc (z ω)))
      (μ.bind fun ω => quantumRunGame step (A (z ω)) (H ω) (acc (z ω))) : ℝ) ≤
      2 * (q : ℝ) *
        Real.sqrt (∑ ω : Ω, (μ ω).toReal * extractProb step (A (z ω)) (H ω) (S ω)) := by
  rw [Game.coe_advantage, coe_succProbability_bind_quantumRunGame step μ G z A acc hinit,
    coe_succProbability_bind_quantumRunGame step μ H z A acc hinit]
  exact o2h_standard step μ G H S z A acc q hq
    (fun ω hω => (hinit ω hω).le) hagree

end Cslib.Crypto.QROM
