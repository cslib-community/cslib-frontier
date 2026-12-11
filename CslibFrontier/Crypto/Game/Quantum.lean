/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Uniform
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing

/-!
# Concrete game bounds for native uniform quantum oracle circuits

The existing resource-indexed game API applies to uniform quantum oracle-circuit families with
separate qubit, elementary-gate, query and exact encoded-description budgets, and two-outcome
POVM measurements (`POVM.measureDensity`) bridge `Game.advantage` directly to `traceDistance`
(`advantage_measureDensity_le_traceDistance`, `advantage_measureDensity_helstromPOVM`). Native
generation supplies polynomial schedules for all classical input lengths up to a polynomial bound.
A concrete error negligible along every componentwise polynomial schedule therefore gives asymptotic
indistinguishability for every such family. This reuses the existing concrete-to-asymptotic and
POVM/trace-distance interfaces without introducing a new game or advantage notion.

The games remain parameters. A caller must show that its experiment executes the supplied family
on input lengths within the declared bound and establishes the concrete security premise. These
bridges do not add quantum-advice quantifiers, sample a random oracle or certify interactive QROM
security. They are original infrastructure; no protocol security result is asserted here.

## Main definitions

* `Cslib.Crypto.Game.WithinOracleCircuits`: all permitted input lengths fit each resource budget.

## Main results

* `Cslib.Crypto.Game.Indistinguishable.of_uniformOracleCircuits`: concrete-to-asymptotic transfer.
* `Cslib.Crypto.Game.Indistinguishable.of_succ_uniformOracleCircuits`: the one-sided version.
* `Cslib.Crypto.Game.coe_advantage_measureDensity_eq`: `Game.advantage` of two-outcome POVM
  readouts expressed as `|M.densityProb ρ true - M.densityProb σ true|`.
* `Cslib.Crypto.Game.advantage_measureDensity_le_traceDistance`: every two-outcome POVM has
  `Game.advantage` bounded above by the trace distance.
* `Cslib.Crypto.Game.advantage_measureDensity_helstromPOVM`: `helstromPOVM` attains `Game.advantage`
  equal to the trace distance.
-/

public section

namespace Cslib.Crypto.Game

open Quantum
open scoped NNReal

/-- Every generated circuit for a classical input of length at most `inputLength n` respects the
four budgets. The description coordinate is the exact length of `encOracleCircuitDescription`.
The experiment using the family must separately respect this input-length bound. Static generator
code and offline generation time/workspace are not part of these online circuit budgets. -/
@[expose] def WithinOracleCircuits (inputLength : ℕ → ℕ) (n : ℕ)
    (budget : OracleCircuit.Resources) (family : UniformOracleCircuitFamily) : Prop :=
  ∀ ℓ ≤ inputLength n, (family.description n ℓ).instructions.Within
    (family.description n ℓ).width
    (encOracleCircuitDescription (family.description n ℓ)).length budget

/-- Concrete bounds negligible for every polynomial qubit, gate, query and generated-description
schedule yield asymptotic indistinguishability for all native uniform families. Auxiliary lengths
may be bounded by any polynomially bounded function; that bound need not itself be computable. -/
theorem Indistinguishable.of_uniformOracleCircuits {inputLength : ℕ → ℕ}
    (hinput : PolynomiallyBounded inputLength)
    {game₁ game₂ : UniformOracleCircuitFamily → ℕ → Game}
    {ε : ℕ → OracleCircuit.Resources → ℝ≥0}
    (h : IndistinguishableWithin game₁ game₂ (WithinOracleCircuits inputLength) ε)
    (hneg : ∀ qubits gates queries descriptionBits : ℕ → ℕ,
      PolynomiallyBounded qubits → PolynomiallyBounded gates → PolynomiallyBounded queries →
      PolynomiallyBounded descriptionBits →
      Negligible (fun n => ε n ⟨qubits n, gates n, queries n, descriptionBits n⟩)) :
    Indistinguishable game₁ game₂ (fun _ => True) := by
  refine h.indistinguishable (fun r => PolynomiallyBounded (fun n => (r n).qubits) ∧
    PolynomiallyBounded (fun n => (r n).gates) ∧
    PolynomiallyBounded (fun n => (r n).queries) ∧
    PolynomiallyBounded (fun n => (r n).descriptionBits)) ?_ ?_
  · intro family _
    obtain ⟨B, _, hB, hbound⟩ := family.exists_computable_resource_bound hinput
    refine ⟨fun n => ⟨B n, B n, B n, B n⟩, ⟨hB, hB, hB, hB⟩,
      Filter.Eventually.of_forall fun n ℓ hℓ => ?_⟩
    have hdesc := hbound n ℓ hℓ
    have htotal := (family.description n ℓ).width_add_length_le_encoding_length.trans hdesc
    have hcounts := (family.description n ℓ).instructions.gateCount_add_queryCount
    change _ ≤ B n ∧ _ ≤ B n ∧ _ ≤ B n ∧ _ ≤ B n
    omega
  · exact fun r ⟨hq, hg, hqr, hd⟩ => hneg _ _ _ _ hq hg hqr hd

/-- A concrete success bound along independent polynomial resource schedules yields asymptotic
indistinguishability from failure, using the existing success/advantage equivalence. -/
theorem Indistinguishable.of_succ_uniformOracleCircuits {inputLength : ℕ → ℕ}
    (hinput : PolynomiallyBounded inputLength)
    {game : UniformOracleCircuitFamily → ℕ → Game}
    {ε : ℕ → OracleCircuit.Resources → ℝ≥0}
    (h : SuccWithin game (WithinOracleCircuits inputLength) ε)
    (hneg : ∀ qubits gates queries descriptionBits : ℕ → ℕ,
      PolynomiallyBounded qubits → PolynomiallyBounded gates → PolynomiallyBounded queries →
      PolynomiallyBounded descriptionBits →
      Negligible (fun n => ε n ⟨qubits n, gates n, queries n, descriptionBits n⟩)) :
    Indistinguishable game (fun _ _ => PMF.pure false) (fun _ => True) :=
  of_uniformOracleCircuits hinput ((indistinguishableWithin_pure_false_iff _ _ _).mpr h) hneg

/-- Expresses the `Game.advantage` of measuring two density matrices with a two-outcome POVM
as the probability gap on outcome `true`. -/
theorem coe_advantage_measureDensity_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : POVM Bool ι) {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    (advantage (M.measureDensity ρ hρ) (M.measureDensity σ hσ) : ℝ) =
      |M.densityProb ρ true - M.densityProb σ true| := by
  rw [coe_advantage, coe_succProbability, coe_succProbability,
    M.measureDensity_apply, M.measureDensity_apply,
    ENNReal.toReal_ofReal (M.densityProb_nonneg hρ.posSemidef true),
    ENNReal.toReal_ofReal (M.densityProb_nonneg hσ.posSemidef true)]

/-- Any two-outcome POVM distinguishes two quantum states with `Game.advantage` at most their
trace distance. -/
theorem advantage_measureDensity_le_traceDistance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : POVM Bool ι) {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    (advantage (M.measureDensity ρ hρ) (M.measureDensity σ hσ) : ℝ) ≤ traceDistance ρ σ := by
  rw [coe_advantage_measureDensity_eq]
  simpa only [Finset.sum_singleton] using
    M.abs_sum_densityProb_sub_le_traceDistance {true} hρ hσ

section
open scoped ComplexOrder

/-- The Helstrom measurement attains `Game.advantage` equal to `traceDistance ρ σ`. -/
theorem advantage_measureDensity_helstromPOVM {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    let hΔ := hρ.posSemidef.isHermitian.sub hσ.posSemidef.isHermitian
    (advantage ((helstromPOVM hΔ).measureDensity ρ hρ)
        ((helstromPOVM hΔ).measureDensity σ hσ) : ℝ) =
      traceDistance ρ σ := by
  intro hΔ
  rw [coe_advantage_measureDensity_eq]
  have hsum_ρ := (helstromPOVM hΔ).sum_densityProb ρ
  have hsum_σ := (helstromPOVM hΔ).sum_densityProb σ
  rw [Fintype.sum_bool, hρ.trace_eq_one, Complex.one_re] at hsum_ρ
  rw [Fintype.sum_bool, hσ.trace_eq_one, Complex.one_re] at hsum_σ
  have hfalse := helstromPOVM_densityProb_sub_false hΔ (by rw [hρ.trace_eq_one, hσ.trace_eq_one])
  have htrue : (helstromPOVM hΔ).densityProb ρ true - (helstromPOVM hΔ).densityProb σ true =
      -traceDistance ρ σ := by linarith
  rw [htrue, abs_neg, abs_of_nonneg (traceDistance_nonneg ρ σ)]

end

end Cslib.Crypto.Game
