/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Finite-control concrete budgets for single-stage word-input distinguishers

This module defines concrete single-stage finite-control admissibility (`WithinControlTimeUpTo`)
over `StageControlBudget` and `ComputesInControlTimeOn` for distinguishers receiving a unary
security parameter and an auxiliary bit string of bounded length `auxLen n`, together with budget
monotonicity, zero-state non-vacuity, uniform `IsPPT` schedule extraction, and
concrete-to-asymptotic recovery to `Game.Indistinguishable _ _ (IsPPT output)`.

## Main definitions

* `Cslib.Crypto.Game.WithinControlTimeUpTo`: concrete `StageControlBudget` admissibility on
  auxiliary inputs of length at most `auxLen n`.
* `Cslib.Crypto.Game.IsPolynomialStageSchedule`: uniform polynomial schedule of
  `StageControlBudget`s with constant tape and control-state counts and polynomially bounded step
  limits.

## Main results

* `Cslib.Crypto.Game.WithinControlTimeUpTo.mono`: componentwise budget monotonicity.
* `Cslib.Crypto.Game.not_withinControlTimeUpTo_zero_states`: zero control states reject every
  adversary.
* `Cslib.Crypto.Game.exists_withinControlTimeUpTo_of_isPPT`,
  `Cslib.Crypto.Game.exists_polyControlSchedule_of_isPPT`: every uniform `IsPPT` program realizes
  a polynomial `StageControlBudget` schedule with constant `(tapes, states)` when `auxLen` is
  polynomially bounded.
* `Cslib.Crypto.Game.indistinguishable_of_withinControlTimeUpTo`: concrete-to-asymptotic
  recovery from `WithinControlTimeUpTo` security to `Game.Indistinguishable _ _ (IsPPT output)`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Chapter 7.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Sections 3.1,
  3.11.
-/

public section

namespace Cslib.Crypto.Game

open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Concrete per-security-parameter finite-control and step admissibility for a single-stage
word-input adversary on all auxiliary inputs `aux : List Bool` of length at most `auxLen n`.

Under pointwise `Game.IndistinguishableWithin`, `b : StageControlBudget` is quantified separately
for each `n`, and in `Turing.MultiTapeMachine` transition tables scale as
`Θ(states * 3 ^ (tapes + 1))` (exponential in `tapes`). Non-uniform hardwired machines are
therefore ruled out only along uniform schedules with constant `(tapes, states)`
(`IsPolynomialStageSchedule`) or when the error bound `ε n b` scales with actual machine
description size (at least `b.states * 3 ^ b.tapes + b.steps`). -/
@[expose] def WithinControlTimeUpTo {β : Type} (output : β ↪ List Bool) (auxLen : ℕ → ℕ)
    (n : ℕ) (b : StageControlBudget) (adversary : ℕ → List Bool → ProbComp β) : Prop :=
  ∃ T₀ : ℕ × List Bool → ℕ,
    (∀ aux : List Bool, aux.length ≤ auxLen n → T₀ (n, aux) ≤ b.steps) ∧
    ComputesInControlTimeOn (encProd encUnary encBits) output b.tapes b.states T₀
      (fun x => adversary x.1 x.2)

/-- Enlarging the `StageControlBudget` componentwise preserves `WithinControlTimeUpTo`. -/
theorem WithinControlTimeUpTo.mono {β : Type} {output : β ↪ List Bool} {auxLen : ℕ → ℕ}
    {n : ℕ} {b₁ b₂ : StageControlBudget} {adversary : ℕ → List Bool → ProbComp β}
    (h : WithinControlTimeUpTo output auxLen n b₁ adversary) (hle : b₁.Le b₂) :
    WithinControlTimeUpTo output auxLen n b₂ adversary := by
  obtain ⟨T₀, hsteps, hctrl⟩ := h
  exact ⟨T₀, fun aux haux => (hsteps aux haux).trans hle.2.2,
    hctrl.mono hle.1 hle.2.1 fun _ => le_rfl⟩

/-- Zero control states cannot satisfy `WithinControlTimeUpTo`. -/
theorem not_withinControlTimeUpTo_zero_states {β : Type} {output : β ↪ List Bool}
    {auxLen : ℕ → ℕ} {n tapes steps : ℕ} {adversary : ℕ → List Bool → ProbComp β} :
    ¬ WithinControlTimeUpTo output auxLen n ⟨tapes, 0, steps⟩ adversary := by
  rintro ⟨_, _, hctrl⟩
  exact not_computesInControlTimeOn_zero_states hctrl

/-- A schedule `budget : ℕ → StageControlBudget` is polynomial when its finite-control machine
dimensions `(tapes, states)` stay constant across `n` and its step budget grows at most
polynomially in `n`. -/
structure IsPolynomialStageSchedule (budget : ℕ → StageControlBudget) : Prop where
  /-- Work-tape count is constant across `n`. -/
  tapes_const : ∀ n, (budget n).tapes = (budget 0).tapes
  /-- Control-state cardinality is constant across `n`. -/
  states_const : ∀ n, (budget n).states = (budget 0).states
  /-- Step limit grows polynomially in `n`. -/
  steps_poly : PolynomiallyBounded fun n => (budget n).steps

/-- Every uniform strict-PPT program `adversary : ℕ → List Bool → ProbComp β` admits fixed
machine dimensions `(tapes, states)` and a polynomially bounded step schedule realizing
`WithinControlTimeUpTo output auxLen n` whenever `auxLen` is polynomially bounded. -/
theorem exists_withinControlTimeUpTo_of_isPPT {β : Type} {output : β ↪ List Bool}
    {auxLen : ℕ → ℕ} {adversary : ℕ → List Bool → ProbComp β}
    (hadv : IsPPT output adversary) (hℓ : PolynomiallyBounded auxLen) :
    ∃ tapes states : ℕ, ∃ T : ℕ → ℕ, PolynomiallyBounded T ∧
      ∀ n, WithinControlTimeUpTo output auxLen n ⟨tapes, states, T n⟩ adversary := by
  obtain ⟨t, ht, k, State, hfinite, machine, hm⟩ :=
    isPPT_iff_exists_polyBounded_computesInTime.mp hadv
  obtain ⟨c, d, hle⟩ := ht.exists_le
  let T : ℕ → ℕ := fun n => c * (n + auxLen n + 1) ^ d
  have hT : PolynomiallyBounded T :=
    (PolynomiallyBounded.const c).mul (((PolynomiallyBounded.id.add hℓ).add (.const 1)).pow d)
  let T₀ : ℕ × List Bool → ℕ := fun x => t x.1 x.2.length
  have hcomp :
      ComputesInControlTimeOn (encProd encUnary encBits) output k (Nat.card State) T₀
        (fun x => adversary x.1 x.2) :=
    ⟨k, State, hfinite, machine, k.le_refl, le_rfl, fun a => hm a⟩
  refine ⟨k, Nat.card State, T, hT, fun n => ⟨T₀, fun aux haux => ?_, hcomp⟩⟩
  exact (hle (n, aux.length)).trans
    (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d))

/-- Every uniform strict-PPT program admits an `IsPolynomialStageSchedule` realizing
`WithinControlTimeUpTo output auxLen` whenever `auxLen` is polynomially bounded. -/
theorem exists_polyControlSchedule_of_isPPT {β : Type} {output : β ↪ List Bool}
    {auxLen : ℕ → ℕ} {adversary : ℕ → List Bool → ProbComp β}
    (hadv : IsPPT output adversary) (hℓ : PolynomiallyBounded auxLen) :
    ∃ budget : ℕ → StageControlBudget, IsPolynomialStageSchedule budget ∧
      ∀ n, WithinControlTimeUpTo output auxLen n (budget n) adversary := by
  obtain ⟨tapes, states, T, hT, hw⟩ := exists_withinControlTimeUpTo_of_isPPT hadv hℓ
  exact ⟨fun n => ⟨tapes, states, T n⟩, ⟨fun _ => rfl, fun _ => rfl, hT⟩, hw⟩

/-- Concrete-to-asymptotic recovery for single-stage finite-control games: concrete
`WithinControlTimeUpTo` security recovers asymptotic `Game.Indistinguishable _ _ (IsPPT output)`
whenever `auxLen` is polynomially bounded and the finite error is negligible along every
`IsPolynomialStageSchedule`. -/
theorem indistinguishable_of_withinControlTimeUpTo {β : Type} {output : β ↪ List Bool}
    {auxLen : ℕ → ℕ} {game1 game2 : (ℕ → List Bool → ProbComp β) → ℕ → Game}
    {ε : ℕ → StageControlBudget → ℝ≥0}
    (hℓ : PolynomiallyBounded auxLen)
    (h : IndistinguishableWithin game1 game2 (WithinControlTimeUpTo output auxLen) ε)
    (hneg : ∀ budget : ℕ → StageControlBudget, IsPolynomialStageSchedule budget →
      Negligible fun n => ε n (budget n)) :
    Indistinguishable game1 game2 (IsPPT output) :=
  h.indistinguishable IsPolynomialStageSchedule
    (fun _ hadv =>
      let ⟨budget, hpoly, hw⟩ := exists_polyControlSchedule_of_isPPT hadv hℓ
      ⟨budget, hpoly, Filter.Eventually.of_forall hw⟩)
    hneg

end Cslib.Crypto.Game
