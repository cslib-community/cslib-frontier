/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime
public import CslibFrontier.Crypto.Computational.TwoStage
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Finite-control concrete budgets for two-stage adversaries

This module defines finite-control concrete resource budgets (`TwoStageControlBudget`,
`TwoStageControlWithin`) over `Cslib.Crypto.TwoStage` adversaries and connects them uniformly to
asymptotic `TwoStage.IsPPT` security via `twoStage_exists_polyControlSchedule` and
`twoStage_indistinguishable_of_controlWithin`.

## Main definitions

* `Cslib.Crypto.TwoStageControlBudget`, `Cslib.Crypto.TwoStageControlBudget.Le`,
  `Cslib.Crypto.TwoStageControlBudget.IsPolynomial`: paired single-stage (`choose`) and
  polynomial-in-input-length (`guess`) finite-control budgets, ordering, and polynomial schedule
  families.
* `Cslib.Crypto.TwoStageControlWithin`: concrete finite-control admissibility predicate for
  two-stage adversary families at security parameter `k`.

## Main results

* `Cslib.Crypto.TwoStageControlWithin.mono`: componentwise monotonicity in the control budget.
* `Cslib.Crypto.not_twoStageControlWithin_choose_zero_states`,
  `Cslib.Crypto.not_twoStageControlWithin_guess_zero_states`: zero control states reject any
  adversary.
* `Cslib.Crypto.twoStage_exists_polyControlSchedule`: every `TwoStage.IsPPT` adversary with
  `Unit` first input admits a polynomial `TwoStageControlBudget` schedule.
* `Cslib.Crypto.twoStage_indistinguishable_of_controlWithin`: finite-to-asymptotic recovery from
  `TwoStageControlWithin` security to `Game.Indistinguishable _ _ (TwoStage.IsPPT ...)`.

## References

* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012]
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Sections 3.1,
  3.11.
-/

public section

namespace Cslib.Crypto

open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Combined finite-control budget for a two-stage adversary. -/
structure TwoStageControlBudget where
  /-- Stage-1 (`choose`) finite-control and step budget. -/
  choose : StageControlBudget
  /-- Stage-2 (`guess`) finite-control and polynomial-in-input-length budget. -/
  guess : PolyControlBudget
  deriving DecidableEq

/-- Componentwise ordering on two-stage finite-control budgets. -/
@[expose] def TwoStageControlBudget.Le (a b : TwoStageControlBudget) : Prop :=
  a.choose.Le b.choose ∧ a.guess.Le b.guess

/-- Finite-control admissibility for a uniform two-stage adversary `A : ℕ → TwoStage I₁ O₁ I₂ O σ`
at parameter `k` under budget `budget : TwoStageControlBudget`: stage 1 halts on `(k, i₁)` within
`budget.choose.steps` steps with at most `budget.choose.tapes` tapes and `budget.choose.states`
control states; stage 2 halts within `budget.guess.eval |(k, state, i₂)|` steps with at most
`budget.guess.tapes` tapes and `budget.guess.states` control states. -/
@[expose] def TwoStageControlWithin {I₁ O₁ I₂ O σ : Type} (encI₁ : I₁ ↪ List Bool)
    (encO₁ : O₁ ↪ List Bool) (encI₂ : I₂ ↪ List Bool) (encO : O ↪ List Bool) (encσ : σ ↪ List Bool)
    (k : ℕ) (budget : TwoStageControlBudget) (A : ℕ → TwoStage I₁ O₁ I₂ O σ) : Prop :=
  (∃ T₁ : ℕ × I₁ → ℕ, (∀ i₁, T₁ (k, i₁) ≤ budget.choose.steps) ∧
      ComputesInControlTimeOn (encProd encUnary encI₁) (encProd encO₁ encσ)
        budget.choose.tapes budget.choose.states T₁ (fun x => (A x.1).choose x.2)) ∧
    (∃ T₂ : ℕ × σ × I₂ → ℕ,
      (∀ x, T₂ x ≤ budget.guess.eval (encProd encUnary (encProd encσ encI₂) x).length) ∧
      ComputesInControlTimeOn (encProd encUnary (encProd encσ encI₂)) encO
        budget.guess.tapes budget.guess.states T₂
        (fun ⟨n, state, input⟩ => (A n).guess state input))

/-- Zero stage-1 control states cannot satisfy `TwoStageControlWithin`. -/
theorem not_twoStageControlWithin_choose_zero_states {I₁ O₁ I₂ O σ : Type}
    {encI₁ : I₁ ↪ List Bool} {encO₁ : O₁ ↪ List Bool} {encI₂ : I₂ ↪ List Bool}
    {encO : O ↪ List Bool} {encσ : σ ↪ List Bool} (k : ℕ) (chooseTapes chooseSteps : ℕ)
    (guess : PolyControlBudget) (A : ℕ → TwoStage I₁ O₁ I₂ O σ) :
    ¬ TwoStageControlWithin encI₁ encO₁ encI₂ encO encσ k
      ⟨⟨chooseTapes, 0, chooseSteps⟩, guess⟩ A := by
  rintro ⟨⟨_, _, hctrl⟩, _⟩
  exact not_computesInControlTimeOn_zero_states hctrl

/-- Zero stage-2 control states cannot satisfy `TwoStageControlWithin`. -/
theorem not_twoStageControlWithin_guess_zero_states {I₁ O₁ I₂ O σ : Type}
    {encI₁ : I₁ ↪ List Bool} {encO₁ : O₁ ↪ List Bool} {encI₂ : I₂ ↪ List Bool}
    {encO : O ↪ List Bool} {encσ : σ ↪ List Bool} (k : ℕ) (choose : StageControlBudget)
    (guessTapes guessCoeff guessDegree : ℕ) (A : ℕ → TwoStage I₁ O₁ I₂ O σ) :
    ¬ TwoStageControlWithin encI₁ encO₁ encI₂ encO encσ k
      ⟨choose, ⟨guessTapes, 0, guessCoeff, guessDegree⟩⟩ A := by
  rintro ⟨_, ⟨_, _, hctrl⟩⟩
  exact not_computesInControlTimeOn_zero_states hctrl

/-- Monotonicity of `TwoStageControlWithin` under componentwise budget enlargement. -/
theorem TwoStageControlWithin.mono {I₁ O₁ I₂ O σ : Type} {encI₁ : I₁ ↪ List Bool}
    {encO₁ : O₁ ↪ List Bool} {encI₂ : I₂ ↪ List Bool} {encO : O ↪ List Bool}
    {encσ : σ ↪ List Bool} {k : ℕ} {b₁ b₂ : TwoStageControlBudget}
    {A : ℕ → TwoStage I₁ O₁ I₂ O σ}
    (h : TwoStageControlWithin encI₁ encO₁ encI₂ encO encσ k b₁ A)
    (hle : b₁.Le b₂) :
    TwoStageControlWithin encI₁ encO₁ encI₂ encO encσ k b₂ A := by
  rcases h with ⟨⟨T₁, hT₁, hc₁⟩, ⟨T₂, hT₂, hc₂⟩⟩
  refine ⟨⟨T₁, fun i => (hT₁ i).trans hle.1.2.2,
      hc₁.mono hle.1.1 hle.1.2.1 fun _ => le_rfl⟩,
    ⟨T₂, fun x => (hT₂ x).trans ?_, hc₂.mono hle.2.1 hle.2.2.1 fun _ => le_rfl⟩⟩
  exact Nat.mul_le_mul hle.2.2.2.1 (Nat.pow_le_pow_right (Nat.succ_pos _) hle.2.2.2.2)

/-- A family `budget : ℕ → TwoStageControlBudget` is polynomial when its finite-control machine
dimensions `(choose.tapes, choose.states, guess.tapes, guess.states)` and stage-2 polynomial
parameters stay fixed uniformly across `k`, while stage-1 steps grow at most polynomially in `k`.
-/
structure TwoStageControlBudget.IsPolynomial (budget : ℕ → TwoStageControlBudget) :
    Prop where
  /-- Stage-1 tape count is constant across `k`. -/
  chooseTapes_const : ∀ k, (budget k).choose.tapes = (budget 0).choose.tapes
  /-- Stage-1 control state count is constant across `k`. -/
  chooseStates_const : ∀ k, (budget k).choose.states = (budget 0).choose.states
  /-- Stage-1 step budget grows polynomially in `k`. -/
  chooseSteps_poly : PolynomiallyBounded fun k => (budget k).choose.steps
  /-- Stage-2 polynomial control budget is constant across `k`. -/
  guess_const : ∀ k, (budget k).guess = (budget 0).guess

/-- Every uniform strict-PPT `TwoStage` adversary whose stage-1 input is `Unit` induces a
polynomial `TwoStageControlBudget` schedule matching the fixed `MultiTapePTM` dimensions of its
underlying `IsPPTOn` realizations. -/
theorem twoStage_exists_polyControlSchedule {O₁ I₂ O σ : Type}
    {encO₁ : O₁ ↪ List Bool} {encI₂ : I₂ ↪ List Bool} {encO : O ↪ List Bool}
    {encσ : σ ↪ List Bool} {A : ℕ → TwoStage Unit O₁ I₂ O σ}
    (hA : TwoStage.IsPPT encUnit encO₁ encI₂ encO encσ A) :
    ∃ budget : ℕ → TwoStageControlBudget,
      TwoStageControlBudget.IsPolynomial budget ∧
      ∀ k, TwoStageControlWithin encUnit encO₁ encI₂ encO encσ k (budget k) A := by
  obtain ⟨T₁, hpoly₁, k₁, S₁, fin₁, m₁, hm₁⟩ :=
    isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA.choose
  obtain ⟨T₂, hpoly₂, k₂, S₂, fin₂, m₂, hm₂⟩ :=
    isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA.guess
  obtain ⟨c₁, d₁, hle₁⟩ := hpoly₁.exists_le
  obtain ⟨c₂, d₂, hle₂⟩ := hpoly₂.exists_le
  let steps₁ : ℕ → ℕ := fun k => c₁ * ((encProd encUnary encUnit (k, ())).length + 1) ^ d₁
  let budget : ℕ → TwoStageControlBudget := fun k =>
    ⟨⟨k₁, Nat.card S₁, steps₁ k⟩, ⟨k₂, Nat.card S₂, c₂, d₂⟩⟩
  have hsteps : PolynomiallyBounded steps₁ := by
    refine polynomiallyBounded_iff_le.mpr ⟨c₁ * 2 ^ d₁, d₁, fun k => ?_⟩
    have hlen : (encProd encUnary encUnit (k, ())).length + 1 ≤ 2 * (k + 1) := by
      simp only [length_encProd, encUnary_apply, List.length_replicate,
        show (encUnit ()).length = 0 from rfl]
      omega
    calc
      steps₁ k ≤ c₁ * (2 * (k + 1)) ^ d₁ :=
        Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left hlen d₁)
      _ = c₁ * 2 ^ d₁ * (k + 1) ^ d₁ := by rw [mul_pow, mul_assoc]
  refine ⟨budget, ⟨fun _ => rfl, fun _ => rfl, hsteps, fun _ => rfl⟩, fun k => ?_⟩
  refine ⟨⟨T₁, fun _ => hle₁ (k, ()), ⟨k₁, S₁, fin₁, m₁, le_rfl, le_rfl, hm₁⟩⟩,
    ⟨T₂, hle₂, ⟨k₂, S₂, fin₂, m₂, le_rfl, le_rfl, hm₂⟩⟩⟩

/-- General concrete-to-asymptotic bridge for two-stage finite-control games: concrete
`TwoStageControlWithin` security recovers asymptotic `TwoStage.IsPPT` indistinguishability
whenever the finite error is negligible along every `TwoStageControlBudget.IsPolynomial` schedule.
-/
theorem twoStage_indistinguishable_of_controlWithin {O₁ I₂ O σ : Type}
    {encO₁ : O₁ ↪ List Bool} {encI₂ : I₂ ↪ List Bool} {encO : O ↪ List Bool}
    {encσ : σ ↪ List Bool}
    {game1 game2 : (ℕ → TwoStage Unit O₁ I₂ O σ) → ℕ → Game}
    {ε : ℕ → TwoStageControlBudget → ℝ≥0}
    (h : Game.IndistinguishableWithin game1 game2
      (TwoStageControlWithin encUnit encO₁ encI₂ encO encσ) ε)
    (hneg : ∀ budget : ℕ → TwoStageControlBudget, TwoStageControlBudget.IsPolynomial budget →
      Negligible fun k => ε k (budget k)) :
    Game.Indistinguishable game1 game2 (TwoStage.IsPPT encUnit encO₁ encI₂ encO encσ) :=
  h.indistinguishable TwoStageControlBudget.IsPolynomial
    (fun _ hA =>
      let ⟨budget, hpoly, hwithin⟩ := twoStage_exists_polyControlSchedule hA
      ⟨budget, hpoly, Filter.Eventually.of_forall hwithin⟩)
    hneg

end Cslib.Crypto
