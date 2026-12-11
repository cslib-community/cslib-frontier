/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Time

/-!
# Finite-control explicit-time probabilistic realizations

`Cslib.Probability.ComputesInControlTimeOn input output tapes states t program` refines
`ComputesInTimeOn` (`CslibFrontier.Computability.Probabilistic.Time`) by explicitly bounding both
the tape count `k ≤ tapes` and the control-state cardinality `Nat.card State ≤ states` of the
halting fair-coin Turing machine realizing `program`.

Unlike language/promise decision classes such as `Turing.MultiTapePTM.DecidesByMajorityInTime`,
`SolvesPromiseWithBoundedErrorInTime`, or `DecidesWithBoundedErrorInTime` (which accept or reject
encoded Boolean languages within an error/majority bound and leave tapes and control states
unbounded), `ComputesInControlTimeOn` matches the exact output distribution
`(ProbComp.eval (program a)).map output` across all inputs `a` while enforcing finite control
bounds `(tapes, states)`.

## Main definitions

* `Cslib.Probability.StageControlBudget`, `Cslib.Probability.StageControlBudget.Le`,
  `Cslib.Probability.StageControlBudget.IsPolynomial`: single-stage finite-control budget
  `(tapes, states, steps)`, componentwise ordering, and polynomial schedule families with constant
  tape and control-state counts and polynomially bounded step limits.
* `Cslib.Probability.PolyControlBudget`, `Cslib.Probability.PolyControlBudget.eval`,
  `Cslib.Probability.PolyControlBudget.Le`: polynomial-in-input-length finite-control budget
  `(tapes, states, coeff, degree)` and componentwise ordering.
* `Cslib.Probability.ComputesInControlTimeOn`: uniform halting fair-coin realization within
  explicit tape, control-state, and step bounds.
* `Cslib.Probability.StageControlWithin`: single-stage finite-control admissibility on an
  `n`-indexed admitted input predicate `Admit n a` with a per-`(n, a)` clock witness
  `T₀ : ℕ × α → ℕ` (preserving the distinction from total-encoded-input-length clocks).

## Main results

* `Cslib.Probability.ComputesInControlTimeOn.computesInTimeOn`: forget the tape and control-state
  bounds to recover `ComputesInTimeOn`.
* `Cslib.Probability.ComputesInControlTimeOn.mono`: unconditional monotonicity in `(tapes, states,
  t)`.
* `Cslib.Probability.not_computesInControlTimeOn_zero_states`: zero control states cannot realize
  any `ProbComp` program because every `MultiTapePTM` has an `initial : State`.
* `Cslib.Probability.StageControlWithin.mono`: componentwise budget monotonicity.
* `Cslib.Probability.not_stageControlWithin_zero_states`: zero control states reject every
  program.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Chapter 7.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 3.11.
-/

public section

namespace Cslib.Probability

open Turing.MultiTapeTM

/-- Concrete single-stage finite-control budget: maximum tape count, control state cardinality,
and running-time step cap. -/
structure StageControlBudget where
  /-- Maximum number of machine tapes. -/
  tapes : ℕ
  /-- Maximum cardinality of the finite control state space. -/
  states : ℕ
  /-- Step bound on inputs at the active security parameter. -/
  steps : ℕ
  deriving DecidableEq

/-- Componentwise ordering on single-stage finite-control budgets. -/
@[expose] def StageControlBudget.Le (a b : StageControlBudget) : Prop :=
  a.tapes ≤ b.tapes ∧ a.states ≤ b.states ∧ a.steps ≤ b.steps

/-- A family `budget : ℕ → StageControlBudget` is polynomial when its finite-control machine
dimensions `(tapes, states)` stay constant across `n` and its step budget grows at most
polynomially in `n`. -/
structure StageControlBudget.IsPolynomial (budget : ℕ → StageControlBudget) : Prop where
  /-- Work-tape count is constant across `n`. -/
  tapes_const : ∀ n, (budget n).tapes = (budget 0).tapes
  /-- Control-state cardinality is constant across `n`. -/
  states_const : ∀ n, (budget n).states = (budget 0).states
  /-- Step limit grows polynomially in `n`. -/
  steps_poly : PolynomiallyBounded fun n => (budget n).steps

/-- Concrete polynomial-in-length finite-control budget, with step bound
`coeff * (len + 1) ^ degree`. -/
structure PolyControlBudget where
  /-- Maximum number of machine tapes. -/
  tapes : ℕ
  /-- Maximum cardinality of the finite control state space. -/
  states : ℕ
  /-- Multiplicative step coefficient `c` in `c * (len + 1) ^ degree`. -/
  coeff : ℕ
  /-- Polynomial step degree `d` in `coeff * (len + 1) ^ d`. -/
  degree : ℕ
  deriving DecidableEq

/-- Evaluate a `PolyControlBudget` step bound at encoded input length `len`. -/
@[expose] def PolyControlBudget.eval (b : PolyControlBudget) (len : ℕ) : ℕ :=
  b.coeff * (len + 1) ^ b.degree

/-- Componentwise ordering on polynomial finite-control budgets. -/
@[expose] def PolyControlBudget.Le (a b : PolyControlBudget) : Prop :=
  a.tapes ≤ b.tapes ∧ a.states ≤ b.states ∧ a.coeff ≤ b.coeff ∧ a.degree ≤ b.degree

/-- One finite fair-coin machine using at most `tapes` work tapes and `states` control states
realizes `program` within `t a` steps on every input `a`, halting on every supported
configuration. Unlike transition-only `ComputesInTimeOn`, work-tape and control-state bounds are
explicitly recorded in the predicate (`#5285`). -/
@[expose] def ComputesInControlTimeOn {α β : Type} (input : α ↪ List Bool)
    (output : β ↪ List Bool) (tapes states : ℕ) (t : α → ℕ) (program : α → ProbComp β) :
    Prop :=
  ∃ (k : ℕ) (State : Type) (_ : Finite State) (machine : Turing.MultiTapePTM k Bool State),
    k ≤ tapes ∧ Nat.card State ≤ states ∧
    ∀ a, (ProbComp.eval (program a)).map output =
      ProbComp.eval (machine.runClosed (t a) (input a)) ∧
      ∀ final ∈ (ProbComp.eval (machine.runClosedConfigFrom (t a)
        (machine.initialConfig (input a)))).support,
        final.tapes.state = none

/-- Every finite-control halting realization yields an underlying `ComputesInTimeOn`
realization. -/
theorem ComputesInControlTimeOn.computesInTimeOn {α β : Type} {input : α ↪ List Bool}
    {output : β ↪ List Bool} {tapes states : ℕ} {t : α → ℕ} {program : α → ProbComp β}
    (h : ComputesInControlTimeOn input output tapes states t program) :
    ComputesInTimeOn input output t program := by
  rcases h with ⟨k, State, hfin, machine, _, _, hrun⟩
  exact ⟨k, State, hfin, machine, hrun⟩

/-- Enlarging the tape, control-state, or step budget preserves `ComputesInControlTimeOn`. -/
theorem ComputesInControlTimeOn.mono {α β : Type} {input : α ↪ List Bool}
    {output : β ↪ List Bool} {tapes₁ tapes₂ states₁ states₂ : ℕ} {t₁ t₂ : α → ℕ}
    {program : α → ProbComp β}
    (h : ComputesInControlTimeOn input output tapes₁ states₁ t₁ program)
    (htapes : tapes₁ ≤ tapes₂) (hstates : states₁ ≤ states₂) (ht : ∀ a, t₁ a ≤ t₂ a) :
    ComputesInControlTimeOn input output tapes₂ states₂ t₂ program := by
  rcases h with ⟨k, State, hfin, machine, hk, hs, hrun⟩
  refine ⟨k, State, hfin, machine, hk.trans htapes, hs.trans hstates, fun a => ?_⟩
  have hhalt : ∀ final ∈ (ProbComp.eval (machine.runClosedConfigFrom (t₁ a)
      (machine.initialConfig (input a)))).support, final.tapes.state = none := (hrun a).2
  refine ⟨(hrun a).1.trans (machine.eval_runClosed_eq_of_halted (input a) (ht a) hhalt).symm,
    fun final hmem => ?_⟩
  rw [machine.eval_runClosedConfigFrom_eq_of_halted _ (ht a) hhalt] at hmem
  exact hhalt final hmem

/-- Zero control states cannot realize any `ProbComp` program: every `MultiTapePTM` carries a
distinguished `initial : State`, forcing `0 < Nat.card State`. -/
theorem not_computesInControlTimeOn_zero_states {α β : Type} {input : α ↪ List Bool}
    {output : β ↪ List Bool} {tapes : ℕ} {t : α → ℕ} {program : α → ProbComp β} :
    ¬ ComputesInControlTimeOn input output tapes 0 t program := by
  rintro ⟨k, State, _, machine, _, hcard, _⟩
  have : Nonempty State := ⟨machine.initial⟩
  have hpos : 0 < Nat.card State := Nat.card_pos
  omega

/-- Finite-control admissibility for a uniform program `program : ℕ → α → ProbComp β` on
inputs satisfying `Admit n a`: some per-`(n, a)` clock witness `T₀ : ℕ × α → ℕ` realizes
`(fun x => program x.1 x.2)` in `ComputesInControlTimeOn` within `(b.tapes, b.states)` and
satisfies `T₀ (n, a) ≤ b.steps` whenever `Admit n a` holds. Unlike clocks depending only on the
total encoded input length, `T₀` may depend directly on `(n, a)`. -/
@[expose] def StageControlWithin {α β : Type} (input : α ↪ List Bool) (output : β ↪ List Bool)
    (Admit : ℕ → α → Prop) (n : ℕ) (b : StageControlBudget)
    (program : ℕ → α → ProbComp β) : Prop :=
  ∃ T₀ : ℕ × α → ℕ, (∀ a, Admit n a → T₀ (n, a) ≤ b.steps) ∧
    ComputesInControlTimeOn (encProd encUnary input) output b.tapes b.states T₀
      (fun x => program x.1 x.2)

/-- Enlarging the `StageControlBudget` componentwise preserves `StageControlWithin`. -/
theorem StageControlWithin.mono {α β : Type} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {Admit : ℕ → α → Prop} {n : ℕ} {b₁ b₂ : StageControlBudget}
    {program : ℕ → α → ProbComp β}
    (h : StageControlWithin input output Admit n b₁ program) (hle : b₁.Le b₂) :
    StageControlWithin input output Admit n b₂ program := by
  rcases h with ⟨T₀, hsteps, hctrl⟩
  exact ⟨T₀, fun a ha => (hsteps a ha).trans hle.2.2,
    hctrl.mono hle.1 hle.2.1 fun _ => le_rfl⟩

/-- Zero control states cannot satisfy `StageControlWithin`. -/
theorem not_stageControlWithin_zero_states {α β : Type} {input : α ↪ List Bool}
    {output : β ↪ List Bool} {Admit : ℕ → α → Prop} {n tapes steps : ℕ}
    {program : ℕ → α → ProbComp β} :
    ¬ StageControlWithin input output Admit n ⟨tapes, 0, steps⟩ program := by
  rintro ⟨_, _, hctrl⟩
  exact not_computesInControlTimeOn_zero_states hctrl

end Cslib.Probability
