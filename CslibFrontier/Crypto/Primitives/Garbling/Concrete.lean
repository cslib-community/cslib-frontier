/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Primitives.Garbling.AdaptiveAsymptotic
public import CslibFrontier.Crypto.Primitives.Garbling.CircuitInvertersPPT
public import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Privacy
public import CslibFrontier.Crypto.Primitives.Garbling.HalfGates.PrvSim
public import CslibFrontier.Crypto.Primitives.Garbling.FreeXOR.PrvSim
public import CslibFrontier.Crypto.Primitives.Garbling.OutputSimulatable
public import CslibFrontier.Crypto.Primitives.Garbling.Privacy

/-!
# Concrete security for garbling schemes

This module develops concrete, finite-parameter and resource-indexed security notions,
foundational reductions, adaptive transfers, and instantiations for garbling schemes. Following
[BellareHoangRogaway2012] (`prv.ind`, `prv.sim`, `obv.ind`, `obv.sim`, `aut`) and
[BellareHoangRogaway2012b] (adaptive `prv1`), all concrete security notions are unfolded directly
over `Game.IndistinguishableWithin` and `Game.SuccWithin`:

* Direct concrete security instantiations over `Game.IndistinguishableWithin` and `Game.SuccWithin`
  for `prvIndExperiment`, `prvSimExperiment`, `obvIndExperiment`, `obvSimExperiment`,
  `autExperiment`, and `prv1Experiment` (with no separate primitive-specific security `abbrev`s).
* Finite-control two-stage resource budgets (`StageControlBudget`, `PolyControlBudget`,
  `TwoStageControlBudget`, `TwoStageControlWithin`): explicit tape, control-state, and step
  bounds per stage, rejecting zero-state control (`not_twoStageControlWithin_choose_zero_states`,
  `not_twoStageControlWithin_guess_zero_states`) and connecting uniformly to `TwoStage.IsPPT`
  (`twoStage_exists_polyControlSchedule`, `twoStage_indistinguishable_of_controlWithin`).
* Concrete reductions (`…_of_reduction_le`) for BHR12 `prv.sim ↔ prv.ind`, `obv.sim ↔ obv.ind`,
  the explicit circuit-inverter corollaries over `phiTopo`, `phiSize`, and `phiCirc`, and the
  adaptive `prv1 → prv.sim` and `prv1 → prv.ind` transfers.
* Concrete advantage and query-bounded security theorems for abstract Yao garbling (`Privacy`),
  point-and-permute (`PointPermute`), half-gates (`HalfGates`), and Free-XOR (`FreeXOR`),
  including direct tweak-unique query-count certificates for `HalfGates.prvSimReduction` and
  `FreeXOR.prvSimReduction`.
* Generic witness refutations (`not_*Within_of_witness`) and the built-in authenticity refutation
  `PointPermute.not_autWithin_flipForger`.

### Finite-control vs. query-bounded scope

* Theorems quantified over `TwoStageControlWithin` enforce explicit finite-control resource caps
  (`tapes`, `states`, and step counts per stage) blocking non-uniform brute-force lookup tables.
* Query-bounded instantiations (`Privacy.indistinguishableWithin_realGame_simGame_withinQueries`,
  `HalfGates.prvSimWithin_withinTweakUniqueQueries`,
  `FreeXOR.prvSimWithin_withinTweakUniqueQueries`), and concrete reduction inequalities
  (`PointPermute.prvSimWithin_of_reduction_le`, `…_le_of_*`)
  certify the reduction's oracle query count and advantage preservation unconditionally; for a
  concrete keyed `PRF` or `CCR` `hash`, keeping the assumed `ε` small requires either an idealized
  random primitive or adding finite-control / description-size limits to the adversary class rather
  than unbounded-time query-only bounds.

## References

* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012]
* [M. Bellare, V. T. Hoang, P. Rogaway, *Adaptively Secure Garbling with Applications to
  One-Time Programs and Secure Outsourcing*][BellareHoangRogaway2012b]
* [S. Zahur, M. Rosulek, D. Evans, *Two Halves Make a Whole: Reducing Data Transfer in Garbled
  Circuits using Half Gates*][ZahurRosulekEvans2015]
-/

public section

namespace Cslib.Crypto.Garbling

open Cslib Cslib.Probability Cslib.Crypto Cslib.Circuits Turing.MultiTapeTM
open scoped NNReal

/-! ## Finite-control two-stage resource budgets -/

/-- Concrete single-stage finite-control budget: maximum tape count, control state cardinality,
and running-time step cap at a fixed security parameter. -/
structure StageControlBudget where
  /-- Maximum number of machine tapes. -/
  tapes : ℕ
  /-- Maximum cardinality of the finite control state space. -/
  states : ℕ
  /-- Step bound on inputs at the active security parameter. -/
  steps : ℕ
  deriving DecidableEq

/-- Componentwise ordering on single-stage control budgets. -/
@[expose] def StageControlBudget.Le (a b : StageControlBudget) : Prop :=
  a.tapes ≤ b.tapes ∧ a.states ≤ b.states ∧ a.steps ≤ b.steps

/-- Concrete polynomial-in-length finite-control budget for stage 2 (`guess`), whose second input
(a garbled view or ciphertext) has length determined by the adversary's chosen circuit. -/
structure PolyControlBudget where
  /-- Maximum number of machine tapes. -/
  tapes : ℕ
  /-- Maximum cardinality of the finite control state space. -/
  states : ℕ
  /-- Multiplicative step coefficient `c` in `c * (|input| + 1) ^ degree`. -/
  coeff : ℕ
  /-- Polynomial step degree `d` in `coeff * (|input| + 1) ^ d`. -/
  degree : ℕ
  deriving DecidableEq

/-- Evaluate a `PolyControlBudget` step bound at encoded input length `len`. -/
@[expose] def PolyControlBudget.eval (b : PolyControlBudget) (len : ℕ) : ℕ :=
  b.coeff * (len + 1) ^ b.degree

/-- Componentwise ordering on polynomial finite-control budgets. -/
@[expose] def PolyControlBudget.Le (a b : PolyControlBudget) : Prop :=
  a.tapes ≤ b.tapes ∧ a.states ≤ b.states ∧ a.coeff ≤ b.coeff ∧ a.degree ≤ b.degree

/-- Combined finite-control budget for a two-stage garbling adversary. -/
structure TwoStageControlBudget where
  /-- Stage-1 (`choose`) finite-control and step budget. -/
  choose : StageControlBudget
  /-- Stage-2 (`guess`) finite-control and polynomial-in-input-length budget. -/
  guess : PolyControlBudget
  deriving DecidableEq

/-- Componentwise ordering on two-stage finite-control budgets. -/
@[expose] def TwoStageControlBudget.Le (a b : TwoStageControlBudget) : Prop :=
  a.choose.Le b.choose ∧ a.guess.Le b.guess

/-- One finite fair-coin machine using at most `tapes` tapes and `states` control states
realizes `program` within `t a` steps on every input `a`, halting on every supported
configuration. Unlike transition-only `ComputesInTimeOn`, control-state and tape bounds are
explicitly recorded in the resource predicate. -/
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

/-- Enlarging the tape, state, or step budget preserves `ComputesInControlTimeOn`. -/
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
    (fun _ hA => twoStage_exists_polyControlSchedule hA) hneg

/-! ## Concrete foundational transfers (`prv.sim ↔ prv.ind`, `obv.sim ↔ obv.ind`, `prv1`) -/

section FoundationsConcrete

variable {Fn Λ σ ρ : Type} {Resource : Type*}

/-- Intermediate concrete step after [BellareHoangRogaway2012] Proposition 2(1)
(`prv.sim → prv.ind`): given concrete `prv.sim` security against `S` under `WithinSrc` and an
explicit reduction-admissibility step `hwithin` mapping target `A` into `prvIndToSim G Φ ∘ A`,
`G` achieves concrete `prv.ind` security with advantage `2 * ε k (mapRes k r)`. -/
theorem prvIndWithin_of_prvSimWithin_of_reduction_le [DecidableEq Λ]
    {G : Scheme Fn} {Φ : SideInfo Fn Λ} (hCompat : Φ.Compatible G) (S : ℕ → PrvSimulator Λ)
    {SourceRes TargetRes : Type*}
    {WithinSrc : ℕ → SourceRes → (ℕ → PrvSimAdversary Fn (IndToSimState Fn σ)) → Prop}
    {WithinTgt : ℕ → TargetRes → (ℕ → PrvIndAdversary Fn σ) → Prop}
    {ε : ℕ → SourceRes → ℝ≥0}
    (hsim : Game.IndistinguishableWithin
      (fun B k => ProbComp.eval (prvSimExperiment G Φ k (S k) (B k) false))
      (fun B k => ProbComp.eval (prvSimExperiment G Φ k (S k) (B k) true))
      WithinSrc ε)
    (mapRes : ℕ → TargetRes → SourceRes)
    (hwithin : ∀ k r A, WithinTgt k r A →
      WithinSrc k (mapRes k r) fun j => prvIndToSim G Φ (A j)) :
    Game.IndistinguishableWithin
      (fun A k => ProbComp.eval (prvIndExperiment G Φ k (A k) false))
      (fun A k => ProbComp.eval (prvIndExperiment G Φ k (A k) true))
      WithinTgt (fun k r => 2 * ε k (mapRes k r)) := by
  have hred := Game.IndistinguishableWithin.of_reduction hsim
    (target1 := fun (A : ℕ → PrvIndAdversary Fn σ) k =>
      ProbComp.eval (prvIndExperiment G Φ k (A k) false))
    (target2 := fun (A : ℕ → PrvIndAdversary Fn σ) k =>
      ProbComp.eval (prvIndExperiment G Φ k (A k) true))
    (fun A j => prvIndToSim G Φ (A j)) mapRes (fun _ _ => 2) (fun _ _ => 0) hwithin
    fun k _ A _ => by
      simpa only [prvIndAdvantage, prvSimAdvantage, Experiment.advantage, add_zero] using
        (prvIndAdvantage_eq_two_mul_prvSimAdvantage_prvIndToSim G Φ hCompat k (S k) (A k)).le
  exact hred.mono fun _ _ => by simp

/-- Finite-control asymptotic recovery for [BellareHoangRogaway2012] Proposition 2(1): if `G` has
concrete `prv.sim` security over `TwoStageControlWithin` with error negligible on every
polynomial `TwoStageControlBudget` schedule, and `G` and `Φ.phi` are efficient, then `G`
achieves asymptotic `Scheme.PrvIndSecure`. -/
theorem prvIndSecure_of_prvSimWithinControl [DecidableEq Λ]
    {G : Scheme Fn} {Φ : SideInfo Fn Λ} {encFn : Fn ↪ List Bool} {encΛ : Λ ↪ List Bool}
    (hCompat : Φ.Compatible G) (heff : G.IsEfficient encFn)
    (hphi : ComputableInPolyTime Φ.phi encFn encΛ) (S : ℕ → PrvSimulator Λ)
    {ε : ℕ → TwoStageControlBudget → ℝ≥0}
    (hsim : ∀ {τ : Type} (encτ : τ ↪ List Bool),
      Game.IndistinguishableWithin
        (fun B k => ProbComp.eval (prvSimExperiment G Φ k (S k) (B k) false))
        (fun B k => ProbComp.eval (prvSimExperiment G Φ k (S k) (B k) true))
        (TwoStageControlWithin encUnit (encQuery Fn encFn) (encSilentOption encPrvView)
          encBool encτ)
        ε)
    (hneg : ∀ budget : ℕ → TwoStageControlBudget, TwoStageControlBudget.IsPolynomial budget →
      Negligible fun k => ε k (budget k)) :
    G.PrvIndSecure Φ encFn := by
  intro τ encτ A hA
  have hsimA := isPPT_prvIndToSim heff hphi hA
  obtain ⟨budget, hpoly, hwithin⟩ := twoStage_exists_polyControlSchedule hsimA
  have hbound : Negligible fun k => 2 * ε k (budget k) := by
    simpa only [mul_comm, Nat.cast_ofNat] using
      (hneg budget hpoly).polynomiallyBounded_mul (.const 2)
  refine negligible_of_le hbound fun k => ?_
  rw [prvIndAdvantage_eq_two_mul_prvSimAdvantage_prvIndToSim G Φ hCompat k (S k) (A k)]
  have hk : prvSimAdvantage G Φ k (S k) (prvIndToSim G Φ (A k)) ≤ ε k (budget k) :=
    hsim (encIndToSimState Fn τ encFn encτ) k (budget k) _ (hwithin k)
  exact mul_le_mul_of_nonneg_left hk zero_le

/-- Intermediate concrete step after [BellareHoangRogaway2012] Proposition 2(2)
(`prv.ind → prv.sim`): given an `ev`-inverter `M`, concrete `prv.ind` security under `WithinSrc`,
and reduction admissibility `hwithin` mapping `B` into `prvSimToInd G Φ M ∘ B`, `G` achieves
concrete `prv.sim` security against `prvSimFromInverter G · M` with bound `ε k (mapRes k r)`. -/
theorem prvSimWithin_of_prvIndWithin_of_reduction_le [DecidableEq Λ]
    {G : Scheme Fn} {Φ : SideInfo Fn Λ} (hCompat : Φ.Compatible G) {M : Λ → List Bool → Query Fn}
    (hInv : Φ.IsEvInverter G M)
    {SourceRes TargetRes : Type*}
    {WithinSrc : ℕ → SourceRes → (ℕ → PrvIndAdversary Fn σ) → Prop}
    {WithinTgt : ℕ → TargetRes → (ℕ → PrvSimAdversary Fn σ) → Prop}
    {ε : ℕ → SourceRes → ℝ≥0}
    (hind : Game.IndistinguishableWithin
      (fun A k => ProbComp.eval (prvIndExperiment G Φ k (A k) false))
      (fun A k => ProbComp.eval (prvIndExperiment G Φ k (A k) true))
      WithinSrc ε)
    (mapRes : ℕ → TargetRes → SourceRes)
    (hwithin : ∀ k r B, WithinTgt k r B →
      WithinSrc k (mapRes k r) fun j => prvSimToInd G Φ M (B j)) :
    Game.IndistinguishableWithin
      (fun B k => ProbComp.eval (prvSimExperiment G Φ k (prvSimFromInverter G k M) (B k) false))
      (fun B k => ProbComp.eval (prvSimExperiment G Φ k (prvSimFromInverter G k M) (B k) true))
      WithinTgt (fun k r => ε k (mapRes k r)) := by
  have hred := Game.IndistinguishableWithin.of_reduction hind
    (target1 := fun (B : ℕ → PrvSimAdversary Fn σ) k =>
      ProbComp.eval (prvSimExperiment G Φ k (prvSimFromInverter G k M) (B k) false))
    (target2 := fun (B : ℕ → PrvSimAdversary Fn σ) k =>
      ProbComp.eval (prvSimExperiment G Φ k (prvSimFromInverter G k M) (B k) true))
    (fun B j => prvSimToInd G Φ M (B j)) mapRes (fun _ _ => 1) (fun _ _ => 0) hwithin
    fun k _ B _ => by
      simpa only [prvSimAdvantage, prvIndAdvantage, Experiment.advantage, one_mul, add_zero] using
        (prvSimAdvantage_prvSimFromInverter_eq G Φ hCompat hInv k (B k)).le
  exact hred.mono fun _ _ => by simp

/-- Intermediate concrete step after [BellareHoangRogaway2012] Proposition 3(1)
(`obv.sim → obv.ind`) with loss `2`. -/
theorem obvIndWithin_of_obvSimWithin_of_reduction_le [DecidableEq Λ]
    {G : Scheme Fn} {Φ : SideInfo Fn Λ} (hCompat : Φ.Compatible G) (S : ℕ → ObvSimulator Λ)
    {SourceRes TargetRes : Type*}
    {WithinSrc : ℕ → SourceRes → (ℕ → ObvSimAdversary Fn (IndToSimState Fn σ)) → Prop}
    {WithinTgt : ℕ → TargetRes → (ℕ → ObvIndAdversary Fn σ) → Prop}
    {ε : ℕ → SourceRes → ℝ≥0}
    (hsim : Game.IndistinguishableWithin
      (fun B k => ProbComp.eval (obvSimExperiment G Φ k (S k) (B k) false))
      (fun B k => ProbComp.eval (obvSimExperiment G Φ k (S k) (B k) true))
      WithinSrc ε)
    (mapRes : ℕ → TargetRes → SourceRes)
    (hwithin : ∀ k r A, WithinTgt k r A →
      WithinSrc k (mapRes k r) fun j => obvIndToSim G Φ (A j)) :
    Game.IndistinguishableWithin
      (fun A k => ProbComp.eval (obvIndExperiment G Φ k (A k) false))
      (fun A k => ProbComp.eval (obvIndExperiment G Φ k (A k) true))
      WithinTgt (fun k r => 2 * ε k (mapRes k r)) := by
  have hred := Game.IndistinguishableWithin.of_reduction hsim
    (target1 := fun (A : ℕ → ObvIndAdversary Fn σ) k =>
      ProbComp.eval (obvIndExperiment G Φ k (A k) false))
    (target2 := fun (A : ℕ → ObvIndAdversary Fn σ) k =>
      ProbComp.eval (obvIndExperiment G Φ k (A k) true))
    (fun A j => obvIndToSim G Φ (A j)) mapRes (fun _ _ => 2) (fun _ _ => 0) hwithin
    fun k _ A _ => by
      simpa only [obvIndAdvantage, obvSimAdvantage, Experiment.advantage, add_zero] using
        (obvIndAdvantage_eq_two_mul_obvSimAdvantage_obvIndToSim G Φ hCompat k (S k) (A k)).le
  exact hred.mono fun _ _ => by simp

/-- Intermediate concrete step after [BellareHoangRogaway2012] Proposition 3(2)
(`obv.ind → obv.sim`) via inverter `M` with loss `1`. -/
theorem obvSimWithin_of_obvIndWithin_of_reduction_le [DecidableEq Λ]
    {G : Scheme Fn} {Φ : SideInfo Fn Λ} (hCompat : Φ.Compatible G) {M : Λ → Fn}
    (hInv : Φ.IsInverter M)
    {SourceRes TargetRes : Type*}
    {WithinSrc : ℕ → SourceRes → (ℕ → ObvIndAdversary Fn σ) → Prop}
    {WithinTgt : ℕ → TargetRes → (ℕ → ObvSimAdversary Fn σ) → Prop}
    {ε : ℕ → SourceRes → ℝ≥0}
    (hind : Game.IndistinguishableWithin
      (fun A k => ProbComp.eval (obvIndExperiment G Φ k (A k) false))
      (fun A k => ProbComp.eval (obvIndExperiment G Φ k (A k) true))
      WithinSrc ε)
    (mapRes : ℕ → TargetRes → SourceRes)
    (hwithin : ∀ k r B, WithinTgt k r B →
      WithinSrc k (mapRes k r) fun j => obvSimToInd G Φ M (B j)) :
    Game.IndistinguishableWithin
      (fun B k => ProbComp.eval (obvSimExperiment G Φ k (obvSimFromInverter G k M) (B k) false))
      (fun B k => ProbComp.eval (obvSimExperiment G Φ k (obvSimFromInverter G k M) (B k) true))
      WithinTgt (fun k r => ε k (mapRes k r)) := by
  have hred := Game.IndistinguishableWithin.of_reduction hind
    (target1 := fun (B : ℕ → ObvSimAdversary Fn σ) k =>
      ProbComp.eval (obvSimExperiment G Φ k (obvSimFromInverter G k M) (B k) false))
    (target2 := fun (B : ℕ → ObvSimAdversary Fn σ) k =>
      ProbComp.eval (obvSimExperiment G Φ k (obvSimFromInverter G k M) (B k) true))
    (fun B j => obvSimToInd G Φ M (B j)) mapRes (fun _ _ => 1) (fun _ _ => 0) hwithin
    fun k _ B _ => by
      simpa only [obvSimAdvantage, obvIndAdvantage, Experiment.advantage, one_mul, add_zero] using
        (obvSimAdvantage_obvSimFromInverter_eq G Φ hCompat hInv k (B k)).le
  exact hred.mono fun _ _ => by simp

/-- Intermediate concrete step (`prv1 → prv.sim`): given concrete adaptive `prv1` security
against `S`, non-adaptive `prvSimToPrv1` reduction admissibility `hwithin` yields concrete
`prv.sim` security against `prv1SimulatorToPrv ∘ S`. -/
theorem prvSimWithin_of_prv1Within_of_reduction_le {G : Scheme Fn} {Φ : SideInfo Fn Λ}
    (S : ℕ → Prv1Simulator Λ ρ) {SourceRes TargetRes : Type*}
    {WithinSrc : ℕ → SourceRes →
      (ℕ → Prv1Adversary Fn (List Bool × σ) (PrvSimToPrv1State σ)) → Prop}
    {WithinTgt : ℕ → TargetRes → (ℕ → PrvSimAdversary Fn σ) → Prop}
    {ε : ℕ → SourceRes → ℝ≥0}
    (hprv1 : Game.IndistinguishableWithin
      (fun A k => ProbComp.eval (prv1Experiment G Φ k (S k) (A k) false))
      (fun A k => ProbComp.eval (prv1Experiment G Φ k (S k) (A k) true))
      WithinSrc ε)
    (mapRes : ℕ → TargetRes → SourceRes)
    (hwithin : ∀ k r B, WithinTgt k r B → WithinSrc k (mapRes k r) fun j => prvSimToPrv1 (B j)) :
    Game.IndistinguishableWithin
      (fun B k => ProbComp.eval (prvSimExperiment G Φ k (prv1SimulatorToPrv (S k)) (B k) false))
      (fun B k => ProbComp.eval (prvSimExperiment G Φ k (prv1SimulatorToPrv (S k)) (B k) true))
      WithinTgt (fun k r => ε k (mapRes k r)) := by
  have hred := Game.IndistinguishableWithin.of_reduction hprv1
    (target1 := fun (B : ℕ → PrvSimAdversary Fn σ) k =>
      ProbComp.eval (prvSimExperiment G Φ k (prv1SimulatorToPrv (S k)) (B k) false))
    (target2 := fun (B : ℕ → PrvSimAdversary Fn σ) k =>
      ProbComp.eval (prvSimExperiment G Φ k (prv1SimulatorToPrv (S k)) (B k) true))
    (fun B j => prvSimToPrv1 (B j)) mapRes (fun _ _ => 1) (fun _ _ => 0) hwithin
    fun k _ B _ => by
      simpa only [prvSimAdvantage, prv1Advantage, Experiment.advantage, one_mul, add_zero] using
        (prvSimAdvantage_prv1SimulatorToPrv_eq G Φ k (S k) (B k)).le
  exact hred.mono fun _ _ => by simp

/-- Intermediate concrete step (`prv1 → prv.ind`) with loss `2`. -/
theorem prvIndWithin_of_prv1Within_of_reduction_le [DecidableEq Λ]
    {G : Scheme Fn} {Φ : SideInfo Fn Λ} (hCompat : Φ.Compatible G) (S : ℕ → Prv1Simulator Λ ρ)
    {SourceRes TargetRes : Type*}
    {WithinSrc : ℕ → SourceRes →
      (ℕ → Prv1Adversary Fn (List Bool × IndToSimState Fn σ)
        (PrvSimToPrv1State (IndToSimState Fn σ))) → Prop}
    {WithinTgt : ℕ → TargetRes → (ℕ → PrvIndAdversary Fn σ) → Prop}
    {ε : ℕ → SourceRes → ℝ≥0}
    (hprv1 : Game.IndistinguishableWithin
      (fun A k => ProbComp.eval (prv1Experiment G Φ k (S k) (A k) false))
      (fun A k => ProbComp.eval (prv1Experiment G Φ k (S k) (A k) true))
      WithinSrc ε)
    (mapRes : ℕ → TargetRes → SourceRes)
    (hwithin : ∀ k r A, WithinTgt k r A →
      WithinSrc k (mapRes k r) fun j => prvSimToPrv1 (prvIndToSim G Φ (A j))) :
    Game.IndistinguishableWithin
      (fun A k => ProbComp.eval (prvIndExperiment G Φ k (A k) false))
      (fun A k => ProbComp.eval (prvIndExperiment G Φ k (A k) true))
      WithinTgt (fun k r => 2 * ε k (mapRes k r)) := by
  have hsim := prvSimWithin_of_prv1Within_of_reduction_le
    (WithinTgt := fun k (r : TargetRes) (B : ℕ → PrvSimAdversary Fn (IndToSimState Fn σ)) =>
      ∃ A, WithinTgt k r A ∧ B = fun j => prvIndToSim G Φ (A j))
    S hprv1 mapRes fun k r B ⟨A, hA, hB⟩ => hB ▸ hwithin k r A hA
  exact prvIndWithin_of_prvSimWithin_of_reduction_le hCompat (fun k => prv1SimulatorToPrv (S k))
    hsim (fun _ r => r) fun k r A hA => ⟨A, hA, rfl⟩

end FoundationsConcrete

/-! ## Concrete circuit-scheme inverter corollaries (`Φ_topo`, `Φ_size`, `Φ_circ`) -/

section CircuitInverterConcrete

variable {G : Scheme ValidCircuit} {σ : Type}

/-- Intermediate concrete step (`prv.sim → prv.ind`) under topology side information `phiTopo`.
-/
theorem prvIndWithin_phiTopo_of_prvSimWithin_of_reduction_le (hG : G.IsCircuitScheme)
    (S : ℕ → PrvSimulator ValidTopo) {SourceRes TargetRes : Type*}
    {WithinSrc : ℕ → SourceRes →
      (ℕ → PrvSimAdversary ValidCircuit (IndToSimState ValidCircuit σ)) → Prop}
    {WithinTgt : ℕ → TargetRes → (ℕ → PrvIndAdversary ValidCircuit σ) → Prop}
    {ε : ℕ → SourceRes → ℝ≥0}
    (hsim : Game.IndistinguishableWithin
      (fun B k => ProbComp.eval (prvSimExperiment G phiTopo k (S k) (B k) false))
      (fun B k => ProbComp.eval (prvSimExperiment G phiTopo k (S k) (B k) true))
      WithinSrc ε)
    (mapRes : ℕ → TargetRes → SourceRes)
    (hwithin : ∀ k r A, WithinTgt k r A →
      WithinSrc k (mapRes k r) fun j => prvIndToSim G phiTopo (A j)) :
    Game.IndistinguishableWithin
      (fun A k => ProbComp.eval (prvIndExperiment G phiTopo k (A k) false))
      (fun A k => ProbComp.eval (prvIndExperiment G phiTopo k (A k) true))
      WithinTgt (fun k r => 2 * ε k (mapRes k r)) :=
  prvIndWithin_of_prvSimWithin_of_reduction_le (phiTopo_compatible hG) S hsim mapRes hwithin

/-- Intermediate concrete step (`prv.ind → prv.sim`) under `phiTopo` via the `mTopo` inverter. -/
theorem prvSimWithin_phiTopo_of_prvIndWithin_of_reduction_le (hG : G.IsCircuitScheme)
    {SourceRes TargetRes : Type*}
    {WithinSrc : ℕ → SourceRes → (ℕ → PrvIndAdversary ValidCircuit σ) → Prop}
    {WithinTgt : ℕ → TargetRes → (ℕ → PrvSimAdversary ValidCircuit σ) → Prop}
    {ε : ℕ → SourceRes → ℝ≥0}
    (hind : Game.IndistinguishableWithin
      (fun A k => ProbComp.eval (prvIndExperiment G phiTopo k (A k) false))
      (fun A k => ProbComp.eval (prvIndExperiment G phiTopo k (A k) true))
      WithinSrc ε)
    (mapRes : ℕ → TargetRes → SourceRes)
    (hwithin : ∀ k r B, WithinTgt k r B →
      WithinSrc k (mapRes k r) fun j => prvSimToInd G phiTopo mTopo (B j)) :
    Game.IndistinguishableWithin
      (fun B k => ProbComp.eval
        (prvSimExperiment G phiTopo k (prvSimFromInverter G k mTopo) (B k) false))
      (fun B k => ProbComp.eval
        (prvSimExperiment G phiTopo k (prvSimFromInverter G k mTopo) (B k) true))
      WithinTgt (fun k r => ε k (mapRes k r)) :=
  prvSimWithin_of_prvIndWithin_of_reduction_le (phiTopo_compatible hG)
    (phiTopo_isEvInverter hG) hind mapRes hwithin

/-- Intermediate concrete step (`prv.sim → prv.ind`) under size side information `phiSize`. -/
theorem prvIndWithin_phiSize_of_prvSimWithin_of_reduction_le (hG : G.IsCircuitScheme)
    (S : ℕ → PrvSimulator ValidShape) {SourceRes TargetRes : Type*}
    {WithinSrc : ℕ → SourceRes →
      (ℕ → PrvSimAdversary ValidCircuit (IndToSimState ValidCircuit σ)) → Prop}
    {WithinTgt : ℕ → TargetRes → (ℕ → PrvIndAdversary ValidCircuit σ) → Prop}
    {ε : ℕ → SourceRes → ℝ≥0}
    (hsim : Game.IndistinguishableWithin
      (fun B k => ProbComp.eval (prvSimExperiment G phiSize k (S k) (B k) false))
      (fun B k => ProbComp.eval (prvSimExperiment G phiSize k (S k) (B k) true))
      WithinSrc ε)
    (mapRes : ℕ → TargetRes → SourceRes)
    (hwithin : ∀ k r A, WithinTgt k r A →
      WithinSrc k (mapRes k r) fun j => prvIndToSim G phiSize (A j)) :
    Game.IndistinguishableWithin
      (fun A k => ProbComp.eval (prvIndExperiment G phiSize k (A k) false))
      (fun A k => ProbComp.eval (prvIndExperiment G phiSize k (A k) true))
      WithinTgt (fun k r => 2 * ε k (mapRes k r)) :=
  prvIndWithin_of_prvSimWithin_of_reduction_le (phiSize_compatible hG) S hsim mapRes hwithin

/-- Intermediate concrete step (`prv.ind → prv.sim`) under `phiSize` via the `mSize` inverter. -/
theorem prvSimWithin_phiSize_of_prvIndWithin_of_reduction_le (hG : G.IsCircuitScheme)
    {SourceRes TargetRes : Type*}
    {WithinSrc : ℕ → SourceRes → (ℕ → PrvIndAdversary ValidCircuit σ) → Prop}
    {WithinTgt : ℕ → TargetRes → (ℕ → PrvSimAdversary ValidCircuit σ) → Prop}
    {ε : ℕ → SourceRes → ℝ≥0}
    (hind : Game.IndistinguishableWithin
      (fun A k => ProbComp.eval (prvIndExperiment G phiSize k (A k) false))
      (fun A k => ProbComp.eval (prvIndExperiment G phiSize k (A k) true))
      WithinSrc ε)
    (mapRes : ℕ → TargetRes → SourceRes)
    (hwithin : ∀ k r B, WithinTgt k r B →
      WithinSrc k (mapRes k r) fun j => prvSimToInd G phiSize mSize (B j)) :
    Game.IndistinguishableWithin
      (fun B k => ProbComp.eval
        (prvSimExperiment G phiSize k (prvSimFromInverter G k mSize) (B k) false))
      (fun B k => ProbComp.eval
        (prvSimExperiment G phiSize k (prvSimFromInverter G k mSize) (B k) true))
      WithinTgt (fun k r => ε k (mapRes k r)) :=
  prvSimWithin_of_prvIndWithin_of_reduction_le (phiSize_compatible hG)
    (phiSize_isEvInverter hG) hind mapRes hwithin

/-- Intermediate concrete step (`obv.ind → obv.sim`) under `phiTopo` via `mTopoInv`. -/
theorem obvSimWithin_phiTopo_of_obvIndWithin_of_reduction_le (hG : G.IsCircuitScheme)
    {SourceRes TargetRes : Type*}
    {WithinSrc : ℕ → SourceRes → (ℕ → ObvIndAdversary ValidCircuit σ) → Prop}
    {WithinTgt : ℕ → TargetRes → (ℕ → ObvSimAdversary ValidCircuit σ) → Prop}
    {ε : ℕ → SourceRes → ℝ≥0}
    (hind : Game.IndistinguishableWithin
      (fun A k => ProbComp.eval (obvIndExperiment G phiTopo k (A k) false))
      (fun A k => ProbComp.eval (obvIndExperiment G phiTopo k (A k) true))
      WithinSrc ε)
    (mapRes : ℕ → TargetRes → SourceRes)
    (hwithin : ∀ k r B, WithinTgt k r B →
      WithinSrc k (mapRes k r) fun j => obvSimToInd G phiTopo mTopoInv (B j)) :
    Game.IndistinguishableWithin
      (fun B k => ProbComp.eval
        (obvSimExperiment G phiTopo k (obvSimFromInverter G k mTopoInv) (B k) false))
      (fun B k => ProbComp.eval
        (obvSimExperiment G phiTopo k (obvSimFromInverter G k mTopoInv) (B k) true))
      WithinTgt (fun k r => ε k (mapRes k r)) :=
  obvSimWithin_of_obvIndWithin_of_reduction_le (phiTopo_compatible hG) phiTopo_isInverter
    hind mapRes hwithin

/-- Intermediate concrete step (`obv.ind → obv.sim`) under `phiSize` via `mSizeInv`. -/
theorem obvSimWithin_phiSize_of_obvIndWithin_of_reduction_le (hG : G.IsCircuitScheme)
    {SourceRes TargetRes : Type*}
    {WithinSrc : ℕ → SourceRes → (ℕ → ObvIndAdversary ValidCircuit σ) → Prop}
    {WithinTgt : ℕ → TargetRes → (ℕ → ObvSimAdversary ValidCircuit σ) → Prop}
    {ε : ℕ → SourceRes → ℝ≥0}
    (hind : Game.IndistinguishableWithin
      (fun A k => ProbComp.eval (obvIndExperiment G phiSize k (A k) false))
      (fun A k => ProbComp.eval (obvIndExperiment G phiSize k (A k) true))
      WithinSrc ε)
    (mapRes : ℕ → TargetRes → SourceRes)
    (hwithin : ∀ k r B, WithinTgt k r B →
      WithinSrc k (mapRes k r) fun j => obvSimToInd G phiSize mSizeInv (B j)) :
    Game.IndistinguishableWithin
      (fun B k => ProbComp.eval
        (obvSimExperiment G phiSize k (obvSimFromInverter G k mSizeInv) (B k) false))
      (fun B k => ProbComp.eval
        (obvSimExperiment G phiSize k (obvSimFromInverter G k mSizeInv) (B k) true))
      WithinTgt (fun k r => ε k (mapRes k r)) :=
  obvSimWithin_of_obvIndWithin_of_reduction_le (phiSize_compatible hG) phiSize_isInverter
    hind mapRes hwithin

/-- Intermediate concrete step (`obv.ind → obv.sim`) under full-circuit side information
`phiCirc` via `id`. -/
theorem obvSimWithin_phiCirc_of_obvIndWithin_of_reduction_le (hG : G.IsCircuitScheme)
    {SourceRes TargetRes : Type*}
    {WithinSrc : ℕ → SourceRes → (ℕ → ObvIndAdversary ValidCircuit σ) → Prop}
    {WithinTgt : ℕ → TargetRes → (ℕ → ObvSimAdversary ValidCircuit σ) → Prop}
    {ε : ℕ → SourceRes → ℝ≥0}
    (hind : Game.IndistinguishableWithin
      (fun A k => ProbComp.eval (obvIndExperiment G phiCirc k (A k) false))
      (fun A k => ProbComp.eval (obvIndExperiment G phiCirc k (A k) true))
      WithinSrc ε)
    (mapRes : ℕ → TargetRes → SourceRes)
    (hwithin : ∀ k r B, WithinTgt k r B →
      WithinSrc k (mapRes k r) fun j => obvSimToInd G phiCirc id (B j)) :
    Game.IndistinguishableWithin
      (fun B k => ProbComp.eval
        (obvSimExperiment G phiCirc k (obvSimFromInverter G k id) (B k) false))
      (fun B k => ProbComp.eval
        (obvSimExperiment G phiCirc k (obvSimFromInverter G k id) (B k) true))
      WithinTgt (fun k r => ε k (mapRes k r)) :=
  obvSimWithin_of_obvIndWithin_of_reduction_le (phiCirc_compatible hG) phiCirc_isInverter
    hind mapRes hwithin

end CircuitInverterConcrete

/-! ## Concrete scheme instantiations (`Privacy`, `PointPermute`, `HalfGates`, `FreeXOR`) -/

section Instantiations

universe v

/-- Every tweak-unique CCR adversary over `T` makes at most `Fintype.card T` oracle queries. -/
theorem CCR.IsTweakUnique.isQueryBounded {L T M : Type} [Fintype T] [DecidableEq T] [Nonempty M]
    {A : CCR.Adversary L T M} (h : CCR.IsTweakUnique A) :
    A.IsQueryBounded (Fintype.card T) := by
  refine ProbOracleComp.isQueryBounded_of_length_transcript_le
    fun State oracle s s' result transcript hmem => ?_
  have hsum (l : OracleComp.Transcript fun _ : CCR.Query L T => M) : l.length =
      ∑ t : T, (l.map fun entry => if entry.1.tweak = t then 1 else 0).sum := by
    induction l with
    | nil => simp
    | cons hd tl ih =>
      rw [List.length_cons, ih]
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, eq_comm,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      omega
  rw [hsum transcript]
  calc
    ∑ t : T, (transcript.map fun entry => if entry.1.tweak = t then 1 else 0).sum
        ≤ ∑ _ : T, 1 := Finset.sum_le_sum fun t _ => h.transcript_tweak_le_one oracle hmem t
    _ = Fintype.card T := by simp

/-- Abstract Yao garbling concrete privacy bound against finite `q`-query PRF adversaries:
if every PRF adversary making at most `Fintype.card (Slot C.topology)` queries has advantage at most
`ε`, then `Privacy.realGame` and `Privacy.simGame` are `(n + C.size) * ε`-close. -/
theorem advantage_realGame_simGame_le_of_queryBounded {σ : Signature.{v}} {K T : Type} {n m : ℕ}
    [Fintype K] [Nonempty K] [AddCommGroup K] [Fintype T] [DecidableEq T]
    (C : Circuit σ n m) (I : Interpretation σ Bool) (F : K → T → K × Bool)
    (tw : Slot C.topology → T) (htw : Function.Injective tw)
    (x : Fin n → Bool) (D : View C.topology K → ProbComp Bool) {ε : ℝ≥0}
    (hprf : ∀ R : PRF.Adversary T (K × Bool),
      R.IsQueryBounded (Fintype.card (Slot C.topology)) → PRF.advantage F R ≤ ε) :
    Game.advantage (realGame C I F tw x D) (simGame C I F tw x D) ≤ (n + C.size : ℝ≥0) * ε := by
  calc
    Game.advantage (realGame C I F tw x D) (simGame C I F tw x D)
        ≤ ∑ j ∈ Finset.range (n + C.size), PRF.advantage F (reduction C I F tw x D j) :=
      advantage_realGame_simGame_le C I F tw htw x D
    _ ≤ ∑ _j ∈ Finset.range (n + C.size), ε :=
      Finset.sum_le_sum fun j _ => hprf _ (isQueryBounded_reduction C I F tw x D j)
    _ = (n + C.size : ℝ≥0) * ε := by
      simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add]

/-- Concrete query-bounded `Game.IndistinguishableWithin` transfer for abstract Yao garbling. -/
theorem Privacy.indistinguishableWithin_realGame_simGame_withinQueries {σ : Signature.{v}}
    {K T : Type} {n m : ℕ}
    [Fintype K] [Nonempty K] [AddCommGroup K] [Fintype T] [DecidableEq T]
    (C : Circuit σ n m) (I : Interpretation σ Bool) (F : K → T → K × Bool)
    (tw : Slot C.topology → T) (htw : Function.Injective tw)
    (x : Fin n → Bool) (D : View C.topology K → ProbComp Bool) {ε : ℕ → ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun (R : ℕ → PRF.Adversary T (K × Bool)) _ => ProbComp.eval (PRF.realExperiment F (R 0)))
      (fun R _ => ProbComp.eval (PRF.idealExperiment (R 0)))
      (fun _ q R => (R 0).IsQueryBounded q) ε) :
    Game.advantage (realGame C I F tw x D) (simGame C I F tw x D) ≤
      (n + C.size : ℝ≥0) * ε 0 (Fintype.card (Slot C.topology)) :=
  advantage_realGame_simGame_le_of_queryBounded C I F tw htw x D fun R hR =>
    hprf 0 (Fintype.card (Slot C.topology)) (fun _ => R) hR

/-- Helper lemma after [BellareHoangRogaway2012] §5 for `PointPermute.scheme family`: at security
parameter `k`, if every valid circuit chosen by `B k` satisfies `n + q ≤ wireCap` and
`8 * wireCap ≤ 2 ^ k`, then the `prv.sim` advantage against `PointPermute.simWord family k` is
bounded by `dyadicSize wireCap` times the finite PRF advantage against `PRF.atLevel family (k + 1)`
of the length-preserving reduction `simulate PRF.labelQuery ((labelCodec k).adapt ...)`. -/
theorem PointPermute.prvSimAdvantage_le_of_prf {σ : Type}
    (family : List Bool → List Bool → List Bool) (B : ℕ → PrvSimAdversary ValidCircuit σ)
    (wireCap k : ℕ)
    (hcap : ∀ query state, (query, state) ∈ (ProbComp.eval ((B k).choose ())).support →
      query.input.length = query.fn.val.n → query.fn.val.n + query.fn.val.q ≤ wireCap)
    (hk : 8 * wireCap ≤ 2 ^ k) {ε : ℝ≥0}
    (hprf : PRF.advantage (PRF.atLevel family (k + 1))
      (ProbOracleComp.simulate PRF.labelQuery
        ((labelCodec k).adapt (PointPermute.prvSimReduction family B (fun _ => wireCap) k []))) ≤
      ε) :
    prvSimAdvantage (PointPermute.scheme family) phiTopo k (PointPermute.simWord family k) (B k) ≤
      Probability.dyadicSize wireCap * ε := by
  rw [PointPermute.prvSimAdvantage_simWord_eq family B (fun _ => wireCap) k hcap hk,
    PRF.advantage_label]
  exact mul_le_mul_of_nonneg_left hprf zero_le

/-- Intermediate concrete step after [BellareHoangRogaway2012] §5 for `PointPermute.scheme family`
against an arbitrary caller-supplied finite label-PRF bound `WithinPRF`. -/
theorem PointPermute.prvSimWithin_of_reduction_le {σ : Type}
    (family : List Bool → List Bool → List Bool) {SourceRes TargetRes : Type*}
    {WithinPRF : ℕ → SourceRes → OracleDistinguisher → Prop}
    {WithinTgt : ℕ → TargetRes → (ℕ → PrvSimAdversary ValidCircuit σ) → Prop}
    (wireCap : ℕ → TargetRes → ℕ) {ε : ℕ → SourceRes → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun W k => ProbComp.eval (PRF.realExperiment (PRF.label (PRF.atLevel family (k + 1)))
        ((labelCodec k).adapt (W k []))))
      (fun W k => ProbComp.eval (PRF.idealExperiment ((labelCodec k).adapt (W k []))))
      WithinPRF ε)
    (mapRes : ℕ → TargetRes → SourceRes)
    (hbound : ∀ k r B, WithinTgt k r B →
      (∀ query state, (query, state) ∈ (ProbComp.eval ((B k).choose ())).support →
        query.input.length = query.fn.val.n → query.fn.val.n + query.fn.val.q ≤ wireCap k r) ∧
      8 * wireCap k r ≤ 2 ^ k)
    (hwithin : ∀ k r B, WithinTgt k r B →
      WithinPRF k (mapRes k r) (PointPermute.prvSimReduction family B (fun j => wireCap j r))) :
    Game.IndistinguishableWithin
      (fun B k => ProbComp.eval
        (prvSimExperiment (PointPermute.scheme family) phiTopo k
          (PointPermute.simWord family k) (B k) false))
      (fun B k => ProbComp.eval
        (prvSimExperiment (PointPermute.scheme family) phiTopo k
          (PointPermute.simWord family k) (B k) true))
      WithinTgt (fun k r => Probability.dyadicSize (wireCap k r) * ε k (mapRes k r)) := by
  intro k r B hB
  obtain ⟨hcap, hk⟩ := hbound k r B hB
  rw [show Game.advantage (ProbComp.eval (prvSimExperiment (PointPermute.scheme family) phiTopo k
        (PointPermute.simWord family k) (B k) false))
      (ProbComp.eval (prvSimExperiment (PointPermute.scheme family) phiTopo k
        (PointPermute.simWord family k) (B k) true)) =
      prvSimAdvantage (PointPermute.scheme family) phiTopo k (PointPermute.simWord family k)
        (B k) from rfl,
    PointPermute.prvSimAdvantage_simWord_eq family B (fun j => wireCap j r) k hcap hk]
  exact mul_le_mul_of_nonneg_left
    (hprf k (mapRes k r) (PointPermute.prvSimReduction family B (fun j => wireCap j r))
      (hwithin k r B hB))
    zero_le

/-- Intermediate concrete step after [BellareHoangRogaway2012] for `PointPermute.scheme family`
against an arbitrary caller-supplied finite label-PRF bound `WithinPRF`, losing a factor
`2 * dyadicSize (wireCap k r)`. -/
theorem PointPermute.prvIndWithin_of_reduction_le {σ : Type}
    (family : List Bool → List Bool → List Bool) {SourceRes TargetRes : Type*}
    {WithinPRF : ℕ → SourceRes → OracleDistinguisher → Prop}
    {WithinTgt : ℕ → TargetRes → (ℕ → PrvIndAdversary ValidCircuit σ) → Prop}
    (wireCap : ℕ → TargetRes → ℕ) {ε : ℕ → SourceRes → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun W k => ProbComp.eval (PRF.realExperiment (PRF.label (PRF.atLevel family (k + 1)))
        ((labelCodec k).adapt (W k []))))
      (fun W k => ProbComp.eval (PRF.idealExperiment ((labelCodec k).adapt (W k []))))
      WithinPRF ε)
    (mapRes : ℕ → TargetRes → SourceRes)
    (hbound : ∀ k r A, WithinTgt k r A →
      (∀ query state, (query, state) ∈ (ProbComp.eval
          ((prvIndToSim (PointPermute.scheme family) phiTopo (A k)).choose ())).support →
        query.input.length = query.fn.val.n → query.fn.val.n + query.fn.val.q ≤ wireCap k r) ∧
      8 * wireCap k r ≤ 2 ^ k)
    (hwithin : ∀ k r A, WithinTgt k r A →
      WithinPRF k (mapRes k r) (PointPermute.prvSimReduction family
        (fun j => prvIndToSim (PointPermute.scheme family) phiTopo (A j))
        (fun j => wireCap j r))) :
    Game.IndistinguishableWithin
      (fun A k => ProbComp.eval
        (prvIndExperiment (PointPermute.scheme family) phiTopo k (A k) false))
      (fun A k => ProbComp.eval
        (prvIndExperiment (PointPermute.scheme family) phiTopo k (A k) true))
      WithinTgt (fun k r => 2 * (Probability.dyadicSize (wireCap k r) * ε k (mapRes k r))) := by
  have hsim := PointPermute.prvSimWithin_of_reduction_le (σ := IndToSimState ValidCircuit σ)
    (WithinTgt := fun k (s : TargetRes)
        (B : ℕ → PrvSimAdversary ValidCircuit (IndToSimState ValidCircuit σ)) =>
      ∃ A, WithinTgt k s A ∧ B = fun j => prvIndToSim (PointPermute.scheme family) phiTopo (A j))
    family wireCap hprf mapRes
    (fun k s B hB => by
      rcases hB with ⟨A, hA, rfl⟩
      exact hbound k s A hA)
    (fun k s B hB => by
      rcases hB with ⟨A, hA, rfl⟩
      exact hwithin k s A hA)
  exact prvIndWithin_phiTopo_of_prvSimWithin_of_reduction_le
    (PointPermute.scheme_isCircuitScheme family) (PointPermute.simWord family) hsim
    (fun _ r => r) fun k r A hA => ⟨A, hA, rfl⟩

/-- Half-gates adapted CCR reduction makes at most `2 ^ k` queries at level `k`. -/
theorem HalfGates.isQueryBounded_adapt_prvSimReduction {σ : Type}
    (hash : List Bool → List Bool → List Bool) (B : ℕ → PrvSimAdversary XorAndCircuit σ)
    (k : ℕ) :
    ((CCR.codec k).adapt (HalfGates.prvSimReduction hash B k [])).IsQueryBounded (2 ^ k) := by
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
    (HalfGates.isTweakUnique_prvSimReduction hash B k).isQueryBounded

/-- Concrete `prv.sim` bound for `HalfGates.scheme hash` against any `2 ^ k`-query tweak-unique
CCR adversary bound at parameter `k`. -/
theorem HalfGates.prvSimAdvantage_le_of_ccr {σ : Type}
    (hash : List Bool → List Bool → List Bool) (B : ℕ → PrvSimAdversary XorAndCircuit σ)
    (k : ℕ)
    (hq : ∀ query state, (query, state) ∈ (ProbComp.eval ((B k).choose ())).support →
      query.input.length = query.fn.circuit.n → 2 * query.fn.circuit.q ≤ 2 ^ k)
    {ε : ℝ≥0}
    (hccr : ∀ R : CCR.Adversary (BitString (k + 1) × Bool) (BitString k) (BitString (k + 1) × Bool),
      R.IsQueryBounded (2 ^ k) → CCR.IsTweakUnique R →
      CCR.advantage (CCR.atLevel hash k) CCR.offset CCR.offset R ≤ ε) :
    prvSimAdvantage (HalfGates.scheme hash) (SideInfo.circ (HalfGates.scheme hash)) k
      (HalfGates.simWord hash k) (B k) ≤ ε := by
  rw [HalfGates.prvSimAdvantage_simWord_eq hash B k hq]
  exact hccr _ (HalfGates.isQueryBounded_adapt_prvSimReduction hash B k)
    (HalfGates.isTweakUnique_prvSimReduction hash B k)

/-- Helper lemma after [ZahurRosulekEvans2015] for `HalfGates.scheme hash` under a concrete
tweak-unique `2 ^ k`-query CCR bound (query-only CCR bounds require an idealized primitive or
finite-control caps to make small `ε` non-vacuous). -/
theorem HalfGates.prvSimWithin_withinTweakUniqueQueries {σ : Type}
    (hash : List Bool → List Bool → List Bool) {TargetRes : Type*}
    {WithinTgt : ℕ → TargetRes → (ℕ → PrvSimAdversary XorAndCircuit σ) → Prop}
    {ε : ℕ → ℝ≥0}
    (hccr : Game.IndistinguishableWithin
      (fun (R : ∀ k, CCR.Adversary (BitString (k + 1) × Bool) (BitString k)
          (BitString (k + 1) × Bool)) k =>
        ProbComp.eval (PRF.realExperiment (CCR.keyed (CCR.atLevel hash k) CCR.offset CCR.offset)
          (R k)))
      (fun R k => ProbComp.eval (PRF.idealExperiment (R k)))
      (fun k (_ : Unit) R => (R k).IsQueryBounded (2 ^ k) ∧ CCR.IsTweakUnique (R k))
      (fun k (_ : Unit) => ε k))
    (hq : ∀ k r B, WithinTgt k r B →
      ∀ query state, (query, state) ∈ (ProbComp.eval ((B k).choose ())).support →
      query.input.length = query.fn.circuit.n → 2 * query.fn.circuit.q ≤ 2 ^ k) :
    Game.IndistinguishableWithin
      (fun B k => ProbComp.eval (prvSimExperiment (HalfGates.scheme hash)
        (SideInfo.circ (HalfGates.scheme hash)) k (HalfGates.simWord hash k) (B k) false))
      (fun B k => ProbComp.eval (prvSimExperiment (HalfGates.scheme hash)
        (SideInfo.circ (HalfGates.scheme hash)) k (HalfGates.simWord hash k) (B k) true))
      WithinTgt (fun k _ => ε k) := by
  intro k r B hB
  refine HalfGates.prvSimAdvantage_le_of_ccr hash B k (hq k r B hB) fun R hqR htwR => ?_
  simpa only [CCR.advantage, PRF.advantage, ↓reduceDIte] using
    hccr k () (fun j => if hj : j = k then hj ▸ R else
        ((CCR.codec j).adapt (HalfGates.prvSimReduction hash B j [])))
      ⟨by simpa only [↓reduceDIte] using hqR, by simpa only [↓reduceDIte] using htwR⟩

/-- Free-XOR adapted CCR reduction makes at most `8 * gateCap` queries when valid chosen circuits
satisfy `q ≤ gateCap`. -/
theorem FreeXOR.isQueryBounded_adapt_prvSimReduction_of_gateCap {σ : Type}
    (hash : List Bool → List Bool → List Bool) (B : ℕ → PrvSimAdversary ValidCircuit σ)
    (k gateCap : ℕ)
    (hgate : ∀ query state, (query, state) ∈ (ProbComp.eval ((B k).choose ())).support →
      query.input.length = query.fn.val.n → query.fn.val.q ≤ gateCap) :
    ((CCR.codec k).adapt (FreeXOR.prvSimReduction hash B k [])).IsQueryBounded (8 * gateCap) := by
  refine (CCR.codec k).isCostBounded_adapt (wordCost := fun _ => 1) (fun _ => le_rfl) ?_
  refine ProbOracleComp.isQueryBounded_of_length_transcript_le
    fun State oracle s s' result transcript hmem => ?_
  obtain ⟨q, st, hqmem, hlen⟩ := FreeXOR.exists_of_mem_support_runWith_prvSimReduction hash B k
    oracle hmem
  rw [hlen]
  split_ifs with hguard
  · have hcount : (FreeXOR.phiXor.phi q.fn).free.count false ≤ q.fn.val.q := by
      have hc := List.count_le_length (a := false) (l := (FreeXOR.phiXor.phi q.fn).free)
      simpa [FreeXOR.phiXor] using hc
    have hqle := hgate q st hqmem hguard.1
    omega
  · exact Nat.zero_le _

/-- Free-XOR adapted CCR reduction unconditionally makes at most `2 ^ k` queries at level `k`. -/
theorem FreeXOR.isQueryBounded_adapt_prvSimReduction {σ : Type}
    (hash : List Bool → List Bool → List Bool) (B : ℕ → PrvSimAdversary ValidCircuit σ)
    (k : ℕ) :
    ((CCR.codec k).adapt (FreeXOR.prvSimReduction hash B k [])).IsQueryBounded (2 ^ k) := by
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
    (FreeXOR.isTweakUnique_prvSimReduction hash B k).isQueryBounded

/-- Concrete `prv.sim` bound for `FreeXOR.scheme hash` against any `8 * gateCap`-query
tweak-unique CCR adversary bound at parameter `k`. -/
theorem FreeXOR.prvSimAdvantage_le_of_ccr {σ : Type}
    (hash : List Bool → List Bool → List Bool) (B : ℕ → PrvSimAdversary ValidCircuit σ)
    (k gateCap : ℕ)
    (hgate : ∀ query state, (query, state) ∈ (ProbComp.eval ((B k).choose ())).support →
      query.input.length = query.fn.val.n → query.fn.val.q ≤ gateCap)
    (hk : 8 * gateCap ≤ 2 ^ k) {ε : ℝ≥0}
    (hccr : ∀ R : CCR.Adversary (BitString (k + 1) × Bool) (BitString k) (BitString (k + 1) × Bool),
      R.IsQueryBounded (8 * gateCap) → CCR.IsTweakUnique R →
      CCR.advantage (CCR.atLevel hash k) CCR.offset CCR.offset R ≤ ε) :
    prvSimAdvantage (FreeXOR.scheme hash) FreeXOR.phiXor k (FreeXOR.simWord hash k) (B k) ≤
      ε := by
  have hq : ∀ query state, (query, state) ∈ (ProbComp.eval ((B k).choose ())).support →
      query.input.length = query.fn.val.n → 8 * query.fn.val.q ≤ 2 ^ k := fun q st hmem hx =>
    (Nat.mul_le_mul_left 8 (hgate q st hmem hx)).trans hk
  rw [FreeXOR.prvSimAdvantage_simWord_eq hash B k hq]
  exact hccr _ (FreeXOR.isQueryBounded_adapt_prvSimReduction_of_gateCap hash B k gateCap hgate)
    (FreeXOR.isTweakUnique_prvSimReduction hash B k)

/-- Helper lemma for `FreeXOR.scheme hash` under a concrete tweak-unique `2 ^ k`-query CCR bound
(query-only CCR bounds require an idealized primitive or finite-control caps to make small `ε`
non-vacuous). -/
theorem FreeXOR.prvSimWithin_withinTweakUniqueQueries {σ : Type}
    (hash : List Bool → List Bool → List Bool) {TargetRes : Type*}
    {WithinTgt : ℕ → TargetRes → (ℕ → PrvSimAdversary ValidCircuit σ) → Prop}
    {ε : ℕ → ℝ≥0}
    (hccr : Game.IndistinguishableWithin
      (fun (R : ∀ k, CCR.Adversary (BitString (k + 1) × Bool) (BitString k)
          (BitString (k + 1) × Bool)) k =>
        ProbComp.eval (PRF.realExperiment (CCR.keyed (CCR.atLevel hash k) CCR.offset CCR.offset)
          (R k)))
      (fun R k => ProbComp.eval (PRF.idealExperiment (R k)))
      (fun k (_ : Unit) R => (R k).IsQueryBounded (2 ^ k) ∧ CCR.IsTweakUnique (R k))
      (fun k (_ : Unit) => ε k))
    (hq : ∀ k r B, WithinTgt k r B →
      ∀ query state, (query, state) ∈ (ProbComp.eval ((B k).choose ())).support →
      query.input.length = query.fn.val.n → 8 * query.fn.val.q ≤ 2 ^ k) :
    Game.IndistinguishableWithin
      (fun B k => ProbComp.eval
        (prvSimExperiment (FreeXOR.scheme hash) FreeXOR.phiXor k
          (FreeXOR.simWord hash k) (B k) false))
      (fun B k => ProbComp.eval
        (prvSimExperiment (FreeXOR.scheme hash) FreeXOR.phiXor k
          (FreeXOR.simWord hash k) (B k) true))
      WithinTgt (fun k _ => ε k) := by
  intro k r B hB
  rw [show Game.advantage (ProbComp.eval (prvSimExperiment (FreeXOR.scheme hash) FreeXOR.phiXor k
        (FreeXOR.simWord hash k) (B k) false))
      (ProbComp.eval (prvSimExperiment (FreeXOR.scheme hash) FreeXOR.phiXor k
        (FreeXOR.simWord hash k) (B k) true)) =
      prvSimAdvantage (FreeXOR.scheme hash) FreeXOR.phiXor k (FreeXOR.simWord hash k) (B k)
      from rfl,
    FreeXOR.prvSimAdvantage_simWord_eq hash B k (hq k r B hB)]
  exact hccr k () (fun j => ((CCR.codec j).adapt (FreeXOR.prvSimReduction hash B j [])))
    ⟨FreeXOR.isQueryBounded_adapt_prvSimReduction hash B k,
      FreeXOR.isTweakUnique_prvSimReduction hash B k⟩

/-- Helper lemma from [ZahurRosulekEvans2015] for typed `HalfGates.realGame` vs `HalfGates.simGame`
against a `Fintype.card (Slot C)`-query tweak-unique CCR adversary bound. -/
theorem HalfGates.advantage_realGame_simGame_le_of_ccr {K T : Type} {n m : ℕ}
    [Fintype K] [Nonempty K] [AddCommGroup K] [DecidableEq K] [Fintype T] [DecidableEq T]
    (C : Circuit HalfGates.signature n m) (H : K × Bool → T → K × Bool)
    (tw : HalfGates.Slot C → T) (htw : Function.Injective tw) (hK : ∀ k : K, k + k = 0)
    (x : Fin n → Bool) (D : HalfGates.View C K → ProbComp Bool) {ε : ℝ≥0}
    (hccr : ∀ R : CCR.Adversary (K × Bool) T (K × Bool),
      R.IsQueryBounded (Fintype.card (HalfGates.Slot C)) → CCR.IsTweakUnique R →
      CCR.advantage H CCR.offset CCR.offset R ≤ ε) :
    Game.advantage (HalfGates.realGame C H tw x D) (HalfGates.simGame C H tw x D) ≤ ε := by
  rw [HalfGates.advantage_realGame_simGame C H tw x hK htw D]
  exact hccr _ (HalfGates.isQueryBounded_reduction C H tw x D)
    (HalfGates.isTweakUnique_reduction C H tw x htw D)

/-- Concrete typed privacy bound for `FreeXOR.realGame` vs `FreeXOR.simGame` against any
`Fintype.card (FreeXOR.GarbledSlot C.topology free)`-query adversary bound under `CCR.advantage`.
-/
theorem FreeXOR.advantage_realGame_simGame_le_of_ccr {σ : Signature.{v}} {K T : Type} {n m : ℕ}
    [Fintype K] [Nonempty K] [AddCommGroup K] [DecidableEq K] [Fintype T] [DecidableEq T]
    (C : Circuit σ n m) (I : Interpretation σ Bool) {free : Fin C.size → Bool}
    (H : K → T → K × Bool) (tw : FreeXOR.GarbledSlot C.topology free → T)
    (hfree : ∀ g, free g = true → ∀ v, I (C.program.lines g).op v = ∑ k, v k)
    (hK : ∀ k : K, k + k = 0) (htw : Function.Injective tw)
    (x : Fin n → Bool) (D : FreeXOR.View C.topology free K → ProbComp Bool) {ε : ℝ≥0}
    (hccr : ∀ R : CCR.Adversary K T (K × Bool),
      R.IsQueryBounded (Fintype.card (FreeXOR.GarbledSlot C.topology free)) →
      CCR.advantage H id (·, true) R ≤ ε) :
    Game.advantage (FreeXOR.realGame C I H tw x D) (FreeXOR.simGame C I H tw x D) ≤ ε := by
  rw [FreeXOR.advantage_realGame_simGame C I H tw x D hfree hK htw]
  exact hccr _ (FreeXOR.isQueryBounded_reduction C I H tw x D)

end Instantiations

/-! ## Non-vacuity witness refutations -/

section Refutations

variable {Fn Λ σ τ ρ : Type} {Resource : Type*}

/-- Generic witness refutation for concrete authenticity (`autExperiment`). -/
theorem not_autWithin_of_witness {G : Scheme Fn}
    {Within : ℕ → Resource → (ℕ → AutAdversary Fn σ) → Prop} {ε : ℕ → Resource → ℝ≥0}
    {k : ℕ} {r : Resource} {A : ℕ → AutAdversary Fn σ}
    (hw : Within k r A) (hlt : ε k r < autAdvantage G k (A k)) :
    ¬ Game.SuccWithin (fun A k => ProbComp.eval (autExperiment G k (A k))) Within ε := by
  intro haut
  exact not_lt_of_ge (haut k r A hw) hlt

/-- Built-in concrete non-vacuity for authenticity: `PointPermute.scheme family` breaks concrete
authenticity at every bound `ε k r < 1` whenever `PointPermute.flipForger` is admitted. -/
theorem PointPermute.not_autWithin_flipForger {family : List Bool → List Bool → List Bool}
    {Within : ℕ → Resource → (ℕ → AutAdversary ValidCircuit Unit) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {k : ℕ} {r : Resource}
    (hw : Within k r fun _ => PointPermute.flipForger family) (hlt : ε k r < 1) :
    ¬ Game.SuccWithin
        (fun A k => ProbComp.eval (autExperiment (PointPermute.scheme family) k (A k)))
        Within ε :=
  not_autWithin_of_witness hw (by simpa [PointPermute.autAdvantage_flipForger] using hlt)

/-- Generic witness refutation for concrete `prv.ind` (`prvIndExperiment`). -/
theorem not_prvIndWithin_of_witness [DecidableEq Λ] {G : Scheme Fn} {Φ : SideInfo Fn Λ}
    {Within : ℕ → Resource → (ℕ → PrvIndAdversary Fn σ) → Prop} {ε : ℕ → Resource → ℝ≥0}
    {k : ℕ} {r : Resource} {A : ℕ → PrvIndAdversary Fn σ}
    (hw : Within k r A) (hlt : ε k r < prvIndAdvantage G Φ k (A k)) :
    ¬ Game.IndistinguishableWithin
        (fun A k => ProbComp.eval (prvIndExperiment G Φ k (A k) false))
        (fun A k => ProbComp.eval (prvIndExperiment G Φ k (A k) true)) Within ε := by
  intro hsec
  exact not_lt_of_ge (hsec k r A hw) hlt

/-- Generic witness refutation for concrete `prv.sim` (`prvSimExperiment`). -/
theorem not_prvSimWithin_of_witness {G : Scheme Fn} {Φ : SideInfo Fn Λ} {S : ℕ → PrvSimulator Λ}
    {Within : ℕ → Resource → (ℕ → PrvSimAdversary Fn σ) → Prop} {ε : ℕ → Resource → ℝ≥0}
    {k : ℕ} {r : Resource} {B : ℕ → PrvSimAdversary Fn σ}
    (hw : Within k r B) (hlt : ε k r < prvSimAdvantage G Φ k (S k) (B k)) :
    ¬ Game.IndistinguishableWithin
        (fun B k => ProbComp.eval (prvSimExperiment G Φ k (S k) (B k) false))
        (fun B k => ProbComp.eval (prvSimExperiment G Φ k (S k) (B k) true)) Within ε := by
  intro hsec
  exact not_lt_of_ge (hsec k r B hw) hlt

/-- Generic witness refutation for concrete `obv.ind` (`obvIndExperiment`). -/
theorem not_obvIndWithin_of_witness [DecidableEq Λ] {G : Scheme Fn} {Φ : SideInfo Fn Λ}
    {Within : ℕ → Resource → (ℕ → ObvIndAdversary Fn σ) → Prop} {ε : ℕ → Resource → ℝ≥0}
    {k : ℕ} {r : Resource} {A : ℕ → ObvIndAdversary Fn σ}
    (hw : Within k r A) (hlt : ε k r < obvIndAdvantage G Φ k (A k)) :
    ¬ Game.IndistinguishableWithin
        (fun A k => ProbComp.eval (obvIndExperiment G Φ k (A k) false))
        (fun A k => ProbComp.eval (obvIndExperiment G Φ k (A k) true)) Within ε := by
  intro hsec
  exact not_lt_of_ge (hsec k r A hw) hlt

/-- Generic witness refutation for concrete `obv.sim` (`obvSimExperiment`). -/
theorem not_obvSimWithin_of_witness {G : Scheme Fn} {Φ : SideInfo Fn Λ} {S : ℕ → ObvSimulator Λ}
    {Within : ℕ → Resource → (ℕ → ObvSimAdversary Fn σ) → Prop} {ε : ℕ → Resource → ℝ≥0}
    {k : ℕ} {r : Resource} {B : ℕ → ObvSimAdversary Fn σ}
    (hw : Within k r B) (hlt : ε k r < obvSimAdvantage G Φ k (S k) (B k)) :
    ¬ Game.IndistinguishableWithin
        (fun B k => ProbComp.eval (obvSimExperiment G Φ k (S k) (B k) false))
        (fun B k => ProbComp.eval (obvSimExperiment G Φ k (S k) (B k) true)) Within ε := by
  intro hsec
  exact not_lt_of_ge (hsec k r B hw) hlt

/-- Generic witness refutation for concrete adaptive `prv1` (`prv1Experiment`). -/
theorem not_prv1Within_of_witness {G : Scheme Fn} {Φ : SideInfo Fn Λ}
    {S : ℕ → Prv1Simulator Λ ρ}
    {Within : ℕ → Resource → (ℕ → Prv1Adversary Fn σ τ) → Prop} {ε : ℕ → Resource → ℝ≥0}
    {k : ℕ} {r : Resource} {A : ℕ → Prv1Adversary Fn σ τ}
    (hw : Within k r A) (hlt : ε k r < prv1Advantage G Φ k (S k) (A k)) :
    ¬ Game.IndistinguishableWithin
        (fun A k => ProbComp.eval (prv1Experiment G Φ k (S k) (A k) false))
        (fun A k => ProbComp.eval (prv1Experiment G Φ k (S k) (A k) true)) Within ε := by
  intro hsec
  exact not_lt_of_ge (hsec k r A hw) hlt

end Refutations

end Cslib.Crypto.Garbling
