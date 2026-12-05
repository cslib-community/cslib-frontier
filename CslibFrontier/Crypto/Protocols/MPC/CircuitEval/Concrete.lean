/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.CircuitEval
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete Semi-Honest Security, Correctness, and Refutations for GMW Circuit Evaluation

This module provides concrete `Game.IndistinguishableWithin` and `Game.SuccWithin` companions for
`CslibFrontier.Crypto.Protocols.MPC.CircuitEval`:

1. **Concrete semi-honest privacy (`Game.IndistinguishableWithin` with error `0`):**
   - `gmwCircuitRealGame`, `gmwCircuitIdealGame`: concrete distinguishing experiments between the
     real joint view-and-output distribution of `gmwCircuitProtocol m n k C` in `sharedMulWorld m`
     and the ideal execution of `circuitFunctionality m n k C` with simulator `gmwCircuitSim`.
   - `gmwCircuit_semiHonestAdvantage_eq_zero`, `gmwCircuit_indistinguishableWithin`: exact
     zero-advantage concrete security over any resource predicate `Within` and any coalition `I`.
   - `gmwCircuitRealViewGame`, `eval_gmwCircuit_views_restrict_eq`,
     `gmwCircuitView_indistinguishableWithin`: view-only input-hiding for any coalition `I` on any
     two input tuples agreeing on `I` and on `I`'s functionality outputs.
2. **Concrete output correctness (`Game.SuccWithin` with error `0`):**
   - `gmwCircuitCorrectErrorGame`, `gmwCircuit_correctness_succWithin`: lifts
     `snd_eq_circuitFunctionality_of_mem_support_evalWith` to `0`-error concrete `Game.SuccWithin`
     security against arbitrary output-error detectors.
3. **Concrete distinguishing & correctness-failure refutations over arbitrary `{Within}`:**
   - `gmwJointOutputDistinguisher`, `advantage_gmwCircuitRealGame_ne_output`,
     `not_gmwCircuit_indistinguishableWithin_of_ne_output`: exact `1`-advantage distinguishing
     refutation whenever two inputs yield distinct functionality outputs.
   - `gmwCoalitionInputDistinguisher`, `advantage_gmwCircuitRealViewGame_ne`,
     `not_gmwCircuitView_indistinguishableWithin_of_ne`: exact `1`-advantage coalition input
     distinguishing whenever `j ∈ I` has distinct inputs (e.g. `I = Finset.univ` even when
     functionality outputs agree).
   - `wrongCircuitProtocol`, `evalWith_wrongCircuitProtocol`,
     `not_wrongCircuit_correctness_succWithin`: exact `1`-probability correctness failure against
     `fun _ => pure true` when outputs are negated.

All bounds in the `sharedMulWorld m`-hybrid model are statistical (`0` error over arbitrary
`{Within}` with unrestricted `ProbComp` simulation); simulator polynomial-time efficiency is only
certified after composing with `OT₁⁴` in `CslibFrontier.Crypto.Protocols.MPC.PolyTime`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.gmwCircuitRealGame`,
  `Cslib.Crypto.Protocols.MPC.gmwCircuitIdealGame`: concrete joint view-and-output games for
  `gmwCircuitProtocol`.
* `Cslib.Crypto.Protocols.MPC.gmwCircuitRealViewGame`: concrete coalition view-only game.
* `Cslib.Crypto.Protocols.MPC.gmwCircuitCorrectErrorGame`: concrete output-correctness failure game.
* `Cslib.Crypto.Protocols.MPC.gmwJointOutputDistinguisher`,
  `Cslib.Crypto.Protocols.MPC.gmwCoalitionInputDistinguisher`,
  `Cslib.Crypto.Protocols.MPC.wrongCircuitProtocol`: explicit concrete refutation witnesses.

## Main results

* `Cslib.Crypto.Protocols.MPC.gmwCircuit_indistinguishableWithin`: concrete `0`-error semi-honest
  indistinguishability for `gmwCircuitProtocol`.
* `Cslib.Crypto.Protocols.MPC.gmwCircuitView_indistinguishableWithin`: concrete `0`-error coalition
  view hiding under matching `I`-inputs and `I`-outputs.
* `Cslib.Crypto.Protocols.MPC.gmwCircuit_correctness_succWithin`: concrete `0`-error circuit
  correctness in `Game.SuccWithin`.
* `Cslib.Crypto.Protocols.MPC.evalWith_wrongCircuitProtocol`,
  `Cslib.Crypto.Protocols.MPC.not_gmwCircuit_indistinguishableWithin_of_ne_output`,
  `Cslib.Crypto.Protocols.MPC.not_gmwCircuitView_indistinguishableWithin_of_ne`,
  `Cslib.Crypto.Protocols.MPC.not_wrongCircuit_correctness_succWithin`: behavioral specification
  for `wrongCircuitProtocol` and arbitrary-`{Within}` concrete refutations.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Probability Cslib.ProbComp Cslib.Crypto Cslib.Circuits
open scoped NNReal

section Games

variable (m n k : ℕ) [NeZero m]
  (C : Cslib.Circuits.Circuit Boolean.signature (m * n) (m * k))
  (I : Finset (Fin m)) (x : (i : Fin m) → BitString n)

/-- Shorthand for the coalition view tuple type of `gmwCircuitProtocol m n k C`. -/
abbrev GMWCircuitViews (I : Finset (Fin m)) : Type :=
  (i : I) → PartyView (fun _ => BitString n) (fun _ => Fin n → Fin (m - 1) → Bool)
    (gmwCircuitSchedule m n k C) i.val

/-- Shorthand for the coalition view-and-output pair type of `gmwCircuitProtocol m n k C`. -/
abbrev GMWCircuitJoint (I : Finset (Fin m)) : Type :=
  GMWCircuitViews m n k C I × ((i : Fin m) → BitString k)

/-- Real concrete semi-honest game for `gmwCircuitProtocol m n k C`: runs the real joint
distribution in `sharedMulWorld m` on input `x` and feeds `(views_I, outputs)` to `D`. -/
@[expose] noncomputable def gmwCircuitRealGame
    (D : GMWCircuitJoint m n k C I → ProbComp Bool) (_ : ℕ) : Game :=
  ((gmwCircuitProtocol m n k C).realJoint (sharedMulWorld m) I x).bind fun r =>
    ProbComp.eval (D r)

/-- Ideal concrete semi-honest game for `circuitFunctionality m n k C`: runs `idealJoint` with
simulator `gmwCircuitSim m n k C I` on input `x` and feeds `(views_I, outputs)` to `D`. -/
@[expose] noncomputable def gmwCircuitIdealGame
    (D : GMWCircuitJoint m n k C I → ProbComp Bool) (_ : ℕ) : Game :=
  ProbComp.eval (idealJoint (Functionality.ofDeterministic (circuitFunctionality m n k C)) I
    (gmwCircuitSim m n k C I) x >>= D)

/-- Concrete coalition view-only game for `gmwCircuitProtocol m n k C`: runs the protocol in
`sharedMulWorld m` on input `x` and gives only the coalition views `I.restrict r.1` to `D`. -/
@[expose] noncomputable def gmwCircuitRealViewGame
    (D : GMWCircuitViews m n k C I → ProbComp Bool) (_ : ℕ) : Game :=
  (((gmwCircuitProtocol m n k C).evalWith (sharedMulWorld m) x).map
    (fun r => I.restrict r.1)).bind fun v => ProbComp.eval (D v)

/-- Concrete output-correctness failure game for a `gmwCircuitSchedule`-protocol `proto`: outputs
`true` when `proto` produces an output tuple differing from `circuitFunctionality m n k C x` and
tester `A` accepts the output tuple. -/
@[expose] noncomputable def gmwCircuitCorrectErrorGame
    (proto : Protocol m (sharedMulSpec m) (gmwCircuitSchedule m n k C)
      (fun _ => BitString n) (fun _ => Fin n → Fin (m - 1) → Bool) (fun _ => BitString k))
    (A : ((i : Fin m) → BitString k) → ProbComp Bool) (_ : ℕ) : Game :=
  (proto.evalWith (sharedMulWorld m) x).bind fun r =>
    if r.2 = circuitFunctionality m n k C x then PMF.pure false else ProbComp.eval (A r.2)

end Games

/-! ### Concrete zero-error security and correctness for `gmwCircuitProtocol` -/

section Positive

variable (m n k : ℕ) [NeZero m]
  (C : Cslib.Circuits.Circuit Boolean.signature (m * n) (m * k))

/-- `gmwCircuitProtocol` has exact distinguishing advantage `0` against `gmwCircuitSim` for every
coalition `I`, input tuple `x`, and distinguisher `D`. -/
theorem gmwCircuit_semiHonestAdvantage_eq_zero (I : Finset (Fin m)) (x : (i : Fin m) → BitString n)
    (D : GMWCircuitJoint m n k C I → ProbComp Bool) (r : ℕ) :
    Game.advantage (gmwCircuitRealGame m n k C I x D r) (gmwCircuitIdealGame m n k C I x D r) =
      0 := by
  simp only [gmwCircuitRealGame, gmwCircuitIdealGame, ProbComp.eval_bind,
    (perfectSemiHonestPrivate_gmwCircuit m n k C I x).symm, Game.advantage_self]

/-- **Concrete `0`-error semi-honest privacy** of `gmwCircuitProtocol m n k C` in `sharedMulWorld m`
against any concrete resource predicate `Within` (using the unrestricted `ProbComp` simulator
`gmwCircuitSim m n k C I`). -/
theorem gmwCircuit_indistinguishableWithin {Resource : Type*} (I : Finset (Fin m))
    (Within : ℕ → Resource → (GMWCircuitJoint m n k C I → ProbComp Bool) → Prop)
    (x : (i : Fin m) → BitString n) :
    Game.IndistinguishableWithin (gmwCircuitRealGame m n k C I x)
      (gmwCircuitIdealGame m n k C I x) Within (fun _ _ => 0) :=
  fun _ _ _ _ => le_of_eq (gmwCircuit_semiHonestAdvantage_eq_zero m n k C I x _ _)

/-- The real coalition view marginal of `gmwCircuitProtocol` equals running `gmwCircuitSim` on the
coalition's inputs and outputs. -/
theorem eval_gmwCircuit_views_restrict_eq_sim (I : Finset (Fin m))
    (x : (i : Fin m) → BitString n) :
    ((gmwCircuitProtocol m n k C).evalWith (sharedMulWorld m) x).map (fun r => I.restrict r.1) =
      ProbComp.eval (gmwCircuitSim m n k C I (I.restrict x)
        (I.restrict (circuitFunctionality m n k C x))) := by
  have hpriv := congrArg (PMF.map Prod.fst)
    (perfectSemiHonestPrivate_gmwCircuit m n k C I x).symm
  simp only [Protocol.realJoint, idealJoint, Functionality.ofDeterministic, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.pure_bind, PMF.map_comp, PMF.map_bind, PMF.pure_map,
    PMF.bind_pure] at hpriv
  exact hpriv

/-- Any two input tuples `x₀, x₁` that agree on coalition `I` and produce equal functionality
outputs on `I` induce identical coalition view distributions in `gmwCircuitProtocol`. -/
theorem eval_gmwCircuit_views_restrict_eq {I : Finset (Fin m)}
    {x₀ x₁ : (i : Fin m) → BitString n} (hx : I.restrict x₀ = I.restrict x₁)
    (hy : I.restrict (circuitFunctionality m n k C x₀) =
      I.restrict (circuitFunctionality m n k C x₁)) :
    ((gmwCircuitProtocol m n k C).evalWith (sharedMulWorld m) x₀).map (fun r => I.restrict r.1) =
      ((gmwCircuitProtocol m n k C).evalWith (sharedMulWorld m) x₁).map
        (fun r => I.restrict r.1) := by
  rw [eval_gmwCircuit_views_restrict_eq_sim, eval_gmwCircuit_views_restrict_eq_sim, hx, hy]

/-- **Concrete `0`-error coalition view hiding**: any two input tuples agreeing on `I` and on `I`'s
functionality outputs have distinguishing advantage `0` on `gmwCircuitRealViewGame` over any
resource predicate `Within`. -/
theorem gmwCircuitView_indistinguishableWithin {Resource : Type*} {I : Finset (Fin m)}
    (Within : ℕ → Resource → (GMWCircuitViews m n k C I → ProbComp Bool) → Prop)
    {x₀ x₁ : (i : Fin m) → BitString n} (hx : I.restrict x₀ = I.restrict x₁)
    (hy : I.restrict (circuitFunctionality m n k C x₀) =
      I.restrict (circuitFunctionality m n k C x₁)) :
    Game.IndistinguishableWithin (gmwCircuitRealViewGame m n k C I x₀)
      (gmwCircuitRealViewGame m n k C I x₁) Within (fun _ _ => 0) := by
  intro _ _ D _
  simp only [gmwCircuitRealViewGame, eval_gmwCircuit_views_restrict_eq m n k C hx hy,
    Game.advantage_self, le_refl]

/-- **Concrete `0`-error output correctness** (`Game.SuccWithin`) of `gmwCircuitProtocol m n k C`:
against every output-error tester `A` and resource predicate `Within`, the probability of
producing an output other than `circuitFunctionality m n k C x` is `0`. -/
theorem gmwCircuit_correctness_succWithin {Resource : Type*}
    (x : (i : Fin m) → BitString n)
    (Within : ℕ → Resource → (((i : Fin m) → BitString k) → ProbComp Bool) → Prop) :
    Game.SuccWithin (gmwCircuitCorrectErrorGame m n k C x (gmwCircuitProtocol m n k C)) Within
      (fun _ _ => 0) := by
  intro r _ A _
  have hgame : gmwCircuitCorrectErrorGame m n k C x (gmwCircuitProtocol m n k C) A r =
      PMF.pure false := by
    rw [gmwCircuitCorrectErrorGame]
    refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun res hres => ?_
    have hout := snd_eq_circuitFunctionality_of_mem_support_evalWith C x hres
    simp [hout]
  simp [Game.succProbability, hgame]

end Positive

/-! ### Concrete distinguishing and correctness refutations -/

section Attacks

variable (m n k : ℕ) [NeZero m]
  (C : Cslib.Circuits.Circuit Boolean.signature (m * n) (m * k))

/-- Explicit concrete distinguisher that checks whether the joint output tuple equals the target
output tuple `circuitFunctionality m n k C x₀`. -/
@[expose] def gmwJointOutputDistinguisher (I : Finset (Fin m))
    (x₀ : (i : Fin m) → BitString n) :
    GMWCircuitJoint m n k C I → ProbComp Bool :=
  fun r => pure (decide (r.2 = circuitFunctionality m n k C x₀))

/-- Evaluating `gmwCircuitRealGame` on `gmwJointOutputDistinguisher m n k C I x₀` yields `true`
with probability `1` on `x₀`, and `0` on any `x₁` producing a distinct functionality output. -/
theorem succProbability_gmwCircuitRealGame_outputDistinguisher (I : Finset (Fin m))
    {x₀ x₁ : (i : Fin m) → BitString n}
    (hne : circuitFunctionality m n k C x₀ ≠ circuitFunctionality m n k C x₁) (r : ℕ) :
    Game.succProbability
        (gmwCircuitRealGame m n k C I x₀ (gmwJointOutputDistinguisher m n k C I x₀) r) = 1 ∧
      Game.succProbability
        (gmwCircuitRealGame m n k C I x₁ (gmwJointOutputDistinguisher m n k C I x₀) r) = 0 := by
  have heval : ∀ x : (i : Fin m) → BitString n,
      gmwCircuitRealGame m n k C I x (gmwJointOutputDistinguisher m n k C I x₀) r =
        PMF.pure (decide (circuitFunctionality m n k C x = circuitFunctionality m n k C x₀)) := by
    intro x
    simp only [gmwCircuitRealGame, gmwJointOutputDistinguisher, Protocol.realJoint, PMF.bind_map,
      ProbComp.eval_pure]
    refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun res hres => ?_
    simp [snd_eq_circuitFunctionality_of_mem_support_evalWith C x hres]
  rw [heval x₀, heval x₁, decide_eq_true rfl, decide_eq_false hne.symm]
  simp [Game.succProbability]

/-- Exact `1` distinguishing advantage on `gmwCircuitRealGame` whenever two inputs produce distinct
functionality outputs (showing input privacy without matching outputs fails even for proper
coalitions). -/
theorem advantage_gmwCircuitRealGame_ne_output (I : Finset (Fin m))
    {x₀ x₁ : (i : Fin m) → BitString n}
    (hne : circuitFunctionality m n k C x₀ ≠ circuitFunctionality m n k C x₁) (r : ℕ) :
    Game.advantage
      (gmwCircuitRealGame m n k C I x₀ (gmwJointOutputDistinguisher m n k C I x₀) r)
      (gmwCircuitRealGame m n k C I x₁ (gmwJointOutputDistinguisher m n k C I x₀) r) = 1 := by
  obtain ⟨h0, h1⟩ := succProbability_gmwCircuitRealGame_outputDistinguisher m n k C I hne r
  rw [Game.advantage, h0, h1]
  simp

/-- **Concrete output-revealing refutation** over arbitrary `{Within}`: whenever two input tuples
give distinct functionality outputs, no bound `ε κ r < 1` can hold on `gmwCircuitRealGame` when
`Within` admits `gmwJointOutputDistinguisher`. -/
theorem not_gmwCircuit_indistinguishableWithin_of_ne_output {Resource : Type*} (I : Finset (Fin m))
    {Within : ℕ → Resource → (GMWCircuitJoint m n k C I → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {x₀ x₁ : (i : Fin m) → BitString n}
    (hne : circuitFunctionality m n k C x₀ ≠ circuitFunctionality m n k C x₁)
    {κ : ℕ} {r : Resource}
    (hD : Within κ r (gmwJointOutputDistinguisher m n k C I x₀)) (hlt : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin (gmwCircuitRealGame m n k C I x₀)
        (gmwCircuitRealGame m n k C I x₁) Within ε := by
  intro h
  have hadv := h κ r (gmwJointOutputDistinguisher m n k C I x₀) hD
  rw [advantage_gmwCircuitRealGame_ne_output m n k C I hne κ] at hadv
  exact (hlt.trans_le hadv).false

/-- Explicit coalition concrete view distinguisher reading party `j ∈ I`'s input from
`(v ⟨j, hj⟩).input`. -/
@[expose] def gmwCoalitionInputDistinguisher (I : Finset (Fin m)) (j : Fin m) (hj : j ∈ I)
    (target : BitString n) : GMWCircuitViews m n k C I → ProbComp Bool :=
  fun v => pure (decide ((v ⟨j, hj⟩).input = target))

/-- Against any coalition `I` containing `j`, `gmwCoalitionInputDistinguisher` achieves exact
advantage `1` between any two input tuples differing at party `j` (even when `circuitFunctionality`
is constant, e.g. at `I = Finset.univ`). -/
theorem advantage_gmwCircuitRealViewGame_ne (I : Finset (Fin m)) (j : Fin m) (hj : j ∈ I)
    {x₀ x₁ : (i : Fin m) → BitString n} (hne : x₀ j ≠ x₁ j) (r : ℕ) :
    Game.advantage
      (gmwCircuitRealViewGame m n k C I x₀
        (gmwCoalitionInputDistinguisher m n k C I j hj (x₀ j)) r)
      (gmwCircuitRealViewGame m n k C I x₁
        (gmwCoalitionInputDistinguisher m n k C I j hj (x₀ j)) r) = 1 := by
  have heval : ∀ x : (i : Fin m) → BitString n,
      gmwCircuitRealViewGame m n k C I x
        (gmwCoalitionInputDistinguisher m n k C I j hj (x₀ j)) r =
        PMF.pure (decide (x j = x₀ j)) := by
    intro x
    simp only [gmwCircuitRealViewGame, Protocol.evalWith_eq, PMF.map_bind, PMF.bind_bind]
    refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun coins _ => ?_
    refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun recv hrecv => ?_
    rw [PMF.mem_support_map_iff] at hrecv
    obtain ⟨res, hres, rfl⟩ := hrecv
    rw [PMF.mem_support_map_iff] at hres
    obtain ⟨st', _, rfl⟩ := hres
    simp only [gmwCoalitionInputDistinguisher, ProbComp.eval_pure, Finset.restrict]
    by_cases hx : x j = x₀ j <;> simp [hx]
  rw [heval x₀, heval x₁, decide_eq_true rfl, decide_eq_false hne.symm]
  simp [Game.advantage, Game.succProbability]

/-- **Coalition view refutation** over arbitrary `{Within}`: whenever `j ∈ I` has `x₀ j ≠ x₁ j`
and `Within` admits `gmwCoalitionInputDistinguisher`, `gmwCircuitRealViewGame` refutes any bound
`ε κ r < 1`. -/
theorem not_gmwCircuitView_indistinguishableWithin_of_ne {Resource : Type*} (I : Finset (Fin m))
    {Within : ℕ → Resource → (GMWCircuitViews m n k C I → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (j : Fin m) (hj : j ∈ I) {x₀ x₁ : (i : Fin m) → BitString n}
    (hne : x₀ j ≠ x₁ j) {κ : ℕ} {r : Resource}
    (hD : Within κ r (gmwCoalitionInputDistinguisher m n k C I j hj (x₀ j))) (hlt : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin (gmwCircuitRealViewGame m n k C I x₀)
        (gmwCircuitRealViewGame m n k C I x₁) Within ε := by
  intro h
  have hadv := h κ r (gmwCoalitionInputDistinguisher m n k C I j hj (x₀ j)) hD
  rw [advantage_gmwCircuitRealViewGame_ne m n k C I j hj hne κ] at hadv
  exact (hlt.trans_le hadv).false

/-- Negate the outputs of a `Steps` tree while keeping all communication rounds unchanged. -/
private def mapNegOutSteps {m k : ℕ} {State : Fin m → Type} {sc : Schedule m (sharedMulSpec m)}
    (s : Steps State (fun _ => BitString k) sc) : Steps State (fun _ => BitString k) sc :=
  match s with
  | .done out => .done fun i st idx => !(out i st idx)
  | .message send next => .message send (mapNegOutSteps next)
  | .oracle query next => .oracle query (mapNegOutSteps next)

private theorem outputAt_mapNegOutSteps {m k : ℕ} {State : Fin m → Type}
    {sc : Schedule m (sharedMulSpec m)} (s : Steps State (fun _ => BitString k) sc)
    (i : Fin m) (st_i : State i) (recv_i : sc.Received i) :
    (mapNegOutSteps s).outputAt i st_i recv_i = fun idx => !(s.outputAt i st_i recv_i idx) := by
  cases s with
  | done _ => rfl
  | message _ next => exact outputAt_mapNegOutSteps next i (st_i, recv_i.1) recv_i.2
  | oracle _ next => exact outputAt_mapNegOutSteps next i (st_i, recv_i.1) recv_i.2

private theorem run_mapNegOutSteps {m k : ℕ} {State : Fin m → Type}
    {sc : Schedule m (sharedMulSpec m)} (s : Steps State (fun _ => BitString k) sc)
    (st : (i : Fin m) → State i) :
    (mapNegOutSteps s).run st = s.run st := by
  cases s with
  | done _ => rfl
  | message _ next | oracle _ next =>
    simp only [mapNegOutSteps, Steps.run, run_mapNegOutSteps next]

/-- Counterexample protocol on `gmwCircuitSchedule m n k C` that negates the outputs of
`gmwCircuitProtocol m n k C`. -/
noncomputable def wrongCircuitProtocol :
    Protocol m (sharedMulSpec m) (gmwCircuitSchedule m n k C)
      (fun _ => BitString n) (fun _ => Fin n → Fin (m - 1) → Bool) (fun _ => BitString k) where
  sampleCoins := (gmwCircuitProtocol m n k C).sampleCoins
  steps := mapNegOutSteps (gmwCircuitProtocol m n k C).steps

/-- Behavioral specification of `wrongCircuitProtocol m n k C`: executing it in `sharedMulWorld m`
preserves the exact view distribution of `gmwCircuitProtocol m n k C` while bitwise negating
every party's output vector. -/
theorem evalWith_wrongCircuitProtocol (x : (i : Fin m) → BitString n) :
    (wrongCircuitProtocol m n k C).evalWith (sharedMulWorld m) x =
      ((gmwCircuitProtocol m n k C).evalWith (sharedMulWorld m) x).map
        (fun res => (res.1, fun i idx => !(res.2 i idx))) := by
  rw [Protocol.evalWith_eq, Protocol.evalWith_eq, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  have hsteps : (wrongCircuitProtocol m n k C).steps.evalWith (sharedMulWorld m)
        (fun i => (x i, r i)) =
      (gmwCircuitProtocol m n k C).steps.evalWith (sharedMulWorld m) (fun i => (x i, r i)) := by
    simp only [Steps.evalWith, wrongCircuitProtocol, run_mapNegOutSteps]
  rw [hsteps, PMF.map_comp]
  refine congrArg (fun f => PMF.map f _) (funext fun recv => ?_)
  exact Prod.ext rfl (funext fun i => outputAt_mapNegOutSteps _ i _ _)

/-- When `0 < k`, `wrongCircuitProtocol` fails output correctness with probability `1` against
`fun _ => pure true`, refuting concrete `Game.SuccWithin` below `1` over arbitrary `{Within}`. -/
theorem not_wrongCircuit_correctness_succWithin {Resource : Type*} (hk : 0 < k)
    (x : (i : Fin m) → BitString n)
    {Within : ℕ → Resource → (((i : Fin m) → BitString k) → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource}
    (hA : Within κ r (fun _ => pure true)) (hlt : ε κ r < 1) :
    ¬ Game.SuccWithin
        (gmwCircuitCorrectErrorGame m n k C x (wrongCircuitProtocol m n k C)) Within ε := by
  have hgame : gmwCircuitCorrectErrorGame m n k C x (wrongCircuitProtocol m n k C)
      (fun _ => pure true) κ = PMF.pure true := by
    rw [gmwCircuitCorrectErrorGame, evalWith_wrongCircuitProtocol, PMF.bind_map]
    refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun res hres => ?_
    have hout := snd_eq_circuitFunctionality_of_mem_support_evalWith C x hres
    have hneq : (fun i idx => !(res.2 i idx)) ≠ circuitFunctionality m n k C x := by
      intro heq
      have hbit := congrFun (congrFun heq ⟨0, NeZero.pos m⟩) ⟨0, hk⟩
      rw [hout] at hbit
      cases circuitFunctionality m n k C x ⟨0, NeZero.pos m⟩ ⟨0, hk⟩ <;> simp at hbit
    simp [hneq, ProbComp.eval_pure]
  intro hsucc
  have hle := hsucc κ r (fun _ => pure true) hA
  rw [hgame] at hle
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hle
  exact (hlt.trans_le hle).false

end Attacks

end Cslib.Crypto.Protocols.MPC
