/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Advantage
public import CslibFrontier.Crypto.Protocols.MPC.Asymptotic
public import CslibFrontier.Crypto.Protocols.MPC.CircuitEval
import CslibFrontier.Probability.PMF.Support
import Mathlib.Data.Fintype.Pi

/-!
# Concrete Semi-Honest Security, Correctness, and Refutations for GMW Circuit Evaluation

This module provides concrete `Game.IndistinguishableWithin` and `Game.SuccWithin` companions for
`CslibFrontier.Crypto.Protocols.MPC.CircuitEval`:

1. **Concrete semi-honest privacy (`Game.IndistinguishableWithin` with error `0`):**
   - `gmwCircuitRealGame`, `gmwCircuitIdealGame`: concrete distinguishing experiments between the
     real joint view-and-output distribution of `gmwCircuitProtocol m n k C` in `sharedMulWorld m`
     and the ideal execution of `circuitFunctionality m n k C` with simulator `gmwCircuitSim`.
   - `gmwCircuit_semiHonestAdvantage_eq_zero`, `gmwCircuit_indistinguishableWithin`,
     `gmwCircuit_indistinguishableWithin_proper`: exact zero-advantage concrete security over any
     resource predicate `Within` (both for all coalitions and explicitly for proper coalitions
     `I ≠ Finset.univ`).
   - `gmwCircuitRealViewGame`, `eval_gmwCircuit_views_restrict_eq`,
     `gmwCircuitView_indistinguishableWithin_proper`: view-only input-hiding for proper coalitions
     `I ≠ Finset.univ` on any two input tuples agreeing on `I` and on `I`'s functionality outputs.
   - `protocolFamily_indistinguishableWithin_of_perfect`: zero-error concrete family
     indistinguishability connecting to `ProtocolFamily.realGame` and `ProtocolFamily.idealGame`.
2. **Concrete output correctness (`Game.SuccWithin` with error `0`):**
   - `gmwCircuitCorrectErrorGame`, `gmwCircuit_correctness_succWithin`: lifts
     `snd_eq_circuitFunctionality_of_mem_support_evalWith` to `0`-error concrete `Game.SuccWithin`
     security against arbitrary output-error detectors.
3. **Concrete distinguishing & correctness-failure refutations over arbitrary `{Within}`:**
   - `gmwJointOutputDistinguisher`, `advantage_gmwCircuitRealGame_ne_output`,
     `not_gmwCircuit_indistinguishableWithin_of_ne_output`: exact `1`-advantage distinguishing
     refutation whenever two inputs yield distinct functionality outputs.
   - `gmwFullCoalitionInputDistinguisher`, `advantage_gmwCircuitRealViewGame_univ_ne`,
     `not_gmwCircuitView_univ_indistinguishableWithin_of_ne`: exact `1`-advantage full-coalition
     (`I = Finset.univ`) input-distinguishing refutation even when functionality outputs agree.
   - `wrongCircuitProtocol`, `alwaysTrueOutputTester`, `not_wrongCircuit_correctness_succWithin`:
     exact `1`-probability correctness failure when outputs are negated.

All bounds in the `sharedMulWorld m`-hybrid model are statistical (`0` error over arbitrary
`{Within}`); simulator polynomial-time efficiency is only certified after composing with
`OT₁⁴` in `CslibFrontier.Crypto.Protocols.MPC.PolyTime`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.gmwCircuitRealGame`,
  `Cslib.Crypto.Protocols.MPC.gmwCircuitIdealGame`: concrete joint view-and-output games for
  `gmwCircuitProtocol`.
* `Cslib.Crypto.Protocols.MPC.gmwCircuitRealViewGame`: concrete coalition view-only game.
* `Cslib.Crypto.Protocols.MPC.gmwCircuitCorrectErrorGame`: concrete output-correctness failure game.
* `Cslib.Crypto.Protocols.MPC.gmwJointOutputDistinguisher`,
  `Cslib.Crypto.Protocols.MPC.gmwFullCoalitionInputDistinguisher`,
  `Cslib.Crypto.Protocols.MPC.wrongCircuitProtocol`: explicit concrete refutation witnesses.

## Main results

* `Cslib.Crypto.Protocols.MPC.gmwCircuit_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.gmwCircuit_indistinguishableWithin_proper`: concrete `0`-error
  semi-honest indistinguishability for `gmwCircuitProtocol`.
* `Cslib.Crypto.Protocols.MPC.gmwCircuitView_indistinguishableWithin_proper`: concrete `0`-error
  proper-coalition view hiding under matching `I`-inputs and `I`-outputs.
* `Cslib.Crypto.Protocols.MPC.gmwCircuit_correctness_succWithin`: concrete `0`-error circuit
  correctness in `Game.SuccWithin`.
* `Cslib.Crypto.Protocols.MPC.not_gmwCircuit_indistinguishableWithin_of_ne_output`,
  `Cslib.Crypto.Protocols.MPC.not_gmwCircuitView_univ_indistinguishableWithin_of_ne`,
  `Cslib.Crypto.Protocols.MPC.not_wrongCircuit_correctness_succWithin`: arbitrary-`{Within}`
  concrete refutations.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Probability Cslib.ProbComp Cslib.Crypto Cslib.Circuits
open scoped ENNReal NNReal

section Games

variable (m n k : ℕ) [NeZero m]
  (C : Cslib.Circuits.Circuit Boolean.signature (m * n) (m * k))
  (I : Finset (Fin m)) (x : (i : Fin m) → BitString n)

/-- Shorthand for the coalition view-and-output pair type of `gmwCircuitProtocol m n k C`. -/
abbrev GMWCircuitJoint (I : Finset (Fin m)) : Type :=
  ((i : I) → PartyView (fun _ => BitString n) (fun _ => Fin n → Fin (m - 1) → Bool)
    (gmwCircuitSchedule m n k C) i.val) × ((i : Fin m) → BitString k)

/-- Shorthand for the coalition view tuple type of `gmwCircuitProtocol m n k C`. -/
abbrev GMWCircuitViews (I : Finset (Fin m)) : Type :=
  (i : I) → PartyView (fun _ => BitString n) (fun _ => Fin n → Fin (m - 1) → Bool)
    (gmwCircuitSchedule m n k C) i.val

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
  rw [Game.advantage_comm]
  exact (perfectSemiHonestPrivate_gmwCircuit m n k C).semiHonestAdvantage_eq_zero I x D

/-- **Concrete `0`-error semi-honest privacy** of `gmwCircuitProtocol m n k C` in `sharedMulWorld m`
against any concrete resource predicate `Within`. -/
theorem gmwCircuit_indistinguishableWithin {Resource : Type*} (I : Finset (Fin m))
    (Within : ℕ → Resource → (GMWCircuitJoint m n k C I → ProbComp Bool) → Prop)
    (x : (i : Fin m) → BitString n) :
    Game.IndistinguishableWithin (gmwCircuitRealGame m n k C I x)
      (gmwCircuitIdealGame m n k C I x) Within (fun _ _ => 0) :=
  fun _ _ _ _ => le_of_eq (gmwCircuit_semiHonestAdvantage_eq_zero m n k C I x _ _)

/-- **Concrete `0`-error proper-coalition privacy** (`I ≠ Finset.univ`) of
`gmwCircuitProtocol m n k C` over any concrete resource predicate `Within`. -/
theorem gmwCircuit_indistinguishableWithin_proper {Resource : Type*} {I : Finset (Fin m)}
    (Within : ℕ → Resource → (GMWCircuitJoint m n k C I → ProbComp Bool) → Prop)
    (_hI : I ≠ Finset.univ) (x : (i : Fin m) → BitString n) :
    Game.IndistinguishableWithin (gmwCircuitRealGame m n k C I x)
      (gmwCircuitIdealGame m n k C I x) Within (fun _ _ => 0) :=
  gmwCircuit_indistinguishableWithin m n k C I Within x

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

/-- Two input tuples `x₀, x₁` that agree on a proper coalition `I ≠ Finset.univ` and produce equal
functionality outputs on `I` induce identical coalition view distributions in `gmwCircuitProtocol`.
-/
theorem eval_gmwCircuit_views_restrict_eq {I : Finset (Fin m)} (_hI : I ≠ Finset.univ)
    {x₀ x₁ : (i : Fin m) → BitString n} (hx : I.restrict x₀ = I.restrict x₁)
    (hy : I.restrict (circuitFunctionality m n k C x₀) =
      I.restrict (circuitFunctionality m n k C x₁)) :
    ((gmwCircuitProtocol m n k C).evalWith (sharedMulWorld m) x₀).map (fun r => I.restrict r.1) =
      ((gmwCircuitProtocol m n k C).evalWith (sharedMulWorld m) x₁).map
        (fun r => I.restrict r.1) := by
  rw [eval_gmwCircuit_views_restrict_eq_sim, eval_gmwCircuit_views_restrict_eq_sim, hx, hy]

/-- **Concrete `0`-error proper-coalition view hiding** (`I ≠ Finset.univ`): any two input tuples
agreeing on `I` and on `I`'s functionality outputs have distinguishing advantage `0` on
`gmwCircuitRealViewGame` over any resource predicate `Within`. -/
theorem gmwCircuitView_indistinguishableWithin_proper {Resource : Type*}
    {I : Finset (Fin m)} (hI : I ≠ Finset.univ)
    (Within : ℕ → Resource → (GMWCircuitViews m n k C I → ProbComp Bool) → Prop)
    {x₀ x₁ : (i : Fin m) → BitString n} (hx : I.restrict x₀ = I.restrict x₁)
    (hy : I.restrict (circuitFunctionality m n k C x₀) =
      I.restrict (circuitFunctionality m n k C x₁)) :
    Game.IndistinguishableWithin (gmwCircuitRealViewGame m n k C I x₀)
      (gmwCircuitRealViewGame m n k C I x₁) Within (fun _ _ => 0) := by
  intro _ _ D _
  simp only [gmwCircuitRealViewGame, eval_gmwCircuit_views_restrict_eq m n k C hI hx hy,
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
  suffices h0 : gmwCircuitCorrectErrorGame m n k C x (gmwCircuitProtocol m n k C) A r true = 0 by
    simp [Game.succProbability, h0]
  simp only [gmwCircuitCorrectErrorGame, PMF.bind_apply, tsum_eq_zero_iff]
  intro r
  by_cases hr : r ∈ ((gmwCircuitProtocol m n k C).evalWith (sharedMulWorld m) x).support
  · have hout := snd_eq_circuitFunctionality_of_mem_support_evalWith C x hr
    simp [hout]
  · rw [PMF.mem_support_iff, not_not] at hr
    simp [hr]

omit [NeZero m] in
/-- Concrete zero-error family indistinguishability for any `ProtocolFamily m` whose concrete
realizations are perfectly semi-honest private with simulator family `S`, over arbitrary environment
resource predicates `Within`. -/
theorem protocolFamily_indistinguishableWithin_of_perfect {P : ProtocolFamily m} {Resource : Type*}
    (setup : ℕ → PMF P.Desc) (I : Finset (Fin m)) (S : SimulatorFamily P I)
    (Within : ℕ → Resource → Environment P I → Prop)
    (hperf : ∀ n d x, ProbComp.eval (idealJoint (P.functionality n d) I (S n d) x) =
      (P.protocol n d).realJoint (P.world n d) I x) :
    Game.IndistinguishableWithin (P.realGame setup I) (P.idealGame setup I S) Within
      (fun _ _ => 0) := by
  intro κ _ Z _
  rw [ProtocolFamily.realGame_eq_idealGame (setup := setup) (I := I) hperf Z κ, Game.advantage_self]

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
  classical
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

/-- Explicit full-coalition (`I = Finset.univ`) concrete view distinguisher reading party `j`'s
input from `views ⟨j, Finset.mem_univ j⟩.input`. -/
@[expose] def gmwFullCoalitionInputDistinguisher (j : Fin m) (target : BitString n) :
    GMWCircuitViews m n k C Finset.univ → ProbComp Bool :=
  fun v => pure (decide ((v ⟨j, Finset.mem_univ j⟩).input = target))

/-- Against the full coalition `I = Finset.univ`, `gmwFullCoalitionInputDistinguisher` achieves
exact advantage `1` between any two input tuples differing at party `j` (even when
`circuitFunctionality` is constant). -/
theorem advantage_gmwCircuitRealViewGame_univ_ne (j : Fin m) {x₀ x₁ : (i : Fin m) → BitString n}
    (hne : x₀ j ≠ x₁ j) (r : ℕ) :
    Game.advantage
      (gmwCircuitRealViewGame m n k C Finset.univ x₀
        (gmwFullCoalitionInputDistinguisher m n k C j (x₀ j)) r)
      (gmwCircuitRealViewGame m n k C Finset.univ x₁
        (gmwFullCoalitionInputDistinguisher m n k C j (x₀ j)) r) = 1 := by
  classical
  have heval : ∀ x : (i : Fin m) → BitString n,
      gmwCircuitRealViewGame m n k C Finset.univ x
        (gmwFullCoalitionInputDistinguisher m n k C j (x₀ j)) r =
        PMF.pure (decide (x j = x₀ j)) := by
    intro x
    simp only [gmwCircuitRealViewGame, Protocol.evalWith_eq, PMF.map_bind, PMF.bind_bind]
    refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun coins _ => ?_
    refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun recv hrecv => ?_
    rw [PMF.mem_support_map_iff] at hrecv
    obtain ⟨res, hres, rfl⟩ := hrecv
    rw [PMF.mem_support_map_iff] at hres
    obtain ⟨st', _, rfl⟩ := hres
    simp only [gmwFullCoalitionInputDistinguisher, ProbComp.eval_pure, Finset.restrict]
    by_cases hx : x j = x₀ j <;> simp [hx]
  rw [heval x₀, heval x₁, decide_eq_true rfl, decide_eq_false hne.symm]
  simp [Game.advantage, Game.succProbability]

/-- **Full-coalition view refutation** over arbitrary `{Within}`: `gmwCircuitRealViewGame` at
`I = Finset.univ` refutes any bound `ε κ r < 1` whenever `x₀ j ≠ x₁ j` and `Within` admits
`gmwFullCoalitionInputDistinguisher`. -/
theorem not_gmwCircuitView_univ_indistinguishableWithin_of_ne {Resource : Type*}
    {Within : ℕ → Resource → (GMWCircuitViews m n k C Finset.univ → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (j : Fin m) {x₀ x₁ : (i : Fin m) → BitString n}
    (hne : x₀ j ≠ x₁ j) {κ : ℕ} {r : Resource}
    (hD : Within κ r (gmwFullCoalitionInputDistinguisher m n k C j (x₀ j))) (hlt : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin (gmwCircuitRealViewGame m n k C Finset.univ x₀)
        (gmwCircuitRealViewGame m n k C Finset.univ x₁) Within ε := by
  intro h
  have hadv := h κ r (gmwFullCoalitionInputDistinguisher m n k C j (x₀ j)) hD
  rw [advantage_gmwCircuitRealViewGame_univ_ne m n k C j hne κ] at hadv
  exact (hlt.trans_le hadv).false

/-- Negate the outputs of a `Steps` tree while keeping all communication rounds unchanged. -/
@[expose] def mapNegOutSteps {m k : ℕ} {State : Fin m → Type} {sc : Schedule m (sharedMulSpec m)}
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
@[expose] noncomputable def wrongCircuitProtocol :
    Protocol m (sharedMulSpec m) (gmwCircuitSchedule m n k C)
      (fun _ => BitString n) (fun _ => Fin n → Fin (m - 1) → Bool) (fun _ => BitString k) where
  sampleCoins := (gmwCircuitProtocol m n k C).sampleCoins
  steps := mapNegOutSteps (gmwCircuitProtocol m n k C).steps

/-- Constant `true` output-error tester used against `wrongCircuitProtocol`. -/
@[expose] def alwaysTrueOutputTester : ((i : Fin m) → BitString k) → ProbComp Bool :=
  fun _ => pure true

/-- When `0 < k`, `wrongCircuitProtocol` fails output correctness with probability `1` against
`alwaysTrueOutputTester`, refuting concrete `Game.SuccWithin` below `1` over arbitrary
`{Within}`. -/
theorem not_wrongCircuit_correctness_succWithin {Resource : Type*} (hk : 0 < k)
    (x : (i : Fin m) → BitString n)
    {Within : ℕ → Resource → (((i : Fin m) → BitString k) → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource}
    (hA : Within κ r (alwaysTrueOutputTester m k)) (hlt : ε κ r < 1) :
    ¬ Game.SuccWithin
        (gmwCircuitCorrectErrorGame m n k C x (wrongCircuitProtocol m n k C)) Within ε := by
  classical
  have hrun : (wrongCircuitProtocol m n k C).evalWith (sharedMulWorld m) x =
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
  have hgame : gmwCircuitCorrectErrorGame m n k C x (wrongCircuitProtocol m n k C)
      (alwaysTrueOutputTester m k) κ = PMF.pure true := by
    rw [gmwCircuitCorrectErrorGame, hrun, PMF.bind_map]
    refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun res hres => ?_
    have hout := snd_eq_circuitFunctionality_of_mem_support_evalWith C x hres
    have hneq : (fun i idx => !(res.2 i idx)) ≠ circuitFunctionality m n k C x := by
      intro heq
      have hbit := congrFun (congrFun heq ⟨0, NeZero.pos m⟩) ⟨0, hk⟩
      rw [hout] at hbit
      cases circuitFunctionality m n k C x ⟨0, NeZero.pos m⟩ ⟨0, hk⟩ <;> simp at hbit
    simp [hneq, alwaysTrueOutputTester, ProbComp.eval_pure]
  intro hsucc
  have hle := hsucc κ r (alwaysTrueOutputTester m k) hA
  rw [hgame] at hle
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hle
  exact (hlt.trans_le hle).false

end Attacks

end Cslib.Crypto.Protocols.MPC
