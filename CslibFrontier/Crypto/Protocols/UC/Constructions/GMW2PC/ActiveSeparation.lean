/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.GMW2PC.Protocol
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.PMF.Bind

/-!
# Active-OT-Corruption Integrity Break for `gmwActiveProtocol`

This module proves that composing `gmwHybrid andCircuit` with `fot Bool` under `UC.composeMulti`
(`gmwActiveProtocol andCircuit`) fails to UC-realize
`fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)` at `C = {0}`, with exact distinguishing
advantage `1` against every simulator.

## Scope and model limitations

* **Adversarial surface:** inside `gmwActiveProtocol`, only the `fot Bool` subroutine ports are
  actively adversarial (via `sessionRouter C`); the monolithic `gmwHybrid` machine keeps input
  sharing, local gates, and output reconstruction honest. Because a weaker adversary that deviates
  only on its `fot` inputs already achieves advantage `1`, the negative theorem
  `not_realizes_gmwActive_andCircuit` needs less adversarial power than an attack requiring full
  party deviation.
* **Degeneracy at `1 ∈ C`:** because `handleFinishMulGate` calls `queryOT _ 1 .query` on party
  `1`'s OT port and `sessionRouter {1}` returns `none` for corrupted party `1`, no `.and`/`.or`
  gate can ever complete when `1 ∈ C`. This deadlock is explicitly witnessed by
  `gmwActive_andCircuit_corrupt1_deadlock`.
* **View misreporting at `C = {0}`:** `handlePrepMulGate` records honest tables in `gateOTSent`
  even though `sessionRouter {0}` drops party `0`'s `queryOT _ 0 .send` calls.
* **Status of results:** all headline separation and deadlock theorems in this module are
  **original** formalizations in this repository's pull-based UC model (no active-security
  impossibility theorem endpoint in [Goldreich2004] or [Canetti2020] is claimed).

## Concrete attack witness (`andCircuit`, `C = {0}`)

For the single-gate conjunction circuit `andCircuit` delivering `x 0 0 && x 1 0` to both parties:

1. Honest party `1` submits `x₁ = false`.
2. Corrupted party `0` (`C = {0}`) submits `x₀ = false`, runs input sharing and `prepMulGate`,
   reads its own share `c₀ = mulShare0 .and a₀ b₀ r sc` and `a₁ = m₀ 0` from its passive view, and
   uses `sessionRouter {0}` to send deviated OT tables `⟨!c₀, !(xor c₀ a₁)⟩` into
   `slot andGate0 false` and `⟨false, false⟩` into `slot andGate0 true`.
3. Regardless of party `1`'s wire share `b₁`, party `1` computes `c₁ = !c₀` and outputs
   `c₀ ⊕ c₁ = true` with probability `1`.
4. In `fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)`, write-once input locking
   (`SFEState.monotone_of_mem_support_runFrom`) locks party `1`'s input at `false`, so no
   simulator can ever make honest party `1` output `true` (probability `0`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.GMW2PC.andCircuit`: one-gate two-party Boolean conjunction circuit.
* `Cslib.Crypto.Protocols.UC.GMW2PC.ActiveNetQ`, `Cslib.Crypto.Protocols.UC.GMW2PC.ActiveNetR`:
  network ports of `gmwActiveProtocol andCircuit` behind `dummyAdversary`.
* `Cslib.Crypto.Protocols.UC.GMW2PC.maliciousAndEnv`: distinguishing environment for `C = {0}`
  making `13` queries (proved call budget `Polynomial.C 13`).

## Main results

* `Cslib.Crypto.Protocols.UC.GMW2PC.eval_exec_fsfe_maliciousAndEnv`: ideal execution accepts with
  probability `0` for every simulator `S`.
* `Cslib.Crypto.Protocols.UC.GMW2PC.eval_exec_gmwActive_maliciousAndEnv`: real `gmwActiveProtocol`
  execution at `C = {0}` accepts with probability `1`.
* `Cslib.Crypto.Protocols.UC.GMW2PC.advantage_gmwActive_andCircuit_eq_one`: distinguishing advantage
  equals `1` against every simulator `S`.
* `Cslib.Crypto.Protocols.UC.GMW2PC.not_realizes_gmwActive_andCircuit`: `gmwActiveProtocol
  andCircuit` does not UC-realize `fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)`.
* `Cslib.Crypto.Protocols.UC.GMW2PC.gmwActive_andCircuit_corrupt1_deadlock`: at `C = {1}`,
  `finishMulGate` cannot advance `gateDone` past `0`.
-/

namespace Cslib.Crypto.Protocols.UC.GMW2PC

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open Cslib.Crypto.Protocols.MPC (circuitFunctionality)
open scoped NNReal

public section

/-! ### Single-gate two-party AND circuit -/

/-- One-gate two-party Boolean conjunction circuit: both parties supply one bit and both receive
their conjunction `x 0 0 && x 1 0`. -/
@[expose] def andCircuit : Circuit Boolean.signature (2 * 1) (2 * 1) where
  size := 1
  program := Program.empty.gate
    ⟨.and, fun j => if j = 0 then .input (finProdFinEquiv (0, 0))
      else .input (finProdFinEquiv (1, 0))⟩
  outputs := fun _ => .gate 0

private def andGate0 : Fin andCircuit.size := ⟨0, Nat.zero_lt_one⟩

private theorem circuitFunctionality_andCircuit (x : Fin 2 → BitString 1) (i : Fin 2) :
    circuitFunctionality 2 1 1 andCircuit x i 0 = (x 0 0 && x 1 0) := by
  fin_cases i <;> rfl

/-! ### Active-OT-corruption distinguishing environment (`C = {0}`) -/

/-- Network query port of `gmwActiveProtocol andCircuit` behind `dummyAdversary`. -/
abbrev ActiveNetQ : Type :=
  RoutedNetQ 2 (SFEInput (BitString 1))
    (MultiNetQ (2 * andCircuit.size) GMWNetQ (RoutedNetQ 2 (OTInput Bool) OTBackdoor))

/-- Network reply port of `gmwActiveProtocol andCircuit` behind `dummyAdversary`. -/
abbrev ActiveNetR : Type :=
  RoutedNetR (SFEOutput (BitString 1))
    (GMWNetR 1 1 andCircuit.size ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply)

/-- Extract party `0`'s share `c₀` (computed honestly from `inputShare0`) and party `1`'s share
`a₁ = m₀ 0` of wire `0` from party `0`'s view reply, to craft `⟨!c₀, !(xor c₀ a₁)⟩`. -/
private def extractAttackPair (r : ActiveNetR) : Bool × Bool :=
  match r with
  | .inr (.inl (.view (some (.party0 v)))) =>
    let a₀ := inputShare0 v.input v.ownMask v.peerInShare (finProdFinEquiv (0, 0))
    let b₀ := inputShare0 v.input v.ownMask v.peerInShare (finProdFinEquiv (1, 0))
    let a₁ := (v.ownMask.map (· 0)).getD false
    let masks := (v.gateMasks andGate0).getD ⟨false, false⟩
    (mulShare0 .and a₀ b₀ masks.fstBit masks.sndBit, a₁)
  | _ => (false, false)

private def maliciousAndAdvSteps :
    ProbOracleComp (execSpec 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      ActiveNetQ ActiveNetR) Unit := do
  let _ ← queryAdv (.inl (0, .input fun _ => false))
  let _ ← queryAdv (.inr (.outer (.shareInput 0)))
  let _ ← queryAdv (.inr (.outer (.shareInput 1)))
  let _ ← queryAdv (.inr (.outer .prepMulGate))
  let vr ← queryAdv (.inr (.outer (.readView 0)))
  let (c₀, a₁) := extractAttackPair vr
  let _ ← queryAdv (.inr (.sub (slot andGate0 false) (.inl (0, .send ⟨!c₀, !(xor c₀ a₁)⟩))))
  let _ ← queryAdv (.inr (.sub (slot andGate0 true) (.inl (0, .send ⟨false, false⟩))))
  let _ ← queryAdv (.inr (.sub (slot andGate0 false) (.inr .deliver)))
  let _ ← queryAdv (.inr (.sub (slot andGate0 true) (.inr .deliver)))
  let _ ← queryAdv (.inr (.outer .finishMulGate))
  let _ ← queryAdv (.inr (.outer (.deliverOutput 1)))
  return ()

/-- Distinguishing environment for `gmwActiveProtocol andCircuit` at `C = {0}`: honest party `1`
submits `false`, corrupted party `0` injects deviated OT tables into `slot andGate0 false` and
`slot andGate0 true`, and the environment accepts iff honest party `1` outputs `true`. -/
def maliciousAndEnv :
    Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) ActiveNetQ ActiveNetR :=
  fun _ _ => do
    let _ ← queryParty 1 (.input fun _ => false)
    let _ ← maliciousAndAdvSteps
    let out1 ← queryParty 1 .query
    return decide (out1 = some (.output fun _ => true))

private theorem maliciousAndEnv_polyBounded :
    maliciousAndEnv.PolyBounded (Polynomial.C 13) := by
  intro κ _
  rw [Polynomial.eval_C]
  dsimp only [maliciousAndEnv, maliciousAndAdvSteps]
  exact OracleComp.IsCostBounded.liftBind _ _ 12 fun _ =>
    OracleComp.IsCostBounded.liftBind _ _ 11 fun _ =>
    OracleComp.IsCostBounded.liftBind _ _ 10 fun _ =>
    OracleComp.IsCostBounded.liftBind _ _ 9 fun _ =>
    OracleComp.IsCostBounded.liftBind _ _ 8 fun _ =>
    OracleComp.IsCostBounded.liftBind _ _ 7 fun _ =>
    OracleComp.IsCostBounded.liftBind _ _ 6 fun _ =>
    OracleComp.IsCostBounded.liftBind _ _ 5 fun _ =>
    OracleComp.IsCostBounded.liftBind _ _ 4 fun _ =>
    OracleComp.IsCostBounded.liftBind _ _ 3 fun _ =>
    OracleComp.IsCostBounded.liftBind _ _ 2 fun _ =>
    OracleComp.IsCostBounded.liftBind _ _ 1 fun _ =>
    OracleComp.IsCostBounded.liftBind _ _ 0 fun _ =>
    OracleComp.IsCostBounded.pure _ 0

/-! ### Ideal-world probability `0` for every simulator `S` -/

private theorem fsfe_andCircuit_never_true {sfe : SFEState 2 (BitString 1)}
    (h1 : sfe.inputs 1 = some (fun _ => false)) :
    sfe.partyOutput (circuitFunctionality 2 1 1 andCircuit) 1 ≠ some (.output fun _ => true) := by
  intro heq
  dsimp only [SFEState.partyOutput] at heq
  split_ifs at heq with hd hab
  · dsimp only [SFEState.eval?] at heq
    split_ifs at heq with hall
    · simp only [Option.map_some, Option.some.injEq, SFEOutput.output.injEq] at heq
      have h0 := congrFun heq 0
      rw [circuitFunctionality_andCircuit] at h0
      have hv : (sfe.inputs 1).get (hall 1) 0 = false := by
        have hg : (sfe.inputs 1).get (hall 1) = (fun _ => false) :=
          Option.some.inj (by rw [Option.some_get, h1])
        exact congrFun hg 0
      rw [hv, Bool.and_false] at h0
      cases h0
    · simp only [Option.map_none, reduceCtorEq] at heq
  · cases heq

private theorem execMachine_fsfe_preserves_input1
    (S : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (SFEBackdoor 2) (SFEBackdoorReply 2) ActiveNetQ ActiveNetR)
    (κ : ℕ) (q : (Fin 2 × SFEInput (BitString 1)) ⊕ ActiveNetQ)
    (s : (execMachine (fsfe (circuitFunctionality 2 1 1 andCircuit)).toProtocol S κ {0}).State)
    (hs : s.2.inputs 1 = some (fun _ => false))
    {y : execSpec 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) ActiveNetQ ActiveNetR q ×
      (execMachine (fsfe (circuitFunctionality 2 1 1 andCircuit)).toProtocol S κ {0}).State}
    (hy : y ∈ (Machine.closeEval (((execMachine
      (fsfe (circuitFunctionality 2 1 1 andCircuit)).toProtocol S κ {0}).handle q).run
      s)).support) :
    y.2.2.inputs 1 = some (fun _ => false) := by
  rcases s with ⟨sS, sfe⟩
  dsimp only [execMachine] at hy
  rw [Machine.closeEval_comp_handle] at hy
  erw [PMF.mem_support_map_iff] at hy
  obtain ⟨⟨⟨r, sS'⟩, sfe'⟩, hmem, heq⟩ := hy
  have hsfe : y.2.2 = sfe' := by cases heq; rfl
  rw [hsfe]
  exact (SFEState.monotone_of_mem_support_runFrom _ κ {0} _ sfe hmem).inputs_lock 1 _ hs

/-- In the ideal execution of `fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)` with `C = {0}`,
no simulator `S` can make `maliciousAndEnv` accept. -/
theorem eval_exec_fsfe_maliciousAndEnv
    (S : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (SFEBackdoor 2) (SFEBackdoorReply 2) ActiveNetQ ActiveNetR)
    (κ : ℕ) (z : List Bool) :
    (exec (fsfe (circuitFunctionality 2 1 1 andCircuit)).toProtocol S {0}
      maliciousAndEnv κ z).eval = PMF.pure false := by
  let M := execMachine (fsfe (circuitFunctionality 2 1 1 andCircuit)).toProtocol S κ {0}
  change Machine.closeEval (M.link (maliciousAndEnv κ z)) = PMF.pure false
  simp only [Machine.link, Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_map,
    ← PMF.bind_pure_comp]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun s₀ hs₀ => ?_).trans (PMF.bind_const _ _)
  rcases s₀ with ⟨sS₀, sF₀⟩
  have hsfe0 : sF₀ = {} := by
    dsimp only [M, execMachine, Machine.comp] at hs₀
    simp only [ProbComp.eval_bind, ProbComp.eval_pure] at hs₀
    obtain ⟨sF, hsF, hs1⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs₀
    have hF : sF = {} := (PMF.mem_support_pure_iff _ _).mp hsF
    obtain ⟨sS, -, hs2⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs1
    exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hs2)).2.trans hF
  dsimp only [maliciousAndEnv]
  have hstep1 : Machine.closeEval ((M.handle (.inl (1, .input fun _ => false))).run (sS₀, sF₀)) =
      PMF.pure (none, (sS₀, { sF₀ with
        inputs := Function.update sF₀.inputs 1 (some fun _ => false) })) := by
    dsimp only [M, execMachine]
    rw [Machine.closeEval_comp_handle]
    erw [liftAdversary_handle_inl, Machine.runFrom_map, Machine.runFrom_query,
      corruptRouter_handle_inl_of_notMem _ _ (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)))]
    simp only [IdealFunctionality.toProtocol, fsfe, StateT.run, hsfe0, Option.isNone_none,
      ↓reduceIte, ProbOracleComp.sample_pure]
    erw [Machine.closeEval_map, Machine.closeEval_pure, PMF.pure_map, PMF.pure_map]; rfl
  rw [Machine.bind_closeEval_runFrom_query_pure M _ _ _ _ _ _ hstep1]
  erw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.bind_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun y hy => ?_).trans (PMF.bind_const _ _)
  rcases y with ⟨_, sS₁, sF₁⟩
  have hlock : sF₁.inputs 1 = some (fun _ => false) :=
    Machine.mem_support_closeEval_runFrom_invariant M (fun _ => True)
      (fun a b => a.2.inputs 1 = some (fun _ => false) → b.2.inputs 1 = some (fun _ => false))
      (fun _ h => h) (fun h1 h2 h => h2 (h1 h)) maliciousAndAdvSteps
      (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _) _ hy
      (fun q s {_} _ hy' hs => execMachine_fsfe_preserves_input1 S κ q s hs hy')
      (by simp only [Function.update_self])
  have hstep9 : Machine.closeEval ((M.handle (.inl (1, .query))).run (sS₁, sF₁)) =
      PMF.pure (sF₁.partyOutput (circuitFunctionality 2 1 1 andCircuit) 1, (sS₁, sF₁)) := by
    dsimp only [M, execMachine]
    rw [Machine.closeEval_comp_handle]
    erw [liftAdversary_handle_inl, Machine.runFrom_map, Machine.runFrom_query,
      corruptRouter_handle_inl_of_notMem _ _ (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)))]
    simp only [IdealFunctionality.toProtocol, fsfe, StateT.run, ProbOracleComp.sample_pure]
    erw [Machine.closeEval_map, Machine.closeEval_pure, PMF.pure_map, PMF.pure_map]; rfl
  erw [Machine.bind_closeEval_runFrom_query_pure M _ _ _ _ _ _ hstep9, Machine.runFrom_pure,
    Machine.closeEval_pure, PMF.pure_bind]
  have hne := fsfe_andCircuit_never_true hlock
  simp only [hne, decide_false]; rfl

/-! ### Real-world probability `1` under `gmwActiveProtocol andCircuit` at `C = {0}` -/

private theorem active_attack_algebra (a₀ m₀ b₀ b₁ r sc : Bool) :
    let c₀ := mulShare0 .and a₀ b₀ r sc
    let t₀ := (OTMessages.mk (!c₀) (!(xor c₀ m₀))).select b₁
    xor c₀ (mulShare1 .and m₀ b₁ t₀ false) = true := by
  cases a₀ <;> cases m₀ <;> cases b₀ <;> cases b₁ <;> cases r <;> cases sc <;> rfl

private noncomputable abbrev activeAndMachine (C : Finset (Fin 2)) (κ : ℕ) :=
  corruptRouter C (gmwActiveProtocol andCircuit κ C)

private abbrev activeAndOTState (C : Finset (Fin 2)) (κ : ℕ) :=
  (sessionRouter C fun (_ : Fin (2 * andCircuit.size)) => (fot Bool).toProtocol κ C).State

private def andStateIn (m₀ m₁ : BitString 1) : GMWState 1 andCircuit.size where
  ctrl := { inMask := Function.update (Function.update (fun _ => none) 0 (some m₀)) 1 (some m₁) }
  inputs := Function.update (Function.update (fun _ => none) 1 (some fun _ => false))
    0 (some fun _ => false)

private def andStatePrep (m₀ m₁ : BitString 1) (r sc : Bool) : GMWState 1 andCircuit.size :=
  stepPrepMulGate (andStateIn m₀ m₁) andGate0
    (.input (finProdFinEquiv (0, 0))) (.input (finProdFinEquiv (1, 0))) r sc

private def andOTPrep (C : Finset (Fin 2)) (κ : ℕ) (m₀ m₁ : BitString 1) :
    activeAndOTState C κ :=
  Function.update
    (Function.update (fun (_ : Fin (2 * andCircuit.size)) => ({} : OTState Bool))
      (slot andGate0 false) { receiverChoice := some (m₁ 0) })
    (slot andGate0 true) { receiverChoice := some (m₀ 0) }

private theorem closeEval_active_outer (C : Finset (Fin 2)) (κ : ℕ) (gq : GMWNetQ)
    (sG : GMWState 1 andCircuit.size) (sOT : activeAndOTState C κ) :
    Machine.closeEval (((activeAndMachine C κ).handle (.inr (.inr (.outer gq)))).run (sG, sOT)) =
      (Machine.closeEval ((sessionRouter C
        fun (_ : Fin (2 * andCircuit.size)) => (fot Bool).toProtocol κ C).runFrom
        (liftMultiParty (((gmwHybrid andCircuit κ C).handle (.inr gq)).run sG)) sOT)).map
        (fun x => (Sum.inr (Sum.inl x.1.1), (x.1.2, x.2))) := by
  erw [closeEval_corruptRouter_inr_inr]
  dsimp only [gmwActiveProtocol, composeMulti, composeFamily]
  erw [Machine.closeEval_comp_handle, multiHybridWrap_handle_inr_outer, Machine.runFrom_map,
    Machine.closeEval_map, PMF.map_comp, PMF.map_comp]
  rfl

private theorem andCircuit_binaryWires :
    binaryWires (andCircuit.program.lines andGate0) =
      some (.input (finProdFinEquiv (0, 0)), .input (finProdFinEquiv (1, 0))) := rfl

private theorem andStateIn_wireShares (m₀ m₁ : BitString 1) :
    (andStateIn m₀ m₁).wireShare0 (.input (finProdFinEquiv (0, 0))) = m₀ 0 ∧
    (andStateIn m₀ m₁).wireShare0 (.input (finProdFinEquiv (1, 0))) = m₁ 0 ∧
    (andStateIn m₀ m₁).wireShare1 (.input (finProdFinEquiv (0, 0))) = m₀ 0 ∧
    (andStateIn m₀ m₁).wireShare1 (.input (finProdFinEquiv (1, 0))) = m₁ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [andStateIn, GMWState.wireShare0, GMWState.wireShare1, wireShare, inputShare0,
      inputShare1, Equiv.symm_apply_apply, Function.update_self,
      Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide), Option.map_some, Option.getD_some,
      Bool.false_xor, Fin.reduceEq, ↓reduceIte]

private theorem closeEval_active_prepMulGate_and (κ : ℕ) (m₀ m₁ : BitString 1) :
    Machine.closeEval (((activeAndMachine {0} κ).handle (.inr (.inr (.outer .prepMulGate)))).run
        (andStateIn m₀ m₁, (fun _ => {} : activeAndOTState {0} κ))) =
      (PMF.uniformOfFintype Bool).bind fun r => (PMF.uniformOfFintype Bool).bind fun sc =>
        PMF.pure (.inr (.inl .ack), (andStatePrep m₀ m₁ r sc, andOTPrep {0} κ m₀ m₁)) := by
  erw [closeEval_active_outer]
  dsimp only [gmwHybrid, handlePrepMulGate, StateT.run, GMWControl.canStepGate,
    GMWControl.inputsShared]
  have hsh : ((andStateIn m₀ m₁).ctrl.inMask 0).isSome = true ∧
      ((andStateIn m₀ m₁).ctrl.inMask 1).isSome = true := ⟨rfl, rfl⟩
  have hgd : (andStateIn m₀ m₁).ctrl.gateDone = 0 := rfl
  have hcp : (andStateIn m₀ m₁).ctrl.curPrep = false := rfl
  have hab : (andStateIn m₀ m₁).ctrl.aborted = false := rfl
  simp only [hsh.1, hsh.2, hcp, hab, Bool.not_false, Bool.and_self, ↓reduceIte]
  rw [dite_eq_left (show (andStateIn m₀ m₁).ctrl.gateDone < andCircuit.size from Nat.zero_lt_one)]
  rw [show (⟨(andStateIn m₀ m₁).ctrl.gateDone, Nat.zero_lt_one⟩ : Fin andCircuit.size) = andGate0
    from rfl, andCircuit_binaryWires]
  erw [liftMultiParty_bind, liftMultiParty_sample, Machine.closeEval_runFrom_sample_bind,
    ProbComp.eval_uniform, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  erw [liftMultiParty_bind, liftMultiParty_sample, Machine.closeEval_runFrom_sample_bind,
    ProbComp.eval_uniform, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun sc => ?_)
  have hmem0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
  have hnot1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  simp only [liftMultiParty, queryOT]
  erw [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler_inr,
    Machine.runFrom_bind, Machine.runFrom_query, SSP.parFin_handle]
  simp only [corruptRouter_handle_inl_of_mem _ _ hmem0]
  erw [pure_bind, OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler_inr,
    Machine.runFrom_bind, Machine.runFrom_query, SSP.parFin_handle]
  simp only [corruptRouter_handle_inl_of_mem _ _ hmem0]
  erw [pure_bind, OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler_inr,
    Machine.runFrom_bind, Machine.runFrom_query, SSP.parFin_handle]
  simp only [corruptRouter_handle_inl_of_notMem _ _ hnot1, IdealFunctionality.toProtocol, fot,
    StateT.run, Fin.reduceEq, ↓reduceIte, Function.update_eq_self]
  erw [pure_bind, OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler_inr,
    Machine.runFrom_bind, Machine.runFrom_query, SSP.parFin_handle]
  simp only [corruptRouter_handle_inl_of_notMem _ _ hnot1, StateT.run, Fin.reduceEq, ↓reduceIte]
  erw [pure_bind, OracleComp.interpret_pure, Machine.runFrom_pure, Machine.closeEval_pure,
    PMF.pure_map]
  have hw := andStateIn_wireShares m₀ m₁
  refine congrArg PMF.pure (Prod.ext rfl (Prod.ext rfl (funext fun j => ?_)))
  fin_cases j
  · change ({ receiverChoice := some ((andStateIn m₀ m₁).wireShare1 _) } : OTState Bool) =
      ({ receiverChoice := some (m₁ 0) } : OTState Bool)
    rw [hw.2.2.2]
  · change ({ receiverChoice := some ((andStateIn m₀ m₁).wireShare1 _) } : OTState Bool) =
      ({ receiverChoice := some (m₀ 0) } : OTState Bool)
    rw [hw.2.2.1]

private theorem closeEval_active_sub_send (κ : ℕ) (sP : GMWState 1 andCircuit.size)
    (ot : activeAndOTState {0} κ) (j : Fin (2 * andCircuit.size))
    (msg : OTMessages Bool) (hnone : (ot j).senderMsgs = none) :
    Machine.closeEval (((activeAndMachine {0} κ).handle
        (.inr (.inr (.sub j (.inl (0, .send msg)))))).run (sP, ot)) =
      PMF.pure (.inr (.inr (.inl none)),
        (sP, Function.update ot j { ot j with senderMsgs := some msg })) := by
  erw [closeEval_corruptRouter_inr_inr]
  dsimp only [gmwActiveProtocol, composeMulti, composeFamily]
  erw [Machine.closeEval_comp_handle, multiHybridWrap_handle_inr_sub, Machine.runFrom_map,
    Machine.runFrom_query, SSP.parFin_handle,
    corruptRouter_handle_inr_inl_of_mem _ _ (by decide : (0 : Fin 2) ∈ ({0} : Finset (Fin 2))),
    StateT.run_map]
  simp only [IdealFunctionality.toProtocol, fot, StateT.run, hnone, Option.isNone_none, ↓reduceIte,
    ProbOracleComp.sample_pure]
  erw [Machine.closeEval_pure, PMF.pure_map, PMF.pure_map]; rfl

private theorem closeEval_active_sub_deliver (κ : ℕ) (sP : GMWState 1 andCircuit.size)
    (ot : activeAndOTState {0} κ) (j : Fin (2 * andCircuit.size))
    (hs : (ot j).senderMsgs.isSome = true) (hr : (ot j).receiverChoice.isSome = true)
    (hab : (ot j).aborted = false) :
    Machine.closeEval (((activeAndMachine {0} κ).handle (.inr (.inr (.sub j (.inr .deliver))))).run
        (sP, ot)) =
      PMF.pure (.inr (.inr (.inr .ack)),
        (sP, Function.update ot j { ot j with delivered := true })) := by
  erw [closeEval_corruptRouter_inr_inr]
  dsimp only [gmwActiveProtocol, composeMulti, composeFamily]
  erw [Machine.closeEval_comp_handle, multiHybridWrap_handle_inr_sub, Machine.runFrom_map,
    Machine.runFrom_query, SSP.parFin_handle, corruptRouter_handle_inr_inr, StateT.run_map]
  simp only [IdealFunctionality.toProtocol, fot, StateT.run, hs, hr, hab, Bool.not_false,
    Bool.and_self, ↓reduceIte, ProbOracleComp.sample_pure]
  erw [Machine.closeEval_pure, PMF.pure_map, PMF.pure_map]; rfl

private theorem closeEval_active_finishMulGate_and (κ : ℕ) (m₀ m₁ : BitString 1) (r sc : Bool)
    (otD : activeAndOTState {0} κ) (t₀ : Bool)
    (ho0 : (otD (slot andGate0 false)).receiverOutput = some (.delivered t₀))
    (ho1 : (otD (slot andGate0 true)).receiverOutput = some (.delivered false)) :
    let sP := andStatePrep m₀ m₁ r sc
    let sDone := stepFinishMulGate andCircuit sP andGate0
      (.input (finProdFinEquiv (0, 0))) (.input (finProdFinEquiv (1, 0)))
      (some (.delivered t₀)) (some (.delivered false))
    Machine.closeEval (((activeAndMachine {0} κ).handle (.inr (.inr (.outer .finishMulGate)))).run
        (sP, otD)) = PMF.pure (.inr (.inl .ack), (sDone, otD)) := by
  intro sP sDone
  have hnot1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  erw [closeEval_active_outer]
  dsimp only [gmwHybrid, handleFinishMulGate, StateT.run, GMWControl.canFinishMul,
    GMWControl.inputsShared]
  have hsh0 : (sP.ctrl.inMask 0).isSome = true := rfl
  have hsh1 : (sP.ctrl.inMask 1).isSome = true := rfl
  have hcp : sP.ctrl.curPrep = true := rfl
  have hab : sP.ctrl.aborted = false := rfl
  simp only [hsh0, hsh1, hcp, hab, Bool.not_false, Bool.and_self, ↓reduceIte]
  rw [dite_eq_left (show sP.ctrl.gateDone < andCircuit.size from Nat.zero_lt_one)]
  rw [show (⟨sP.ctrl.gateDone, Nat.zero_lt_one⟩ : Fin andCircuit.size) = andGate0 from rfl,
    andCircuit_binaryWires]
  dsimp only
  simp only [liftMultiParty, queryOT]
  erw [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler_inr,
    Machine.runFrom_bind, Machine.runFrom_query, SSP.parFin_handle]
  simp only [corruptRouter_handle_inl_of_notMem _ _ hnot1, IdealFunctionality.toProtocol, fot,
    StateT.run, Fin.reduceEq, ↓reduceIte, ProbOracleComp.sample_pure]
  erw [pure_bind, OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler_inr,
    Machine.runFrom_bind, Machine.runFrom_query, SSP.parFin_handle]
  simp only [corruptRouter_handle_inl_of_notMem _ _ hnot1, StateT.run, Fin.reduceEq, ↓reduceIte,
    ProbOracleComp.sample_pure]
  erw [pure_bind, ho0, ho1, OracleComp.interpret_pure, Machine.runFrom_pure,
    Machine.closeEval_pure, PMF.pure_map]
  refine congrArg PMF.pure (Prod.ext rfl (Prod.ext rfl (funext fun j => ?_)))
  fin_cases j <;> rfl

private theorem closeEval_active_deliverAndQuery_and (κ : ℕ) (m₀ m₁ : BitString 1) (r sc : Bool)
    (otD : activeAndOTState {0} κ) (t₀ : Bool)
    (ht0 : t₀ = (OTMessages.mk (!(mulShare0 .and (m₀ 0) (m₁ 0) r sc))
      (!(xor (mulShare0 .and (m₀ 0) (m₁ 0) r sc) (m₀ 0)))).select (m₁ 0)) :
    let sDone := stepFinishMulGate andCircuit (andStatePrep m₀ m₁ r sc) andGate0
      (.input (finProdFinEquiv (0, 0))) (.input (finProdFinEquiv (1, 0)))
      (some (.delivered t₀)) (some (.delivered false))
    (Machine.closeEval ((activeAndMachine {0} κ).runFrom (do
      let _ ← queryAdv (n := 2) (In := SFEInput (BitString 1)) (Out := SFEOutput (BitString 1))
        (AdvQ := ActiveNetQ) (AdvR := ActiveNetR) (.inr (.outer (.deliverOutput 1)))
      let out1 ← queryParty 1 .query
      return decide (out1 = some (.output fun _ => true))) (sDone, otD))).bind
      (fun y => PMF.pure y.1) = PMF.pure true := by
  intro sDone
  have hnot1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  have hdel : Machine.closeEval
      (((activeAndMachine {0} κ).handle (.inr (.inr (.outer (.deliverOutput 1))))).run
        (sDone, otD)) =
      PMF.pure (.inr (.inl .ack),
        ({ sDone with ctrl := { sDone.ctrl with
            delivered := Function.update sDone.ctrl.delivered 1 true } }, otD)) := by
    erw [closeEval_active_outer]
    dsimp only [gmwHybrid, StateT.run]
    have hcd : sDone.ctrl.canDeliver andCircuit.size = true := rfl
    rw [ite_eq_left hcd]
    erw [liftMultiParty_pure, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl
  erw [Machine.bind_closeEval_runFrom_query_pure (activeAndMachine {0} κ) _ _ _ _ _ _ hdel]
  have hq : Machine.closeEval (((activeAndMachine {0} κ).handle (.inl (1, .query))).run
      ({ sDone with ctrl := { sDone.ctrl with
          delivered := Function.update sDone.ctrl.delivered 1 true } }, otD)) =
      PMF.pure (some (.output fun _ => true),
        ({ sDone with ctrl := { sDone.ctrl with
            delivered := Function.update sDone.ctrl.delivered 1 true } }, otD)) := by
    rw [corruptRouter_handle_inl_of_notMem _ _ hnot1]
    dsimp only [gmwActiveProtocol, composeMulti, composeFamily]
    erw [Machine.closeEval_comp_handle, multiHybridWrap_handle_inl]
    dsimp only [gmwHybrid, StateT.run, GMWState.partyOutput]
    simp only [Function.update_self, ↓reduceIte]
    erw [liftMultiParty_pure, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    refine congrArg PMF.pure (Prod.ext (congrArg (some ∘ SFEOutput.output) ?_) rfl)
    funext idx
    have hout : andCircuit.outputs (finProdFinEquiv (1, idx)) = Wire.gate andGate0 := rfl
    have hw := andStateIn_wireShares m₀ m₁
    dsimp only [GMWState.reconstructOutput, GMWState.wireShare0, GMWState.wireShare1, wireShare]
    rw [hout]
    dsimp only [sDone, stepFinishMulGate, andStatePrep, stepPrepMulGate]
    simp only [Function.update_self, Option.getD_some, ht0]
    dsimp only [GMWState.wireShare0, GMWState.wireShare1, wireShare] at hw ⊢
    rw [hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]
    exact active_attack_algebra (m₀ 0) (m₀ 0) (m₁ 0) (m₁ 0) r sc
  erw [Machine.bind_closeEval_runFrom_query_pure (activeAndMachine {0} κ) _ _ _ _ _ _ hq,
    Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_bind]
  simp only [decide_true]

private theorem eval_active_postPrep_and (κ : ℕ) (m₀ m₁ : BitString 1) (r sc : Bool) :
    (Machine.closeEval ((activeAndMachine {0} κ).runFrom (do
      let vr ← queryAdv (n := 2) (In := SFEInput (BitString 1)) (Out := SFEOutput (BitString 1))
        (AdvQ := ActiveNetQ) (AdvR := ActiveNetR) (.inr (.outer (.readView 0)))
      let (c₀, a₁) := extractAttackPair vr
      let _ ← queryAdv (.inr (.sub (slot andGate0 false) (.inl (0, .send ⟨!c₀, !(xor c₀ a₁)⟩))))
      let _ ← queryAdv (.inr (.sub (slot andGate0 true) (.inl (0, .send ⟨false, false⟩))))
      let _ ← queryAdv (.inr (.sub (slot andGate0 false) (.inr .deliver)))
      let _ ← queryAdv (.inr (.sub (slot andGate0 true) (.inr .deliver)))
      let _ ← queryAdv (.inr (.outer .finishMulGate))
      let _ ← queryAdv (.inr (.outer (.deliverOutput 1)))
      let out1 ← queryParty 1 .query
      return decide (out1 = some (.output fun _ => true)))
      (andStatePrep m₀ m₁ r sc, andOTPrep {0} κ m₀ m₁))).bind
      (fun y => PMF.pure y.1) = PMF.pure true := by
  let sP := andStatePrep m₀ m₁ r sc
  let ot2 := andOTPrep {0} κ m₀ m₁
  have hmem0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
  let c₀ := mulShare0 .and (m₀ 0) (m₁ 0) r sc
  let msgA : OTMessages Bool := ⟨!c₀, !(xor c₀ (m₀ 0))⟩
  let msgB : OTMessages Bool := ⟨false, false⟩
  let otA : activeAndOTState {0} κ :=
    Function.update ot2 (slot andGate0 false)
      { ot2 (slot andGate0 false) with senderMsgs := some msgA }
  let otB : activeAndOTState {0} κ :=
    Function.update otA (slot andGate0 true)
      { otA (slot andGate0 true) with senderMsgs := some msgB }
  let otC : activeAndOTState {0} κ :=
    Function.update otB (slot andGate0 false)
      { otB (slot andGate0 false) with delivered := true }
  let otD : activeAndOTState {0} κ :=
    Function.update otC (slot andGate0 true)
      { otC (slot andGate0 true) with delivered := true }
  have hread : Machine.closeEval
      (((activeAndMachine {0} κ).handle (.inr (.inr (.outer (.readView 0))))).run (sP, ot2)) =
      PMF.pure (.inr (.inl (.view (some (sP.extractView andCircuit 0)))), (sP, ot2)) := by
    erw [closeEval_active_outer]; dsimp only [gmwHybrid, StateT.run]
    simp only [hmem0, ↓reduceIte]
    erw [liftMultiParty_pure, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  have hpair : extractAttackPair (.inr (.inl (.view (some (sP.extractView andCircuit 0))))) =
      (c₀, m₀ 0) := by
    dsimp only [extractAttackPair, GMWState.extractView, sP, andStatePrep, stepPrepMulGate,
      andStateIn, c₀, inputShare0]
    simp only [↓reduceIte, Equiv.symm_apply_apply, Function.update_self,
      Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide), Option.map_some, Option.getD_some,
      Bool.false_xor, Fin.reduceEq]
  rw [Machine.bind_closeEval_runFrom_query_pure (activeAndMachine {0} κ) _ _ _ _ _ _ hread, hpair]
  dsimp only
  erw [Machine.bind_closeEval_runFrom_query_pure (activeAndMachine {0} κ) _ _ _ (sP, otA) _ _
    (closeEval_active_sub_send κ sP ot2 (slot andGate0 false) msgA rfl)]
  erw [Machine.bind_closeEval_runFrom_query_pure (activeAndMachine {0} κ) _ _ _ (sP, otB) _ _
    (closeEval_active_sub_send κ sP otA (slot andGate0 true) msgB rfl)]
  erw [Machine.bind_closeEval_runFrom_query_pure (activeAndMachine {0} κ) _ _ _ (sP, otC) _ _
    (closeEval_active_sub_deliver κ sP otB (slot andGate0 false) rfl rfl rfl)]
  erw [Machine.bind_closeEval_runFrom_query_pure (activeAndMachine {0} κ) _ _ _ (sP, otD) _ _
    (closeEval_active_sub_deliver κ sP otC (slot andGate0 true) rfl rfl rfl)]
  have ho0 : (otD (slot andGate0 false)).receiverOutput = some (.delivered (msgA.select (m₁ 0))) :=
    rfl
  have ho1 : (otD (slot andGate0 true)).receiverOutput = some (.delivered false) := by
    change some (OTOutput.delivered (if m₀ 0 then false else false)) =
      some (OTOutput.delivered false)
    simp only [ite_self]
  erw [Machine.bind_closeEval_runFrom_query_pure (activeAndMachine {0} κ) _ _ _ _ _ _
    (closeEval_active_finishMulGate_and κ m₀ m₁ r sc otD _ ho0 ho1)]
  exact closeEval_active_deliverAndQuery_and κ m₀ m₁ r sc otD _ rfl

private theorem bind_active_shareInput_and (κ : ℕ) (s : GMWState 1 andCircuit.size)
    (ot : activeAndOTState {0} κ) (i : Fin 2) (hi : (s.inputs i).isSome = true)
    (hm : (s.ctrl.inMask i).isNone = true) (ha : s.ctrl.aborted = false)
    {β : Type} (cont : ActiveNetR → ProbOracleComp
      (execSpec 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) ActiveNetQ ActiveNetR) β)
    (f : β × (activeAndMachine {0} κ).State → PMF Bool) :
    (Machine.closeEval ((activeAndMachine {0} κ).runFrom
      (queryAdv (n := 2) (In := SFEInput (BitString 1)) (Out := SFEOutput (BitString 1))
        (AdvQ := ActiveNetQ) (AdvR := ActiveNetR) (.inr (.outer (.shareInput i))) >>= cont)
      (s, ot))).bind f =
      (PMF.uniformOfFintype (BitString 1)).bind fun mask =>
        (Machine.closeEval ((activeAndMachine {0} κ).runFrom (cont (.inr (.inl .ack)))
          ({ s with ctrl := { s.ctrl with
              inMask := Function.update s.ctrl.inMask i (some mask) } }, ot))).bind f := by
  have hsh : Machine.closeEval
      (((activeAndMachine {0} κ).handle (.inr (.inr (.outer (.shareInput i))))).run (s, ot)) =
      (PMF.uniformOfFintype (BitString 1)).map fun mask =>
        (.inr (.inl .ack), ({ s with ctrl := { s.ctrl with
          inMask := Function.update s.ctrl.inMask i (some mask) } }, ot)) := by
    erw [closeEval_active_outer]
    dsimp only [gmwHybrid, StateT.run]
    simp only [hi, hm, ha, Bool.not_false, Bool.and_self, ↓reduceIte]
    erw [liftMultiParty_bind, liftMultiParty_sample, Machine.closeEval_runFrom_sample_bind,
      ProbComp.eval_uniform, PMF.map_bind]
    change (PMF.uniformOfFintype (BitString 1)).bind _ = (PMF.uniformOfFintype (BitString 1)).bind _
    refine congrArg (PMF.bind _) (funext fun mask => ?_)
    erw [liftMultiParty_pure, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, PMF.bind_bind, hsh,
    PMF.bind_map]
  rfl

private theorem bind_active_prepMulGate_and (κ : ℕ) (m₀ m₁ : BitString 1)
    {β : Type} (cont : ActiveNetR → ProbOracleComp
      (execSpec 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) ActiveNetQ ActiveNetR) β)
    (f : β × (activeAndMachine {0} κ).State → PMF Bool) :
    (Machine.closeEval ((activeAndMachine {0} κ).runFrom
      (queryAdv (n := 2) (In := SFEInput (BitString 1)) (Out := SFEOutput (BitString 1))
        (AdvQ := ActiveNetQ) (AdvR := ActiveNetR) (.inr (.outer .prepMulGate)) >>= cont)
      (andStateIn m₀ m₁, (fun _ => {} : activeAndOTState {0} κ)))).bind f =
      (PMF.uniformOfFintype Bool).bind fun r => (PMF.uniformOfFintype Bool).bind fun sc =>
        (Machine.closeEval ((activeAndMachine {0} κ).runFrom (cont (.inr (.inl .ack)))
          (andStatePrep m₀ m₁ r sc, andOTPrep {0} κ m₀ m₁))).bind f := by
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, PMF.bind_bind,
    closeEval_active_prepMulGate_and κ m₀ m₁, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  erw [PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun sc => ?_)
  erw [PMF.pure_bind]; rfl

/-- In the `UC.composeMulti` execution of `gmwActiveProtocol andCircuit` at `C = {0}`,
`maliciousAndEnv` accepts with probability `1`. -/
theorem eval_exec_gmwActive_maliciousAndEnv (κ : ℕ) (z : List Bool) :
    (exec (gmwActiveProtocol andCircuit) (dummyAdversary 2 _ _) {0}
      maliciousAndEnv κ z).eval = PMF.pure true := by
  rw [exec_dummyAdversary]
  change Machine.closeEval ((activeAndMachine {0} κ).link (maliciousAndEnv κ z)) = PMF.pure true
  simp only [Machine.link, Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_map,
    ← PMF.bind_pure_comp]
  let ot0 : activeAndOTState {0} κ := fun _ => {}
  have hinit : (activeAndMachine {0} κ).init.eval =
      PMF.pure (({} : GMWState 1 andCircuit.size), ot0) := by
    dsimp only [activeAndMachine, ot0, corruptRouter, gmwActiveProtocol, composeMulti,
      composeFamily, Machine.comp, multiHybridWrap, gmwHybrid, sessionRouter, SSP.parFin,
      IdealFunctionality.toProtocol, fot]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_pi_pure, PMF.pure_bind]; rfl
  erw [hinit, PMF.pure_bind]
  have hmem0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
  have hnot1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  let s1 : GMWState 1 andCircuit.size :=
    { inputs := Function.update (fun _ => none) 1 (some fun _ => false) }
  let s01 : GMWState 1 andCircuit.size :=
    { inputs := Function.update (Function.update (fun _ => none) 1 (some fun _ => false))
        0 (some fun _ => false) }
  have hstep1 : Machine.closeEval
      (((activeAndMachine {0} κ).handle (.inl (1, .input fun _ => false))).run ({}, ot0)) =
      PMF.pure (none, (s1, ot0)) := by
    rw [corruptRouter_handle_inl_of_notMem _ _ hnot1]
    dsimp only [gmwActiveProtocol, composeMulti, composeFamily]
    erw [Machine.closeEval_comp_handle, multiHybridWrap_handle_inl]
    dsimp only [gmwHybrid, StateT.run, s1]
    simp only [Option.isNone_none, ↓reduceIte]
    erw [liftMultiParty_pure, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl
  have hstep0 : Machine.closeEval
      (((activeAndMachine {0} κ).handle (.inr (.inl (0, .input fun _ => false)))).run (s1, ot0)) =
      PMF.pure (.inl none, (s01, ot0)) := by
    erw [closeEval_corruptRouter_inr_inl_mem _ _ hmem0]
    dsimp only [gmwActiveProtocol, composeMulti, composeFamily]
    erw [Machine.closeEval_comp_handle, multiHybridWrap_handle_inl]
    dsimp only [gmwHybrid, StateT.run, s1, s01]
    simp only [Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide), Option.isNone_none,
      ↓reduceIte]
    erw [liftMultiParty_pure, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map,
      PMF.pure_map]; rfl
  dsimp only [maliciousAndEnv, maliciousAndAdvSteps]
  erw [Machine.bind_closeEval_runFrom_query_pure (activeAndMachine {0} κ) _ _ _ _ _ _ hstep1,
    bind_assoc]
  erw [Machine.bind_closeEval_runFrom_query_pure (activeAndMachine {0} κ) _ _ _ _ _ _ hstep0,
    bind_assoc]
  erw [bind_active_shareInput_and κ s01 ot0 0 rfl rfl rfl]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun m₀ _ => ?_).trans (PMF.bind_const _ _)
  erw [bind_assoc, bind_active_shareInput_and κ _ ot0 1 rfl rfl rfl]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun m₁ _ => ?_).trans (PMF.bind_const _ _)
  erw [bind_assoc, bind_active_prepMulGate_and κ m₀ m₁]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun r _ =>
    (Probability.PMF.bind_congr_on_support _ _ _ fun sc _ => ?_).trans
      (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
  erw [bind_assoc]
  exact eval_active_postPrep_and κ m₀ m₁ r sc

/-! ### Headline separation and `C = {1}` deadlock witness -/

/-- **Exact Distinguishing Advantage `1` at `C = {0}`:** Against every ideal simulator `S` for
`fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)`, `maliciousAndEnv` distinguishes
`gmwActiveProtocol andCircuit` (at `C = {0}`) with exact advantage `1`. -/
theorem advantage_gmwActive_andCircuit_eq_one
    (S : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (SFEBackdoor 2) (SFEBackdoorReply 2) ActiveNetQ ActiveNetR)
    (κ : ℕ) (z : List Bool) :
    advantage (gmwActiveProtocol andCircuit)
      (fsfe (circuitFunctionality 2 1 1 andCircuit)).toProtocol
      (dummyAdversary 2 _ _) S {0} maliciousAndEnv κ z = 1 := by
  rw [advantage]
  change Game.advantage (exec (gmwActiveProtocol andCircuit) (dummyAdversary 2 _ _) {0}
      maliciousAndEnv κ z).eval
    (exec (fsfe (circuitFunctionality 2 1 1 andCircuit)).toProtocol S {0}
      maliciousAndEnv κ z).eval = 1
  rw [eval_exec_gmwActive_maliciousAndEnv, eval_exec_fsfe_maliciousAndEnv]
  apply NNReal.eq
  rw [Game.coe_advantage]
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, Bool.true_eq_false]
  norm_num

/-- **Failure of UC Realization under `UC.composeMulti`:** `gmwActiveProtocol andCircuit` does not
UC-realize `fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)`. -/
theorem not_realizes_gmwActive_andCircuit :
    ¬ Realizes (gmwActiveProtocol andCircuit)
      (fsfe (circuitFunctionality 2 1 1 andCircuit)) := by
  intro hreal
  obtain ⟨S, _, _, hν⟩ := hreal _ _ (dummyAdversary 2 _ _) 1 (dummyAdversary_polyBounded 2 _ _)
  obtain ⟨ν, hν_neg, hadv⟩ := hν (Polynomial.C 13)
  have h1 : ∀ κ, (1 : ℝ≥0) ≤ ν κ := fun κ => by
    have h := hadv {0} maliciousAndEnv maliciousAndEnv_polyBounded κ []
    rwa [advantage_gmwActive_andCircuit_eq_one] at h
  exact not_negligible_const one_ne_zero
    (negligible_of_eventually_le hν_neg (Filter.Eventually.of_forall h1))

/-- **`C = {1}` Degeneracy Witness:** under `gmwActiveProtocol andCircuit` with `C = {1}`,
`sessionRouter {1}` drops party `1`'s `queryOT _ 1 .query` calls inside `handleFinishMulGate` and
returns `none`, so `finishMulGate` is a no-op and can never advance `gateDone` past `0`. -/
theorem gmwActive_andCircuit_corrupt1_deadlock (κ : ℕ) (s : GMWState 1 andCircuit.size)
    (ot : Fin (2 * andCircuit.size) → OTState Bool)
    (hcan : s.ctrl.canFinishMul = true) (hgd : s.ctrl.gateDone = 0) :
    Machine.closeEval
        (((corruptRouter ({1} : Finset (Fin 2)) (gmwActiveProtocol andCircuit κ {1})).handle
          (.inr (.inr (.outer .finishMulGate)))).run (s, ot)) =
      PMF.pure (.inr (.inl .ack), (s, ot)) := by
  have hmem1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
  have hlt : s.ctrl.gateDone < andCircuit.size := by rw [hgd]; exact Nat.zero_lt_one
  erw [closeEval_active_outer]
  dsimp only [gmwHybrid, handleFinishMulGate, StateT.run]
  rw [ite_eq_left hcan, dite_eq_left hlt,
    show (⟨s.ctrl.gateDone, hlt⟩ : Fin andCircuit.size) = andGate0 from Fin.ext hgd,
    andCircuit_binaryWires]
  dsimp only
  simp only [liftMultiParty, queryOT]
  erw [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler_inr,
    Machine.runFrom_bind, Machine.runFrom_query, SSP.parFin_handle]
  simp only [corruptRouter_handle_inl_of_mem _ _ hmem1]
  erw [pure_bind, OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler_inr,
    Machine.runFrom_bind, Machine.runFrom_query, SSP.parFin_handle]
  simp only [corruptRouter_handle_inl_of_mem _ _ hmem1]
  erw [pure_bind, OracleComp.interpret_pure, Machine.runFrom_pure, Machine.closeEval_pure,
    PMF.pure_map]
  refine congrArg PMF.pure (Prod.ext rfl (Prod.ext rfl (funext fun j => ?_)))
  fin_cases j <;> rfl

end

end Cslib.Crypto.Protocols.UC.GMW2PC
