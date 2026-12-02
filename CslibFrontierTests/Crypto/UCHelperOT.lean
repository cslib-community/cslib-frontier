/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Constructions.HelperOT
public import CslibFrontier.Probability.Uniform
public import Mathlib.Data.ZMod.Basic

/-!
# Three-party helper-assisted UC 1-out-of-2 OT tests

Concrete tests for `Cslib.Crypto.Protocols.UC.HelperOT`:

1. Computable/decidable checks on `OTMessages.select`, `OTState.status`, `OTState.receiverOutput`,
   `HelperOTState.effectivePair`, and `HelperOTState.effectiveToken` over `ZMod 7`.
2. Concrete `ZMod 7` executions under `dummyAdversary` (`C = ∅`, `{1}`, `{0}`): honest transfer
   (`false ↦ m₀`, `true ↦ m₁`), pre-delivery (`none`), explicit `.abort` (`some .aborted`),
   corrupted receiver (`C = {1}`), corrupted sender (`C = {0}`), and `advantage = 0` via
   `realizesDummy_helperOT_of_helperHonest`.
3. Universal `advantage = 0` instantiation against a concrete non-dummy two-call adversary
   `replayOne` via `realizes_helperOT_of_helperHonest`.
4. Corrupted-helper (`C = {2}`) failure witnesses over `ZMod 2`: explicit unit-gap distinguishing
   execution against `inertSim`, `helperOT_not_realizes_corruptHelper`, and `not_realizes_helperOT`.
-/

namespace CslibFrontierTests.Crypto.UCHelperOT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.HelperOT Cslib.Probability
open OracleComp (IsCostBounded)
open scoped NNReal

public section

/-! ### Decidable and computable helper operations (`ZMod 7`) -/

/-- Decidable check on `OTStatus` together with computable state-projection equations over
`ZMod 7`. -/
theorem decidable_helper_ops_zmod7 :
    ({ senderReady := true, receiverReady := false, delivered := false,
        aborted := false } : OTStatus) ≠
      { senderReady := true, receiverReady := true, delivered := false, aborted := false } ∧
      ({ m₀ := (2 : ZMod 7), m₁ := 5 } : OTMessages (ZMod 7)).select false = 2 ∧
      ({ m₀ := (2 : ZMod 7), m₁ := 5 } : OTMessages (ZMod 7)).select true = 5 ∧
      ({ senderMsgs := some ⟨2, 5⟩, receiverChoice := some true,
          delivered := true } : OTState (ZMod 7)).receiverOutput = some (.delivered 5) ∧
      ({ senderMsgs := some ⟨2, 5⟩, receiverChoice := some true,
          aborted := true } : OTState (ZMod 7)).receiverOutput = some .aborted ∧
      ({ senderMsgs := some ⟨2, 5⟩ } : OTState (ZMod 7)).status =
        { senderReady := true, receiverReady := false, delivered := false, aborted := false } ∧
      ({ helperPair := some ⟨3, 4⟩, helperTau := true,
          corruptPairH2S := some ⟨1, 6⟩,
          corruptTokH2R := some ⟨false, 1⟩ } : HelperOTState (ZMod 7)).effectivePair ∅ =
        some ⟨3, 4⟩ ∧
      ({ helperPair := some ⟨3, 4⟩, helperTau := true,
          corruptPairH2S := some ⟨1, 6⟩,
          corruptTokH2R := some ⟨false, 1⟩ } : HelperOTState (ZMod 7)).effectiveToken ∅ =
        some ⟨true, 4⟩ ∧
      ({ helperPair := some ⟨3, 4⟩, helperTau := true,
          corruptPairH2S := some ⟨1, 6⟩,
          corruptTokH2R := some ⟨false, 1⟩ } : HelperOTState (ZMod 7)).effectivePair {2} =
        some ⟨1, 6⟩ ∧
      ({ helperPair := some ⟨3, 4⟩, helperTau := true,
          corruptPairH2S := some ⟨1, 6⟩,
          corruptTokH2R := some ⟨false, 1⟩ } : HelperOTState (ZMod 7)).effectiveToken {2} =
        some ⟨false, 1⟩ := by
  simp [OTMessages.select, OTState.receiverOutput, OTState.status,
    HelperOTState.effectivePair, HelperOTState.effectiveToken]

/-! ### Honest and corrupt `ZMod 7` executions under `dummyAdversary` -/

/-- Honest 1-out-of-2 OT environment checking receiver decryption equals `msgs.select b`. -/
@[expose] noncomputable def honestOTEnv (m₀ m₁ : ZMod 7) (b : Bool) :
    Environment 3 (OTInput (ZMod 7)) (OTOutput (ZMod 7))
      (RoutedNetQ 3 (OTInput (ZMod 7)) (HelperOTNetQ (ZMod 7)))
      (RoutedNetR (OTOutput (ZMod 7)) (HelperOTNetR (ZMod 7))) := fun _ _ => do
  let _ ← ProbOracleComp.query (Sum.inl (0, OTInput.send ⟨m₀, m₁⟩))
  let _ ← ProbOracleComp.query (Sum.inl (1, OTInput.choose b))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverH2S))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverH2R))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverR2S))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverS2R))
  let r : Option (OTOutput (ZMod 7)) ← ProbOracleComp.query (Sum.inl (1, OTInput.query))
  match r with
  | some (OTOutput.delivered msg) => return decide (msg = if b then m₁ else m₀)
  | _ => return false

/-- Environment polling receiver `1` before `deliverS2R` arrives. -/
@[expose] noncomputable def preDeliveryEnv (m₀ m₁ : ZMod 7) (b : Bool) :
    Environment 3 (OTInput (ZMod 7)) (OTOutput (ZMod 7))
      (RoutedNetQ 3 (OTInput (ZMod 7)) (HelperOTNetQ (ZMod 7)))
      (RoutedNetR (OTOutput (ZMod 7)) (HelperOTNetR (ZMod 7))) := fun _ _ => do
  let _ ← ProbOracleComp.query (Sum.inl (0, OTInput.send ⟨m₀, m₁⟩))
  let _ ← ProbOracleComp.query (Sum.inl (1, OTInput.choose b))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverH2S))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverH2R))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverR2S))
  let r : Option (OTOutput (ZMod 7)) ← ProbOracleComp.query (Sum.inl (1, OTInput.query))
  match r with
  | none => return true
  | _ => return false

/-- Environment invoking explicit `.abort` prior to `deliverS2R` and polling receiver `1`. -/
@[expose] noncomputable def abortEnv (m₀ m₁ : ZMod 7) (b : Bool) :
    Environment 3 (OTInput (ZMod 7)) (OTOutput (ZMod 7))
      (RoutedNetQ 3 (OTInput (ZMod 7)) (HelperOTNetQ (ZMod 7)))
      (RoutedNetR (OTOutput (ZMod 7)) (HelperOTNetR (ZMod 7))) := fun _ _ => do
  let _ ← ProbOracleComp.query (Sum.inl (0, OTInput.send ⟨m₀, m₁⟩))
  let _ ← ProbOracleComp.query (Sum.inl (1, OTInput.choose b))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverH2S))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverH2R))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverR2S))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.abort))
  let r : Option (OTOutput (ZMod 7)) ← ProbOracleComp.query (Sum.inl (1, OTInput.query))
  match r with
  | some OTOutput.aborted => return true
  | _ => return false

/-- Corrupted-receiver (`C = {1}`) environment extracting `msgs.select b` via `deliverH2R` and
`corruptR2S`. -/
@[expose] noncomputable def corruptReceiverEnv (m₀ m₁ : ZMod 7) (b : Bool) :
    Environment 3 (OTInput (ZMod 7)) (OTOutput (ZMod 7))
      (RoutedNetQ 3 (OTInput (ZMod 7)) (HelperOTNetQ (ZMod 7)))
      (RoutedNetR (OTOutput (ZMod 7)) (HelperOTNetR (ZMod 7))) := fun _ _ => do
  let _ ← ProbOracleComp.query (Sum.inl (0, OTInput.send ⟨m₀, m₁⟩))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverH2S))
  let tokR ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverH2R))
  match tokR with
  | Sum.inr (HelperOTNetR.helperToken (some tok)) =>
    let _ ← ProbOracleComp.query (Sum.inr (Sum.inr (HelperOTNetQ.corruptR2S (xor b tok.tau))))
    let pairR ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverS2R))
    match pairR with
    | Sum.inr (HelperOTNetR.pairMsg (some c)) =>
      return decide (c.select b - tok.mask = if b then m₁ else m₀)
    | _ => return false
  | _ => return false

/-- Corrupted-sender (`C = {0}`) environment encrypting `(m₀, m₁)` into `corruptS2R` using the
leaked setup pair and masked bit `d`. -/
@[expose] noncomputable def corruptSenderEnv (m₀ m₁ : ZMod 7) (b : Bool) :
    Environment 3 (OTInput (ZMod 7)) (OTOutput (ZMod 7))
      (RoutedNetQ 3 (OTInput (ZMod 7)) (HelperOTNetQ (ZMod 7)))
      (RoutedNetR (OTOutput (ZMod 7)) (HelperOTNetR (ZMod 7))) := fun _ _ => do
  let _ ← ProbOracleComp.query (Sum.inl (1, OTInput.choose b))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverH2R))
  let pairR ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverH2S))
  let bitR ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverR2S))
  match pairR, bitR with
  | Sum.inr (HelperOTNetR.helperPair (some r)), Sum.inr (HelperOTNetR.bitMsg (some d)) =>
    let _ ← ProbOracleComp.query
      (Sum.inr (Sum.inr (HelperOTNetQ.corruptS2R ⟨r.select d + m₀, r.select (!d) + m₁⟩)))
    let outR : Option (OTOutput (ZMod 7)) ← ProbOracleComp.query (Sum.inl (1, OTInput.query))
    match outR with
    | some (OTOutput.delivered msg) => return decide (msg = if b then m₁ else m₀)
    | _ => return false
  | _, _ => return false

private theorem stateT_map_apply {σ : Type} {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
    (f : α → β) (x : StateT σ m α) (s : σ) :
    (f <$> x) s = (fun p => (f p.fst, p.snd)) <$> x s :=
  StateT.run_map f x s

private theorem stateT_run_apply {σ : Type} {m : Type → Type} {α : Type}
    (x : StateT σ m α) (s : σ) : StateT.run x s = x s :=
  rfl

/-- Honest execution (`m₀ = 2, m₁ = 5`) succeeds with probability `1` for both `false` (`2`) and
`true` (`5`), and `helperOTSim` achieves `advantage = 0` on `∅`. -/
theorem honest_zmod7_exec_and_emulation (κ : ℕ) (z : List Bool) :
    (exec (helperOTProtocol (ZMod 7)) (dummyAdversary 3 _ _) ∅
        (honestOTEnv 2 5 false) κ z).eval = PMF.pure true ∧
      (exec (helperOTProtocol (ZMod 7)) (dummyAdversary 3 _ _) ∅
        (honestOTEnv 2 5 true) κ z).eval = PMF.pure true ∧
      advantage (helperOTProtocol (ZMod 7)) (fot (ZMod 7)).toProtocol (dummyAdversary 3 _ _)
        (helperOTSim (ZMod 7)) ∅ (honestOTEnv 2 5 false) κ z = 0 ∧
      advantage (helperOTProtocol (ZMod 7)) (fot (ZMod 7)).toProtocol (dummyAdversary 3 _ _)
        (helperOTSim (ZMod 7)) ∅ (honestOTEnv 2 5 true) κ z = 0 := by
  have hrun (b : Bool) :
      (exec (helperOTProtocol (ZMod 7)) (dummyAdversary 3 _ _) ∅
        (honestOTEnv 2 5 b) κ z).eval = PMF.pure true := by
    rw [exec_dummyAdversary]
    dsimp only [Machine.run, Machine.link, corruptRouter, routeNet, helperOTProtocol,
      honestOTEnv]
    simp only [Finset.notMem_empty, ↓reduceIte, Machine.closeProgram_bind,
      Machine.closeProgram_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    dsimp only [helperOTNetStep, HelperOTState.effectivePair, HelperOTState.effectiveToken,
      HelperOTState.receiverOut]
    simp only [Finset.notMem_empty, Fin.reduceEq, ↓reduceIte, Option.isNone_none,
      decide_false, Bool.false_or, Bool.false_eq_true, map_pure, pure_bind,
      Machine.runFrom_bind, Machine.runFrom_query, Machine.closeProgram_map, ProbComp.eval_map,
      stateT_run_apply, stateT_map_apply]
    refine Eq.trans (congrArg (PMF.bind (PMF.uniformOfFintype (ZMod 7))) (funext fun r0 => ?_))
      (PMF.bind_const _ _)
    refine Eq.trans (congrArg (PMF.bind (PMF.uniformOfFintype (ZMod 7))) (funext fun r1 => ?_))
      (PMF.bind_const _ _)
    refine Eq.trans (congrArg (PMF.bind (PMF.uniformOfFintype Bool)) (funext fun tau => ?_))
      (PMF.bind_const _ _)
    cases b <;> cases tau <;>
      simp [OTMessages.select, add_comm]
  exact ⟨hrun false, hrun true,
    (realizesDummy_helperOT_of_helperHonest (ZMod 7)).right ∅ (by decide) _ κ z,
    (realizesDummy_helperOT_of_helperHonest (ZMod 7)).right ∅ (by decide) _ κ z⟩

/-- Pre-delivery polling returns `none` and `.abort` yields `some .aborted` with probability `1`. -/
theorem pre_delivery_and_abort_zmod7 (κ : ℕ) (z : List Bool) :
    (exec (helperOTProtocol (ZMod 7)) (dummyAdversary 3 _ _) ∅
        (preDeliveryEnv 2 5 true) κ z).eval = PMF.pure true ∧
      (exec (helperOTProtocol (ZMod 7)) (dummyAdversary 3 _ _) ∅
        (abortEnv 2 5 true) κ z).eval = PMF.pure true := by
  constructor
  · rw [exec_dummyAdversary]
    dsimp only [Machine.run, Machine.link, corruptRouter, routeNet, helperOTProtocol,
      preDeliveryEnv]
    simp only [Finset.notMem_empty, ↓reduceIte, Machine.closeProgram_bind,
      Machine.closeProgram_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    dsimp only [helperOTNetStep, HelperOTState.effectivePair, HelperOTState.effectiveToken,
      HelperOTState.receiverOut]
    simp only [Finset.notMem_empty, Fin.reduceEq, ↓reduceIte, Option.isNone_none,
      Option.map_some, decide_false, Bool.not_true, Bool.false_or, Bool.or_false,
      Bool.false_eq_true, map_pure, pure_bind, Machine.runFrom_bind, Machine.runFrom_query,
      Machine.runFrom_pure, Machine.closeProgram_pure, ProbComp.eval_pure, PMF.bind_const,
      stateT_run_apply, stateT_map_apply]
  · rw [exec_dummyAdversary]
    dsimp only [Machine.run, Machine.link, corruptRouter, routeNet, helperOTProtocol, abortEnv]
    simp only [Finset.notMem_empty, ↓reduceIte, Machine.closeProgram_bind,
      Machine.closeProgram_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    dsimp only [helperOTNetStep, HelperOTState.effectivePair, HelperOTState.effectiveToken,
      HelperOTState.receiverOut]
    simp only [Finset.notMem_empty, Fin.reduceEq, ↓reduceIte, Option.isNone_none,
      Option.map_some, decide_false, Bool.not_true, Bool.not_false, Bool.false_or, Bool.or_false,
      Bool.false_eq_true, map_pure, pure_bind, Machine.runFrom_bind, Machine.runFrom_query,
      Machine.runFrom_pure, Machine.closeProgram_pure, ProbComp.eval_pure, PMF.bind_const,
      stateT_run_apply, stateT_map_apply]

private theorem corruptReceiver_zmod7 (κ : ℕ) (z : List Bool) :
    (exec (helperOTProtocol (ZMod 7)) (dummyAdversary 3 _ _) {1}
        (corruptReceiverEnv 2 5 true) κ z).eval = PMF.pure true := by
  rw [exec_dummyAdversary]
  dsimp only [Machine.run, Machine.link, corruptRouter, routeNet, helperOTProtocol,
    corruptReceiverEnv]
  simp only [Finset.mem_singleton, Fin.reduceEq, ↓reduceIte, Machine.closeProgram_bind,
    Machine.closeProgram_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  dsimp only [helperOTNetStep, HelperOTState.effectivePair, HelperOTState.effectiveToken]
  simp only [Finset.mem_singleton, Fin.reduceEq, ↓reduceIte, Option.isNone_none,
    Option.map_some, decide_false, Bool.false_or, Bool.false_eq_true, map_pure, pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, Machine.closeProgram_map, ProbComp.eval_map,
    stateT_run_apply, stateT_map_apply]
  refine Eq.trans (congrArg (PMF.bind (PMF.uniformOfFintype (ZMod 7))) (funext fun r0 => ?_))
    (PMF.bind_const _ _)
  refine Eq.trans (congrArg (PMF.bind (PMF.uniformOfFintype (ZMod 7))) (funext fun r1 => ?_))
    (PMF.bind_const _ _)
  refine Eq.trans (congrArg (PMF.bind (PMF.uniformOfFintype Bool)) (funext fun tau => ?_))
    (PMF.bind_const _ _)
  cases tau <;> simp [OTMessages.select]

private theorem corruptSender_zmod7 (κ : ℕ) (z : List Bool) :
    (exec (helperOTProtocol (ZMod 7)) (dummyAdversary 3 _ _) {0}
        (corruptSenderEnv 2 5 false) κ z).eval = PMF.pure true := by
  rw [exec_dummyAdversary]
  dsimp only [Machine.run, Machine.link, corruptRouter, routeNet, helperOTProtocol,
    corruptSenderEnv]
  simp only [Finset.mem_singleton, Fin.reduceEq, ↓reduceIte, Machine.closeProgram_bind,
    Machine.closeProgram_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  dsimp only [helperOTNetStep, HelperOTState.effectivePair, HelperOTState.effectiveToken,
    HelperOTState.receiverOut]
  simp only [Finset.mem_singleton, Fin.reduceEq, ↓reduceIte, Option.isNone_none,
    Option.map_some, decide_false, Bool.not_true, Bool.false_or, Bool.or_false,
    Bool.false_eq_true, map_pure, pure_bind, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.closeProgram_map, ProbComp.eval_map, stateT_run_apply, stateT_map_apply]
  refine Eq.trans (congrArg (PMF.bind (PMF.uniformOfFintype (ZMod 7))) (funext fun r0 => ?_))
    (PMF.bind_const _ _)
  refine Eq.trans (congrArg (PMF.bind (PMF.uniformOfFintype (ZMod 7))) (funext fun r1 => ?_))
    (PMF.bind_const _ _)
  refine Eq.trans (congrArg (PMF.bind (PMF.uniformOfFintype Bool)) (funext fun tau => ?_))
    (PMF.bind_const _ _)
  cases tau <;> simp [OTMessages.select]

/-- Corrupted receiver (`C = {1}`) and corrupted sender (`C = {0}`) `ZMod 7` executions return
`PMF.pure true` with zero simulator advantage `0`. -/
theorem corrupt_parties_zmod7 (κ : ℕ) (z : List Bool) :
    (exec (helperOTProtocol (ZMod 7)) (dummyAdversary 3 _ _) {1}
        (corruptReceiverEnv 2 5 true) κ z).eval = PMF.pure true ∧
      (exec (helperOTProtocol (ZMod 7)) (dummyAdversary 3 _ _) {0}
        (corruptSenderEnv 2 5 false) κ z).eval = PMF.pure true ∧
      advantage (helperOTProtocol (ZMod 7)) (fot (ZMod 7)).toProtocol (dummyAdversary 3 _ _)
        (helperOTSim (ZMod 7)) {1} (corruptReceiverEnv 2 5 true) κ z = 0 ∧
      advantage (helperOTProtocol (ZMod 7)) (fot (ZMod 7)).toProtocol (dummyAdversary 3 _ _)
        (helperOTSim (ZMod 7)) {0} (corruptSenderEnv 2 5 false) κ z = 0 :=
  ⟨corruptReceiver_zmod7 κ z, corruptSender_zmod7 κ z,
    (realizesDummy_helperOT_of_helperHonest (ZMod 7)).right {1} (by decide) _ κ z,
    (realizesDummy_helperOT_of_helperHonest (ZMod 7)).right {0} (by decide) _ κ z⟩

/-! ### Non-dummy two-call adversary instantiation -/

/-- Concrete two-call adversary making a redundant network poll on every activation. -/
@[expose] noncomputable def replayOne (M : Type) :
    ExecAdversary 3 (OTInput M) (OTOutput M) (HelperOTNetQ M) (HelperOTNetR M)
      (HelperOTNetQ M) (HelperOTNetR M) := fun _ _ =>
  { State := Unit
    init := pure ()
    handle := fun h s => do
      let r ← ProbOracleComp.query (Sum.inr h)
      let _ ← ProbOracleComp.query (Sum.inr (HelperOTNetQ.deliverH2S : HelperOTNetQ M))
      match r with
      | Sum.inr hr => return (hr, s)
      | Sum.inl _ => return (HelperOTNetR.ack, s) }

/-- `replayOne M` makes at most `2` oracle calls per activation. -/
theorem replayOne_polyBounded (M : Type) : (replayOne M).PolyBounded 2 := fun _ _ => by
  refine ⟨(IsCostBounded.pure _ 0).mono (by simp), fun h _ => ?_⟩
  rw [Polynomial.eval_ofNat]
  dsimp only [replayOne, ProbOracleComp.query, StateT.run]
  refine IsCostBounded.mono (n := 1 + (1 + 0)) ?_ (by decide)
  refine (IsCostBounded.query (Sum.inr (Sum.inr h))).bind fun r => ?_
  refine (IsCostBounded.query
    (Sum.inr (Sum.inr (HelperOTNetQ.deliverH2S : HelperOTNetQ M)))).bind fun _ => ?_
  cases r with
  | inr _ => exact IsCostBounded.pure _ 0
  | inl _ => exact IsCostBounded.pure _ 0

/-- Universal UC realization (`advantage = 0`) over `ZMod 7` against `replayOne`. -/
theorem realizes_replayOne_zmod7 :
    ∃ (S : ExecAdversary 3 (OTInput (ZMod 7)) (OTOutput (ZMod 7)) OTBackdoor OTBackdoorReply
        (HelperOTNetQ (ZMod 7)) (HelperOTNetR (ZMod 7)))
      (pS : Polynomial ℕ), S.PolyBounded pS ∧ SimPolyBound (Polynomial.X * 5 + 4) 2 pS ∧
      ∀ (C : Finset (Fin 3)), (2 : Fin 3) ∉ C →
        ∀ (Z : Environment 3 (OTInput (ZMod 7)) (OTOutput (ZMod 7))
          (HelperOTNetQ (ZMod 7)) (HelperOTNetR (ZMod 7)))
          (pZ : Polynomial ℕ), Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool),
            advantage (helperOTProtocol (ZMod 7)) (fot (ZMod 7)).toProtocol
              (replayOne (ZMod 7)) S C Z κ z = 0 :=
  realizes_helperOT_of_helperHonest (ZMod 7) (HelperOTNetQ (ZMod 7)) (HelperOTNetR (ZMod 7))
    (replayOne (ZMod 7)) 2 (replayOne_polyBounded (ZMod 7))

/-! ### Corrupted-helper boundary witnesses (`C = {2}`, `ZMod 2`) -/

/-- Inert simulator returning dummy replies without forwarding ideal functionality calls. -/
@[expose] noncomputable def inertSim (M : Type) :
    ExecAdversary 3 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply
      (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M)) := fun _ _ =>
  { State := Unit
    init := pure ()
    handle := fun q s => match q with
      | Sum.inl _ => pure (Sum.inl none, s)
      | Sum.inr _ => pure (Sum.inr HelperOTNetR.ack, s) }

private theorem eval_exec_ideal_inertSim_corruptHelperEnv (κ : ℕ) (z : List Bool) :
    (exec (fot (ZMod 2)).toProtocol (inertSim (ZMod 2)) {2}
      (corruptHelperEnv (ZMod 2) true) κ z).eval = PMF.pure false := by
  have hstep0 (sS : (inertSim (ZMod 2) κ {2}).State) :
      ProbComp.eval (Machine.closeProgram (((execMachine (fot (ZMod 2)).toProtocol
          (inertSim (ZMod 2)) κ {2}).handle (.inl (0, .send ⟨0, 0⟩))).run (sS, {}))) =
        PMF.pure (none, (sS, { senderMsgs := some ⟨0, 0⟩ })) := by
    dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight,
      corruptRouter, IdealFunctionality.toProtocol, fot, StateT.run, StateT.lift,
      MonadLift.monadLift]
    simp only [bind_pure_comp, Machine.runFrom_map, Machine.runFrom_query,
      Finset.mem_singleton, Fin.reduceEq, ↓reduceIte]
    rfl
  have hstep1 (sS : (inertSim (ZMod 2) κ {2}).State) :
      ProbComp.eval (Machine.closeProgram (((execMachine (fot (ZMod 2)).toProtocol
          (inertSim (ZMod 2)) κ {2}).handle (.inl (1, .choose true))).run
            (sS, { senderMsgs := some ⟨0, 0⟩ }))) =
        PMF.pure (none, (sS, { senderMsgs := some ⟨0, 0⟩, receiverChoice := some true })) := by
    dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight,
      corruptRouter, IdealFunctionality.toProtocol, fot, StateT.run, StateT.lift,
      MonadLift.monadLift]
    simp only [bind_pure_comp, Machine.runFrom_map, Machine.runFrom_query,
      Finset.mem_singleton, Fin.reduceEq, ↓reduceIte]
    rfl
  have hstep_net (q : HelperOTNetQ (ZMod 2)) (sS : (inertSim (ZMod 2) κ {2}).State)
      (sF : OTState (ZMod 2)) :
      ProbComp.eval (Machine.closeProgram (((execMachine (fot (ZMod 2)).toProtocol
          (inertSim (ZMod 2)) κ {2}).handle (.inr (.inr q))).run (sS, sF))) =
        PMF.pure (.inr HelperOTNetR.ack, (sS, sF)) := by
    dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, inertSim, StateT.run]
    simp only [Machine.liftRightProgram_pure]
    rfl
  have hinit :
      ProbComp.eval (execMachine (fot (ZMod 2)).toProtocol (inertSim (ZMod 2)) κ {2}).init =
        PMF.pure ((), ({} : OTState (ZMod 2))) := by
    dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight,
      corruptRouter, IdealFunctionality.toProtocol, fot, inertSim]
    simp
  have hb {γ : Type} {p : PMF (γ × (inertSim (ZMod 2) κ {2}).State × OTState (ZMod 2))}
      {r : γ} {s : (inertSim (ZMod 2) κ {2}).State × OTState (ZMod 2)}
      {f : γ × (inertSim (ZMod 2) κ {2}).State × OTState (ZMod 2) →
        PMF (Bool × (inertSim (ZMod 2) κ {2}).State × OTState (ZMod 2))}
      (hp : p = PMF.pure (r, s)) :
      PMF.map Prod.fst (PMF.bind p f) = PMF.map Prod.fst (f (r, s)) := by
    rw [hp]; erw [PMF.pure_bind]
  dsimp only [exec, Machine.run, Machine.link, corruptHelperEnv]
  simp only [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeProgram_bind,
    Machine.closeProgram_sample, ProbComp.eval_bind, Machine.closeProgram_map, ProbComp.eval_map]
  erw [hinit, PMF.pure_bind, hb (hstep0 ()), hb (hstep1 ()), hb (hstep_net _ () _),
    hb (hstep_net _ () _), hb (hstep_net _ () _),
    Machine.runFrom_pure, Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_map]

/-- Explicit unit-gap witness (`advantage = 1`) for `inertSim` on `C = {2}` over `ZMod 2`,
alongside universal `< 1 / 2` impossibility (`helperOT_not_realizes_corruptHelper`,
`not_realizes_helperOT`). -/
theorem corruptHelper_zmod2_witnesses (κ : ℕ) (z : List Bool) :
    (exec (fot (ZMod 2)).toProtocol (inertSim (ZMod 2)) {2}
        (corruptHelperEnv (ZMod 2) true) κ z).eval = PMF.pure false ∧
      advantage (helperOTProtocol (ZMod 2)) (fot (ZMod 2)).toProtocol (dummyAdversary 3 _ _)
        (inertSim (ZMod 2)) {2} (corruptHelperEnv (ZMod 2) true) κ z = 1 ∧
      (∀ (S : ExecAdversary 3 (OTInput (ZMod 2)) (OTOutput (ZMod 2)) OTBackdoor OTBackdoorReply
          (RoutedNetQ 3 (OTInput (ZMod 2)) (HelperOTNetQ (ZMod 2)))
          (RoutedNetR (OTOutput (ZMod 2)) (HelperOTNetR (ZMod 2)))),
        (1 : ℝ≥0) ≤
          advantage (helperOTProtocol (ZMod 2)) (fot (ZMod 2)).toProtocol (dummyAdversary 3 _ _)
            S {2} (corruptHelperEnv (ZMod 2) false) κ z +
          advantage (helperOTProtocol (ZMod 2)) (fot (ZMod 2)).toProtocol (dummyAdversary 3 _ _)
            S {2} (corruptHelperEnv (ZMod 2) true) κ z) ∧
      ¬ Realizes (helperOTProtocol (ZMod 2)) (fot (ZMod 2)) := by
  have hid := eval_exec_ideal_inertSim_corruptHelperEnv κ z
  have hreal :
      (exec (helperOTProtocol (ZMod 2)) (dummyAdversary 3 _ _) {2}
        (corruptHelperEnv (ZMod 2) true) κ z).eval = PMF.pure true := by
    rw [exec_dummyAdversary]
    simp only [Machine.run, Machine.link, corruptHelperEnv, Machine.runFrom_bind,
      Machine.runFrom_query, Machine.closeProgram_bind, Machine.closeProgram_sample,
      Machine.closeProgram_map, ProbComp.eval_bind, ProbComp.eval_map]
    dsimp only [corruptRouter, routeNet, helperOTProtocol]
    simp only [Finset.mem_singleton, Fin.reduceEq, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind,
      StateT.run_map]
    dsimp only [helperOTNetStep, HelperOTState.effectiveToken, StateT.run]
    simp only [Finset.mem_singleton, Fin.reduceEq, Option.isNone_none, decide_true, decide_false,
      ↓reduceIte, Bool.true_and, Bool.false_or, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, Bool.xor_false, map_pure, Machine.runFrom_pure,
      Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map]
  have hadv :
      advantage (helperOTProtocol (ZMod 2)) (fot (ZMod 2)).toProtocol (dummyAdversary 3 _ _)
        (inertSim (ZMod 2)) {2} (corruptHelperEnv (ZMod 2) true) κ z = 1 := by
    simp only [advantage, hreal, hid, Game.advantage_pure_false, Game.succProbability,
      PMF.pure_apply, ↓reduceIte]
    norm_num
  exact ⟨hid, hadv, fun S => helperOT_not_realizes_corruptHelper (ZMod 2) S κ z,
    not_realizes_helperOT (ZMod 2)⟩

end

end CslibFrontierTests.Crypto.UCHelperOT
