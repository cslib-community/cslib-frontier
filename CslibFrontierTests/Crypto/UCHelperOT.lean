/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.Constructions.HelperOT
import CslibFrontier.Probability.Uniform
import Mathlib.Data.ZMod.Basic

/-!
# Three-party helper-assisted UC 1-out-of-2 OT tests

Concrete boundary witnesses for `Cslib.Crypto.Protocols.UC.HelperOT` over `ZMod 7`:

1. Computable checks on `HelperOTState.effectivePair` and `HelperOTState.effectiveToken`.
2. Executions of `helperOTProtocol` under `dummyAdversary`: honest transfer (`false ↦ m₀`,
   `true ↦ m₁`), polling before delivery (`none`), explicit `.abort` (`some .aborted`), a corrupted
   receiver (`C = {1}`) decrypting its selected message, and a corrupted sender (`C = {0}`) whose
   injected ciphertext the honest receiver decrypts.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCHelperOT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.HelperOT Cslib.Probability

/-! ### Effective setup material (`ZMod 7`) -/

/-- An honest helper's setup material is its own draw; a corrupted helper's is its injection. -/
theorem effective_setup_zmod7 :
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
  simp [OTMessages.select, HelperOTState.effectivePair, HelperOTState.effectiveToken]

/-! ### Executions under `dummyAdversary` (`ZMod 7`) -/

/-- Honest 1-out-of-2 OT environment checking receiver decryption equals `msgs.select b`. -/
noncomputable def honestOTEnv (m₀ m₁ : ZMod 7) (b : Bool) :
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
noncomputable def preDeliveryEnv (m₀ m₁ : ZMod 7) (b : Bool) :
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
noncomputable def abortEnv (m₀ m₁ : ZMod 7) (b : Bool) :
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
noncomputable def corruptReceiverEnv (m₀ m₁ : ZMod 7) (b : Bool) :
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
noncomputable def corruptSenderEnv (m₀ m₁ : ZMod 7) (b : Bool) :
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

/-- Honest execution (`m₀ = 2, m₁ = 5`) succeeds with probability `1` for both choice bits. -/
theorem honest_zmod7_exec (κ : ℕ) (z : List Bool) :
    (exec (helperOTProtocol (ZMod 7)) (dummyAdversary 3 _ _) ∅
        (honestOTEnv 2 5 false) κ z).eval = PMF.pure true ∧
      (exec (helperOTProtocol (ZMod 7)) (dummyAdversary 3 _ _) ∅
        (honestOTEnv 2 5 true) κ z).eval = PMF.pure true := by
  have hrun (b : Bool) :
      (exec (helperOTProtocol (ZMod 7)) (dummyAdversary 3 _ _) ∅
        (honestOTEnv 2 5 b) κ z).eval = PMF.pure true := by
    rw [exec_dummyAdversary]
    dsimp only [Machine.run, Machine.link, corruptRouter, routeNet, helperOTProtocol,
      honestOTEnv]
    simp only [Finset.notMem_empty, ↓reduceIte, Machine.closeProgram_bind,
      Machine.closeProgram_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    dsimp only [helperOTPartyStep, helperOTNetStep, HelperOTState.effectivePair,
      HelperOTState.effectiveToken, HelperOTState.receiverOut]
    repeat
      first
      | simp only [Machine.runFrom_bind, Machine.runFrom_query, StateT.run_map]
      | simp only [Finset.notMem_empty, Fin.reduceEq, ↓reduceIte, Option.isNone_none, decide_false,
          Bool.false_or, Bool.false_eq_true, map_pure, pure_bind, Machine.closeProgram_map,
          ProbComp.eval_map, StateT.run]
    refine Eq.trans (congrArg (PMF.bind (PMF.uniformOfFintype (ZMod 7))) (funext fun r0 => ?_))
      (PMF.bind_const _ _)
    refine Eq.trans (congrArg (PMF.bind (PMF.uniformOfFintype (ZMod 7))) (funext fun r1 => ?_))
      (PMF.bind_const _ _)
    refine Eq.trans (congrArg (PMF.bind (PMF.uniformOfFintype Bool)) (funext fun tau => ?_))
      (PMF.bind_const _ _)
    cases b <;> cases tau <;>
      simp [OTMessages.select, add_comm]
  exact ⟨hrun false, hrun true⟩

/-- Polling before delivery returns `none`, and `.abort` yields `some .aborted`. -/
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
    dsimp only [helperOTPartyStep, helperOTNetStep, HelperOTState.effectivePair,
      HelperOTState.effectiveToken, HelperOTState.receiverOut]
    repeat
      first
      | simp only [Machine.runFrom_bind, Machine.runFrom_query, StateT.run_map]
      | simp only [Finset.notMem_empty, Fin.reduceEq, ↓reduceIte, Option.isNone_none,
          Option.map_some, decide_false, Bool.not_true, Bool.false_or, Bool.or_false,
          Bool.false_eq_true, map_pure, pure_bind, Machine.runFrom_pure, Machine.closeProgram_pure,
          ProbComp.eval_pure, PMF.bind_const, StateT.run]
  · rw [exec_dummyAdversary]
    dsimp only [Machine.run, Machine.link, corruptRouter, routeNet, helperOTProtocol, abortEnv]
    simp only [Finset.notMem_empty, ↓reduceIte, Machine.closeProgram_bind,
      Machine.closeProgram_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    dsimp only [helperOTPartyStep, helperOTNetStep, HelperOTState.effectivePair,
      HelperOTState.effectiveToken, HelperOTState.receiverOut]
    repeat
      first
      | simp only [Machine.runFrom_bind, Machine.runFrom_query, StateT.run_map]
      | simp only [Finset.notMem_empty, Fin.reduceEq, ↓reduceIte, Option.isNone_none,
          Option.map_some, decide_false, Bool.not_true, Bool.not_false, Bool.false_or,
          Bool.or_false, Bool.false_eq_true, map_pure, pure_bind, Machine.runFrom_pure,
          Machine.closeProgram_pure, ProbComp.eval_pure, PMF.bind_const, StateT.run]

/-- A corrupted receiver (`C = {1}`) decrypts its selected message from the helper token, and a
corrupted sender (`C = {0}`) gets its injected ciphertext decrypted by the honest receiver. -/
theorem corrupt_parties_zmod7 (κ : ℕ) (z : List Bool) :
    (exec (helperOTProtocol (ZMod 7)) (dummyAdversary 3 _ _) {1}
        (corruptReceiverEnv 2 5 true) κ z).eval = PMF.pure true ∧
      (exec (helperOTProtocol (ZMod 7)) (dummyAdversary 3 _ _) {0}
        (corruptSenderEnv 2 5 false) κ z).eval = PMF.pure true := by
  constructor
  · rw [exec_dummyAdversary]
    dsimp only [Machine.run, Machine.link, corruptRouter, routeNet, helperOTProtocol,
      corruptReceiverEnv]
    simp only [Finset.mem_singleton, Fin.reduceEq, ↓reduceIte, Machine.closeProgram_bind,
      Machine.closeProgram_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    dsimp only [helperOTPartyStep, helperOTNetStep, HelperOTState.effectivePair,
      HelperOTState.effectiveToken]
    repeat
      first
      | simp only [Machine.runFrom_bind, Machine.runFrom_query, StateT.run_map]
      | simp only [Finset.mem_singleton, Fin.reduceEq, ↓reduceIte, Option.isNone_none,
          Option.map_some, decide_false, Bool.false_or, Bool.false_eq_true, map_pure, pure_bind,
          Machine.closeProgram_map, ProbComp.eval_map, StateT.run]
    refine Eq.trans (congrArg (PMF.bind (PMF.uniformOfFintype (ZMod 7))) (funext fun r0 => ?_))
      (PMF.bind_const _ _)
    refine Eq.trans (congrArg (PMF.bind (PMF.uniformOfFintype (ZMod 7))) (funext fun r1 => ?_))
      (PMF.bind_const _ _)
    refine Eq.trans (congrArg (PMF.bind (PMF.uniformOfFintype Bool)) (funext fun tau => ?_))
      (PMF.bind_const _ _)
    cases tau <;> simp [OTMessages.select]
  · rw [exec_dummyAdversary]
    dsimp only [Machine.run, Machine.link, corruptRouter, routeNet, helperOTProtocol,
      corruptSenderEnv]
    simp only [Finset.mem_singleton, Fin.reduceEq, ↓reduceIte, Machine.closeProgram_bind,
      Machine.closeProgram_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    dsimp only [helperOTPartyStep, helperOTNetStep, HelperOTState.effectivePair,
      HelperOTState.effectiveToken, HelperOTState.receiverOut]
    repeat
      first
      | simp only [Machine.runFrom_bind, Machine.runFrom_query, StateT.run_map]
      | simp only [Finset.mem_singleton, Fin.reduceEq, ↓reduceIte, Option.isNone_none,
          Option.map_some, decide_false, Bool.not_true, Bool.false_or, Bool.or_false,
          Bool.false_eq_true, map_pure, pure_bind, Machine.closeProgram_map, ProbComp.eval_map,
          StateT.run]
    refine Eq.trans (congrArg (PMF.bind (PMF.uniformOfFintype (ZMod 7))) (funext fun r0 => ?_))
      (PMF.bind_const _ _)
    refine Eq.trans (congrArg (PMF.bind (PMF.uniformOfFintype (ZMod 7))) (funext fun r1 => ?_))
      (PMF.bind_const _ _)
    refine Eq.trans (congrArg (PMF.bind (PMF.uniformOfFintype Bool)) (funext fun tau => ?_))
      (PMF.bind_const _ _)
    cases tau <;> simp [OTMessages.select]

end CslibFrontierTests.Crypto.UCHelperOT
