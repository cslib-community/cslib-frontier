/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.Channel.Defs
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Real-World Execution Laws for Plain-Model Channel Protocols

This module proves exact real-world execution distributions at `C = empty` (against
`dummyAdversary`) for the four environments in
`CslibFrontier.Crypto.Protocols.UC.Impossibility.Channel.Defs`: `honestEnv`, `forgeEnv`,
`mitmSubstEnv`, and `extractSmtEnv`.

## Main results

* `Cslib.Crypto.Protocols.UC.ChannelImpossibility.eval_exec_real_honestEnv`: exact distribution
  equality with `P.acceptGame`.
* `Cslib.Crypto.Protocols.UC.ChannelImpossibility.eval_exec_real_forgeEnv`: exact distribution
  equality with `P.acceptGame` despite never activating sender `0`.
* `Cslib.Crypto.Protocols.UC.ChannelImpossibility.eval_exec_real_mitmSubstEnv`: exact two-session
  success probability `P.acceptProb m0 * P.acceptProb m1`.
* `Cslib.Crypto.Protocols.UC.ChannelImpossibility.succProbability_exec_real_extractSmtEnv`: exact
  success probability `(P.acceptProb m0 + (1 - P.recvProb m1 m0)) / 2`.
-/

namespace Cslib.Crypto.Protocols.UC.ChannelImpossibility

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal ENNReal

private theorem runFrom_forge_bind {In S0 S1 Msg α : Type}
    (toOp : In → Option (List Bool)) (recv : In) (hrecv : toOp recv = none)
    (P : PlainChannelProtocol S0 S1 Msg) (pre post : List ChannelRelayDir)
    (m : List Bool) (κ : ℕ)
    (k : Option (List Bool) → ProbOracleComp
      (execSpec 2 In (List Bool) (RoutedNetQ 2 In (PlainChannelNetQ Msg))
        (RoutedNetR (List Bool) (Option Msg))) α)
    (s0Unused : S0) (s1 : S1) :
    Machine.closeEval ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocolOf toOp κ ∅)).runFrom
      ((do
        let s0 ← ProbOracleComp.sample (P.init0 κ)
        let s0 ← runForgeSched P κ pre s0
        let (_, s0) ← ProbOracleComp.sample (P.onInput0 κ (some m) s0)
        let _ ← runForgeSched P κ post s0
        queryParty 1 recv) >>= k)
      (plainSt (P.comapInput toOp) κ s0Unused s1)) =
    (P.init0 κ).eval.bind fun s0 =>
      (runDirectSched P κ pre s0 s1).eval.bind fun p =>
        (P.onInput0 κ (some m) p.1).eval.bind fun q =>
          (runDirectSched P κ post q.2 p.2).eval.bind fun r =>
            (P.onInput1 κ none r.2).eval.bind fun out =>
              Machine.closeEval ((corruptRouter ∅ (P.toProtocolOf toOp κ ∅)).runFrom
                (k out.1) (plainSt (P.comapInput toOp) κ s0Unused out.2)) := by
  simp only [bind_assoc]
  rw [Machine.closeEval_runFrom_sample_bind]
  refine congrArg (PMF.bind _) (funext fun s0 => ?_)
  dsimp only [runForgeSched]
  rw [runVirtual0Sched_comapInput _ toOp, runFrom_runVirtual0Sched,
    runDirectSched_comapInput]
  refine congrArg (PMF.bind _) (funext fun ⟨s0', s1'⟩ => ?_)
  rw [Machine.closeEval_runFrom_sample_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨_, s0''⟩ => ?_)
  dsimp only [runForgeSched]
  rw [runVirtual0Sched_comapInput _ toOp, runFrom_runVirtual0Sched,
    runDirectSched_comapInput]
  refine congrArg (PMF.bind _) (funext fun ⟨_, s1''⟩ => ?_)
  rw [runFrom_plain_inl]
  simp only [TwoPartyPlainProtocol.comapInput, show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte,
    hrecv]
  rfl

private theorem runFrom_extract_bind {In S0 S1 Msg α : Type}
    (toOp : In → Option (List Bool)) (send : List Bool → In)
    (hsend : ∀ m, toOp (send m) = some m)
    (P : PlainChannelProtocol S0 S1 Msg) (pre post : List ChannelRelayDir)
    (m : List Bool) (κ : ℕ)
    (k : Option (List Bool) → ProbOracleComp
      (execSpec 2 In (List Bool) (RoutedNetQ 2 In (PlainChannelNetQ Msg))
        (RoutedNetR (List Bool) (Option Msg))) α)
    (s0 : S0) (s1Unused : S1) :
    Machine.closeEval ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocolOf toOp κ ∅)).runFrom
      ((do
        let s1' ← ProbOracleComp.sample (P.init1 κ)
        let s1' ← runExtractSched P κ pre s1'
        let _ ← queryParty 0 (send m)
        let s1' ← runExtractSched P κ post s1'
        let (out1', _) ← ProbOracleComp.sample (P.onInput1 κ none s1')
        pure out1') >>= k)
      (plainSt (P.comapInput toOp) κ s0 s1Unused)) =
    (P.init1 κ).eval.bind fun s1 =>
      (runDirectSched P κ pre s0 s1).eval.bind fun p =>
        (P.onInput0 κ (some m) p.1).eval.bind fun q =>
          (runDirectSched P κ post q.2 p.2).eval.bind fun r =>
            (P.onInput1 κ none r.2).eval.bind fun out =>
              Machine.closeEval ((corruptRouter ∅ (P.toProtocolOf toOp κ ∅)).runFrom
                (k out.1) (plainSt (P.comapInput toOp) κ r.1 s1Unused)) := by
  simp only [bind_assoc, pure_bind]
  rw [Machine.closeEval_runFrom_sample_bind]
  refine congrArg (PMF.bind _) (funext fun s1 => ?_)
  dsimp only [runExtractSched]
  rw [runVirtual1Sched_comapInput _ toOp, runFrom_runVirtual1Sched,
    runDirectSched_comapInput]
  refine congrArg (PMF.bind _) (funext fun ⟨s0', s1'⟩ => ?_)
  rw [runFrom_plain_inl]
  simp only [↓reduceIte]
  have h0in : (P.comapInput toOp).onInput0 κ (send m) s0' = P.onInput0 κ (some m) s0' := by
    simp [TwoPartyPlainProtocol.comapInput, hsend]
  rw [h0in]
  refine congrArg (PMF.bind _) (funext fun ⟨_, s0''⟩ => ?_)
  dsimp only [runExtractSched]
  rw [runVirtual1Sched_comapInput _ toOp, runFrom_runVirtual1Sched,
    runDirectSched_comapInput]
  refine congrArg (PMF.bind _) (funext fun ⟨_, s1''⟩ => ?_)
  rw [Machine.closeEval_runFrom_sample_bind]

private noncomputable def acceptOutFrom0 {S0 S1 Msg : Type} (P : PlainChannelProtocol S0 S1 Msg)
    (κ : ℕ) (pre post : List ChannelRelayDir) (m : List Bool) (s0 : S0) :
    PMF (Option (List Bool)) :=
  ProbComp.eval do
    let s1 ← P.init1 κ
    let (s0, s1) ← runDirectSched P κ pre s0 s1
    let (_, s0) ← P.onInput0 κ (some m) s0
    let (_, s1) ← runDirectSched P κ post s0 s1
    let (out, _) ← P.onInput1 κ none s1
    pure out

private noncomputable def acceptOutFrom1 {S0 S1 Msg : Type} (P : PlainChannelProtocol S0 S1 Msg)
    (κ : ℕ) (pre post : List ChannelRelayDir) (m : List Bool) (s1 : S1) :
    PMF (Option (List Bool)) :=
  ProbComp.eval do
    let s0 ← P.init0 κ
    let (s0, s1) ← runDirectSched P κ pre s0 s1
    let (_, s0) ← P.onInput0 κ (some m) s0
    let (_, s1) ← runDirectSched P κ post s0 s1
    let (out, _) ← P.onInput1 κ none s1
    pure out

private theorem bind_init0_acceptOutFrom0 {S0 S1 Msg : Type} (P : PlainChannelProtocol S0 S1 Msg)
    (κ : ℕ) (pre post : List ChannelRelayDir) (m : List Bool) :
    (P.init0 κ).eval.bind (acceptOutFrom0 P κ pre post m) =
      P.acceptOutGame κ pre post m := by
  rw [PlainChannelProtocol.acceptOutGame, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun s0 => ?_)
  simp only [acceptOutFrom0, ProbComp.eval_bind]

private theorem bind_init1_acceptOutFrom1 {S0 S1 Msg : Type} (P : PlainChannelProtocol S0 S1 Msg)
    (κ : ℕ) (pre post : List ChannelRelayDir) (m : List Bool) :
    (P.init1 κ).eval.bind (acceptOutFrom1 P κ pre post m) =
      P.acceptOutGame κ pre post m := by
  simp only [PlainChannelProtocol.acceptOutGame, ProbComp.eval_bind]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun s1 => ?_)
  simp only [acceptOutFrom1, ProbComp.eval_bind]

private theorem closeEval_forge_map_fst {In S0 S1 Msg β : Type}
    (toOp : In → Option (List Bool)) (recv : In) (hrecv : toOp recv = none)
    (P : PlainChannelProtocol S0 S1 Msg) (pre post : List ChannelRelayDir)
    (m : List Bool) (κ : ℕ) (f : Option (List Bool) → β) (s0Unused : S0) (s1 : S1) :
    (Machine.closeEval ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocolOf toOp κ ∅)).runFrom
      (do
        let s0 ← ProbOracleComp.sample (P.init0 κ)
        let s0 ← runForgeSched P κ pre s0
        let (_, s0) ← ProbOracleComp.sample (P.onInput0 κ (some m) s0)
        let _ ← runForgeSched P κ post s0
        let out ← queryParty 1 recv
        pure (f out))
      (plainSt (P.comapInput toOp) κ s0Unused s1))).map Prod.fst =
    (acceptOutFrom1 P κ pre post m s1).map f := by
  have h := congrArg (PMF.map Prod.fst) (runFrom_forge_bind toOp recv hrecv P pre post m κ
    (fun out => pure (f out)) s0Unused s1)
  simpa only [bind_assoc, acceptOutFrom1, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, PMF.map_bind, Machine.runFrom_pure, Machine.closeEval_pure,
    PMF.pure_map] using h

private theorem closeEval_extract_bind_map_fst {In S0 S1 Msg β : Type}
    (toOp : In → Option (List Bool)) (send : List Bool → In)
    (hsend : ∀ m, toOp (send m) = some m)
    (P : PlainChannelProtocol S0 S1 Msg) (pre post : List ChannelRelayDir)
    (m : List Bool) (κ : ℕ)
    (k : Option (List Bool) → ProbOracleComp
      (execSpec 2 In (List Bool) (RoutedNetQ 2 In (PlainChannelNetQ Msg))
        (RoutedNetR (List Bool) (Option Msg))) β)
    (g : Option (List Bool) → PMF β) (s0 : S0) (s1Unused : S1)
    (hk : ∀ s0' out,
      (Machine.closeEval ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocolOf toOp κ ∅)).runFrom
        (k out) (plainSt (P.comapInput toOp) κ s0' s1Unused))).map Prod.fst = g out) :
    (Machine.closeEval ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocolOf toOp κ ∅)).runFrom
      (do
        let s1' ← ProbOracleComp.sample (P.init1 κ)
        let s1' ← runExtractSched P κ pre s1'
        let _ ← queryParty 0 (send m)
        let s1' ← runExtractSched P κ post s1'
        let (out1', _) ← ProbOracleComp.sample (P.onInput1 κ none s1')
        k out1')
      (plainSt (P.comapInput toOp) κ s0 s1Unused))).map Prod.fst =
    (acceptOutFrom0 P κ pre post m s0).bind g := by
  have h := congrArg (PMF.map Prod.fst)
    (runFrom_extract_bind toOp send hsend P pre post m κ k s0 s1Unused)
  simp only [bind_assoc, pure_bind, PMF.map_bind, hk] at h
  simpa only [acceptOutFrom0, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind] using h

private theorem closeEval_extract_map_fst {In S0 S1 Msg β : Type}
    (toOp : In → Option (List Bool)) (send : List Bool → In)
    (hsend : ∀ m, toOp (send m) = some m)
    (P : PlainChannelProtocol S0 S1 Msg) (pre post : List ChannelRelayDir)
    (m : List Bool) (κ : ℕ) (f : Option (List Bool) → β) (s0 : S0) (s1Unused : S1) :
    (Machine.closeEval ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocolOf toOp κ ∅)).runFrom
      (do
        let s1' ← ProbOracleComp.sample (P.init1 κ)
        let s1' ← runExtractSched P κ pre s1'
        let _ ← queryParty 0 (send m)
        let s1' ← runExtractSched P κ post s1'
        let (out1', _) ← ProbOracleComp.sample (P.onInput1 κ none s1')
        pure (f out1'))
      (plainSt (P.comapInput toOp) κ s0 s1Unused))).map Prod.fst =
    (acceptOutFrom0 P κ pre post m s0).map f :=
  (closeEval_extract_bind_map_fst toOp send hsend P pre post m κ
    (fun out => pure (f out)) (fun out => PMF.pure (f out)) s0 s1Unused
    fun _ _ => by simp only [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]).trans rfl

/-- Exact real-world execution law of `honestEnv` against `P.toProtocolOf toOp` and
`dummyAdversary` at `C = empty`. -/
public theorem eval_exec_real_honestEnv {In S0 S1 Msg : Type}
    (toOp : In → Option (List Bool)) (send : List Bool → In) (recv : In)
    (hsend : ∀ m, toOp (send m) = some m) (hrecv : toOp recv = none)
    (P : PlainChannelProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List ChannelRelayDir) (msg : ℕ → List Bool)
    (κ : ℕ) (z : List Bool) :
    (exec (P.toProtocolOf toOp) (dummyAdversary 2 _ _) ∅
        (honestEnv send recv Msg preSched postSched msg) κ z).eval =
      P.acceptGame κ (preSched κ) (postSched κ) (msg κ) := by
  rw [exec_dummyAdversary, Machine.run, Machine.link]
  uc_norm
  rw [show (corruptRouter (∅ : Finset (Fin 2)) (P.toProtocolOf toOp κ ∅)).init =
      (do let s0 ← P.init0 κ; let s1 ← P.init1 κ
          pure (plainSt (P.comapInput toOp) κ s0 s1)) from rfl]
  simp only [PlainChannelProtocol.acceptGame, PlainChannelProtocol.acceptOutGame, honestEnv,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.map_bind, PMF.pure_map]
  refine congrArg (PMF.bind _) (funext fun s0 => congrArg (PMF.bind _) (funext fun s1 => ?_))
  refine (PMF.pure_bind (plainSt (P.comapInput toOp) κ s0 s1) _).trans ?_
  change (Machine.closeEval ((corruptRouter ∅ ((P.comapInput toOp).toProtocol κ ∅)).runFrom _
    (plainSt (P.comapInput toOp) κ s0 s1))).map Prod.fst = _
  rw [runFrom_runHonestSched, runDirectSched_comapInput, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨s0', s1'⟩ => ?_)
  rw [runFrom_plain_inl]
  simp only [↓reduceIte, PMF.map_bind]
  have h0in :
      (P.comapInput toOp).onInput0 κ (send (msg κ)) s0' = P.onInput0 κ (some (msg κ)) s0' := by
    simp [TwoPartyPlainProtocol.comapInput, hsend]
  rw [h0in]
  refine congrArg (PMF.bind _) (funext fun ⟨_, s0''⟩ => ?_)
  rw [runFrom_runHonestSched, runDirectSched_comapInput, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨_, s1''⟩ => ?_)
  rw [runFrom_plain_inl]
  simp only [show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte,
    TwoPartyPlainProtocol.comapInput, hrecv, PMF.map_bind, Machine.runFrom_pure,
    Machine.closeEval_pure, PMF.pure_map]

/-- Exact real-world execution law of the active impersonation environment `forgeEnv` against
`P.toProtocolOf toOp` and `dummyAdversary` at `C = empty`: identical to `P.acceptGame`. -/
public theorem eval_exec_real_forgeEnv {In S0 S1 Msg : Type}
    (toOp : In → Option (List Bool)) (recv : In) (hrecv : toOp recv = none)
    (P : PlainChannelProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List ChannelRelayDir) (msg : ℕ → List Bool)
    (κ : ℕ) (z : List Bool) :
    (exec (P.toProtocolOf toOp) (dummyAdversary 2 _ _) ∅
        (forgeEnv recv P preSched postSched msg) κ z).eval =
      P.acceptGame κ (preSched κ) (postSched κ) (msg κ) := by
  rw [exec_dummyAdversary, Machine.run, Machine.link]
  uc_norm
  rw [show (corruptRouter (∅ : Finset (Fin 2)) (P.toProtocolOf toOp κ ∅)).init =
      (do let s0 ← P.init0 κ; let s1 ← P.init1 κ
          pure (plainSt (P.comapInput toOp) κ s0 s1)) from rfl]
  simp only [PlainChannelProtocol.acceptGame, forgeEnv, ProbComp.eval_bind, PMF.bind_bind]
  simp only [ProbComp.eval_pure, PMF.pure_bind]
  refine (congrArg (PMF.bind _) (funext fun s0Unused =>
    congrArg (PMF.bind _) (funext fun s1 =>
      closeEval_forge_map_fst toOp recv hrecv P (preSched κ) (postSched κ) (msg κ) κ
        (fun out => decide (out = some (msg κ))) s0Unused s1))).trans ?_
  rw [PMF.bind_const, ← PMF.map_bind, bind_init1_acceptOutFrom1]

/-- Exact real-world execution law of `mitmSubstEnv` against `P.toProtocolOf toOp` and
`dummyAdversary` at `C = empty`: the two independent sessions multiply to
`acceptProb m0 * acceptProb m1`. -/
public theorem eval_exec_real_mitmSubstEnv {In S0 S1 Msg : Type}
    (toOp : In → Option (List Bool)) (send : List Bool → In) (recv : In)
    (hsend : ∀ m, toOp (send m) = some m) (hrecv : toOp recv = none)
    (P : PlainChannelProtocol S0 S1 Msg)
    (pre0 post0 pre1 post1 : ℕ → List ChannelRelayDir) (m0 m1 : ℕ → List Bool)
    (κ : ℕ) (z : List Bool) :
    Game.succProbability (exec (P.toProtocolOf toOp) (dummyAdversary 2 _ _) ∅
        (mitmSubstEnv send recv P pre0 post0 pre1 post1 m0 m1) κ z).eval =
      P.acceptProb κ (pre0 κ) (post0 κ) (m0 κ) *
        P.acceptProb κ (pre1 κ) (post1 κ) (m1 κ) := by
  have heval :
      (exec (P.toProtocolOf toOp) (dummyAdversary 2 _ _) ∅
          (mitmSubstEnv send recv P pre0 post0 pre1 post1 m0 m1) κ z).eval =
        (P.acceptGame κ (pre0 κ) (post0 κ) (m0 κ)).bind fun b0 =>
          (P.acceptGame κ (pre1 κ) (post1 κ) (m1 κ)).bind fun b1 =>
            PMF.pure (b0 && b1) := by
    rw [exec_dummyAdversary, Machine.run, Machine.link]
    uc_norm
    rw [show (corruptRouter (∅ : Finset (Fin 2)) (P.toProtocolOf toOp κ ∅)).init =
        (do let s0 ← P.init0 κ; let s1 ← P.init1 κ
            pure (plainSt (P.comapInput toOp) κ s0 s1)) from rfl]
    simp only [mitmSubstEnv, ProbComp.eval_bind, PMF.bind_bind]
    simp only [ProbComp.eval_pure, PMF.pure_bind]
    have hrun (s0 : S0) (s1 : S1) := closeEval_extract_bind_map_fst toOp send hsend P (pre0 κ)
      (post0 κ) (m0 κ) κ
      (fun out1' => do
        let s0' ← ProbOracleComp.sample (P.init0 κ)
        let s0' ← runForgeSched P κ (pre1 κ) s0'
        let (_, s0') ← ProbOracleComp.sample (P.onInput0 κ (some (m1 κ)) s0')
        let _ ← runForgeSched P κ (post1 κ) s0'
        let out1 ← queryParty 1 recv
        pure (decide (out1' = some (m0 κ) ∧ out1 = some (m1 κ))))
      (fun out1' => (acceptOutFrom1 P κ (pre1 κ) (post1 κ) (m1 κ) s1).map fun out1 =>
        decide (out1' = some (m0 κ) ∧ out1 = some (m1 κ))) s0 s1
      (fun s0' out1' => closeEval_forge_map_fst toOp recv hrecv P (pre1 κ) (post1 κ) (m1 κ) κ
        (fun out1 => decide (out1' = some (m0 κ) ∧ out1 = some (m1 κ))) s0' s1)
    refine (congrArg (PMF.bind _) (funext fun s0 =>
      congrArg (PMF.bind _) (funext fun s1 => hrun s0 s1))).trans ?_
    rw [PMF.bind_comm]
    simp_rw [← PMF.bind_bind (P.init0 κ).eval, bind_init0_acceptOutFrom0]
    simp only [PlainChannelProtocol.acceptGame, PMF.map, Function.comp_def, PMF.bind_bind,
      PMF.pure_bind, Bool.decide_and]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun o0 => ?_)
    rw [← PMF.bind_bind (P.init1 κ).eval, bind_init1_acceptOutFrom1]
  rw [heval, Game.succProbability, PMF.bind_apply, PlainChannelProtocol.acceptProb,
    PlainChannelProtocol.acceptProb, Game.succProbability, Game.succProbability, tsum_bool]
  simp only [Bool.false_and, Bool.true_and, PMF.bind_apply, PMF.pure_apply,
    Bool.true_eq_false, ↓reduceIte, mul_zero, tsum_zero, zero_add]
  rw [tsum_eq_single true]
  · simp [ENNReal.toNNReal_mul]
  · intro b hb
    simp [hb.symm]

/-- Exact real-world success probability of `extractSmtEnv` against `P.toSmtProtocol` and
`dummyAdversary` at `C = empty`. -/
public theorem succProbability_exec_real_extractSmtEnv {S0 S1 Msg : Type}
    (P : PlainChannelProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List ChannelRelayDir) (m0 m1 : ℕ → List Bool)
    (κ : ℕ) (z : List Bool) :
    Game.succProbability (exec P.toSmtProtocol (dummyAdversary 2 _ _) ∅
        (extractSmtEnv P preSched postSched m0 m1) κ z).eval =
      (P.acceptProb κ (preSched κ) (postSched κ) (m0 κ) +
        (1 - P.recvProb κ (preSched κ) (postSched κ) (m1 κ) (m0 κ))) / 2 := by
  have heval : (exec P.toSmtProtocol (dummyAdversary 2 _ _) ∅
        (extractSmtEnv P preSched postSched m0 m1) κ z).eval =
      (ProbComp.uniform Bool).eval.bind fun b =>
        (P.acceptOutGame κ (preSched κ) (postSched κ) (if b then m0 κ else m1 κ)).map fun o =>
          if b then decide (o = some (m0 κ)) else decide (o ≠ some (m0 κ)) := by
    rw [exec_dummyAdversary, Machine.run, Machine.link]
    uc_norm
    rw [show (corruptRouter (∅ : Finset (Fin 2)) (P.toSmtProtocol κ ∅)).init =
        (do let s0 ← P.init0 κ; let s1 ← P.init1 κ
            pure (plainSt (P.comapInput smtInputToOp) κ s0 s1)) from rfl]
    simp only [PlainChannelProtocol.toSmtProtocol, ProbComp.eval_bind, PMF.bind_bind]
    simp only [ProbComp.eval_pure, PMF.pure_bind]
    conv_lhs =>
      enter [2, s0, 2, s1Unused]
      change (Machine.closeEval ((corruptRouter (∅ : Finset (Fin 2))
        (P.toProtocolOf smtInputToOp κ ∅)).runFrom
        (extractSmtEnv P preSched postSched m0 m1 κ z)
        (plainSt (P.comapInput smtInputToOp) κ s0 s1Unused))).map Prod.fst
      rw [extractSmtEnv, Machine.closeEval_runFrom_sample_bind, PMF.map_bind]
      enter [2, b]
      rw [closeEval_extract_map_fst smtInputToOp SmtInput.send (fun _ => rfl) P (preSched κ)
        (postSched κ) (if b then m0 κ else m1 κ) κ
        (fun out1' => if b then decide (out1' = some (m0 κ)) else decide (out1' ≠ some (m0 κ)))
        s0 s1Unused]
    refine (congrArg (PMF.bind _) (funext fun s0 => PMF.bind_const _ _)).trans ?_
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun b => ?_)
    rw [← PMF.map_bind, bind_init0_acceptOutFrom0]
  have hfalse : Game.succProbability ((P.acceptOutGame κ (preSched κ) (postSched κ) (m1 κ)).map
      fun o => decide (o ≠ some (m0 κ))) =
      1 - P.recvProb κ (preSched κ) (postSched κ) (m1 κ) (m0 κ) := by
    rw [show ((P.acceptOutGame κ (preSched κ) (postSched κ) (m1 κ)).map
        fun o => decide (o ≠ some (m0 κ))) =
        ((P.acceptOutGame κ (preSched κ) (postSched κ) (m1 κ)).map
          fun o => decide (o = some (m0 κ))).map Bool.not from by
        rw [PMF.map_comp]
        exact congrArg (fun f => PMF.map f _) (funext fun o => by simp),
      Game.succProbability_not, Game.failProbability_eq]
    congr 1
    rw [Game.succProbability, PlainChannelProtocol.recvProb, PMF.map_apply,
      tsum_eq_single (some (m0 κ))]
    · simp
    · intro x hx
      simp [hx]
  rw [heval, Game.succProbability, PMF.bind_apply, tsum_bool]
  simp only [ProbComp.eval_uniform, PMF.uniformOfFintype_apply, Fintype.card_bool,
    Nat.cast_ofNat, ↓reduceIte, Bool.false_eq_true, ← mul_add]
  rw [ENNReal.toNNReal_mul, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat,
    ENNReal.toNNReal_add (PMF.apply_ne_top _ true) (PMF.apply_ne_top _ true),
    div_eq_inv_mul, add_comm]
  congr 2

end Cslib.Crypto.Protocols.UC.ChannelImpossibility
