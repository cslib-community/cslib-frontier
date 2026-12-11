/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.Protocol
import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.Realize

/-!
# UC Dolev-Strong broadcast protocol and realization tests
-/

/-!
## Concrete Executable Tests for `fbc`, `fsyncSig`, and the Dolev–Strong UC Protocol

Six kernel-checked concrete traces exercising `fbc`, `fsyncSig`, and `dsHybrid`/`dsProtocol`:

1. **3-party dishonest majority (`n = 3, t = 2, C = {1, 2}`, honest `sender = 0`)**: honest sender
   broadcasts `42`; forged injections of unsigned `99` are rejected; party `0` finishes with
   `extracted 0 = [42]` and `decided 2 0 = some (some 42)`.
2. **3-party corrupt-sender equivocation (`n = 3, t = 2, C = {0}`, honest `{1, 2}`)**: corrupted
   sender `0` sends `10` to party `1` and `20` to party `2`; honest parties relay in round `1`,
   both extract `{10, 20}`, and both decide `some none`.
3. **4-party late-chain pigeonhole witness (`n = 4, t = 2, C = {0, 1}`, honest `{2, 3}`)**:
   corrupted `{0, 1}` deliver `⟨77, [0, 1]⟩` only to party `3` in round `1`; party `3` broadcasts
   the length-3 chain `⟨77, [0, 1, 3]⟩` in round `2` while a forged length-3 chain `⟨88, [0, 1, 3]⟩`
   is rejected; both honest parties decide `some (some 77)`.
4. **Tightness boundary (`C.card > t`: `n = 4, t = 1, C = {0, 1}`, honest `{2, 3}`)**: corrupted
   `{0, 1}` inject `⟨77, [0, 1]⟩` only to party `2` in round `1`; party `2` decides `some (some 77)`
   while party `3` decides `some none`, confirming `fsyncSig` does not bake in agreement.
5. **No pre-emption of an honest sender**: stepping honest sender `0` before `recordSenderInput`
   leaves `ready 0 = false` and blocks `advanceRound` (and `fbc.finalize` before `broadcast` is a
   no-op); once `0` submits `42`, the protocol completes with `some (some 42)`.
6. **Direct forgery rejection (differential witness)**: `decide` check at `currentRound = 1` on a
   length-matching (`signers.length = 2`), `Nodup`, sender-rooted chain `[0, 1]` that
   `fsyncSig.onBackdoor (.inject …)` rejects the chain when honest party `0` has not signed `99`
   and accepts the exact same chain once `0` has signed `99`.
-/

namespace CslibFrontierTests.Crypto.UCDolevStrongProtocol

open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.DolevStrong

private def runStep {n : ℕ} (sender : Fin n) (t : ℕ)
    (st : DSHybridState n ℕ × SyncSigState n ℕ)
    (act : Fin n ⊕ SyncSigBackQ n ℕ) : DSHybridState n ℕ × SyncSigState n ℕ :=
  match act with
  | .inl i => stepHonestParty sender t i st.1 st.2
  | .inr q => (st.1, (st.2.onBackdoor sender (t + 1) q).2)

private def runTrace {n : ℕ} (sender : Fin n) (t : ℕ)
    (init : DSHybridState n ℕ × SyncSigState n ℕ)
    (acts : List (Fin n ⊕ SyncSigBackQ n ℕ)) : DSHybridState n ℕ × SyncSigState n ℕ :=
  acts.foldl (runStep sender t) init

/-! ### 1. 3-party dishonest majority (`n = 3, t = 2, C = {1, 2}`, honest `sender = 0`) -/

private def dishonestMajEnd : DSHybridState 3 ℕ × SyncSigState 3 ℕ :=
  runTrace (0 : Fin 3) 2
    (({} : DSHybridState 3 ℕ).recordSenderInput 0 0 42, { corrupt := ({1, 2} : Finset (Fin 3)) })
    [ .inl 0,
      .inr (.inject 0 { msg := 99, signers := [0] }),
      .inr .advanceRound,
      .inl 0,
      .inr (.inject 0 { msg := 42, signers := [0, 1] }),
      .inr (.inject 0 { msg := 99, signers := [0, 1] }),
      .inr .advanceRound,
      .inl 0,
      .inr (.inject 0 { msg := 42, signers := [0, 1, 2] }),
      .inr .advanceRound,
      .inl 0 ]

theorem dishonestMaj_validity_witness :
    dishonestMajEnd.2.currentRound = 3 ∧
      dishonestMajEnd.1.extracted 0 = [42] ∧
      dishonestMajEnd.1.decided 2 0 = some (some 42) := by
  decide

/-! ### 2. 3-party corrupt-sender equivocation (`n = 3, t = 2, C = {0}`, honest `{1, 2}`) -/

private def equivocationEnd : DSHybridState 3 ℕ × SyncSigState 3 ℕ :=
  runTrace (0 : Fin 3) 2 ({}, { corrupt := ({0} : Finset (Fin 3)) })
    [ .inl 1, .inl 2,
      .inr (.inject 1 { msg := 10, signers := [0] }),
      .inr (.inject 2 { msg := 20, signers := [0] }),
      .inr .advanceRound,
      .inl 1, .inl 2,
      .inr .advanceRound,
      .inl 1, .inl 2,
      .inr .advanceRound,
      .inl 1, .inl 2 ]

theorem corruptSender_equivocation_agreement :
    equivocationEnd.2.currentRound = 3 ∧
      10 ∈ equivocationEnd.1.extracted 1 ∧ 20 ∈ equivocationEnd.1.extracted 1 ∧
      10 ∈ equivocationEnd.1.extracted 2 ∧ 20 ∈ equivocationEnd.1.extracted 2 ∧
      equivocationEnd.1.decided 2 1 = some none ∧
      equivocationEnd.1.decided 2 2 = some none := by
  decide

/-! ### 3. 4-party late-chain pigeonhole witness (`n = 4, t = 2, C = {0, 1}`, honest `{2, 3}`) -/

private def lateChainMid : DSHybridState 4 ℕ × SyncSigState 4 ℕ :=
  runTrace (0 : Fin 4) 2 ({}, { corrupt := ({0, 1} : Finset (Fin 4)) })
    [ .inl 2, .inl 3,
      .inr .advanceRound,
      .inl 2, .inl 3,
      .inr (.inject 3 { msg := 77, signers := [0, 1] }),
      .inr .advanceRound,
      .inl 2, .inl 3 ]

private def lateChainEnd : DSHybridState 4 ℕ × SyncSigState 4 ℕ :=
  runTrace (0 : Fin 4) 2 lateChainMid
    [ .inr (.inject 2 { msg := 88, signers := [0, 1, 3] }),
      .inr .advanceRound,
      .inl 2, .inl 3 ]

theorem lateChain_pigeonhole_witness :
    let forgeRes :=
      lateChainMid.2.onBackdoor (0 : Fin 4) 3 (.inject 2 { msg := 88, signers := [0, 1, 3] })
    forgeRes.1 = .injected false ∧
      forgeRes.2.injected 2 = [] ∧
      lateChainEnd.2.currentRound = 3 ∧
      lateChainEnd.1.decided 2 2 = some (some 77) ∧
      lateChainEnd.1.decided 2 3 = some (some 77) := by
  decide

/-! ### 4. Tightness boundary: agreement fails when `C.card > t` (`n = 4, t = 1, C = {0, 1}`) -/

private def exceedThresholdEnd : DSHybridState 4 ℕ × SyncSigState 4 ℕ :=
  runTrace (0 : Fin 4) 1 ({}, { corrupt := ({0, 1} : Finset (Fin 4)) })
    [ .inl 2, .inl 3,
      .inr .advanceRound,
      .inl 2, .inl 3,
      .inr (.inject 2 { msg := 77, signers := [0, 1] }),
      .inr .advanceRound,
      .inl 2, .inl 3 ]

theorem exceedThreshold_disagreement_witness :
    exceedThresholdEnd.2.currentRound = 2 ∧
      exceedThresholdEnd.1.decided 1 2 = some (some 77) ∧
      exceedThresholdEnd.1.decided 1 3 = some none := by
  decide

/-! ### 5. Honest sender cannot be pre-empted (`dsHybrid` and `fbc`) -/

private def preemptAttempt : DSHybridState 3 ℕ × SyncSigState 3 ℕ :=
  runTrace (0 : Fin 3) 2 ({}, { corrupt := ({1, 2} : Finset (Fin 3)) })
    [ .inl 0, .inr .advanceRound ]

private def postSubmitComplete : DSHybridState 3 ℕ × SyncSigState 3 ℕ :=
  runTrace (0 : Fin 3) 2
    (preemptAttempt.1.recordSenderInput 0 0 42, preemptAttempt.2)
    [ .inl 0, .inr .advanceRound, .inl 0, .inr .advanceRound,
      .inl 0, .inr .advanceRound, .inl 0 ]

theorem honestSender_noPreemption_witness :
    preemptAttempt.2.currentRound = 0 ∧
      preemptAttempt.2.ready 0 = false ∧
      postSubmitComplete.2.currentRound = 3 ∧
      postSubmitComplete.1.decided 2 0 = some (some 42) ∧
      (({ senderCorrupt := false } : BroadcastState 3 ℕ).onBackdoor .finalize).2.outcome =
        none := by
  decide

/-! ### 6. Direct kernel forgery rejection (length-matching differential witness) -/

theorem forgery_rejected_witness :
    let ch : SyncSigChain 3 ℕ := { msg := 99, signers := [0, 1] }
    let stUnsigned : SyncSigState 3 ℕ :=
      { currentRound := 1, corrupt := ({1, 2} : Finset (Fin 3)) }
    let stSigned : SyncSigState 3 ℕ :=
      { currentRound := 1, corrupt := ({1, 2} : Finset (Fin 3)),
        signed := fun p => if p = 0 then [99] else [] }
    let resReject := stUnsigned.onBackdoor (0 : Fin 3) 3 (.inject 0 ch)
    let resAccept := stSigned.onBackdoor (0 : Fin 3) 3 (.inject 0 ch)
    ch.signers.head? = some 0 ∧ ch.signers.Nodup ∧
      ch.signers.length = stUnsigned.currentRound + 1 ∧
      resReject.1 = .injected false ∧ resReject.2.injected 0 = [] ∧
      resAccept.1 = .injected true ∧ resAccept.2.injected 0 = [ch] := by
  decide

end CslibFrontierTests.Crypto.UCDolevStrongProtocol

/-!
## Behavioral UC Realization and Tightness-Separation Tests for Dolev–Strong

Tests `dsSim` and the exact 0-error UC realization of `fbc` (`Realize.lean`) with two behavioral
checks:

1. **Corrupt-sender equivocation in both real and ideal UC executions**: explicit 3-party
   environment `equivocationEnv` (`C = {0}`) injects conflicting round-0 values `10` and `20`,
   runs all rounds, polls both honest parties, and verifies both return `some (.delivered none)`
   with probability `1` in BOTH `(dsProtocol, dummyAdversary)` and `(fbc.toProtocol, dsSim)`.
2. **Threshold tightness separation (`C.card > t` gives UC advantage `1`)**: for `n = 4, t = 1`,
   `C = {0, 1}`, explicit environment `disagreeEnv` outputs `true` with probability `1` against
   `(dsProtocol 4 0 1 ℕ, dummyAdversary)` (party `2` outputs `some 77`, party `3` outputs `none`),
   yet outputs `false` with probability `1` against `(fbc 4 0 ℕ, S)` for **every** simulator `S`
   (by `fbc_agreement`), proving distinguishing advantage `= 1`.
-/

namespace CslibFrontierTests.Crypto.UCDolevStrongRealize

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.DolevStrong
open scoped NNReal

/-! ### 1. Behavioral helper evaluating a list of network actions + two party polls -/

private def runAdvActions {n : ℕ} :
    List (Fin n ⊕ SyncSigBackQ n ℕ) → ProbOracleComp (DSExecSpec n ℕ) Unit
  | [] => pure ()
  | .inl i :: rest => do
    let _ ← queryAdv (.inr (.inl (.stepParty i)))
    runAdvActions rest
  | .inr q :: rest => do
    let _ ← queryAdv (.inr (.inr (.inr q)))
    runAdvActions rest

private def pureStep {n : ℕ} (sender : Fin n) (t : ℕ) (C : Finset (Fin n))
    (st : DSHybridState n ℕ × SyncSigState n ℕ) (act : Fin n ⊕ SyncSigBackQ n ℕ) :
    DSHybridState n ℕ × SyncSigState n ℕ :=
  match act with
  | .inl i => if i ∈ C then st else stepHonestParty sender t i st.1 st.2
  | .inr q => (st.1, (st.2.onBackdoor sender (t + 1) q).2)

private theorem closeEval_runAdvActions {n : ℕ} (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n))
    (acts : List (Fin n ⊕ SyncSigBackQ n ℕ)) (st : DSHybridState n ℕ × SyncSigState n ℕ) :
    Machine.closeEval ((corruptRouter C (dsProtocol n sender t ℕ κ C)).runFrom
      (runAdvActions acts) st) = PMF.pure ((), acts.foldl (pureStep sender t C) st) := by
  induction acts generalizing st with
  | nil => rw [runAdvActions]; erw [Machine.runFrom_pure, Machine.closeEval_pure]; rfl
  | cons a rest ih =>
    cases a with
    | inl i =>
      dsimp only [runAdvActions, List.foldl, pureStep]
      erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
        closeEval_real_stepParty sender t κ C i, PMF.pure_bind]
      exact ih _
    | inr q =>
      dsimp only [runAdvActions, List.foldl, pureStep]
      erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
        closeEval_real_syncSig sender t κ C (.inr q), PMF.pure_bind]
      exact ih _

private def pollTwoEnv {n : ℕ} (acts : List (Fin n ⊕ SyncSigBackQ n ℕ)) (i j : Fin n)
    (v₁ v₂ : Option ℕ) :
    Environment n (BroadcastInput ℕ) (BroadcastOutput ℕ)
      (RoutedNetQ n (BroadcastInput ℕ) (DSFullNetQ n ℕ))
      (RoutedNetR (BroadcastOutput ℕ) (DSFullNetR n ℕ)) := fun _ _ => do
  runAdvActions acts
  let o₁ ← queryParty i .poll
  let o₂ ← queryParty j .poll
  return decide (o₁ = some (.delivered v₁) ∧ o₂ = some (.delivered v₂))

private theorem eval_exec_pollTwoEnv {n : ℕ} (sender i j : Fin n) (t κ : ℕ) (C : Finset (Fin n))
    (acts : List (Fin n ⊕ SyncSigBackQ n ℕ)) (v₁ v₂ : Option ℕ) (z : List Bool)
    (hi : i ∉ C) (hj : j ∉ C)
    (hd₁ : (acts.foldl (pureStep sender t C) ({}, { corrupt := C })).1.decided t i = some v₁)
    (hd₂ : (acts.foldl (pureStep sender t C) ({}, { corrupt := C })).1.decided t j = some v₂) :
    (exec (dsProtocol n sender t ℕ) (dummyAdversary n _ _) C
      (pollTwoEnv acts i j v₁ v₂) κ z).eval = PMF.pure true := by
  rw [exec_dummyAdversary]
  set M₀ := corruptRouter C (dsProtocol n sender t ℕ κ C)
  change Machine.closeEval (M₀.link (pollTwoEnv acts i j v₁ v₂ κ z)) = PMF.pure true
  simp only [Machine.link, Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_map]
  have hinit : M₀.init.eval = PMF.pure ({}, { corrupt := C }) := by
    simp only [M₀, corruptRouter, dsProtocol, compose, Machine.comp, hybridWrap, dsHybrid,
      fsyncSig, IdealFunctionality.toProtocol, pure_bind, ProbComp.eval_pure]
  erw [hinit, PMF.pure_bind]
  dsimp only [pollTwoEnv]
  erw [Machine.runFrom_bind, Machine.closeEval_bind,
    closeEval_runAdvActions sender t κ C acts, PMF.pure_bind]
  set stF := acts.foldl (pureStep sender t C) ({}, { corrupt := C })
  have hp1 : Machine.closeEval ((M₀.handle (.inl (i, .poll))).run stF) =
      PMF.pure (some (.delivered v₁), stF) := by
    erw [closeEval_real_party sender t κ C i .poll]; simp only [hi, ↓reduceIte]; erw [hd₁]; rfl
  have hp2 : Machine.closeEval ((M₀.handle (.inl (j, .poll))).run stF) =
      PMF.pure (some (.delivered v₂), stF) := by
    erw [closeEval_real_party sender t κ C j .poll]; simp only [hj, ↓reduceIte]; erw [hd₂]; rfl
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, hp1, PMF.pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, hp2, PMF.pure_bind,
    Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  simp

/-! ### 2. Corrupt-sender equivocation in real and ideal UC executions -/

private def equivocationActs : List (Fin 3 ⊕ SyncSigBackQ 3 ℕ) :=
  [ .inl 1, .inl 2,
    .inr (.inject 1 { msg := 10, signers := [0] }),
    .inr (.inject 2 { msg := 20, signers := [0] }),
    .inr .advanceRound,
    .inl 1, .inl 2, .inr .advanceRound,
    .inl 1, .inl 2, .inr .advanceRound,
    .inl 1, .inl 2 ]

/-- In the 3-party corrupt-sender equivocation execution (`C = {0}`), both the real protocol and
the ideal execution with `dsSim` deliver `some (.delivered none)` to parties `1` and `2` with
probability `1`. -/
theorem equivocationEnv_real_and_ideal_true (κ : ℕ) (z : List Bool) :
    let Z := pollTwoEnv equivocationActs 1 2 none none
    (exec (dsProtocol 3 (0 : Fin 3) 2 ℕ) (dummyAdversary 3 _ _) ({0} : Finset (Fin 3)) Z κ z).eval =
        PMF.pure true ∧
      (exec (fbc 3 (0 : Fin 3) ℕ).toProtocol (dsSim 3 (0 : Fin 3) 2 ℕ) ({0} : Finset (Fin 3))
        Z κ z).eval = PMF.pure true := by
  have hreal := eval_exec_pollTwoEnv (0 : Fin 3) 1 2 2 κ {0} equivocationActs none none z
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨hreal, (eval_exec_dolevStrong_eq_ideal (0 : Fin 3) 2 {0} (Or.inl (by decide))
    (pollTwoEnv equivocationActs 1 2 none none) κ z).symm.trans hreal⟩

/-! ### 3. Tightness separation: `C.card > t` (`n = 4, t = 1, C = {0, 1}`) has UC advantage `1` -/

private def disagreeActs : List (Fin 4 ⊕ SyncSigBackQ 4 ℕ) :=
  [ .inl 2, .inl 3, .inr .advanceRound,
    .inl 2, .inl 3, .inr (.inject 2 { msg := 77, signers := [0, 1] }),
    .inr .advanceRound, .inl 2, .inl 3 ]

/-- When `C.card = 2 > t = 1` (`n = 4, C = {0, 1}`), `pollTwoEnv disagreeActs 2 3 (some 77) none`
outputs `true` with probability `1` in `dsProtocol 4 0 1 ℕ` and `false` with probability `1`
against `fbc 4 0 ℕ` for **every** simulator `S`, witnessing distinguishing advantage `1`. -/
theorem exceedThreshold_uc_separation
    (S : ExecAdversary 4 (BroadcastInput ℕ) (BroadcastOutput ℕ)
      (BroadcastBackQ 4 ℕ) (BroadcastBackR 4 ℕ)
      (RoutedNetQ 4 (BroadcastInput ℕ) (DSFullNetQ 4 ℕ))
      (RoutedNetR (BroadcastOutput ℕ) (DSFullNetR 4 ℕ)))
    (κ : ℕ) (z : List Bool) :
    advantage (dsProtocol 4 (0 : Fin 4) 1 ℕ) (fbc 4 (0 : Fin 4) ℕ).toProtocol
      (dummyAdversary 4 _ _) S ({0, 1} : Finset (Fin 4))
      (pollTwoEnv disagreeActs 2 3 (some 77) none) κ z = 1 := by
  set C : Finset (Fin 4) := {0, 1}
  have h2 : (2 : Fin 4) ∉ C := by decide
  have h3 : (3 : Fin 4) ∉ C := by decide
  have hreal := eval_exec_pollTwoEnv (0 : Fin 4) 2 3 1 κ C disagreeActs (some 77) none z
    h2 h3 (by decide) (by decide)
  have hideal : (exec (fbc 4 (0 : Fin 4) ℕ).toProtocol S C
      (pollTwoEnv disagreeActs 2 3 (some 77) none) κ z).eval = PMF.pure false := by
    set M₁ := execMachine (fbc 4 (0 : Fin 4) ℕ).toProtocol S κ C
    change Machine.closeEval (M₁.link (pollTwoEnv disagreeActs 2 3 (some 77) none κ z)) =
      PMF.pure false
    simp only [Machine.link, Machine.closeEval_bind, Machine.closeEval_sample,
      Machine.closeEval_map]
    refine (PMF.bind_const M₁.init.eval (PMF.pure false)).symm.trans ?_ |>.symm
    refine congrArg (PMF.bind M₁.init.eval) (funext fun s => ?_)
    dsimp only [pollTwoEnv]
    erw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.map_bind]
    set μ := Machine.closeEval (M₁.runFrom (runAdvActions disagreeActs) s)
    refine (PMF.bind_const μ (PMF.pure false)).symm.trans ?_
    refine congrArg (PMF.bind μ) (funext fun ⟨_, sA, sF⟩ => ?_)
    have hp : ∀ {i : Fin 4}, i ∉ C → Machine.closeEval ((M₁.handle (.inl (i, .poll))).run
        (sA, sF)) = PMF.pure ((sF.onInput 0 i .poll).1, (sA, sF)) := fun hi => by
      erw [execMachine_handle_inl_of_notMem _ _ _ _ hi]
      simp only [fbc, IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure,
        map_pure, BroadcastState.onInput]; split_ifs <;> rfl
    erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, hp h2, PMF.pure_bind,
      Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, hp h3, PMF.pure_bind,
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    have hneq : ¬ ((sF.onInput 0 2 .poll).1 = some (.delivered (some 77)) ∧
        (sF.onInput 0 3 .poll).1 = some (.delivered none)) := by
      rintro ⟨ho2, ho3⟩
      have heq := fbc_agreement (0 : Fin 4) κ C (pure ()) (s₁ := sF) (x := ((), sF))
        (by
          erw [Machine.runFrom_pure, Machine.closeEval_pure]
          exact (PMF.mem_support_pure_iff _ _).mpr rfl)
        ho2 ho3
      cases heq
    simp [hneq]
  rw [advantage, hreal, hideal]
  simp [Game.advantage, Game.succProbability]

end CslibFrontierTests.Crypto.UCDolevStrongRealize
