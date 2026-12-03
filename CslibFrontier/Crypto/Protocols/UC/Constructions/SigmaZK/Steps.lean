/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Core

import CslibFrontier.Crypto.Protocols.SSP.Basic

/-!
# Compact Oracle Step Semantics for Commit-Challenge-First UC Zero-Knowledge

Internal proof machinery for `CslibFrontier/Crypto/Protocols/UC/Constructions/SigmaZK.lean`:

* Closed-form PMF oracle kernels `realStep` and `idealStep` (against `fzkMembership`) together
  with the execution identities `exec_real_eq_runWith` and `exec_ideal_eq_runWith`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SigmaZKInternal.realStep`,
  `Cslib.Crypto.Protocols.UC.SigmaZKInternal.idealStep`.

## Main results

* `Cslib.Crypto.Protocols.UC.SigmaZKInternal.exec_real_eq_runWith`,
  `Cslib.Crypto.Protocols.UC.SigmaZKInternal.exec_ideal_eq_runWith`.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.SigmaZKInternal

open Cslib.Crypto.Protocols.UC
open scoped NNReal ENNReal

/-! ### Compact oracle step lemmas for real and ideal executions -/

section OracleSteps

variable {W X T E Z : Type} (cfg : SigmaZKParams W X T E Z)

/-- Environment query type against the dummy-adversary real/ideal `SigmaZK` executions. -/
abbrev ExecQ (W X T E Z : Type) : Type :=
  (Fin 2 × ZKInput X W) ⊕ RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z)

/-- Environment oracle specification for the dummy-adversary real/ideal `SigmaZK` executions. -/
abbrev ExecSpec (W X T E Z : Type) :=
  execSpec 2 (ZKInput X W) (ZKOutput X)
    (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
    (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z))

/-- Combined state of the real execution `sigmaZKProtocol cfg`. -/
abbrev RealState (κ : ℕ) : Type :=
  (ZKProverState W X T (cfg.proto κ).State Z × ZKVerifierState X T E) × ValComState E

/-- Combined state of the ideal execution `(fzkMembership cfg.rel, sigmaZKSim cfg simComp)`. -/
abbrev IdealState (X T E Z : Type) : Type :=
  SigmaZKSimState X T E Z × ZKState X

private noncomputable def realOracle [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] (κ : ℕ) (C : Finset (Fin 2)) (q : ExecQ W X T E Z) (s : RealState cfg κ) :
    PMF (ExecSpec W X T E Z q × RealState cfg κ) :=
  Machine.closeEval (((corruptRouter C (sigmaZKProtocol cfg κ C)).handle q).run s)

private noncomputable def idealOracle [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    (simComp : ℕ → X → E → ProbComp (T × Z)) (κ : ℕ) (C : Finset (Fin 2)) (q : ExecQ W X T E Z)
    (s : IdealState X T E Z) : PMF (ExecSpec W X T E Z q × IdealState X T E Z) :=
  Machine.closeEval
    (((execMachine (fzkMembership cfg.rel).toProtocol (sigmaZKSim cfg simComp) κ C).handle q).run s)

private theorem closeEval_runFrom_liftParty_sample_bind {κ : ℕ} {C : Finset (Fin 2)} {α β : Type}
    (p : ProbComp α)
    (k : α → ProbOracleComp (partySpec 2 (ValComInput E) (ValComOutput E)) β)
    (fc : ValComState E) :
    Machine.closeEval ((corruptRouter C ((fcomVal 1 E).toProtocol κ C)).runFrom
      (liftParty (ProbOracleComp.sample p >>= k)) fc) =
      p.eval.bind fun a => Machine.closeEval
        ((corruptRouter C ((fcomVal 1 E).toProtocol κ C)).runFrom (liftParty (k a)) fc) := by
  rw [liftParty_bind, liftParty_sample]
  erw [Machine.runFrom_bind, Machine.runFrom_sample]
  simp only [Machine.closeEval_bind, Machine.closeEval_map, Machine.closeEval_sample, PMF.bind_map]
  rfl

private theorem fcomVal_runFrom_liftParty_query_bind {κ : ℕ} {C : Finset (Fin 2)} {α : Type}
    {i : Fin 2} (hi : i ∉ C) (cx : ValComInput E)
    (k : Option (ValComOutput E) →
      ProbOracleComp (partySpec 2 (ValComInput E) (ValComOutput E)) α)
    (fc : ValComState E) {r : Option (ValComOutput E)} {fc' : ValComState E}
    (h : ValComState.stepInput 1 i cx fc = (r, fc')) :
    (corruptRouter C ((fcomVal 1 E).toProtocol κ C)).runFrom
      (liftParty (ProbOracleComp.query (spec := partySpec 2 (ValComInput E) (ValComOutput E))
        (i, cx) >>= k)) fc =
      (corruptRouter C ((fcomVal 1 E).toProtocol κ C)).runFrom (liftParty (k r)) fc' := by
  have hq : (corruptRouter C ((fcomVal 1 E).toProtocol κ C)).runFrom
      (liftParty (ProbOracleComp.query (spec := partySpec 2 (ValComInput E) (ValComOutput E))
        (i, cx))) fc = pure (r, fc') := by
    rw [liftParty_query]
    erw [Machine.runFrom_query, corruptRouter_handle_inl_of_notMem _ _ hi]
    change ProbOracleComp.sample (pure (ValComState.stepInput 1 i cx fc)) = _
    rw [h]; rfl
  rw [liftParty_bind]
  erw [Machine.runFrom_bind, hq, pure_bind]

private theorem closeEval_runFrom_liftNet_sample_bind {κ : ℕ} {C : Finset (Fin 2)} {α β : Type}
    (p : ProbComp α) (k : α → ProbOracleComp (FzkMembershipNetSpec X W) β) (sf : ZKState X) :
    Machine.closeEval ((corruptRouter C ((fzkMembership cfg.rel).toProtocol κ C)).runFrom
      (liftNet (ProbOracleComp.sample p >>= k)) sf) =
      p.eval.bind fun a => Machine.closeEval
        ((corruptRouter C ((fzkMembership cfg.rel).toProtocol κ C)).runFrom
          (liftNet (k a)) sf) := by
  simp only [liftNet, Machine.liftRightProgram_bind, Machine.liftRightProgram_sample]
  erw [Machine.runFrom_bind, Machine.runFrom_sample]
  simp only [Machine.closeEval_bind, Machine.closeEval_map, Machine.closeEval_sample, PMF.bind_map]
  rfl

private theorem fzkMembership_runFrom_liftNet_backdoor_bind {κ : ℕ} {C : Finset (Fin 2)} {α : Type}
    (bq : ZKBackdoor X) (sf : ZKState X) {r : Option X} {sf' : ZKState X}
    (h : ((fzkMembership cfg.rel).onBackdoor bq).run sf = pure (r, sf'))
    (k : RoutedNetR (ZKOutput X) (Option X) → ProbOracleComp (FzkMembershipNetSpec X W) α) :
    (corruptRouter C ((fzkMembership cfg.rel).toProtocol κ C)).runFrom
      (liftNet (ProbOracleComp.query (spec := FzkMembershipNetSpec X W) (.inr bq) >>= k)) sf =
      (corruptRouter C ((fzkMembership cfg.rel).toProtocol κ C)).runFrom
        (liftNet (k (.inr r))) sf' := by
  refine runFrom_liftNet_bind_of_pure _ k ?_
  simp only [liftNet, Machine.liftRightProgram_query]
  erw [Machine.runFrom_query, corruptRouter_handle_inr_inr, StateT.run_map]
  change (fun p => (Sum.inr p.1, p.2)) <$>
    ProbOracleComp.sample (((fzkMembership cfg.rel).onBackdoor bq).run sf) = _
  rw [h]; rfl

/-- Closed-form PMF of `ensureProverCommit` evaluated against `fcomVal` state `fc`. -/
noncomputable def ensureProverCommitPMF (κ : ℕ)
    (p : ZKProverState W X T (cfg.proto κ).State Z) (fc : ValComState E) :
    PMF (Option (X × T) × ZKProverState W X T (cfg.proto κ).State Z) :=
  match p with
  | .ready x w =>
    match ValComState.receiverView fc with
    | some _ => (cfg.sampleCommit κ w x).eval.map fun ts =>
        (some (x, ts.1), .sentCommit x w ts.1 ts.2)
    | none => PMF.pure (none, .ready x w)
  | .sentCommit x w t st => PMF.pure (some (x, t), .sentCommit x w t st)
  | .sentResp x t z => PMF.pure (some (x, t), .sentResp x t z)
  | .idle => PMF.pure (none, .idle)

/-- Pure evaluation of `ensureProverResp` against `fcomVal` state `fc`. -/
def ensureProverRespVal (κ : ℕ)
    (p : ZKProverState W X T (cfg.proto κ).State Z) (fc : ValComState E) :
    Option Z × ZKProverState W X T (cfg.proto κ).State Z :=
  match p with
  | .sentCommit x w t st =>
    match ValComState.receiverView fc with
    | some (.opened e) =>
      let z := (cfg.proto κ).respond w x st e
      (some z, .sentResp x t z)
    | _ => (none, .sentCommit x w t st)
  | .sentResp x t z => (some z, .sentResp x t z)
  | .idle => (none, .idle)
  | .ready x w => (none, .ready x w)

/-- Closed-form one-step PMF oracle kernel of the real execution `sigmaZKProtocol cfg`. -/
noncomputable def realStep [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] (κ : ℕ) (C : Finset (Fin 2)) (q : ExecQ W X T E Z) (s : RealState cfg κ) :
    PMF (ExecSpec W X T E Z q × RealState cfg κ) :=
  let ((p, v), fc) := s
  match q with
  | .inl (i, inp) =>
    if i ∈ C then PMF.pure (none, s)
    else if i = 0 then
      match inp, p with
      | .prove x w, .idle =>
        if cfg.rel w x then PMF.pure (none, ((.ready x w, v), fc)) else PMF.pure (none, s)
      | _, _ => PMF.pure (none, s)
    else
      match inp, v with
      | .query, .done (some x) => PMF.pure (some (.verified x), s)
      | _, _ => PMF.pure (none, s)
  | .inr (.inl (_, _)) => PMF.pure (.inl none, s)
  | .inr (.inr (.inl .initChallenge)) =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), s)
    else match v with
      | .idle => (cfg.sampleChallenge κ).eval.map fun e =>
          (.inr (.inl .ack), ((p, .committed e), (ValComState.stepInput 1 1 (.commit e) fc).2))
      | _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inl .readCommit)) =>
    if (0 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.commitMsg none)), s)
    else (ensureProverCommitPMF cfg κ p fc).map fun mp =>
      (.inr (.inl (.commitMsg mp.1)), ((mp.2, v), fc))
  | .inr (.inr (.inl (.deliverCommit x t))) =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), s)
    else match v with
      | .committed e =>
        if (0 : Fin 2) ∈ C then
          PMF.pure (.inr (.inl .ack), ((p, .opened e x t), ValComState.applyOpen fc))
        else (ensureProverCommitPMF cfg κ p fc).map fun mp =>
          if mp.1 = some (x, t) then
            (.inr (.inl .ack), ((mp.2, .opened e x t), ValComState.applyOpen fc))
          else (.inr (.inl .ack), ((mp.2, .committed e), fc))
      | _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inl .readResp)) =>
    if (0 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.respMsg none)), s)
    else let mp := ensureProverRespVal cfg κ p fc
      PMF.pure (.inr (.inl (.respMsg mp.1)), ((mp.2, v), fc))
  | .inr (.inr (.inl (.deliverResp z))) =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), s)
    else match v with
      | .opened e x t =>
        if (0 : Fin 2) ∈ C then
          let out := if (cfg.proto κ).verify x t e z then some x else none
          PMF.pure (.inr (.inl .ack), ((p, .done out), fc))
        else let mp := ensureProverRespVal cfg κ p fc
          if mp.1 = some z then
            let out := if (cfg.proto κ).verify x t e z then some x else none
            PMF.pure (.inr (.inl .ack), ((mp.2, .done out), fc))
          else PMF.pure (.inr (.inl .ack), ((mp.2, .opened e x t), fc))
      | _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inr rq)) =>
    let res := ValComState.stepRouted 1 C rq fc
    PMF.pure (.inr (.inr res.1), ((p, v), res.2))

private theorem closeEval_ensureProverCommitPMF_bind {κ : ℕ} {C : Finset (Fin 2)} {α : Type}
    (h0 : (0 : Fin 2) ∉ C) (p : ZKProverState W X T (cfg.proto κ).State Z)
    (k : Option (X × T) × ZKProverState W X T (cfg.proto κ).State Z →
      ProbOracleComp (partySpec 2 (ValComInput E) (ValComOutput E)) α)
    (fc : ValComState E) :
    Machine.closeEval ((corruptRouter C ((fcomVal 1 E).toProtocol κ C)).runFrom
      (liftParty (ensureProverCommit cfg κ p >>= k)) fc) =
      (ensureProverCommitPMF cfg κ p fc).bind fun mp => Machine.closeEval
        ((corruptRouter C ((fcomVal 1 E).toProtocol κ C)).runFrom (liftParty (k mp)) fc) := by
  have hc : Machine.closeEval ((corruptRouter C ((fcomVal 1 E).toProtocol κ C)).runFrom
      (liftParty (ensureProverCommit cfg κ p)) fc) =
      (ensureProverCommitPMF cfg κ p fc).map (·, fc) := by
    cases p with
    | idle | sentCommit _ _ _ _ | sentResp _ _ _ =>
      simp only [ensureProverCommit, ensureProverCommitPMF, PMF.pure_map]; rfl
    | ready x w =>
      dsimp only [ensureProverCommit, ensureProverCommitPMF]
      rw [fcomVal_runFrom_liftParty_query_bind h0 .query _ fc rfl]
      cases ValComState.receiverView fc with
      | none => simp only [PMF.pure_map]; rfl
      | some _ =>
        rw [closeEval_runFrom_liftParty_sample_bind, PMF.map_comp]; rfl
  rw [liftParty_bind]
  erw [Machine.runFrom_bind]
  simp only [Machine.closeEval_bind]
  rw [hc]; erw [PMF.bind_map]; rfl

private theorem runFrom_ensureProverResp_bind {κ : ℕ} {C : Finset (Fin 2)} {α : Type}
    (h0 : (0 : Fin 2) ∉ C) (p : ZKProverState W X T (cfg.proto κ).State Z)
    (k : Option Z × ZKProverState W X T (cfg.proto κ).State Z →
      ProbOracleComp (partySpec 2 (ValComInput E) (ValComOutput E)) α)
    (fc : ValComState E) :
    (corruptRouter C ((fcomVal 1 E).toProtocol κ C)).runFrom
      (liftParty (ensureProverResp cfg κ p >>= k)) fc =
      (corruptRouter C ((fcomVal 1 E).toProtocol κ C)).runFrom
        (liftParty (k (ensureProverRespVal cfg κ p fc))) fc := by
  have hr : (corruptRouter C ((fcomVal 1 E).toProtocol κ C)).runFrom
      (liftParty (ensureProverResp cfg κ p)) fc =
      pure (ensureProverRespVal cfg κ p fc, fc) := by
    cases p with
    | idle | ready _ _ | sentResp _ _ _ => rfl
    | sentCommit x w t st =>
      dsimp only [ensureProverResp, ensureProverRespVal]
      rw [fcomVal_runFrom_liftParty_query_bind h0 .query _ fc rfl]
      cases ValComState.receiverView fc with
      | none => rfl
      | some o => cases o <;> rfl
  rw [liftParty_bind]
  erw [Machine.runFrom_bind, hr, pure_bind]

private theorem realOracle_inr_inr [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] (κ : ℕ) (C : Finset (Fin 2)) (q : SigmaZKFullNetQ X T E Z)
    (p : ZKProverState W X T (cfg.proto κ).State Z) (v : ZKVerifierState X T E)
    (fc : ValComState E) :
    realOracle cfg κ C (.inr (.inr q)) ((p, v), fc) =
      (Machine.closeEval ((corruptRouter C ((fcomVal 1 E).toProtocol κ C)).runFrom
        (((hybridWrap (sigmaZKHybrid cfg κ C)).handle (.inr q)).run (p, v)) fc)).map
        fun ((r, pv'), fc') => (.inr r, (pv', fc')) := by
  dsimp only [realOracle]
  rw [corruptRouter_handle_inr_inr]
  erw [StateT.run_map, Machine.closeEval_map]
  dsimp only [sigmaZKProtocol, compose, Machine.comp, StateT.run]
  erw [Machine.closeEval_map, PMF.map_comp]; rfl

private theorem realOracle_outer [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] (κ : ℕ) (C : Finset (Fin 2)) (oq : SigmaZKNetQ X T Z)
    (p : ZKProverState W X T (cfg.proto κ).State Z) (v : ZKVerifierState X T E)
    (fc : ValComState E) :
    realOracle cfg κ C (.inr (.inr (.inl oq))) ((p, v), fc) =
      (Machine.closeEval ((corruptRouter C ((fcomVal 1 E).toProtocol κ C)).runFrom
        (liftParty (((sigmaZKHybrid cfg κ C).handle (.inr oq)).run (p, v))) fc)).map
        fun ((r, pv'), fc') => (.inr (.inl r), (pv', fc')) := by
  rw [realOracle_inr_inr]
  change (Machine.closeEval ((corruptRouter C ((fcomVal 1 E).toProtocol κ C)).runFrom
    (liftParty ((Sum.inl <$> (sigmaZKHybrid cfg κ C).handle (.inr oq)).run (p, v))) fc)).map _ = _
  erw [StateT.run_map, liftParty_map, Machine.runFrom_map, Machine.closeEval_map, PMF.map_comp]
  rfl

private theorem realOracle_eq_realStep [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] (κ : ℕ) (C : Finset (Fin 2)) (q : ExecQ W X T E Z) (s : RealState cfg κ) :
    realOracle cfg κ C q s = realStep cfg κ C q s := by
  rcases s with ⟨⟨p, v⟩, fc⟩
  rcases q with ⟨i, inp⟩ | (⟨i, inp⟩ | (oq | rq))
  · by_cases hi : i ∈ C
    · simp only [realOracle, realStep, hi, ↓reduceIte, corruptRouter_handle_inl_of_mem _ _ hi]; rfl
    · simp only [realOracle, realStep, hi, ↓reduceIte, corruptRouter_handle_inl_of_notMem _ _ hi]
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte] at hi ⊢
        simp only [sigmaZKProtocol, compose, Machine.comp, hybridWrap, sigmaZKHybrid, StateT.run,
          hi, ↓reduceIte]
        cases inp <;> cases p <;> try rfl
        dsimp only; split_ifs <;> rfl
      · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte] at hi ⊢
        simp only [sigmaZKProtocol, compose, Machine.comp, hybridWrap, sigmaZKHybrid, StateT.run,
          hi, Fin.reduceEq, ↓reduceIte]
        cases inp with
        | prove _ _ => rfl
        | query => cases v with
          | idle | committed _ | opened _ _ _ => rfl
          | done ox => cases ox <;> rfl
  · by_cases hi : i ∈ C
    · simp only [realOracle, realStep, corruptRouter_handle_inr_inl_of_mem _ _ hi]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at hi ⊢ <;>
        simp only [sigmaZKProtocol, compose, Machine.comp, hybridWrap, sigmaZKHybrid, StateT.run,
          hi, ↓reduceIte, Fin.reduceEq] <;> rfl
    · simp only [realOracle, realStep, corruptRouter_handle_inr_inl_of_notMem _ _ hi]; rfl
  · rw [realOracle_outer]
    cases oq with
    | initChallenge =>
      dsimp only [realStep, sigmaZKHybrid, StateT.run]
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [h1, ↓reduceIte]; exact PMF.pure_map _ _
      · simp only [h1, ↓reduceIte]
        cases v with
        | committed _ | opened _ _ _ | done _ => exact PMF.pure_map _ _
        | idle =>
          rw [closeEval_runFrom_liftParty_sample_bind, PMF.map_bind]
          refine congrArg (PMF.bind _) (funext fun e => ?_)
          rw [fcomVal_runFrom_liftParty_query_bind h1 (.commit e) _ fc
            (r := none) (fc' := (ValComState.stepInput 1 1 (.commit e) fc).2) (by cases fc <;> rfl)]
          exact PMF.pure_map _ _
    | readCommit =>
      dsimp only [realStep, sigmaZKHybrid, StateT.run]
      by_cases h0 : (0 : Fin 2) ∈ C
      · simp only [h0, ↓reduceIte]; exact PMF.pure_map _ _
      · simp only [h0, ↓reduceIte]
        rw [closeEval_ensureProverCommitPMF_bind cfg h0, PMF.map_bind]
        exact congrArg (PMF.bind _) (funext fun _ => PMF.pure_map _ _)
    | deliverCommit x t =>
      dsimp only [realStep, sigmaZKHybrid, StateT.run]
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [h1, ↓reduceIte]; exact PMF.pure_map _ _
      · simp only [h1, ↓reduceIte]
        cases v with
        | idle | opened _ _ _ | done _ => exact PMF.pure_map _ _
        | committed e =>
          by_cases h0 : (0 : Fin 2) ∈ C
          · simp only [h0, ↓reduceIte]
            rw [fcomVal_runFrom_liftParty_query_bind h1 .openCom _ fc rfl]; exact PMF.pure_map _ _
          · simp only [h0, ↓reduceIte]
            rw [closeEval_ensureProverCommitPMF_bind cfg h0, PMF.map_bind]
            refine congrArg (PMF.bind _) (funext fun mp => ?_)
            dsimp only [Function.comp]
            by_cases hm : mp.1 = some (x, t)
            · simp only [hm, ↓reduceIte]
              rw [fcomVal_runFrom_liftParty_query_bind h1 .openCom _ fc rfl]; exact PMF.pure_map _ _
            · simp only [hm, ↓reduceIte]; exact PMF.pure_map _ _
    | readResp =>
      dsimp only [realStep, sigmaZKHybrid, StateT.run]
      by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte]
      · exact PMF.pure_map _ _
      · rw [runFrom_ensureProverResp_bind cfg h0]; exact PMF.pure_map _ _
    | deliverResp z =>
      dsimp only [realStep, sigmaZKHybrid, StateT.run]
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [h1, ↓reduceIte]; exact PMF.pure_map _ _
      · simp only [h1, ↓reduceIte]
        cases v with
        | idle | committed _ | done _ => exact PMF.pure_map _ _
        | opened e x t =>
          by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte]
          · exact PMF.pure_map _ _
          · rw [runFrom_ensureProverResp_bind cfg h0]; split_ifs <;> exact PMF.pure_map _ _
  · rw [realOracle_inr_inr]
    dsimp only [hybridWrap, realStep]
    erw [StateT.run_lift, Machine.runFrom_bind, Machine.runFrom_map, Machine.runFrom_query]
    simp only [Machine.runFrom_pure, Machine.closeEval_bind, Machine.closeEval_map,
      Machine.closeEval_pure, PMF.bind_map, PMF.map_bind]
    have hstep : Machine.closeEval
        (((corruptRouter C ((fcomVal 1 E).toProtocol κ C)).handle (.inr rq)).run fc) =
        PMF.pure (ValComState.stepRouted 1 C rq fc) := by
      rcases rq with ⟨i, cx⟩ | bq
      · by_cases hi : i ∈ C
        · simp only [ValComState.stepRouted, hi, ↓reduceIte,
            corruptRouter_handle_inr_inl_of_mem _ _ hi]; rfl
        · simp only [ValComState.stepRouted, hi, ↓reduceIte,
            corruptRouter_handle_inr_inl_of_notMem _ _ hi]; rfl
      · rw [corruptRouter_handle_inr_inr]; rfl
    rw [hstep]; erw [PMF.pure_bind]; exact PMF.pure_map _ _

/-- Closed-form PMF of `simEnsureTranscript` evaluated against `fzkMembership` state `sf`. -/
noncomputable def simEnsureTranscriptPMF (simComp : ℕ → X → E → ProbComp (T × Z))
    (κ : ℕ) (ss : SigmaZKSimState X T E Z) (sf : ZKState X) :
    PMF (Option (X × T) × SigmaZKSimState X T E Z) :=
  match ss.simTranscript with
  | some (x, t, _) => PMF.pure (some (x, t), ss)
  | none =>
    match ss.fcom with
    | .active e ph =>
      if ph.recDelivered then
        match sf.stmt with
        | some x => (simComp κ x e).eval.map fun tz =>
            (some (x, tz.1), { ss with simTranscript := some (x, tz.1, tz.2) })
        | none => PMF.pure (none, ss)
      else PMF.pure (none, ss)
    | .idle => PMF.pure (none, ss)

open Classical in
/-- Pure state transition of `fzkMembership cfg.rel` on backdoor query `corruptProve x`. -/
noncomputable def fzkMembershipStepCorruptProve (x : X) (sf : ZKState X) : ZKState X :=
  if sf.corrupt0 && sf.stmt.isNone then
    if ∃ w, cfg.rel w x then { sf with stmt := some x } else sf
  else sf

/-- Pure state transition of `fzkMembership cfg.rel` on backdoor query `deliver`. -/
def fzkMembershipStepDeliver (sf : ZKState X) : ZKState X :=
  if sf.stmt.isSome then { sf with delivered := true } else sf

/-- Closed-form one-step PMF oracle kernel of the ideal execution `(fzkMembership, sigmaZKSim)`. -/
noncomputable def idealStep [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] (simComp : ℕ → X → E → ProbComp (T × Z)) (κ : ℕ) (C : Finset (Fin 2))
    (q : ExecQ W X T E Z) (s : IdealState X T E Z) :
    PMF (ExecSpec W X T E Z q × IdealState X T E Z) :=
  let (ss, sf) := s
  match q with
  | .inl (i, inp) =>
    if i ∈ C then PMF.pure (none, s)
    else if i = 0 then
      match inp with
      | .prove x w =>
        if sf.stmt.isNone then
          if cfg.rel w x then PMF.pure (none, (ss, { sf with stmt := some x }))
          else PMF.pure (none, s)
        else PMF.pure (none, s)
      | .query => PMF.pure (none, s)
    else
      match inp with
      | .query => if sf.delivered then PMF.pure (sf.stmt.map .verified, s) else PMF.pure (none, s)
      | .prove _ _ => PMF.pure (none, s)
  | .inr (.inl (_, _)) => PMF.pure (.inl none, s)
  | .inr (.inr (.inl .initChallenge)) =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), s)
    else match ss.verifier with
      | .idle => (cfg.sampleChallenge κ).eval.map fun e =>
          let fc' := (ValComState.stepInput 1 1 (.commit e) ss.fcom).2
          (.inr (.inl .ack), ({ ss with fcom := fc', verifier := .committed e }, sf))
      | _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inl .readCommit)) =>
    if (0 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.commitMsg none)), s)
    else (simEnsureTranscriptPMF simComp κ ss sf).map fun ms =>
      (.inr (.inl (.commitMsg ms.1)), (ms.2, sf))
  | .inr (.inr (.inl (.deliverCommit x t))) =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), s)
    else match ss.verifier with
      | .committed e =>
        if (0 : Fin 2) ∈ C then
          PMF.pure (.inr (.inl .ack),
            ({ ss with fcom := ValComState.applyOpen ss.fcom, verifier := .opened e x t }, sf))
        else (simEnsureTranscriptPMF simComp κ ss sf).map fun ms =>
          if ms.1 = some (x, t) then
            (.inr (.inl .ack),
              ({ ms.2 with fcom := ValComState.applyOpen ms.2.fcom, verifier := .opened e x t },
                sf))
          else (.inr (.inl .ack), (ms.2, sf))
      | _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inl .readResp)) =>
    if (0 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.respMsg none)), s)
    else let ms := simEnsureResp ss
      PMF.pure (.inr (.inl (.respMsg ms.1)), (ms.2, sf))
  | .inr (.inr (.inl (.deliverResp z))) =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), s)
    else match ss.verifier with
      | .opened e x t =>
        if (0 : Fin 2) ∈ C then
          if (cfg.proto κ).verify x t e z = true then
            let sf' := fzkMembershipStepDeliver (fzkMembershipStepCorruptProve cfg x sf)
            PMF.pure (.inr (.inl .ack), ({ ss with verifier := .done (some x) }, sf'))
          else PMF.pure (.inr (.inl .ack), ({ ss with verifier := .done none }, sf))
        else let ms := simEnsureResp ss
          if ms.1 = some z then
            if (cfg.proto κ).verify x t e z = true then
              PMF.pure (.inr (.inl .ack),
                ({ ms.2 with verifier := .done (some x) }, fzkMembershipStepDeliver sf))
            else PMF.pure (.inr (.inl .ack), ({ ms.2 with verifier := .done none }, sf))
          else PMF.pure (.inr (.inl .ack), (ms.2, sf))
      | _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inr rq)) =>
    let res := ValComState.stepRouted 1 C rq ss.fcom
    PMF.pure (.inr (.inr res.1), ({ ss with fcom := res.2 }, sf))

private theorem closeEval_simEnsureTranscriptPMF_bind {simComp : ℕ → X → E → ProbComp (T × Z)}
    {κ : ℕ} {C : Finset (Fin 2)} {α : Type} (ss : SigmaZKSimState X T E Z)
    (k : Option (X × T) × SigmaZKSimState X T E Z → ProbOracleComp (FzkMembershipNetSpec X W) α)
    (sf : ZKState X) :
    Machine.closeEval ((corruptRouter C ((fzkMembership cfg.rel).toProtocol κ C)).runFrom
      (liftNet (simEnsureTranscript (W := W) simComp κ ss >>= k)) sf) =
      (simEnsureTranscriptPMF simComp κ ss sf).bind fun ms => Machine.closeEval
        ((corruptRouter C ((fzkMembership cfg.rel).toProtocol κ C)).runFrom
          (liftNet (k ms)) sf) := by
  have ht : Machine.closeEval ((corruptRouter C ((fzkMembership cfg.rel).toProtocol κ C)).runFrom
      (liftNet (simEnsureTranscript (W := W) simComp κ ss)) sf) =
      (simEnsureTranscriptPMF simComp κ ss sf).map (·, sf) := by
    dsimp only [simEnsureTranscript, simEnsureTranscriptPMF]
    cases ss.simTranscript with
    | some _ => simp only [PMF.pure_map]; rfl
    | none =>
      cases ss.fcom with
      | idle => simp only [PMF.pure_map]; rfl
      | active e ph =>
        cases hrec : ph.recDelivered with
        | false => simp only [hrec, Bool.false_eq_true, ↓reduceIte, PMF.pure_map]; rfl
        | true =>
          simp only [hrec, ↓reduceIte]
          have hpoll : (corruptRouter C ((fzkMembership cfg.rel).toProtocol κ C)).runFrom
              (liftNet (pollFzkMembership (W := W) (X := X))) sf = pure (sf.stmt, sf) := by
            dsimp only [pollFzkMembership]
            rw [fzkMembership_runFrom_liftNet_backdoor_bind cfg .query sf rfl]; rfl
          erw [runFrom_liftNet_bind_of_pure _ _ hpoll]
          cases sf.stmt with
          | none => simp only [PMF.pure_map]; rfl
          | some x =>
            rw [closeEval_runFrom_liftNet_sample_bind cfg, PMF.map_comp]; rfl
  simp only [liftNet, Machine.liftRightProgram_bind]
  erw [Machine.runFrom_bind]
  simp only [Machine.closeEval_bind]
  rw [← liftNet, ht]; erw [PMF.bind_map]; rfl

private theorem fzkMembership_onBackdoor_corruptProve_eq (x : X) (sf : ZKState X) :
    ((fzkMembership cfg.rel).onBackdoor (.corruptProve x)).run sf =
      pure (none, fzkMembershipStepCorruptProve cfg x sf) := by
  dsimp only [fzkMembership, fzkMembershipStepCorruptProve, StateT.run]; split_ifs <;> rfl

private theorem fzkMembership_onBackdoor_deliver_eq (sf : ZKState X) :
    ((fzkMembership cfg.rel).onBackdoor .deliver).run sf =
      pure (none, fzkMembershipStepDeliver sf) := by
  dsimp only [fzkMembership, fzkMembershipStepDeliver, StateT.run]; split_ifs <;> rfl

private theorem idealOracle_eq_idealStep [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] (simComp : ℕ → X → E → ProbComp (T × Z)) (κ : ℕ) (C : Finset (Fin 2))
    (q : ExecQ W X T E Z) (s : IdealState X T E Z) :
    idealOracle cfg simComp κ C q s = idealStep cfg simComp κ C q s := by
  rcases s with ⟨ss, sf⟩
  have hinr : ∀ rq : RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z),
      idealOracle cfg simComp κ C (.inr rq) (ss, sf) =
        (Machine.closeEval ((corruptRouter C ((fzkMembership cfg.rel).toProtocol κ C)).runFrom
          (liftNet (((sigmaZKSim cfg simComp κ C).handle rq).run ss)) sf)).map
          fun ((r, ss'), sf') => (r, (ss', sf')) := fun rq => by
    dsimp only [idealOracle]; erw [execMachine_handle_inr, Machine.closeEval_map]; rfl
  rcases q with ⟨i, inp⟩ | (⟨i, inp⟩ | (oq | rq))
  · dsimp only [idealStep]
    by_cases hi : i ∈ C
    · simp only [idealOracle, hi, ↓reduceIte, execMachine_handle_inl_of_mem _ _ _ _ hi]; rfl
    · simp only [idealOracle, hi, ↓reduceIte]
      erw [execMachine_handle_inl_of_notMem _ _ _ _ hi, Machine.closeEval_map]
      dsimp only [IdealFunctionality.toProtocol, fzkMembership, StateT.run]
      by_cases h0 : i = 0 <;> simp only [h0, ↓reduceIte] <;> cases inp <;> dsimp only
      all_goals try exact PMF.pure_map _ _
      · split_ifs <;> exact PMF.pure_map _ _
      · cases sf.delivered <;> exact PMF.pure_map _ _
  · rw [hinr]; dsimp only [idealStep, sigmaZKSim, StateT.run]; exact PMF.pure_map _ _
  · rw [hinr]
    cases oq with
    | initChallenge =>
      dsimp only [idealStep, sigmaZKSim, StateT.run]
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [h1, ↓reduceIte]; exact PMF.pure_map _ _
      · simp only [h1, ↓reduceIte]
        cases ss.verifier with
        | committed _ | opened _ _ _ | done _ => exact PMF.pure_map _ _
        | idle =>
          rw [closeEval_runFrom_liftNet_sample_bind cfg, PMF.map_bind]
          exact congrArg (PMF.bind _) (funext fun _ => PMF.pure_map _ _)
    | readCommit =>
      dsimp only [idealStep, sigmaZKSim, StateT.run]
      by_cases h0 : (0 : Fin 2) ∈ C
      · simp only [h0, ↓reduceIte]; exact PMF.pure_map _ _
      · simp only [h0, ↓reduceIte]
        rw [closeEval_simEnsureTranscriptPMF_bind cfg, PMF.map_bind]
        exact congrArg (PMF.bind _) (funext fun _ => PMF.pure_map _ _)
    | deliverCommit x t =>
      dsimp only [idealStep, sigmaZKSim, StateT.run]
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [h1, ↓reduceIte]; exact PMF.pure_map _ _
      · simp only [h1, ↓reduceIte]
        cases ss.verifier with
        | idle | opened _ _ _ | done _ => exact PMF.pure_map _ _
        | committed e =>
          by_cases h0 : (0 : Fin 2) ∈ C
          · simp only [h0, ↓reduceIte]; exact PMF.pure_map _ _
          · simp only [h0, ↓reduceIte]
            rw [closeEval_simEnsureTranscriptPMF_bind cfg, PMF.map_bind]
            refine congrArg (PMF.bind _) (funext fun ms => ?_)
            dsimp only [Function.comp]
            by_cases hm : ms.1 = some (x, t) <;>
              (simp only [hm, ↓reduceIte]; exact PMF.pure_map _ _)
    | readResp =>
      dsimp only [idealStep, sigmaZKSim, StateT.run]
      by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte] <;> exact PMF.pure_map _ _
    | deliverResp z =>
      dsimp only [idealStep, sigmaZKSim, StateT.run]
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [h1, ↓reduceIte]; exact PMF.pure_map _ _
      · simp only [h1, ↓reduceIte]
        cases ss.verifier with
        | idle | committed _ | done _ => exact PMF.pure_map _ _
        | opened e x t =>
          by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte]
          · split_ifs
            · rw [fzkMembership_runFrom_liftNet_backdoor_bind cfg (.corruptProve x) sf
                  (fzkMembership_onBackdoor_corruptProve_eq cfg x sf),
                fzkMembership_runFrom_liftNet_backdoor_bind cfg .deliver _
                  (fzkMembership_onBackdoor_deliver_eq cfg _)]
              exact PMF.pure_map _ _
            · exact PMF.pure_map _ _
          · split_ifs
            · rw [fzkMembership_runFrom_liftNet_backdoor_bind cfg .deliver sf
                (fzkMembership_onBackdoor_deliver_eq cfg sf)]
              exact PMF.pure_map _ _
            · exact PMF.pure_map _ _
            · exact PMF.pure_map _ _
  · rw [hinr]; dsimp only [idealStep, sigmaZKSim, StateT.run]; exact PMF.pure_map _ _

/-- Real dummy-adversary execution equals `ProbOracleComp.runWith (realStep cfg κ C)`. -/
theorem exec_real_eq_runWith [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] (C : Finset (Fin 2))
    (Env : Environment 2 (ZKInput X W) (ZKOutput X)
      (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
      (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)))
    (κ : ℕ) (z : List Bool) :
    (exec (sigmaZKProtocol cfg) (dummyAdversary 2 _ _) C Env κ z).eval =
      (ProbOracleComp.runWith (realStep cfg κ C) (Env κ z)
        (((.idle, .idle), .idle) : RealState cfg κ)).map Prod.fst := by
  rw [exec_dummyAdversary, SSP.eval_run_eq_runWith]
  have hor : (fun q st => Machine.closeEval (((corruptRouter C (sigmaZKProtocol cfg κ C)).handle
      q).run st)) = realStep cfg κ C :=
    funext fun q => funext fun s => realOracle_eq_realStep cfg κ C q s
  rw [hor]
  exact PMF.pure_bind (((.idle, .idle), .idle) : RealState cfg κ)
    fun s => (ProbOracleComp.runWith (realStep cfg κ C) (Env κ z) s).map Prod.fst

/-- Ideal `(fzkMembership, sigmaZKSim)` execution equals
`ProbOracleComp.runWith (idealStep cfg simComp κ C)`. -/
theorem exec_ideal_eq_runWith [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] (simComp : ℕ → X → E → ProbComp (T × Z)) (C : Finset (Fin 2))
    (Env : Environment 2 (ZKInput X W) (ZKOutput X)
      (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
      (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)))
    (κ : ℕ) (z : List Bool) :
    (exec (fzkMembership cfg.rel).toProtocol (sigmaZKSim cfg simComp) C Env κ z).eval =
      (ProbOracleComp.runWith (idealStep cfg simComp κ C) (Env κ z)
        (({}, { corrupt0 := decide ((0 : Fin 2) ∈ C) }) : IdealState X T E Z)).map Prod.fst := by
  rw [exec, SSP.eval_run_eq_runWith]
  have hor : (fun q st => Machine.closeEval
      (((execMachine (fzkMembership cfg.rel).toProtocol
        (sigmaZKSim cfg simComp) κ C).handle q).run st)) =
      idealStep cfg simComp κ C :=
    funext fun q => funext fun s => idealOracle_eq_idealStep cfg simComp κ C q s
  rw [hor]
  exact PMF.pure_bind (({}, { corrupt0 := decide ((0 : Fin 2) ∈ C) }) : IdealState X T E Z)
    fun s => (ProbOracleComp.runWith (idealStep cfg simComp κ C) (Env κ z) s).map Prod.fst

end OracleSteps

end Cslib.Crypto.Protocols.UC.SigmaZKInternal

end
