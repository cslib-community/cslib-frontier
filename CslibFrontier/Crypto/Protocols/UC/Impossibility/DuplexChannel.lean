/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.DuplexChannel.Defs
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.Functionality.DuplexChannelConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Support

/-!
# Plain-Model Unauthenticated UC Duplex Channel MITM Impossibility

Proves original, non-vacuous man-in-the-middle (MITM) impossibility theorems and concrete
quantitative trade-offs against `fauthDuplex`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/DuplexChannel.lean`) for plain-model two-party
protocols over an unauthenticated network (`PlainDuplexProtocol`, defined in
`CslibFrontier/Crypto/Protocols/UC/Impossibility/DuplexChannel/Defs.lean`) without setup, PKI,
pre-shared keys, or authenticated channels.

Note: `fauthDuplex` provides authenticity and integrity (not confidentiality, as
`DuplexBackdoor.leak i` exposes the submitted word) in both directions `dir : Fin 2`.

## Model and scope

* `OracleComp.IsQueryBounded` and `PlainDuplexParty.IsBounded` count oracle calls and random
  samples with unbounded local computation (statistical `Realizes` / `RealizesWithin`, not
  strict-PPT computational UC).
* `PlainDuplexProtocol` models fixed-schedule unauthenticated two-party protocols without CRS,
  PKI, pre-shared keys, or authenticated channels.
* As in `UC.Impossibility.Commitment`, `Realizes` fixes `S kappa C` before the environment.
* Original library formalization adapting the textbook unauthenticated-network MITM obstruction
  to `fauthDuplex` (no external source theorem is claimed).

## Main results

* `eval_exec_honestDuplexEnv`: exact honest-relay execution law.
* `eval_exec_real_mitmForgeEnv`, `eval_exec_fauthDuplex_mitmForgeEnv_eq_pure_false`,
  `deliverProb_le_advantage_mitmForge`, `deliverProb_le_of_indistinguishableWithin_mitmForge`:
  forgery execution laws and quantitative bounds.
* `eval_exec_real_mitmTamperEnv`, `eval_exec_fauthDuplex_mitmTamperEnv_eq_pure_false`,
  `deliverProb_le_advantage_mitmTamper`, `deliverProb_le_of_indistinguishableWithin_mitmTamper`:
  substitution execution laws and quantitative bounds.
* `isQueryBounded_mitmForgeEnv`, `isExtQueryBounded_mitmForgeEnv`, `mitmForgeEnv_polyBounded`,
  `isQueryBounded_mitmTamperEnv`, `isExtQueryBounded_mitmTamperEnv`, `mitmTamperEnv_polyBounded`:
  pointwise, external-query, and polynomial call budgets.
* `not_emulatesDummyWithin_fauthDuplex_forge`, `not_realizesWithin_fauthDuplex_forge`,
  `not_realizes_fauthDuplex_forge`, `not_emulatesDummyWithin_fauthDuplex_tamper`,
  `not_realizesWithin_fauthDuplex_tamper`, `not_realizes_fauthDuplex_tamper`: concrete and
  asymptotic impossibility theorems (all in `Cslib.Crypto.Protocols.UC.DuplexChannel`).
-/

namespace Cslib.Crypto.Protocols.UC.DuplexChannel

open Polynomial
open scoped NNReal

private def duplexRouterState {Msg : Type} (P : PlainDuplexProtocol Msg) (κ : ℕ)
    (C : Finset (Fin 2)) (s : DuplexPairState P) :
    (corruptRouter C (P.toProtocol κ C)).State := s

private theorem init_corruptRouter_duplex {Msg : Type} (P : PlainDuplexProtocol Msg)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (corruptRouter C (P.toProtocol κ C)).init =
      (P.party 0).initState κ >>= fun s0 =>
        (P.party 1).initState κ >>= fun s1 =>
          pure (duplexRouterState P κ C (mkDuplexPair P s0 s1)) := rfl

private theorem closeEval_runFrom_queryParty_empty {Msg : Type} (P : PlainDuplexProtocol Msg)
    (κ : ℕ) (i : Fin 2) (x : AuthInput) (s : DuplexPairState P) :
    Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom (queryParty i x)
        (duplexRouterState P κ ∅ s)) =
      ((P.party i).stepInput κ x (s i)).eval.map
        (fun y => (y.1, duplexRouterState P κ ∅ (Function.update s i y.2))) := by
  have h : ((corruptRouter ∅ (P.toProtocol κ ∅)).handle (.inl (i, x))).run
      (duplexRouterState P κ ∅ s) =
    (fun y => (y.1, duplexRouterState P κ ∅ (Function.update s i y.2))) <$>
      ProbOracleComp.sample ((P.party i).stepInput κ x (s i)) := by
    rw [corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty i)]
    simp only [PlainDuplexProtocol.toProtocol, duplexRouterState, StateT.run,
      Finset.notMem_empty, ↓reduceIte, bind_pure_comp]
    rfl
  rw [queryParty, Machine.runFrom_query, h, Machine.closeEval_map, Machine.closeEval_sample]

private theorem closeEval_runFrom_recv_empty {Msg : Type} (P : PlainDuplexProtocol Msg) (κ : ℕ)
    (i : Fin 2) (s : DuplexPairState P) :
    Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
        (queryAdv (AdvQ := RoutedNetQ 2 AuthInput (DuplexNetQ Msg))
          (AdvR := RoutedNetR (List Bool) (DuplexNetR Msg)) (.inr (.recv i)))
        (duplexRouterState P κ ∅ s)) =
      PMF.pure (.inr (.msg (s i).popPending.1),
        duplexRouterState P κ ∅ (Function.update s i (s i).popPending.2)) := by
  have h : ((corruptRouter ∅ (P.toProtocol κ ∅)).handle (.inr (.inr (.recv i)))).run
      (duplexRouterState P κ ∅ s) =
    pure (.inr (.msg (s i).popPending.1),
      duplexRouterState P κ ∅ (Function.update s i (s i).popPending.2)) := by
    rw [corruptRouter_handle_inr_inr]
    simp only [PlainDuplexProtocol.toProtocol, duplexRouterState, StateT.run, Functor.map,
      StateT.map, Finset.notMem_empty, ↓reduceIte, pure_bind]
    rfl
  rw [queryAdv, Machine.runFrom_query, h, Machine.closeEval_pure]

private theorem closeEval_runFrom_deliver_empty {Msg : Type} (P : PlainDuplexProtocol Msg) (κ : ℕ)
    (i : Fin 2) (m : Msg) (s : DuplexPairState P) :
    Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
        (queryAdv (AdvQ := RoutedNetQ 2 AuthInput (DuplexNetQ Msg))
          (AdvR := RoutedNetR (List Bool) (DuplexNetR Msg)) (.inr (.deliver i m)))
        (duplexRouterState P κ ∅ s)) =
      ((P.party i).stepDeliver κ m (s i)).eval.map
        (fun si' => (.inr .ack, duplexRouterState P κ ∅ (Function.update s i si'))) := by
  have h : ((corruptRouter ∅ (P.toProtocol κ ∅)).handle (.inr (.inr (.deliver i m)))).run
      (duplexRouterState P κ ∅ s) =
    (fun si' => (.inr .ack, duplexRouterState P κ ∅ (Function.update s i si'))) <$>
      ProbOracleComp.sample ((P.party i).stepDeliver κ m (s i)) := by
    rw [corruptRouter_handle_inr_inr]
    dsimp only [PlainDuplexProtocol.toProtocol, duplexRouterState, StateT.run, Functor.map,
      StateT.map]
    simp only [Finset.notMem_empty, ↓reduceIte, bind_pure_comp, Functor.map_map]
    rfl
  rw [queryAdv, Machine.runFrom_query, h, Machine.closeEval_map, Machine.closeEval_sample]

/-! ### Honest-relay execution law -/

private theorem runFrom_honestRelayLoop_empty {Msg : Type} (P : PlainDuplexProtocol Msg) (κ : ℕ)
    (inp : Fin 2 → AuthInput) (sched : List DuplexRelayStep) (s : DuplexPairState P) :
    (Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom (honestRelayLoop inp sched)
        (duplexRouterState P κ ∅ s))).map Prod.snd =
      (honestDuplexLoop P κ inp sched s).eval.map (duplexRouterState P κ ∅) := by
  induction sched generalizing s with
  | nil =>
    simp only [honestRelayLoop, honestDuplexLoop, Machine.runFrom_pure, Machine.closeEval_pure,
      ProbComp.eval_pure, PMF.pure_map]
  | cons step rest ih =>
    cases step with
    | input i =>
      simp only [honestRelayLoop, honestDuplexLoop, honestDuplexStep, Machine.runFrom_bind,
        Machine.closeEval_bind, closeEval_runFrom_queryParty_empty, ProbComp.eval_bind,
        ProbComp.eval_map, PMF.bind_map, PMF.map_bind, bind_pure_comp, Function.comp_def, ih]
    | relay src =>
      simp only [honestRelayLoop, honestDuplexLoop, honestDuplexStep, Machine.runFrom_bind,
        Machine.closeEval_bind, closeEval_runFrom_recv_empty, PMF.pure_bind]
      cases hm : (s src).popPending.1 with
      | none =>
        simpa only [hm, pure_bind, ProbComp.eval_pure, PMF.pure_bind] using
          ih (Function.update s src (s src).popPending.2)
      | some m =>
        simp only [Machine.runFrom_bind, Machine.closeEval_bind, closeEval_runFrom_deliver_empty,
          ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, PMF.map_bind, bind_pure_comp,
          Function.comp_def, ih]

/-- With `C = empty` and `dummyAdversary`, `honestDuplexEnv` evaluates to `deliverGame`. -/
public theorem eval_exec_honestDuplexEnv {Msg : Type} (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (inp : ℕ → Fin 2 → AuthInput) (w : ℕ → List Bool) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary 2 _ _) ∅ (honestDuplexEnv dir inp w P.sched) κ z).eval =
      deliverGame P dir (inp κ) (w κ) κ := by
  have hstep (s : DuplexPairState P) :
      (Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
        (honestDuplexEnv dir inp w P.sched κ z) (duplexRouterState P κ ∅ s))).map Prod.fst =
      (honestDuplexLoop P κ (inp κ) P.sched s >>= fun sEnd =>
        (fun x => decide (x = some (w κ))) <$>
          Prod.fst <$> (P.party (1 - dir)).stepInput κ .recv (sEnd (1 - dir))).eval := by
    have hloop := congrArg (fun μ => μ.bind fun sEnd =>
        ((P.party (1 - dir)).stepInput κ .recv (sEnd (1 - dir))).eval.map
          (fun y => decide (y.1 = some (w κ))))
      (runFrom_honestRelayLoop_empty P κ (inp κ) P.sched s)
    simp only [PMF.bind_map, Function.comp_def] at hloop
    have hlhs :
        (Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
          (honestDuplexEnv dir inp w P.sched κ z) (duplexRouterState P κ ∅ s))).map Prod.fst =
        (Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
          (honestRelayLoop (inp κ) P.sched) (duplexRouterState P κ ∅ s))).bind fun x =>
          ((P.party (1 - dir)).stepInput κ .recv (x.2 (1 - dir))).eval.map
            (fun y => decide (y.1 = some (w κ))) := by
      simp only [honestDuplexEnv, Machine.runFrom_bind, Machine.runFrom_pure,
        Machine.closeEval_bind, Machine.closeEval_pure, PMF.map_bind, PMF.pure_map]
      refine congrArg (PMF.bind _) (funext fun x => ?_)
      have hq := closeEval_runFrom_queryParty_empty P κ (1 - dir) AuthInput.recv x.2
      change (Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
          (queryParty (1 - dir) AuthInput.recv) (duplexRouterState P κ ∅ x.2))).bind
          (fun a => PMF.pure (decide (a.1 = some (w κ)))) = _
      rw [hq, PMF.bind_map]
      rfl
    rw [hlhs, hloop]
    simp only [ProbComp.eval_bind, ProbComp.eval_map, PMF.map_comp, Function.comp_def]
    rfl
  uc_norm [exec_dummyAdversary, Machine.run, Machine.link, deliverGame, honestDuplexRun,
    init_corruptRouter_duplex]
  refine congrArg (PMF.bind _) (funext fun s0 => congrArg (PMF.bind _) (funext fun s1 => ?_))
  refine (hstep (mkDuplexPair P s0 s1)).trans ?_
  simp only [ProbComp.eval_bind, ProbComp.eval_map]
  exact congrArg (PMF.bind _) (funext fun _ => by
    simp only [PMF.map_comp, Function.comp_def]
    exact bind_pure_comp (m := PMF) _ _)

/-! ### Shared MITM real-world execution laws -/

private theorem peer_ne_self (dir : Fin 2) : (1 - dir : Fin 2) ≠ dir := by
  fin_cases dir <;> decide

private theorem peer_peer_eq (dir : Fin 2) : (1 - (1 - dir) : Fin 2) = dir :=
  sub_sub_cancel (1 : Fin 2) dir

private theorem eq_peer_of_ne (dir i : Fin 2) (h : i ≠ dir) : i = 1 - dir := by
  fin_cases dir <;> fin_cases i <;> simp_all

private def spliceDir {Msg : Type} (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (sReal : DuplexPairState P) (stS : PlainDuplexPartyState (P.party dir)) :
    DuplexPairState P :=
  Function.update sReal dir stS

private theorem spliceDir_self {Msg : Type} (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (sReal : DuplexPairState P) (stS : PlainDuplexPartyState (P.party dir)) :
    spliceDir P dir sReal stS dir = stS := by
  simp only [spliceDir, Function.update_self]

private theorem spliceDir_peer {Msg : Type} (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (sReal : DuplexPairState P) (stS : PlainDuplexPartyState (P.party dir)) :
    spliceDir P dir sReal stS (1 - dir) = sReal (1 - dir) := by
  simp only [spliceDir, Function.update_of_ne (peer_ne_self dir)]

private theorem spliceDir_update_peer {Msg : Type} (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (sReal : DuplexPairState P) (stS : PlainDuplexPartyState (P.party dir))
    (stP' : PlainDuplexPartyState (P.party (1 - dir))) :
    spliceDir P dir (Function.update sReal (1 - dir) stP') stS =
      Function.update (spliceDir P dir sReal stS) (1 - dir) stP' := by
  funext j
  fin_cases dir <;> fin_cases j <;> simp_all [spliceDir]

private theorem spliceDir_update_dir {Msg : Type} (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (sReal : DuplexPairState P) (stS stS' : PlainDuplexPartyState (P.party dir)) :
    spliceDir P dir sReal stS' = Function.update (spliceDir P dir sReal stS) dir stS' := by
  simp only [spliceDir, Function.update_idem]

private theorem closeEval_runFrom_sample {Msg α : Type} (P : PlainDuplexProtocol Msg) (κ : ℕ)
    (p : ProbComp α) (s : DuplexPairState P) :
    Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom (ProbOracleComp.sample p)
        (duplexRouterState P κ ∅ s)) =
      p.eval.map (fun a => (a, duplexRouterState P κ ∅ s)) := by
  rw [Machine.runFrom_sample, Machine.closeEval_map, Machine.closeEval_sample]

private theorem eval_mitmRelay_bind_eq {Msg : Type} (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (κ : ℕ) (inp : Fin 2 → AuthInput) (rest : List DuplexRelayStep)
    (sReal : DuplexPairState P) (stS : PlainDuplexPartyState (P.party dir))
    (sHon : DuplexPairState P) (hEq : spliceDir P dir sReal stS = sHon)
    (ih : ∀ (sReal : DuplexPairState P) (stS : PlainDuplexPartyState (P.party dir)),
      (Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
          (mitmRelayLoop P dir κ inp rest stS >>= fun _ => queryParty (1 - dir) .recv)
          (duplexRouterState P κ ∅ sReal))).map Prod.fst =
        (honestDuplexLoop P κ inp rest (spliceDir P dir sReal stS) >>= fun sEnd =>
          Prod.fst <$> (P.party (1 - dir)).stepInput κ .recv (sEnd (1 - dir))).eval) :
    (Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
        (mitmRelayLoop P dir κ inp rest stS) (duplexRouterState P κ ∅ sReal))).bind
      (fun a => (Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
        (queryParty (1 - dir) .recv) a.2)).map Prod.fst) =
      (honestDuplexLoop P κ inp rest sHon).eval.bind fun sEnd =>
        (Prod.fst <$> (P.party (1 - dir)).stepInput κ .recv (sEnd (1 - dir))).eval := by
  have h := ih sReal stS
  simp only [Machine.runFrom_bind, Machine.closeEval_bind, PMF.map_bind, ProbComp.eval_bind] at h
  rwa [hEq] at h

private theorem eval_runFrom_mitmRelayLoop_empty {Msg : Type} (P : PlainDuplexProtocol Msg)
    (dir : Fin 2) (κ : ℕ) (inp : Fin 2 → AuthInput) (sched : List DuplexRelayStep)
    (sReal : DuplexPairState P) (stS : PlainDuplexPartyState (P.party dir)) :
    (Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
        (mitmRelayLoop P dir κ inp sched stS >>= fun _ => queryParty (1 - dir) .recv)
        (duplexRouterState P κ ∅ sReal))).map Prod.fst =
      (honestDuplexLoop P κ inp sched (spliceDir P dir sReal stS) >>= fun sEnd =>
        Prod.fst <$> (P.party (1 - dir)).stepInput κ .recv (sEnd (1 - dir))).eval := by
  induction sched generalizing sReal stS with
  | nil =>
    simp only [mitmRelayLoop, honestDuplexLoop, pure_bind, closeEval_runFrom_queryParty_empty,
      PMF.map_comp, spliceDir_peer, ProbComp.eval_map]
    rfl
  | cons step rest ih =>
    cases step with
    | input i =>
      by_cases hi : i = dir
      · subst hi
        simp only [mitmRelayLoop, honestDuplexLoop, honestDuplexStep, ↓reduceIte, bind_assoc,
          Machine.runFrom_bind, Machine.closeEval_bind, closeEval_runFrom_sample,
          ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map, PMF.map_bind, PMF.pure_bind,
          spliceDir_self, Function.comp_def]
        exact congrArg (PMF.bind _) (funext fun y =>
          eval_mitmRelay_bind_eq P i κ inp rest sReal y.2 _
            (spliceDir_update_dir P i sReal stS y.2) ih)
      · have hip := eq_peer_of_ne dir i hi; subst hip
        simp only [mitmRelayLoop, honestDuplexLoop, honestDuplexStep, hi, ↓reduceIte, bind_assoc,
          Machine.runFrom_bind, Machine.closeEval_bind, closeEval_runFrom_queryParty_empty,
          ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map, PMF.map_bind, PMF.pure_bind,
          spliceDir_peer, Function.comp_def]
        exact congrArg (PMF.bind _) (funext fun y =>
          eval_mitmRelay_bind_eq P dir κ inp rest (Function.update sReal (1 - dir) y.2) stS _
            (spliceDir_update_peer P dir sReal stS y.2) ih)
    | relay src =>
      by_cases hs : src = dir
      · subst hs
        simp only [mitmRelayLoop, honestDuplexLoop, honestDuplexStep, ↓reduceIte, spliceDir_self]
        cases hm : stS.popPending.1 with
        | none =>
          have h := ih sReal stS.popPending.2
          simp only [pure_bind]
          rwa [← spliceDir_update_dir P src sReal stS stS.popPending.2]
        | some m =>
          simp only [bind_assoc, Machine.runFrom_bind, Machine.closeEval_bind,
            closeEval_runFrom_deliver_empty, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map,
            PMF.map_bind, PMF.pure_bind, Function.comp_def]
          rw [← spliceDir_update_dir P src sReal stS stS.popPending.2, spliceDir_peer]
          exact congrArg (PMF.bind _) (funext fun stP' =>
            eval_mitmRelay_bind_eq P src κ inp rest (Function.update sReal (1 - src) stP')
              stS.popPending.2 _ (spliceDir_update_peer P src sReal stS.popPending.2 stP') ih)
      · have hsp := eq_peer_of_ne dir src hs; subst hsp
        simp only [mitmRelayLoop, honestDuplexLoop, honestDuplexStep, hs, ↓reduceIte, bind_assoc,
          Machine.runFrom_bind, Machine.closeEval_bind, closeEval_runFrom_recv_empty, PMF.pure_bind,
          spliceDir_peer]
        cases hm : (sReal (1 - dir)).popPending.1 with
        | none =>
          simp only [pure_bind, PMF.map_bind, ProbComp.eval_bind]
          exact eval_mitmRelay_bind_eq P dir κ inp rest
            (Function.update sReal (1 - dir) (sReal (1 - dir)).popPending.2) stS _
            (spliceDir_update_peer P dir sReal stS _) ih
        | some m =>
          simp only [bind_assoc, Machine.runFrom_bind, Machine.closeEval_bind,
            closeEval_runFrom_sample, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map,
            PMF.map_bind, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
          rw [← spliceDir_update_peer P dir sReal stS (sReal (1 - dir)).popPending.2]
          rcases (show dir = 0 ∨ dir = 1 by fin_cases dir <;> simp) with rfl | rfl <;>
            exact congrArg (PMF.bind _) (funext fun stS' =>
              eval_mitmRelay_bind_eq P _ κ inp rest _ stS' _
                (spliceDir_update_dir P _ _ stS stS') ih)

private theorem eval_mitmBody_real_eq {Msg : Type} (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (κ : ℕ) (inp : Fin 2 → AuthInput) (w : List Bool) (sReal : DuplexPairState P) :
    (Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
        (mitmBody P dir κ inp w) (duplexRouterState P κ ∅ sReal))).map Prod.fst =
      ((P.party dir).initState κ >>= fun stS =>
        honestDuplexLoop P κ inp P.sched (spliceDir P dir sReal stS) >>= fun sEnd =>
        (fun out => decide (out = some w)) <$>
          Prod.fst <$> (P.party (1 - dir)).stepInput κ .recv (sEnd (1 - dir))).eval := by
  simp only [mitmBody, Machine.runFrom_bind, Machine.closeEval_bind, closeEval_runFrom_sample,
    ProbComp.eval_bind, PMF.bind_map, PMF.map_bind, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun stS => ?_)
  have h := congrArg (PMF.map (fun x => decide (x = some w)))
    (eval_runFrom_mitmRelayLoop_empty P dir κ inp P.sched sReal stS)
  simp only [Machine.runFrom_bind, Machine.runFrom_pure, Machine.closeEval_bind,
    Machine.closeEval_pure, PMF.map_bind, PMF.map_comp, PMF.pure_map, Function.comp_def,
    ProbComp.eval_bind, ProbComp.eval_map] at h ⊢
  exact h

private theorem spliceDir_mkPair_comm {Msg : Type} (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (f : DuplexPairState P → ProbComp Bool) (κ : ℕ) :
    ((P.party 0).initState κ >>= fun s0 =>
      (P.party 1).initState κ >>= fun s1 =>
      (P.party dir).initState κ >>= fun stS =>
      f (spliceDir P dir (mkDuplexPair P s0 s1) stS)).eval =
    ((P.party 0).initState κ >>= fun s0 =>
      (P.party 1).initState κ >>= fun s1 =>
      f (mkDuplexPair P s0 s1)).eval := by
  match dir with
  | 0 =>
    have hEq (s0 stS : PlainDuplexPartyState (P.party 0))
        (s1 : PlainDuplexPartyState (P.party 1)) :
        spliceDir P 0 (mkDuplexPair P s0 s1) stS = mkDuplexPair P stS s1 := by
      funext j
      fin_cases j <;> rfl
    simp only [hEq, ProbComp.eval_bind]
    rw [PMF.bind_comm]
    refine (congrArg (PMF.bind _) (funext fun _ => PMF.bind_const _ _)).trans ?_
    exact PMF.bind_comm _ _ _
  | 1 =>
    have hEq (s0 : PlainDuplexPartyState (P.party 0))
        (s1 stS : PlainDuplexPartyState (P.party 1)) :
        spliceDir P 1 (mkDuplexPair P s0 s1) stS = mkDuplexPair P s0 stS := by
      funext j
      fin_cases j <;> rfl
    simp only [hEq, ProbComp.eval_bind]
    exact congrArg (PMF.bind _) (funext fun _ => PMF.bind_const _ _)

/-- **Real-World Forgery Identity:** running `mitmForgeEnv` with `dummyAdversary` at `C = empty`
has the exact output distribution `deliverGame P dir (inp kappa) (w kappa) kappa`. -/
public theorem eval_exec_real_mitmForgeEnv {Msg : Type} (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (inp : ℕ → Fin 2 → AuthInput) (w : ℕ → List Bool) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary 2 _ _) ∅ (mitmForgeEnv P dir inp w) κ z).eval =
      deliverGame P dir (inp κ) (w κ) κ := by
  uc_norm [exec_dummyAdversary, Machine.run, Machine.link, mitmForgeEnv,
    init_corruptRouter_duplex]
  have h := fun s0 s1 => eval_mitmBody_real_eq P dir κ (inp κ) (w κ) (mkDuplexPair P s0 s1)
  refine (congrArg (PMF.bind _) (funext fun s0 =>
    congrArg (PMF.bind _) (funext fun s1 => h s0 s1))).trans ?_
  have hsw := spliceDir_mkPair_comm P dir (fun s =>
    honestDuplexLoop P κ (inp κ) P.sched s >>= fun sEnd =>
      (fun out => decide (out = some (w κ))) <$>
        Prod.fst <$> (P.party (1 - dir)).stepInput κ .recv (sEnd (1 - dir))) κ
  simp only [deliverGame, honestDuplexRun, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, PMF.map_bind, PMF.map_comp, PMF.pure_map, Function.comp_def] at hsw ⊢
  exact hsw

/-- **Real-World Substitution Identity:** running `mitmTamperEnv` with `dummyAdversary` at
`C = empty` has the exact output distribution `deliverGame P dir (inp kappa) (w1 kappa) kappa`. -/
public theorem eval_exec_real_mitmTamperEnv {Msg : Type} (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (w₀ : ℕ → List Bool) (inp : ℕ → Fin 2 → AuthInput) (w₁ : ℕ → List Bool)
    (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary 2 _ _) ∅ (mitmTamperEnv P dir w₀ inp w₁) κ z).eval =
      deliverGame P dir (inp κ) (w₁ κ) κ := by
  have hstep (s0 : PlainDuplexPartyState (P.party 0)) (s1 : PlainDuplexPartyState (P.party 1))
      (y : Option (List Bool) × PlainDuplexPartyState (P.party dir)) :
      (Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
          (mitmBody P dir κ (inp κ) (w₁ κ))
          (duplexRouterState P κ ∅ (Function.update (mkDuplexPair P s0 s1) dir y.2)))).map
          Prod.fst =
        ((P.party dir).initState κ >>= fun stS =>
          honestDuplexLoop P κ (inp κ) P.sched (spliceDir P dir (mkDuplexPair P s0 s1) stS) >>=
          fun sEnd => (fun out => decide (out = some (w₁ κ))) <$>
            Prod.fst <$> (P.party (1 - dir)).stepInput κ .recv (sEnd (1 - dir))).eval := by
    simpa only [spliceDir, Function.update_idem] using
      eval_mitmBody_real_eq P dir κ (inp κ) (w₁ κ)
        (Function.update (mkDuplexPair P s0 s1) dir y.2)
  rw [exec_dummyAdversary]
  change Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).link
    (mitmTamperEnv P dir w₀ inp w₁ κ z)) = deliverGame P dir (inp κ) (w₁ κ) κ
  simp only [Machine.link, init_corruptRouter_duplex, mitmTamperEnv, Machine.runFrom_bind,
    Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_map,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
    closeEval_runFrom_queryParty_empty, PMF.bind_map, PMF.map_bind]
  have hmid (s0 : PlainDuplexPartyState (P.party 0)) (s1 : PlainDuplexPartyState (P.party 1)) :
      (((P.party dir).stepInput κ (AuthInput.send (w₀ κ)) (mkDuplexPair P s0 s1 dir)).eval.bind
        fun y => (Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
          (mitmBody P dir κ (inp κ) (w₁ κ))
          (duplexRouterState P κ ∅ (Function.update (mkDuplexPair P s0 s1) dir y.2)))).map
          Prod.fst) =
      ((P.party dir).initState κ >>= fun stS =>
        honestDuplexLoop P κ (inp κ) P.sched (spliceDir P dir (mkDuplexPair P s0 s1) stS) >>=
        fun sEnd => (fun out => decide (out = some (w₁ κ))) <$>
          Prod.fst <$> (P.party (1 - dir)).stepInput κ .recv (sEnd (1 - dir))).eval :=
    (congrArg (PMF.bind _) (funext fun y => hstep s0 s1 y)).trans (PMF.bind_const _ _)
  have hsw := spliceDir_mkPair_comm P dir (fun s =>
    honestDuplexLoop P κ (inp κ) P.sched s >>= fun sEnd =>
      (fun out => decide (out = some (w₁ κ))) <$>
        Prod.fst <$> (P.party (1 - dir)).stepInput κ .recv (sEnd (1 - dir))) κ
  refine (congrArg (PMF.bind _) (funext fun s0 =>
    congrArg (PMF.bind _) (funext fun s1 => hmid s0 s1))).trans ?_
  simp only [deliverGame, honestDuplexRun, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, PMF.map_bind, PMF.map_comp, PMF.pure_map, Function.comp_def] at hsw ⊢
  exact hsw

/-! ### Ideal-world impossibility laws against `fauthDuplex` -/

private theorem noSend_sample {Msg α : Type} (dir : Fin 2) (p : ProbComp α) :
    DuplexProgNoSend (AdvQ := RoutedNetQ 2 AuthInput (DuplexNetQ Msg))
      (AdvR := RoutedNetR (List Bool) (DuplexNetR Msg)) dir (ProbOracleComp.sample p) := by
  induction p using OracleComp.induction with
  | pure _ => exact OracleComp.QueriesSatisfy.pure _
  | query_bind _ _ ih =>
    change OracleComp.QueriesSatisfy _ (PFunctor.FreeM.bind (OracleComp.query _) _)
    exact (OracleComp.QueriesSatisfy.query (by trivial)).bind ih

private theorem noSend_mitmRelayLoop {Msg : Type} (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (κ : ℕ) (inp : Fin 2 → AuthInput) (sched : List DuplexRelayStep)
    (stS : PlainDuplexPartyState (P.party dir)) :
    DuplexProgNoSend dir (mitmRelayLoop P dir κ inp sched stS) := by
  induction sched generalizing stS with
  | nil => exact OracleComp.QueriesSatisfy.pure _
  | cons step rest ih =>
    cases step with
    | input i =>
      dsimp only [mitmRelayLoop]
      split_ifs
      · exact (noSend_sample dir _).bind fun _ => ih _
      · exact (OracleComp.QueriesSatisfy.query (q := .inr (.inl (1 - dir, inp (1 - dir))))
          (by cases inp (1 - dir) with | send _ => exact peer_ne_self dir | recv => trivial)).bind
          fun _ => ih stS
    | relay src =>
      dsimp only [mitmRelayLoop]
      split_ifs
      · cases stS.popPending.1 with
        | none => exact ih _
        | some m => exact (OracleComp.QueriesSatisfy.query
            (q := .inr (.inr (.inr (.deliver (1 - dir) m)))) trivial).bind fun _ => ih _
      · refine (OracleComp.QueriesSatisfy.query
            (q := Sum.inr (Sum.inr (Sum.inr (DuplexNetQ.recv (1 - dir))))) trivial).bind
            fun r => ?_
        rcases r with _ | ((_ | _) | _) <;> try exact ih stS
        exact (noSend_sample dir _).bind fun _ => ih _

private theorem fauthDuplex_mitmBody_eq_pure_false {Msg : Type} (dom : ℕ → List Bool → Bool)
    (P : PlainDuplexProtocol Msg) (dir : Fin 2) (inp : Fin 2 → AuthInput) (w : List Bool)
    (S : ExecAdversary 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool))
      (RoutedNetQ 2 AuthInput (DuplexNetQ Msg))
      (RoutedNetR (List Bool) (DuplexNetR Msg)))
    (κ : ℕ) (w? : Option (List Bool)) (hne : w? ≠ some w)
    (μ : PMF (execMachine (fauthDuplex dom).toProtocol S κ ∅).State)
    (hμ : ∀ s ∈ μ.support, (s.2.get dir).msg = w?) :
    (μ.bind fun s =>
      (Machine.closeEval ((execMachine (fauthDuplex dom).toProtocol S κ ∅).runFrom
        (mitmBody P dir κ inp w) s)).map Prod.fst) = PMF.pure false := by
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s hs =>
    Probability.PMF.map_eq_pure_iff.mpr ?_
  rintro ⟨b, sEnd⟩ hb
  rw [mitmBody, Machine.runFrom_bind, Machine.closeEval_bind, PMF.mem_support_bind_iff] at hb
  obtain ⟨⟨stS, s1⟩, h1, hb⟩ := hb
  rw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.mem_support_bind_iff] at hb
  obtain ⟨⟨_, s2⟩, h2, hb⟩ := hb
  rw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.mem_support_bind_iff] at hb
  obtain ⟨⟨out, s3⟩, h3, hb⟩ := hb
  rw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hb
  have hb_eq : b = decide (out = some w) := congrArg Prod.fst hb
  have hslot1 : (s1.2.get dir).msg = w? :=
    execMachine_fauthDuplex_mem_support_slot_msg S κ w? _ s (hμ s hs)
      (fun _ => ⟨Finset.notMem_empty dir, noSend_sample dir _⟩) stS s1.1 s1.2 h1
  have hslot2 : (s2.2.get dir).msg = w? :=
    execMachine_fauthDuplex_mem_support_slot_msg S κ w? _ s1 hslot1
      (fun _ => ⟨Finset.notMem_empty dir, noSend_mitmRelayLoop P dir κ inp P.sched stS⟩)
      () s2.1 s2.2 h2
  obtain ⟨hout, _⟩ := mem_support_execMachine_ideal_queryParty_of_pure
    (Finset.notMem_empty (1 - dir)) rfl h3
  have hout_eq : out = (s2.2.get dir).read := by
    simpa only [DuplexState.input, peer_peer_eq] using hout
  rw [hb_eq, hout_eq, AuthSlot.read, hslot2]
  cases (s2.2.get dir).released <;> simp [hne]

/-- **Ideal-World Forgery Law:** against `fauthDuplex dom`, `mitmForgeEnv` unconditionally
evaluates to `PMF.pure false` for every domain `dom`, simulator `S`, `kappa`, and `z`. -/
public theorem eval_exec_fauthDuplex_mitmForgeEnv_eq_pure_false {Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (inp : ℕ → Fin 2 → AuthInput) (w : ℕ → List Bool)
    (S : ExecAdversary 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool))
      (RoutedNetQ 2 AuthInput (DuplexNetQ Msg))
      (RoutedNetR (List Bool) (DuplexNetR Msg)))
    (κ : ℕ) (z : List Bool) :
    (exec (fauthDuplex dom).toProtocol S ∅ (mitmForgeEnv P dir inp w) κ z).eval =
      PMF.pure false := by
  change Machine.closeEval ((execMachine (fauthDuplex dom).toProtocol S κ ∅).link
    (mitmBody P dir κ (inp κ) (w κ))) = PMF.pure false
  simp only [Machine.link, Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_map]
  exact fauthDuplex_mitmBody_eq_pure_false dom P dir (inp κ) (w κ) S κ none
    (by simp) _ fun s0 hs0 => by
      have hinit : s0.2 = { secParam := κ } := mem_support_execMachine_ideal_init_of_pure rfl hs0
      rw [hinit]
      fin_cases dir <;> rfl

/-- **Ideal-World Substitution Law:** against `fauthDuplex dom`, when `dom kappa (w0 kappa) = true`
and `w1 kappa != w0 kappa`, `mitmTamperEnv` unconditionally evaluates to `PMF.pure false` for
every simulator `S` and auxiliary input `z`. -/
public theorem eval_exec_fauthDuplex_mitmTamperEnv_eq_pure_false {Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (w₀ : ℕ → List Bool) (inp : ℕ → Fin 2 → AuthInput) (w₁ : ℕ → List Bool)
    (S : ExecAdversary 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool))
      (RoutedNetQ 2 AuthInput (DuplexNetQ Msg))
      (RoutedNetR (List Bool) (DuplexNetR Msg)))
    (κ : ℕ) (z : List Bool) (hdom : dom κ (w₀ κ) = true) (hne : w₁ κ ≠ w₀ κ) :
    (exec (fauthDuplex dom).toProtocol S ∅ (mitmTamperEnv P dir w₀ inp w₁) κ z).eval =
      PMF.pure false := by
  change Machine.closeEval ((execMachine (fauthDuplex dom).toProtocol S κ ∅).link
    (mitmTamperEnv P dir w₀ inp w₁ κ z)) = PMF.pure false
  simp only [mitmTamperEnv, Machine.link, Machine.runFrom_bind, Machine.closeEval_bind,
    Machine.closeEval_sample, Machine.closeEval_map]
  let μ := (execMachine (fauthDuplex dom).toProtocol S κ ∅).init.eval.bind fun s0 =>
    (Machine.closeEval ((execMachine (fauthDuplex dom).toProtocol S κ ∅).runFrom
      (queryParty dir (.send (w₀ κ))) s0)).map Prod.snd
  have heq :
      ((execMachine (fauthDuplex dom).toProtocol S κ ∅).init.eval.bind fun s0 =>
        ((Machine.closeEval ((execMachine (fauthDuplex dom).toProtocol S κ ∅).runFrom
          (queryParty dir (.send (w₀ κ))) s0)).bind fun x =>
          Machine.closeEval ((execMachine (fauthDuplex dom).toProtocol S κ ∅).runFrom
            (mitmBody P dir κ (inp κ) (w₁ κ)) x.2)).map Prod.fst) =
      μ.bind fun s1 =>
        (Machine.closeEval ((execMachine (fauthDuplex dom).toProtocol S κ ∅).runFrom
          (mitmBody P dir κ (inp κ) (w₁ κ)) s1)).map Prod.fst := by
    simp only [μ, PMF.bind_bind, PMF.bind_map, PMF.map_bind, Function.comp_def]
  refine Eq.trans (by
      simpa only [Machine.closeEval_bind, PMF.map_bind, Function.comp_def] using heq)
    (fauthDuplex_mitmBody_eq_pure_false dom P dir (inp κ) (w₁ κ) S κ (some (w₀ κ))
      (fun h => hne (Option.some.inj h).symm) μ fun s1 hs1 => ?_)
  rw [PMF.mem_support_bind_iff] at hs1
  obtain ⟨s0, hs0, hs1⟩ := hs1
  rw [PMF.mem_support_map_iff] at hs1
  obtain ⟨⟨_, st'⟩, hx, rfl⟩ := hs1
  obtain ⟨_, _, hst'⟩ := mem_support_execMachine_ideal_queryParty_of_pure
    (Finset.notMem_empty dir) rfl hx
  have hinit : s0.2 = { secParam := κ } := mem_support_execMachine_ideal_init_of_pure rfl hs0
  have hem : ({ secParam := κ } : DuplexState).get dir = {} := by fin_cases dir <;> rfl
  simp [hst', AuthSlot.submit, hinit, hem, hdom]

/-! ### Quantitative trade-offs -/

private theorem succProb_le_adv_of_pure_false {g₀ g₁ : Game} (h : g₁ = PMF.pure false) :
    Game.succProbability g₀ ≤ Game.advantage g₀ g₁ := by
  have hb := Game.succProbability_le_add_of_advantage_le (g₀ := g₀) (g₁ := g₁) le_rfl
  have h0 : Game.succProbability g₁ = 0 := by rw [h, Game.succProbability_pure_false]
  rw [h0, zero_add] at hb
  exact hb

/-- **Forged-Delivery Quantitative Trade-Off:** `deliverProb` is bounded directly by the
dummy-adversary distinguishing advantage on `mitmForgeEnv`. -/
public theorem deliverProb_le_advantage_mitmForge {Msg : Type} (dom : ℕ → List Bool → Bool)
    (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (inp : ℕ → Fin 2 → AuthInput) (w : ℕ → List Bool)
    (S : ExecAdversary 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool))
      (RoutedNetQ 2 AuthInput (DuplexNetQ Msg))
      (RoutedNetR (List Bool) (DuplexNetR Msg)))
    (κ : ℕ) (z : List Bool) :
    deliverProb P dir (inp κ) (w κ) κ ≤
      advantage P.toProtocol (fauthDuplex dom).toProtocol (dummyAdversary 2 _ _) S ∅
        (mitmForgeEnv P dir inp w) κ z := by
  simp only [deliverProb, ← eval_exec_real_mitmForgeEnv P dir inp w κ z, advantage]
  exact succProb_le_adv_of_pure_false
    (eval_exec_fauthDuplex_mitmForgeEnv_eq_pure_false dom P dir inp w S κ z)

/-- Concrete `Game.IndistinguishableWithin` bound from `mitmForgeEnv`. -/
public theorem deliverProb_le_of_indistinguishableWithin_mitmForge {Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (inp : ℕ → Fin 2 → AuthInput) (w : ℕ → List Bool)
    (S : ExecAdversary 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool))
      (RoutedNetQ 2 AuthInput (DuplexNetQ Msg))
      (RoutedNetR (List Bool) (DuplexNetR Msg)))
    {κ q : ℕ} (z : List Bool) {ε : ℕ → ℕ → ℝ≥0}
    (hq : OracleComp.IsQueryBounded (mitmForgeEnv P dir inp w κ z) q)
    (hInd : Game.IndistinguishableWithin
      (fun (Z : DuplexEnv Msg) κ' =>
        (exec P.toProtocol (dummyAdversary 2 _ _) ∅ Z κ' z).eval)
      (fun Z κ' => (exec (fauthDuplex dom).toProtocol S ∅ Z κ' z).eval)
      (fun κ' q' Z => OracleComp.IsQueryBounded (Z κ' z) q') ε) :
    deliverProb P dir (inp κ) (w κ) κ ≤ ε κ q :=
  (deliverProb_le_advantage_mitmForge dom P dir inp w S κ z).trans (hInd κ q _ hq)

/-- **Substitution Quantitative Trade-Off:** when `dom kappa (w0 kappa) = true` and
`w1 kappa != w0 kappa`, `deliverProb` on `w1 kappa` is bounded by the dummy-adversary
distinguishing advantage on `mitmTamperEnv`. -/
public theorem deliverProb_le_advantage_mitmTamper {Msg : Type} (dom : ℕ → List Bool → Bool)
    (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (w₀ : ℕ → List Bool) (inp : ℕ → Fin 2 → AuthInput) (w₁ : ℕ → List Bool)
    (S : ExecAdversary 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool))
      (RoutedNetQ 2 AuthInput (DuplexNetQ Msg))
      (RoutedNetR (List Bool) (DuplexNetR Msg)))
    (κ : ℕ) (z : List Bool) (hdom : dom κ (w₀ κ) = true) (hne : w₁ κ ≠ w₀ κ) :
    deliverProb P dir (inp κ) (w₁ κ) κ ≤
      advantage P.toProtocol (fauthDuplex dom).toProtocol (dummyAdversary 2 _ _) S ∅
        (mitmTamperEnv P dir w₀ inp w₁) κ z := by
  simp only [deliverProb, ← eval_exec_real_mitmTamperEnv P dir w₀ inp w₁ κ z, advantage]
  exact succProb_le_adv_of_pure_false
    (eval_exec_fauthDuplex_mitmTamperEnv_eq_pure_false dom P dir w₀ inp w₁ S κ z hdom hne)

/-- Concrete `Game.IndistinguishableWithin` bound from `mitmTamperEnv`. -/
public theorem deliverProb_le_of_indistinguishableWithin_mitmTamper {Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (w₀ : ℕ → List Bool) (inp : ℕ → Fin 2 → AuthInput) (w₁ : ℕ → List Bool)
    (S : ExecAdversary 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool))
      (RoutedNetQ 2 AuthInput (DuplexNetQ Msg))
      (RoutedNetR (List Bool) (DuplexNetR Msg)))
    {κ q : ℕ} (z : List Bool) {ε : ℕ → ℕ → ℝ≥0}
    (hdom : dom κ (w₀ κ) = true) (hne : w₁ κ ≠ w₀ κ)
    (hq : OracleComp.IsQueryBounded (mitmTamperEnv P dir w₀ inp w₁ κ z) q)
    (hInd : Game.IndistinguishableWithin
      (fun (Z : DuplexEnv Msg) κ' =>
        (exec P.toProtocol (dummyAdversary 2 _ _) ∅ Z κ' z).eval)
      (fun Z κ' => (exec (fauthDuplex dom).toProtocol S ∅ Z κ' z).eval)
      (fun κ' q' Z => OracleComp.IsQueryBounded (Z κ' z) q') ε) :
    deliverProb P dir (inp κ) (w₁ κ) κ ≤ ε κ q :=
  (deliverProb_le_advantage_mitmTamper dom P dir w₀ inp w₁ S κ z hdom hne).trans (hInd κ q _ hq)

/-! ### Query budgets -/

private theorem isQueryBounded_mitmRelayLoop {Msg : Type} {P : PlainDuplexProtocol Msg}
    {dir : Fin 2} {κ t : ℕ} (hP : P.IsBounded κ t) (inp : Fin 2 → AuthInput)
    (sched : List DuplexRelayStep) (stS : PlainDuplexPartyState (P.party dir)) :
    OracleComp.IsQueryBounded (mitmRelayLoop P dir κ inp sched stS)
      (sched.length * (t + 1)) := by
  induction sched generalizing stS with
  | nil =>
    simp only [mitmRelayLoop, List.length_nil, Nat.zero_mul]
    exact OracleComp.IsCostBounded.pure _ 0
  | cons step rest ih =>
    have hmul : (step :: rest).length * (t + 1) = (t + 1) + rest.length * (t + 1) := by
      simp [List.length_cons, Nat.succ_mul, Nat.add_comm]
    rw [hmul]
    cases step with
    | input i =>
      dsimp only [mitmRelayLoop]
      split_ifs
      · exact ((Machine.isQueryBounded_sample (isQueryBounded_stepInput (hP.party dir) _ _)).mono
          (Nat.le_succ t)).bind fun y => ih y.2
      · exact ((OracleComp.IsCostBounded.query _).mono (by omega)).bind fun _ => ih stS
    | relay src =>
      dsimp only [mitmRelayLoop]
      split_ifs
      · cases stS.popPending.1 with
        | none => exact (ih _).mono (Nat.le_add_left _ _)
        | some _ => exact ((OracleComp.IsCostBounded.query _).mono (by omega)).bind fun _ => ih _
      · rw [show (t + 1) + rest.length * (t + 1) = 1 + (t + rest.length * (t + 1)) by omega]
        refine OracleComp.IsCostBounded.bind (n := 1) (m := t + rest.length * (t + 1))
          (OracleComp.IsCostBounded.query _) fun r => ?_
        rcases r with _ | ((_ | m) | _) <;> try exact (ih stS).mono (Nat.le_add_left _ _)
        exact (Machine.isQueryBounded_sample
          (isQueryBounded_stepDeliver (hP.party dir) m stS)).bind fun stS' => ih stS'

private theorem isExtQueryBounded_mitmRelayLoop {Msg : Type} (P : PlainDuplexProtocol Msg)
    (dir : Fin 2) (κ : ℕ) (inp : Fin 2 → AuthInput) (sched : List DuplexRelayStep)
    (stS : PlainDuplexPartyState (P.party dir)) :
    ProbOracleComp.IsQueryBounded (mitmRelayLoop P dir κ inp sched stS) sched.length := by
  induction sched generalizing stS with
  | nil =>
    simp only [mitmRelayLoop, List.length_nil]
    exact OracleComp.IsCostBounded.pure _ 0
  | cons step rest ih =>
    have hlen : (step :: rest).length = 1 + rest.length := by simp [List.length_cons, Nat.add_comm]
    rw [hlen]
    cases step with
    | input i =>
      dsimp only [mitmRelayLoop]
      split_ifs
      · have h := (ProbOracleComp.IsQueryBounded.sample
            ((P.party dir).stepInput κ (inp dir) stS)).bind fun y => ih y.2
        simpa only [Nat.zero_add] using h.mono (Nat.le_add_left _ 1)
      · exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ => ih stS
    | relay src =>
      dsimp only [mitmRelayLoop]
      split_ifs
      · cases stS.popPending.1 with
        | none => exact (ih _).mono (Nat.le_add_left _ _)
        | some _ => exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ => ih _
      · refine (ProbOracleComp.IsQueryBounded.query _).bind fun r => ?_
        rcases r with _ | ((_ | m) | _) <;> try exact ih stS
        have h := (ProbOracleComp.IsQueryBounded.sample
            ((P.party dir).stepDeliver κ m stS)).bind fun stS' => ih stS'
        simpa only [Nat.zero_add] using h

private theorem isQueryBounded_mitmBody {Msg : Type} {P : PlainDuplexProtocol Msg} {dir : Fin 2}
    {κ t : ℕ} (hP : P.IsBounded κ t) (inp : Fin 2 → AuthInput) (w : List Bool) :
    OracleComp.IsQueryBounded (mitmBody P dir κ inp w) (t + P.sched.length * (t + 1) + 1) := by
  have hbud : t + P.sched.length * (t + 1) + 1 = t + (P.sched.length * (t + 1) + 1) := by omega
  rw [hbud]
  exact (Machine.isQueryBounded_sample (isQueryBounded_initState (hP.party dir))).bind fun stS =>
    (isQueryBounded_mitmRelayLoop hP inp P.sched stS).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind_pure

private theorem isExtQueryBounded_mitmBody {Msg : Type} (P : PlainDuplexProtocol Msg)
    (dir : Fin 2) (κ : ℕ) (inp : Fin 2 → AuthInput) (w : List Bool) :
    ProbOracleComp.IsQueryBounded (mitmBody P dir κ inp w) (P.sched.length + 1) := by
  have hq : ProbOracleComp.IsQueryBounded
      ((queryParty (AdvQ := RoutedNetQ 2 AuthInput (DuplexNetQ Msg))
        (AdvR := RoutedNetR (List Bool) (DuplexNetR Msg)) (1 - dir) AuthInput.recv) >>=
        fun out => pure (decide (out = some w))) 1 :=
    (ProbOracleComp.IsQueryBounded.query _).bind_pure
  have h := (ProbOracleComp.IsQueryBounded.sample ((P.party dir).initState κ)).bind fun stS =>
    (isExtQueryBounded_mitmRelayLoop P dir κ inp P.sched stS).bind fun _ => hq
  simpa only [mitmBody, Nat.zero_add] using h

/-- Pointwise total-call budget for `mitmForgeEnv`. -/
public theorem isQueryBounded_mitmForgeEnv {Msg : Type} {P : PlainDuplexProtocol Msg} {dir : Fin 2}
    {κ t : ℕ} (hP : P.IsBounded κ t) (inp : ℕ → Fin 2 → AuthInput) (w : ℕ → List Bool)
    (z : List Bool) :
    OracleComp.IsQueryBounded (mitmForgeEnv P dir inp w κ z)
      (t + P.sched.length * (t + 1) + 1) :=
  isQueryBounded_mitmBody hP (inp κ) (w κ)

/-- Pointwise external-query budget for `mitmForgeEnv` (independent of party sampling budget). -/
public theorem isExtQueryBounded_mitmForgeEnv {Msg : Type} (P : PlainDuplexProtocol Msg)
    (dir : Fin 2) (inp : ℕ → Fin 2 → AuthInput) (w : ℕ → List Bool) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (mitmForgeEnv P dir inp w κ z) (P.sched.length + 1) :=
  isExtQueryBounded_mitmBody P dir κ (inp κ) (w κ)

/-- Polynomial call budget for `mitmForgeEnv`. -/
public theorem mitmForgeEnv_polyBounded {Msg : Type} {P : PlainDuplexProtocol Msg} {dir : Fin 2}
    {pP : Polynomial ℕ} (hP : ∀ κ, P.IsBounded κ (pP.eval κ))
    (inp : ℕ → Fin 2 → AuthInput) (w : ℕ → List Bool) :
    (mitmForgeEnv P dir inp w).PolyBounded (pP + Polynomial.C P.sched.length * (pP + 1) + 1) :=
  fun κ z => by
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
      using isQueryBounded_mitmForgeEnv (dir := dir) (hP κ) inp w z

/-- Pointwise total-call budget for `mitmTamperEnv`. -/
public theorem isQueryBounded_mitmTamperEnv {Msg : Type} {P : PlainDuplexProtocol Msg} {dir : Fin 2}
    {κ t : ℕ} (hP : P.IsBounded κ t) (w₀ : ℕ → List Bool) (inp : ℕ → Fin 2 → AuthInput)
    (w₁ : ℕ → List Bool) (z : List Bool) :
    OracleComp.IsQueryBounded (mitmTamperEnv P dir w₀ inp w₁ κ z)
      (t + P.sched.length * (t + 1) + 2) := by
  have hbud : t + P.sched.length * (t + 1) + 2 = 1 + (t + P.sched.length * (t + 1) + 1) := by omega
  rw [hbud]
  exact (OracleComp.IsCostBounded.query _).bind fun _ => isQueryBounded_mitmBody hP (inp κ) (w₁ κ)

/-- Pointwise external-query budget for `mitmTamperEnv` (independent of party sampling budget). -/
public theorem isExtQueryBounded_mitmTamperEnv {Msg : Type} (P : PlainDuplexProtocol Msg)
    (dir : Fin 2) (w₀ : ℕ → List Bool) (inp : ℕ → Fin 2 → AuthInput) (w₁ : ℕ → List Bool)
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (mitmTamperEnv P dir w₀ inp w₁ κ z) (P.sched.length + 2) := by
  have hbud : P.sched.length + 2 = 1 + (P.sched.length + 1) := by omega
  rw [hbud]
  exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    isExtQueryBounded_mitmBody P dir κ (inp κ) (w₁ κ)

/-- Polynomial call budget for `mitmTamperEnv`. -/
public theorem mitmTamperEnv_polyBounded {Msg : Type} {P : PlainDuplexProtocol Msg} {dir : Fin 2}
    {pP : Polynomial ℕ} (hP : ∀ κ, P.IsBounded κ (pP.eval κ))
    (w₀ : ℕ → List Bool) (inp : ℕ → Fin 2 → AuthInput) (w₁ : ℕ → List Bool) :
    (mitmTamperEnv P dir w₀ inp w₁).PolyBounded
      (pP + Polynomial.C P.sched.length * (pP + 1) + 2) := fun κ z => by
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one,
    Polynomial.eval_ofNat] using isQueryBounded_mitmTamperEnv (dir := dir) (hP κ) w₀ inp w₁ z

/-! ### Concrete and asymptotic UC impossibility theorems -/

/-- **Concrete Forgery Impossibility against Dummy Adversary.** -/
public theorem not_emulatesDummyWithin_fauthDuplex_forge {Msg : Type} (dom : ℕ → List Bool → Bool)
    {P : PlainDuplexProtocol Msg} {pP : Polynomial ℕ} (hP : ∀ κ, P.IsBounded κ (pP.eval κ))
    (dir : Fin 2) (inp : ℕ → Fin 2 → AuthInput) (w : ℕ → List Bool)
    (pD : Polynomial ℕ) (ε : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : ε (pP + Polynomial.C P.sched.length * (pP + 1) + 1) κ <
      deliverProb P dir (inp κ) (w κ) κ) :
    ¬ EmulatesDummyWithin P.toProtocol (fauthDuplex dom).toProtocol pD ε := by
  rintro ⟨S, _, hadv⟩
  exact not_lt_of_ge
    ((deliverProb_le_advantage_mitmForge dom P dir inp w S κ []).trans
      (hadv ∅ _ _ (mitmForgeEnv_polyBounded hP inp w) κ [])) hgap

/-- **Concrete Forgery Impossibility (`RealizesWithin`).** -/
public theorem not_realizesWithin_fauthDuplex_forge {Msg : Type} (dom : ℕ → List Bool → Bool)
    {P : PlainDuplexProtocol Msg} {pP : Polynomial ℕ} (hP : ∀ κ, P.IsBounded κ (pP.eval κ))
    (dir : Fin 2) (inp : ℕ → Fin 2 → AuthInput) (w : ℕ → List Bool)
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : ε 1 (pP + Polynomial.C P.sched.length * (pP + 1) + 1) κ <
      deliverProb P dir (inp κ) (w κ) κ) :
    ¬ RealizesWithin P.toProtocol (fauthDuplex dom) g ε :=
  fun h => h.emulatesDummyWithin.elim fun pD ⟨_, hd⟩ =>
    not_emulatesDummyWithin_fauthDuplex_forge dom hP dir inp w pD (ε 1) κ hgap hd

/-- **Asymptotic Forgery Impossibility (`Realizes`):** no polynomial-call-bounded plain-model
unauthenticated duplex protocol whose honest delivery probability on direction `dir` eventually
stays at least `c > 0` UC-realizes `fauthDuplex dom`. -/
public theorem not_realizes_fauthDuplex_forge {Msg : Type} (dom : ℕ → List Bool → Bool)
    {P : PlainDuplexProtocol Msg} {pP : Polynomial ℕ} (hP : ∀ κ, P.IsBounded κ (pP.eval κ))
    (dir : Fin 2) (inp : ℕ → Fin 2 → AuthInput) (w : ℕ → List Bool)
    {c : ℝ≥0} (hc : 0 < c)
    (hcomplete : ∀ᶠ κ in Filter.atTop, c ≤ deliverProb P dir (inp κ) (w κ) κ) :
    ¬ Realizes P.toProtocol (fauthDuplex dom) := by
  intro hreal
  obtain ⟨S, _, _, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ε, hε_neg, hε⟩ := hsim (pP + Polynomial.C P.sched.length * (pP + 1) + 1)
  have hlt : ∀ᶠ κ in Filter.atTop, ε κ < c := by
    simpa only [pow_zero, one_mul] using (hε_neg 0).eventually_lt_const hc
  obtain ⟨κ, hκ_complete, hκ_lt⟩ := (hcomplete.and hlt).exists
  exact not_lt_of_ge
    (hκ_complete.trans ((deliverProb_le_advantage_mitmForge dom P dir inp w S κ []).trans
      (hε ∅ _ (mitmForgeEnv_polyBounded hP inp w) κ []))) hκ_lt

/-- **Concrete Substitution Impossibility against Dummy Adversary.** -/
public theorem not_emulatesDummyWithin_fauthDuplex_tamper {Msg : Type} (dom : ℕ → List Bool → Bool)
    {P : PlainDuplexProtocol Msg} {pP : Polynomial ℕ} (hP : ∀ κ, P.IsBounded κ (pP.eval κ))
    (dir : Fin 2) (w₀ : ℕ → List Bool) (inp : ℕ → Fin 2 → AuthInput) (w₁ : ℕ → List Bool)
    (pD : Polynomial ℕ) (ε : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hdom : dom κ (w₀ κ) = true) (hne : w₁ κ ≠ w₀ κ)
    (hgap : ε (pP + Polynomial.C P.sched.length * (pP + 1) + 2) κ <
      deliverProb P dir (inp κ) (w₁ κ) κ) :
    ¬ EmulatesDummyWithin P.toProtocol (fauthDuplex dom).toProtocol pD ε := by
  rintro ⟨S, _, hadv⟩
  exact not_lt_of_ge
    ((deliverProb_le_advantage_mitmTamper dom P dir w₀ inp w₁ S κ [] hdom hne).trans
      (hadv ∅ _ _ (mitmTamperEnv_polyBounded hP w₀ inp w₁) κ [])) hgap

/-- **Concrete Substitution Impossibility (`RealizesWithin`).** -/
public theorem not_realizesWithin_fauthDuplex_tamper {Msg : Type} (dom : ℕ → List Bool → Bool)
    {P : PlainDuplexProtocol Msg} {pP : Polynomial ℕ} (hP : ∀ κ, P.IsBounded κ (pP.eval κ))
    (dir : Fin 2) (w₀ : ℕ → List Bool) (inp : ℕ → Fin 2 → AuthInput) (w₁ : ℕ → List Bool)
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hdom : dom κ (w₀ κ) = true) (hne : w₁ κ ≠ w₀ κ)
    (hgap : ε 1 (pP + Polynomial.C P.sched.length * (pP + 1) + 2) κ <
      deliverProb P dir (inp κ) (w₁ κ) κ) :
    ¬ RealizesWithin P.toProtocol (fauthDuplex dom) g ε :=
  fun h => h.emulatesDummyWithin.elim fun pD ⟨_, hd⟩ =>
    not_emulatesDummyWithin_fauthDuplex_tamper dom hP dir w₀ inp w₁ pD (ε 1) κ hdom hne hgap hd

/-- **Asymptotic Substitution Impossibility (`Realizes`):** even when honest sender `dir` sends
a valid message `w0 kappa`, no polynomial-call-bounded plain-model unauthenticated duplex protocol
that delivers `w1 kappa != w0 kappa` with probability eventually at least `c > 0` UC-realizes
`fauthDuplex dom`. -/
public theorem not_realizes_fauthDuplex_tamper {Msg : Type} (dom : ℕ → List Bool → Bool)
    {P : PlainDuplexProtocol Msg} {pP : Polynomial ℕ} (hP : ∀ κ, P.IsBounded κ (pP.eval κ))
    (dir : Fin 2) (w₀ : ℕ → List Bool) (inp : ℕ → Fin 2 → AuthInput) (w₁ : ℕ → List Bool)
    {c : ℝ≥0} (hc : 0 < c)
    (hdom : ∀ᶠ κ in Filter.atTop, dom κ (w₀ κ) = true)
    (hne : ∀ᶠ κ in Filter.atTop, w₁ κ ≠ w₀ κ)
    (hcomplete : ∀ᶠ κ in Filter.atTop, c ≤ deliverProb P dir (inp κ) (w₁ κ) κ) :
    ¬ Realizes P.toProtocol (fauthDuplex dom) := by
  intro hreal
  obtain ⟨S, _, _, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ε, hε_neg, hε⟩ := hsim (pP + Polynomial.C P.sched.length * (pP + 1) + 2)
  have hlt : ∀ᶠ κ in Filter.atTop, ε κ < c := by
    simpa only [pow_zero, one_mul] using (hε_neg 0).eventually_lt_const hc
  obtain ⟨κ, ⟨⟨hκ_dom, hκ_ne⟩, hκ_complete⟩, hκ_lt⟩ :=
    (((hdom.and hne).and hcomplete).and hlt).exists
  exact not_lt_of_ge
    (hκ_complete.trans
      ((deliverProb_le_advantage_mitmTamper dom P dir w₀ inp w₁ S κ [] hκ_dom hκ_ne).trans
        (hε ∅ _ (mitmTamperEnv_polyBounded hP w₀ inp w₁) κ []))) hκ_lt

/-! ### Non-vacuous concrete witnesses -/

private def trivialDuplexParty : PlainDuplexParty (List Bool) where
  State := Unit
  init _ := pure ()
  onInput _ x _ := match x with
    | .send w => pure (none, some w, ())
    | .recv => pure (none, none, ())
  onDeliver _ m _ := pure (some m, none, ())

private def trivialDuplexProtocol (dir : Fin 2) : PlainDuplexProtocol (List Bool) where
  party0 := trivialDuplexParty
  party1 := trivialDuplexParty
  sched := [.input dir, .relay dir]

private theorem trivialDuplexProtocol_isBounded (dir : Fin 2) (κ : ℕ) :
    (trivialDuplexProtocol dir).IsBounded κ 0 := by
  have hp : trivialDuplexParty.IsBounded κ 0 :=
    ⟨OracleComp.IsCostBounded.pure _ 0,
      fun x _ => by cases x <;> exact OracleComp.IsCostBounded.pure _ 0,
      fun _ _ => OracleComp.IsCostBounded.pure _ 0⟩
  exact ⟨hp, hp⟩

private theorem deliverProb_trivialDuplexProtocol (dir : Fin 2) (w : List Bool) (κ : ℕ) :
    deliverProb (trivialDuplexProtocol dir) dir (duplexInputs dir w) w κ = 1 := by
  rw [deliverProb, Game.succProbability_eq_one_iff]
  have hstep : honestDuplexRun (trivialDuplexProtocol dir) dir (duplexInputs dir w) κ =
      pure (some w) := by
    fin_cases dir <;> rfl
  simp [deliverGame, hstep, ProbComp.eval_pure]

private example : ¬ Realizes (trivialDuplexProtocol 0).toProtocol
    (fauthDuplex (fun _ _ => true)) :=
  not_realizes_fauthDuplex_forge (fun _ _ => true) (pP := 0)
    (fun κ => by simpa using trivialDuplexProtocol_isBounded 0 κ) 0
    (fun _ => duplexInputs 0 [true]) (fun _ => [true]) zero_lt_one
    (Filter.Eventually.of_forall fun κ => by rw [deliverProb_trivialDuplexProtocol])

private example : ¬ Realizes (trivialDuplexProtocol 1).toProtocol
    (fauthDuplex (fun _ _ => true)) :=
  not_realizes_fauthDuplex_tamper (fun _ _ => true) (pP := 0)
    (fun κ => by simpa using trivialDuplexProtocol_isBounded 1 κ) 1
    (fun _ => [false]) (fun _ => duplexInputs 1 [true]) (fun _ => [true]) zero_lt_one
    (Filter.Eventually.of_forall fun _ => rfl)
    (Filter.Eventually.of_forall fun _ => by decide)
    (Filter.Eventually.of_forall fun κ => by rw [deliverProb_trivialDuplexProtocol])

end Cslib.Crypto.Protocols.UC.DuplexChannel
