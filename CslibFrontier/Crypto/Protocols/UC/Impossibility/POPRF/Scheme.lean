/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.POPRF
public import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.RandomOracle.AnswerList
import CslibFrontier.Probability.PMF.Bind

/-!
# Plain-Model Two-Message POPRF Schemes and the Corrupted-Server `fpoprf` View

This module defines `PlainPOPRFScheme`, a two-message plain-model partially oblivious PRF with
public metadata `info` and a server public key `pubKey` passed to `finalize`, its two-party UC
compilation `PlainPOPRFScheme.toProtocol` against the interface of `fpoprf`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/POPRF.lean`), call-budget preservation
`PlainPOPRFScheme.toProtocol_polyBounded`, and the corrupted-server (`C = {0}`) view theorem
`eval_fst_runFrom_fpoprf_corruptServer`: against `fpoprf`, an adversary corrupting the server sees
the pending honest-client request only through the public status `POPRFState.toStatus` (public
metadata `info`, never the private input `x`).

`PlainPOPRFScheme.toProtocol` supports repeated sessions and matches `fpoprf`'s public-key
interface: delivering the server response to the honest client clears both the transient response
slot and the pending session so a fresh `eval` can start a new session; per-`info` tickets are
counted by multiset logs as in `fpoprf`; the server public key lives in a write-once bulletin slot
(`publishPK` for an honest server, `registerPK` for a corrupted one) mirroring `fpoprf`'s
`registerKey`; and both `deliverToServer` and `deliverToClient` require a committed public key
(`s.1.pk = some pk`, with `pk` supplied to `finalize`), matching `fpoprf`'s `committedKey.isSome`
guard on corrupted-server delivery.

## Main definitions

* `PlainPOPRFNetQ`, `PlainPOPRFNetR`, `PlainPOPRFServerState`, `PlainPOPRFClientState`,
  `PlainPOPRFSim`, `PlainPOPRFScheme`, `PlainPOPRFScheme.IsPolyBounded`,
  `PlainPOPRFScheme.correctGame`, `PlainPOPRFScheme.correctProb`,
  `PlainPOPRFScheme.PerfectlyCorrect`, `PlainPOPRFScheme.toProtocol`, `POPRFTableCache`,
  `fpoprfCorruptServerFn` (in namespace `Cslib.Crypto.Protocols.UC.POPRF`).

## Main results

* `PlainPOPRFScheme.toProtocol_polyBounded`: polynomial call budget `pG + pK + pE + pB + pR + pF`.
* `eval_fst_runFrom_fpoprf_corruptServer`: when `C = {0}`, `fpoprf` executions depend on the state
  only through `s.secParam`, `s.toStatus`, and the lazy table.
-/

namespace Cslib.Crypto.Protocols.UC.POPRF

open Polynomial Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

/-! ### Plain-model two-message POPRF schemes -/

/-- Network queries of a two-message plain-model POPRF protocol (server `0`, client `1`). -/
public inductive PlainPOPRFNetQ (BlindedMsg RespMsg : Type) : Type
  /-- Read the published server public key, if any. -/
  | readPK
  /-- Publish the honest server's public key once (no effect if `0 in C` or already set). -/
  | publishPK
  /-- Register a corrupted server's public key once (no effect if `0 notin C` or already set). -/
  | registerPK (pk : List Bool)
  /-- Read the honest client's posted request `(info, blindedMsg)`, if any. -/
  | readBlinded
  /-- Deliver the request `(info, m)` to server `0`. -/
  | deliverToServer (info : List Bool) (m : BlindedMsg)
  /-- Read the honest server's posted response message, if any. -/
  | readResponse
  /-- Deliver server response `r` to client `1`. -/
  | deliverToClient (r : RespMsg)
  deriving DecidableEq, Repr

/-- Network replies of a two-message plain-model POPRF protocol. -/
public inductive PlainPOPRFNetR (BlindedMsg RespMsg : Type) : Type
  /-- Currently published server public key. -/
  | pubKey (pk : Option (List Bool))
  /-- Currently posted request `(info, blindedMsg)` from client `1`. -/
  | blindedMsg (req : Option (List Bool × BlindedMsg))
  /-- Currently posted response message from server `0`. -/
  | responseMsg (r : Option RespMsg)
  /-- Delivery acknowledgement. -/
  | ack
  deriving DecidableEq, Repr

/-- Local state of server `0` (together with the public-key bulletin slot). -/
public structure PlainPOPRFServerState (Param KeyState RespMsg : Type) : Type where
  /-- Public parameter. -/ param : Param
  /-- Private key state. -/ sk : KeyState
  /-- Write-once published public key. -/ pk : Option (List Bool) := none
  /-- Multiset log of metadata authorized by `allow`. -/ allowedLog : List (List Bool) := []
  /-- Multiset log of metadata answered by `deliverToServer`. -/ usedLog : List (List Bool) := []
  /-- Posted response awaiting delivery. -/ resp : Option RespMsg := none
  deriving DecidableEq, Repr

/-- Local state of client `1`. -/
public structure PlainPOPRFClientState (ClientState BlindedMsg : Type) : Type where
  /-- Active pending session `((info, blindedMsg), clientState)`. -/
  pending : Option ((List Bool × BlindedMsg) × ClientState) := none
  /-- Most recently finalized output ready for `poll`. -/ ready : Option ℕ := none
  deriving DecidableEq, Repr

/-- Dummy-adversary simulator interface for a plain-model two-message POPRF against `fpoprf`. -/
public abbrev PlainPOPRFSim (Param BlindedMsg RespMsg : Type) : Type 1 :=
  Adversary 2
    (RoutedNetQ 2 POPRFInput (PlainPOPRFNetQ BlindedMsg RespMsg))
    (RoutedNetR (POPRFOutput Param) (PlainPOPRFNetR BlindedMsg RespMsg))
    (RoutedNetQ 2 POPRFInput POPRFBackQ)
    (RoutedNetR (POPRFOutput Param) (POPRFBackR Param))

/-- Two-message plain-model POPRF protocol with public metadata `info` and server public key
`pubKey` passed to `finalize` (no programmable random oracle or trapdoor in `gen`; the pure plain
model is `Param := Unit`, `gen := fun _ => pure ()`). -/
public structure PlainPOPRFScheme (Param KeyState ClientState BlindedMsg RespMsg : Type) : Type
    where
  /-- Public-parameter sampler shared with `fpoprf`. -/ gen : ℕ → ProbComp Param
  /-- Server key generation. -/ keygen : ℕ → Param → ProbComp KeyState
  /-- Server public key. -/ pubKey : ℕ → Param → KeyState → List Bool
  /-- Direct server evaluation on `(info, x)`. -/
  serverEval : ℕ → Param → KeyState → List Bool → List Bool → ProbComp ℕ
  /-- Client blinding step on `(info, x)`. -/
  blind : ℕ → Param → List Bool → List Bool → ProbComp (BlindedMsg × ClientState)
  /-- Blinded response to `(info, m)`. -/
  serverResp : ℕ → Param → KeyState → List Bool → BlindedMsg → ProbComp RespMsg
  /-- Finalization against committed server public key `pk`. -/
  finalize : ℕ → Param → List Bool → ClientState → RespMsg → ProbComp (Option ℕ)

namespace PlainPOPRFScheme

variable {Param KeyState ClientState BlindedMsg RespMsg : Type}

/-- Polynomial call budgets for all six probabilistic algorithms of a `PlainPOPRFScheme`. -/
public structure IsPolyBounded
    (scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (pG pK pE pB pR pF : Polynomial ℕ) : Prop where
  /-- `gen`. -/ gen : ∀ κ, (scheme.gen κ).IsQueryBounded (pG.eval κ)
  /-- `keygen`. -/ keygen : ∀ κ p, (scheme.keygen κ p).IsQueryBounded (pK.eval κ)
  /-- `serverEval`. -/ serverEval : ∀ κ p sk info x,
    (scheme.serverEval κ p sk info x).IsQueryBounded (pE.eval κ)
  /-- `blind`. -/ blind : ∀ κ p info x, (scheme.blind κ p info x).IsQueryBounded (pB.eval κ)
  /-- `serverResp`. -/ serverResp : ∀ κ p sk info m,
    (scheme.serverResp κ p sk info m).IsQueryBounded (pR.eval κ)
  /-- `finalize`. -/ finalize : ∀ κ p pk st r,
    (scheme.finalize κ p pk st r).IsQueryBounded (pF.eval κ)

/-- Standalone correctness experiment for metadata `info` and input `x` at parameter `kappa`. -/
@[expose] public noncomputable def correctGame
    (scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (κ : ℕ) (info x : List Bool) : Game :=
  ProbComp.eval do
    let p ← scheme.gen κ
    let sk ← scheme.keygen κ p
    let pk := scheme.pubKey κ p sk
    let (m₁, st₁) ← scheme.blind κ p info x
    let m₂ ← scheme.serverResp κ p sk info m₁
    let y ← scheme.finalize κ p pk st₁ m₂
    match y with
    | some v =>
      let vs ← scheme.serverEval κ p sk info x
      return decide (v = vs)
    | none => return false

/-- Probability that an honest evaluation on `(info, x)` matches `scheme.serverEval`. -/
@[expose] public noncomputable def correctProb
    (scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (κ : ℕ) (info x : List Bool) : ℝ≥0 :=
  Game.succProbability (scheme.correctGame κ info x)

/-- Perfect correctness: honest evaluation agrees with `serverEval` with probability `1`. -/
@[expose] public def PerfectlyCorrect
    (scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg) : Prop :=
  ∀ κ info x, scheme.correctProb κ info x = 1

/-- Compile a `PlainPOPRFScheme` into a two-party UC `Protocol` with static corruptions. -/
@[expose] public def toProtocol [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    (scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg) :
    Protocol 2 POPRFInput (POPRFOutput Param)
      (PlainPOPRFNetQ BlindedMsg RespMsg) (PlainPOPRFNetR BlindedMsg RespMsg) := fun κ C => {
  State := PlainPOPRFServerState Param KeyState RespMsg ×
    PlainPOPRFClientState ClientState BlindedMsg
  init := do
    let p ← scheme.gen κ
    let sk ← scheme.keygen κ p
    return ({ param := p, sk := sk }, {})
  handle q s :=
    match q with
    | .inl (i, x) =>
      if i = 0 then
        match x with
        | .params => pure (some (.params s.1.param), s)
        | .publicKey => pure (s.1.pk.map .publicKey, s)
        | .allow info =>
          if (0 : Fin 2) ∈ C then pure (none, s)
          else pure (none, ({ s.1 with allowedLog := info :: s.1.allowedLog }, s.2))
        | .serverEval info inp =>
          if (0 : Fin 2) ∈ C then pure (none, s)
          else do
            let y ← ProbOracleComp.sample (scheme.serverEval κ s.1.param s.1.sk info inp)
            return (some (.value y), s)
        | .eval _ _ | .poll => pure (none, s)
      else
        match x with
        | .params => pure (some (.params s.1.param), s)
        | .publicKey => pure (s.1.pk.map .publicKey, s)
        | .eval info inp =>
          if (1 : Fin 2) ∈ C then pure (none, s)
          else match s.2.pending with
            | none => do
              let (m, st) ← ProbOracleComp.sample (scheme.blind κ s.1.param info inp)
              return (none, (s.1, { pending := some ((info, m), st), ready := none }))
            | some _ => pure (none, s)
        | .poll =>
          if (1 : Fin 2) ∈ C then pure (none, s)
          else pure (s.2.ready.map .value, s)
        | .serverEval _ _ | .allow _ => pure (none, s)
    | .inr .readPK => pure (.pubKey s.1.pk, s)
    | .inr .publishPK =>
      if (0 : Fin 2) ∉ C ∧ s.1.pk = none then
        pure (.ack, ({ s.1 with pk := some (scheme.pubKey κ s.1.param s.1.sk) }, s.2))
      else pure (.ack, s)
    | .inr (.registerPK pk) =>
      if (0 : Fin 2) ∈ C ∧ s.1.pk = none then pure (.ack, ({ s.1 with pk := some pk }, s.2))
      else pure (.ack, s)
    | .inr .readBlinded => pure (.blindedMsg (s.2.pending.map Prod.fst), s)
    | .inr (.deliverToServer info m) =>
      if (0 : Fin 2) ∉ C ∧ s.1.pk.isSome ∧ s.1.usedLog.count info < s.1.allowedLog.count info ∧
          ((1 : Fin 2) ∈ C ∨ (s.1.resp.isNone ∧ s.2.pending.map Prod.fst = some (info, m))) then do
        let r ← ProbOracleComp.sample (scheme.serverResp κ s.1.param s.1.sk info m)
        return (.ack, ({ s.1 with usedLog := info :: s.1.usedLog, resp := some r }, s.2))
      else pure (.ack, s)
    | .inr .readResponse => pure (.responseMsg s.1.resp, s)
    | .inr (.deliverToClient r) => match s.1.pk, s.2.pending with
      | some pk, some (_, st) =>
        if (1 : Fin 2) ∉ C ∧ ((0 : Fin 2) ∈ C ∨ s.1.resp = some r) then do
          let y ← ProbOracleComp.sample (scheme.finalize κ s.1.param pk st r)
          let s₁' := if (0 : Fin 2) ∈ C then s.1 else { s.1 with resp := none }
          return (.ack, (s₁', { pending := none, ready := y }))
        else pure (.ack, s)
      | _, _ => pure (.ack, s) }

/-- If `scheme` has polynomial call budgets, `scheme.toProtocol` has budget `pG+pK+pE+pB+pR+pF`. -/
public theorem toProtocol_polyBounded [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    {scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {pG pK pE pB pR pF : Polynomial ℕ} (h : scheme.IsPolyBounded pG pK pE pB pR pF) :
    scheme.toProtocol.PolyBounded (pG + pK + pE + pB + pR + pF) := fun κ C => by
  simp only [Polynomial.eval_add]
  have hinit : ((scheme.toProtocol κ C).init).IsQueryBounded
      (pG.eval κ + pK.eval κ + pE.eval κ + pB.eval κ + pR.eval κ + pF.eval κ) :=
    ((h.gen κ).bind fun p => (h.keygen κ p).bind_pure).mono (by omega)
  refine ⟨hinit, fun q ⟨s₁, s₂⟩ => ?_⟩
  have h10 : (⟨1, by decide⟩ : Fin 2) ≠ 0 := by decide
  rcases q with ⟨i, x⟩ | netQ
  · fin_cases i
    · by_cases h0 : (0 : Fin 2) ∈ C <;> cases x <;>
        simp only [toProtocol, StateT.run, h0, ↓reduceIte] <;>
        first
        | exact (Machine.isQueryBounded_sample (h.serverEval κ _ _ _ _)).bind_pure.mono (by omega)
        | exact .pure _ _
    · by_cases h1 : (1 : Fin 2) ∈ C <;> cases x <;>
        simp only [toProtocol, StateT.run, h10, h1, ↓reduceIte] <;>
        first
        | (cases s₂.pending with
            | none =>
              exact (Machine.isQueryBounded_sample (h.blind κ _ _ _)).bind_pure.mono (by omega)
            | some _ => exact .pure _ _)
        | exact .pure _ _
  · cases netQ with
    | readPK | readBlinded | readResponse => exact .pure _ _
    | publishPK | registerPK _ =>
      simp only [toProtocol, StateT.run]
      split_ifs <;> exact .pure _ _
    | deliverToServer info m =>
      simp only [toProtocol, StateT.run]
      split_ifs
      · exact (Machine.isQueryBounded_sample (h.serverResp κ _ _ info m)).bind_pure.mono
          (by omega)
      · exact .pure _ _
    | deliverToClient r =>
      simp only [toProtocol, StateT.run]
      cases s₁.pk with
      | none => exact .pure _ _
      | some pk =>
        cases s₂.pending with
        | none => exact .pure _ _
        | some p =>
          dsimp only
          split_ifs <;>
            first
            | exact (Machine.isQueryBounded_sample (h.finalize κ _ pk p.2 r)).bind_pure.mono
                (by omega)
            | exact .pure _ _

end PlainPOPRFScheme

/-! ### Corrupted-server input hiding (`C = {0}`) -/

/-- Lazy-table cache of `fpoprf`, indexed by `POPRFTableKey`. -/
public abbrev POPRFTableCache : Type := RandomOracle.Cache (fun _ : POPRFTableKey => ℕ)

private noncomputable def fpoprfTableDist (outBits : ℕ → ℕ) (secParam : ℕ) :
    POPRFTableKey → PMF ℕ :=
  fun _ => (dyadicSample outBits secParam).eval

/-- Input-independent handler for `corruptRouter {0} (fpoprf.toProtocol kappa {0})` acting on the
public status `POPRFStatus` (which never contains the client input) and the lazy table. -/
public noncomputable def fpoprfCorruptServerFn {Param : Type} (outBits : ℕ → ℕ) (secParam : ℕ)
    (q : RoutedNetQ 2 POPRFInput POPRFBackQ) (st : POPRFStatus Param × POPRFTableCache) :
    PMF (RoutedNetR (POPRFOutput Param) (POPRFBackR Param) ×
      (POPRFStatus Param × POPRFTableCache)) :=
  match q with
  | .inl (i, x) =>
    if i = 0 then
      match x with
      | .params => PMF.pure (.inl (some (.params st.1.param)), st)
      | .publicKey => PMF.pure (.inl (st.1.committedKey.map .publicKey), st)
      | .allow info =>
        PMF.pure (.inl none, ({ st.1 with allowedLog := info :: st.1.allowedLog }, st.2))
      | .serverEval info inp =>
        (RandomOracle.answer (fpoprfTableDist outBits secParam)
          { keyTag := none, info := info, input := inp } st.2).map
          fun p => (.inl (some (.value p.1)), (st.1, p.2))
      | .eval _ _ | .poll => PMF.pure (.inl none, st)
    else PMF.pure (.inl none, st)
  | .inr .status => PMF.pure (.inr (.status st.1), st)
  | .inr (.registerKey pk) =>
    if st.1.committedKey.isNone then
      PMF.pure (.inr (.status { st.1 with committedKey := some pk }),
        ({ st.1 with committedKey := some pk }, st.2))
    else PMF.pure (.inr (.status st.1), st)
  | .inr .deliver =>
    if st.1.pendingInfo.isSome ∧ st.1.committedKey.isSome then
      PMF.pure (.inr (.status { st.1 with pendingInfo := none }),
        ({ st.1 with pendingInfo := none }, st.2))
    else PMF.pure (.inr (.status st.1), st)
  | .inr (.offlineEval info inp) =>
    match st.1.committedKey with
    | none => PMF.pure (.inr (.evalResult none), st)
    | some pk =>
      (RandomOracle.answer (fpoprfTableDist outBits secParam)
        { keyTag := some pk, info := info, input := inp } st.2).map
        fun p => (.inr (.evalResult (some p.1)), (st.1, p.2))
  | .inr (.offlineEvalForKey pk info inp) =>
    (RandomOracle.answer (fpoprfTableDist outBits secParam)
      { keyTag := some pk, info := info, input := inp } st.2).map
      fun p => (.inr (.evalResult (some p.1)), (st.1, p.2))

private theorem answerList_runWith_fpoprfCorruptServerFn {Param α : Type}
    (outBits : ℕ → ℕ) (secParam : ℕ) (shadow : List POPRFTableKey)
    (prog : ProbOracleComp (netSpec
      (RoutedNetQ 2 POPRFInput POPRFBackQ) (RoutedNetR (POPRFOutput Param) (POPRFBackR Param))) α)
    (st : POPRFStatus Param) (cache : POPRFTableCache) :
    (Cslib.RandomOracle.answerList (fpoprfTableDist outBits secParam) shadow cache).bind
      (fun c' => (ProbOracleComp.runWith (fpoprfCorruptServerFn outBits secParam) prog
        (st, c')).map Prod.fst) =
      (ProbOracleComp.runWith (fpoprfCorruptServerFn outBits secParam) prog
        (st, cache)).map Prod.fst := by
  induction prog using ProbOracleComp.induction generalizing st cache with
  | pure a => simp [ProbOracleComp.runWith_pure]
  | sample_bind _ _ ih =>
    simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    rw [PMF.bind_comm]
    exact congrArg (PMF.bind _) (funext fun i => ih i st cache)
  | query_bind rq k ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
    have hstep (key : POPRFTableKey)
        (f : ℕ → RoutedNetR (POPRFOutput Param) (POPRFBackR Param)) :
        (Cslib.RandomOracle.answerList (fpoprfTableDist outBits secParam) shadow cache).bind
          (fun c' => ((RandomOracle.answer (fpoprfTableDist outBits secParam) key c').map
            fun p => (f p.1, st, p.2)).bind fun x =>
              (ProbOracleComp.runWith (fpoprfCorruptServerFn outBits secParam) (k x.1)
                x.2).map Prod.fst) =
          ((RandomOracle.answer (fpoprfTableDist outBits secParam) key cache).map
            fun p => (f p.1, st, p.2)).bind fun x =>
              (ProbOracleComp.runWith (fpoprfCorruptServerFn outBits secParam) (k x.1)
                x.2).map Prod.fst := by
      simp only [PMF.bind_map, Function.comp_def]
      rw [← PMF.bind_bind, Cslib.RandomOracle.answerList_bind_answer, PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨v, c₁⟩ => ?_)
      rw [PMF.bind_map]
      exact ih (f v) st c₁
    rcases rq with ⟨i, x⟩ | bq
    · by_cases hi : i = 0
      · subst hi
        cases x
        case serverEval info inp =>
          exact hstep { keyTag := none, info := info, input := inp }
            (fun y => .inl (some (.value y)))
        all_goals
          simp only [fpoprfCorruptServerFn, ↓reduceIte, PMF.pure_bind]
          exact ih _ _ cache
      · simp only [fpoprfCorruptServerFn, hi, ↓reduceIte, PMF.pure_bind]
        exact ih _ _ cache
    · cases bq
      case offlineEval info inp =>
        cases hck : st.committedKey with
        | none =>
          simp only [fpoprfCorruptServerFn, hck, PMF.pure_bind]
          exact ih _ _ cache
        | some pk =>
          simpa only [fpoprfCorruptServerFn, hck] using
            hstep { keyTag := some pk, info := info, input := inp }
              (fun y => .inr (.evalResult (some y)))
      case offlineEvalForKey pk info inp =>
        exact hstep { keyTag := some pk, info := info, input := inp }
          (fun y => .inr (.evalResult (some y)))
      all_goals
        simp only [fpoprfCorruptServerFn]
        (try split_ifs) <;> simp only [PMF.pure_bind] <;> exact ih _ _ cache

private theorem eval_evalTable_eq_map {Param : Type} (outBits : ℕ → ℕ)
    (key : POPRFTableKey) (s : POPRFState Param) :
    (evalTable outBits key s).eval =
      (memoize (fpoprfTableDist outBits s.secParam) key s.table).map
        fun (y, tbl') => (y, { s with table := tbl' }) := by
  cases hlu : s.table.lookup key <;>
    simp [evalTable, evalRandomOracleOn, evalRandomOracle, memoize, hlu, fpoprfTableDist,
      ProbComp.eval_pure, StateT.run, PMF.map, Function.comp_def]

/-- Public view `(toStatus, cache)` of an `fpoprf` state. -/
private def csView {Param : Type} (s : POPRFState Param) : POPRFStatus Param × POPRFTableCache :=
  (s.toStatus, RandomOracle.ofList s.table)

private theorem evalTable_bind_csView {Param β : Type} (outBits : ℕ → ℕ)
    (key : POPRFTableKey) (s : POPRFState Param) (f : ℕ → β) :
    ((evalTable outBits key s).eval.bind fun p => PMF.pure (f p.1, csView p.2)) =
      (RandomOracle.answer (fpoprfTableDist outBits s.secParam) key (csView s).2).map
        fun p => (f p.1, ((csView s).1, p.2)) := by
  rw [eval_evalTable_eq_map, PMF.bind_map, csView, ← RandomOracle.memoize_map_ofList,
    PMF.map_comp]
  simp only [PMF.map, Function.comp_def, csView]
  rfl

/-- Real one-step handler of `corruptRouter {0} (fpoprf.toProtocol kappa {0})` on network ports. -/
private noncomputable def csStep {Param : Type} (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (κ : ℕ) (q : RoutedNetQ 2 POPRFInput POPRFBackQ) (t : POPRFState Param) :
    PMF (RoutedNetR (POPRFOutput Param) (POPRFBackR Param) × POPRFState Param) :=
  Machine.closeEval (((corruptRouter {0} ((fpoprf gen outBits).toProtocol κ {0})).handle
    (.inr q)).run t)

private theorem csStep_inl {Param : Type} (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ) (κ : ℕ)
    (s : POPRFState Param) (i : Fin 2) (x : POPRFInput) :
    csStep gen outBits κ (.inl (i, x)) s =
      if i = 0 then (fpoprfOnInput outBits i x s).eval.map fun p => (.inl p.1, p.2)
      else PMF.pure (.inl none, s) := by
  by_cases hi : i = 0
  · subst hi
    rw [ite_eq_left rfl]
    exact (closeEval_corruptRouter_inr_inl_mem ({0} : Finset (Fin 2))
      ((fpoprf gen outBits).toProtocol κ {0}) (Finset.mem_singleton_self 0) x s).trans
      (congrArg (PMF.map _) (Machine.closeEval_sample _))
  · have hni : i ∉ ({0} : Finset (Fin 2)) := by simp [hi]
    rw [ite_eq_right hi]
    exact closeEval_corruptRouter_inr_inl_notMem ({0} : Finset (Fin 2))
      ((fpoprf gen outBits).toProtocol κ {0}) hni x s

private theorem csStep_inr {Param : Type} (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ) (κ : ℕ)
    (s : POPRFState Param) (bq : POPRFBackQ) :
    csStep gen outBits κ (.inr bq) s =
      (fpoprfOnBackdoor outBits bq s).eval.map fun p => (.inr p.1, p.2) :=
  (closeEval_corruptRouter_inr_inr ({0} : Finset (Fin 2))
    ((fpoprf gen outBits).toProtocol κ {0}) bq s).trans
    (congrArg (PMF.map _) (Machine.closeEval_sample _))

private def CSInv {Param : Type} (κ₀ : ℕ) (s : POPRFState Param) : Prop :=
  s.secParam = κ₀ ∧ s.serverCorrupt = true

private theorem csStep_mem_support {Param : Type} (gen : ℕ → ProbComp Param)
    (outBits : ℕ → ℕ) (κ κ₀ : ℕ) (q : RoutedNetQ 2 POPRFInput POPRFBackQ) (s : POPRFState Param)
    (hs : CSInv κ₀ s) (p) (hp : p ∈ (csStep gen outBits κ q s).support) : CSInv κ₀ p.2 := by
  have htab : ∀ (t : POPRFState Param) key y t', CSInv κ₀ t →
      (t.serverCorrupt = false → key.keyTag = none) →
      (y, t') ∈ (evalTable outBits key t).eval.support → CSInv κ₀ t' :=
    fun _ _ _ _ ht _ hm => (evalTable_mem_support outBits _ _ hm).elim fun _ hEq => hEq ▸ ht
  rcases q with ⟨i, x⟩ | bq
  · rw [csStep_inl] at hp
    split_ifs at hp
    · obtain ⟨⟨_, t⟩, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
      exact fpoprfOnInput_inv outBits (CSInv κ₀) (fun _ _ h => h) (fun _ _ h _ => h)
        (fun _ _ _ h => h) htab i x s hs ht
    · rw [PMF.mem_support_pure_iff] at hp
      subst hp
      exact hs
  · rw [csStep_inr] at hp
    obtain ⟨⟨_, t⟩, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    exact fpoprfOnBackdoor_inv outBits (CSInv κ₀) (fun _ _ h _ => h) (fun _ _ h _ => h)
      (fun _ _ _ h => h) htab bq s hs ht

private theorem csStep_inl_view {Param : Type} (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (κ : ℕ) (s : POPRFState Param) (i : Fin 2) (x : POPRFInput) :
    (csStep gen outBits κ (.inl (i, x)) s).bind (fun p => PMF.pure (p.1, csView p.2)) =
      fpoprfCorruptServerFn outBits s.secParam (.inl (i, x)) (csView s) := by
  rw [csStep_inl]
  by_cases hi : i = 0
  · subst hi
    cases x
    case serverEval info inp =>
      simp only [↓reduceIte, fpoprfOnInput, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map,
        PMF.bind_bind, PMF.pure_bind, Function.comp_def, fpoprfCorruptServerFn]
      exact evalTable_bind_csView outBits _ s fun y =>
        (Sum.inl (some (POPRFOutput.value y)) : RoutedNetR (POPRFOutput Param) (POPRFBackR Param))
    all_goals
      simp only [↓reduceIte, fpoprfOnInput, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
        fpoprfCorruptServerFn]
    all_goals rfl
  · simp only [hi, ↓reduceIte, PMF.pure_bind, fpoprfCorruptServerFn]

private theorem csStep_inr_view {Param : Type} (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (κ : ℕ) (s : POPRFState Param) (hsc : s.serverCorrupt = true) (bq : POPRFBackQ)
    (hnf : bq = .deliver → s.pending = none ∨ s.committedKey = none) :
    (csStep gen outBits κ (.inr bq) s).bind (fun p => PMF.pure (p.1, csView p.2)) =
      fpoprfCorruptServerFn outBits s.secParam (.inr bq) (csView s) := by
  rw [csStep_inr]
  cases bq with
  | status =>
    simp only [fpoprfOnBackdoor, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
    rfl
  | registerKey pk =>
    by_cases h : s.committedKey.isNone <;>
      simp only [fpoprfOnBackdoor, fpoprfCorruptServerFn, csView, POPRFState.toStatus, h,
        Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
  | deliver =>
    rcases hnf rfl with hp | hck
    · simp only [fpoprfOnBackdoor, fpoprfCorruptServerFn, csView, POPRFState.toStatus, hp,
        Option.map_none, Option.isSome_none, Bool.false_eq_true, false_and, ↓reduceIte,
        ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
    · cases hp : s.pending <;>
        simp only [fpoprfOnBackdoor, fpoprfCorruptServerFn, csView, POPRFState.toStatus, hp, hck,
          hsc, Option.map_none, Option.map_some, Option.isSome_none, Option.isSome_some,
          Bool.false_eq_true, and_false, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map,
          PMF.pure_bind]
  | offlineEval info inp =>
    cases hck : s.committedKey with
    | none =>
      simp only [fpoprfOnBackdoor, fpoprfCorruptServerFn, csView, POPRFState.toStatus, hck, hsc,
        ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
    | some pk =>
      simp only [fpoprfOnBackdoor, hck, hsc, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.bind_map, PMF.map_bind, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      rw [evalTable_bind_csView outBits _ s fun y =>
        (Sum.inr (POPRFBackR.evalResult (some y)) :
          RoutedNetR (POPRFOutput Param) (POPRFBackR Param))]
      simp only [fpoprfCorruptServerFn, csView, POPRFState.toStatus, hck]
  | offlineEvalForKey pk info inp =>
    simp only [fpoprfOnBackdoor, hsc, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_map, PMF.map_bind, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    rw [evalTable_bind_csView outBits _ s fun y =>
      (Sum.inr (POPRFBackR.evalResult (some y)) :
        RoutedNetR (POPRFOutput Param) (POPRFBackR Param))]
    rfl

private theorem csStep_deliver_fire {Param β : Type} (gen : ℕ → ProbComp Param)
    (outBits : ℕ → ℕ) (κ : ℕ) (s : POPRFState Param) (hsc : s.serverCorrupt = true)
    {pend : POPRFPending} (hp : s.pending = some pend) {pk : List Bool}
    (hck : s.committedKey = some pk)
    (G : RoutedNetR (POPRFOutput Param) (POPRFBackR Param) →
      POPRFStatus Param × POPRFTableCache → PMF β)
    (hG : ∀ r st (c : POPRFTableCache) (shadow : List POPRFTableKey),
      (Cslib.RandomOracle.answerList (fpoprfTableDist outBits s.secParam) shadow c).bind
        (fun c' => G r (st, c')) = G r (st, c)) :
    (csStep gen outBits κ (.inr .deliver) s).bind (fun p => G p.1 (csView p.2)) =
      (fpoprfCorruptServerFn outBits s.secParam (.inr .deliver) (csView s)).bind
        fun p => G p.1 p.2 := by
  rw [csStep_inr]
  simp only [fpoprfOnBackdoor, fpoprfCorruptServerFn, csView, hp, hck, hsc, ↓reduceIte,
    POPRFState.toStatus, Option.map_some, Option.isSome_some, and_self, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_map, PMF.map_bind, PMF.bind_bind, PMF.pure_bind,
    Function.comp_def]
  rw [eval_evalTable_eq_map, PMF.bind_map]
  have hshadow := hG (.inr (.status { s.toStatus with pendingInfo := none }))
    { s.toStatus with pendingInfo := none } (RandomOracle.ofList s.table)
    [{ keyTag := some pk, info := pend.info, input := pend.input }]
  rw [Cslib.RandomOracle.answerList_cons, show Cslib.RandomOracle.answerList
    (fpoprfTableDist outBits s.secParam) [] = PMF.pure from funext fun _ => rfl] at hshadow
  rw [← RandomOracle.memoize_map_ofList, PMF.bind_map] at hshadow
  simp only [PMF.bind_bind, PMF.pure_bind, Function.comp_def, POPRFState.toStatus, hck]
    at hshadow
  exact hshadow

/-- **Corrupted-server view (`C = {0}`):** executions against `fpoprf` depend on the state only
through `s.secParam`, the public status `s.toStatus` (which exposes the pending request's public
`info`, never its private input), and the lazy table. -/
public theorem eval_fst_runFrom_fpoprf_corruptServer {Param α : Type}
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ) (κ : ℕ)
    (prog : ProbOracleComp (netSpec
      (RoutedNetQ 2 POPRFInput POPRFBackQ) (RoutedNetR (POPRFOutput Param) (POPRFBackR Param))) α)
    (s : POPRFState Param) (hsc : s.serverCorrupt = true) :
    (Machine.closeEval
      ((corruptRouter ({0} : Finset (Fin 2)) ((fpoprf gen outBits).toProtocol κ {0})).runFrom
        (liftNet prog) s)).map Prod.fst =
      (ProbOracleComp.runWith (fpoprfCorruptServerFn outBits s.secParam) prog
        (s.toStatus, RandomOracle.ofList s.table)).map Prod.fst := by
  rw [closeEval_runFrom_liftNet
    (corruptRouter ({0} : Finset (Fin 2)) ((fpoprf gen outBits).toProtocol κ {0})) prog s]
  change (ProbOracleComp.runWith (csStep gen outBits κ) prog s).map Prod.fst =
    (ProbOracleComp.runWith (fpoprfCorruptServerFn outBits s.secParam) prog (csView s)).map
      Prod.fst
  have hinv : CSInv s.secParam s := ⟨rfl, hsc⟩
  clear hsc
  generalize s.secParam = κ₀ at hinv ⊢
  induction prog using ProbOracleComp.induction generalizing s with
  | pure a =>
    rw [ProbOracleComp.runWith_pure, ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_map]
  | sample_bind n k ih =>
    simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    exact congrArg (PMF.bind _) (funext fun i => ih i s hinv)
  | query_bind rq k ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
    refine Eq.trans (PMF.bind_congr_on_support _ _
      (fun p => (ProbOracleComp.runWith (fpoprfCorruptServerFn outBits κ₀) (k p.1)
        (csView p.2)).map Prod.fst) fun p hp =>
          ih p.1 p.2 (csStep_mem_support gen outBits κ κ₀ rq s hinv p hp)) ?_
    obtain ⟨rfl, hsc'⟩ := hinv
    by_cases hfire : rq = .inr .deliver ∧ s.pending.isSome ∧ s.committedKey.isSome
    · obtain ⟨rfl, hps, hcks⟩ := hfire
      obtain ⟨pend, hp⟩ := Option.isSome_iff_exists.mp hps
      obtain ⟨pk, hck⟩ := Option.isSome_iff_exists.mp hcks
      exact csStep_deliver_fire gen outBits κ s hsc' hp hck
        (fun r st => (ProbOracleComp.runWith (fpoprfCorruptServerFn outBits s.secParam) (k r)
          st).map Prod.fst)
        fun r st c shadow =>
          answerList_runWith_fpoprfCorruptServerFn outBits s.secParam shadow (k r) st c
    · have hview : fpoprfCorruptServerFn outBits s.secParam rq (csView s) =
          (csStep gen outBits κ rq s).bind (fun p => PMF.pure (p.1, csView p.2)) := by
        rcases rq with ⟨i, x⟩ | bq
        · exact (csStep_inl_view gen outBits κ s i x).symm
        · refine (csStep_inr_view gen outBits κ s hsc' bq fun hbq => ?_).symm
          subst hbq
          cases hp : s.pending <;> cases hck : s.committedKey <;> simp_all
      rw [hview, PMF.bind_bind]
      exact congrArg (PMF.bind _) (funext fun p => by rw [PMF.pure_bind])

end Cslib.Crypto.Protocols.UC.POPRF
