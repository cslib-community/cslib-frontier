/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.OPRF
public import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.RandomOracle.AnswerList

/-!
# Plain-Model Two-Message OPRF Schemes and Corrupted-Server `foprf` View

This module defines `PlainOPRFScheme`, its two-party UC compilation `PlainOPRFScheme.toProtocol`,
call-budget preservation `PlainOPRFScheme.toProtocol_polyBounded`, and the corrupted-server (`C =
{0}`) input-independent view theorem `eval_fst_runFrom_foprf_corruptServer` for `foprf`.

## Main definitions

* `OPRFKey`, `PlainOPRFNetQ`, `PlainOPRFNetR`, `PlainOPRFServerState`, `PlainOPRFClientState`,
  `PlainOPRFSim`, `PlainOPRFScheme`, `foprfCorruptServerFn`: plain-model two-message OPRF
  interfaces and corrupted-server view helper in namespace `Cslib.Crypto.Protocols.UC.OPRF`.

## Main results

* `PlainOPRFScheme.toProtocol_polyBounded`: polynomial call budget `pG + pK + pE + pB + pR + pF`.
* `eval_fst_runFrom_foprf_corruptServer`: when `C = {0}`, `foprf` executions depend on `s.pending`
  only via `s.pending.isSome`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.OPRF

open Polynomial Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

/-! ### Plain-model two-message OPRF schemes -/

/-- Key type `(keyTag, input)` indexing `foprf`'s lazy table. -/
abbrev OPRFKey : Type := Option (List Bool) × List Bool

/-- Network queries of a two-message plain-model OPRF protocol (server `0`, client `1`). -/
inductive PlainOPRFNetQ (BlindedMsg RespMsg : Type) : Type
  /-- Read the honest client's posted blinded message, if any. -/
  | readBlinded
  /-- Deliver blinded message `m` to server `0`. -/
  | deliverToServer (m : BlindedMsg)
  /-- Read the honest server's posted response message, if any. -/
  | readResponse
  /-- Deliver server response `r` to client `1`. -/
  | deliverToClient (r : RespMsg)
  deriving DecidableEq, Repr

/-- Network replies of a two-message plain-model OPRF protocol. -/
inductive PlainOPRFNetR (BlindedMsg RespMsg : Type) : Type
  /-- Currently posted blinded message from client `1`. -/
  | blindedMsg (m : Option BlindedMsg)
  /-- Currently posted response message from server `0`. -/
  | responseMsg (r : Option RespMsg)
  /-- Delivery acknowledgement. -/
  | ack
  deriving DecidableEq, Repr

/-- Local state of server `0` in a two-message plain-model OPRF protocol. -/
structure PlainOPRFServerState (Param KeyState RespMsg : Type) : Type where
  /-- Public parameter. -/ param : Param
  /-- Private key state. -/ sk : KeyState
  /-- Tickets authorized by `allow`. -/ allowed : ℕ := 0
  /-- Tickets consumed by `deliverToServer`. -/ used : ℕ := 0
  /-- Posted response awaiting delivery. -/ resp : Option RespMsg := none
  deriving DecidableEq, Repr

/-- Local state of client `1` in a two-message plain-model OPRF protocol. -/
structure PlainOPRFClientState (ClientState BlindedMsg : Type) : Type where
  /-- Active pending session `(blindedMsg, clientState)`. -/
  pending : Option (BlindedMsg × ClientState) := none
  /-- Most recently finalized output ready for `poll`. -/ ready : Option ℕ := none
  deriving DecidableEq, Repr

/-- Dummy-adversary simulator interface for a plain-model two-message OPRF against `foprf`. -/
abbrev PlainOPRFSim (Param BlindedMsg RespMsg : Type) : Type 1 :=
  Adversary 2
    (RoutedNetQ 2 OPRFInput (PlainOPRFNetQ BlindedMsg RespMsg))
    (RoutedNetR (OPRFOutput Param) (PlainOPRFNetR BlindedMsg RespMsg))
    (RoutedNetQ 2 OPRFInput OPRFBackQ)
    (RoutedNetR (OPRFOutput Param) (OPRFBackR Param))

/-- Two-message plain-model OPRF protocol (no programmable RO or trapdoor in `gen`; pure plain
model is `Param := Unit`, `gen := fun _ => pure ()`). -/
structure PlainOPRFScheme (Param KeyState ClientState BlindedMsg RespMsg : Type) : Type where
  /-- Public-parameter sampler shared with `foprf`. -/ gen : ℕ → ProbComp Param
  /-- Server key generation. -/ keygen : ℕ → Param → ProbComp KeyState
  /-- Direct server evaluation on `x`. -/ serverEval : ℕ → Param → KeyState → List Bool → ProbComp ℕ
  /-- Client blinding step. -/ blind : ℕ → Param → List Bool → ProbComp (BlindedMsg × ClientState)
  /-- Blinded response. -/ serverResp : ℕ → Param → KeyState → BlindedMsg → ProbComp RespMsg
  /-- Finalization. -/ finalize : ℕ → Param → ClientState → RespMsg → ProbComp (Option ℕ)

namespace PlainOPRFScheme

variable {Param KeyState ClientState BlindedMsg RespMsg : Type}

/-- Polynomial call budgets for all six algorithms of a `PlainOPRFScheme`. -/
structure IsPolyBounded (scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (pG pK pE pB pR pF : Polynomial ℕ) : Prop where
  /-- `gen`. -/ gen : ∀ κ, (scheme.gen κ).IsQueryBounded (pG.eval κ)
  /-- `keygen`. -/ keygen : ∀ κ p, (scheme.keygen κ p).IsQueryBounded (pK.eval κ)
  /-- `serverEval`. -/ serverEval : ∀ κ p sk x, (scheme.serverEval κ p sk x).IsQueryBounded
    (pE.eval κ)
  /-- `blind`. -/ blind : ∀ κ p x, (scheme.blind κ p x).IsQueryBounded (pB.eval κ)
  /-- `serverResp`. -/ serverResp : ∀ κ p sk m, (scheme.serverResp κ p sk m).IsQueryBounded
    (pR.eval κ)
  /-- `finalize`. -/ finalize : ∀ κ p st r, (scheme.finalize κ p st r).IsQueryBounded (pF.eval κ)

/-- Standalone correctness experiment for input `x` at security parameter `kappa`. -/
@[expose] noncomputable def correctGame
    (scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (κ : ℕ) (x : List Bool) : Game :=
  ProbComp.eval do
    let p ← scheme.gen κ
    let sk ← scheme.keygen κ p
    let (m₁, st₁) ← scheme.blind κ p x
    let m₂ ← scheme.serverResp κ p sk m₁
    let y ← scheme.finalize κ p st₁ m₂
    match y with
    | some v =>
      let vs ← scheme.serverEval κ p sk x
      return decide (v = vs)
    | none => return false

/-- Probability that an honest evaluation on `x` matches `scheme.serverEval` at `kappa`. -/
@[expose] noncomputable def correctProb
    (scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (κ : ℕ) (x : List Bool) : ℝ≥0 :=
  Game.succProbability (scheme.correctGame κ x)

/-- Perfect correctness: honest evaluation agrees with `serverEval` with probability `1`. -/
@[expose] def PerfectlyCorrect
    (scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg) : Prop :=
  ∀ κ x, scheme.correctProb κ x = 1

/-- Compile a `PlainOPRFScheme` into a two-party UC `Protocol` with static corruptions. -/
@[expose] def toProtocol [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    (scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg) :
    Protocol 2 OPRFInput (OPRFOutput Param)
      (PlainOPRFNetQ BlindedMsg RespMsg) (PlainOPRFNetR BlindedMsg RespMsg) := fun κ C => {
  State := PlainOPRFServerState Param KeyState RespMsg ×
    PlainOPRFClientState ClientState BlindedMsg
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
        | .allow =>
          if (0 : Fin 2) ∈ C then pure (none, s)
          else pure (none, ({ s.1 with allowed := s.1.allowed + 1 }, s.2))
        | .serverEval inp =>
          if (0 : Fin 2) ∈ C then pure (none, s)
          else do
            let y ← ProbOracleComp.sample (scheme.serverEval κ s.1.param s.1.sk inp)
            return (some (.value y), s)
        | .eval _ | .poll => pure (none, s)
      else
        if (1 : Fin 2) ∈ C then pure (none, s)
        else match x with
          | .params => pure (some (.params s.1.param), s)
          | .eval inp => match s.2.pending with
            | none => do
              let (m, st) ← ProbOracleComp.sample (scheme.blind κ s.1.param inp)
              return (none, (s.1, { pending := some (m, st), ready := none }))
            | some _ => pure (none, s)
          | .poll => pure (s.2.ready.map .value, s)
          | .serverEval _ | .allow => pure (none, s)
    | .inr .readBlinded => pure (.blindedMsg (s.2.pending.map Prod.fst), s)
    | .inr (.deliverToServer m) =>
      if s.1.used < s.1.allowed ∧
          ((1 : Fin 2) ∈ C ∨ (s.1.resp.isNone ∧ s.2.pending.map Prod.fst = some m)) then do
        let r ← ProbOracleComp.sample (scheme.serverResp κ s.1.param s.1.sk m)
        return (.ack, ({ s.1 with used := s.1.used + 1, resp := some r }, s.2))
      else pure (.ack, s)
    | .inr .readResponse => pure (.responseMsg s.1.resp, s)
    | .inr (.deliverToClient r) => match s.2.pending with
      | some (_, st) =>
        if (0 : Fin 2) ∈ C ∨ s.1.resp = some r then do
          let y ← ProbOracleComp.sample (scheme.finalize κ s.1.param st r)
          let s₁' := if (0 : Fin 2) ∈ C then s.1 else { s.1 with resp := none }
          return (.ack, (s₁', { pending := none, ready := y }))
        else pure (.ack, s)
      | none => pure (.ack, s) }

/-- If `scheme` has polynomial call budgets, `scheme.toProtocol` has budget `pG+pK+pE+pB+pR+pF`. -/
theorem toProtocol_polyBounded [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    {scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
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
        | exact (Machine.isQueryBounded_sample (h.serverEval κ _ _ _)).bind_pure.mono (by omega)
        | exact .pure _ _
    · by_cases h1 : (1 : Fin 2) ∈ C <;> [skip; cases x] <;>
        simp only [toProtocol, StateT.run, h10, h1, ↓reduceIte] <;>
        first
        | (cases s₂.pending with
            | none =>
              exact (Machine.isQueryBounded_sample (h.blind κ _ _)).bind_pure.mono (by omega)
            | some _ => exact .pure _ _)
        | exact .pure _ _
  · cases netQ with
    | readBlinded | readResponse => exact .pure _ _
    | deliverToServer m =>
      simp only [toProtocol, StateT.run]; split_ifs
      · exact (Machine.isQueryBounded_sample (h.serverResp κ _ _ m)).bind_pure.mono (by omega)
      · exact .pure _ _
    | deliverToClient r =>
      simp only [toProtocol, StateT.run]; cases s₂.pending with
      | none => exact .pure _ _
      | some p =>
        by_cases hcond : (0 : Fin 2) ∈ C ∨ s₁.resp = some r
        · simp only [hcond, ↓reduceIte]
          exact (Machine.isQueryBounded_sample (h.finalize κ _ p.2 r)).bind_pure.mono (by omega)
        · simp only [hcond, ↓reduceIte]; exact .pure _ _

end PlainOPRFScheme

/-! ### Corrupted-server input hiding (`C = {0}`) -/

private noncomputable def foprfTableDist (outBits : ℕ → ℕ) (secParam : ℕ) : OPRFKey → PMF ℕ :=
  fun _ => (dyadicSample outBits secParam).eval

/-- Input-independent handler for `corruptRouter {0} (foprf.toProtocol kappa {0})`. -/
noncomputable def foprfCorruptServerFn {Param : Type}
    (outBits : ℕ → ℕ) (secParam : ℕ) (param : Param)
    (q : RoutedNetQ 2 OPRFInput OPRFBackQ)
    (st : ℕ × Bool × RandomOracle.Cache (fun _ : OPRFKey => ℕ)) :
    PMF (RoutedNetR (OPRFOutput Param) (OPRFBackR Param) ×
      (ℕ × Bool × RandomOracle.Cache (fun _ : OPRFKey => ℕ))) :=
  let (allowed, pending, cache) := st
  match q with
  | .inl (i, x) =>
    if i = 0 then
      match x with
      | .params => PMF.pure (.inl (some (.params param)), st)
      | .allow => PMF.pure (.inl none, (allowed + 1, pending, cache))
      | .serverEval inp =>
        (RandomOracle.answer (foprfTableDist outBits secParam) (none, inp) cache).map
          fun (y, cache') => (.inl (some (.value y)), (allowed, pending, cache'))
      | .eval _ | .poll => PMF.pure (.inl none, st)
    else PMF.pure (.inl none, st)
  | .inr .status =>
    PMF.pure (.inr (.status { param := param, allowed := allowed, pending := pending }), st)
  | .inr (.deliver _) =>
    PMF.pure (.inr (.status { param := param, allowed := allowed, pending := false }),
      (allowed, false, cache))
  | .inr (.offlineEval tag inp) =>
    (RandomOracle.answer (foprfTableDist outBits secParam) (some tag, inp) cache).map
      fun (y, cache') => (.inr (.evalResult (some y)), (allowed, pending, cache'))

private theorem answerList_runWith_foprfCorruptServerFn {Param α : Type}
    (outBits : ℕ → ℕ) (secParam : ℕ) (param : Param)
    (shadow : List OPRFKey) (prog : ProbOracleComp (netSpec
      (RoutedNetQ 2 OPRFInput OPRFBackQ) (RoutedNetR (OPRFOutput Param) (OPRFBackR Param))) α)
    (allowed : ℕ) (pending : Bool) (cache : Cslib.RandomOracle.Cache (fun _ : OPRFKey => ℕ)) :
    (Cslib.RandomOracle.answerList (foprfTableDist outBits secParam) shadow cache).bind (fun c' =>
      (ProbOracleComp.runWith (foprfCorruptServerFn outBits secParam param) prog
        (allowed, pending, c')).map Prod.fst) =
      (ProbOracleComp.runWith (foprfCorruptServerFn outBits secParam param) prog
        (allowed, pending, cache)).map Prod.fst := by
  induction prog using ProbOracleComp.induction generalizing allowed pending cache with
  | pure a => simp [ProbOracleComp.runWith_pure]
  | sample_bind _ _ ih =>
    simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind]; rw [PMF.bind_comm]
    exact congrArg (PMF.bind _) (funext fun i => ih i allowed pending cache)
  | query_bind rq k ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
    have hstep : ∀ (key : OPRFKey)
        (f : ℕ → RoutedNetR (OPRFOutput Param) (OPRFBackR Param)),
        (Cslib.RandomOracle.answerList (foprfTableDist outBits secParam) shadow cache).bind
          (fun c' => ((RandomOracle.answer (foprfTableDist outBits secParam) key c').map
            fun (y, c₁) => (f y, (allowed, pending, c₁))).bind fun (r, st') =>
              (ProbOracleComp.runWith (foprfCorruptServerFn outBits secParam param) (k r)
                st').map Prod.fst) =
        ((RandomOracle.answer (foprfTableDist outBits secParam) key cache).map
          fun (y, c₁) => (f y, (allowed, pending, c₁))).bind fun (r, st') =>
            (ProbOracleComp.runWith (foprfCorruptServerFn outBits secParam param) (k r)
              st').map Prod.fst := by
      intro key f
      have hc := Cslib.RandomOracle.answerList_bind_answer
        (foprfTableDist outBits secParam) shadow key cache
      simp only [PMF.bind_map, Function.comp_def]
      rw [← PMF.bind_bind, hc, PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨v, c₁⟩ => ?_)
      rw [PMF.bind_map]
      exact ih (f v) allowed pending c₁
    rcases rq with ⟨i, x⟩ | bq
    · by_cases hi : i = 0
      · subst hi; cases x
        case serverEval inp =>
          simpa only [foprfCorruptServerFn, ↓reduceIte] using
            hstep (none, inp) (fun y => .inl (some (.value y)))
        all_goals simp only [foprfCorruptServerFn, ↓reduceIte, PMF.pure_bind]; exact ih _ _ _ cache
      · simp only [foprfCorruptServerFn, hi, ↓reduceIte, PMF.pure_bind]; exact ih _ _ _ cache
    · cases bq
      case offlineEval tag inp =>
        simpa only [foprfCorruptServerFn] using
          hstep (some tag, inp) (fun y => .inr (.evalResult (some y)))
      all_goals simp only [foprfCorruptServerFn, PMF.pure_bind]; exact ih _ _ _ cache

private theorem eval_evalTable_eq_map {Param : Type} (outBits : ℕ → ℕ)
    (key : OPRFKey) (s : OPRFState Param) :
    (evalTable outBits key s).eval = (memoize (foprfTableDist outBits s.secParam) key s.table).map
        fun (y, tbl') => (y, { s with table := tbl' }) := by
  cases hlu : s.table.lookup key <;>
    simp [evalTable, evalRandomOracleOn, evalRandomOracle, memoize, hlu, foprfTableDist,
      ProbComp.eval_pure, StateT.run, PMF.map, Function.comp_def]

/-- When `key` is absent from `s.table`, `evalTable` yields `dyadicSample outBits s.secParam`. -/
theorem eval_evalTable_fst_of_none {Param : Type} (outBits : ℕ → ℕ)
    (key : OPRFKey) {s : OPRFState Param} (hlu : s.table.lookup key = none) :
    (evalTable outBits key s).eval.map Prod.fst = (dyadicSample outBits s.secParam).eval := by
  rw [eval_evalTable_eq_map, memoize_of_none _ _ _ hlu, PMF.map_comp]
  change PMF.map _ ((foprfTableDist outBits s.secParam key).bind fun v =>
    PMF.pure (v, (key, v) :: s.table)) = _
  simp [Function.comp_def, foprfTableDist, PMF.map_bind, PMF.pure_map]

private theorem closeEval_evalTable_map_ofList {Param : Type} (outBits : ℕ → ℕ)
    (key : OPRFKey) (s : OPRFState Param) :
    ((evalTable outBits key s).eval).map (fun (y, s') => (y, RandomOracle.ofList s'.table)) =
      RandomOracle.answer (foprfTableDist outBits s.secParam) key
        (RandomOracle.ofList s.table) := by
  rw [eval_evalTable_eq_map, PMF.map_comp]
  exact RandomOracle.memoize_map_ofList (foprfTableDist outBits s.secParam) key s.table

private theorem foprf_corruptServer_evalTable_bind {Param α : Type} (outBits : ℕ → ℕ)
    (key : OPRFKey) (s : OPRFState Param)
    (step : ℕ × OPRFState Param → PMF α)
    (rhs : ℕ × RandomOracle.Cache (fun _ : OPRFKey => ℕ) → PMF α)
    (h : ∀ y tbl, step (y, { s with table := tbl }) = rhs (y, RandomOracle.ofList tbl)) :
    ((evalTable outBits key s).eval.bind step) =
      (RandomOracle.answer (foprfTableDist outBits s.secParam) key
        (RandomOracle.ofList s.table)).bind rhs := by
  rw [eval_evalTable_eq_map, PMF.bind_map, ← RandomOracle.memoize_map_ofList
    (foprfTableDist outBits s.secParam) key s.table, PMF.bind_map]
  exact congrArg (PMF.bind _) (funext fun ⟨y, tbl⟩ => h y tbl)

private theorem corruptRouter_foprf_corruptServer_inl {Param : Type}
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ) (κ : ℕ) (s : OPRFState Param)
    (i : Fin 2) (x : OPRFInput) :
    Machine.closeEval
      (((corruptRouter {0} ((foprf gen outBits).toProtocol κ {0})).handle
        (.inr (.inl (i, x)))).run s) =
      if i ∈ ({0} : Finset (Fin 2)) then
        (foprfOnInput outBits i x s).eval.map fun (r, s') => (.inl r, s')
      else PMF.pure (.inl none, s) := by
  by_cases hi : i ∈ ({0} : Finset (Fin 2))
  · simp only [corruptRouter, routeNet, hi, ↓reduceIte, IdealFunctionality.toProtocol, foprf,
      StateT.run_map, Machine.closeEval_map]
    dsimp only [StateT.run]; rw [Machine.closeEval_sample]
  · simp only [corruptRouter, routeNet, hi, ↓reduceIte]; rfl

private theorem corruptRouter_foprf_corruptServer_inr {Param : Type}
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ) (κ : ℕ) (s : OPRFState Param) (bq : OPRFBackQ) :
    Machine.closeEval
      (((corruptRouter {0} ((foprf gen outBits).toProtocol κ {0})).handle
        (.inr (.inr bq))).run s) =
      (foprfOnBackdoor outBits bq s).eval.map fun (r, s') => (.inr r, s') := by
  simp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, foprf,
    StateT.run_map, Machine.closeEval_map]
  dsimp only [StateT.run]; rw [Machine.closeEval_sample]

private theorem foprf_corruptServer_step_inl {Param α : Type}
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ) (κ : ℕ)
    (s : OPRFState Param) (hsc : s.serverCorrupt = true) (hcc : s.clientCorrupt = false)
    (i : Fin 2) (x : OPRFInput)
    (cont : RoutedNetR (OPRFOutput Param) (OPRFBackR Param) → ProbOracleComp
      (netSpec (RoutedNetQ 2 OPRFInput OPRFBackQ)
        (RoutedNetR (OPRFOutput Param) (OPRFBackR Param))) α)
    (ih : ∀ r s', s'.serverCorrupt = true → s'.clientCorrupt = false →
      s'.secParam = s.secParam → s'.param = s.param →
      (ProbOracleComp.runWith (fun q' t => Machine.closeEval
        (((corruptRouter {0} ((foprf gen outBits).toProtocol κ {0})).handle (.inr q')).run t))
        (cont r) s').map Prod.fst =
      (ProbOracleComp.runWith (foprfCorruptServerFn outBits s.secParam s.param) (cont r)
        (s'.allowed, s'.pending.isSome, RandomOracle.ofList s'.table)).map Prod.fst) :
    ((Machine.closeEval (((corruptRouter {0} ((foprf gen outBits).toProtocol κ {0})).handle
        (.inr (.inl (i, x)))).run s)).bind fun (r, s') => ProbOracleComp.runWith
      (fun q' t => Machine.closeEval
        (((corruptRouter {0} ((foprf gen outBits).toProtocol κ {0})).handle (.inr q')).run t))
      (cont r) s').map Prod.fst =
    ((foprfCorruptServerFn outBits s.secParam s.param (.inl (i, x))
        (s.allowed, s.pending.isSome, RandomOracle.ofList s.table)).bind fun (r, st') =>
      ProbOracleComp.runWith (foprfCorruptServerFn outBits s.secParam s.param)
        (cont r) st').map Prod.fst := by
  rw [corruptRouter_foprf_corruptServer_inl]
  by_cases hi : i = 0
  · subst hi; have hmem0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := Finset.mem_singleton_self 0
    simp only [hmem0, ↓reduceIte]
    cases x
    case serverEval inp =>
      simp only [foprfOnInput, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
        PMF.pure_map, foprfCorruptServerFn, PMF.bind_map, Function.comp_def]
      rw [← closeEval_evalTable_map_ofList outBits (none, inp) s, eval_evalTable_eq_map]
      simp only [PMF.map_comp, PMF.bind_map, Function.comp_def]
      refine Eq.trans ?_ (congrArg (PMF.bind _) (funext fun x =>
        ih (.inl (some (.value x.1))) { s with table := x.2 } hsc hcc rfl rfl))
      exact (congrArg (PMF.map Prod.fst) ((PMF.bind_bind _ _ _).trans
        (congrArg (PMF.bind _) (funext fun _ => PMF.pure_bind _ _)))).trans (PMF.map_bind _ _ _)
    all_goals
      simp only [foprfOnInput, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, foprfCorruptServerFn]
      refine (congrArg (PMF.map Prod.fst) (PMF.pure_bind _ _)).trans ?_
      rw [PMF.pure_bind]; exact ih _ _ hsc hcc rfl rfl
  · have hni : i ∉ ({0} : Finset (Fin 2)) := by simp [hi]
    simp only [hni, ↓reduceIte, foprfCorruptServerFn, hi]
    refine (congrArg (PMF.map Prod.fst) (PMF.pure_bind _ _)).trans ?_
    rw [PMF.pure_bind]; exact ih _ _ hsc hcc rfl rfl

private theorem foprf_corruptServer_step_inr {Param α : Type}
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ) (κ : ℕ)
    (s : OPRFState Param) (hsc : s.serverCorrupt = true) (hcc : s.clientCorrupt = false)
    (bq : OPRFBackQ)
    (cont : RoutedNetR (OPRFOutput Param) (OPRFBackR Param) → ProbOracleComp
      (netSpec (RoutedNetQ 2 OPRFInput OPRFBackQ)
        (RoutedNetR (OPRFOutput Param) (OPRFBackR Param))) α)
    (ih : ∀ r s', s'.serverCorrupt = true → s'.clientCorrupt = false →
      s'.secParam = s.secParam → s'.param = s.param →
      (ProbOracleComp.runWith (fun q' t => Machine.closeEval
        (((corruptRouter {0} ((foprf gen outBits).toProtocol κ {0})).handle (.inr q')).run t))
        (cont r) s').map Prod.fst =
      (ProbOracleComp.runWith (foprfCorruptServerFn outBits s.secParam s.param) (cont r)
        (s'.allowed, s'.pending.isSome, RandomOracle.ofList s'.table)).map Prod.fst) :
    ((Machine.closeEval (((corruptRouter {0} ((foprf gen outBits).toProtocol κ {0})).handle
        (.inr (.inr bq))).run s)).bind fun (r, s') => ProbOracleComp.runWith
      (fun q' t => Machine.closeEval
        (((corruptRouter {0} ((foprf gen outBits).toProtocol κ {0})).handle (.inr q')).run t))
      (cont r) s').map Prod.fst =
    ((foprfCorruptServerFn outBits s.secParam s.param (.inr bq)
        (s.allowed, s.pending.isSome, RandomOracle.ofList s.table)).bind fun (r, st') =>
      ProbOracleComp.runWith (foprfCorruptServerFn outBits s.secParam s.param)
        (cont r) st').map Prod.fst := by
  rw [corruptRouter_foprf_corruptServer_inr]
  cases bq with
  | status =>
    simp only [foprfOnBackdoor, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
      foprfCorruptServerFn, OPRFState.toStatus]
    exact ih _ _ hsc hcc rfl rfl
  | deliver tag =>
    cases hp : s.pending with
    | none =>
      simp only [foprfOnBackdoor, hp, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
        foprfCorruptServerFn, OPRFState.toStatus, Option.isSome_none]
      have h := ih (.inr (.status { param := s.param, allowed := s.allowed, pending := false }))
        s hsc hcc rfl rfl
      rwa [hp, Option.isSome_none] at h
    | some inp =>
      simp only [foprfOnBackdoor, hp, hsc, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind,
        foprfCorruptServerFn, OPRFState.toStatus]
      have hsh := answerList_runWith_foprfCorruptServerFn outBits s.secParam s.param
        [(some (tag.getD []), inp)]
        (cont (.inr (.status { param := s.param, allowed := s.allowed, pending := false })))
        s.allowed false (RandomOracle.ofList s.table)
      rw [Cslib.RandomOracle.answerList_cons, show Cslib.RandomOracle.answerList
        (foprfTableDist outBits s.secParam) [] = PMF.pure from funext fun _ => rfl] at hsh
      rw [← hsh, ← closeEval_evalTable_map_ofList outBits (some (tag.getD []), inp)
        { s with pending := none }]
      simp only [eval_evalTable_eq_map, PMF.bind_bind, PMF.pure_bind, PMF.bind_map,
        Function.comp_def]
      rw [show (none : Option (List Bool)).isSome = false from rfl]
      refine congrArg (PMF.bind _) (funext fun x => ?_)
      simpa only [hsc, Option.isSome_none] using ih
        (.inr (.status { param := s.param, allowed := s.allowed, pending := false }))
        { s with pending := none, ready := some x.1, table := x.2 } hsc hcc rfl rfl
  | offlineEval tag inp =>
    simp only [foprfOnBackdoor, hsc, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind, foprfCorruptServerFn,
      PMF.bind_map, Function.comp_def]
    refine foprf_corruptServer_evalTable_bind outBits (some tag, inp) s
      (fun a => PMF.map Prod.fst (ProbOracleComp.runWith
        (fun q' t => Machine.closeEval (((corruptRouter {0}
          ((foprf gen outBits).toProtocol κ {0})).handle (.inr q')).run t))
        (cont (.inr (.evalResult (some a.1)))) a.2))
      (fun a => PMF.map Prod.fst (ProbOracleComp.runWith
        (foprfCorruptServerFn outBits s.secParam s.param)
        (cont (.inr (.evalResult (some a.1)))) (s.allowed, s.pending.isSome, a.2)))
      fun y tbl => ih (.inr (.evalResult (some y))) { s with table := tbl } hsc hcc rfl rfl

/-- **Corrupted-server view (`C = {0}`):** depends on `s.pending` only via `s.pending.isSome`. -/
theorem eval_fst_runFrom_foprf_corruptServer {Param α : Type}
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ) (κ : ℕ)
    (prog : ProbOracleComp (netSpec
      (RoutedNetQ 2 OPRFInput OPRFBackQ) (RoutedNetR (OPRFOutput Param) (OPRFBackR Param))) α)
    (s : OPRFState Param) (hsc : s.serverCorrupt = true) (hcc : s.clientCorrupt = false) :
    (Machine.closeEval
      ((corruptRouter ({0} : Finset (Fin 2)) ((foprf gen outBits).toProtocol κ {0})).runFrom
        (liftNet prog) s)).map Prod.fst =
      (ProbOracleComp.runWith (foprfCorruptServerFn outBits s.secParam s.param) prog
        (s.allowed, s.pending.isSome, RandomOracle.ofList s.table)).map Prod.fst := by
  rw [closeEval_runFrom_liftNet
    (corruptRouter ({0} : Finset (Fin 2)) ((foprf gen outBits).toProtocol κ {0})) prog s]
  let step : (q : RoutedNetQ 2 OPRFInput OPRFBackQ) → OPRFState Param →
      PMF (RoutedNetR (OPRFOutput Param) (OPRFBackR Param) × OPRFState Param) :=
    fun q t => Machine.closeEval
      (((corruptRouter ({0} : Finset (Fin 2)) ((foprf gen outBits).toProtocol κ {0})).handle
        (.inr q)).run t)
  change (ProbOracleComp.runWith step prog s).map Prod.fst = _
  induction prog using ProbOracleComp.induction generalizing s with
  | pure a =>
    rw [ProbOracleComp.runWith_pure, ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_map]
  | sample_bind n k ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      PMF.bind_map, PMF.map_bind, Function.comp_def]
    exact congrArg (PMF.bind _) (funext fun i => ih i s hsc hcc)
  | query_bind rq k ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    have hih : ∀ r s', s'.serverCorrupt = true → s'.clientCorrupt = false →
        s'.secParam = s.secParam → s'.param = s.param →
        (ProbOracleComp.runWith (fun q' t => Machine.closeEval
          (((corruptRouter {0} ((foprf gen outBits).toProtocol κ {0})).handle (.inr q')).run t))
          (k r) s').map Prod.fst =
        (ProbOracleComp.runWith (foprfCorruptServerFn outBits s.secParam s.param) (k r)
          (s'.allowed, s'.pending.isSome, RandomOracle.ofList s'.table)).map Prod.fst :=
      fun r s' h1 h2 h3 h4 => by
        dsimp only [step] at ih; have hi := ih r s' h1 h2; rwa [h3, h4] at hi
    have hstep : ((Machine.closeEval (((corruptRouter {0}
        ((foprf gen outBits).toProtocol κ {0})).handle (.inr rq)).run s)).bind fun (r, s') =>
        ProbOracleComp.runWith (fun q' t => Machine.closeEval (((corruptRouter {0}
          ((foprf gen outBits).toProtocol κ {0})).handle (.inr q')).run t)) (k r) s').map
          Prod.fst =
      ((foprfCorruptServerFn outBits s.secParam s.param rq
          (s.allowed, s.pending.isSome, RandomOracle.ofList s.table)).bind fun (r, st') =>
        ProbOracleComp.runWith (foprfCorruptServerFn outBits s.secParam s.param)
          (k r) st').map Prod.fst := by
      rcases rq with ⟨i, x⟩ | bq
      · exact foprf_corruptServer_step_inl gen outBits κ s hsc hcc i x k hih
      · exact foprf_corruptServer_step_inr gen outBits κ s hsc hcc bq k hih
    convert hstep using 1
    exact congrArg (PMF.map Prod.fst) (congrArg (PMF.bind _) (funext fun ⟨_, _⟩ => rfl))

end Cslib.Crypto.Protocols.UC.OPRF
