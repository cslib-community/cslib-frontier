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
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.RandomOracle.AnswerList
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Plain-Model Impossibility and Extraction Trade-Off for UC OPRF

This module proves an original plain-model impossibility theorem and quantitative straight-line
extraction trade-off against the ticket-counted ideal UC OPRF functionality `foprf`
(`CslibFrontier.Crypto.Protocols.UC.Functionality.OPRF`): no two-message plain-model OPRF protocol
(no programmable random oracle, no simulator trapdoor in `gen`) with polynomial call budgets for
`blind` and `finalize` can UC-realize `foprf scheme.gen outBits` in the statistical call-bounded
model `UC.Realizes`. Non-programmable setup `gen : Nat -> ProbComp Param` is included; the pure
plain model is `Param := Unit`, `gen := fun _ => pure ()`.

## Proof overview

Fix `scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg`,
`outBits : Nat -> Nat`, and any finite input set `X : Finset (List Bool)`.

1. **Corrupted-client ticket extraction (`C = {1}`, `corruptClientEnv`):** honest server `0`
   exposes `param` and issues one ticket via `allow`. Corrupted client `1` samples
   `(m1, st1) <- blind kappa p x`, delivers `m1`, reads response `m2`, runs `finalize kappa p st1
   m2`, and compares against `serverEval x`. Real execution with `dummyAdversary` equals
   `scheme.correctProb kappa x` (`eval_exec_real_corruptClientEnv`). In the ideal world, `allowed =
   1` and `serverCorrupt = false` let any simulator `S1` query at most one `eval x'`, determining
   `simExtract outBits S1 kappa p m1 : Option (List Bool)`; missing `some x` forces a fresh
   `outBits kappa`-bit digest (`succProbability_exec_foprf_corruptClientEnv_le`).
2. **Corrupted-server input hiding (`C = {0}`, `corruptServerEnv`):** honest client `1` exposes
   `param` and receives `x`. The environment reads `m1`, runs `simExtract outBits S1 kappa p m1`,
   and tests equality with `some x`. Real execution equals `extractedGame`
   (`eval_exec_real_corruptServerEnv`). In the ideal world, `foprf` leaks only `pending.isSome`, and
   unobserved pre-sampling in `deliver` commutes with `offlineEval`/`serverEval`
   (`exec_foprf_corruptServerEnv_eq`). Since `simExtract` yields at most one input per run, the sum
   over `X` is at most `1` (`sum_succProbability_exec_foprf_corruptServerEnv_le_one`).

Combining both experiments gives `sum_{x in X} scheme.correctProb kappa x <= 1 + |X| *
2^(-outBits kappa) + err` (`sum_correctProb_le_one_add_advantage`,
`sum_correctProb_le_of_indistinguishableWithin`). For `outBits kappa >= 1`,
`X = {[], [false], [true]}` gives `5/2 < 3`, refuting perfect correctness unconditionally.

## Scope and model boundaries

- `PlainOPRFScheme` covers two-message private-coin protocols with no programmable random oracle
  and no simulator trapdoor in `gen` (so CRS-with-trapdoor and programmable-RO protocols such as
  `2HashDH` are unaffected).
- `Realizes`, `RealizesWithin`, and `EmulatesDummyWithin` are statistical and call-bounded
  (unbounded local computation, static corruptions, simulator fixed before the environment,
  receiving `C`). Computational strict-PPT impossibility and multi-round protocols remain open.

## Main definitions

* `OPRFKey`, `PlainOPRFNetQ`, `PlainOPRFNetR`, `PlainOPRFServerState`, `PlainOPRFClientState`,
  `PlainOPRFSim`, `PlainOPRFScheme`, `foprfTableDist`, `foprfCorruptServerFn`,
  `foprfExtractInitState`, `extractedInput`, `simExtractRaw`, `simExtract`,
  `idealBlindedExtractDist`, `extractedGame`, `honestOPRFEnv`, `corruptClientEnv`,
  `corruptServerEnv` (in namespace `Cslib.Crypto.Protocols.UC.OPRF`).

## Main results

* Call budgets: `PlainOPRFScheme.toProtocol_polyBounded`, `corruptRouter_foprf_isBounded`,
  `isQueryBounded_simExtractRaw`, `isQueryBounded_simExtract`, `isQueryBounded_corruptClientEnv`,
  `isQueryBounded_corruptServerEnv`, `corruptClientEnv_polyBounded`, `corruptServerEnv_polyBounded`.
* View and execution identities: `eval_fst_runFrom_foprf_corruptServer`,
  `eval_exec_honestOPRFEnv`, `eval_exec_real_corruptClientEnv`, `eval_exec_real_corruptServerEnv`,
  `exec_foprf_corruptServerEnv_eq`.
* Ideal bounds: `succProbability_exec_foprf_corruptClientEnv_le`,
  `sum_succProbability_exec_foprf_corruptServerEnv_le_one`.
* Trade-offs and impossibility: `correctProb_le_ideal_add_advantage`,
  `sum_correctProb_le_one_add_advantage`, `sum_correctProb_le_of_indistinguishableWithin`,
  `not_emulatesDummyWithin_foprf`, `not_realizesWithin_foprf`, `not_realizes_foprf`,
  `not_realizes_foprf_of_perfectlyCorrect`.

## References

* Original library formalization against `Cslib.Crypto.Protocols.UC.OPRF.foprf`; no external
  theorem statement is claimed.
-/

public section

namespace Cslib.Crypto.Protocols.UC.OPRF

open Polynomial Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal ENNReal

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
  /-- Security parameter. -/ secParam : ℕ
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
    return ({ secParam := κ, param := p, sk := sk }, {})
  handle q s :=
    match q with
    | .inl (i, x) =>
      if i = 0 then
        if (0 : Fin 2) ∈ C then pure (none, s)
        else match x with
          | .params => pure (some (.params s.1.param), s)
          | .allow => pure (none, ({ s.1 with allowed := s.1.allowed + 1 }, s.2))
          | .serverEval inp => do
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
      if s.1.used < s.1.allowed ∧ s.1.resp.isNone ∧
          ((1 : Fin 2) ∈ C ∨ s.2.pending.map Prod.fst = some m) then do
        let r ← ProbOracleComp.sample (scheme.serverResp κ s.1.param s.1.sk m)
        return (.ack, ({ s.1 with used := s.1.used + 1, resp := some r }, s.2))
      else pure (.ack, s)
    | .inr .readResponse => pure (.responseMsg s.1.resp, s)
    | .inr (.deliverToClient r) => match s.2.pending with
      | some (_, st) =>
        if (0 : Fin 2) ∈ C ∨ s.1.resp = some r then do
          let y ← ProbOracleComp.sample (scheme.finalize κ s.1.param st r)
          return (.ack, (s.1, { pending := none, ready := y }))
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
    · by_cases h0 : (0 : Fin 2) ∈ C <;> [skip; cases x] <;>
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
        dsimp only; split_ifs
        · exact (Machine.isQueryBounded_sample (h.finalize κ _ p.2 r)).bind_pure.mono (by omega)
        · exact .pure _ _

end PlainOPRFScheme

/-! ### Corrupted-server input hiding (`C = {0}`) -/

/-- Key-value distribution of `foprf`'s lazy table at `secParam`. -/
@[expose] noncomputable def foprfTableDist (outBits : ℕ → ℕ) (secParam : ℕ) : OPRFKey → PMF ℕ :=
  fun _ => (dyadicSample outBits secParam).eval

/-- Input-independent handler for `corruptRouter {0} (foprf.toProtocol kappa {0})`. -/
@[expose] noncomputable def foprfCorruptServerFn {Param : Type}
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
    rcases rq with ⟨i, x⟩ | bq
    · by_cases hi : i = 0
      · subst hi
        cases x with
        | serverEval inp =>
          have hc := Cslib.RandomOracle.answerList_bind_answer
            (foprfTableDist outBits secParam) shadow (none, inp) cache
          simp only [foprfCorruptServerFn, ↓reduceIte, PMF.bind_map, Function.comp_def]
          rw [← PMF.bind_bind, hc, PMF.bind_bind]
          refine congrArg (PMF.bind _) (funext fun ⟨v, c₁⟩ => ?_)
          rw [PMF.bind_map]
          simpa only [Function.comp_def] using ih (.inl (some (.value v))) allowed pending c₁
        | params | allow | eval _ | poll =>
          simp only [foprfCorruptServerFn, ↓reduceIte, PMF.pure_bind]; exact ih _ _ _ cache
      · simp only [foprfCorruptServerFn, hi, ↓reduceIte, PMF.pure_bind]; exact ih _ _ _ cache
    · cases bq with
      | status | deliver _ =>
        simp only [foprfCorruptServerFn, PMF.pure_bind]; exact ih _ _ _ cache
      | offlineEval tag inp =>
        have hc := Cslib.RandomOracle.answerList_bind_answer
          (foprfTableDist outBits secParam) shadow (some tag, inp) cache
        simp only [foprfCorruptServerFn, PMF.bind_map, Function.comp_def]
        rw [← PMF.bind_bind, hc, PMF.bind_bind]
        refine congrArg (PMF.bind _) (funext fun ⟨v, c₁⟩ => ?_)
        rw [PMF.bind_map]
        simpa only [Function.comp_def] using ih (.inr (.evalResult (some v))) allowed pending c₁

private theorem eval_evalTable_eq_map {Param : Type} (outBits : ℕ → ℕ)
    (key : OPRFKey) (s : OPRFState Param) :
    (evalTable outBits key s).eval = (memoize (foprfTableDist outBits s.secParam) key s.table).map
        fun (y, tbl') => (y, { s with table := tbl' }) := by
  cases hlu : s.table.lookup key <;>
    simp [evalTable, evalRandomOracleOn, evalRandomOracle, memoize, hlu, foprfTableDist,
      ProbComp.eval_pure, StateT.run, PMF.map, Function.comp_def]

private theorem closeEval_evalTable_map_ofList {Param : Type} (outBits : ℕ → ℕ)
    (key : OPRFKey) (s : OPRFState Param) :
    ((evalTable outBits key s).eval).map (fun (y, s') => (y, RandomOracle.ofList s'.table)) =
      RandomOracle.answer (foprfTableDist outBits s.secParam) key
        (RandomOracle.ofList s.table) := by
  rw [eval_evalTable_eq_map, PMF.map_comp]
  exact RandomOracle.memoize_map_ofList (foprfTableDist outBits s.secParam) key s.table

private theorem foprf_corruptServer_step_view {Param α : Type}
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ) (κ : ℕ)
    (s : OPRFState Param) (hsc : s.serverCorrupt = true) (hcc : s.clientCorrupt = false)
    (rq : RoutedNetQ 2 OPRFInput OPRFBackQ)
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
        (.inr rq)).run s)).bind fun (r, s') => ProbOracleComp.runWith
      (fun q' t => Machine.closeEval
        (((corruptRouter {0} ((foprf gen outBits).toProtocol κ {0})).handle (.inr q')).run t))
      (cont r) s').map Prod.fst =
    ((foprfCorruptServerFn outBits s.secParam s.param rq
        (s.allowed, s.pending.isSome, RandomOracle.ofList s.table)).bind fun (r, st') =>
      ProbOracleComp.runWith (foprfCorruptServerFn outBits s.secParam s.param)
        (cont r) st').map Prod.fst := by
  have htab := closeEval_evalTable_map_ofList (Param := Param) outBits
  have hmem0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := Finset.mem_singleton_self 0
  have hci : ∀ (i : Fin 2) (x : OPRFInput), Machine.closeEval
      (((corruptRouter {0} ((foprf gen outBits).toProtocol κ {0})).handle
        (.inr (.inl (i, x)))).run s) =
      if i ∈ ({0} : Finset (Fin 2)) then
        (foprfOnInput outBits i x s).eval.map fun (r, s') => (.inl r, s')
      else PMF.pure (.inl none, s) := fun i x => by
    by_cases hi : i ∈ ({0} : Finset (Fin 2))
    · simp only [corruptRouter, routeNet, hi, ↓reduceIte, IdealFunctionality.toProtocol, foprf,
        StateT.run_map, Machine.closeEval_map]
      dsimp only [StateT.run]
      rw [Machine.closeEval_sample]
    · simp only [corruptRouter, routeNet, hi, ↓reduceIte]
      rfl
  have hcb : ∀ bq, Machine.closeEval
      (((corruptRouter {0} ((foprf gen outBits).toProtocol κ {0})).handle
        (.inr (.inr bq))).run s) =
      (foprfOnBackdoor outBits bq s).eval.map fun (r, s') => (.inr r, s') := fun bq => by
    simp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, foprf,
      StateT.run_map, Machine.closeEval_map]
    dsimp only [StateT.run]
    rw [Machine.closeEval_sample]
  rcases rq with ⟨i, x⟩ | bq
  · rw [hci i x]
    by_cases hi : i = 0
    · subst hi; simp only [hmem0, ↓reduceIte]
      cases x with
      | serverEval inp =>
        simp only [foprfOnInput, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.map_bind, PMF.pure_map, foprfCorruptServerFn, PMF.bind_map, Function.comp_def]
        rw [← htab (none, inp) s, eval_evalTable_eq_map]
        simp only [PMF.map_comp, PMF.bind_map, Function.comp_def]
        refine Eq.trans ?_ (congrArg (PMF.bind _) (funext fun (x : ℕ × List (OPRFKey × ℕ)) =>
          ih (.inl (some (.value x.1))) { s with table := x.2 } hsc hcc rfl rfl))
        exact (congrArg (PMF.map Prod.fst) ((PMF.bind_bind _ _ _).trans
          (congrArg (PMF.bind _) (funext fun _ => PMF.pure_bind _ _)))).trans (PMF.map_bind _ _ _)
      | params | allow | eval _ | poll =>
        simp only [foprfOnInput, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, foprfCorruptServerFn]
        refine (congrArg (PMF.map Prod.fst) (PMF.pure_bind _ _)).trans ?_
        rw [PMF.pure_bind]; exact ih _ _ hsc hcc rfl rfl
    · have hni : i ∉ ({0} : Finset (Fin 2)) := by simp [hi]
      simp only [hni, ↓reduceIte, foprfCorruptServerFn, hi]
      refine (congrArg (PMF.map Prod.fst) (PMF.pure_bind _ _)).trans ?_
      rw [PMF.pure_bind]; exact ih _ _ hsc hcc rfl rfl
  · rw [hcb bq]
    cases bq with
    | status =>
      simp only [foprfOnBackdoor, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
        foprfCorruptServerFn, OPRFState.toStatus]; exact ih _ _ hsc hcc rfl rfl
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
        have hshadow := answerList_runWith_foprfCorruptServerFn outBits s.secParam s.param
          [(some (tag.getD []), inp)]
          (cont (.inr (.status { param := s.param, allowed := s.allowed, pending := false })))
          s.allowed false (RandomOracle.ofList s.table)
        rw [Cslib.RandomOracle.answerList_cons, show
          Cslib.RandomOracle.answerList (foprfTableDist outBits s.secParam) [] = PMF.pure from
            funext fun _ => rfl] at hshadow
        rw [← hshadow, ← htab (some (tag.getD []), inp) { s with pending := none }]
        simp only [eval_evalTable_eq_map, PMF.bind_bind, PMF.pure_bind, PMF.bind_map,
          Function.comp_def]
        rw [show (none : Option (List Bool)).isSome = false from rfl]
        exact congrArg (PMF.bind _) (funext fun (x : ℕ × List (OPRFKey × ℕ)) => by
          simpa only [hsc, Option.isSome_none] using ih
            (.inr (.status { param := s.param, allowed := s.allowed, pending := false }))
            { s with pending := none, ready := some x.1, table := x.2 } hsc hcc rfl rfl)
    | offlineEval tag inp =>
      simp only [foprfOnBackdoor, hsc, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind,
        foprfCorruptServerFn, PMF.bind_map, Function.comp_def]
      rw [← htab (some tag, inp) s, eval_evalTable_eq_map]
      simp only [PMF.bind_map, Function.comp_def]
      exact congrArg (PMF.bind _) (funext fun (x : ℕ × List (OPRFKey × ℕ)) =>
        ih (.inr (.evalResult (some x.1))) { s with table := x.2 } hsc hcc rfl rfl)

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
  have hlift := closeEval_runFrom_liftNet
    (corruptRouter ({0} : Finset (Fin 2)) ((foprf gen outBits).toProtocol κ {0})) prog s
  rw [hlift]; clear hlift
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
    have hstep := foprf_corruptServer_step_view gen outBits κ s hsc hcc rq k
      (fun r s' h1 h2 h3 h4 => by
        dsimp only [step] at ih
        have hi := ih r s' h1 h2
        rw [h3, h4] at hi
        exact hi)
    convert hstep using 1
    exact congrArg (PMF.map Prod.fst) (congrArg (PMF.bind _) (funext fun ⟨_, _⟩ => rfl))

/-! ### Straight-line extraction and corrupted-client ticket bound (`C = {1}`) -/

/-- Initial `foprf` state for `simExtractRaw` (`allowed = 1`, `C = {1}`). -/
@[expose] def foprfExtractInitState {Param : Type} (κ : ℕ) (param : Param) : OPRFState Param :=
  { secParam := κ, param := param, serverCorrupt := false, clientCorrupt := true,
    allowed := 1, used := 0, pending := none, ready := none, table := [] }

/-- Candidate extracted client input from `foprf`'s single-entry table (`C = {1}`). -/
@[expose] def extractedInput {Param : Type} (s : OPRFState Param) : Option (List Bool) :=
  s.table.head?.map fun ((_, inp), _) => inp

/-- Run `S1` on `deliverToServer m1` and `readResponse` against `foprfExtractInitState`. -/
@[expose] def simExtractRaw {Param BlindedMsg RespMsg : Type}
    (outBits : ℕ → ℕ) (S₁ : PlainOPRFSim Param BlindedMsg RespMsg)
    (κ : ℕ) (param : Param) (m₁ : BlindedMsg) :
    ProbComp (RoutedNetR (OPRFOutput Param) (PlainOPRFNetR BlindedMsg RespMsg) ×
      OPRFState Param) := do
  let st₀ ← (S₁ κ {1}).init
  let ((_, st₁), s₁) ← Machine.closeProgram
    ((corruptRouter ({1} : Finset (Fin 2))
      ((foprf (fun _ => pure param) outBits).toProtocol κ {1})).runFrom
      (liftNet (((S₁ κ {1}).handle (.inr (.deliverToServer m₁))).run st₀))
      (foprfExtractInitState κ param))
  let ((r₂, _), s₂) ← Machine.closeProgram
    ((corruptRouter ({1} : Finset (Fin 2))
      ((foprf (fun _ => pure param) outBits).toProtocol κ {1})).runFrom
      (liftNet (((S₁ κ {1}).handle (.inr .readResponse)).run st₁)) s₁)
  return (r₂, s₂)

/-- Straight-line extractor derived from `S1` for `C = {1}`. -/
@[expose] def simExtract {Param BlindedMsg RespMsg : Type}
    (outBits : ℕ → ℕ) (S₁ : PlainOPRFSim Param BlindedMsg RespMsg)
    (κ : ℕ) (param : Param) (m₁ : BlindedMsg) : ProbComp (Option (List Bool)) :=
  (fun x => extractedInput x.2) <$> simExtractRaw outBits S₁ κ param m₁

/-- `corruptRouter C (foprf.toProtocol kappa C)` has per-activation budget `1` for pure `gen`. -/
theorem corruptRouter_foprf_isBounded {Param : Type} (param : Param) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (corruptRouter C ((foprf (fun _ => pure param) outBits).toProtocol κ C)).IsBounded 1 := by
  have hf1 : ((foprf (fun _ => pure param) outBits).toProtocol κ C).IsBounded 1 := by
    simpa only [Nat.max_self] using
      foprf_isBounded (gen := fun _ => pure param) (outBits := outBits) (B := 1) κ C (.pure _ 1)
  refine ⟨hf1.1, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | bq⟩
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem C _ hi]; exact .pure _ 1
    · rw [corruptRouter_handle_inl_of_notMem C _ hi]; exact hf1.2 (.inl (i, x)) s
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inr_inl_of_mem C _ hi]
      exact (hf1.2 (.inl (i, x)) s).bind_pure
    · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi]; exact .pure _ 1
  · rw [corruptRouter_handle_inr_inr]
    exact (hf1.2 (.inr bq) s).bind_pure

/-- If `S1 kappa {1}` has budget `t`, `simExtractRaw` makes at most `5 * t` queries. -/
theorem isQueryBounded_simExtractRaw {Param BlindedMsg RespMsg : Type}
    {outBits : ℕ → ℕ} {S₁ : PlainOPRFSim Param BlindedMsg RespMsg} {κ t : ℕ}
    (hS : (S₁ κ {1}).IsBounded t) (param : Param) (m₁ : BlindedMsg) :
    (simExtractRaw outBits S₁ κ param m₁).IsQueryBounded (5 * t) := by
  have hrun : ∀ q st s,
      (Machine.closeProgram
        ((corruptRouter ({1} : Finset (Fin 2))
          ((foprf (fun _ => pure param) outBits).toProtocol κ {1})).runFrom
          (liftNet (((S₁ κ {1}).handle q).run st)) s)).IsQueryBounded (2 * t) := fun q st s =>
    (Machine.isQueryBounded_closeProgram
      (Machine.isQueryBounded_runFrom (corruptRouter_foprf_isBounded param outBits κ {1})
        (Machine.isQueryBounded_liftRightProgram _ (hS.2 q st)) s)).mono
      (by rw [Nat.mul_comm])
  exact (hS.1.bind fun st₀ => (hrun _ st₀ _).bind fun ⟨⟨_, st₁⟩, s₁⟩ =>
    (hrun _ st₁ s₁).bind_pure).mono (by omega)

/-- If `S1 kappa {1}` has budget `t`, `simExtract` makes at most `5 * t` queries. -/
theorem isQueryBounded_simExtract {Param BlindedMsg RespMsg : Type}
    {outBits : ℕ → ℕ} {S₁ : PlainOPRFSim Param BlindedMsg RespMsg} {κ t : ℕ}
    (hS : (S₁ κ {1}).IsBounded t) (param : Param) (m₁ : BlindedMsg) :
    (simExtract outBits S₁ κ param m₁).IsQueryBounded (5 * t) :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (isQueryBounded_simExtractRaw hS param m₁)

private def SingleTicketInv {Param : Type} (κ : ℕ) (s : OPRFState Param) : Prop :=
  s.secParam = κ ∧ s.serverCorrupt = false ∧ s.clientCorrupt = true ∧
    s.allowed = 1 ∧ s.used ≤ 1 ∧ s.pending = none ∧ s.ready = none ∧
    s.table.length ≤ s.used ∧ (∀ e ∈ s.table, (e.fst).fst = none)

private theorem singleTicketInv_step {Param : Type} (outBits : ℕ → ℕ) (κ : ℕ) (param : Param)
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput OPRFBackQ) (s₁ : OPRFState Param)
    (hq : match q with | .inl _ => False | .inr _ => True) (y : _ × OPRFState Param)
    (hy : y ∈ (Machine.closeEval (((corruptRouter {1}
      ((foprf (fun _ => pure param) outBits).toProtocol κ {1})).handle q).run s₁)).support)
    (hs1 : SingleTicketInv κ s₁) : SingleTicketInv κ y.2 := by
  rcases q with _ | (⟨i, x⟩ | bq)
  · exact hq.elim
  · by_cases hi : i = 1
    · subst hi
      have hm1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := Finset.mem_singleton_self 1
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [corruptRouter, routeNet, hm1, ↓reduceIte, IdealFunctionality.toProtocol, foprf,
        StateT.run_map, Machine.closeEval_map] at hy
      dsimp only [StateT.run] at hy; rw [Machine.closeEval_sample] at hy
      rcases (PMF.mem_support_map_iff _ _ _).mp hy with ⟨⟨_, _⟩, hs2, rfl⟩
      rcases hs1 with ⟨hsec, hsc, hcc, hall, hus, hpend, hred, hlen, htag⟩
      simp only [foprfOnInput, h10, ↓reduceIte, hcc, hsc, Bool.not_false, hall, hred,
        Option.map_none] at hs2
      cases x with
      | eval inp =>
        split_ifs at hs2 with hlt
        · rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hs2
          rcases hs2 with ⟨⟨_, _⟩, hmem, hpure⟩
          rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hpure
          rcases Prod.mk.inj hpure with ⟨_, rfl⟩
          rw [eval_evalTable_eq_map, PMF.mem_support_map_iff] at hmem
          rcases hmem with ⟨⟨_, _⟩, hm, heq⟩; rcases Prod.mk.inj heq with ⟨_, rfl⟩
          cases hlu : s₁.table.lookup (none, inp) with
          | none =>
            simp only [memoize, hlu] at hm
            change (_, _) ∈ (PMF.bind _ _).support at hm; rw [PMF.mem_support_bind_iff] at hm
            rcases hm with ⟨_, _, hp⟩; change (_, _) ∈ (PMF.pure _).support at hp
            rw [PMF.mem_support_pure_iff] at hp; rcases Prod.mk.inj hp with ⟨_, rfl⟩
            exact ⟨hsec, rfl, rfl, rfl, Nat.succ_le_of_lt hlt.2, hpend, rfl,
              Nat.succ_le_succ hlen, fun e he => (List.mem_cons.mp he).elim (· ▸ rfl) (htag e)⟩
          | some _ =>
            simp only [memoize, hlu] at hm; change (_, _) ∈ (PMF.pure _).support at hm
            rw [PMF.mem_support_pure_iff] at hm; rcases Prod.mk.inj hm with ⟨_, rfl⟩
            exact ⟨hsec, rfl, rfl, rfl, Nat.succ_le_of_lt hlt.2, hpend, rfl,
              Nat.le_succ_of_le hlen, htag⟩
        · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hs2
          rcases Prod.mk.inj hs2 with ⟨_, rfl⟩
          exact ⟨hsec, hsc, hcc, hall, hus, hpend, hred, hlen, htag⟩
      | params | serverEval _ | allow | poll =>
        rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hs2
        rcases Prod.mk.inj hs2 with ⟨_, rfl⟩
        exact ⟨hsec, hsc, hcc, hall, hus, hpend, hred, hlen, htag⟩
    · have hni : i ∉ ({1} : Finset (Fin 2)) := by simp [hi]
      simp only [corruptRouter, routeNet, hni, ↓reduceIte] at hy
      change y ∈ (Machine.closeEval (pure (Sum.inl none, s₁))).support at hy
      rw [Machine.closeEval_pure, PMF.mem_support_pure_iff] at hy
      rw [congrArg Prod.snd hy]; exact hs1
  · simp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, foprf,
      StateT.run_map, Machine.closeEval_map] at hy
    dsimp only [StateT.run] at hy; rw [Machine.closeEval_sample] at hy
    rcases (PMF.mem_support_map_iff _ _ _).mp hy with ⟨⟨_, _⟩, hs2, rfl⟩
    rcases hs1 with ⟨hsec, hsc, hcc, hall, hus, hpend, hred, hlen, htag⟩
    cases bq <;> simp only [foprfOnBackdoor, hpend, hsc, Bool.false_eq_true, ↓reduceIte,
      ProbComp.eval_pure, PMF.mem_support_pure_iff] at hs2 <;>
      rcases Prod.mk.inj hs2 with ⟨_, rfl⟩ <;>
      exact ⟨hsec, hsc, hcc, hall, hus, hpend, hred, hlen, htag⟩

private theorem queriesSatisfy_liftNet {Param α : Type}
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 OPRFInput OPRFBackQ)
      (RoutedNetR (OPRFOutput Param) (OPRFBackR Param))) α) :
    OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True)
        (fun q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput OPRFBackQ =>
          match q with | .inl _ => False | .inr _ => True))
      (liftNet (n := 2) (In := OPRFInput) (Out := OPRFOutput Param) prog) := by
  induction prog using OracleComp.induction with
  | pure _ => exact OracleComp.QueriesSatisfy.pure _
  | query_bind q _ ih =>
    rcases q with _ | _ <;>
      exact OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query trivial) ih

private theorem simExtractRaw_mem_support_inv {Param BlindedMsg RespMsg : Type}
    (outBits : ℕ → ℕ) (S₁ : PlainOPRFSim Param BlindedMsg RespMsg)
    (κ : ℕ) (param : Param) (m₁ : BlindedMsg)
    {r₂ : RoutedNetR (OPRFOutput Param) (PlainOPRFNetR BlindedMsg RespMsg)}
    {s₂ : OPRFState Param}
    (h : (r₂, s₂) ∈ (simExtractRaw outBits S₁ κ param m₁).eval.support) :
    SingleTicketInv κ s₂ := by
  let isNet : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput OPRFBackQ → Prop :=
    fun q => match q with | .inl _ => False | .inr _ => True
  have hrun : ∀ {α : Type} (prog : ProbOracleComp (netSpec _ _) α) (s₀ : OPRFState Param)
      {x : α × OPRFState Param}, SingleTicketInv κ s₀ →
      x ∈ (Machine.closeEval ((corruptRouter ({1} : Finset (Fin 2))
        ((foprf (fun _ => pure param) outBits).toProtocol κ {1})).runFrom
        (liftNet prog) s₀)).support → SingleTicketInv κ x.2 := fun prog s₀ _ hs₀ hx =>
    Machine.mem_support_closeEval_runFrom_invariant
      (corruptRouter ({1} : Finset (Fin 2))
        ((foprf (fun _ => pure param) outBits).toProtocol κ {1}))
      isNet (fun a b => SingleTicketInv κ a → SingleTicketInv κ b)
      (fun _ h => h) (fun h1 h2 ha => h2 (h1 ha)) (liftNet prog)
      (queriesSatisfy_liftNet prog) s₀ hx
      (fun q s₁ {y} hq hy => singleTicketInv_step outBits κ param q s₁ hq y hy) hs₀
  have h0 : SingleTicketInv κ (foprfExtractInitState κ param) :=
    ⟨rfl, rfl, rfl, rfl, by simp [foprfExtractInitState], rfl, rfl,
      by simp [foprfExtractInitState], fun _ he => by simp [foprfExtractInitState] at he⟩
  simp only [simExtractRaw, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  rcases h with ⟨st₀, _, ⟨⟨_, st₁⟩, s₁⟩, hs1, ⟨⟨_, _⟩, s₂'⟩, hs2, heq⟩
  rcases Prod.mk.inj heq with ⟨_, rfl⟩
  exact hrun _ s₁ (hrun _ _ h0 hs1) hs2

private theorem lookup_eq_none_of_extractedInput_ne {Param : Type} {κ : ℕ}
    {s : OPRFState Param} (hinv : SingleTicketInv κ s) {x : List Bool}
    (hne : extractedInput s ≠ some x) : s.table.lookup (none, x) = none := by
  rcases hinv with ⟨_, _, _, _, hus, _, _, hlen, _⟩
  cases ht : s.table with
  | nil => rfl
  | cons e es =>
    have hes : es = [] := List.eq_nil_of_length_eq_zero (by simp [ht] at hlen; omega)
    subst hes
    cases e with
    | mk k _ =>
      have h2 : k.snd ≠ x := fun heq => hne (by simp [extractedInput, ht, heq])
      have hne_key : (none, x) ≠ k := fun heq => h2 (congrArg Prod.snd heq).symm
      rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hne_key]
      rfl

/-! ### Attack environments and exact execution identities -/

section Environments

variable {Param KeyState ClientState BlindedMsg RespMsg : Type}

/-- Standalone extraction game checking whether `simExtract` recovers `x`. -/
@[expose] noncomputable def extractedGame
    (scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (outBits : ℕ → ℕ) (S₁ : PlainOPRFSim Param BlindedMsg RespMsg)
    (κ : ℕ) (x : List Bool) : Game :=
  ProbComp.eval do
    let p ← scheme.gen κ
    let (m₁, _) ← scheme.blind κ p x
    let xExt ← simExtract outBits S₁ κ p m₁
    return decide (xExt = some x)

/-- Honest environment (`C = empty`) comparing client `1`'s `poll` against `serverEval x`. -/
@[expose] def honestOPRFEnv (x : List Bool) :
    Environment 2 OPRFInput (OPRFOutput Param)
      (RoutedNetQ 2 OPRFInput (PlainOPRFNetQ BlindedMsg RespMsg))
      (RoutedNetR (OPRFOutput Param) (PlainOPRFNetR BlindedMsg RespMsg)) := fun _ _ => do
  let _ ← queryParty 0 .allow; let _ ← queryParty 1 (.eval x)
  match ← queryAdv (.inr .readBlinded) with
  | .inr (.blindedMsg (some m₁)) =>
    let _ ← queryAdv (.inr (.deliverToServer m₁))
    match ← queryAdv (.inr .readResponse) with
    | .inr (.responseMsg (some m₂)) =>
      let _ ← queryAdv (.inr (.deliverToClient m₂))
      match ← queryParty 1 .poll, ← queryParty 0 (.serverEval x) with
      | some (.value v), some (.value vs) => return decide (v = vs)
      | _, _ => return false
    | _ => return false
  | _ => return false

/-- Corrupted-client environment (`C = {1}`) testing one ticket against `serverEval x`. -/
@[expose] def corruptClientEnv
    (scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg) (x : List Bool) :
    Environment 2 OPRFInput (OPRFOutput Param)
      (RoutedNetQ 2 OPRFInput (PlainOPRFNetQ BlindedMsg RespMsg))
      (RoutedNetR (OPRFOutput Param) (PlainOPRFNetR BlindedMsg RespMsg)) := fun κ _ => do
  match ← queryParty 0 .params with
  | some (.params p) =>
    let _ ← queryParty 0 .allow
    let (m₁, st₁) ← ProbOracleComp.sample (scheme.blind κ p x)
    let _ ← queryAdv (.inr (.deliverToServer m₁))
    match ← queryAdv (.inr .readResponse) with
    | .inr (.responseMsg (some m₂)) =>
      match ← ProbOracleComp.sample (scheme.finalize κ p st₁ m₂) with
      | some v =>
        match ← queryParty 0 (.serverEval x) with
        | some (.value vs) => return decide (v = vs)
        | _ => return false
      | none => return false
    | _ => return false
  | _ => return false

/-- Corrupted-server environment (`C = {0}`) running `simExtract` on `m1` and testing `= some x`. -/
@[expose] def corruptServerEnv (outBits : ℕ → ℕ)
    (S₁ : PlainOPRFSim Param BlindedMsg RespMsg) (x : List Bool) :
    Environment 2 OPRFInput (OPRFOutput Param)
      (RoutedNetQ 2 OPRFInput (PlainOPRFNetQ BlindedMsg RespMsg))
      (RoutedNetR (OPRFOutput Param) (PlainOPRFNetR BlindedMsg RespMsg)) := fun κ _ => do
  match ← queryParty 1 .params with
  | some (.params p) =>
    let _ ← queryParty 1 (.eval x)
    match ← queryAdv (.inr .readBlinded) with
    | .inr (.blindedMsg (some m₁)) =>
      let xExt ← ProbOracleComp.sample (simExtract outBits S₁ κ p m₁)
      return decide (xExt = some x)
    | _ => return false
  | _ => return false

/-- If `blind` and `finalize` have budgets `pB`, `pF`, `corruptClientEnv` makes `<= pB+pF+5`. -/
theorem isQueryBounded_corruptClientEnv
    {scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {κ pB pF : ℕ} {x : List Bool}
    (hB : ∀ p, (scheme.blind κ p x).IsQueryBounded pB)
    (hF : ∀ p st r, (scheme.finalize κ p st r).IsQueryBounded pF) (z : List Bool) :
    OracleComp.IsQueryBounded (corruptClientEnv scheme x κ z) (pB + pF + 5) := by
  simp only [corruptClientEnv]
  have hbud : pB + pF + 5 = 1 + (1 + (pB + (1 + (1 + (pF + 1))))) := by omega
  rw [hbud]
  refine (OracleComp.IsCostBounded.query _).bind fun pOpt => ?_
  cases pOpt with
  | none => exact .pure _ _
  | some o => cases o with
    | value _ => exact .pure _ _
    | params p =>
      refine (OracleComp.IsCostBounded.query _).bind fun _ =>
        (Machine.isQueryBounded_sample (hB p)).bind fun ⟨_, st₁⟩ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind fun r₂ => ?_
      rcases r₂ with _ | (_ | (_ | m₂) | _) <;>
        first
        | exact .pure _ _
        | (refine (Machine.isQueryBounded_sample (hF p st₁ m₂)).bind fun y => ?_
           cases y with
           | none => exact .pure _ _
           | some _ =>
             rw [show (1 : ℕ) = 1 + 0 from rfl]
             refine (OracleComp.IsCostBounded.query (cost := fun _ => 1)
               (Sum.inr (Sum.inl ((0 : Fin 2), OPRFInput.serverEval x)))).bind fun ys => ?_
             rcases ys with _ | (_ | _) <;> exact .pure _ 0)

/-- Polynomial call budget `pB + pF + 5` for `corruptClientEnv`. -/
theorem corruptClientEnv_polyBounded
    {scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {pB pF : Polynomial ℕ}
    (hB : ∀ κ p x, (scheme.blind κ p x).IsQueryBounded (pB.eval κ))
    (hF : ∀ κ p st r, (scheme.finalize κ p st r).IsQueryBounded (pF.eval κ))
    (x : List Bool) :
    (corruptClientEnv scheme x).PolyBounded (pB + pF + 5) := fun κ z => by
  simpa only [Polynomial.eval_add, Polynomial.eval_ofNat] using
    isQueryBounded_corruptClientEnv (fun p => hB κ p x) (hF κ) z

/-- If `S1 kappa {1}` has budget `t`, `corruptServerEnv` makes `<= 5*t+3` calls. -/
theorem isQueryBounded_corruptServerEnv
    {outBits : ℕ → ℕ} {S₁ : PlainOPRFSim Param BlindedMsg RespMsg} {κ t : ℕ}
    (hS : (S₁ κ {1}).IsBounded t) (x : List Bool) (z : List Bool) :
    OracleComp.IsQueryBounded (corruptServerEnv outBits S₁ x κ z) (5 * t + 3) := by
  simp only [corruptServerEnv]
  have hbud : 5 * t + 3 = 1 + (1 + (1 + 5 * t)) := by omega
  rw [hbud]
  refine (OracleComp.IsCostBounded.query _).bind fun pOpt => ?_
  rcases pOpt with _ | (p | _)
  · exact .pure _ _
  · refine (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun r₁ => ?_
    rcases r₁ with _ | ((_ | m₁) | _ | _) <;>
      first
      | exact (Machine.isQueryBounded_sample (isQueryBounded_simExtract hS p m₁)).bind_pure
      | exact .pure _ _
  · exact .pure _ _

/-- Polynomial call budget `5 * pS + 3` for `corruptServerEnv`. -/
theorem corruptServerEnv_polyBounded
    {outBits : ℕ → ℕ} {S₁ : PlainOPRFSim Param BlindedMsg RespMsg} {pS : Polynomial ℕ}
    (hS : ∀ κ, (S₁ κ {1}).IsBounded (pS.eval κ)) (x : List Bool) :
    (corruptServerEnv outBits S₁ x).PolyBounded (5 * pS + 3) := fun κ z => by
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat] using
    isQueryBounded_corruptServerEnv (hS κ) x z

/-- Honest execution (`C = empty`) equals `scheme.correctGame kappa x`. -/
theorem eval_exec_honestOPRFEnv [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    (scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (x : List Bool) (κ : ℕ) (z : List Bool) :
    (exec scheme.toProtocol (dummyAdversary 2 _ _) ∅ (honestOPRFEnv x) κ z).eval =
      scheme.correctGame κ x := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  uc_norm [exec_dummyAdversary, Machine.run, Machine.link, honestOPRFEnv,
    PlainOPRFScheme.correctGame, PlainOPRFScheme.toProtocol, corruptRouter, routeNet,
    Finset.notMem_empty, ↓reduceIte, h10, StateT.run, bind_pure_comp, Nat.lt_succ_self,
    Option.isNone_none, Option.map_some, true_or]
  refine congrArg (PMF.bind _) (funext fun p => congrArg (PMF.bind _) (funext fun sk =>
    congrArg (PMF.bind _) (funext fun ⟨m₁, st₁⟩ => ?_)))
  dsimp only [PlainOPRFScheme.toProtocol, corruptRouter, routeNet, StateT.run,
    Finset.notMem_empty, h10, ↓reduceIte]
  uc_norm [PlainOPRFScheme.toProtocol, corruptRouter, routeNet, Finset.notMem_empty, h10,
    StateT.run, Option.map_some, Option.some.injEq, false_or, true_or, ↓reduceIte,
    Nat.lt_succ_self, Option.isNone_none, and_self, and_true, true_and, bind_pure_comp]
  refine congrArg (PMF.bind _) (funext fun m₂ => congrArg (PMF.bind _) (funext fun y => ?_))
  cases y with
  | none =>
    simp only [Option.map_none, Machine.runFrom_pure, Machine.closeProgram_pure,
      ProbComp.eval_pure, PMF.pure_map, PMF.bind_const]
  | some v =>
    simp only [Option.map_some]
    uc_norm [PlainOPRFScheme.toProtocol, corruptRouter, routeNet, Finset.notMem_empty, h10,
      StateT.run, ↓reduceIte, bind_pure_comp]

/-- Real execution (`C = {1}`) of `corruptClientEnv` equals `scheme.correctGame kappa x`. -/
theorem eval_exec_real_corruptClientEnv [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    (scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (x : List Bool) (κ : ℕ) (z : List Bool) :
    (exec scheme.toProtocol (dummyAdversary 2 _ _) {1} (corruptClientEnv scheme x) κ z).eval =
      scheme.correctGame κ x := by
  have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h11 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
  uc_norm [exec_dummyAdversary, Machine.run, Machine.link, corruptClientEnv,
    PlainOPRFScheme.correctGame, PlainOPRFScheme.toProtocol, corruptRouter, routeNet,
    h01, h11, ↓reduceIte, StateT.run, bind_pure_comp, Nat.lt_succ_self, Option.isNone_none,
    true_or]
  refine congrArg (PMF.bind _) (funext fun p => congrArg (PMF.bind _) (funext fun sk =>
    congrArg (PMF.bind _) (funext fun ⟨m₁, st₁⟩ => ?_)))
  dsimp only [PlainOPRFScheme.toProtocol, corruptRouter, routeNet, StateT.run, h01, h11, ↓reduceIte]
  uc_norm [PlainOPRFScheme.toProtocol, corruptRouter, routeNet, h01, h11, StateT.run,
    ↓reduceIte, Nat.lt_succ_self, Option.isNone_none, true_or, and_self, and_true, true_and,
    bind_pure_comp]
  refine congrArg (PMF.bind _) (funext fun m₂ => congrArg (PMF.bind _) (funext fun y => ?_))
  cases y with
  | none =>
    simp only [Machine.runFrom_pure, Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_map]
  | some v =>
    uc_norm [PlainOPRFScheme.toProtocol, corruptRouter, routeNet, h01, h11, StateT.run,
      ↓reduceIte, bind_pure_comp]

/-- Real execution (`C = {0}`) of `corruptServerEnv outBits S1 x` with `dummyAdversary` equals
`extractedGame scheme outBits S1 kappa x`. -/
theorem eval_exec_real_corruptServerEnv [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    (scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (outBits : ℕ → ℕ) (S₁ : PlainOPRFSim Param BlindedMsg RespMsg)
    (x : List Bool) (κ : ℕ) (z : List Bool) :
    (exec scheme.toProtocol (dummyAdversary 2 _ _) {0}
      (corruptServerEnv outBits S₁ x) κ z).eval =
      extractedGame scheme outBits S₁ κ x := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h1n0 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  uc_norm [exec_dummyAdversary, Machine.run, Machine.link, corruptServerEnv,
    extractedGame, PlainOPRFScheme.toProtocol, corruptRouter, routeNet,
    h10, h1n0, ↓reduceIte, StateT.run, bind_pure_comp, Option.map_some, PMF.bind_const]

private theorem eval_init_execMachine_foprf
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (S : PlainOPRFSim Param BlindedMsg RespMsg) (κ : ℕ) (C : Finset (Fin 2)) :
    (execMachine (foprf gen outBits).toProtocol S κ C).init.eval =
      (gen κ).eval.bind fun p =>
        (S κ C).init.eval.bind fun (stS : (S κ C).State) =>
          PMF.pure ((stS,
            (⟨κ, p, decide ((0 : Fin 2) ∈ C), decide ((1 : Fin 2) ∈ C), 0, 0, none, none, []⟩ :
              (corruptRouter C ((foprf gen outBits).toProtocol κ C)).State)) :
            (execMachine (foprf gen outBits).toProtocol S κ C).State) := by
  simp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
    foprf, IdealFunctionality.toProtocol, bind_assoc, pure_bind, ProbComp.eval_bind,
    ProbComp.eval_pure]

private noncomputable def foprfExecStep
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (S : PlainOPRFSim Param BlindedMsg RespMsg) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (PlainOPRFNetQ BlindedMsg RespMsg))
    (t : (S κ C).State × OPRFState Param) :
    PMF (execSpec 2 OPRFInput (OPRFOutput Param)
      (RoutedNetQ 2 OPRFInput (PlainOPRFNetQ BlindedMsg RespMsg))
      (RoutedNetR (OPRFOutput Param) (PlainOPRFNetR BlindedMsg RespMsg)) q ×
      ((S κ C).State × OPRFState Param)) :=
  Machine.closeEval (((execMachine (foprf gen outBits).toProtocol S κ C).handle q).run t)

private theorem foprfExecStep_inl
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (S : PlainOPRFSim Param BlindedMsg RespMsg) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : OPRFInput) (hi : i ∉ C)
    (stS : (S κ C).State) (s : OPRFState Param) :
    foprfExecStep gen outBits S κ C (.inl (i, x)) (stS, s) =
      (foprfOnInput outBits i x s).eval.map fun r => (r.1, (stS, r.2)) := by
  unfold foprfExecStep
  refine (congrArg Machine.closeEval
    (execMachine_handle_inl_of_notMem (foprf gen outBits).toProtocol S κ C hi x (stS, s))).trans ?_
  change Machine.closeEval
    ((fun r => (r.1, (stS, r.2))) <$> ProbOracleComp.sample (foprfOnInput outBits i x s)) = _
  rw [Machine.closeEval_map, Machine.closeEval_sample]

private theorem foprfExecStep_inr
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (S : PlainOPRFSim Param BlindedMsg RespMsg) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 OPRFInput (PlainOPRFNetQ BlindedMsg RespMsg))
    (stS : (S κ C).State) (s : OPRFState Param) :
    foprfExecStep gen outBits S κ C (.inr q) (stS, s) =
      (Machine.closeEval ((corruptRouter C ((foprf gen outBits).toProtocol κ C)).runFrom
        (liftNet (((S κ C).handle q).run stS)) s)).map
          fun ⟨⟨res, stS'⟩, s'⟩ => (res, (stS', s')) := by
  unfold foprfExecStep
  refine (congrArg Machine.closeEval
    (execMachine_handle_inr (foprf gen outBits).toProtocol S κ C q (stS, s))).trans ?_
  exact Machine.closeEval_map _ _

private theorem eval_exec_foprf_corruptClientEnv_eq
    (scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (outBits : ℕ → ℕ) (S₁ : PlainOPRFSim Param BlindedMsg RespMsg)
    (x : List Bool) (κ : ℕ) (z : List Bool) :
    (exec (foprf scheme.gen outBits).toProtocol S₁ {1} (corruptClientEnv scheme x) κ z).eval =
      (scheme.gen κ).eval.bind fun p =>
        (scheme.blind κ p x).eval.bind fun (m₁, st₁) =>
          (simExtractRaw outBits S₁ κ p m₁).eval.bind fun (r₂, s₂) =>
            match r₂ with
            | .inr (.responseMsg (some m₂)) =>
              (scheme.finalize κ p st₁ m₂).eval.bind fun y =>
                match y with
                | some v =>
                  (evalTable outBits (none, x) s₂).eval.map
                    fun (vs : ℕ × OPRFState Param) => decide (v = vs.1)
                | none => PMF.pure false
            | _ => PMF.pure false := by
  have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have hinl (inp : OPRFInput) :=
    foprfExecStep_inl scheme.gen outBits S₁ κ {1} 0 inp h01
  have hinr := foprfExecStep_inr scheme.gen outBits S₁ κ {1}
  rw [exec, Machine.eval_run_eq_bind_closeEval, eval_init_execMachine_foprf]
  refine Eq.trans (PMF.bind_bind _ _ _) (congrArg (PMF.bind _) (funext fun p => ?_))
  refine Eq.trans (PMF.bind_bind _ _ _) ?_
  have hst : ∀ (st₀ : (S₁ κ {1}).State)
      (s₀ : (corruptRouter {1} ((foprf scheme.gen outBits).toProtocol κ {1})).State),
      (s₀ : OPRFState Param) =
        { secParam := κ, param := p, serverCorrupt := false, clientCorrupt := true } →
      PMF.map Prod.fst (Machine.closeEval
        ((execMachine (foprf scheme.gen outBits).toProtocol S₁ κ {1}).runFrom
          (corruptClientEnv scheme x κ z) (st₀, s₀))) =
      (scheme.blind κ p x).eval.bind fun ⟨m₁, st₁⟩ =>
        (Machine.closeEval ((corruptRouter {1} ((foprf (fun _ => pure p) outBits).toProtocol κ
            {1})).runFrom (liftNet (((S₁ κ {1}).handle (.inr (.deliverToServer m₁))).run st₀))
            (foprfExtractInitState κ p))).bind fun ⟨⟨_, stS₁⟩, s₁⟩ =>
          (Machine.closeEval ((corruptRouter {1} ((foprf (fun _ => pure p) outBits).toProtocol κ
              {1})).runFrom (liftNet (((S₁ κ {1}).handle (.inr .readResponse)).run stS₁))
              s₁)).bind fun ⟨⟨r₂, _⟩, s₂⟩ =>
            match r₂ with
            | .inr (.responseMsg (some m₂)) =>
              (scheme.finalize κ p st₁ m₂).eval.bind fun y =>
                match y with
                | some v => (evalTable outBits (none, x) s₂).eval.map
                    fun (vs : ℕ × OPRFState Param) => decide (v = vs.1)
                | none => PMF.pure false
            | _ => PMF.pure false := fun st₀ s₀ hs₀ => by
    refine (congrArg (PMF.map Prod.fst) (Machine.closeEval_runFrom
      (execMachine (foprf scheme.gen outBits).toProtocol S₁ κ {1})
      (corruptClientEnv scheme x κ z) (st₀, s₀))).trans ?_
    change PMF.map Prod.fst (ProbOracleComp.runWith (foprfExecStep scheme.gen outBits S₁ κ {1})
      (corruptClientEnv scheme x κ z) (st₀, s₀)) = _
    simp only [corruptClientEnv, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_sample, PMF.map_bind, PMF.bind_map, hinl, hs₀, foprfOnInput,
      ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun ⟨m₁, st₁⟩ => ?_)
    rw [hinr]
    refine (PMF.bind_map _ _ _).trans ?_
    simp only [Nat.zero_add]
    refine congrArg (PMF.bind _) (funext fun ⟨⟨_, stS₁⟩, s₁⟩ => ?_)
    rw [Function.comp_apply]; dsimp only
    rw [foprfExecStep_inr scheme.gen outBits S₁ κ {1} (.inr .readResponse) stS₁ s₁]
    refine (PMF.bind_map _ _ _).trans (congrArg (PMF.bind _) (funext fun ⟨⟨r₂v, _⟩, s₂⟩ => ?_))
    rw [Function.comp_apply]
    rcases r₂v with _ | (_ | (_ | m₂) | _)
    · simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
    · simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
    · simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
    · rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample]
      simp only [PMF.map_bind, PMF.bind_map, Function.comp_def]
      refine congrArg (PMF.bind _) (funext fun y => ?_)
      cases y with
      | none => simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
      | some v =>
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
        refine (congrArg (fun d => PMF.bind d _) (hinl (.serverEval x) _ s₂)).trans ?_
        simp only [foprfOnInput, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
          Function.comp_def, PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.map]
    · simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
  refine Eq.trans (congrArg (PMF.bind _) (funext fun st₀ =>
    (PMF.pure_bind _ _).trans (hst st₀ _ rfl))) ?_
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun ⟨m₁, st₁⟩ => ?_)
  simp only [simExtractRaw, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, Machine.closeEval]
  rfl

private theorem coe_succProb_ennreal (g : Game) :
    ((Game.succProbability g : ℝ≥0) : ℝ≥0∞) = g true := by
  rw [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top g true)]

/-- **Ideal-world ticket-extraction bound (`C = {1}`):** missing `some x` forces a fresh digest. -/
theorem succProbability_exec_foprf_corruptClientEnv_le
    (scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (outBits : ℕ → ℕ) (S₁ : PlainOPRFSim Param BlindedMsg RespMsg)
    (x : List Bool) (κ : ℕ) (z : List Bool) :
    Game.succProbability
      (exec (foprf scheme.gen outBits).toProtocol S₁ {1} (corruptClientEnv scheme x) κ z).eval ≤
      Game.succProbability (extractedGame scheme outBits S₁ κ x) +
        ((2 : ℝ≥0) ^ outBits κ)⁻¹ := by
  have hpoint : ∀ (p : Param) (m₁ : BlindedMsg) (st₁ : ClientState)
      (r₂ : RoutedNetR (OPRFOutput Param) (PlainOPRFNetR BlindedMsg RespMsg))
      (s₂ : OPRFState Param), (r₂, s₂) ∈ (simExtractRaw outBits S₁ κ p m₁).eval.support →
      (match r₂ with
      | .inr (.responseMsg (some m₂)) =>
        (scheme.finalize κ p st₁ m₂).eval.bind fun y =>
          match y with
          | some v => (evalTable outBits (none, x) s₂).eval.map
              fun (vs : ℕ × OPRFState Param) => decide (v = vs.1)
          | none => PMF.pure false
      | _ => PMF.pure false) true ≤
      (if extractedInput s₂ = some x then (1 : ℝ≥0∞) else 0) + ((2 : ℝ≥0∞) ^ outBits κ)⁻¹ := by
    intro p m₁ st₁ r₂ s₂ hmem
    by_cases hext : extractedInput s₂ = some x
    · simp only [hext, ↓reduceIte]; exact (PMF.coe_le_one _ true).trans le_self_add
    · simp only [hext, ↓reduceIte, zero_add]
      have hinv := simExtractRaw_mem_support_inv outBits S₁ κ p m₁ hmem
      have hlu := lookup_eq_none_of_extractedInput_ne hinv hext
      have hzero : (PMF.pure false : PMF Bool) true ≤ ((2 : ℝ≥0∞) ^ outBits κ)⁻¹ := by
        simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
      rcases r₂ with _ | (_ | (_ | m₂) | _)
      · exact hzero
      · exact hzero
      · exact hzero
      · calc ∑' y, (scheme.finalize κ p st₁ m₂).eval y * _
            ≤ ∑' y, (scheme.finalize κ p st₁ m₂).eval y * ((2 : ℝ≥0∞) ^ outBits κ)⁻¹ := by
              refine tsum_le_tsum fun y => mul_le_mul_of_nonneg_left ?_ zero_le
              cases y with
              | none => exact hzero
              | some v =>
                rw [eval_evalTable_eq_map, memoize_of_none _ _ _ hlu, hinv.1]
                dsimp only; rw [PMF.map_comp]
                change (PMF.map _ (PMF.bind _ _)) true ≤ _
                rw [PMF.map_bind, PMF.bind_apply, tsum_eq_single v]
                · simp only [Function.comp_def, show (pure (v, ((none, x), v) :: s₂.table) :
                    PMF _) = PMF.pure _ from rfl, PMF.pure_map, PMF.pure_apply, decide_true,
                    ↓reduceIte, mul_one, foprfTableDist]
                  exact eval_dyadicSample_le outBits κ v
                · intro w hw; simp [Function.comp_def, PMF.pure_map, PMF.pure_apply, Ne.symm hw]
          _ = ((2 : ℝ≥0∞) ^ outBits κ)⁻¹ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      · exact hzero
  rw [← ENNReal.coe_le_coe]
  push_cast
  simp only [coe_succProb_ennreal, eval_exec_foprf_corruptClientEnv_eq, extractedGame, simExtract,
    ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure]
  have hsum_add : ∀ {α : Type} (μ : PMF α) (f : α → ℝ≥0∞) (c : ℝ≥0∞),
      (∑' a, μ a * (f a + c)) = (∑' a, μ a * f a) + c := fun μ f c => by
    simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [PMF.bind_apply, PMF.bind_apply]
  refine (tsum_le_tsum fun p => mul_le_mul_of_nonneg_left ?_ zero_le).trans_eq (hsum_add _ _ _)
  rw [PMF.bind_apply, PMF.bind_apply]
  refine (tsum_le_tsum fun ms => mul_le_mul_of_nonneg_left ?_ zero_le).trans_eq (hsum_add _ _ _)
  rw [PMF.bind_apply, PMF.bind_map, PMF.bind_apply]
  refine (tsum_le_tsum fun rs => ?_).trans_eq (hsum_add _ _ _)
  by_cases hm : (rs.1, rs.2) ∈ (simExtractRaw outBits S₁ κ p ms.1).eval.support
  · simpa only [PMF.pure_apply, Function.comp_def, eq_comm (a := true),
      decide_eq_true_eq, eq_comm (a := some x)] using
      mul_le_mul_of_nonneg_left (hpoint p ms.1 ms.2 rs.1 rs.2 hm) zero_le
  · have hzero : (simExtractRaw outBits S₁ κ p ms.1).eval rs = 0 :=
      (PMF.apply_eq_zero_iff _ _).mpr hm
    simp [hzero]

/-- Input-independent ideal distribution of the extracted input (`C = {0}`). -/
@[expose] noncomputable def idealBlindedExtractDist
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (S₁ S₀ : PlainOPRFSim Param BlindedMsg RespMsg) (κ : ℕ) : PMF (Option (List Bool)) :=
  (gen κ).eval.bind fun p =>
    (S₀ κ {0}).init.eval.bind fun st₀ =>
      ((ProbOracleComp.runWith (foprfCorruptServerFn outBits κ p)
          (((S₀ κ {0}).handle (.inr .readBlinded)).run st₀)
          (0, true, fun _ => none)).map Prod.fst).bind fun (r₁, _) =>
        match r₁ with
        | .inr (.blindedMsg (some m₁)) => (simExtract outBits S₁ κ p m₁).eval
        | _ => PMF.pure none

/-- **Ideal-world input hiding (`C = {0}`):** depends on `x` only via `decide (xExt = some x)`. -/
theorem exec_foprf_corruptServerEnv_eq
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (S₁ S₀ : PlainOPRFSim Param BlindedMsg RespMsg)
    (x : List Bool) (κ : ℕ) (z : List Bool) :
    (exec (foprf gen outBits).toProtocol S₀ {0} (corruptServerEnv outBits S₁ x) κ z).eval =
      (idealBlindedExtractDist gen outBits S₁ S₀ κ).bind fun xExt =>
        PMF.pure (decide (xExt = some x)) := by
  have h1n0 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hinl (inp : OPRFInput) := foprfExecStep_inl gen outBits S₀ κ {0} 1 inp h1n0
  have hinr := foprfExecStep_inr gen outBits S₀ κ {0}
  rw [exec, Machine.eval_run_eq_bind_closeEval, eval_init_execMachine_foprf]
  simp only [idealBlindedExtractDist, PMF.bind_bind]
  refine Eq.trans (PMF.bind_bind _ _ _) (congrArg (PMF.bind _) (funext fun p =>
    Eq.trans (PMF.bind_bind _ _ _) (congrArg (PMF.bind _)
      (funext fun (st₀ : (S₀ κ {0}).State) => ?_))))
  refine Eq.trans (PMF.pure_bind _ _) ?_
  refine (congrArg (PMF.map Prod.fst) (Machine.closeEval_runFrom
    (execMachine (foprf gen outBits).toProtocol S₀ κ {0})
    (corruptServerEnv outBits S₁ x κ z) _)).trans ?_
  change PMF.map Prod.fst (ProbOracleComp.runWith (foprfExecStep gen outBits S₀ κ {0})
    (corruptServerEnv outBits S₁ x κ z)
    (st₀, ({ secParam := κ, param := p, serverCorrupt := true,
             clientCorrupt := false } : OPRFState Param))) = _
  simp only [corruptServerEnv, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    PMF.bind_map, hinl, hinr, foprfOnInput, h10, Bool.false_eq_true, ↓reduceIte,
    ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, Function.comp_def]
  have hview := eval_fst_runFrom_foprf_corruptServer gen outBits κ
    (((S₀ κ {0}).handle (.inr .readBlinded)).run st₀)
    { secParam := κ, param := p, serverCorrupt := true, clientCorrupt := false,
      pending := some x } rfl rfl
  simp only [Option.isSome_some] at hview
  refine (PMF.map_bind _ _ _).trans ?_
  have hcont : ∀ r : (RoutedNetR (OPRFOutput Param) (PlainOPRFNetR BlindedMsg RespMsg) ×
      (S₀ κ {0}).State) × OPRFState Param,
      let ⟨⟨r₁, st₁⟩, s₁⟩ := r
      PMF.map Prod.fst (ProbOracleComp.runWith (foprfExecStep gen outBits S₀ κ {0})
        (match r₁ with
        | .inr (.blindedMsg (some m₁)) => do
          let xExt ← ProbOracleComp.sample (simExtract outBits S₁ κ p m₁)
          pure (decide (xExt = some x))
        | _ => pure false) (st₁, s₁)) =
      (match r₁ with
      | .inr (.blindedMsg (some m₁)) => (simExtract outBits S₁ κ p m₁).eval
      | _ => PMF.pure none).bind fun xExt => PMF.pure (decide (xExt = some x)) :=
    fun ⟨⟨r₁, _⟩, _⟩ => by
      rcases r₁ with _ | ((_ | m₁) | _ | _) <;> simp [PMF.map, Function.comp_def]
  let g : (RoutedNetR (OPRFOutput Param) (PlainOPRFNetR BlindedMsg RespMsg) ×
      (S₀ κ {0}).State) → PMF Bool := fun y =>
    (match y.1 with
    | .inr (.blindedMsg (some m₁)) => (simExtract outBits S₁ κ p m₁).eval
    | _ => PMF.pure none).bind fun xExt => PMF.pure (decide (xExt = some x))
  refine (congrArg (PMF.bind _) (funext hcont)).trans ?_
  refine (PMF.bind_map _ Prod.fst g).symm.trans ?_
  rw [hview, PMF.bind_map]
  rfl

/-- **Ideal-world multi-input hiding bound (`C = {0}`):** summed over any `X`, at most `1`. -/
theorem sum_succProbability_exec_foprf_corruptServerEnv_le_one
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (S₁ S₀ : PlainOPRFSim Param BlindedMsg RespMsg)
    (X : Finset (List Bool)) (κ : ℕ) (z : List Bool) :
    ∑ x ∈ X, Game.succProbability
      (exec (foprf gen outBits).toProtocol S₀ {0} (corruptServerEnv outBits S₁ x) κ z).eval ≤
      1 := by
  rw [← ENNReal.coe_le_coe]
  push_cast
  simp only [coe_succProb_ennreal, exec_foprf_corruptServerEnv_eq, PMF.bind_apply]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  calc ∑' xExt, ∑ x ∈ X, idealBlindedExtractDist gen outBits S₁ S₀ κ xExt *
          PMF.pure (decide (xExt = some x)) true
      = ∑' xExt, idealBlindedExtractDist gen outBits S₁ S₀ κ xExt *
          ∑ x ∈ X, (if xExt = some x then (1 : ℝ≥0∞) else 0) :=
        tsum_congr fun _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp [PMF.pure_apply]
    _ ≤ ∑' xExt, idealBlindedExtractDist gen outBits S₁ S₀ κ xExt * 1 :=
        tsum_le_tsum fun xExt => mul_le_mul_of_nonneg_left (by
          cases xExt with
          | none => simp
          | some v => by_cases hv : v ∈ X <;> simp [hv]) zero_le
    _ = 1 := by simp [PMF.tsum_coe]

/-! ### Quantitative trade-off and plain-model UC OPRF impossibility -/

/-- Per-input trade-off relating honest correctness to ideal hiding and advantages. -/
theorem correctProb_le_ideal_add_advantage [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    (scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (outBits : ℕ → ℕ) (S₁ S₀ : PlainOPRFSim Param BlindedMsg RespMsg)
    (x : List Bool) (κ : ℕ) (z : List Bool) :
    scheme.correctProb κ x ≤
      Game.succProbability (exec (foprf scheme.gen outBits).toProtocol S₀ {0}
        (corruptServerEnv outBits S₁ x) κ z).eval + ((2 : ℝ≥0) ^ outBits κ)⁻¹ +
      advantage scheme.toProtocol (foprf scheme.gen outBits).toProtocol
        (dummyAdversary 2 _ _) S₁ {1} (corruptClientEnv scheme x) κ z +
      advantage scheme.toProtocol (foprf scheme.gen outBits).toProtocol
        (dummyAdversary 2 _ _) S₀ {0} (corruptServerEnv outBits S₁ x) κ z := by
  have h1 : scheme.correctProb κ x ≤
      Game.succProbability (exec (foprf scheme.gen outBits).toProtocol S₁ {1}
        (corruptClientEnv scheme x) κ z).eval +
      advantage scheme.toProtocol (foprf scheme.gen outBits).toProtocol
        (dummyAdversary 2 _ _) S₁ {1} (corruptClientEnv scheme x) κ z := by
    rw [PlainOPRFScheme.correctProb, ← eval_exec_real_corruptClientEnv scheme x κ z]
    exact Game.succProbability_le_add_of_advantage_le le_rfl
  have h2 := succProbability_exec_foprf_corruptClientEnv_le scheme outBits S₁ x κ z
  have h3 : Game.succProbability (extractedGame scheme outBits S₁ κ x) ≤
      Game.succProbability (exec (foprf scheme.gen outBits).toProtocol S₀ {0}
        (corruptServerEnv outBits S₁ x) κ z).eval +
      advantage scheme.toProtocol (foprf scheme.gen outBits).toProtocol
        (dummyAdversary 2 _ _) S₀ {0} (corruptServerEnv outBits S₁ x) κ z := by
    rw [← eval_exec_real_corruptServerEnv scheme outBits S₁ x κ z]
    exact Game.succProbability_le_add_of_advantage_le le_rfl
  rw [← NNReal.coe_le_coe] at h1 h2 h3 ⊢; push_cast at h1 h2 h3 ⊢; linarith

/-- **Quantitative Plain-Model UC OPRF Extraction Trade-Off** summed over `X`. -/
theorem sum_correctProb_le_one_add_advantage [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    (scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (outBits : ℕ → ℕ) (S₁ S₀ : PlainOPRFSim Param BlindedMsg RespMsg)
    (X : Finset (List Bool)) (κ : ℕ) (z : List Bool) :
    ∑ x ∈ X, scheme.correctProb κ x ≤ 1 + (X.card : ℝ≥0) * ((2 : ℝ≥0) ^ outBits κ)⁻¹ +
      ∑ x ∈ X, (advantage scheme.toProtocol (foprf scheme.gen outBits).toProtocol
          (dummyAdversary 2 _ _) S₁ {1} (corruptClientEnv scheme x) κ z +
        advantage scheme.toProtocol (foprf scheme.gen outBits).toProtocol
          (dummyAdversary 2 _ _) S₀ {0} (corruptServerEnv outBits S₁ x) κ z) := by
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ X) =>
    correctProb_le_ideal_add_advantage scheme outBits S₁ S₀ x κ z
  have hhide :=
    sum_succProbability_exec_foprf_corruptServerEnv_le_one scheme.gen outBits S₁ S₀ X κ z
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul] at hsum
  rw [Finset.sum_add_distrib]
  rw [← NNReal.coe_le_coe] at hsum hhide ⊢; push_cast at hsum hhide ⊢; linarith

/-- **Concrete `Game.IndistinguishableWithin` Trade-Off for Plain-Model UC OPRF.** -/
theorem sum_correctProb_le_of_indistinguishableWithin
    [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    {scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {outBits : ℕ → ℕ} {S₁ S₀ : PlainOPRFSim Param BlindedMsg RespMsg}
    {X : Finset (List Bool)} {κ pB pF tS : ℕ} (z : List Bool)
    (hB : ∀ x ∈ X, ∀ p, (scheme.blind κ p x).IsQueryBounded pB)
    (hF : ∀ p st r, (scheme.finalize κ p st r).IsQueryBounded pF)
    (hS : (S₁ κ {1}).IsBounded tS) {ε₁ ε₀ : ℕ → ℕ → ℝ≥0}
    (h1 : Game.IndistinguishableWithin
      (fun (Z : Environment 2 OPRFInput (OPRFOutput Param)
        (RoutedNetQ 2 OPRFInput (PlainOPRFNetQ BlindedMsg RespMsg))
        (RoutedNetR (OPRFOutput Param) (PlainOPRFNetR BlindedMsg RespMsg))) κ' =>
        (exec scheme.toProtocol (dummyAdversary 2 _ _) {1} Z κ' z).eval)
      (fun Z κ' => (exec (foprf scheme.gen outBits).toProtocol S₁ {1} Z κ' z).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' z) q) ε₁)
    (h0 : Game.IndistinguishableWithin
      (fun (Z : Environment 2 OPRFInput (OPRFOutput Param)
        (RoutedNetQ 2 OPRFInput (PlainOPRFNetQ BlindedMsg RespMsg))
        (RoutedNetR (OPRFOutput Param) (PlainOPRFNetR BlindedMsg RespMsg))) κ' =>
        (exec scheme.toProtocol (dummyAdversary 2 _ _) {0} Z κ' z).eval)
      (fun Z κ' => (exec (foprf scheme.gen outBits).toProtocol S₀ {0} Z κ' z).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' z) q) ε₀) :
    ∑ x ∈ X, scheme.correctProb κ x ≤ 1 + (X.card : ℝ≥0) * ((2 : ℝ≥0) ^ outBits κ)⁻¹ +
      (X.card : ℝ≥0) * ε₁ κ (pB + pF + 5) + (X.card : ℝ≥0) * ε₀ κ (5 * tS + 3) := by
  have htr := sum_correctProb_le_one_add_advantage scheme outBits S₁ S₀ X κ z
  have hadv : ∑ x ∈ X,
      (advantage scheme.toProtocol (foprf scheme.gen outBits).toProtocol
        (dummyAdversary 2 _ _) S₁ {1} (corruptClientEnv scheme x) κ z +
      advantage scheme.toProtocol (foprf scheme.gen outBits).toProtocol
        (dummyAdversary 2 _ _) S₀ {0} (corruptServerEnv outBits S₁ x) κ z) ≤
      (X.card : ℝ≥0) * (ε₁ κ (pB + pF + 5) + ε₀ κ (5 * tS + 3)) := by
    refine (Finset.sum_le_sum fun x hx => add_le_add
      (h1 κ (pB + pF + 5) _ (isQueryBounded_corruptClientEnv (hB x hx) hF z))
      (h0 κ (5 * tS + 3) _ (isQueryBounded_corruptServerEnv hS x z))).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul, mul_add]
  rw [← NNReal.coe_le_coe] at htr hadv ⊢; push_cast at htr hadv ⊢; linarith

/-- **Concrete Impossibility against the Dummy Adversary** against `foprf`. -/
theorem not_emulatesDummyWithin_foprf [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    {scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {outBits : ℕ → ℕ} {pB pF : Polynomial ℕ}
    (hB : ∀ κ p x, (scheme.blind κ p x).IsQueryBounded (pB.eval κ))
    (hF : ∀ κ p st r, (scheme.finalize κ p st r).IsQueryBounded (pF.eval κ))
    (X : Finset (List Bool)) (pD : Polynomial ℕ) (ε : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : 1 + (X.card : ℝ≥0) * ((2 : ℝ≥0) ^ outBits κ)⁻¹ +
      (X.card : ℝ≥0) * ε (pB + pF + 5) κ + (X.card : ℝ≥0) * ε (5 * pD + 3) κ <
        ∑ x ∈ X, scheme.correctProb κ x) :
    ¬ EmulatesDummyWithin scheme.toProtocol (foprf scheme.gen outBits).toProtocol pD ε := by
  rintro ⟨S, hS_poly, hadv⟩
  refine not_lt_of_ge ?_ hgap
  have htr := sum_correctProb_le_one_add_advantage scheme outBits S S X κ []
  have hsum : ∑ x ∈ X,
      (advantage scheme.toProtocol (foprf scheme.gen outBits).toProtocol
        (dummyAdversary 2 _ _) S {1} (corruptClientEnv scheme x) κ [] +
      advantage scheme.toProtocol (foprf scheme.gen outBits).toProtocol
        (dummyAdversary 2 _ _) S {0} (corruptServerEnv outBits S x) κ []) ≤
      (X.card : ℝ≥0) * (ε (pB + pF + 5) κ + ε (5 * pD + 3) κ) := by
    refine (Finset.sum_le_sum fun x _ => add_le_add
      (hadv {1} _ _ (corruptClientEnv_polyBounded hB hF x) κ [])
      (hadv {0} _ _ (corruptServerEnv_polyBounded (fun κ' => hS_poly κ' {1}) x) κ [])).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul, mul_add]
  rw [← NNReal.coe_le_coe] at htr hsum ⊢; push_cast at htr hsum ⊢; linarith

/-- **Concrete Impossibility of Plain-Model UC OPRF (`RealizesWithin`)** against `foprf`. -/
theorem not_realizesWithin_foprf [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    {scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {outBits : ℕ → ℕ} {pB pF : Polynomial ℕ}
    (hB : ∀ κ p x, (scheme.blind κ p x).IsQueryBounded (pB.eval κ))
    (hF : ∀ κ p st r, (scheme.finalize κ p st r).IsQueryBounded (pF.eval κ))
    (X : Finset (List Bool)) (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : ∀ pD, SimPolyBound g 1 pD →
      1 + (X.card : ℝ≥0) * ((2 : ℝ≥0) ^ outBits κ)⁻¹ +
        (X.card : ℝ≥0) * ε 1 (pB + pF + 5) κ +
        (X.card : ℝ≥0) * ε 1 (5 * pD + 3) κ < ∑ x ∈ X, scheme.correctProb κ x) :
    ¬ RealizesWithin scheme.toProtocol (foprf scheme.gen outBits) g ε :=
  fun h => h.emulatesDummyWithin.elim fun pD ⟨hg, hd⟩ =>
    not_emulatesDummyWithin_foprf hB hF X pD (ε 1) κ (hgap pD hg) hd

/-- **Asymptotic Plain-Model UC OPRF Impossibility** against `foprf`. -/
theorem not_realizes_foprf [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    {scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {outBits : ℕ → ℕ} {pB pF : Polynomial ℕ}
    (hB : ∀ κ p x, (scheme.blind κ p x).IsQueryBounded (pB.eval κ))
    (hF : ∀ κ p st r, (scheme.finalize κ p st r).IsQueryBounded (pF.eval κ))
    (X : Finset (List Bool)) {c : ℝ≥0} (hc : 0 < c)
    (hcorr : ∀ᶠ κ in Filter.atTop,
      1 + c + (X.card : ℝ≥0) * ((2 : ℝ≥0) ^ outBits κ)⁻¹ ≤ ∑ x ∈ X, scheme.correctProb κ x) :
    ¬ Realizes scheme.toProtocol (foprf scheme.gen outBits) := by
  intro hreal
  obtain ⟨S, pD, hS_poly, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ε₁, hε₁_neg, hε₁⟩ := hsim (pB + pF + 5)
  obtain ⟨ε₀, hε₀_neg, hε₀⟩ := hsim (5 * pD + 3)
  have ht : Filter.Tendsto (fun κ => (X.card : ℝ≥0) * (ε₁ κ + ε₀ κ)) Filter.atTop (nhds 0) := by
    simpa using ((hε₁_neg.add hε₀_neg).const_mul (X.card : ℝ≥0)) 0
  obtain ⟨κ, hκ_corr, hκ_lt⟩ := (hcorr.and (ht.eventually_lt_const hc)).exists
  have htr := sum_correctProb_le_one_add_advantage scheme outBits S S X κ []
  have hsum : ∑ x ∈ X,
      (advantage scheme.toProtocol (foprf scheme.gen outBits).toProtocol
        (dummyAdversary 2 _ _) S {1} (corruptClientEnv scheme x) κ [] +
      advantage scheme.toProtocol (foprf scheme.gen outBits).toProtocol
        (dummyAdversary 2 _ _) S {0} (corruptServerEnv outBits S x) κ []) ≤
      (X.card : ℝ≥0) * (ε₁ κ + ε₀ κ) := by
    refine (Finset.sum_le_sum fun x _ => add_le_add
      (hε₁ {1} _ (corruptClientEnv_polyBounded hB hF x) κ [])
      (hε₀ {0} _ (corruptServerEnv_polyBounded (fun κ' => hS_poly κ' {1}) x) κ [])).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul, mul_add]
  rw [← NNReal.coe_le_coe] at hκ_corr htr hsum; rw [← NNReal.coe_lt_coe] at hκ_lt
  push_cast at hκ_corr htr hsum hκ_lt; linarith

/-- **Plain-Model Impossibility for Perfectly Correct Schemes** (`{[], [false], [true]}`). -/
theorem not_realizes_foprf_of_perfectlyCorrect [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    {scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {outBits : ℕ → ℕ} {pB pF : Polynomial ℕ}
    (hB : ∀ κ p x, (scheme.blind κ p x).IsQueryBounded (pB.eval κ))
    (hF : ∀ κ p st r, (scheme.finalize κ p st r).IsQueryBounded (pF.eval κ))
    (hout : ∀ᶠ κ in Filter.atTop, 1 ≤ outBits κ) (hcorr : scheme.PerfectlyCorrect) :
    ¬ Realizes scheme.toProtocol (foprf scheme.gen outBits) := by
  let X : Finset (List Bool) := {[], [false], [true]}
  have hcard : X.card = 3 := by decide
  refine not_realizes_foprf hB hF X (c := (1 : ℝ≥0) / 2) (by norm_num) ?_
  filter_upwards [hout] with κ hκ
  have hsum : ∑ x ∈ X, scheme.correctProb κ x = 3 := by
    calc ∑ x ∈ X, scheme.correctProb κ x = ∑ _x ∈ X, (1 : ℝ≥0) :=
          Finset.sum_congr rfl fun x _ => hcorr κ x
      _ = 3 := by simp [hcard]
  have hpow : (2 : ℝ≥0) ≤ (2 : ℝ≥0) ^ outBits κ := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0) ≤ 2) hκ
  have hinv : ((2 : ℝ≥0) ^ outBits κ)⁻¹ ≤ (2 : ℝ≥0)⁻¹ := inv_anti₀ (by norm_num) hpow
  rw [hsum, hcard]; rw [← NNReal.coe_le_coe] at hinv ⊢; push_cast at hinv ⊢; linarith
end Environments

/-! ### Closed non-vacuous witnesses -/

private def trivialPlainOPRF : PlainOPRFScheme Unit ℕ (List Bool) (List Bool) ℕ where
  gen _ := pure ()
  keygen _ _ := pure 0
  serverEval _ _ k x := pure (k + x.length)
  blind _ _ x := pure (x, x)
  serverResp _ _ k m := pure (k + m.length)
  finalize _ _ _ r := pure (some r)

private example :
    ¬ Realizes trivialPlainOPRF.toProtocol (foprf trivialPlainOPRF.gen (fun _ => 1)) :=
  not_realizes_foprf_of_perfectlyCorrect (pB := 0) (pF := 0)
    (fun _ _ _ => by rw [Polynomial.eval_zero]; exact .pure _ 0)
    (fun _ _ _ _ => by rw [Polynomial.eval_zero]; exact .pure _ 0)
    (Filter.Eventually.of_forall fun _ => le_rfl)
    fun _ _ => by
      simp [PlainOPRFScheme.correctProb, PlainOPRFScheme.correctGame, trivialPlainOPRF,
        Game.succProbability_pure_true]

private def singleInputOPRF : PlainOPRFScheme Unit Unit (List Bool) Unit Bool where
  gen _ := pure ()
  keygen _ _ := pure ()
  serverEval _ _ _ _ := pure 1
  blind _ _ x := pure ((), x)
  serverResp _ _ _ _ := pure true
  finalize _ _ x _ := pure (if x = [false] then some 1 else none)

private example (κ : ℕ) :
    ∑ x ∈ ({[false], [true]} : Finset (List Bool)), singleInputOPRF.correctProb κ x = 1 := by
  have hne : ([false] : List Bool) ≠ [true] := by decide
  rw [Finset.sum_pair hne]
  simp [PlainOPRFScheme.correctProb, PlainOPRFScheme.correctGame, singleInputOPRF,
    Game.succProbability_pure_true, Game.succProbability_pure_false]

end Cslib.Crypto.Protocols.UC.OPRF
