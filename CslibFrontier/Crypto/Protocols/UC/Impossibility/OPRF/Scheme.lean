/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.OPRF
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Plain-Model Two-Message OPRF Schemes

This module defines `PlainOPRFScheme`, its two-party UC compilation `PlainOPRFScheme.toProtocol`,
and call-budget preservation `PlainOPRFScheme.toProtocol_polyBounded`.

## Main definitions

* `PlainOPRFNetQ`, `PlainOPRFNetR`, `PlainOPRFServerState`, `PlainOPRFClientState`,
  `PlainOPRFSim`, `PlainOPRFScheme`: plain-model two-message OPRF interfaces in namespace
  `Cslib.Crypto.Protocols.UC.OPRF`.

## Main results

* `PlainOPRFScheme.toProtocol_polyBounded`: polynomial call budget `pG + pK + pE + pB + pR + pF`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.OPRF

open Polynomial Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

/-! ### Plain-model two-message OPRF schemes -/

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

end Cslib.Crypto.Protocols.UC.OPRF
