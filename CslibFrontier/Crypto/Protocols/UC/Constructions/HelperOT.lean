/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import Mathlib.Algebra.Group.Defs
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform

/-!
# Three-Party Helper-Assisted UC 1-out-of-2 Oblivious Transfer

This module formalizes a three-party helper-assisted 1-out-of-2 oblivious transfer protocol
`helperOTProtocol M` over an arbitrary finite additive commutative group `M` (`[AddCommGroup M]
[Fintype M]`) and proves that it UC-realizes the ideal three-party oblivious transfer functionality
`HelperOT.fot M` with **exact zero distinguishing advantage** (`advantage = 0`) against arbitrary
malicious static corruptions of any subset `C : Finset (Fin 3)` not containing the helper party
`(2 : Fin 3) ∉ C` (`∅`, `{0}`, `{1}`, and `{0, 1}`), in the call-bounded, pull-based UC
execution model of `CslibFrontier/Crypto/Protocols/UC/Execution.lean` and
`CslibFrontier/Crypto/Protocols/UC/DummyAdversary.lean`. It also proves the matching negative
boundary theorem `helperOT_not_realizes_corruptHelper`: if the helper `2` is corrupted (`C = {2}`),
no simulator achieves distinguishing advantage `< 1 / 2`.

## Protocol construction

Parties are indexed by `Fin 3`: sender `0`, receiver `1`, and helper `2` (taking no input and
producing no output).

1. **Helper preprocessing (`2 ∉ C`):** Helper `2` draws independent uniform setup masks
   `r₀, r₁ : M` (`helperPair : OTMessages M`) and a uniform bit `τ : Bool` (`helperTau`).
   - Over private authenticated channels `2 → 0` and `2 → 1` (`HelperOTNetQ.deliverH2S`,
     `HelperOTNetQ.deliverH2R`), `0` receives `(r₀, r₁)` and `1` receives `(τ, r_τ)` (where
     `r_τ = helperPair.select τ`); the network adversary learns the payload only if the recipient
     is corrupted.
2. **Receiver masked choice (`1 → 0`, authenticated public):** Once honest receiver `1` holds both
   its choice bit `σ : Bool` and its helper token `(τ, r_τ)`, `deliverR2S` releases
   `d = xor σ τ` (`Bool`). A corrupted receiver (`1 ∈ C`) instead injects an arbitrary bit `d*`
   via `corruptR2S d*`.
3. **Sender encrypted transfer (`0 → 1`, authenticated public):** Once honest sender `0` holds its
   message pair `(m₀, m₁) : OTMessages M`, its helper masks `(r₀, r₁)`, and `d`, `deliverS2R`
   releases `c = ⟨m₀ + r.select d, m₁ + r.select (!d)⟩`. A corrupted sender (`0 ∈ C`) injects an
   arbitrary ciphertext pair `c*` via `corruptS2R c*` once `r2sDelivered` holds.
4. **Receiver decryption:** Once `c` arrives (and no abort occurred), honest receiver `1` outputs
   `OTOutput.delivered (c.select σ - r_τ) = OTOutput.delivered (msgs.select σ)`. Explicit abort via
   `HelperOTNetQ.abort` prior to `s2rDelivered` yields `OTOutput.aborted`.

## Scope

* **Model:** Static corruptions in the call-bounded, pull-based UC execution model
  (`Execution.lean`, `DummyAdversary.lean`, adapting [Canetti2020], Section 4); budgets bound oracle
  calls and private coin draws only, leaving local computation unbounded.
* **Relation to literature:** Helper-assisted / commodity-based oblivious transfer is discussed in
  [BonehShoup2023] (Chapter 23); this formalization establishes the self-contained definitions and
  theorems stated below.
* **Namespace and self-contained interface:** The three-party OT types (`OTMessages`, `OTInput`,
  `OTOutput`, `OTStatus`, `OTBackdoor`, `OTBackdoorReply`, `OTState`, `fot`) stay self-contained in
  `Cslib.Crypto.Protocols.UC.HelperOT` rather than importing the two-party `UC.ObliviousTransfer`
  module (added upstream after this development's base commit `9f8afb249e`), keeping them
  non-overlapping against the two-party `UC.fot` interface conventions (extending `0 = sender`,
  `1 = receiver` with inert helper port `2 : Fin 3` and explicit backdoor `.abort`).
* **Malicious-helper boundary:** When `(2 : Fin 3) ∈ C`, the helper can supply `(r₀, r₁)` and
  `(τ*, r*)` with known `τ*` (`C = {2}`) and observe `d = xor σ τ*` on the public `1 → 0` channel,
  immediately recovering `σ`; `helperOT_not_realizes_corruptHelper` proves no simulator can realize
  `HelperOT.fot M` under `C = {2}`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HelperOT.OTMessages`, `OTInput`, `OTOutput`, `OTStatus`,
  `OTBackdoor`, `OTBackdoorReply`, `OTState`, `fot`: three-party ideal 1-out-of-2 OT functionality
  with inert helper `2 : Fin 3` and explicit abort.
* `Cslib.Crypto.Protocols.UC.HelperOT.HelperToken`, `HelperOTNetQ`, `HelperOTNetR`,
  `HelperOTState`, `helperOTProtocol`: the three-party helper-assisted OT protocol.
* `Cslib.Crypto.Protocols.UC.HelperOT.HelperOTSimState`, `helperOTSim`: single universal
  constant-budget (`≤ 4` calls per activation) dummy-adversary simulator for all `(2 : Fin 3) ∉ C`.

## Main results

* `Cslib.Crypto.Protocols.UC.HelperOT.fot_polyBounded`, `helperOTProtocol_polyBounded`,
  `helperOTSim_polyBounded`: constant call-budget bounds `0`, `3`, and `4`.
* `Cslib.Crypto.Protocols.UC.HelperOT.eval_exec_helperOT_dummy_eq`: exact distributional equality
  between the real execution (`helperOTProtocol M` with `dummyAdversary`) and the ideal execution
  (`fot M` with `helperOTSim M`) whenever `(2 : Fin 3) ∉ C`.
* `Cslib.Crypto.Protocols.UC.HelperOT.realizesDummy_helperOT_of_helperHonest`,
  `Cslib.Crypto.Protocols.UC.HelperOT.realizes_helperOT_of_helperHonest`: zero-error UC
  emulation (`advantage = 0`) against the dummy adversary and against every call-bounded adversary
  with linear simulator overhead `X * 5 + 4`, whenever `(2 : Fin 3) ∉ C`.
* `Cslib.Crypto.Protocols.UC.HelperOT.helperOT_not_realizes_corruptHelper`,
  `Cslib.Crypto.Protocols.UC.HelperOT.not_realizes_helperOT`: impossibility (`advantage ≥ 1 / 2`)
  when the helper is corrupted (`C = {2}`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: call-bounded UC execution model.
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023]:
  background on helper-assisted oblivious transfer (Chapter 23).
-/

public section

namespace Cslib.Crypto.Protocols.UC.HelperOT

open Polynomial
open Cslib.Probability
open scoped NNReal ENNReal

/-! ### Three-party ideal 1-out-of-2 OT functionality (`HelperOT.fot`) -/

/-- A pair of messages `(m₀, m₁)` over `M` for 1-out-of-2 oblivious transfer. -/
structure OTMessages (M : Type) : Type where
  /-- Message delivered when the receiver chooses `false`. -/
  m₀ : M
  /-- Message delivered when the receiver chooses `true`. -/
  m₁ : M
  deriving DecidableEq, Repr

/-- Select `m₀` on `false` and `m₁` on `true`. -/
@[expose] def OTMessages.select {M : Type} (msgs : OTMessages M) (b : Bool) : M :=
  if b then msgs.m₁ else msgs.m₀

@[simp] theorem OTMessages.select_false {M : Type} (msgs : OTMessages M) :
    msgs.select false = msgs.m₀ := rfl

@[simp] theorem OTMessages.select_true {M : Type} (msgs : OTMessages M) :
    msgs.select true = msgs.m₁ := rfl

/-- Party-port inputs for `HelperOT.fot`: sender `0` submits `send msgs`, receiver `1` submits
`choose b` and polls `query`; helper `2` has no input/output effect. -/
inductive OTInput (M : Type) : Type
  /-- Sender `0` submits `(m₀, m₁)`. -/
  | send (msgs : OTMessages M)
  /-- Receiver `1` submits choice bit `b`. -/
  | choose (b : Bool)
  /-- Receiver `1` polls for output. -/
  | query
  deriving DecidableEq, Repr

/-- Party-port outputs for `HelperOT.fot`: receiver `1` receives `delivered msg` or `aborted`. -/
inductive OTOutput (M : Type) : Type
  /-- Selected message `m_σ` released to receiver `1`. -/
  | delivered (msg : M)
  /-- Transfer aborted before output delivery. -/
  | aborted
  deriving DecidableEq, Repr

/-- Non-leaking status flags exposed on the backdoor of `HelperOT.fot`. -/
structure OTStatus : Type where
  /-- Whether sender `0` has submitted its message pair. -/
  senderReady : Bool
  /-- Whether receiver `1` has submitted its choice bit. -/
  receiverReady : Bool
  /-- Whether output has been released to receiver `1`. -/
  delivered : Bool
  /-- Whether the transfer has been aborted. -/
  aborted : Bool
  deriving DecidableEq, Repr

/-- Backdoor queries of `HelperOT.fot`. -/
inductive OTBackdoor : Type
  /-- Poll `OTStatus` flags without learning `m₀`, `m₁`, or `b`. -/
  | query
  /-- Release the selected message once both inputs are present and no abort occurred. -/
  | deliver
  /-- Abort the transfer before delivery. -/
  | abort
  deriving DecidableEq, Repr

/-- Backdoor replies of `HelperOT.fot`. -/
inductive OTBackdoorReply : Type
  /-- Non-leaking readiness/delivery/abort flags. -/
  | status (st : OTStatus)
  /-- Acknowledgement of `.deliver` or `.abort`. -/
  | ack
  deriving DecidableEq, Repr

/-- Internal state of `HelperOT.fot`. -/
structure OTState (M : Type) : Type where
  /-- Sender `0`'s write-once message pair. -/
  senderMsgs : Option (OTMessages M) := none
  /-- Receiver `1`'s write-once choice bit. -/
  receiverChoice : Option Bool := none
  /-- Whether output has been delivered to receiver `1`. -/
  delivered : Bool := false
  /-- Whether the transfer has been aborted. -/
  aborted : Bool := false
  deriving DecidableEq, Repr

/-- Extract the public `OTStatus` flags from `OTState`. -/
@[expose] def OTState.status {M : Type} (s : OTState M) : OTStatus where
  senderReady := s.senderMsgs.isSome
  receiverReady := s.receiverChoice.isSome
  delivered := s.delivered
  aborted := s.aborted

/-- Receiver `1`'s observable output in state `s` on `OTInput.query`. -/
@[expose] def OTState.receiverOutput {M : Type} (s : OTState M) : Option (OTOutput M) :=
  if s.aborted then
    some .aborted
  else if s.delivered then
    match s.senderMsgs, s.receiverChoice with
    | some msgs, some b => some (.delivered (msgs.select b))
    | _, _ => none
  else
    none

/-- Three-party ideal 1-out-of-2 oblivious transfer functionality (`0` sender, `1` receiver, `2`
inert helper) with delayed delivery and explicit abort. -/
@[expose] def fot (M : Type) :
    IdealFunctionality 3 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply where
  State := OTState M
  init _ _ := pure {}
  onInput i x s :=
    if i = 0 then
      match x with
      | .send msgs =>
        if s.senderMsgs.isNone then pure (none, { s with senderMsgs := some msgs })
        else pure (none, s)
      | _ => pure (none, s)
    else if i = 1 then
      match x with
      | .choose b =>
        if s.receiverChoice.isNone then pure (none, { s with receiverChoice := some b })
        else pure (none, s)
      | .query => pure (s.receiverOutput, s)
      | _ => pure (none, s)
    else
      pure (none, s)
  onBackdoor q s :=
    match q with
    | .query => pure (.status s.status, s)
    | .deliver =>
      if s.senderMsgs.isSome && s.receiverChoice.isSome && !s.aborted then
        pure (.ack, { s with delivered := true })
      else
        pure (.ack, s)
    | .abort =>
      if !s.delivered then pure (.ack, { s with aborted := true })
      else pure (.ack, s)

/-- `fot M` makes zero oracle calls per activation. -/
theorem fot_polyBounded (M : Type) : (fot M).toProtocol.PolyBounded 0 := fun _ _ => by
  rw [Polynomial.eval_zero]
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | q
  · fin_cases i <;> cases x <;>
      dsimp only [IdealFunctionality.toProtocol, fot, StateT.run]
    all_goals first
      | exact OracleComp.IsCostBounded.pure _ 0
      | (split_ifs <;> exact OracleComp.IsCostBounded.pure _ 0)
  · cases q <;> dsimp only [IdealFunctionality.toProtocol, fot, StateT.run]
    all_goals try split_ifs
    all_goals exact Machine.isQueryBounded_sample (OracleComp.IsCostBounded.pure _ 0)

/-! ### Three-party helper-assisted OT protocol (`helperOTProtocol`) -/

/-- Receiver's setup token `(τ, r_τ)` sent privately by helper `2`. -/
structure HelperToken (M : Type) : Type where
  /-- Random selector bit `τ`. -/
  tau : Bool
  /-- Selected mask `r_τ`. -/
  mask : M
  deriving DecidableEq, Repr

/-- Network-port queries of `helperOTProtocol`: channel deliveries and corrupt-party injections. -/
inductive HelperOTNetQ (M : Type) : Type
  /-- Deliver helper's mask pair `(r₀, r₁)` over private channel `2 → 0`. -/
  | deliverH2S
  /-- Deliver helper's token `(τ, r_τ)` over private channel `2 → 1`. -/
  | deliverH2R
  /-- Deliver receiver `1`'s masked choice bit `d = xor σ τ` over authenticated channel `1 → 0`. -/
  | deliverR2S
  /-- Deliver sender `0`'s encrypted pair `c` over authenticated channel `0 → 1`. -/
  | deliverS2R
  /-- Corrupted helper `2` injects `(r₀, r₁)` to sender `0` (effective iff `2 ∈ C`). -/
  | corruptH2S (pair : OTMessages M)
  /-- Corrupted helper `2` injects `(τ, r)` to receiver `1` (effective iff `2 ∈ C`). -/
  | corruptH2R (tok : HelperToken M)
  /-- Corrupted receiver `1` injects bit `d` to sender `0` (effective iff `1 ∈ C`). -/
  | corruptR2S (d : Bool)
  /-- Corrupted sender `0` injects ciphertext pair `c` to receiver `1` (effective iff `0 ∈ C`). -/
  | corruptS2R (cipher : OTMessages M)
  /-- Abort the transfer before `s2rDelivered`. -/
  | abort
  deriving DecidableEq, Repr

/-- Network-port replies of `helperOTProtocol`. -/
inductive HelperOTNetR (M : Type) : Type
  /-- Acknowledgement reply. -/
  | ack
  /-- Private helper-to-sender pair (revealed iff `0 ∈ C`). -/
  | helperPair (pair : Option (OTMessages M))
  /-- Private helper-to-receiver token (revealed iff `1 ∈ C`). -/
  | helperToken (tok : Option (HelperToken M))
  /-- Public authenticated bit `1 → 0`. -/
  | bitMsg (d : Option Bool)
  /-- Public authenticated ciphertext pair `0 → 1`. -/
  | pairMsg (cipher : Option (OTMessages M))
  deriving DecidableEq, Repr

/-- Internal state of `helperOTProtocol`. -/
structure HelperOTState (M : Type) : Type where
  /-- Honest helper `2`'s uniformly sampled mask pair (populated iff `2 ∉ C`). -/
  helperPair : Option (OTMessages M) := none
  /-- Honest helper `2`'s uniformly sampled selector bit (populated iff `2 ∉ C`). -/
  helperTau : Bool := false
  /-- Honest sender `0`'s write-once message pair. -/
  senderMsgs : Option (OTMessages M) := none
  /-- Honest receiver `1`'s write-once choice bit. -/
  receiverChoice : Option Bool := none
  /-- Whether `2 → 0` has been delivered. -/
  h2sDelivered : Bool := false
  /-- Whether `2 → 1` has been delivered. -/
  h2rDelivered : Bool := false
  /-- Whether `1 → 0` has been delivered. -/
  r2sDelivered : Bool := false
  /-- Whether `0 → 1` has been delivered. -/
  s2rDelivered : Bool := false
  /-- Whether the protocol has aborted prior to `s2rDelivered`. -/
  aborted : Bool := false
  /-- Setup pair injected when helper `2 ∈ C`. -/
  corruptPairH2S : Option (OTMessages M) := none
  /-- Setup token injected when helper `2 ∈ C`. -/
  corruptTokH2R : Option (HelperToken M) := none
  /-- Delivered bit on `1 → 0`. -/
  sentD : Option Bool := none
  /-- Delivered ciphertext pair on `0 → 1`. -/
  sentCipher : Option (OTMessages M) := none
  deriving DecidableEq, Repr

/-- Setup mask pair held by sender `0` once `2 → 0` is delivered. -/
@[expose] def HelperOTState.effectivePair {M : Type} (C : Finset (Fin 3)) (s : HelperOTState M) :
    Option (OTMessages M) :=
  if (2 : Fin 3) ∈ C then s.corruptPairH2S else s.helperPair

/-- Setup token `(τ, r_τ)` held by receiver `1` once `2 → 1` is delivered. -/
@[expose] def HelperOTState.effectiveToken {M : Type} (C : Finset (Fin 3)) (s : HelperOTState M) :
    Option (HelperToken M) :=
  if (2 : Fin 3) ∈ C then s.corruptTokH2R
  else s.helperPair.map fun p => ⟨s.helperTau, p.select s.helperTau⟩

/-- Honest receiver `1`'s decrypted output when queried in state `s`. -/
@[expose] def HelperOTState.receiverOut {M : Type} [AddCommGroup M] (C : Finset (Fin 3))
    (s : HelperOTState M) : Option (OTOutput M) :=
  if (1 : Fin 3) ∈ C then none
  else if s.aborted then some .aborted
  else if s.s2rDelivered then
    match s.receiverChoice, s.effectiveToken C, s.sentCipher with
    | some b, some tok, some c => some (.delivered (c.select b - tok.mask))
    | _, _, _ => none
  else none

/-- Network transition function of `helperOTProtocol`. -/
@[expose] def helperOTNetStep {M : Type} [AddCommGroup M] (C : Finset (Fin 3))
    (q : HelperOTNetQ M) (s : HelperOTState M) : HelperOTNetR M × HelperOTState M :=
  match q with
  | .deliverH2S =>
    if (2 : Fin 3) ∈ C || s.h2sDelivered then (.helperPair none, s)
    else (.helperPair (if (0 : Fin 3) ∈ C then s.helperPair else none),
      { s with h2sDelivered := true })
  | .deliverH2R =>
    if (2 : Fin 3) ∈ C || s.h2rDelivered then (.helperToken none, s)
    else (.helperToken (if (1 : Fin 3) ∈ C then s.effectiveToken C else none),
      { s with h2rDelivered := true })
  | .deliverR2S =>
    if (1 : Fin 3) ∈ C || s.r2sDelivered || !s.h2rDelivered then (.bitMsg none, s)
    else
      match s.receiverChoice, s.effectiveToken C with
      | some b, some tok =>
        (.bitMsg (some (xor b tok.tau)),
          { s with r2sDelivered := true, sentD := some (xor b tok.tau) })
      | _, _ => (.bitMsg none, s)
  | .deliverS2R =>
    if (0 : Fin 3) ∈ C || s.s2rDelivered || !s.h2sDelivered || !s.r2sDelivered || s.aborted then
      (.pairMsg none, s)
    else
      match s.senderMsgs, s.effectivePair C, s.sentD with
      | some msgs, some r, some d =>
        (.pairMsg (some ⟨msgs.m₀ + r.select d, msgs.m₁ + r.select (!d)⟩),
          { s with
            s2rDelivered := true
            sentCipher := some ⟨msgs.m₀ + r.select d, msgs.m₁ + r.select (!d)⟩ })
      | _, _, _ => (.pairMsg none, s)
  | .corruptH2S pair =>
    if (2 : Fin 3) ∈ C && !s.h2sDelivered then
      (.ack, { s with h2sDelivered := true, corruptPairH2S := some pair })
    else (.ack, s)
  | .corruptH2R tok =>
    if (2 : Fin 3) ∈ C && !s.h2rDelivered then
      (.ack, { s with h2rDelivered := true, corruptTokH2R := some tok })
    else (.ack, s)
  | .corruptR2S d =>
    if (1 : Fin 3) ∈ C && !s.r2sDelivered then
      (.ack, { s with r2sDelivered := true, sentD := some d })
    else (.ack, s)
  | .corruptS2R cipher =>
    if (0 : Fin 3) ∈ C && !s.s2rDelivered && s.r2sDelivered && !s.aborted then
      (.ack, { s with s2rDelivered := true, sentCipher := some cipher })
    else (.ack, s)
  | .abort =>
    if !s.s2rDelivered then (.ack, { s with aborted := true })
    else (.ack, s)

/-- Three-party helper-assisted 1-out-of-2 oblivious transfer protocol over `(M, +)`.
When helper `2 ∉ C`, helper `2` draws uniform `(r₀, r₁) : M × M` and `τ : Bool` at setup and
delivers `(r₀, r₁)` to `0` and `(τ, r_τ)` to `1` over private channels; receiver `1` announces
`d = xor σ τ` and sender `0` responds with `(m₀ + r_d, m₁ + r_{!d})` over public authenticated
channels. -/
@[expose] noncomputable def helperOTProtocol (M : Type) [AddCommGroup M] [Fintype M] :
    Protocol 3 (OTInput M) (OTOutput M) (HelperOTNetQ M) (HelperOTNetR M) :=
  fun _ C => {
    State := HelperOTState M
    init :=
      if (2 : Fin 3) ∈ C then pure {}
      else do
        let r0 ← ProbComp.uniform M
        let r1 ← ProbComp.uniform M
        let tau ← ProbComp.uniform Bool
        return { helperPair := some ⟨r0, r1⟩, helperTau := tau }
    handle
      | .inl (i, x) => fun s =>
        if i = 0 then
          if (0 : Fin 3) ∈ C then pure (none, s)
          else
            match x with
            | .send msgs =>
              if s.senderMsgs.isNone then pure (none, { s with senderMsgs := some msgs })
              else pure (none, s)
            | _ => pure (none, s)
        else if i = 1 then
          if (1 : Fin 3) ∈ C then pure (none, s)
          else
            match x with
            | .choose b =>
              if s.receiverChoice.isNone then pure (none, { s with receiverChoice := some b })
              else pure (none, s)
            | .query => pure (s.receiverOut C, s)
            | _ => pure (none, s)
        else pure (none, s)
      | .inr q => fun s => pure (helperOTNetStep C q s) }

private theorem isQueryBounded_uniform (α : Type) [Fintype α] [Nonempty α] :
    (ProbComp.uniform α).IsQueryBounded 1 := by
  dsimp only [OracleComp.IsQueryBounded, ProbComp.uniform, ProbComp.unifFin]
  rw [PFunctor.FreeM.map_eq_map, OracleComp.isCostBounded_map_iff]
  exact OracleComp.IsCostBounded.query _

/-- `helperOTProtocol M` makes at most 3 calls in `init` and 0 calls per `handle` activation. -/
theorem helperOTProtocol_polyBounded (M : Type) [AddCommGroup M] [Fintype M] :
    (helperOTProtocol M).PolyBounded 3 := fun _ C => by
  rw [Polynomial.eval_ofNat]
  refine ⟨?_, fun q s => ?_⟩
  · by_cases h2 : (2 : Fin 3) ∈ C
    · simp only [helperOTProtocol, h2, ↓reduceIte]
      exact OracleComp.IsCostBounded.pure _ 3
    · simp only [helperOTProtocol, h2, ↓reduceIte]
      exact ((isQueryBounded_uniform M).bind fun _ =>
        (isQueryBounded_uniform M).bind fun _ =>
          (isQueryBounded_uniform Bool).bind fun _ =>
            OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  · rcases q with ⟨i, x⟩ | q
    · fin_cases i <;> cases x <;>
        dsimp only [helperOTProtocol, StateT.run]
      all_goals first
        | exact OracleComp.IsCostBounded.pure _ 3
        | (split_ifs <;> exact OracleComp.IsCostBounded.pure _ 3)
    · exact OracleComp.IsCostBounded.pure _ 3

/-! ### Universal dummy-adversary simulator `helperOTSim` (`2 ∉ C`) -/

/-- State of the dummy-adversary simulator `helperOTSim` when helper `2` is honest (`2 ∉ C`). -/
structure HelperOTSimState (M : Type) : Type where
  /-- Simulated helper pair `(r₀, r₁)` (populated for `0 ∈ C`; duplicated `(r_τ, r_τ)` via
  `⟨rTau, rTau⟩` for `0 ∉ C, 1 ∈ C`; placeholder `⟨0, 0⟩` for `0 ∉ C, 1 ∉ C`). -/
  pair : OTMessages M
  /-- Simulated helper bit `τ` (used when `1 ∈ C`). -/
  tau : Bool := false
  /-- Whether `2 → 0` has been delivered. -/
  h2sDelivered : Bool := false
  /-- Whether `2 → 1` has been delivered. -/
  h2rDelivered : Bool := false
  /-- Whether `1 → 0` has been delivered. -/
  r2sDelivered : Bool := false
  /-- Whether `0 → 1` has been delivered. -/
  s2rDelivered : Bool := false
  /-- Whether the transfer was aborted before `s2rDelivered`. -/
  aborted : Bool := false
  /-- Bit `d` announced or injected on `1 → 0`. -/
  sentD : Option Bool := none
  /-- Ciphertext pair announced or injected on `0 → 1`. -/
  sentCipher : Option (OTMessages M) := none
  deriving DecidableEq, Repr

/-- Query helper for `helperOTSimHandle` targeting `fot`'s routed network port. -/
@[expose] def helperOTSimQuery {M : Type}
    (q : RoutedNetQ 3 (OTInput M) OTBackdoor) :
    ProbOracleComp (netSpec (RoutedNetQ 3 (OTInput M) OTBackdoor)
      (RoutedNetR (OTOutput M) OTBackdoorReply))
      (RoutedNetR (OTOutput M) OTBackdoorReply) :=
  ProbOracleComp.query q

/-- Ciphertext built by `helperOTSimHandle` in `C = {1}` from the extracted selected message
`mSel` and independent random dummy ciphertext `dummy`. -/
@[expose] def helperOTSimCipher {M : Type} [Add M] (tau d : Bool) (pair : OTMessages M)
    (mSel dummy : M) : OTMessages M :=
  if xor d tau then ⟨dummy, mSel + pair.select tau⟩ else ⟨mSel + pair.select tau, dummy⟩

/-- Ideal network step helper for `helperOTSim` handling a single routed query. -/
@[expose] noncomputable def helperOTSimHandle {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3))
    (q : RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
    (s : HelperOTSimState M) :
    ProbOracleComp (netSpec (RoutedNetQ 3 (OTInput M) OTBackdoor)
      (RoutedNetR (OTOutput M) OTBackdoorReply))
      (RoutedNetR (OTOutput M) (HelperOTNetR M) × HelperOTSimState M) :=
  match q with
  | .inl _ => pure (.inl none, s)
  | .inr .deliverH2S =>
    if s.h2sDelivered then pure (.inr (.helperPair none), s)
    else pure (.inr (.helperPair (if (0 : Fin 3) ∈ C then some s.pair else none)),
      { s with h2sDelivered := true })
  | .inr .deliverH2R =>
    if s.h2rDelivered then pure (.inr (.helperToken none), s)
    else pure
      (.inr (.helperToken (if (1 : Fin 3) ∈ C then some ⟨s.tau, s.pair.select s.tau⟩ else none)),
        { s with h2rDelivered := true })
  | .inr .deliverR2S =>
    if (1 : Fin 3) ∈ C || s.r2sDelivered || !s.h2rDelivered then
      pure (.inr (.bitMsg none), s)
    else do
      match ← helperOTSimQuery (.inr .query) with
      | .inr (.status st) =>
        if st.receiverReady then
          let d ← ProbOracleComp.sample (ProbComp.uniform Bool)
          return (.inr (.bitMsg (some d)), { s with r2sDelivered := true, sentD := some d })
        else
          return (.inr (.bitMsg none), s)
      | _ => pure (.inr (.bitMsg none), s)
  | .inr .deliverS2R =>
    if (0 : Fin 3) ∈ C || s.s2rDelivered || !s.h2sDelivered || !s.r2sDelivered || s.aborted then
      pure (.inr (.pairMsg none), s)
    else do
      match ← helperOTSimQuery (.inr .query) with
      | .inr (.status st) =>
        if st.senderReady && !st.aborted then
          let _ ← helperOTSimQuery (.inr .deliver)
          if (1 : Fin 3) ∈ C then
            match ← helperOTSimQuery (.inl (1, .query)), s.sentD with
            | .inl (some (.delivered mSel)), some d =>
              let dummy ← ProbOracleComp.sample (ProbComp.uniform M)
              return (.inr (.pairMsg (some (helperOTSimCipher s.tau d s.pair mSel dummy))),
                { s with
                  s2rDelivered := true
                  sentCipher := some (helperOTSimCipher s.tau d s.pair mSel dummy) })
            | _, _ => return (.inr (.pairMsg none), s)
          else
            let c0 ← ProbOracleComp.sample (ProbComp.uniform M)
            let c1 ← ProbOracleComp.sample (ProbComp.uniform M)
            return (.inr (.pairMsg (some ⟨c0, c1⟩)),
              { s with s2rDelivered := true, sentCipher := some ⟨c0, c1⟩ })
        else
          return (.inr (.pairMsg none), s)
      | _ => pure (.inr (.pairMsg none), s)
  | .inr (.corruptH2S _) => pure (.inr .ack, s)
  | .inr (.corruptH2R _) => pure (.inr .ack, s)
  | .inr (.corruptR2S d) =>
    if (1 : Fin 3) ∈ C && !s.r2sDelivered then
      if (0 : Fin 3) ∉ C then do
        let _ ← helperOTSimQuery (.inl (1, .choose (xor d s.tau)))
        return (.inr .ack, { s with r2sDelivered := true, sentD := some d })
      else
        pure (.inr .ack, { s with r2sDelivered := true, sentD := some d })
    else pure (.inr .ack, s)
  | .inr (.corruptS2R cipher) =>
    if (0 : Fin 3) ∈ C && !s.s2rDelivered && s.r2sDelivered && !s.aborted then
      if (1 : Fin 3) ∉ C then
        match s.sentD with
        | some d => do
          let _ ← helperOTSimQuery (.inl (0, .send ⟨cipher.m₀ - s.pair.select d,
            cipher.m₁ - s.pair.select (!d)⟩))
          let _ ← helperOTSimQuery (.inr .deliver)
          return (.inr .ack, { s with s2rDelivered := true, sentCipher := some cipher })
        | none => pure (.inr .ack, s)
      else pure (.inr .ack, { s with s2rDelivered := true, sentCipher := some cipher })
    else pure (.inr .ack, s)
  | .inr .abort =>
    if !s.s2rDelivered then do
      let _ ← helperOTSimQuery (.inr .abort)
      return (.inr .ack, { s with aborted := true })
    else pure (.inr .ack, s)

/-- Initial state sampler of `helperOTSim` when helper `2 ∉ C`. -/
@[expose] noncomputable def helperOTSimInit (M : Type) [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) : ProbComp (HelperOTSimState M) :=
  if (0 : Fin 3) ∈ C then
    if (1 : Fin 3) ∈ C then do
      let r0 ← ProbComp.uniform M
      let r1 ← ProbComp.uniform M
      let tau ← ProbComp.uniform Bool
      return { pair := ⟨r0, r1⟩, tau := tau }
    else do
      let r0 ← ProbComp.uniform M
      let r1 ← ProbComp.uniform M
      return { pair := ⟨r0, r1⟩, tau := false }
  else if (1 : Fin 3) ∈ C then do
    let tau ← ProbComp.uniform Bool
    let rTau ← ProbComp.uniform M
    return { pair := ⟨rTau, rTau⟩, tau := tau }
  else
    pure { pair := ⟨0, 0⟩, tau := false }

/-- Universal dummy-adversary simulator for `helperOTProtocol M` realizing `HelperOT.fot M`
for every corruption set `C` with `(2 : Fin 3) ∉ C`. -/
@[expose] noncomputable def helperOTSim (M : Type) [AddCommGroup M] [Fintype M] :
    Adversary 3 (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M))
      (RoutedNetQ 3 (OTInput M) OTBackdoor) (RoutedNetR (OTOutput M) OTBackdoorReply) :=
  fun _ C => {
    State := HelperOTSimState M
    init := helperOTSimInit M C
    handle q s := helperOTSimHandle C q s }

private theorem isQB_query {ι : Type} {spec : ι → Type} (q : ι) :
    (OracleComp.query q : OracleComp spec (spec q)).IsQueryBounded 1 :=
  OracleComp.IsCostBounded.query q

private theorem isQB_bind {ι : Type} {spec : ι → Type} {α β : Type}
    {p : OracleComp spec α} {f : α → OracleComp spec β} {m n k : ℕ}
    (hp : p.IsQueryBounded m) (hf : ∀ a, (f a).IsQueryBounded n) (hle : m + n ≤ k) :
    (p >>= f).IsQueryBounded k :=
  (hp.bind hf).mono hle

private theorem helperOTSim_deliverS2R_isQB (M : Type) [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (s : HelperOTSimState M) :
    (helperOTSimHandle C (.inr .deliverS2R) s).IsQueryBounded 4 := by
  dsimp only [helperOTSimHandle, helperOTSimQuery]
  split_ifs
  all_goals first
    | exact OracleComp.IsCostBounded.pure _ 4
    | (refine isQB_bind (n := 3) (isQB_query _) (fun r => ?_) (by decide)
       rcases r with _ | (_ | _ | _) <;> try exact OracleComp.IsCostBounded.pure _ 3
       dsimp only
       split_ifs
       · refine isQB_bind (n := 2) (isQB_query _) (fun _ => ?_) (by decide)
         first
         | exact (Machine.isQueryBounded_sample (isQueryBounded_uniform M)).bind fun _ =>
             (Machine.isQueryBounded_sample (isQueryBounded_uniform M)).bind fun _ =>
               OracleComp.IsCostBounded.pure _ 0
         | (refine isQB_bind (n := 1) (isQB_query _) (fun r1 => ?_) (by decide)
            rcases r1 with (⟨_ | (_ | _)⟩ | _) <;>
              try exact OracleComp.IsCostBounded.pure _ 1
            cases s.sentD with
            | none => exact OracleComp.IsCostBounded.pure _ 1
            | some _ =>
              exact (Machine.isQueryBounded_sample (isQueryBounded_uniform M)).bind
                fun _ => OracleComp.IsCostBounded.pure _ 0)
       · exact OracleComp.IsCostBounded.pure _ 3)

private theorem helperOTSimHandle_isQB (M : Type) [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (q : HelperOTNetQ M) (s : HelperOTSimState M) :
    (helperOTSimHandle C (.inr q) s).IsQueryBounded 4 := by
  cases q with
  | deliverH2S | deliverH2R | corruptH2S _ | corruptH2R _ =>
    dsimp only [helperOTSimHandle]
    first
    | exact OracleComp.IsCostBounded.pure _ 4
    | (split_ifs <;> exact OracleComp.IsCostBounded.pure _ 4)
  | deliverR2S =>
    dsimp only [helperOTSimHandle, helperOTSimQuery]
    split_ifs
    · exact OracleComp.IsCostBounded.pure _ 4
    · refine isQB_bind (n := 1) (isQB_query _) (fun r => ?_) (by decide)
      rcases r with _ | (_ | _ | _) <;> try exact OracleComp.IsCostBounded.pure _ 1
      dsimp only
      split_ifs
      · exact (Machine.isQueryBounded_sample (isQueryBounded_uniform Bool)).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0
      · exact OracleComp.IsCostBounded.pure _ 1
  | deliverS2R => exact helperOTSim_deliverS2R_isQB M C s
  | corruptR2S _ | abort =>
    dsimp only [helperOTSimHandle, helperOTSimQuery]
    split_ifs
    all_goals first
      | exact OracleComp.IsCostBounded.pure _ 4
      | exact isQB_bind (n := 0) (isQB_query _) (fun _ => OracleComp.IsCostBounded.pure _ 0)
          (by decide)
  | corruptS2R _ =>
    dsimp only [helperOTSimHandle, helperOTSimQuery]
    split_ifs
    all_goals first
      | exact OracleComp.IsCostBounded.pure _ 4
      | cases s.sentD with
        | none => exact OracleComp.IsCostBounded.pure _ 4
        | some _ =>
          exact isQB_bind (n := 1) (isQB_query _) (fun _ =>
            isQB_bind (n := 0) (isQB_query _) (fun _ => OracleComp.IsCostBounded.pure _ 0)
              (by decide)) (by decide)

/-- `helperOTSim M` makes at most 4 calls per activation across `init` and `handle`. -/
theorem helperOTSim_polyBounded (M : Type) [AddCommGroup M] [Fintype M] :
    (helperOTSim M).PolyBounded 4 := fun _ C => by
  rw [Polynomial.eval_ofNat]
  refine ⟨?_, fun q s => ?_⟩
  · dsimp only [helperOTSim, helperOTSimInit]
    split_ifs
    · exact ((isQueryBounded_uniform M).bind fun _ =>
        (isQueryBounded_uniform M).bind fun _ =>
          (isQueryBounded_uniform Bool).bind fun _ =>
            OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    · exact ((isQueryBounded_uniform M).bind fun _ =>
        (isQueryBounded_uniform M).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    · exact ((isQueryBounded_uniform Bool).bind fun _ =>
        (isQueryBounded_uniform M).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    · exact OracleComp.IsCostBounded.pure _ 4
  · rcases q with _ | q
    · exact OracleComp.IsCostBounded.pure _ 4
    · exact helperOTSimHandle_isQB M C q s

/-! ### Self-contained probabilistic kernel-intertwining lemma -/

private theorem eval_runFrom_eq_of_kernel {ι : Type} {E : ι → Type} {α : Type}
    (M₁ M₂ : Machine OracleSpec.empty E) (kernel : M₂.State → PMF M₁.State)
    (inv : M₂.State → Prop)
    (inv_step : ∀ q s₂ r s₂', inv s₂ →
      (r, s₂') ∈ (Machine.closeEval ((M₂.handle q).run s₂)).support → inv s₂')
    (step_eq : ∀ q s₂, inv s₂ →
      (kernel s₂).bind (fun s₁ => Machine.closeEval ((M₁.handle q).run s₁)) =
        (Machine.closeEval ((M₂.handle q).run s₂)).bind
          (fun (r, s₂') => (kernel s₂').map (r, ·)))
    (prog : ProbOracleComp E α) (s₂ : M₂.State) (hs₂ : inv s₂) :
    (kernel s₂).bind (fun s₁ => Machine.closeEval (M₁.runFrom prog s₁)) =
      (Machine.closeEval (M₂.runFrom prog s₂)).bind (fun (a, s₂') => (kernel s₂').map (a, ·)) := by
  induction prog using OracleComp.induction generalizing s₂ with
  | pure a =>
    simp only [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_bind]
    rfl
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind]
    rcases q with k | q
    · have hsample : (OracleComp.query (Sum.inl k) : ProbOracleComp E (Fin (k + 1))) =
          ProbOracleComp.sample (ProbComp.unifFin k) := rfl
      simp only [Machine.runFrom_bind, hsample, Machine.runFrom_sample,
        Machine.closeEval_bind, Machine.closeEval_map, Machine.closeEval_sample,
        PMF.bind_map, PMF.bind_bind]
      rw [PMF.bind_comm]
      exact congrArg (PMF.bind (ProbComp.eval (ProbComp.unifFin k)))
        (funext fun a => ih a s₂ hs₂)
    · have hq : (OracleComp.query (Sum.inr q) : ProbOracleComp E (E q)) =
          ProbOracleComp.query q := rfl
      simp only [Machine.runFrom_bind, hq, Machine.runFrom_query, Machine.closeEval_bind,
        PMF.bind_bind]
      calc
        (kernel s₂).bind (fun s₁ =>
            (Machine.closeEval ((M₁.handle q).run s₁)).bind
              fun x => Machine.closeEval (M₁.runFrom (cont x.fst) x.snd))
            = ((kernel s₂).bind (fun s₁ => Machine.closeEval ((M₁.handle q).run s₁))).bind
                fun x => Machine.closeEval (M₁.runFrom (cont x.fst) x.snd) := by
                rw [PMF.bind_bind]
        _ = ((Machine.closeEval ((M₂.handle q).run s₂)).bind
              (fun (r, s₂') => (kernel s₂').map (r, ·))).bind
                fun x => Machine.closeEval (M₁.runFrom (cont x.fst) x.snd) := by
                rw [step_eq q s₂ hs₂]
        _ = (Machine.closeEval ((M₂.handle q).run s₂)).bind
              (fun x => (kernel x.snd).bind fun s₁ =>
                Machine.closeEval (M₁.runFrom (cont x.fst) s₁)) := by
                simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
        _ = (Machine.closeEval ((M₂.handle q).run s₂)).bind
              (fun x => (Machine.closeEval (M₂.runFrom (cont x.fst) x.snd)).bind
                fun (a, s₂') => (kernel s₂').map (a, ·)) := by
                refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨r, s₂'⟩ hx => ?_
                exact ih r s₂' (inv_step q s₂ r s₂' hs₂ hx)
        _ = _ := by rfl

private theorem eval_run_eq_of_kernel {ι : Type} {E : ι → Type} {α : Type}
    (M₁ M₂ : Machine OracleSpec.empty E) (kernel : M₂.State → PMF M₁.State)
    (inv : M₂.State → Prop)
    (inv_init : ∀ s₂ ∈ (ProbComp.eval M₂.init).support, inv s₂)
    (init_eq : ProbComp.eval M₁.init = (ProbComp.eval M₂.init).bind kernel)
    (inv_step : ∀ q s₂ r s₂', inv s₂ →
      (r, s₂') ∈ (Machine.closeEval ((M₂.handle q).run s₂)).support → inv s₂')
    (step_eq : ∀ q s₂, inv s₂ →
      (kernel s₂).bind (fun s₁ => Machine.closeEval ((M₁.handle q).run s₁)) =
        (Machine.closeEval ((M₂.handle q).run s₂)).bind
          (fun (r, s₂') => (kernel s₂').map (r, ·)))
    (prog : ProbOracleComp E α) :
    ProbComp.eval (M₁.run prog) = ProbComp.eval (M₂.run prog) := by
  have hrun (M : Machine OracleSpec.empty E) :
      ProbComp.eval (M.run prog) =
        (ProbComp.eval M.init).bind
          fun s => (Machine.closeEval (M.runFrom prog s)).map Prod.fst := by
    simp only [Machine.run, Machine.link, Machine.closeProgram_bind, Machine.closeProgram_sample,
      ProbComp.eval_bind, Machine.closeProgram_map, ProbComp.eval_map, Machine.closeEval]
  rw [hrun M₁, hrun M₂, init_eq, PMF.bind_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun s₂ hs₂ => ?_
  have h := congrArg (PMF.map Prod.fst)
    (eval_runFrom_eq_of_kernel M₁ M₂ kernel inv inv_step step_eq prog s₂ (inv_init s₂ hs₂))
  have hmc : ∀ {β : Type} (p : PMF β) (a : α), (p.map fun _ => a) = PMF.pure a :=
    fun p a => PMF.map_const p a
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, hmc] at h
  exact h

/-! ### Coupling invariant and kernel between ideal and real states (`2 ∉ C`) -/

private structure SimInv {M : Type} [AddCommGroup M] (C : Finset (Fin 3))
    (s : HelperOTSimState M × OTState M) : Prop where
  aborted_eq : s.fst.aborted = s.snd.aborted
  delivered_eq :
    if (0 : Fin 3) ∈ C ∧ (1 : Fin 3) ∈ C then True else s.fst.s2rDelivered = s.snd.delivered
  r2s_spec : s.fst.r2sDelivered = true → ∃ d, s.fst.sentD = some d ∧
    ((1 : Fin 3) ∈ C → (0 : Fin 3) ∉ C → s.snd.receiverChoice = some (xor d s.fst.tau)) ∧
    ((1 : Fin 3) ∉ C → s.snd.receiverChoice.isSome)
  s2r_spec : s.fst.s2rDelivered = true → ∃ d c, s.fst.sentD = some d ∧
    s.fst.sentCipher = some c ∧
    ((0 : Fin 3) ∈ C → (1 : Fin 3) ∉ C →
      s.snd.senderMsgs = some ⟨c.m₀ - s.fst.pair.select d, c.m₁ - s.fst.pair.select (!d)⟩) ∧
    ((0 : Fin 3) ∉ C → (1 : Fin 3) ∉ C → s.snd.senderMsgs.isSome ∧ s.snd.receiverChoice.isSome) ∧
    ((0 : Fin 3) ∉ C → (1 : Fin 3) ∈ C → s.snd.senderMsgs.isSome ∧ s.snd.receiverChoice.isSome)
  pre_r2s_choice : (1 : Fin 3) ∈ C → s.fst.r2sDelivered = false → s.snd.receiverChoice = none
  pre_s2r_msgs : (0 : Fin 3) ∈ C → s.fst.s2rDelivered = false → s.snd.senderMsgs = none
  corrupt_both_idle : (0 : Fin 3) ∈ C → (1 : Fin 3) ∈ C →
    s.snd.senderMsgs = none ∧ s.snd.receiverChoice = none ∧ s.snd.delivered = false
  no_abort_after_s2r : s.fst.s2rDelivered = true → s.fst.aborted = false
  r2s_implies_h2r : (1 : Fin 3) ∉ C → s.fst.r2sDelivered = true → s.fst.h2rDelivered = true
  s2r_implies_h2s : (0 : Fin 3) ∉ C → s.fst.s2rDelivered = true → s.fst.h2sDelivered = true
  s2r_implies_r2s : s.fst.s2rDelivered = true → s.fst.r2sDelivered = true

private noncomputable def kernelTauPMF {M : Type} (C : Finset (Fin 3))
    (s : HelperOTSimState M × OTState M) : PMF Bool :=
  if (1 : Fin 3) ∈ C then PMF.pure s.fst.tau
  else if s.fst.r2sDelivered then
    match s.snd.receiverChoice, s.fst.sentD with
    | some b, some d => PMF.pure (xor b d)
    | _, _ => PMF.uniformOfFintype Bool
  else PMF.uniformOfFintype Bool

private noncomputable def kernelPairPMF {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (s : HelperOTSimState M × OTState M) : PMF (OTMessages M) :=
  if (0 : Fin 3) ∈ C then PMF.pure s.fst.pair
  else if (1 : Fin 3) ∈ C then
    if s.fst.s2rDelivered then
      match s.snd.senderMsgs, s.fst.sentCipher, s.fst.sentD with
      | some msgs, some c, some d =>
        PMF.pure (if s.fst.tau then
          ⟨c.select (!(xor d s.fst.tau)) - msgs.select (!(xor d s.fst.tau)), s.fst.pair.m₁⟩
        else
          ⟨s.fst.pair.m₀, c.select (!(xor d s.fst.tau)) - msgs.select (!(xor d s.fst.tau))⟩)
      | _, _, _ => PMF.pure ⟨0, 0⟩
    else
      (PMF.uniformOfFintype M).map fun other =>
        if s.fst.tau then ⟨other, s.fst.pair.m₁⟩ else ⟨s.fst.pair.m₀, other⟩
  else
    if s.fst.s2rDelivered then
      match s.snd.senderMsgs, s.fst.sentCipher, s.fst.sentD with
      | some msgs, some c, some d =>
        PMF.pure ⟨if d then c.m₁ - msgs.m₁ else c.m₀ - msgs.m₀,
          if d then c.m₀ - msgs.m₀ else c.m₁ - msgs.m₁⟩
      | _, _, _ => PMF.pure ⟨0, 0⟩
    else
      (PMF.uniformOfFintype M).bind fun r0 =>
        (PMF.uniformOfFintype M).map fun r1 => ⟨r0, r1⟩

private noncomputable def helperKernel {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (s : HelperOTSimState M × OTState M) : PMF (HelperOTState M) :=
  (kernelTauPMF C s).bind fun tau =>
    (kernelPairPMF C s).map fun p => {
      helperPair := some p
      helperTau := tau
      senderMsgs := if (0 : Fin 3) ∈ C then none else s.snd.senderMsgs
      receiverChoice := if (1 : Fin 3) ∈ C then none else s.snd.receiverChoice
      h2sDelivered := s.fst.h2sDelivered
      h2rDelivered := s.fst.h2rDelivered
      r2sDelivered := s.fst.r2sDelivered
      s2rDelivered := s.fst.s2rDelivered
      aborted := s.fst.aborted
      corruptPairH2S := none
      corruptTokH2R := none
      sentD := s.fst.sentD
      sentCipher := s.fst.sentCipher }

private theorem simInv_init {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (κ : ℕ) :
    ∀ s ∈ (ProbComp.eval
        (execMachine (fot M).toProtocol (helperOTSim M) κ C).init).support,
      SimInv C s := by
  have hinit : ProbComp.eval (execMachine (fot M).toProtocol (helperOTSim M) κ C).init =
      (ProbComp.eval (helperOTSimInit M C)).map fun a => (a, ({ } : OTState M)) := by
    dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      helperOTSim, IdealFunctionality.toProtocol, fot]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, ← PMF.bind_pure_comp,
      Function.comp_def]
  have hgoal : ∀ (sS : HelperOTSimState M) (sF : OTState M),
      (sS, sF) ∈ ((ProbComp.eval (helperOTSimInit M C)).map
        fun a => (a, ({ } : OTState M))).support →
      SimInv C (sS, sF) := by
    intro sS sF hs'
    rw [PMF.mem_support_map_iff] at hs'
    rcases hs' with ⟨sS', hsS, hs_eq⟩
    rw [Prod.mk.injEq] at hs_eq
    rcases hs_eq with ⟨rfl, rfl⟩
    have hS_flags : sS'.h2sDelivered = false ∧ sS'.h2rDelivered = false ∧
        sS'.r2sDelivered = false ∧ sS'.s2rDelivered = false ∧ sS'.aborted = false := by
      dsimp only [helperOTSimInit] at hsS
      by_cases h0 : (0 : Fin 3) ∈ C <;> by_cases h1 : (1 : Fin 3) ∈ C
      · simp only [h0, h1, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsS
        rcases hsS with ⟨_, _, _, _, _, _, rfl⟩; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · simp only [h0, h1, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsS
        rcases hsS with ⟨_, _, _, _, rfl⟩; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · simp only [h0, h1, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsS
        rcases hsS with ⟨_, _, _, _, rfl⟩; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · simp only [h0, h1, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsS
        subst hsS; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    rcases hS_flags with ⟨_, _, hr2s, hs2r, hab⟩
    exact {
      aborted_eq := hab
      delivered_eq := by by_cases h : (0 : Fin 3) ∈ C ∧ (1 : Fin 3) ∈ C <;> simp [h, hs2r]
      r2s_spec := fun h => absurd h (by simp [hr2s])
      s2r_spec := fun h => absurd h (by simp [hs2r])
      pre_r2s_choice := fun _ _ => rfl
      pre_s2r_msgs := fun _ _ => rfl
      corrupt_both_idle := fun _ _ => ⟨rfl, rfl, rfl⟩
      no_abort_after_s2r := fun h => absurd h (by simp [hs2r])
      r2s_implies_h2r := fun _ h => absurd h (by simp [hr2s])
      s2r_implies_h2s := fun _ h => absurd h (by simp [hs2r])
      s2r_implies_r2s := fun h => absurd h (by simp [hs2r]) }
  intro s hs
  have hpair : s = (s.fst, s.snd) := rfl
  rw [hpair]
  have hs' : (s.fst, s.snd) ∈ ((ProbComp.eval (helperOTSimInit M C)).map
      fun a => (a, ({ } : OTState M))).support := by
    rw [← hinit]
    exact hs
  exact hgoal s.fst s.snd hs'

private def helperOTPartyStep {M : Type} [AddCommGroup M]
    (C : Finset (Fin 3)) (i : Fin 3) (x : OTInput M) (s : HelperOTState M) :
    Option (OTOutput M) × HelperOTState M :=
  if i = 0 then
    if (0 : Fin 3) ∈ C then (none, s)
    else
      match x with
      | .send msgs =>
        if s.senderMsgs.isNone then (none, { s with senderMsgs := some msgs })
        else (none, s)
      | _ => (none, s)
  else if i = 1 then
    if (1 : Fin 3) ∈ C then (none, s)
    else
      match x with
      | .choose b =>
        if s.receiverChoice.isNone then (none, { s with receiverChoice := some b })
        else (none, s)
      | .query => (s.receiverOut C, s)
      | _ => (none, s)
  else (none, s)

private theorem closeEval_helperOT_bind_inl {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (κ : ℕ) (i : Fin 3) (x : OTInput M) (k : PMF (HelperOTState M)) :
    k.bind (fun s₁ => Machine.closeEval
      (((corruptRouter C (helperOTProtocol M κ C)).handle (.inl (i, x))).run s₁)) =
    k.bind (fun s₁ =>
      PMF.pure (if i ∈ C then (none, s₁) else helperOTPartyStep C i x s₁)) := by
  refine congrArg (PMF.bind k) (funext fun s₁ => ?_)
  dsimp only [corruptRouter, routeNet, helperOTProtocol, helperOTPartyStep]
  by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
  · simp only [StateT.run_pure, Machine.closeEval_pure]
  · dsimp only [StateT.run]
    split_ifs
    all_goals first
      | exact Machine.closeEval_pure _
      | (cases x <;> exact Machine.closeEval_pure _)

private theorem closeEval_helperOT_bind_inr_inl {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (κ : ℕ) (i : Fin 3) (x : OTInput M) (k : PMF (HelperOTState M)) :
    k.bind (fun s₁ => Machine.closeEval
      (((corruptRouter C (helperOTProtocol M κ C)).handle (.inr (.inl (i, x)))).run s₁)) =
    k.bind (fun s₁ =>
      if i ∈ C then
        PMF.pure (Sum.inl (helperOTPartyStep C i x s₁).fst, (helperOTPartyStep C i x s₁).snd)
      else PMF.pure (.inl none, s₁)) := by
  refine congrArg (PMF.bind k) (funext fun s₁ => ?_)
  dsimp only [corruptRouter, routeNet, helperOTProtocol, helperOTPartyStep]
  by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
  · rw [StateT.run_map, Machine.closeEval_map]
    dsimp only [StateT.run]
    split_ifs
    all_goals first
      | (rw [Machine.closeEval_pure, PMF.pure_map])
      | (cases x <;> rw [Machine.closeEval_pure, PMF.pure_map])
  · simp only [StateT.run_pure, Machine.closeEval_pure]

private theorem closeEval_helperOT_bind_inr_inr {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (κ : ℕ) (q : HelperOTNetQ M) (k : PMF (HelperOTState M)) :
    k.bind (fun s₁ => Machine.closeEval
      (((corruptRouter C (helperOTProtocol M κ C)).handle (.inr (.inr q))).run s₁)) =
    k.bind (fun s₁ =>
      PMF.pure (Sum.inr (α := Option (OTOutput M)) (helperOTNetStep C q s₁).fst,
        (helperOTNetStep C q s₁).snd)) := by
  refine congrArg (PMF.bind k) (funext fun s₁ => ?_)
  dsimp only [corruptRouter, routeNet, helperOTProtocol]
  rw [StateT.run_map, Machine.closeEval_map]
  dsimp only [StateT.run]
  rw [Machine.closeEval_pure, PMF.pure_map]

private theorem fot_corruptRouter_inl {M : Type}
    (C : Finset (Fin 3)) (κ : ℕ) (i : Fin 3) (x : OTInput M) (s : OTState M) :
    ((corruptRouter C ((fot M).toProtocol κ C)).handle (.inl (i, x))).run s =
      if i ∈ C then pure (none, s)
      else (((fot M).toProtocol κ C).handle (.inl (i, x))).run s := by
  dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fot]
  by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
  rw [StateT.run_pure]

private theorem fot_corruptRouter_inr_inl {M : Type}
    (C : Finset (Fin 3)) (κ : ℕ) (i : Fin 3) (x : OTInput M) (s : OTState M) :
    ((corruptRouter C ((fot M).toProtocol κ C)).handle (.inr (.inl (i, x)))).run s =
      if i ∈ C then
        (fun (r, s') => (Sum.inl (β := OTBackdoorReply) r, s')) <$>
          (((fot M).toProtocol κ C).handle (.inl (i, x))).run s
      else pure (.inl none, s) := by
  dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fot]
  by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
  · rw [StateT.run_map]
  · rw [StateT.run_pure]

private theorem fot_corruptRouter_inr_inr {M : Type}
    (C : Finset (Fin 3)) (κ : ℕ) (q : OTBackdoor) (s : OTState M) :
    ((corruptRouter C ((fot M).toProtocol κ C)).handle (.inr (.inr q))).run s =
      (fun (r, s') => (Sum.inr (α := Option (OTOutput M)) r, s')) <$>
        (((fot M).toProtocol κ C).handle (.inr q)).run s := by
  dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fot]
  rw [StateT.run_map]

private abbrev fotMachine (M : Type) (C : Finset (Fin 3)) (κ : ℕ) :
    Machine OracleSpec.empty (partySpec 3 (OTInput M) (OTOutput M) ⊕ₒ
      netSpec OTBackdoor OTBackdoorReply) where
  State := OTState M
  init := ((fot M).toProtocol κ C).init
  handle := ((fot M).toProtocol κ C).handle

private abbrev fotCorruptMachine (M : Type)
    (C : Finset (Fin 3)) (κ : ℕ) :
    Machine OracleSpec.empty (execSpec 3 (OTInput M) (OTOutput M)
      (RoutedNetQ 3 (OTInput M) OTBackdoor)
      (RoutedNetR (OTOutput M) OTBackdoorReply)) where
  State := OTState M
  init := (corruptRouter C ((fot M).toProtocol κ C)).init
  handle := (corruptRouter C ((fot M).toProtocol κ C)).handle

private theorem fotCorruptMachine_inl {M : Type}
    (C : Finset (Fin 3)) (κ : ℕ) (i : Fin 3) (x : OTInput M) (s : OTState M) :
    ((fotCorruptMachine M C κ).handle (.inl (i, x))).run s =
      if i ∈ C then pure (none, s)
      else ((fotMachine M C κ).handle (.inl (i, x))).run s :=
  fot_corruptRouter_inl C κ i x s

private theorem fotCorruptMachine_inr_inl {M : Type}
    (C : Finset (Fin 3)) (κ : ℕ) (i : Fin 3) (x : OTInput M) (s : OTState M) :
    ((fotCorruptMachine M C κ).handle (.inr (.inl (i, x)))).run s =
      if i ∈ C then
        (fun (r, s') => (Sum.inl (β := OTBackdoorReply) r, s')) <$>
          ((fotMachine M C κ).handle (.inl (i, x))).run s
      else pure (.inl none, s) :=
  fot_corruptRouter_inr_inl C κ i x s

private theorem fotCorruptMachine_inr_inr {M : Type}
    (C : Finset (Fin 3)) (κ : ℕ) (q : OTBackdoor) (s : OTState M) :
    ((fotCorruptMachine M C κ).handle (.inr (.inr q))).run s =
      (fun (r, s') => (Sum.inr (α := Option (OTOutput M)) r, s')) <$>
        ((fotMachine M C κ).handle (.inr q)).run s :=
  fot_corruptRouter_inr_inr C κ q s

private theorem fotMachine_inl {M : Type}
    (C : Finset (Fin 3)) (κ : ℕ) (i : Fin 3) (x : OTInput M) (s : OTState M) :
    ((fotMachine M C κ).handle (.inl (i, x))).run s =
      ProbOracleComp.sample (if i = 0 then
        match x with
        | .send msgs =>
          if s.senderMsgs.isNone then pure (none, { s with senderMsgs := some msgs })
          else pure (none, s)
        | _ => pure (none, s)
      else if i = 1 then
        match x with
        | .choose b =>
          if s.receiverChoice.isNone then pure (none, { s with receiverChoice := some b })
          else pure (none, s)
        | .query => pure (s.receiverOutput, s)
        | _ => pure (none, s)
      else pure (none, s)) := rfl

private theorem fotMachine_inr {M : Type}
    (C : Finset (Fin 3)) (κ : ℕ) (q : OTBackdoor) (s : OTState M) :
    ((fotMachine M C κ).handle (.inr q)).run s =
      ProbOracleComp.sample (match q with
        | .query => pure (.status s.status, s)
        | .deliver =>
          if s.senderMsgs.isSome && s.receiverChoice.isSome && !s.aborted then
            pure (.ack, { s with delivered := true })
          else pure (.ack, s)
        | .abort =>
          if !s.delivered then pure (.ack, { s with aborted := true })
          else pure (.ack, s)) := rfl

private theorem closeEval_exec_fot_party {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (κ : ℕ) (i : Fin 3) (x : OTInput M)
    (sS : HelperOTSimState M) (sF : OTState M) :
    Machine.closeEval
        (((execMachine (fot M).toProtocol (helperOTSim M) κ C).handle
          (.inl (i, x))).run (sS, sF)) =
      (Machine.closeEval
        (((fotCorruptMachine M C κ).handle (.inl (i, x))).run sF)).map
        (fun (r, sF') => (r, (sS, sF'))) := by
  dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
    IdealFunctionality.toProtocol, fot, StateT.run, StateT.lift, MonadLift.monadLift]
  simp only [bind_pure_comp, Machine.runFrom_map, Machine.runFrom_query,
    Machine.closeEval_map, PMF.map_comp, Function.comp_def]
  rfl

private theorem closeEval_exec_fot_net {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (κ : ℕ)
    (q : RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
    (sS : HelperOTSimState M) (sF : OTState M) :
    Machine.closeEval
        (((execMachine (fot M).toProtocol (helperOTSim M) κ C).handle
          (.inr q)).run (sS, sF)) =
      (Machine.closeEval
        ((fotCorruptMachine M C κ).runFrom
          (Machine.liftRightProgram (partySpec 3 (OTInput M) (OTOutput M))
            (((helperOTSim M κ C).handle q).run sS)) sF)).map
        (fun ((r, sS'), sF') => (r, (sS', sF'))) := by
  dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, StateT.run]
  rw [Machine.closeEval_map]
  rfl

private theorem mem_support_exec_fot_party {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (κ : ℕ) (i : Fin 3) (x : OTInput M) (r : Option (OTOutput M))
    (sS sS' : HelperOTSimState M) (sF sF' : OTState M)
    (h : (r, (sS', sF')) ∈ (Machine.closeEval
      (((execMachine (fot M).toProtocol (helperOTSim M) κ C).handle (.inl (i, x))).run
        (sS, sF))).support) :
    (r, (sS', sF')) ∈ ((Machine.closeEval
      (((fotCorruptMachine M C κ).handle (.inl (i, x))).run sF)).map
      (fun (res, sF'') => (res, (sS, sF'')))).support := by
  rw [closeEval_exec_fot_party] at h
  exact h

private theorem mem_support_exec_fot_net {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (κ : ℕ)
    (nq : RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
    (r : RoutedNetR (OTOutput M) (HelperOTNetR M))
    (sS : HelperOTSimState M) (sF : OTState M)
    (s₂' : HelperOTSimState M × OTState M)
    (h : (r, s₂') ∈ (Machine.closeEval
      (((execMachine (fot M).toProtocol (helperOTSim M) κ C).handle (.inr nq)).run
        (sS, sF))).support) :
    (r, s₂') ∈ ((Machine.closeEval
      ((fotCorruptMachine M C κ).runFrom
        (Machine.liftRightProgram (partySpec 3 (OTInput M) (OTOutput M))
          (helperOTSimHandle C nq sS)) sF)).map
      (fun ((r', sS'), sF') => (r', (sS', sF')))).support := by
  rw [closeEval_exec_fot_net] at h
  exact h

private theorem simInv_step_party_0 {M : Type} [AddCommGroup M] (C : Finset (Fin 3)) (κ : ℕ)
    (x : OTInput M) (r : Option (OTOutput M)) (sS sS' : HelperOTSimState M) (sF sF' : OTState M)
    (hs₂ : SimInv C (sS, sF)) (h0 : (0 : Fin 3) ∉ C)
    (hmem : (r, (sS', sF')) ∈ ((Machine.closeEval
      (((fotMachine M C κ).handle (.inl (0, x))).run sF)).map
      (fun (res, sF'') => (res, (sS, sF'')))).support) :
    SimInv C (sS', sF') := by
  dsimp only [fotMachine, IdealFunctionality.toProtocol, fot, StateT.run] at hmem
  cases x with
  | send msgs =>
    by_cases hnone : sF.senderMsgs.isNone
    · simp only [↓reduceIte, hnone, Machine.closeEval_sample,
        ProbComp.eval_pure, PMF.pure_map, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, hS_eq, hF_eq⟩
      subst hS_eq hF_eq
      exact {
        aborted_eq := hs₂.aborted_eq
        delivered_eq := by simpa [h0] using hs₂.delivered_eq
        r2s_spec := hs₂.r2s_spec
        s2r_spec := fun hs2r => by
          rcases hs₂.s2r_spec hs2r with ⟨d, c, hd, hc, h01, h00, h10⟩
          exact ⟨d, c, hd, hc, fun h0' => absurd h0' h0,
            fun _ h1 => ⟨Option.isSome_some, (h00 h0 h1).right⟩,
            fun _ h1 => ⟨Option.isSome_some, (h10 h0 h1).right⟩⟩
        pre_r2s_choice := hs₂.pre_r2s_choice
        pre_s2r_msgs := fun h0' => absurd h0' h0
        corrupt_both_idle := fun h0' => absurd h0' h0
        no_abort_after_s2r := hs₂.no_abort_after_s2r
        r2s_implies_h2r := hs₂.r2s_implies_h2r
        s2r_implies_h2s := hs₂.s2r_implies_h2s
        s2r_implies_r2s := hs₂.s2r_implies_r2s }
    · have hnone' : sF.senderMsgs.isNone = false := Bool.eq_false_iff.mpr hnone
      simp only [↓reduceIte, hnone', Bool.false_eq_true,
        Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_map,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, hS_eq, hF_eq⟩
      subst hS_eq hF_eq
      exact hs₂
  | choose _ | query =>
    simp only [↓reduceIte, Machine.closeEval_sample, ProbComp.eval_pure,
      PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, hS_eq, hF_eq⟩
    subst hS_eq hF_eq
    exact hs₂

private theorem simInv_step_party_1 {M : Type} [AddCommGroup M] (C : Finset (Fin 3)) (κ : ℕ)
    (x : OTInput M) (r : Option (OTOutput M)) (sS sS' : HelperOTSimState M) (sF sF' : OTState M)
    (hs₂ : SimInv C (sS, sF)) (h1 : (1 : Fin 3) ∉ C)
    (hmem : (r, (sS', sF')) ∈ ((Machine.closeEval
      (((fotMachine M C κ).handle (.inl (1, x))).run sF)).map
      (fun (res, sF'') => (res, (sS, sF'')))).support) :
    SimInv C (sS', sF') := by
  dsimp only [fotMachine, IdealFunctionality.toProtocol, fot, StateT.run] at hmem
  cases x with
  | choose b =>
    by_cases hnone : sF.receiverChoice.isNone
    · simp only [Fin.reduceEq, ↓reduceIte, hnone, Machine.closeEval_sample,
        ProbComp.eval_pure, PMF.pure_map, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, hS_eq, hF_eq⟩
      subst hS_eq hF_eq
      exact {
        aborted_eq := hs₂.aborted_eq
        delivered_eq := by simpa [h1] using hs₂.delivered_eq
        r2s_spec := fun hr2s => by
          rcases hs₂.r2s_spec hr2s with ⟨d, hd, h10, h11⟩
          exact ⟨d, hd, fun h1' => absurd h1' h1, fun _ => by simp⟩
        s2r_spec := fun hs2r => by
          rcases hs₂.s2r_spec hs2r with ⟨d, c, hd, hc, h01, h00, h10⟩
          refine ⟨d, c, hd, hc, h01, fun h0 _ => ?_, fun _ h1' => absurd h1' h1⟩
          exact ⟨(h00 h0 h1).left, by simp⟩
        pre_r2s_choice := fun h1' => absurd h1' h1
        pre_s2r_msgs := hs₂.pre_s2r_msgs
        corrupt_both_idle := fun _ h1' => absurd h1' h1
        no_abort_after_s2r := hs₂.no_abort_after_s2r
        r2s_implies_h2r := hs₂.r2s_implies_h2r
        s2r_implies_h2s := hs₂.s2r_implies_h2s
        s2r_implies_r2s := hs₂.s2r_implies_r2s }
    · have hnone' : sF.receiverChoice.isNone = false := Bool.eq_false_iff.mpr hnone
      simp only [Fin.reduceEq, ↓reduceIte, hnone', Bool.false_eq_true,
        Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_map,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, hS_eq, hF_eq⟩
      subst hS_eq hF_eq
      exact hs₂
  | send _ | query =>
    simp only [Fin.reduceEq, ↓reduceIte, Machine.closeEval_sample,
      ProbComp.eval_pure, PMF.pure_map, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, hS_eq, hF_eq⟩
    subst hS_eq hF_eq
    exact hs₂

private theorem simInv_step_party {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (κ : ℕ) (i : Fin 3) (x : OTInput M) (r : Option (OTOutput M))
    (sS : HelperOTSimState M) (sF : OTState M) (s₂' : HelperOTSimState M × OTState M)
    (hs₂ : SimInv C (sS, sF))
    (hmem : (r, s₂') ∈ (Machine.closeEval
      (((execMachine (fot M).toProtocol (helperOTSim M) κ C).handle (.inl (i, x))).run
        (sS, sF))).support) :
    SimInv C s₂' := by
  rcases s₂' with ⟨sS', sF'⟩
  replace hmem := mem_support_exec_fot_party C κ i x r sS sS' sF sF' hmem
  rw [fotCorruptMachine_inl] at hmem
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte, Machine.closeEval_pure, PMF.pure_map,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, hS_eq, hF_eq⟩
    subst hS_eq hF_eq
    exact hs₂
  · simp only [hi, ↓reduceIte] at hmem
    fin_cases i
    · exact simInv_step_party_0 C κ x r sS sS' sF sF' hs₂ (by simpa using hi) hmem
    · exact simInv_step_party_1 C κ x r sS sS' sF sF' hs₂ (by simpa using hi) hmem
    · dsimp only [fotMachine, IdealFunctionality.toProtocol, fot, StateT.run] at hmem
      have h20 : ∀ (h : 2 < 3), (⟨2, h⟩ : Fin 3) ≠ 0 :=
        fun _ heq => Nat.succ_ne_zero 1 (congrArg Fin.val heq)
      have h21 : ∀ (h : 2 < 3), (⟨2, h⟩ : Fin 3) ≠ 1 :=
        fun _ heq => Nat.zero_ne_one (Nat.succ.inj (congrArg Fin.val heq)).symm
      simp only [h20 _, h21 _, ↓reduceIte, Machine.closeEval_sample, ProbComp.eval_pure,
        PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, hS_eq, hF_eq⟩
      subst hS_eq hF_eq
      exact hs₂

private theorem simInv_step_deliverH2S {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (κ : ℕ) (r : RoutedNetR (OTOutput M) (HelperOTNetR M))
    (sS : HelperOTSimState M) (sF : OTState M) (s₂' : HelperOTSimState M × OTState M)
    (hs₂ : SimInv C (sS, sF))
    (hmem : (r, s₂') ∈ ((Machine.closeEval
      ((fotCorruptMachine M C κ).runFrom
        (Machine.liftRightProgram (partySpec 3 (OTInput M) (OTOutput M))
          (helperOTSimHandle C (.inr .deliverH2S) sS)) sF)).map
      (fun ((r', sS'), sF') => (r', (sS', sF')))).support) :
    SimInv C s₂' := by
  dsimp only [helperOTSimHandle] at hmem
  by_cases hh2s : sS.h2sDelivered = true
  · simp only [hh2s, ↓reduceIte, Machine.liftRightProgram_pure, Machine.runFrom_pure,
      Machine.closeEval_pure, PMF.pure_map, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩; exact hs₂
  · have hh2s' : sS.h2sDelivered = false := Bool.eq_false_iff.mpr hh2s
    simp only [hh2s', Bool.false_eq_true, ↓reduceIte, Machine.liftRightProgram_pure,
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩
    exact {
      aborted_eq := hs₂.aborted_eq
      delivered_eq := hs₂.delivered_eq
      r2s_spec := hs₂.r2s_spec
      s2r_spec := hs₂.s2r_spec
      pre_r2s_choice := hs₂.pre_r2s_choice
      pre_s2r_msgs := hs₂.pre_s2r_msgs
      corrupt_both_idle := hs₂.corrupt_both_idle
      no_abort_after_s2r := hs₂.no_abort_after_s2r
      r2s_implies_h2r := hs₂.r2s_implies_h2r
      s2r_implies_h2s := fun _ _ => rfl
      s2r_implies_r2s := hs₂.s2r_implies_r2s }

private theorem simInv_step_deliverH2R {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (κ : ℕ) (r : RoutedNetR (OTOutput M) (HelperOTNetR M))
    (sS : HelperOTSimState M) (sF : OTState M) (s₂' : HelperOTSimState M × OTState M)
    (hs₂ : SimInv C (sS, sF))
    (hmem : (r, s₂') ∈ ((Machine.closeEval
      ((fotCorruptMachine M C κ).runFrom
        (Machine.liftRightProgram (partySpec 3 (OTInput M) (OTOutput M))
          (helperOTSimHandle C (.inr .deliverH2R) sS)) sF)).map
      (fun ((r', sS'), sF') => (r', (sS', sF')))).support) :
    SimInv C s₂' := by
  dsimp only [helperOTSimHandle] at hmem
  by_cases hh2r : sS.h2rDelivered = true
  · simp only [hh2r, ↓reduceIte, Machine.liftRightProgram_pure, Machine.runFrom_pure,
      Machine.closeEval_pure, PMF.pure_map, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩; exact hs₂
  · have hh2r' : sS.h2rDelivered = false := Bool.eq_false_iff.mpr hh2r
    simp only [hh2r', Bool.false_eq_true, ↓reduceIte, Machine.liftRightProgram_pure,
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩
    exact {
      aborted_eq := hs₂.aborted_eq
      delivered_eq := hs₂.delivered_eq
      r2s_spec := hs₂.r2s_spec
      s2r_spec := hs₂.s2r_spec
      pre_r2s_choice := hs₂.pre_r2s_choice
      pre_s2r_msgs := hs₂.pre_s2r_msgs
      corrupt_both_idle := hs₂.corrupt_both_idle
      no_abort_after_s2r := hs₂.no_abort_after_s2r
      r2s_implies_h2r := fun _ _ => rfl
      s2r_implies_h2s := hs₂.s2r_implies_h2s
      s2r_implies_r2s := hs₂.s2r_implies_r2s }

private theorem simInv_step_deliverR2S {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (κ : ℕ) (r : RoutedNetR (OTOutput M) (HelperOTNetR M))
    (sS : HelperOTSimState M) (sF : OTState M) (s₂' : HelperOTSimState M × OTState M)
    (hs₂ : SimInv C (sS, sF))
    (hmem : (r, s₂') ∈ ((Machine.closeEval
      ((fotCorruptMachine M C κ).runFrom
        (Machine.liftRightProgram (partySpec 3 (OTInput M) (OTOutput M))
          (helperOTSimHandle C (.inr .deliverR2S) sS)) sF)).map
      (fun ((r', sS'), sF') => (r', (sS', sF')))).support) :
    SimInv C s₂' := by
  dsimp only [helperOTSimHandle, helperOTSimQuery] at hmem
  by_cases hcond : ((1 : Fin 3) ∈ C || sS.r2sDelivered || !sS.h2rDelivered) = true
  · simp only [hcond, ↓reduceIte, Machine.liftRightProgram_pure, Machine.runFrom_pure,
      Machine.closeEval_pure, PMF.pure_map, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩; exact hs₂
  · have hcond' : ((1 : Fin 3) ∈ C || sS.r2sDelivered || !sS.h2rDelivered) = false :=
      Bool.eq_false_iff.mpr hcond
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hcond'
    rcases hcond' with ⟨⟨h1', hr2s⟩, hh2r⟩
    have h1 : (1 : Fin 3) ∉ C := by simpa using h1'
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, Machine.liftRightProgram_bind,
      Machine.liftRightProgram_query, Machine.runFrom_bind, Machine.runFrom_query] at hmem
    erw [fotCorruptMachine_inr_inr] at hmem
    dsimp only [fotMachine, IdealFunctionality.toProtocol, fot, StateT.run] at hmem
    simp only [ProbOracleComp.sample_pure, map_pure, pure_bind] at hmem
    by_cases hready : sF.status.receiverReady = true
    · simp only [hready, ↓reduceIte, Machine.liftRightProgram_bind,
        Machine.liftRightProgram_sample, Machine.liftRightProgram_pure,
        Machine.runFrom_bind, Machine.runFrom_sample, Machine.runFrom_pure,
        bind_map_left, Machine.closeEval_bind,
        Machine.closeEval_sample, Machine.closeEval_pure, PMF.mem_support_map_iff,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, ⟨d, _, rfl⟩, _, rfl⟩
      dsimp only
      exact {
        aborted_eq := hs₂.aborted_eq
        delivered_eq := hs₂.delivered_eq
        r2s_spec := fun _ => ⟨d, rfl, fun h1' => absurd h1' h1, fun _ => hready⟩
        s2r_spec := fun hs2r =>
          absurd (hr2s.symm.trans (hs₂.s2r_implies_r2s hs2r)) Bool.false_ne_true
        pre_r2s_choice := fun h1' => absurd h1' h1
        pre_s2r_msgs := hs₂.pre_s2r_msgs
        corrupt_both_idle := fun _ h1' => absurd h1' h1
        no_abort_after_s2r := hs₂.no_abort_after_s2r
        r2s_implies_h2r := fun _ _ => hh2r
        s2r_implies_h2s := hs₂.s2r_implies_h2s
        s2r_implies_r2s := fun _ => rfl }
    · have hready' : sF.status.receiverReady = false := Bool.eq_false_iff.mpr hready
      simp only [hready', Bool.false_eq_true, ↓reduceIte, Machine.liftRightProgram_pure,
        Machine.runFrom_pure, Machine.closeEval_pure,
        PMF.mem_support_map_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl, _, rfl⟩; exact hs₂

private theorem simInv_step_deliverS2R_c01 {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (κ : ℕ) (r : RoutedNetR (OTOutput M) (HelperOTNetR M))
    (sS : HelperOTSimState M) (sF : OTState M) (s₂' : HelperOTSimState M × OTState M)
    (h0 : (0 : Fin 3) ∉ C) (h1 : (1 : Fin 3) ∈ C)
    (hh2s : sS.h2sDelivered = true) (hr2s : sS.r2sDelivered = true) (hab : sS.aborted = false)
    {d : Bool} (hd : sS.sentD = some d) {msgs : OTMessages M} (hmsgs : sF.senderMsgs = some msgs)
    (hb : sF.receiverChoice = some (xor d sS.tau)) (habF : sF.aborted = false)
    (hmem : (r, s₂') ∈ ((Machine.closeEval
      ((fotCorruptMachine M C κ).runFrom
        (Machine.liftRightProgram (partySpec 3 (OTInput M) (OTOutput M))
          (do
            match ← helperOTSimQuery (.inl (1, .query)), sS.sentD with
            | .inl (some (.delivered mSel)), some d =>
              let dummy ← ProbOracleComp.sample (ProbComp.uniform M)
              return (.inr (.pairMsg (some (helperOTSimCipher sS.tau d sS.pair mSel dummy))),
                { sS with
                  s2rDelivered := true
                  sentCipher := some (helperOTSimCipher sS.tau d sS.pair mSel dummy) })
            | _, _ => return (.inr (.pairMsg none), sS)))
        { sF with delivered := true })).map
      (fun ((r', sS'), sF') => (r', (sS', sF')))).support) :
    SimInv C s₂' := by
  dsimp only [helperOTSimQuery] at hmem
  simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
    Machine.runFrom_bind, Machine.runFrom_query] at hmem
  erw [fotCorruptMachine_inr_inl, fotMachine_inl] at hmem
  simp only [h1, Fin.reduceEq, ↓reduceIte, OTState.receiverOutput, habF,
    Bool.false_eq_true, hmsgs, hb, ProbOracleComp.sample_pure, map_pure,
    Machine.closeEval_pure, hd, pure_bind,
    Machine.liftRightProgram_bind, Machine.liftRightProgram_sample,
    Machine.liftRightProgram_pure, Machine.runFrom_bind, Machine.runFrom_sample,
    Machine.runFrom_pure, bind_map_left,
    Machine.closeEval_bind, Machine.closeEval_sample, PMF.mem_support_map_iff,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
  rcases hmem with ⟨_, ⟨dummy, _, rfl⟩, _, rfl⟩
  dsimp only
  exact {
    aborted_eq := hab
    delivered_eq := by simp [h0, h1]
    r2s_spec := fun _ => ⟨d, rfl, fun _ _ => rfl, fun h1' => absurd h1 h1'⟩
    s2r_spec := fun _ =>
      ⟨d, helperOTSimCipher sS.tau d sS.pair (msgs.select (xor d sS.tau)) dummy,
        rfl, rfl, fun h0' => absurd h0' h0, fun _ h1' => absurd h1 h1',
        fun _ _ => ⟨rfl, rfl⟩⟩
    pre_r2s_choice := fun _ hr2s' => absurd hr2s' (by simp [hr2s])
    pre_s2r_msgs := fun h0' => absurd h0' h0
    corrupt_both_idle := fun h0' => absurd h0' h0
    no_abort_after_s2r := fun _ => hab
    r2s_implies_h2r := fun h1' => absurd h1 h1'
    s2r_implies_h2s := fun _ _ => hh2s
    s2r_implies_r2s := fun _ => hr2s }

private theorem simInv_step_deliverS2R_c00 {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (κ : ℕ) (r : RoutedNetR (OTOutput M) (HelperOTNetR M))
    (sS : HelperOTSimState M) (sF : OTState M) (s₂' : HelperOTSimState M × OTState M)
    (hs₂ : SimInv C (sS, sF)) (h0 : (0 : Fin 3) ∉ C) (h1 : (1 : Fin 3) ∉ C)
    (hh2s : sS.h2sDelivered = true) (hr2s : sS.r2sDelivered = true) (hab : sS.aborted = false)
    {d : Bool} (hd : sS.sentD = some d) (hsm : sF.senderMsgs.isSome = true)
    (hrec : sF.receiverChoice.isSome = true)
    (hmem : (r, s₂') ∈ ((Machine.closeEval
      ((fotCorruptMachine M C κ).runFrom
        (Machine.liftRightProgram (partySpec 3 (OTInput M) (OTOutput M))
          (do
            let c0 ← ProbOracleComp.sample (ProbComp.uniform M)
            let c1 ← ProbOracleComp.sample (ProbComp.uniform M)
            return (.inr (.pairMsg (some ⟨c0, c1⟩)),
              { sS with s2rDelivered := true, sentCipher := some ⟨c0, c1⟩ })))
        { sF with delivered := true })).map
      (fun ((r', sS'), sF') => (r', (sS', sF')))).support) :
    SimInv C s₂' := by
  simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample,
    Machine.liftRightProgram_pure, Machine.runFrom_bind, Machine.runFrom_sample,
    Machine.runFrom_pure, bind_map_left, Machine.closeEval_bind,
    Machine.closeEval_sample, Machine.closeEval_pure, PMF.mem_support_map_iff,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
  rcases hmem with ⟨_, ⟨c0, _, c1, _, rfl⟩, _, rfl⟩
  dsimp only
  exact {
    aborted_eq := hs₂.aborted_eq
    delivered_eq := by simp [h0, h1]
    r2s_spec := fun _ => ⟨d, hd, fun h1' => absurd h1' h1, fun _ => hrec⟩
    s2r_spec := fun _ => ⟨d, ⟨c0, c1⟩, hd, rfl, fun h0' => absurd h0' h0,
      fun _ _ => ⟨hsm, hrec⟩, fun _ h1' => absurd h1' h1⟩
    pre_r2s_choice := fun h1' => absurd h1' h1
    pre_s2r_msgs := fun h0' => absurd h0' h0
    corrupt_both_idle := fun h0' => absurd h0' h0
    no_abort_after_s2r := fun _ => hab
    r2s_implies_h2r := fun _ _ => hs₂.r2s_implies_h2r h1 hr2s
    s2r_implies_h2s := fun _ _ => hh2s
    s2r_implies_r2s := fun _ => hr2s }

private theorem simInv_step_deliverS2R {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (κ : ℕ) (r : RoutedNetR (OTOutput M) (HelperOTNetR M))
    (sS : HelperOTSimState M) (sF : OTState M) (s₂' : HelperOTSimState M × OTState M)
    (hs₂ : SimInv C (sS, sF))
    (hmem : (r, s₂') ∈ ((Machine.closeEval
      ((fotCorruptMachine M C κ).runFrom
        (Machine.liftRightProgram (partySpec 3 (OTInput M) (OTOutput M))
          (helperOTSimHandle C (.inr .deliverS2R) sS)) sF)).map
      (fun ((r', sS'), sF') => (r', (sS', sF')))).support) :
    SimInv C s₂' := by
  dsimp only [helperOTSimHandle, helperOTSimQuery] at hmem
  by_cases hcond : ((0 : Fin 3) ∈ C || sS.s2rDelivered || !sS.h2sDelivered ||
      !sS.r2sDelivered || sS.aborted) = true
  · simp only [hcond, ↓reduceIte, Machine.liftRightProgram_pure, Machine.runFrom_pure,
      Machine.closeEval_pure, PMF.pure_map, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩; exact hs₂
  · have hcond' : ((0 : Fin 3) ∈ C || sS.s2rDelivered || !sS.h2sDelivered ||
        !sS.r2sDelivered || sS.aborted) = false := Bool.eq_false_iff.mpr hcond
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hcond'
    rcases hcond' with ⟨⟨⟨⟨h0', hs2r⟩, hh2s⟩, hr2s⟩, hab⟩
    have h0 : (0 : Fin 3) ∉ C := by simpa using h0'
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, Machine.liftRightProgram_bind,
      Machine.liftRightProgram_query, Machine.runFrom_bind, Machine.runFrom_query] at hmem
    erw [fotCorruptMachine_inr_inr] at hmem
    dsimp only [fotMachine, IdealFunctionality.toProtocol, fot, StateT.run] at hmem
    simp only [ProbOracleComp.sample_pure, map_pure, pure_bind] at hmem
    by_cases hready : (sF.status.senderReady && !sF.status.aborted) = true
    · have hsnd : sF.senderMsgs.isSome = true ∧ sF.aborted = false := by
        simpa [OTState.status] using hready
      rcases hs₂.r2s_spec hr2s with ⟨d, hd, h10, h11⟩
      dsimp only at hd h10 h11
      simp only [hready, ↓reduceIte, Machine.liftRightProgram_bind,
        Machine.liftRightProgram_query, Machine.runFrom_bind, Machine.runFrom_query] at hmem
      erw [fotCorruptMachine_inr_inr, fotMachine_inr] at hmem
      have hrec : sF.receiverChoice.isSome = true := by
        by_cases h1 : (1 : Fin 3) ∈ C
        · exact (h10 h1 h0).symm ▸ rfl
        · exact h11 h1
      have hdeliv : (sF.senderMsgs.isSome && sF.receiverChoice.isSome && !sF.aborted) = true := by
        simp [hsnd.left, hrec, hsnd.right]
      rw [hdeliv, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hmem
      simp only [ProbOracleComp.sample_pure, map_pure, pure_bind] at hmem
      by_cases h1 : (1 : Fin 3) ∈ C
      · obtain ⟨msgs, hmsgs⟩ := Option.isSome_iff_exists.mp hsnd.left
        simp only [h1, ↓reduceIte] at hmem
        exact simInv_step_deliverS2R_c01 C κ r sS sF s₂' h0 h1 hh2s hr2s hab hd hmsgs
          (h10 h1 h0) hsnd.right hmem
      · simp only [h1, ↓reduceIte] at hmem
        exact simInv_step_deliverS2R_c00 C κ r sS sF s₂' hs₂ h0 h1 hh2s hr2s hab hd
          hsnd.left hrec hmem
    · have hready' : (sF.status.senderReady && !sF.status.aborted) = false :=
        Bool.eq_false_iff.mpr hready
      simp only [hready', Bool.false_eq_true, ↓reduceIte, Machine.liftRightProgram_pure,
        Machine.runFrom_pure, Machine.closeEval_pure,
        PMF.mem_support_map_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl, _, rfl⟩; exact hs₂
private theorem simInv_step_corruptR2S_h0 {M : Type} [AddCommGroup M]
    (C : Finset (Fin 3)) (κ : ℕ) (d : Bool) (r : RoutedNetR (OTOutput M) (HelperOTNetR M))
    (sS : HelperOTSimState M) (sF : OTState M) (s₂' : HelperOTSimState M × OTState M)
    (hs₂ : SimInv C (sS, sF)) (h0 : (0 : Fin 3) ∉ C) (h1 : (1 : Fin 3) ∈ C)
    (hr2s : sS.r2sDelivered = false) (hs2r : sS.s2rDelivered = false)
    (hmem : (r, s₂') ∈ ((Machine.closeEval
      ((fotCorruptMachine M C κ).runFrom
        (Machine.liftRightProgram (partySpec 3 (OTInput M) (OTOutput M))
          (do
            let _ ← helperOTSimQuery (.inl (1, .choose (xor d sS.tau)))
            return (.inr .ack, { sS with r2sDelivered := true, sentD := some d })))
        sF)).map (fun ((r', sS'), sF') => (r', (sS', sF')))).support) :
    SimInv C s₂' := by
  dsimp only [helperOTSimQuery] at hmem
  simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
    Machine.liftRightProgram_pure, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.runFrom_pure] at hmem
  erw [fotCorruptMachine_inr_inl] at hmem
  simp only [h1, ↓reduceIte] at hmem
  dsimp only [fotMachine, IdealFunctionality.toProtocol, fot, StateT.run] at hmem
  have hnone : sF.receiverChoice.isNone = true := by
    rw [hs₂.pre_r2s_choice h1 hr2s]; rfl
  simp only [Fin.reduceEq, ↓reduceIte, hnone, map_pure, ProbOracleComp.sample_pure, pure_bind,
    Machine.closeEval_pure, PMF.mem_support_map_iff, PMF.mem_support_pure_iff,
    Prod.mk.injEq] at hmem
  rcases hmem with ⟨_, ⟨_, rfl, rfl⟩, _, rfl⟩
  exact {
    aborted_eq := hs₂.aborted_eq
    delivered_eq := by simpa [h0] using hs₂.delivered_eq
    r2s_spec := fun _ => ⟨d, rfl, fun _ _ => rfl, fun h1' => absurd h1 h1'⟩
    s2r_spec := fun h => absurd h (by simp [hs2r])
    pre_r2s_choice := fun _ h => absurd h (by simp)
    pre_s2r_msgs := fun h0' => absurd h0' h0
    corrupt_both_idle := fun h0' => absurd h0' h0
    no_abort_after_s2r := fun h => absurd h (by simp [hs2r])
    r2s_implies_h2r := fun h1' => absurd h1 h1'
    s2r_implies_h2s := hs₂.s2r_implies_h2s
    s2r_implies_r2s := fun _ => rfl }

private theorem simInv_step_corruptR2S {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (κ : ℕ) (d : Bool) (r : RoutedNetR (OTOutput M) (HelperOTNetR M))
    (sS : HelperOTSimState M) (sF : OTState M) (s₂' : HelperOTSimState M × OTState M)
    (hs₂ : SimInv C (sS, sF))
    (hmem : (r, s₂') ∈ ((Machine.closeEval
      ((fotCorruptMachine M C κ).runFrom
        (Machine.liftRightProgram (partySpec 3 (OTInput M) (OTOutput M))
          (helperOTSimHandle C (.inr (.corruptR2S d)) sS)) sF)).map
      (fun ((r', sS'), sF') => (r', (sS', sF')))).support) :
    SimInv C s₂' := by
  dsimp only [helperOTSimHandle] at hmem
  by_cases hcond : ((1 : Fin 3) ∈ C && !sS.r2sDelivered) = true
  · rcases Bool.and_eq_true_iff.mp hcond with ⟨h1_dec, hr2s'⟩
    have h1 : (1 : Fin 3) ∈ C := of_decide_eq_true h1_dec
    have hr2s : sS.r2sDelivered = false := by simpa using hr2s'
    have hs2r : sS.s2rDelivered = false := by
      by_contra h
      exact Bool.false_ne_true (hr2s.symm.trans (hs₂.s2r_implies_r2s
        (Bool.eq_true_of_not_eq_false h)))
    by_cases h0 : (0 : Fin 3) ∉ C
    · simp only [hcond, h0, not_false_eq_true, ↓reduceIte] at hmem
      exact simInv_step_corruptR2S_h0 C κ d r sS sF s₂' hs₂ h0 h1 hr2s hs2r hmem
    · have h0in : (0 : Fin 3) ∈ C := not_not.mp h0
      simp only [hcond, ↓reduceIte, h0, Machine.liftRightProgram_pure,
        Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl⟩
      exact {
        aborted_eq := hs₂.aborted_eq
        delivered_eq := by simp [h0in, h1]
        r2s_spec := fun _ =>
          ⟨d, rfl, fun _ h0' => absurd h0in h0', fun h1' => absurd h1 h1'⟩
        s2r_spec := fun h => absurd h (by simp [hs2r])
        pre_r2s_choice := fun _ h => absurd h (by simp)
        pre_s2r_msgs := fun _ _ => (hs₂.corrupt_both_idle h0in h1).left
        corrupt_both_idle := hs₂.corrupt_both_idle
        no_abort_after_s2r := fun h => absurd h (by simp [hs2r])
        r2s_implies_h2r := fun h1' => absurd h1 h1'
        s2r_implies_h2s := hs₂.s2r_implies_h2s
        s2r_implies_r2s := fun _ => rfl }
  · have hcond' : ((1 : Fin 3) ∈ C && !sS.r2sDelivered) = false := Bool.eq_false_iff.mpr hcond
    simp only [hcond', Bool.false_eq_true, ↓reduceIte, Machine.liftRightProgram_pure,
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩; exact hs₂

private theorem simInv_step_corruptS2R_h1 {M : Type} [AddCommGroup M]
    (C : Finset (Fin 3)) (κ : ℕ) (cipher : OTMessages M) (d : Bool)
    (r : RoutedNetR (OTOutput M) (HelperOTNetR M))
    (sS : HelperOTSimState M) (sF : OTState M) (s₂' : HelperOTSimState M × OTState M)
    (hs₂ : SimInv C (sS, sF)) (h0 : (0 : Fin 3) ∈ C) (h1 : (1 : Fin 3) ∉ C)
    (hs2r : sS.s2rDelivered = false) (hr2s : sS.r2sDelivered = true) (hab : sS.aborted = false)
    (hrec : sF.receiverChoice.isSome = true)
    (hmem : (r, s₂') ∈ ((Machine.closeEval
      ((fotCorruptMachine M C κ).runFrom
        (Machine.liftRightProgram (partySpec 3 (OTInput M) (OTOutput M))
          (do
            let _ ← helperOTSimQuery (.inl (0, .send ⟨cipher.m₀ - sS.pair.select d,
              cipher.m₁ - sS.pair.select (!d)⟩))
            let _ ← helperOTSimQuery (.inr .deliver)
            return (.inr .ack,
              { sS with s2rDelivered := true, sentD := some d, sentCipher := some cipher })))
        sF)).map (fun ((r', sS'), sF') => (r', (sS', sF')))).support) :
    SimInv C s₂' := by
  dsimp only [helperOTSimQuery] at hmem
  have hnone : sF.senderMsgs.isNone = true := by rw [hs₂.pre_s2r_msgs h0 hs2r]; rfl
  have habF : sF.aborted = false := hs₂.aborted_eq.symm.trans hab
  have hdeliv : ((some ⟨cipher.m₀ - sS.pair.select d,
      cipher.m₁ - sS.pair.select (!d)⟩ : Option (OTMessages M)).isSome &&
      sF.receiverChoice.isSome && !sF.aborted) = true := by simp [hrec, habF]
  simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
    Machine.liftRightProgram_pure, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.runFrom_pure] at hmem
  erw [fotCorruptMachine_inr_inl, fotMachine_inl] at hmem
  simp only [h0, ↓reduceIte, hnone, ProbOracleComp.sample_pure, map_pure, pure_bind] at hmem
  erw [fotCorruptMachine_inr_inr, fotMachine_inr] at hmem
  rw [hdeliv, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hmem
  simp only [ProbOracleComp.sample_pure, map_pure, pure_bind, Machine.closeEval_pure,
    PMF.mem_support_map_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
  rcases hmem with ⟨_, ⟨_, rfl, _, rfl, rfl⟩, _, rfl⟩
  dsimp only
  exact {
    aborted_eq := hs₂.aborted_eq
    delivered_eq := by simp [h0, h1]
    r2s_spec := fun _ => ⟨d, rfl, fun h1' => absurd h1' h1, fun _ => hrec⟩
    s2r_spec := fun _ => ⟨d, cipher, rfl, rfl, fun _ _ => rfl,
      fun h0' => absurd h0 h0', fun h0' => absurd h0 h0'⟩
    pre_r2s_choice := fun h1' => absurd h1' h1
    pre_s2r_msgs := fun _ h => absurd h (by simp)
    corrupt_both_idle := fun _ h1' => absurd h1' h1
    no_abort_after_s2r := fun _ => hab
    r2s_implies_h2r := fun _ _ => hs₂.r2s_implies_h2r h1 hr2s
    s2r_implies_h2s := fun h0' => absurd h0 h0'
    s2r_implies_r2s := fun _ => hr2s }

private theorem simInv_step_corruptS2R {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (κ : ℕ) (cipher : OTMessages M)
    (r : RoutedNetR (OTOutput M) (HelperOTNetR M))
    (sS : HelperOTSimState M) (sF : OTState M) (s₂' : HelperOTSimState M × OTState M)
    (hs₂ : SimInv C (sS, sF))
    (hmem : (r, s₂') ∈ ((Machine.closeEval
      ((fotCorruptMachine M C κ).runFrom
        (Machine.liftRightProgram (partySpec 3 (OTInput M) (OTOutput M))
          (helperOTSimHandle C (.inr (.corruptS2R cipher)) sS)) sF)).map
      (fun ((r', sS'), sF') => (r', (sS', sF')))).support) :
    SimInv C s₂' := by
  dsimp only [helperOTSimHandle] at hmem
  by_cases hcond : ((0 : Fin 3) ∈ C && !sS.s2rDelivered && sS.r2sDelivered && !sS.aborted) = true
  · have hparts := Bool.and_eq_true_iff.mp hcond
    have hparts2 := Bool.and_eq_true_iff.mp hparts.left
    have hparts3 := Bool.and_eq_true_iff.mp hparts2.left
    have h0 : (0 : Fin 3) ∈ C := of_decide_eq_true hparts3.left
    have hs2r : sS.s2rDelivered = false := by simpa using hparts3.right
    have hr2s : sS.r2sDelivered = true := hparts2.right
    have hab : sS.aborted = false := by simpa using hparts.right
    rcases hs₂.r2s_spec hr2s with ⟨d, hd, _, h11⟩
    dsimp only at hd h11
    by_cases h1 : (1 : Fin 3) ∉ C
    · simp only [hcond, h1, not_false_eq_true, ↓reduceIte, hd] at hmem
      exact simInv_step_corruptS2R_h1 C κ cipher d r sS sF s₂' hs₂ h0 h1 hs2r hr2s hab
        (h11 h1) hmem
    · have h1in : (1 : Fin 3) ∈ C := not_not.mp h1
      simp only [hcond, ↓reduceIte, h1, Machine.liftRightProgram_pure, Machine.runFrom_pure,
        Machine.closeEval_pure, PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl⟩
      exact {
        aborted_eq := hs₂.aborted_eq
        delivered_eq := by simp [h0, h1in]
        r2s_spec := fun _ => ⟨d, hd, fun _ h0' => absurd h0 h0', fun h1' => absurd h1in h1'⟩
        s2r_spec := fun _ => ⟨d, cipher, hd, rfl, fun _ h1' => absurd h1in h1',
          fun h0' => absurd h0 h0', fun h0' => absurd h0 h0'⟩
        pre_r2s_choice := fun _ h => absurd h (by simp [hr2s])
        pre_s2r_msgs := fun _ h => absurd h (by simp)
        corrupt_both_idle := hs₂.corrupt_both_idle
        no_abort_after_s2r := fun _ => hab
        r2s_implies_h2r := fun h1' => absurd h1in h1'
        s2r_implies_h2s := fun h0' => absurd h0 h0'
        s2r_implies_r2s := fun _ => hr2s }
  · have hcond' : ((0 : Fin 3) ∈ C && !sS.s2rDelivered && sS.r2sDelivered &&
        !sS.aborted) = false := Bool.eq_false_iff.mpr hcond
    simp only [hcond', Bool.false_eq_true, ↓reduceIte, Machine.liftRightProgram_pure,
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩; exact hs₂

private theorem simInv_step_abort {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (κ : ℕ) (r : RoutedNetR (OTOutput M) (HelperOTNetR M))
    (sS : HelperOTSimState M) (sF : OTState M) (s₂' : HelperOTSimState M × OTState M)
    (hs₂ : SimInv C (sS, sF))
    (hmem : (r, s₂') ∈ ((Machine.closeEval
      ((fotCorruptMachine M C κ).runFrom
        (Machine.liftRightProgram (partySpec 3 (OTInput M) (OTOutput M))
          (helperOTSimHandle C (.inr .abort) sS)) sF)).map
      (fun ((r', sS'), sF') => (r', (sS', sF')))).support) :
    SimInv C s₂' := by
  dsimp only [helperOTSimHandle, helperOTSimQuery] at hmem
  by_cases hs2r : sS.s2rDelivered = false
  · have hdel_false : sF.delivered = false := by
      by_cases hboth : (0 : Fin 3) ∈ C ∧ (1 : Fin 3) ∈ C
      · exact (hs₂.corrupt_both_idle hboth.left hboth.right).right.right
      · have hdeq := hs₂.delivered_eq
        simp only [hboth, ↓reduceIte] at hdeq
        exact hdeq.symm.trans hs2r
    simp only [hs2r, Bool.not_false, ↓reduceIte, Machine.liftRightProgram_bind,
      Machine.liftRightProgram_query, Machine.liftRightProgram_pure, Machine.runFrom_bind,
      Machine.runFrom_query, Machine.runFrom_pure] at hmem
    erw [fotCorruptMachine_inr_inr] at hmem
    dsimp only [fotMachine, IdealFunctionality.toProtocol, fot, StateT.run] at hmem
    simp only [hdel_false, Bool.not_false, ↓reduceIte, ProbOracleComp.sample_pure,
      map_pure, pure_bind, Machine.closeEval_pure, PMF.mem_support_map_iff,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, ⟨_, rfl, rfl⟩, _, rfl⟩
    dsimp only
    exact {
      aborted_eq := rfl
      delivered_eq := by by_cases hboth : (0 : Fin 3) ∈ C ∧ (1 : Fin 3) ∈ C <;> simp [hboth]
      r2s_spec := hs₂.r2s_spec
      s2r_spec := fun h => absurd h (by simp)
      pre_r2s_choice := hs₂.pre_r2s_choice
      pre_s2r_msgs := fun h0 _ => hs₂.pre_s2r_msgs h0 hs2r
      corrupt_both_idle := fun h0 h1 =>
        ⟨(hs₂.corrupt_both_idle h0 h1).left, (hs₂.corrupt_both_idle h0 h1).right.left, rfl⟩
      no_abort_after_s2r := fun h => absurd h (by simp)
      r2s_implies_h2r := hs₂.r2s_implies_h2r
      s2r_implies_h2s := fun _ h => absurd h (by simp)
      s2r_implies_r2s := fun h => absurd h (by simp) }
  · have hs2r' : sS.s2rDelivered = true := Bool.eq_true_of_not_eq_false hs2r
    simp only [hs2r', Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.closeEval_pure,
      PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩; exact hs₂

private theorem simInv_step {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (_h2 : (2 : Fin 3) ∉ C) (κ : ℕ)
    (q : (Fin 3 × OTInput M) ⊕ RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
    (s₂ : (execMachine (fot M).toProtocol (helperOTSim M) κ C).State)
    (r : execSpec 3 (OTInput M) (OTOutput M)
      (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M)) q)
    (s₂' : (execMachine (fot M).toProtocol (helperOTSim M) κ C).State)
    (hs₂ : SimInv C s₂)
    (hmem : (r, s₂') ∈ (Machine.closeEval
      (((execMachine (fot M).toProtocol (helperOTSim M) κ C).handle q).run s₂)).support) :
    SimInv C s₂' := by
  rcases s₂ with ⟨sS, sF⟩
  rcases q with ⟨i, x⟩ | nq
  · exact simInv_step_party C κ i x r sS sF s₂' hs₂ hmem
  · replace hmem := mem_support_exec_fot_net C κ nq r sS sF s₂' hmem
    rcases nq with ⟨_, _⟩ | hq
    · dsimp only [helperOTSimHandle] at hmem
      erw [Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.closeEval_pure,
        PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl⟩; exact hs₂
    · cases hq with
      | deliverH2S => exact simInv_step_deliverH2S C κ r sS sF s₂' hs₂ hmem
      | deliverH2R => exact simInv_step_deliverH2R C κ r sS sF s₂' hs₂ hmem
      | deliverR2S => exact simInv_step_deliverR2S C κ r sS sF s₂' hs₂ hmem
      | deliverS2R => exact simInv_step_deliverS2R C κ r sS sF s₂' hs₂ hmem
      | corruptH2S _ | corruptH2R _ =>
        dsimp only [helperOTSimHandle] at hmem
        erw [Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.closeEval_pure,
          PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, rfl⟩; exact hs₂
      | corruptR2S d => exact simInv_step_corruptR2S C κ d r sS sF s₂' hs₂ hmem
      | corruptS2R cipher => exact simInv_step_corruptS2R C κ cipher r sS sF s₂' hs₂ hmem
      | abort => exact simInv_step_abort C κ r sS sF s₂' hs₂ hmem

private theorem helperKernel_init_eq {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (h2 : (2 : Fin 3) ∉ C) (κ : ℕ) :
    ProbComp.eval (corruptRouter C (helperOTProtocol M κ C)).init =
      (ProbComp.eval (execMachine (fot M).toProtocol (helperOTSim M) κ C).init).bind
        (helperKernel C) := by
  dsimp only [corruptRouter, helperOTProtocol, execMachine, Machine.comp, liftAdversary,
    Machine.liftRight, IdealFunctionality.toProtocol, fot, helperOTSim, helperOTSimInit]
  simp only [h2, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
  by_cases h0 : (0 : Fin 3) ∈ C <;> by_cases h1 : (1 : Fin 3) ∈ C
  · simp only [h0, h1, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
      PMF.bind_bind, PMF.pure_bind, kernelTauPMF, kernelPairPMF, helperKernel, PMF.pure_map]
  · simp only [h0, h1, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
      PMF.bind_bind, PMF.pure_bind, kernelTauPMF, kernelPairPMF, helperKernel, PMF.pure_map,
      Bool.false_eq_true]
  · simp only [h0, h1, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
      PMF.bind_bind, PMF.pure_bind, kernelTauPMF, kernelPairPMF, helperKernel,
      PMF.map_comp, Function.comp_def, Bool.false_eq_true]
    conv_lhs =>
      arg 2; ext r0
      rw [PMF.bind_comm]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind (PMF.uniformOfFintype Bool)) (funext fun tau => ?_)
    cases tau
    · simp only [Bool.false_eq_true, ↓reduceIte, ← PMF.bind_pure_comp, Function.comp_def]
    · simp only [↓reduceIte, ← PMF.bind_pure_comp, Function.comp_def]
      rw [PMF.bind_comm]
  · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind, kernelTauPMF, kernelPairPMF, helperKernel, ← PMF.bind_pure_comp,
      Function.comp_def]
    conv_lhs =>
      arg 2; ext r0
      rw [PMF.bind_comm]
    rw [PMF.bind_comm]

private theorem helperKernel_receiverOut_eq {M : Type} [AddCommGroup M]
    (C : Finset (Fin 3)) (h2 : (2 : Fin 3) ∉ C) (h1 : (1 : Fin 3) ∉ C)
    {sS : HelperOTSimState M} {sF : OTState M} (hinv : SimInv C (sS, sF))
    (tau : Bool) (p : OTMessages M)
    (htau : sS.r2sDelivered = true → ∀ b d, sF.receiverChoice = some b →
      sS.sentD = some d → tau = xor b d)
    (hp : sS.s2rDelivered = true → ∀ d c, sS.sentD = some d → sS.sentCipher = some c →
      ((0 : Fin 3) ∈ C → p = sS.pair) ∧
      ((0 : Fin 3) ∉ C → ∀ msgs, sF.senderMsgs = some msgs →
        p = ⟨if d then c.m₁ - msgs.m₁ else c.m₀ - msgs.m₀,
             if d then c.m₀ - msgs.m₀ else c.m₁ - msgs.m₁⟩)) :
    HelperOTState.receiverOut C {
      helperPair := some p
      helperTau := tau
      senderMsgs := if (0 : Fin 3) ∈ C then none else sF.senderMsgs
      receiverChoice := sF.receiverChoice
      h2sDelivered := sS.h2sDelivered
      h2rDelivered := sS.h2rDelivered
      r2sDelivered := sS.r2sDelivered
      s2rDelivered := sS.s2rDelivered
      aborted := sS.aborted
      corruptPairH2S := none
      corruptTokH2R := none
      sentD := sS.sentD
      sentCipher := sS.sentCipher } = sF.receiverOutput := by
  dsimp only [HelperOTState.receiverOut, HelperOTState.effectiveToken, OTState.receiverOutput]
  have hab_eq : sS.aborted = sF.aborted := hinv.aborted_eq
  simp only [h1, h2, ↓reduceIte, hab_eq]
  by_cases hab : sF.aborted = true
  · simp [hab]
  · have hdel : sS.s2rDelivered = sF.delivered := by
      have hd := hinv.delivered_eq
      simp only [h1, and_false, ↓reduceIte] at hd
      exact hd
    simp only [hab, Bool.false_eq_true, ↓reduceIte, hdel]
    by_cases hs2r : sS.s2rDelivered = true
    · have hdel' : sF.delivered = true := hdel.symm.trans hs2r
      simp only [hdel', ↓reduceIte, Option.map_some]
      rcases hinv.s2r_spec hs2r with ⟨d, c, hd, hc, h01, h00, -⟩
      dsimp only at hd hc h01 h00
      have hr2s := hinv.s2r_implies_r2s hs2r
      by_cases h0 : (0 : Fin 3) ∈ C
      · have hmsgs := h01 h0 h1
        rcases Option.isSome_iff_exists.mp ((hinv.r2s_spec hr2s).choose_spec.right.right h1) with
          ⟨b, hb⟩
        dsimp only at hmsgs hb
        have htau_eq := htau hr2s b d hb hd
        have hp_eq := (hp hs2r d c hd hc).left h0
        simp only [hb, hc, hmsgs, htau_eq, hp_eq]
        cases b <;> cases d <;> simp [OTMessages.select]
      · rcases h00 h0 h1 with ⟨hms, hrc⟩
        obtain ⟨msgs, hmsgs⟩ := Option.isSome_iff_exists.mp hms
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hrc
        have htau_eq := htau hr2s b d hb hd
        have hp_eq := (hp hs2r d c hd hc).right h0 msgs hmsgs
        simp only [hb, hc, hmsgs, htau_eq, hp_eq]
        cases b <;> cases d <;> simp [OTMessages.select, sub_sub_cancel]
    · have hdel' : sF.delivered = false := by
        simpa [hs2r] using hdel.symm
      simp [hdel']

private theorem helperKernel_step_party_0 {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (κ : ℕ) (x : OTInput M)
    (sS : HelperOTSimState M) (sF : OTState M)
    (hs₂ : SimInv C (sS, sF)) (h0 : (0 : Fin 3) ∉ C) :
    (helperKernel C (sS, sF)).bind (fun s₁ => PMF.pure (helperOTPartyStep C 0 x s₁)) =
      ((Machine.closeEval (((fotMachine M C κ).handle (.inl (0, x))).run sF)).map
        (fun (r, sF') => (r, (sS, sF')))).bind
        (fun (r, s₂') => (helperKernel C s₂').map (r, ·)) := by
  cases x with
  | send msgs =>
    dsimp only [helperOTPartyStep, fotMachine, IdealFunctionality.toProtocol, fot, StateT.run,
      helperKernel, kernelTauPMF, kernelPairPMF]
    simp only [h0, ↓reduceIte, Machine.closeEval_sample, PMF.bind_bind, PMF.map_bind,
      PMF.bind_map, Function.comp_def]
    by_cases hnone : sF.senderMsgs.isNone
    · have hs2r : sS.s2rDelivered = false := by
        by_contra hs2r
        have ht := Bool.eq_true_of_not_eq_false hs2r
        rcases hs₂.s2r_spec ht with ⟨_, _, _, _, _, h00, h10⟩
        by_cases h1 : (1 : Fin 3) ∈ C
        · have hms := (h10 h0 h1).left
          cases hsm : sF.senderMsgs <;> simp [hsm] at hnone hms
        · have hms := (h00 h0 h1).left
          cases hsm : sF.senderMsgs <;> simp [hsm] at hnone hms
      simp only [hnone, ↓reduceIte, hs2r, Bool.false_eq_true, ProbComp.eval_pure,
        PMF.pure_bind, PMF.bind_bind, ← PMF.bind_pure_comp, Function.comp_def]
    · have hnone' : sF.senderMsgs.isNone = false := Bool.eq_false_iff.mpr hnone
      simp only [hnone', Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
        PMF.pure_bind, PMF.bind_bind, ← PMF.bind_pure_comp, Function.comp_def]
  | choose _ | query =>
    dsimp only [helperOTPartyStep, fotMachine, IdealFunctionality.toProtocol, fot, StateT.run,
      helperKernel, kernelTauPMF, kernelPairPMF]
    simp only [h0, ↓reduceIte, Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_bind,
      PMF.bind_bind, ← PMF.bind_pure_comp, Function.comp_def]

private theorem helperKernel_step_party_1 {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (h2 : (2 : Fin 3) ∉ C) (κ : ℕ) (x : OTInput M)
    (sS : HelperOTSimState M) (sF : OTState M)
    (hs₂ : SimInv C (sS, sF)) (h1 : (1 : Fin 3) ∉ C) :
    (helperKernel C (sS, sF)).bind (fun s₁ => PMF.pure (helperOTPartyStep C 1 x s₁)) =
      ((Machine.closeEval (((fotMachine M C κ).handle (.inl (1, x))).run sF)).map
        (fun (r, sF') => (r, (sS, sF')))).bind
        (fun (r, s₂') => (helperKernel C s₂').map (r, ·)) := by
  cases x with
  | choose b =>
    dsimp only [helperOTPartyStep, fotMachine, IdealFunctionality.toProtocol, fot, StateT.run,
      helperKernel, kernelTauPMF, kernelPairPMF]
    simp only [Fin.reduceEq, h1, ↓reduceIte, Machine.closeEval_sample, PMF.bind_bind,
      ← PMF.bind_pure_comp, Function.comp_def]
    by_cases hnone : sF.receiverChoice.isNone
    · have hr2s : sS.r2sDelivered = false := by
        by_contra hr2s
        have ht := Bool.eq_true_of_not_eq_false hr2s
        have hrc := (hs₂.r2s_spec ht).choose_spec.right.right h1
        cases hrc0 : sF.receiverChoice <;> simp [hrc0] at hnone hrc
      simp only [hnone, ↓reduceIte, hr2s, Bool.false_eq_true, ProbComp.eval_pure, PMF.pure_bind]
    · have hnone' : sF.receiverChoice.isNone = false := Bool.eq_false_iff.mpr hnone
      simp only [hnone', Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
  | query =>
    dsimp only [helperOTPartyStep, fotMachine, IdealFunctionality.toProtocol, fot, StateT.run,
      helperKernel]
    simp only [Fin.reduceEq, h1, ↓reduceIte, Machine.closeEval_sample, ProbComp.eval_pure,
      PMF.pure_map, PMF.pure_bind, PMF.bind_bind, PMF.map_bind, PMF.bind_map, Function.comp_def]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun tau htau => ?_
    rw [PMF.map_comp, ← PMF.bind_pure_comp]
    dsimp only [Function.comp_def]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun p hp => ?_
    have htau_fun : sS.r2sDelivered = true → ∀ b d, sF.receiverChoice = some b →
        sS.sentD = some d → tau = xor b d := fun hr2s b d hb hd => by
      dsimp only [kernelTauPMF] at htau
      simp only [h1, ↓reduceIte, hr2s, hb, hd, PMF.mem_support_pure_iff] at htau
      exact htau
    have hp_fun : sS.s2rDelivered = true → ∀ d c, sS.sentD = some d →
        sS.sentCipher = some c →
        ((0 : Fin 3) ∈ C → p = sS.pair) ∧
        ((0 : Fin 3) ∉ C → ∀ msgs, sF.senderMsgs = some msgs →
          p = ⟨if d then c.m₁ - msgs.m₁ else c.m₀ - msgs.m₀,
               if d then c.m₀ - msgs.m₀ else c.m₁ - msgs.m₁⟩) := fun hs2r d c hd hc => by
      refine ⟨fun h0 => ?_, fun h0 msgs hmsgs => ?_⟩
      · dsimp only [kernelPairPMF] at hp
        simp only [h0, ↓reduceIte, PMF.mem_support_pure_iff] at hp
        exact hp
      · dsimp only [kernelPairPMF] at hp
        simp only [h0, h1, ↓reduceIte, hs2r, hmsgs, hc, hd, PMF.mem_support_pure_iff] at hp
        exact hp
    rw [helperKernel_receiverOut_eq C h2 h1 hs₂ tau p htau_fun hp_fun]
  | send _ =>
    dsimp only [helperOTPartyStep, fotMachine, IdealFunctionality.toProtocol, fot, StateT.run,
      helperKernel]
    simp only [Fin.reduceEq, h1, ↓reduceIte, Machine.closeEval_sample, ProbComp.eval_pure,
      PMF.pure_bind, PMF.bind_bind, ← PMF.bind_pure_comp, Function.comp_def]

private theorem helperKernel_step_party {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (h2 : (2 : Fin 3) ∉ C) (κ : ℕ)
    (i : Fin 3) (x : OTInput M) (sS : HelperOTSimState M) (sF : OTState M)
    (hs₂ : SimInv C (sS, sF)) :
    (helperKernel C (sS, sF)).bind
        (fun s₁ => Machine.closeEval
          (((corruptRouter C (helperOTProtocol M κ C)).handle (.inl (i, x))).run s₁)) =
      (Machine.closeEval
          (((execMachine (fot M).toProtocol (helperOTSim M) κ C).handle
            (.inl (i, x))).run (sS, sF))).bind
        (fun (r, s₂') => (helperKernel C s₂').map (r, ·)) := by
  rw [closeEval_helperOT_bind_inl, closeEval_exec_fot_party, fotCorruptMachine_inl]
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte, Machine.closeEval_pure, PMF.pure_map, PMF.pure_bind]
    rfl
  · simp only [hi, ↓reduceIte]
    fin_cases i
    · exact helperKernel_step_party_0 C κ x sS sF hs₂ (by simpa using hi)
    · exact helperKernel_step_party_1 C h2 κ x sS sF hs₂ (by simpa using hi)
    · dsimp only [helperOTPartyStep, fotMachine, IdealFunctionality.toProtocol, fot, StateT.run,
        helperKernel]
      have h20 : ∀ (h : 2 < 3), (⟨2, h⟩ : Fin 3) ≠ 0 :=
        fun _ heq => Nat.succ_ne_zero 1 (congrArg Fin.val heq)
      have h21 : ∀ (h : 2 < 3), (⟨2, h⟩ : Fin 3) ≠ 1 :=
        fun _ heq => Nat.zero_ne_one (Nat.succ.inj (congrArg Fin.val heq)).symm
      simp only [Machine.closeEval_sample, h20 _, h21 _, ↓reduceIte, ProbComp.eval_pure,
        PMF.pure_bind, PMF.bind_bind, ← PMF.bind_pure_comp, Function.comp_def]
      rfl

private theorem helperKernel_step_deliverH2S {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (h2 : (2 : Fin 3) ∉ C) (κ : ℕ)
    (sS : HelperOTSimState M) (sF : OTState M) (hs₂ : SimInv C (sS, sF)) :
    (helperKernel C (sS, sF)).bind
        (fun s₁ => Machine.closeEval
          (((corruptRouter C (helperOTProtocol M κ C)).handle
            (.inr (.inr .deliverH2S))).run s₁)) =
      (Machine.closeEval
          (((execMachine (fot M).toProtocol (helperOTSim M) κ C).handle
            (.inr (.inr .deliverH2S))).run (sS, sF))).bind
        (fun (r, s₂') => (helperKernel C s₂').map (r, ·)) := by
  rw [closeEval_helperOT_bind_inr_inr, closeEval_exec_fot_net]
  refine (?_ : @Eq (PMF ((Option (OTOutput M) ⊕ HelperOTNetR M) × HelperOTState M)) _ _)
  dsimp only [helperOTNetStep, helperOTSim, helperOTSimHandle, StateT.run, helperKernel]
  by_cases hh2s : sS.h2sDelivered = true
  · simp only [decide_eq_false h2, hh2s, Bool.false_or, ↓reduceIte,
      Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.closeEval_pure,
      PMF.pure_bind, PMF.bind_bind,
      ← PMF.bind_pure_comp, Function.comp_def]
    rfl
  · have hfalse : sS.h2sDelivered = false := Bool.eq_false_iff.mpr hh2s
    have hs2r : (0 : Fin 3) ∉ C → sS.s2rDelivered = false := fun h0 => by
      by_contra h
      exact Bool.false_ne_true (hfalse.symm.trans (hs₂.s2r_implies_h2s h0
        (Bool.eq_true_of_not_eq_false h)))
    by_cases h0 : (0 : Fin 3) ∈ C
    · simp only [decide_eq_false h2, hfalse, Bool.false_eq_true, Bool.false_or, ↓reduceIte, h0,
        Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.closeEval_pure,
        PMF.pure_bind, PMF.bind_bind,
        ← PMF.bind_pure_comp, Function.comp_def]
      dsimp only [kernelPairPMF, kernelTauPMF]
      simp only [h0, ↓reduceIte, PMF.pure_bind]
    · simp only [decide_eq_false h2, hfalse, Bool.false_eq_true, Bool.false_or, ↓reduceIte, h0,
        hs2r h0, Machine.liftRightProgram_pure, Machine.runFrom_pure,
        Machine.closeEval_pure, PMF.pure_bind,
        PMF.bind_bind, ← PMF.bind_pure_comp, Function.comp_def]
      dsimp only [kernelPairPMF, kernelTauPMF]
      simp only [h0, hs2r h0, ↓reduceIte]

private theorem helperKernel_step_deliverH2R {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (h2 : (2 : Fin 3) ∉ C) (κ : ℕ)
    (sS : HelperOTSimState M) (sF : OTState M) (hs₂ : SimInv C (sS, sF)) :
    (helperKernel C (sS, sF)).bind
        (fun s₁ => Machine.closeEval
          (((corruptRouter C (helperOTProtocol M κ C)).handle
            (.inr (.inr .deliverH2R))).run s₁)) =
      (Machine.closeEval
          (((execMachine (fot M).toProtocol (helperOTSim M) κ C).handle
            (.inr (.inr .deliverH2R))).run (sS, sF))).bind
        (fun (r, s₂') => (helperKernel C s₂').map (r, ·)) := by
  rw [closeEval_helperOT_bind_inr_inr, closeEval_exec_fot_net]
  refine (?_ : @Eq (PMF ((Option (OTOutput M) ⊕ HelperOTNetR M) × HelperOTState M)) _ _)
  dsimp only [helperOTNetStep, HelperOTState.effectiveToken, helperOTSim, helperOTSimHandle,
    StateT.run, helperKernel]
  by_cases hh2r : sS.h2rDelivered = true
  · simp only [decide_eq_false h2, hh2r, Bool.false_or, ↓reduceIte,
      Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.closeEval_pure,
      PMF.pure_bind, PMF.bind_bind,
      ← PMF.bind_pure_comp, Function.comp_def]
    rfl
  · have hfalse : sS.h2rDelivered = false := Bool.eq_false_iff.mpr hh2r
    by_cases h1 : (1 : Fin 3) ∈ C
    · simp only [decide_eq_false h2, hfalse, Bool.false_eq_true, Bool.false_or, ↓reduceIte, h1,
        Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.closeEval_pure,
        PMF.pure_bind, PMF.bind_bind,
        ← PMF.bind_pure_comp, Function.comp_def]
      dsimp only [kernelTauPMF, kernelPairPMF]
      simp only [h1, ↓reduceIte, h2, Option.map_some, PMF.pure_bind]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun p hp => ?_
      have hsel : p.select sS.tau = sS.pair.select sS.tau := by
        by_cases h0 : (0 : Fin 3) ∈ C
        · simp only [h0, ↓reduceIte, PMF.mem_support_pure_iff] at hp
          rw [hp]
        · by_cases hs2r : sS.s2rDelivered = true
          · simp only [h0, hs2r, ↓reduceIte] at hp
            rcases hs₂.s2r_spec hs2r with ⟨d, c, hd, hc, -, -, h10⟩
            rcases h10 h0 h1 with ⟨hms, -⟩
            obtain ⟨msgs, hmsgs⟩ := Option.isSome_iff_exists.mp hms
            rw [hmsgs, hc, hd] at hp
            dsimp only at hp
            simp only [PMF.mem_support_pure_iff] at hp
            rw [hp]
            cases sS.tau <;> rfl
          · have hs2r' : sS.s2rDelivered = false := Bool.eq_false_iff.mpr hs2r
            simp only [h0, hs2r', Bool.false_eq_true, ↓reduceIte,
              PMF.mem_support_map_iff] at hp
            rcases hp with ⟨other, -, rfl⟩
            cases sS.tau <;> rfl
      simp only [hsel]
    · have hr2s : sS.r2sDelivered = false := by
        by_contra h
        exact Bool.false_ne_true (hfalse.symm.trans (hs₂.r2s_implies_h2r h1
          (Bool.eq_true_of_not_eq_false h)))
      simp only [decide_eq_false h2, hfalse, Bool.false_eq_true, Bool.false_or, ↓reduceIte, h1,
        hr2s, Machine.liftRightProgram_pure, Machine.runFrom_pure,
        Machine.closeEval_pure, PMF.pure_bind,
        PMF.bind_bind, ← PMF.bind_pure_comp, Function.comp_def]
      dsimp only [kernelTauPMF, kernelPairPMF]
      simp only [h1, hr2s, ↓reduceIte]

private theorem helperKernel_step_deliverR2S {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (h2 : (2 : Fin 3) ∉ C) (κ : ℕ)
    (sS : HelperOTSimState M) (sF : OTState M) (hs₂ : SimInv C (sS, sF)) :
    (helperKernel C (sS, sF)).bind
        (fun s₁ => Machine.closeEval
          (((corruptRouter C (helperOTProtocol M κ C)).handle
            (.inr (.inr .deliverR2S))).run s₁)) =
      (Machine.closeEval
          (((execMachine (fot M).toProtocol (helperOTSim M) κ C).handle
            (.inr (.inr .deliverR2S))).run (sS, sF))).bind
        (fun (r, s₂') => (helperKernel C s₂').map (r, ·)) := by
  rw [closeEval_helperOT_bind_inr_inr, closeEval_exec_fot_net]
  refine (?_ : @Eq (PMF ((Option (OTOutput M) ⊕ HelperOTNetR M) × HelperOTState M)) _ _)
  dsimp only [helperOTNetStep, HelperOTState.effectiveToken, helperOTSim, liftAdversary,
    Machine.liftRight, helperOTSimHandle, helperOTSimQuery, StateT.run, helperKernel]
  by_cases hcond : ((1 : Fin 3) ∈ C || sS.r2sDelivered || !sS.h2rDelivered) = true
  · dsimp only [fotCorruptMachine, corruptRouter, IdealFunctionality.toProtocol, fot]
    simp only [hcond, ↓reduceIte, Machine.liftRightProgram_pure, Machine.runFrom_pure,
      Machine.closeEval_pure, PMF.pure_bind, PMF.bind_bind, ← PMF.bind_pure_comp,
      Function.comp_def]
  · rw [Bool.not_eq_true] at hcond
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hcond
    rcases hcond with ⟨⟨h1', hr2s⟩, hh2r⟩
    have h1 : (1 : Fin 3) ∉ C := by simpa using h1'
    simp only [decide_false, h1, hr2s, hh2r, h2, Bool.not_true, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
      Machine.runFrom_bind, Machine.runFrom_query]
    erw [fotCorruptMachine_inr_inr]
    dsimp only [fotMachine, IdealFunctionality.toProtocol, fot, StateT.run]
    simp only [ProbOracleComp.sample_pure, map_pure, pure_bind, OTState.status]
    cases hrc : sF.receiverChoice with
    | none =>
      simp only [Option.isSome_none, hr2s, hh2r, hrc, Bool.not_true, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, Machine.liftRightProgram_pure, Machine.runFrom_pure,
        Machine.closeEval_pure, PMF.pure_bind, PMF.bind_bind, ← PMF.bind_pure_comp,
        Function.comp_def]
      rfl
    | some b =>
      simp only [Option.isSome_some, ↓reduceIte, Machine.liftRightProgram_bind,
        Machine.liftRightProgram_sample, Machine.liftRightProgram_pure, Machine.runFrom_bind,
        Machine.runFrom_sample, Machine.runFrom_pure, Machine.closeEval_map, Machine.closeEval_bind,
        Machine.closeEval_sample, Machine.closeEval_pure, ProbComp.eval_uniform, PMF.map_bind,
        PMF.bind_map, PMF.bind_bind, Function.comp_def]
      dsimp only [kernelTauPMF]
      simp only [h1, hr2s, hrc, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, PMF.bind_bind,
        Bool.false_or, Bool.not_true, Option.map_some, ← PMF.bind_pure_comp, Function.comp_def]
      have hs2r : sS.s2rDelivered = false := Bool.eq_false_iff.mpr fun h =>
        Bool.false_ne_true (hr2s.symm.trans (hs₂.s2r_implies_r2s h))
      have hpair_eq' (d : Bool) : kernelPairPMF C (sS, sF) = kernelPairPMF C
          ({ sS with h2rDelivered := true, r2sDelivered := true, sentD := some d }, sF) := by
        simp [kernelPairPMF, hs2r]
      dsimp only [fotCorruptMachine, corruptRouter, IdealFunctionality.toProtocol, fot]
      have hxb (x : Bool) : xor b (xor b x) = x := by cases b <;> cases x <;> rfl
      rw [← Probability.PMF.uniformOfFintype_bind_equiv
        ⟨fun x => xor b x, fun x => xor b x, hxb, hxb⟩]
      refine congrArg (PMF.bind (PMF.uniformOfFintype Bool)) (funext fun tau => ?_)
      rw [← hpair_eq' tau]
      refine congrArg (PMF.bind (kernelPairPMF C (sS, sF))) (funext fun p => ?_)
      simp only [Equiv.coe_fn_mk, hxb]

private theorem helperKernel_step_deliverS2R_c00 {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (h0 : (0 : Fin 3) ∉ C) (h1 : (1 : Fin 3) ∉ C) (h2 : (2 : Fin 3) ∉ C)
    {sS : HelperOTSimState M} {sF : OTState M} (hs₂ : SimInv C (sS, sF))
    (hs2r : sS.s2rDelivered = false) (_hh2s : sS.h2sDelivered = true)
    (hr2s : sS.r2sDelivered = true) (_hab : sS.aborted = false)
    {msgs : OTMessages M} (hmsgs : sF.senderMsgs = some msgs) :
    (helperKernel C (sS, sF)).bind (fun s₁ =>
        PMF.pure
          ((Sum.inr (α := Option (OTOutput M)) (HelperOTNetR.pairMsg
              (some ⟨msgs.m₀ + (OTMessages.select (s₁.effectivePair C |>.getD ⟨0, 0⟩)
                (s₁.sentD.getD false)),
                msgs.m₁ + (OTMessages.select (s₁.effectivePair C |>.getD ⟨0, 0⟩)
                (!(s₁.sentD.getD false)))⟩)),
            { s₁ with
              s2rDelivered := true
              sentCipher := some ⟨msgs.m₀ + (OTMessages.select (s₁.effectivePair C |>.getD ⟨0, 0⟩)
                (s₁.sentD.getD false)),
                msgs.m₁ + (OTMessages.select (s₁.effectivePair C |>.getD ⟨0, 0⟩)
                (!(s₁.sentD.getD false)))⟩ }))) =
      (PMF.uniformOfFintype M).bind (fun c0 => (PMF.uniformOfFintype M).bind (fun c1 =>
        (helperKernel C
          ({ sS with s2rDelivered := true, sentCipher := some ⟨c0, c1⟩ },
            { sF with delivered := true })).map
          (Sum.inr (α := Option (OTOutput M)) (HelperOTNetR.pairMsg (some ⟨c0, c1⟩)), ·))) := by
  rcases hs₂.r2s_spec hr2s with ⟨d, hd, -, h11⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h11 h1)
  dsimp only at hd hb
  dsimp only [helperKernel, kernelTauPMF, kernelPairPMF]
  simp only [h0, h1, h2, hs2r, hr2s, hmsgs, hd, hb, Bool.false_eq_true, ↓reduceIte,
    HelperOTState.effectivePair, PMF.pure_bind, PMF.map_bind, PMF.bind_map, PMF.bind_bind]
  let mkRes (d : Bool) (p c : OTMessages M) :
      PMF ((Option (OTOutput M) ⊕ HelperOTNetR M) × HelperOTState M) :=
    PMF.pure (Sum.inr (HelperOTNetR.pairMsg (some c)),
      ({ helperPair := some p, helperTau := xor b d, senderMsgs := some msgs,
         receiverChoice := some b, h2sDelivered := sS.h2sDelivered,
         h2rDelivered := sS.h2rDelivered, r2sDelivered := true, s2rDelivered := true,
         aborted := sS.aborted, sentD := some d, sentCipher := some c } : HelperOTState M))
  cases d
  · simp only [OTMessages.select_false, OTMessages.select_true, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte, Option.getD_some, PMF.pure_map, Function.comp_def]
    rw [Probability.PMF.uniformOfFintype_bind_add_offset msgs.m₀ (fun c0 r0 =>
      (PMF.uniformOfFintype M).bind fun r1 => mkRes false ⟨r0, r1⟩ ⟨c0, msgs.m₁ + r1⟩)]
    refine congrArg (PMF.bind (PMF.uniformOfFintype M)) (funext fun c0 => ?_)
    rw [Probability.PMF.uniformOfFintype_bind_add_offset msgs.m₁
      (fun c1 r1 => mkRes false ⟨-msgs.m₀ + c0, r1⟩ ⟨c0, c1⟩)]
    refine congrArg (PMF.bind (PMF.uniformOfFintype M)) (funext fun c1 => ?_)
    simp [mkRes, sub_eq_add_neg, add_comm]
  · simp only [OTMessages.select_true, OTMessages.select_false, Bool.not_true, ↓reduceIte,
      Option.getD_some, PMF.pure_map, Function.comp_def]
    rw [PMF.bind_comm, Probability.PMF.uniformOfFintype_bind_add_offset msgs.m₀ (fun c0 r1 =>
      (PMF.uniformOfFintype M).bind fun r0 => mkRes true ⟨r0, r1⟩ ⟨c0, msgs.m₁ + r0⟩)]
    refine congrArg (PMF.bind (PMF.uniformOfFintype M)) (funext fun c0 => ?_)
    rw [Probability.PMF.uniformOfFintype_bind_add_offset msgs.m₁
      (fun c1 r0 => mkRes true ⟨r0, -msgs.m₀ + c0⟩ ⟨c0, c1⟩)]
    refine congrArg (PMF.bind (PMF.uniformOfFintype M)) (funext fun c1 => ?_)
    simp [mkRes, sub_eq_add_neg, add_comm]

private theorem helperKernel_step_deliverS2R_c01 {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (h0 : (0 : Fin 3) ∉ C) (h1 : (1 : Fin 3) ∈ C) (h2 : (2 : Fin 3) ∉ C)
    {sS : HelperOTSimState M} {sF : OTState M} (hs₂ : SimInv C (sS, sF))
    (hs2r : sS.s2rDelivered = false) (hr2s : sS.r2sDelivered = true)
    {msgs : OTMessages M} (hmsgs : sF.senderMsgs = some msgs) :
    (helperKernel C (sS, sF)).bind (fun s₁ =>
        PMF.pure
          ((Sum.inr (α := Option (OTOutput M)) (HelperOTNetR.pairMsg
              (some ⟨msgs.m₀ + (OTMessages.select (s₁.effectivePair C |>.getD ⟨0, 0⟩)
                (s₁.sentD.getD false)),
                msgs.m₁ + (OTMessages.select (s₁.effectivePair C |>.getD ⟨0, 0⟩)
                (!(s₁.sentD.getD false)))⟩)),
            { s₁ with
              s2rDelivered := true
              sentCipher := some ⟨msgs.m₀ + (OTMessages.select (s₁.effectivePair C |>.getD ⟨0, 0⟩)
                (s₁.sentD.getD false)),
                msgs.m₁ + (OTMessages.select (s₁.effectivePair C |>.getD ⟨0, 0⟩)
                (!(s₁.sentD.getD false)))⟩ }))) =
      (PMF.uniformOfFintype M).bind (fun dummy =>
        let c := helperOTSimCipher sS.tau (sS.sentD.getD false) sS.pair
          (msgs.select (xor (sS.sentD.getD false) sS.tau)) dummy
        (helperKernel C
          ({ sS with s2rDelivered := true, sentCipher := some c },
            { sF with delivered := true })).map
          (Sum.inr (α := Option (OTOutput M)) (HelperOTNetR.pairMsg (some c)), ·)) := by
  rcases hs₂.r2s_spec hr2s with ⟨d, hd, -⟩
  dsimp only at hd
  dsimp only [helperKernel, kernelTauPMF, kernelPairPMF]
  simp only [h0, h1, h2, hs2r, hmsgs, hd, Option.getD_some, Bool.false_eq_true, ↓reduceIte,
    HelperOTState.effectivePair, helperOTSimCipher, PMF.pure_bind, PMF.bind_map, PMF.pure_map,
    Function.comp_def]
  let mkRes (t d : Bool) (p c : OTMessages M) :
      PMF ((Option (OTOutput M) ⊕ HelperOTNetR M) × HelperOTState M) :=
    PMF.pure (Sum.inr (HelperOTNetR.pairMsg (some c)),
      ({ helperPair := some p, helperTau := t, senderMsgs := some msgs, receiverChoice := none,
         h2sDelivered := sS.h2sDelivered, h2rDelivered := sS.h2rDelivered,
         r2sDelivered := sS.r2sDelivered, s2rDelivered := true, aborted := sS.aborted,
         sentD := some d, sentCipher := some c } : HelperOTState M))
  cases htau : sS.tau <;> cases d
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, Bool.not_false,
      OTMessages.select_false, OTMessages.select_true]
    rw [Probability.PMF.uniformOfFintype_bind_add_offset msgs.m₁
      (fun c1 r1 => mkRes false false ⟨sS.pair.m₀, r1⟩ ⟨msgs.m₀ + sS.pair.m₀, c1⟩)]
    exact congrArg _ (funext fun _ => by simp [mkRes, sub_eq_add_neg, add_comm])
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, Bool.not_true,
      OTMessages.select_true, OTMessages.select_false]
    rw [Probability.PMF.uniformOfFintype_bind_add_offset msgs.m₀
      (fun c0 r1 => mkRes false true ⟨sS.pair.m₀, r1⟩ ⟨c0, msgs.m₁ + sS.pair.m₀⟩)]
    exact congrArg _ (funext fun _ => by simp [mkRes, sub_eq_add_neg, add_comm])
  · simp only [↓reduceIte, Bool.xor_true, Bool.not_false, Bool.not_true,
      OTMessages.select_false, OTMessages.select_true]
    rw [Probability.PMF.uniformOfFintype_bind_add_offset msgs.m₀
      (fun c0 r0 => mkRes true false ⟨r0, sS.pair.m₁⟩ ⟨c0, msgs.m₁ + sS.pair.m₁⟩)]
    exact congrArg _ (funext fun _ => by simp [mkRes, sub_eq_add_neg, add_comm])
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_true, Bool.not_true, Bool.not_false,
      OTMessages.select_true, OTMessages.select_false]
    rw [Probability.PMF.uniformOfFintype_bind_add_offset msgs.m₁
      (fun c1 r0 => mkRes true true ⟨r0, sS.pair.m₁⟩ ⟨msgs.m₀ + sS.pair.m₁, c1⟩)]
    exact congrArg _ (funext fun _ => by simp [mkRes, sub_eq_add_neg, add_comm])

private theorem helperKernel_step_deliverS2R_bind_aux {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (h0 : (0 : Fin 3) ∉ C) (h2 : (2 : Fin 3) ∉ C)
    {sS : HelperOTSimState M} {sF : OTState M} {msgs : OTMessages M} {d : Bool}
    (hs2r : sS.s2rDelivered = false) (hh2s : sS.h2sDelivered = true)
    (hr2s : sS.r2sDelivered = true) (hab : sS.aborted = false)
    (hsm : sF.senderMsgs = some msgs) (hd : sS.sentD = some d)
    {rhs : PMF ((Option (OTOutput M) ⊕ HelperOTNetR M) × HelperOTState M)}
    (hrhs : (helperKernel C (sS, sF)).bind (fun s₁ =>
        PMF.pure
          ((Sum.inr (α := Option (OTOutput M)) (HelperOTNetR.pairMsg
              (some ⟨msgs.m₀ + (OTMessages.select (s₁.effectivePair C |>.getD ⟨0, 0⟩)
                (s₁.sentD.getD false)),
                msgs.m₁ + (OTMessages.select (s₁.effectivePair C |>.getD ⟨0, 0⟩)
                (!(s₁.sentD.getD false)))⟩)),
            { s₁ with
              s2rDelivered := true
              sentCipher := some ⟨msgs.m₀ + (OTMessages.select (s₁.effectivePair C |>.getD ⟨0, 0⟩)
                (s₁.sentD.getD false)),
                msgs.m₁ + (OTMessages.select (s₁.effectivePair C |>.getD ⟨0, 0⟩)
                (!(s₁.sentD.getD false)))⟩ }))) = rhs) :
    (helperKernel C (sS, sF)).bind (fun s₁ =>
        PMF.pure (Sum.inr (α := Option (OTOutput M)) (helperOTNetStep C .deliverS2R s₁).fst,
          (helperOTNetStep C .deliverS2R s₁).snd)) = rhs := by
  refine Eq.trans (Probability.PMF.bind_congr_on_support _ _ _ fun s₁ hs₁ => ?_) hrhs
  dsimp only [helperKernel] at hs₁
  rw [PMF.mem_support_bind_iff] at hs₁
  rcases hs₁ with ⟨_, -, hs₁⟩
  rw [PMF.mem_support_map_iff] at hs₁
  rcases hs₁ with ⟨p, -, rfl⟩
  dsimp only [helperOTNetStep, HelperOTState.effectivePair]
  simp only [h0, h2, hsm, hd, hh2s, hr2s, hs2r, hab, decide_false, Bool.not_true,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte, Option.getD_some]

private theorem helperKernel_step_deliverS2R_ready {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (h2 : (2 : Fin 3) ∉ C) (κ : ℕ)
    (sS : HelperOTSimState M) (sF : OTState M) (hs₂ : SimInv C (sS, sF))
    (h0 : (0 : Fin 3) ∉ C) (hs2r : sS.s2rDelivered = false) (hh2s : sS.h2sDelivered = true)
    (hr2s : sS.r2sDelivered = true) (hab : sS.aborted = false)
    {msgs : OTMessages M} (hsm : sF.senderMsgs = some msgs) :
    (helperKernel C (sS, sF)).bind (fun s₁ =>
        PMF.pure (Sum.inr (α := Option (OTOutput M)) (helperOTNetStep C .deliverS2R s₁).fst,
          (helperOTNetStep C .deliverS2R s₁).snd)) =
      ((Machine.closeEval
          ((fotCorruptMachine M C κ).runFrom
            (Machine.liftRightProgram (partySpec 3 (OTInput M) (OTOutput M))
              (((helperOTSim M κ C).handle (.inr .deliverS2R)).run sS)) sF)).map
          (fun ((r, sS'), sF') => (r, (sS', sF')))).bind
        (fun (r, s₂') => (helperKernel C s₂').map (r, ·)) := by
  dsimp only [helperOTSim, liftAdversary, Machine.liftRight, helperOTSimHandle, helperOTSimQuery,
    StateT.run]
  simp only [decide_false, h0, hs2r, hh2s, hr2s, hab, Bool.not_true, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
    Machine.runFrom_bind, Machine.runFrom_query]
  erw [fotCorruptMachine_inr_inr]
  dsimp only [fotMachine, IdealFunctionality.toProtocol, fot, StateT.run]
  have habF : sF.aborted = false := hs₂.aborted_eq.symm.trans hab
  rcases hs₂.r2s_spec hr2s with ⟨d, hd, h10, h11⟩
  dsimp only at hd h10 h11
  have hrec : sF.receiverChoice.isSome = true :=
    if h1 : (1 : Fin 3) ∈ C then (h10 h1 h0).symm ▸ rfl else h11 h1
  have hdeliv : (sF.senderMsgs.isSome && sF.receiverChoice.isSome && !sF.aborted) = true := by
    simp [hsm, hrec, habF]
  simp only [ProbOracleComp.sample_pure, map_pure, pure_bind, OTState.status, hsm,
    Option.isSome_some, habF, Bool.not_false, Bool.and_self, ↓reduceIte,
    Machine.liftRightProgram_bind, Machine.liftRightProgram_query, Machine.runFrom_bind,
    Machine.runFrom_query]
  erw [fotCorruptMachine_inr_inr, fotMachine_inr]
  rw [hdeliv, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  simp only [ProbOracleComp.sample_pure, map_pure, pure_bind]
  by_cases h1 : (1 : Fin 3) ∈ C
  · have hb : sF.receiverChoice = some (xor d sS.tau) := h10 h1 h0
    simp only [h1, ↓reduceIte, Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
      Machine.runFrom_bind, Machine.runFrom_query]
    erw [fotCorruptMachine_inr_inl, fotMachine_inl]
    simp only [h1, Fin.reduceEq, ↓reduceIte, OTState.receiverOutput, habF, Bool.false_eq_true,
      hsm, hb, ProbOracleComp.sample_pure, map_pure, Machine.closeEval_pure, hd, pure_bind,
      Machine.liftRightProgram_bind, Machine.liftRightProgram_sample, Machine.liftRightProgram_pure,
      Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, Machine.runFrom_pure,
      Machine.closeEval_bind, Machine.closeEval_sample, ProbComp.eval_uniform, PMF.pure_bind,
      PMF.pure_map, PMF.map_bind, PMF.bind_bind]
    exact helperKernel_step_deliverS2R_bind_aux C h0 h2 hs2r hh2s hr2s hab hsm hd (by
      simpa only [hd, hh2s, hr2s, hab, hsm, hb, habF, Option.getD_some] using
        helperKernel_step_deliverS2R_c01 C h0 h1 h2 hs₂ hs2r hr2s hsm)
  · simp only [h1, ↓reduceIte, Machine.liftRightProgram_bind, Machine.liftRightProgram_sample,
      Machine.liftRightProgram_pure, Machine.runFrom_bind, Machine.runFrom_sample,
      bind_map_left, Machine.runFrom_pure, Machine.closeEval_bind, Machine.closeEval_sample,
      Machine.closeEval_pure, ProbComp.eval_uniform, PMF.pure_bind, PMF.map_bind, PMF.bind_map,
      PMF.bind_bind, Function.comp_def]
    exact helperKernel_step_deliverS2R_bind_aux C h0 h2 hs2r hh2s hr2s hab hsm hd (by
      simpa only [hh2s, hr2s, hab] using
        helperKernel_step_deliverS2R_c00 C h0 h1 h2 hs₂ hs2r hh2s hr2s hab hsm)

private theorem helperKernel_step_deliverS2R {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (h2 : (2 : Fin 3) ∉ C) (κ : ℕ)
    (sS : HelperOTSimState M) (sF : OTState M) (hs₂ : SimInv C (sS, sF)) :
    (helperKernel C (sS, sF)).bind
        (fun s₁ => Machine.closeEval
          (((corruptRouter C (helperOTProtocol M κ C)).handle
            (.inr (.inr .deliverS2R))).run s₁)) =
      (Machine.closeEval
          (((execMachine (fot M).toProtocol (helperOTSim M) κ C).handle
            (.inr (.inr .deliverS2R))).run (sS, sF))).bind
        (fun (r, s₂') => (helperKernel C s₂').map (r, ·)) := by
  rw [closeEval_helperOT_bind_inr_inr, closeEval_exec_fot_net]
  refine (?_ : @Eq (PMF ((Option (OTOutput M) ⊕ HelperOTNetR M) × HelperOTState M)) _ _)
  by_cases hcond : ((0 : Fin 3) ∈ C || sS.s2rDelivered || !sS.h2sDelivered ||
      !sS.r2sDelivered || sS.aborted) = true
  · dsimp only [helperOTNetStep, helperOTSim, liftAdversary, Machine.liftRight, helperOTSimHandle,
      helperOTSimQuery, StateT.run]
    simp only [hcond, ↓reduceIte, Machine.liftRightProgram_pure,
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_bind,
      ← PMF.bind_pure_comp, Function.comp_def]
    dsimp only [helperKernel]
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hcond
    rcases hcond with (((h0 | hs2r) | nh2s) | nr2s) | hab
    · simp only [h0, Bool.true_or, ↓reduceIte, PMF.bind_bind, PMF.pure_bind,
        ← PMF.bind_pure_comp, Function.comp_def]; rfl
    · simp only [hs2r, Bool.or_true, Bool.true_or, ↓reduceIte, PMF.bind_bind, PMF.pure_bind,
        ← PMF.bind_pure_comp, Function.comp_def]; rfl
    · simp only [nh2s, Bool.not_false, Bool.or_true, Bool.true_or, ↓reduceIte, PMF.bind_bind,
        PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def]; rfl
    · simp only [nr2s, Bool.not_false, Bool.or_true, Bool.true_or, PMF.bind_bind,
        PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def]; rfl
    · simp only [hab, Bool.or_true, ↓reduceIte, PMF.bind_bind, PMF.pure_bind,
        ← PMF.bind_pure_comp, Function.comp_def]; rfl
  · rw [Bool.not_eq_true] at hcond
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hcond
    rcases hcond with ⟨⟨⟨⟨h0', hs2r⟩, hh2s⟩, hr2s⟩, hab⟩
    have h0 : (0 : Fin 3) ∉ C := by simpa using h0'
    cases hsm : sF.senderMsgs with
    | none =>
      dsimp only [helperOTNetStep, helperOTSim, liftAdversary, Machine.liftRight,
        helperOTSimHandle, helperOTSimQuery, StateT.run]
      simp only [decide_false, h0, hs2r, hh2s, hr2s, hab, Bool.not_true, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, Machine.liftRightProgram_bind,
        Machine.liftRightProgram_query, Machine.runFrom_bind, Machine.runFrom_query]
      erw [fotCorruptMachine_inr_inr]
      dsimp only [fotMachine, IdealFunctionality.toProtocol, fot, StateT.run]
      simp only [ProbOracleComp.sample_pure, map_pure, pure_bind, OTState.status, hsm,
        Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.closeEval_pure,
        PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def]
      dsimp only [helperKernel]
      simp only [h0, hs2r, hh2s, hr2s, hab, hsm, Bool.false_or, Bool.not_true, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte, PMF.bind_bind, PMF.pure_bind, ← PMF.bind_pure_comp,
        Function.comp_def]
      rfl
    | some msgs =>
      exact helperKernel_step_deliverS2R_ready C h2 κ sS sF hs₂ h0 hs2r hh2s hr2s hab hsm

private theorem helperKernel_step_corruptR2S {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (_h2 : (2 : Fin 3) ∉ C) (κ : ℕ) (d : Bool)
    (sS : HelperOTSimState M) (sF : OTState M) (hs₂ : SimInv C (sS, sF)) :
    (helperKernel C (sS, sF)).bind
        (fun s₁ => Machine.closeEval
          (((corruptRouter C (helperOTProtocol M κ C)).handle
            (.inr (.inr (.corruptR2S d)))).run s₁)) =
      (Machine.closeEval
          (((execMachine (fot M).toProtocol (helperOTSim M) κ C).handle
            (.inr (.inr (.corruptR2S d)))).run (sS, sF))).bind
        (fun (r, s₂') => (helperKernel C s₂').map (r, ·)) := by
  rw [closeEval_helperOT_bind_inr_inr, closeEval_exec_fot_net]
  refine (?_ : @Eq (PMF ((Option (OTOutput M) ⊕ HelperOTNetR M) × HelperOTState M)) _ _)
  dsimp only [helperOTNetStep, helperOTSim, liftAdversary, Machine.liftRight, helperOTSimHandle,
    helperOTSimQuery, StateT.run, helperKernel]
  by_cases hcond : ((1 : Fin 3) ∈ C && !sS.r2sDelivered) = true
  · simp only [hcond, ↓reduceIte]
    rcases Bool.and_eq_true_iff.mp hcond with ⟨h1_dec, hr2s'⟩
    have h1 : (1 : Fin 3) ∈ C := of_decide_eq_true h1_dec
    have hr2s : sS.r2sDelivered = false := by simpa using hr2s'
    have hs2r : sS.s2rDelivered = false := by
      by_contra h
      exact Bool.false_ne_true (hr2s.symm.trans (hs₂.s2r_implies_r2s
        (Bool.eq_true_of_not_eq_false h)))
    by_cases h0 : (0 : Fin 3) ∉ C
    · have hnone : sF.receiverChoice.isNone = true := by rw [hs₂.pre_r2s_choice h1 hr2s]; rfl
      simp only [h0, not_false_eq_true, ↓reduceIte, Machine.liftRightProgram_bind,
        Machine.liftRightProgram_query, Machine.liftRightProgram_pure, Machine.runFrom_bind,
        Machine.runFrom_query, Machine.runFrom_pure]
      erw [fotCorruptMachine_inr_inl]
      dsimp only [fotMachine, IdealFunctionality.toProtocol, fot, StateT.run]
      simp only [h1, Fin.reduceEq, ↓reduceIte, hnone,
        ProbOracleComp.sample_pure, map_pure, pure_bind,
        Machine.closeEval_pure, PMF.pure_map, PMF.pure_bind, PMF.bind_bind,
        PMF.map_bind, PMF.bind_map, Function.comp_def]
      dsimp only [kernelTauPMF, kernelPairPMF]
      simp only [decide_true, h0, h1, hr2s, hs2r, Bool.true_and,
        Bool.not_false, Bool.false_eq_true, ↓reduceIte, PMF.bind_bind, PMF.pure_bind,
        ← PMF.bind_pure_comp, Function.comp_def]
    · have h0in : (0 : Fin 3) ∈ C := not_not.mp h0
      simp only [h0, ↓reduceIte, Machine.liftRightProgram_pure,
        Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_bind,
        PMF.bind_bind, ← PMF.bind_pure_comp, Function.comp_def]
      dsimp only [kernelTauPMF, kernelPairPMF]
      simp only [decide_true, h0in, h1, hr2s, Bool.true_and, Bool.not_false,
        ↓reduceIte, PMF.pure_bind]
  · simp only [Bool.not_eq_true] at hcond
    dsimp only [kernelTauPMF, kernelPairPMF]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte,
      Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.closeEval_pure,
      PMF.pure_bind, PMF.bind_bind, ← PMF.bind_pure_comp, Function.comp_def]

private theorem helperKernel_step_corruptS2R {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (_h2 : (2 : Fin 3) ∉ C) (κ : ℕ) (c : OTMessages M)
    (sS : HelperOTSimState M) (sF : OTState M) (hs₂ : SimInv C (sS, sF)) :
    (helperKernel C (sS, sF)).bind
        (fun s₁ => Machine.closeEval
          (((corruptRouter C (helperOTProtocol M κ C)).handle
            (.inr (.inr (.corruptS2R c)))).run s₁)) =
      (Machine.closeEval
          (((execMachine (fot M).toProtocol (helperOTSim M) κ C).handle
            (.inr (.inr (.corruptS2R c)))).run (sS, sF))).bind
        (fun (r, s₂') => (helperKernel C s₂').map (r, ·)) := by
  rw [closeEval_helperOT_bind_inr_inr, closeEval_exec_fot_net]
  refine (?_ : @Eq (PMF ((Option (OTOutput M) ⊕ HelperOTNetR M) × HelperOTState M)) _ _)
  dsimp only [helperOTNetStep, helperOTSim, liftAdversary, Machine.liftRight, helperOTSimHandle,
    helperOTSimQuery, StateT.run]
  by_cases hcond : ((0 : Fin 3) ∈ C && !sS.s2rDelivered && sS.r2sDelivered && !sS.aborted) = true
  · simp only [hcond, ↓reduceIte]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨h0, hs2r⟩, hr2s⟩, hab⟩
    rcases hs₂.r2s_spec hr2s with ⟨d, hd, -, h11⟩
    dsimp only at hd h11
    by_cases h1 : (1 : Fin 3) ∉ C
    · have hrec : sF.receiverChoice.isSome = true := h11 h1
      have hnone : sF.senderMsgs.isNone = true := by rw [hs₂.pre_s2r_msgs h0 hs2r]; rfl
      have habF : sF.aborted = false := hs₂.aborted_eq.symm.trans hab
      have hdeliv : ((some ⟨c.m₀ - sS.pair.select d, c.m₁ - sS.pair.select (!d)⟩ :
          Option (OTMessages M)).isSome && sF.receiverChoice.isSome && !sF.aborted) = true := by
        simp [hrec, habF]
      simp only [h1, not_false_eq_true, hd, ↓reduceIte, Machine.liftRightProgram_bind,
        Machine.liftRightProgram_query, Machine.liftRightProgram_pure, Machine.runFrom_bind,
        Machine.runFrom_query, Machine.runFrom_pure]
      erw [fotCorruptMachine_inr_inl, fotMachine_inl]
      simp only [h0, ↓reduceIte, hnone, ProbOracleComp.sample_pure, map_pure,
        pure_bind]
      erw [fotCorruptMachine_inr_inr, fotMachine_inr]
      rw [hdeliv, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      simp only [ProbOracleComp.sample_pure, map_pure, pure_bind,
        Machine.closeEval_pure]
      dsimp only [helperKernel, kernelTauPMF, kernelPairPMF]
      simp only [decide_true, h0, h1, hd, hs2r, hr2s, hab, ↓reduceIte, Bool.not_false,
        Bool.and_self, PMF.pure_bind, PMF.bind_bind,
        ← PMF.bind_pure_comp, Function.comp_def]
    · have h1in : (1 : Fin 3) ∈ C := not_not.mp h1
      simp only [h1, ↓reduceIte, Machine.liftRightProgram_pure,
        Machine.runFrom_pure, Machine.closeEval_pure]
      dsimp only [helperKernel, kernelTauPMF, kernelPairPMF]
      simp only [decide_true, h0, h1in, hs2r, hr2s, hab, ↓reduceIte, Bool.not_false,
        Bool.and_self, PMF.pure_bind,
        ← PMF.bind_pure_comp, Function.comp_def]
  · simp only [Bool.not_eq_true] at hcond
    simp only [hcond, Bool.false_eq_true, ↓reduceIte,
      Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.closeEval_pure]
    dsimp only [helperKernel]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, PMF.bind_bind, PMF.pure_bind,
      ← PMF.bind_pure_comp, Function.comp_def]
    rfl

private theorem helperKernel_step_abort {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (_h2 : (2 : Fin 3) ∉ C) (κ : ℕ)
    (sS : HelperOTSimState M) (sF : OTState M) (hs₂ : SimInv C (sS, sF)) :
    (helperKernel C (sS, sF)).bind
        (fun s₁ => Machine.closeEval
          (((corruptRouter C (helperOTProtocol M κ C)).handle
            (.inr (.inr .abort))).run s₁)) =
      (Machine.closeEval
          (((execMachine (fot M).toProtocol (helperOTSim M) κ C).handle
            (.inr (.inr .abort))).run (sS, sF))).bind
        (fun (r, s₂') => (helperKernel C s₂').map (r, ·)) := by
  rw [closeEval_helperOT_bind_inr_inr, closeEval_exec_fot_net]
  refine (?_ : @Eq (PMF ((Option (OTOutput M) ⊕ HelperOTNetR M) × HelperOTState M)) _ _)
  dsimp only [helperOTNetStep, helperOTSim, liftAdversary, Machine.liftRight, helperOTSimHandle,
    helperOTSimQuery, StateT.run]
  by_cases hs2r : sS.s2rDelivered = true
  · simp only [hs2r, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.closeEval_pure]
    dsimp only [helperKernel]
    simp only [hs2r, Bool.not_true, Bool.false_eq_true, ↓reduceIte, PMF.bind_bind, PMF.pure_bind,
      ← PMF.bind_pure_comp, Function.comp_def]
    rfl
  · have hs2r' : sS.s2rDelivered = false := Bool.eq_false_iff.mpr hs2r
    have hdel : sF.delivered = false := by
      by_cases hboth : (0 : Fin 3) ∈ C ∧ (1 : Fin 3) ∈ C
      · exact (hs₂.corrupt_both_idle hboth.left hboth.right).right.right
      · have hd := hs₂.delivered_eq
        simp only [hboth, ↓reduceIte] at hd
        exact hd.symm.trans hs2r'
    simp only [hs2r', Bool.not_false, ↓reduceIte, Machine.liftRightProgram_bind,
      Machine.liftRightProgram_query, Machine.liftRightProgram_pure, Machine.runFrom_bind,
      Machine.runFrom_query, Machine.runFrom_pure]
    erw [fotCorruptMachine_inr_inr]
    dsimp only [fotMachine, IdealFunctionality.toProtocol, fot, StateT.run]
    simp only [hdel, Bool.not_false, ↓reduceIte, ProbOracleComp.sample_pure, map_pure, pure_bind,
      Machine.closeEval_pure]
    dsimp only [helperKernel, kernelTauPMF, kernelPairPMF]
    simp only [hs2r', Bool.not_false, Bool.false_eq_true, ↓reduceIte, PMF.bind_bind, PMF.pure_bind,
      ← PMF.bind_pure_comp, Function.comp_def]

private theorem helperKernel_step_eq {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (h2 : (2 : Fin 3) ∉ C) (κ : ℕ)
    (q : (Fin 3 × OTInput M) ⊕ RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
    (s₂ : (execMachine (fot M).toProtocol (helperOTSim M) κ C).State)
    (hs₂ : SimInv C s₂) :
    (helperKernel C s₂).bind (fun s₁ =>
        Machine.closeEval (((corruptRouter C (helperOTProtocol M κ C)).handle q).run s₁)) =
      (Machine.closeEval
          (((execMachine (fot M).toProtocol (helperOTSim M) κ C).handle q).run s₂)).bind
        (fun (r, s₂') => (helperKernel C s₂').map (r, ·)) := by
  change HelperOTSimState M × OTState M at s₂
  rcases s₂ with ⟨sS, sF⟩
  rcases q with ⟨i, x⟩ | nq
  · exact helperKernel_step_party C h2 κ i x sS sF hs₂
  · rcases nq with ⟨i, x⟩ | hq
    · erw [closeEval_helperOT_bind_inr_inl, closeEval_exec_fot_net]
      dsimp only [helperOTSim, helperOTSimHandle, StateT.run]
      by_cases hi : i ∈ C
      · dsimp only [helperOTPartyStep]
        fin_cases i
        · have h0 : (0 : Fin 3) ∈ C := by simpa using hi
          simp only [h0, Fin.zero_eta, ↓reduceIte, Machine.liftRightProgram_pure,
            Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_bind,
            ← PMF.bind_pure_comp, Function.comp_def]
          rfl
        · have h1 : (1 : Fin 3) ∈ C := by simpa using hi
          simp only [h1, Fin.mk_one, Fin.reduceEq, ↓reduceIte,
            Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.closeEval_pure,
            PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def]
          rfl
        · exact absurd (by simpa using hi) h2
      · simp only [hi, ↓reduceIte, Machine.liftRightProgram_pure,
          Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_bind,
          ← PMF.bind_pure_comp, Function.comp_def]
        rfl
    · cases hq with
    | deliverH2S => exact helperKernel_step_deliverH2S C h2 κ sS sF hs₂
    | deliverH2R => exact helperKernel_step_deliverH2R C h2 κ sS sF hs₂
    | deliverR2S => exact helperKernel_step_deliverR2S C h2 κ sS sF hs₂
    | deliverS2R => exact helperKernel_step_deliverS2R C h2 κ sS sF hs₂
    | corruptH2S _ | corruptH2R _ =>
      erw [closeEval_helperOT_bind_inr_inr, closeEval_exec_fot_net]
      dsimp only [helperOTNetStep, helperOTSim, helperOTSimHandle, StateT.run]
      simp only [decide_eq_false h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.closeEval_pure,
        PMF.pure_map, PMF.pure_bind]
      rfl
    | corruptR2S d => exact helperKernel_step_corruptR2S C h2 κ d sS sF hs₂
    | corruptS2R c => exact helperKernel_step_corruptS2R C h2 κ c sS sF hs₂
    | abort => exact helperKernel_step_abort C h2 κ sS sF hs₂

/-! ### Positive realization theorems (`(2 : Fin 3) ∉ C`) -/

/-- Exact distributional equality between the real execution (`helperOTProtocol M` against the dummy
adversary) and the ideal execution (`HelperOT.fot M` against `helperOTSim M`) for any static
corruption set `C` not containing helper `2` and any environment `Z`. -/
theorem eval_exec_helperOT_dummy_eq (M : Type) [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (h2 : (2 : Fin 3) ∉ C)
    (Z : Environment 3 (OTInput M) (OTOutput M)
      (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M)))
    (κ : ℕ) (z : List Bool) :
    (exec (helperOTProtocol M) (dummyAdversary 3 _ _) C Z κ z).eval =
      (exec (fot M).toProtocol (helperOTSim M) C Z κ z).eval := by
  rw [exec_dummyAdversary, exec]
  exact eval_run_eq_of_kernel
    (corruptRouter C (helperOTProtocol M κ C))
    (execMachine (fot M).toProtocol (helperOTSim M) κ C)
    (helperKernel C) (SimInv C)
    (simInv_init C κ)
    (helperKernel_init_eq C h2 κ)
    (simInv_step C h2 κ)
    (helperKernel_step_eq C h2 κ)
    (Z κ z)

/-- **Dummy-adversary UC realization under honest helper (`(2 : Fin 3) ∉ C`):**
`helperOTSim M` has constant call budget `4` and achieves distinguishing advantage `0` against
every environment and every corruption set `C ⊆ {0, 1}`. -/
theorem realizesDummy_helperOT_of_helperHonest (M : Type) [AddCommGroup M] [Fintype M] :
    (helperOTSim M).PolyBounded 4 ∧
      ∀ (C : Finset (Fin 3)), (2 : Fin 3) ∉ C →
        ∀ (Z : Environment 3 (OTInput M) (OTOutput M)
          (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
          (RoutedNetR (OTOutput M) (HelperOTNetR M))),
          ∀ (κ : ℕ) (z : List Bool),
            advantage (helperOTProtocol M) (fot M).toProtocol (dummyAdversary 3 _ _)
              (helperOTSim M) C Z κ z = 0 := by
  refine ⟨helperOTSim_polyBounded M, fun C h2 Z κ z => ?_⟩
  rw [advantage, eval_exec_helperOT_dummy_eq M C h2 Z κ z]
  exact Game.advantage_self _

/-- **Universal UC realization against arbitrary call-bounded adversaries (`(2 : Fin 3) ∉ C`):**
for every call-bounded adversary `A` with budget `pA`, the black-box simulator
`compSim (helperOTSim M) A` satisfies `SimPolyBound (Polynomial.X * 5 + 4) pA pS` and achieves
exact zero distinguishing advantage (`advantage = 0`) against every static corruption set `C` with
`(2 : Fin 3) ∉ C` (`∅`, `{0}`, `{1}`, `{0, 1}`) and every environment `Z`. -/
theorem realizes_helperOT_of_helperHonest (M : Type) [AddCommGroup M] [Fintype M]
    (AdvQ AdvR : Type)
    (A : ExecAdversary 3 (OTInput M) (OTOutput M) (HelperOTNetQ M) (HelperOTNetR M) AdvQ AdvR)
    (pA : Polynomial ℕ) (hA : A.PolyBounded pA) :
    ∃ (S : ExecAdversary 3 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply AdvQ AdvR)
      (pS : Polynomial ℕ), S.PolyBounded pS ∧ SimPolyBound (Polynomial.X * 5 + 4) pA pS ∧
      ∀ (C : Finset (Fin 3)), (2 : Fin 3) ∉ C →
        ∀ (Z : Environment 3 (OTInput M) (OTOutput M) AdvQ AdvR) (pZ : Polynomial ℕ),
          Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool),
            advantage (helperOTProtocol M) (fot M).toProtocol A S C Z κ z = 0 := by
  refine ⟨compSim (helperOTSim M) A, pA * 5 + 4, ?_, ?_, fun C h2 Z _ _ κ z => ?_⟩
  · have h5 : (4 : Polynomial ℕ) + 1 = 5 := by exact_mod_cast (rfl : 4 + 1 = 5)
    have hpb := compSim_polyBounded (helperOTSim_polyBounded M) hA
    rw [h5] at hpb
    exact hpb
  · have h5 : (4 : Polynomial ℕ) + 1 = 5 := by exact_mod_cast (rfl : 4 + 1 = 5)
    have h := simPolyBound_compSim (4 : Polynomial ℕ) pA
    rw [compSimPoly, h5] at h
    exact h
  · rw [advantage_compSim, advantage,
      eval_exec_helperOT_dummy_eq M C h2 (absorbAdversary C A Z) κ z]
    exact Game.advantage_self _

/-! ### Corrupted-helper boundary impossibility (`C = {2}`) -/

/-- Distinguishing environment for corrupted helper `C = {2}`: sender `0` sends `(0, 0)`,
receiver `1` chooses `b : Bool`, helper `2` injects `τ* = false`, and `deliverR2S` exposes
`d = xor b false = b` on the public `1 → 0` channel. -/
@[expose] noncomputable def corruptHelperEnv (M : Type) [AddCommGroup M] (b : Bool) :
    Environment 3 (OTInput M) (OTOutput M)
      (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M)) := fun _ _ => do
  let _ ← ProbOracleComp.query (.inl (0, .send ⟨0, 0⟩))
  let _ ← ProbOracleComp.query (.inl (1, .choose b))
  let _ ← ProbOracleComp.query (.inr (.inr (.corruptH2S ⟨0, 0⟩)))
  let _ ← ProbOracleComp.query (.inr (.inr (.corruptH2R ⟨false, 0⟩)))
  let r : RoutedNetR (OTOutput M) (HelperOTNetR M) ←
    ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverR2S))
  match r with
  | Sum.inr (.bitMsg (some d)) => return d
  | _ => return false

/-- `corruptHelperEnv M b` makes 5 queries total. -/
theorem corruptHelperEnv_polyBounded (M : Type) [AddCommGroup M] (b : Bool) :
    (corruptHelperEnv M b).PolyBounded 5 := fun _ _ => by
  rw [Polynomial.eval_ofNat]
  dsimp only [corruptHelperEnv, ProbOracleComp.query]
  refine isQB_bind (n := 4) (isQB_query _) (fun _ => ?_) (by decide)
  refine isQB_bind (n := 3) (isQB_query _) (fun _ => ?_) (by decide)
  refine isQB_bind (n := 2) (isQB_query _) (fun _ => ?_) (by decide)
  refine isQB_bind (n := 1) (isQB_query _) (fun _ => ?_) (by decide)
  refine isQB_bind (n := 0) (isQB_query _) (fun r => ?_) (by decide)
  cases r with
  | inl _ => exact OracleComp.IsCostBounded.pure _ 0
  | inr r =>
    cases r with
    | bitMsg o => cases o <;> exact OracleComp.IsCostBounded.pure _ 0
    | ack | helperPair _ | helperToken _ | pairMsg _ =>
      exact OracleComp.IsCostBounded.pure _ 0

private theorem eval_exec_real_corruptHelperEnv (M : Type) [AddCommGroup M] [Fintype M]
    (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec (helperOTProtocol M) (dummyAdversary 3 _ _) {2}
      (corruptHelperEnv M b) κ z).eval = PMF.pure b := by
  rw [exec_dummyAdversary]
  simp only [Machine.run, Machine.link, corruptHelperEnv, Machine.runFrom_bind,
    Machine.runFrom_query, Machine.closeProgram_bind,
    Machine.closeProgram_sample, Machine.closeProgram_map,
    ProbComp.eval_bind, ProbComp.eval_map]
  dsimp only [corruptRouter, routeNet, helperOTProtocol]
  simp only [Finset.mem_singleton, Fin.reduceEq, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind,
    StateT.run_map]
  dsimp only [helperOTNetStep, HelperOTState.effectiveToken, StateT.run]
  simp only [Finset.mem_singleton, Fin.reduceEq, Option.isNone_none,
    decide_true, decide_false, ↓reduceIte, Bool.true_and, Bool.false_or, Bool.not_false,
    Bool.not_true, Bool.false_eq_true, Bool.xor_false, map_pure,
    Machine.runFrom_pure, Machine.closeProgram_pure,
    ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map]

private structure FOTChoiceEquiv {M : Type} (s₁ s₂ : OTState M) : Prop where
  senderMsgs_eq : s₁.senderMsgs = s₂.senderMsgs
  receiverReady_eq : s₁.receiverChoice.isSome = s₂.receiverChoice.isSome
  delivered_eq : s₁.delivered = s₂.delivered
  aborted_eq : s₁.aborted = s₂.aborted

private abbrev execFOTSimMachine (M : Type)
    (S : ExecAdversary 3 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply
      (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M)))
    (C : Finset (Fin 3)) (κ : ℕ) :
    Machine OracleSpec.empty (execSpec 3 (OTInput M) (OTOutput M)
      (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M))) where
  State := (S κ C).State × OTState M
  init := (execMachine (fot M).toProtocol S κ C).init
  handle := (execMachine (fot M).toProtocol S κ C).handle

private noncomputable def corruptHelperTail (M : Type) [AddCommGroup M] :
    ProbOracleComp (execSpec 3 (OTInput M) (OTOutput M)
      (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M))) Bool := do
  let _ ← ProbOracleComp.query (.inr (.inr (.corruptH2S (M := M) ⟨0, 0⟩)))
  let _ ← ProbOracleComp.query (.inr (.inr (.corruptH2R (M := M) ⟨false, 0⟩)))
  let r : RoutedNetR (OTOutput M) (HelperOTNetR M) ←
    ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverR2S))
  match r with
  | Sum.inr (.bitMsg (some d)) => return d
  | _ => return false

private theorem eval_exec_ideal_corruptHelperEnv_prefix (M : Type) [AddCommGroup M]
    (S : ExecAdversary 3 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply
      (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M)))
    (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec (fot M).toProtocol S {2} (corruptHelperEnv M b) κ z).eval =
      (ProbComp.eval (S κ {2}).init).bind fun sS =>
        (Machine.closeEval ((execFOTSimMachine M S {2} κ).runFrom (corruptHelperTail M)
          (sS, { senderMsgs := some ⟨0, 0⟩, receiverChoice := some b }))).map Prod.fst := by
  have hprog : corruptHelperEnv M b = fun _ _ => (do
      let _ ← ProbOracleComp.query (.inl (0, .send ⟨0, 0⟩))
      let _ ← ProbOracleComp.query (.inl (1, .choose b))
      corruptHelperTail M) := rfl
  have hstep0 (sS : (S κ {2}).State) :
      ProbComp.eval (Machine.closeProgram
          (((execMachine (fot M).toProtocol S κ {2}).handle
            (.inl (0, .send ⟨0, 0⟩))).run (sS, ({} : OTState M)))) =
        PMF.pure (none, (sS, { senderMsgs := some ⟨0, 0⟩ })) := by
    dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight,
      corruptRouter, IdealFunctionality.toProtocol, fot, StateT.run, StateT.lift,
      MonadLift.monadLift]
    simp only [bind_pure_comp, Machine.runFrom_map, Machine.runFrom_query,
      Finset.mem_singleton, Fin.reduceEq, ↓reduceIte]
    rfl
  have hstep1 (sS : (S κ {2}).State) :
      ProbComp.eval (Machine.closeProgram
          (((execMachine (fot M).toProtocol S κ {2}).handle
            (.inl (1, .choose b))).run (sS, { senderMsgs := some ⟨0, 0⟩ }))) =
        PMF.pure (none, (sS, { senderMsgs := some ⟨0, 0⟩, receiverChoice := some b })) := by
    dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight,
      corruptRouter, IdealFunctionality.toProtocol, fot, StateT.run, StateT.lift,
      MonadLift.monadLift]
    simp only [bind_pure_comp, Machine.runFrom_map, Machine.runFrom_query,
      Finset.mem_singleton, Fin.reduceEq, ↓reduceIte]
    rfl
  dsimp only [exec, Machine.run, Machine.link]
  rw [hprog]
  simp only [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeProgram_bind,
    Machine.closeProgram_sample, ProbComp.eval_bind, Machine.closeProgram_map, ProbComp.eval_map]
  have hinit : ProbComp.eval (execMachine (fot M).toProtocol S κ {2}).init =
      (ProbComp.eval (S κ {2}).init).map fun sS => (sS, ({} : OTState M)) := by
    dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight,
      corruptRouter, IdealFunctionality.toProtocol, fot]
    simp
  have hinit_bind : ∀ {β : Type} (f : (S κ {2}).State × OTState M → PMF β),
      (ProbComp.eval (execMachine (fot M).toProtocol S κ {2}).init).bind f =
        (ProbComp.eval (S κ {2}).init).bind fun sS => f (sS, ({} : OTState M)) := fun f =>
    (congrArg (fun (p : PMF ((S κ {2}).State × OTState M)) => p.bind f) hinit).trans
      (PMF.bind_map _ _ _)
  erw [hinit_bind]
  refine congrArg (PMF.bind (ProbComp.eval (S κ {2}).init)) (funext fun sS => ?_)
  refine Eq.trans (congrArg (PMF.map Prod.fst) (congrArg
    (fun (p : PMF (Option (OTOutput M) × (S κ {2}).State × OTState M)) => p.bind _)
    (hstep0 sS))) ?_
  erw [PMF.pure_bind]
  refine Eq.trans (congrArg (PMF.map Prod.fst) (congrArg
    (fun (p : PMF (Option (OTOutput M) × (S κ {2}).State × OTState M)) => p.bind _)
    (hstep1 sS))) ?_
  erw [PMF.pure_bind]
  rfl

private theorem fotCorrupt_inr_choice_step (M : Type) (κ : ℕ) {β : Type}
    (q : RoutedNetQ 3 (OTInput M) OTBackdoor) (f₁ f₂ : OTState M)
    (k₁ k₂ : RoutedNetR (OTOutput M) OTBackdoorReply × OTState M →
      ProbOracleComp OracleSpec.empty β)
    (hf : FOTChoiceEquiv f₁ f₂)
    (hk : ∀ r f₁' f₂', FOTChoiceEquiv f₁' f₂' → k₁ (r, f₁') = k₂ (r, f₂')) :
    ((((fotCorruptMachine M {2} κ).handle (.inr q)).run f₁) >>= k₁) =
      ((((fotCorruptMachine M {2} κ).handle (.inr q)).run f₂) >>= k₂) := by
  rcases q with ⟨j, _⟩ | bq
  · rw [fotCorruptMachine_inr_inl, fotCorruptMachine_inr_inl]
    fin_cases j
    · simp only [Fin.zero_eta, Finset.mem_singleton, Fin.reduceEq, ↓reduceIte, pure_bind]
      exact hk (.inl none) f₁ f₂ hf
    · simp only [Fin.mk_one, Finset.mem_singleton, Fin.reduceEq, ↓reduceIte, pure_bind]
      exact hk (.inl none) f₁ f₂ hf
    · dsimp only [fotMachine, IdealFunctionality.toProtocol, fot, StateT.run]
      simp only [Finset.mem_singleton, Functor.map]
      exact hk (.inl none) f₁ f₂ hf
  · rw [fotCorruptMachine_inr_inr, fotCorruptMachine_inr_inr]
    dsimp only [fotMachine, IdealFunctionality.toProtocol, fot, StateT.run]
    cases bq with
    | query =>
      simp only [Functor.map, ProbOracleComp.sample_pure, OTState.status,
        hf.senderMsgs_eq, hf.receiverReady_eq, hf.delivered_eq, hf.aborted_eq]
      exact hk _ f₁ f₂ hf
    | deliver =>
      have hcond : (f₁.senderMsgs.isSome && f₁.receiverChoice.isSome && !f₁.aborted) =
          (f₂.senderMsgs.isSome && f₂.receiverChoice.isSome && !f₂.aborted) := by
        simp [hf.senderMsgs_eq, hf.receiverReady_eq, hf.aborted_eq]
      simp only [Functor.map, hcond]
      split_ifs
      · exact hk (.inr .ack) _ _ ⟨hf.senderMsgs_eq, hf.receiverReady_eq, rfl, hf.aborted_eq⟩
      · exact hk (.inr .ack) f₁ f₂ hf
    | abort =>
      simp only [Functor.map, hf.delivered_eq]
      split_ifs
      · exact hk (.inr .ack) _ _ ⟨hf.senderMsgs_eq, hf.receiverReady_eq, rfl, rfl⟩
      · exact hk (.inr .ack) f₁ f₂ hf

private theorem fotCorrupt_runFrom_choice (M : Type) (κ : ℕ) {γ β : Type}
    (prog : ProbOracleComp (netSpec (RoutedNetQ 3 (OTInput M) OTBackdoor)
      (RoutedNetR (OTOutput M) OTBackdoorReply)) γ)
    (f₁ f₂ : OTState M) (k₁ k₂ : γ × OTState M → ProbOracleComp OracleSpec.empty β)
    (hf : FOTChoiceEquiv f₁ f₂)
    (hk : ∀ r f₁' f₂', FOTChoiceEquiv f₁' f₂' → k₁ (r, f₁') = k₂ (r, f₂')) :
    ((fotCorruptMachine M {2} κ).runFrom
      (Machine.liftRightProgram (partySpec 3 (OTInput M) (OTOutput M)) prog) f₁ >>= k₁) =
      ((fotCorruptMachine M {2} κ).runFrom
        (Machine.liftRightProgram (partySpec 3 (OTInput M) (OTOutput M)) prog) f₂ >>= k₂) := by
  induction prog using OracleComp.induction generalizing f₁ f₂ with
  | pure a =>
    simp only [Machine.liftRightProgram_pure, Machine.runFrom_pure, pure_bind]
    exact hk a f₁ f₂ hf
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, Machine.liftRightProgram_bind,
      Machine.runFrom_bind]
    rcases q with k | q
    · have hs : (OracleComp.query (Sum.inl k) : ProbOracleComp
          (netSpec (RoutedNetQ 3 (OTInput M) OTBackdoor)
            (RoutedNetR (OTOutput M) OTBackdoorReply)) _) =
          ProbOracleComp.sample (ProbComp.unifFin k) := rfl
      simp only [hs, Machine.liftRightProgram_sample, Machine.runFrom_sample,
        bind_map_left, bind_assoc]
      congr 1
      funext a
      exact ih a f₁ f₂ hf
    · have hq_eq : (OracleComp.query (Sum.inr q) : ProbOracleComp
          (netSpec (RoutedNetQ 3 (OTInput M) OTBackdoor)
            (RoutedNetR (OTOutput M) OTBackdoorReply)) _) =
          ProbOracleComp.query q := rfl
      simp only [hq_eq, Machine.liftRightProgram_query, Machine.runFrom_query, bind_assoc]
      exact fotCorrupt_inr_choice_step M κ q f₁ f₂ _ _ hf fun r f₁' f₂' hf' =>
        ih r f₁' f₂' hf'

private theorem execFOTSim_runFrom_net_choice (M : Type)
    (S : ExecAdversary 3 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply
      (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M)))
    (κ : ℕ) {α β : Type}
    (prog : ProbOracleComp (execSpec 3 (OTInput M) (OTOutput M)
      (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M))) α)
    (hsat : OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) (Sum.elim (fun _ => False) (fun _ => True))) prog)
    (sS : (S κ {2}).State) (f₁ f₂ : OTState M)
    (k₁ k₂ : α × (S κ {2}).State × OTState M → ProbOracleComp OracleSpec.empty β)
    (hf : FOTChoiceEquiv f₁ f₂)
    (hk : ∀ a sS' f₁' f₂', FOTChoiceEquiv f₁' f₂' → k₁ (a, sS', f₁') = k₂ (a, sS', f₂')) :
    ((execFOTSimMachine M S {2} κ).runFrom prog (sS, f₁) >>= k₁) =
      ((execFOTSimMachine M S {2} κ).runFrom prog (sS, f₂) >>= k₂) := by
  induction prog using OracleComp.induction generalizing sS f₁ f₂ with
  | pure a =>
    simp only [Machine.runFrom_pure, pure_bind]
    exact hk a sS f₁ f₂ hf
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, Machine.runFrom_bind]
    have hsat_lift : OracleComp.QueriesSatisfy
        (Sum.elim (fun _ => True) (Sum.elim (fun _ => False) (fun _ => True)))
        (PFunctor.FreeM.liftBind q cont : ProbOracleComp (execSpec 3 (OTInput M) (OTOutput M)
          (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
          (RoutedNetR (OTOutput M) (HelperOTNetR M))) α) := hsat
    rw [OracleComp.QueriesSatisfy.liftBind_iff] at hsat_lift
    rcases hsat_lift with ⟨hq, hcont⟩
    rcases q with k | (⟨_, _⟩ | nq)
    · have hs : (OracleComp.query (Sum.inl k) : ProbOracleComp
          (execSpec 3 (OTInput M) (OTOutput M)
            (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
            (RoutedNetR (OTOutput M) (HelperOTNetR M))) _) =
          ProbOracleComp.sample (ProbComp.unifFin k) := rfl
      simp only [hs, Machine.runFrom_sample, bind_map_left, bind_assoc]
      congr 1
      funext a
      exact ih a (hcont a) sS f₁ f₂ hf
    · cases hq
    · have hnq_eq : (OracleComp.query (Sum.inr (Sum.inr nq)) : ProbOracleComp
          (execSpec 3 (OTInput M) (OTOutput M)
            (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
            (RoutedNetR (OTOutput M) (HelperOTNetR M))) _) =
          ProbOracleComp.query (Sum.inr nq) := rfl
      have hstep_net : ∀ (sS' : (S κ {2}).State) (f : OTState M),
          ((execFOTSimMachine M S {2} κ).handle (.inr nq)).run (sS', f) =
            (fun ((r, sS''), f') => (r, (sS'', f'))) <$>
              ((fotCorruptMachine M {2} κ).runFrom
                (Machine.liftRightProgram (partySpec 3 (OTInput M) (OTOutput M))
                  (((S κ {2}).handle nq).run sS')) f) := fun _ _ => rfl
      simp only [hnq_eq, Machine.runFrom_query, hstep_net, bind_map_left, bind_assoc]
      refine fotCorrupt_runFrom_choice M κ (((S κ {2}).handle nq).run sS) f₁ f₂ _ _ hf ?_
      rintro ⟨r, sS'⟩ f₁' f₂' hf'
      exact ih r (hcont r) sS' f₁' f₂' hf'

private theorem eval_exec_ideal_corruptHelperEnv_eq (M : Type) [AddCommGroup M]
    (S : ExecAdversary 3 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply
      (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M)))
    (κ : ℕ) (z : List Bool) :
    (exec (fot M).toProtocol S {2} (corruptHelperEnv M false) κ z).eval =
      (exec (fot M).toProtocol S {2} (corruptHelperEnv M true) κ z).eval := by
  have htail_net : OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) (Sum.elim (fun _ => False) (fun _ => True)))
      (corruptHelperTail M) := by
    dsimp only [corruptHelperTail, ProbOracleComp.query]
    refine OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query trivial) fun _ => ?_
    refine OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query trivial) fun _ => ?_
    refine OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query trivial) fun r => ?_
    cases r with
    | inl _ => exact OracleComp.QueriesSatisfy.pure _
    | inr r =>
      cases r with
      | bitMsg o => cases o <;> exact OracleComp.QueriesSatisfy.pure _
      | ack | helperPair _ | helperToken _ | pairMsg _ =>
        exact OracleComp.QueriesSatisfy.pure _
  rw [eval_exec_ideal_corruptHelperEnv_prefix M S false κ z,
    eval_exec_ideal_corruptHelperEnv_prefix M S true κ z]
  congr 1
  funext sS
  have heq := congrArg Machine.closeEval
    (execFOTSim_runFrom_net_choice M S κ (corruptHelperTail M) htail_net sS
      { senderMsgs := some ⟨0, 0⟩, receiverChoice := some false }
      { senderMsgs := some ⟨0, 0⟩, receiverChoice := some true }
      (fun x => pure x.fst) (fun x => pure x.fst)
      ⟨rfl, rfl, rfl, rfl⟩ fun _ _ _ _ _ => rfl)
  simpa only [Machine.closeEval_bind, Machine.closeEval_pure, ← PMF.bind_pure_comp,
    Function.comp_def] using heq

/-- **Corrupted-helper impossibility (`C = {2}`):** against `C = {2}`, no simulator achieves
distinguishing advantage `< 1 / 2` on `corruptHelperEnv`, because `HelperOT.fot M` hides `σ`
while `helperOTProtocol M` leaks `d = xor σ τ*` over `1 → 0`. -/
theorem helperOT_not_realizes_corruptHelper (M : Type) [AddCommGroup M] [Fintype M]
    (S : ExecAdversary 3 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply
      (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M)))
    (κ : ℕ) (z : List Bool) :
    (1 : ℝ≥0) ≤
      advantage (helperOTProtocol M) (fot M).toProtocol (dummyAdversary 3 _ _) S {2}
        (corruptHelperEnv M false) κ z +
      advantage (helperOTProtocol M) (fot M).toProtocol (dummyAdversary 3 _ _) S {2}
        (corruptHelperEnv M true) κ z := by
  have hf := eval_exec_real_corruptHelperEnv M false κ z
  have ht := eval_exec_real_corruptHelperEnv M true κ z
  have hid := eval_exec_ideal_corruptHelperEnv_eq M S κ z
  have h1 : advantage (helperOTProtocol M) (fot M).toProtocol (dummyAdversary 3 _ _) S {2}
      (corruptHelperEnv M false) κ z +
      advantage (helperOTProtocol M) (fot M).toProtocol (dummyAdversary 3 _ _) S {2}
      (corruptHelperEnv M true) κ z =
      Game.advantage (PMF.pure false)
        ((exec (fot M).toProtocol S {2} (corruptHelperEnv M false) κ z).eval) +
      Game.advantage ((exec (fot M).toProtocol S {2} (corruptHelperEnv M false) κ z).eval)
        (PMF.pure true) := by
    simp only [advantage, hf, ht, hid]
    rw [Game.advantage_comm (PMF.pure true)]
  rw [h1]
  have htri : Game.advantage (PMF.pure false) (PMF.pure true) ≤
      Game.advantage (PMF.pure false)
        ((exec (fot M).toProtocol S {2} (corruptHelperEnv M false) κ z).eval) +
      Game.advantage ((exec (fot M).toProtocol S {2} (corruptHelperEnv M false) κ z).eval)
        (PMF.pure true) := Game.advantage_triangle _ _ _
  have h01 : Game.advantage (PMF.pure false) (PMF.pure true) = 1 := by
    rw [Game.advantage_comm, Game.advantage_pure_false]
    simp [Game.succProbability, PMF.pure_apply]
  exact h01 ▸ htri

/-- `helperOTProtocol M` does **not** UC-realize `HelperOT.fot M` across arbitrary corruptions
`C : Finset (Fin 3)` (specifically failing at `C = {2}`). -/
theorem not_realizes_helperOT (M : Type) [AddCommGroup M] [Fintype M] :
    ¬ Realizes (helperOTProtocol M) (fot M) := by
  intro hreal
  obtain ⟨S, pS, _, hadv⟩ := hreal _ _ (dummyAdversary 3 _ _) 1 (dummyAdversary_polyBounded 3 _ _)
  obtain ⟨ν, hν, hbound⟩ := hadv 5
  have hlt : ∀ᶠ κ : ℕ in Filter.atTop, (κ : ℝ≥0) ^ 0 * ν κ < (1 / 2 : ℝ≥0) :=
    (hν 0).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0) < 1 / 2))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hlt
  have h0 := hbound {2} (corruptHelperEnv M false) (corruptHelperEnv_polyBounded M false) N []
  have h1 := hbound {2} (corruptHelperEnv M true) (corruptHelperEnv_polyBounded M true) N []
  have hsum := helperOT_not_realizes_corruptHelper M S N []
  have hN' : ν N < (1 / 2 : ℝ≥0) := by simpa using hN N (le_refl N)
  have hlt1 : ν N + ν N < 1 := by
    have h2 : (1 / 2 : ℝ≥0) + (1 / 2 : ℝ≥0) = 1 := by norm_num
    exact h2 ▸ add_lt_add hN' hN'
  exact lt_irrefl (1 : ℝ≥0) (lt_of_le_of_lt (le_trans hsum (add_le_add h0 h1)) hlt1)

end Cslib.Crypto.Protocols.UC.HelperOT
