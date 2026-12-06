/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.ObliviousTransfer
public import Mathlib.Algebra.Group.Defs
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.PMFSwap

/-!
# Three-Party Helper-Assisted UC 1-out-of-2 Oblivious Transfer

This module formalizes a three-party helper-assisted 1-out-of-2 oblivious transfer protocol
`helperOTProtocol M` over an arbitrary finite additive commutative group `M` and proves that it
UC-realizes the three-party ideal oblivious transfer functionality `HelperOT.fot M` with **exact
zero distinguishing advantage** against arbitrary malicious static corruptions of any subset
`C : Finset (Fin 3)` not containing the helper party (`(2 : Fin 3) ∉ C`, that is `∅`, `{0}`, `{1}`
and `{0, 1}`), in the call-bounded, pull-based UC execution model of
`CslibFrontier/Crypto/Protocols/UC/Execution.lean` and
`CslibFrontier/Crypto/Protocols/UC/DummyAdversary.lean`. It also proves the matching negative
boundary theorem `helperOT_not_realizes_corruptHelper`: if the helper `2` is corrupted (`C = {2}`),
no simulator achieves distinguishing advantage `< 1 / 2`.

## Protocol construction

Parties are indexed by `Fin 3`: sender `0`, receiver `1`, and helper `2` (taking no input and
producing no output).

1. **Helper preprocessing (`2 ∉ C`):** Helper `2` draws independent uniform setup masks
   `r₀, r₁ : M` (`helperPair : OTMessages M`) and a uniform bit `τ : Bool` (`helperTau`).
   Over private authenticated channels `2 → 0` and `2 → 1` (`HelperOTNetQ.deliverH2S`,
   `HelperOTNetQ.deliverH2R`), `0` receives `(r₀, r₁)` and `1` receives `(τ, r_τ)` (where
   `r_τ = helperPair.select τ`); the network adversary learns the payload only if the recipient
   is corrupted.
2. **Receiver masked choice (`1 → 0`, authenticated public):** Once honest receiver `1` holds both
   its choice bit `σ : Bool` and its helper token `(τ, r_τ)`, `deliverR2S` releases
   `d = xor σ τ`. A corrupted receiver (`1 ∈ C`) instead injects an arbitrary bit `d*` via
   `corruptR2S d*`.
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
* **Ideal functionality:** `HelperOT.fot M` is the two-party functionality `UC.fot M` of
  `CslibFrontier/Crypto/Protocols/UC/ObliviousTransfer.lean` for sender `0` and receiver `1`,
  extended by an inert helper party `2`; it uses the message, input, output, status, backdoor and
  state types of that module and its backdoor.
* **Originality:** The protocol is the one-time derandomization of a random OT correlation dealt by
  a trusted helper. The simulator, the coupling and both theorems below are developed here and are
  not taken from a cited source.
* **Malicious-helper boundary:** When `(2 : Fin 3) ∈ C`, the helper can supply `(r₀, r₁)` and
  `(τ*, r*)` with known `τ*` (`C = {2}`) and observe `d = xor σ τ*` on the public `1 → 0` channel,
  immediately recovering `σ`; `helperOT_not_realizes_corruptHelper` proves no simulator can realize
  `HelperOT.fot M` under `C = {2}`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HelperOT.fot`: the three-party ideal 1-out-of-2 OT functionality.
* `Cslib.Crypto.Protocols.UC.HelperOT.HelperToken`, `HelperOTNetQ`, `HelperOTNetR`,
  `HelperOTState`, `helperOTProtocol`: the three-party helper-assisted OT protocol.
* `Cslib.Crypto.Protocols.UC.HelperOT.helperOTSim`: single universal constant-budget (`≤ 4` calls
  per activation) dummy-adversary simulator for all `(2 : Fin 3) ∉ C`.
* `Cslib.Crypto.Protocols.UC.HelperOT.corruptHelperEnv`: the distinguishing environment for a
  corrupted helper.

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
-/

public section

namespace Cslib.Crypto.Protocols.UC.HelperOT

open Polynomial
open Cslib.Probability
open scoped NNReal ENNReal

/-! ### Three-party ideal 1-out-of-2 OT functionality (`HelperOT.fot`) -/

/-- Party step of `HelperOT.fot`: sender `0` and receiver `1` act as in `UC.fot`, and inputs of
helper `2` have no effect. -/
@[expose] def fotInput {M : Type} (i : Fin 3) (x : OTInput M) (s : OTState M) :
    Option (OTOutput M) × OTState M :=
  if i = 0 then
    match x with
    | .send msgs =>
      if s.senderMsgs.isNone then (none, { s with senderMsgs := some msgs }) else (none, s)
    | _ => (none, s)
  else if i = 1 then
    match x with
    | .choose b =>
      if s.receiverChoice.isNone then (none, { s with receiverChoice := some b }) else (none, s)
    | .query => (s.receiverOutput, s)
    | _ => (none, s)
  else (none, s)

/-- Three-party ideal 1-out-of-2 oblivious transfer functionality: `UC.fot M` for sender `0` and
receiver `1` (with its delayed delivery and explicit abort backdoor), extended by an inert helper
party `2`. -/
@[expose] def fot (M : Type) :
    IdealFunctionality 3 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply where
  State := OTState M
  init _ _ := pure {}
  onInput i x s := pure (fotInput i x s)
  onBackdoor := (UC.fot M).onBackdoor

/-- `fot M` makes zero oracle calls per activation. -/
theorem fot_polyBounded (M : Type) : (fot M).toProtocol.PolyBounded 0 := fun κ _ => by
  rw [Polynomial.eval_zero]
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | q
  · exact Machine.isQueryBounded_sample (OracleComp.IsCostBounded.pure _ 0)
  · exact (UC.fot_isBounded M κ ∅).right (.inr q) s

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

/-- Party-port transition function of `helperOTProtocol`: honest sender `0` records its message
pair, honest receiver `1` records its choice bit and decrypts on `query`, and inputs of corrupted
parties and of helper `2` have no effect. -/
@[expose] def helperOTPartyStep {M : Type} [AddCommGroup M] (C : Finset (Fin 3)) (i : Fin 3)
    (x : OTInput M) (s : HelperOTState M) : Option (OTOutput M) × HelperOTState M :=
  if i = 0 then
    if (0 : Fin 3) ∈ C then (none, s)
    else
      match x with
      | .send msgs =>
        if s.senderMsgs.isNone then (none, { s with senderMsgs := some msgs }) else (none, s)
      | _ => (none, s)
  else if i = 1 then
    if (1 : Fin 3) ∈ C then (none, s)
    else
      match x with
      | .choose b =>
        if s.receiverChoice.isNone then (none, { s with receiverChoice := some b }) else (none, s)
      | .query => (s.receiverOut C, s)
      | _ => (none, s)
  else (none, s)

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
      | .inl (i, x) => fun s => pure (helperOTPartyStep C i x s)
      | .inr q => fun s => pure (helperOTNetStep C q s) }

/-- `helperOTProtocol M` makes at most 3 calls in `init` and 0 calls per `handle` activation. -/
theorem helperOTProtocol_polyBounded (M : Type) [AddCommGroup M] [Fintype M] :
    (helperOTProtocol M).PolyBounded 3 := fun _ C => by
  rw [Polynomial.eval_ofNat]
  refine ⟨?_, fun q _ => by rcases q with ⟨_, _⟩ | _ <;> exact OracleComp.IsCostBounded.pure _ 3⟩
  dsimp only [helperOTProtocol]
  split_ifs
  · exact OracleComp.IsCostBounded.pure _ 3
  · exact ((ProbComp.isQueryBounded_uniform M).bind fun _ =>
      (ProbComp.isQueryBounded_uniform M).bind fun _ =>
        (ProbComp.isQueryBounded_uniform Bool).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-! ### Universal dummy-adversary simulator `helperOTSim` (`2 ∉ C`) -/

/-- State of the dummy-adversary simulator `helperOTSim` when helper `2` is honest (`2 ∉ C`). -/
private structure HelperOTSimState (M : Type) : Type where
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

/-- Ciphertext built by the simulator in `C = {1}` from the extracted selected message `mSel` and
an independent random dummy ciphertext `dummy`. -/
private def helperOTSimCipher {M : Type} [Add M] (tau d : Bool) (pair : OTMessages M)
    (mSel dummy : M) : OTMessages M :=
  if xor d tau then ⟨dummy, mSel + pair.select tau⟩ else ⟨mSel + pair.select tau, dummy⟩

/-- Activation of `helperOTSim` on a single routed network query. -/
private noncomputable def helperOTSimHandle {M : Type} [AddCommGroup M] [Fintype M]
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
      match ← queryNet (.inr .query) with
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
      match ← queryNet (.inr .query) with
      | .inr (.status st) =>
        if st.senderReady && !st.aborted then
          let _ ← queryNet (.inr .deliver)
          if (1 : Fin 3) ∈ C then
            match ← queryNet (.inl (1, .query)), s.sentD with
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
        let _ ← queryNet (.inl (1, .choose (xor d s.tau)))
        return (.inr .ack, { s with r2sDelivered := true, sentD := some d })
      else
        pure (.inr .ack, { s with r2sDelivered := true, sentD := some d })
    else pure (.inr .ack, s)
  | .inr (.corruptS2R cipher) =>
    if (0 : Fin 3) ∈ C && !s.s2rDelivered && s.r2sDelivered && !s.aborted then
      if (1 : Fin 3) ∉ C then
        match s.sentD with
        | some d => do
          let _ ← queryNet (.inl (0, .send ⟨cipher.m₀ - s.pair.select d,
            cipher.m₁ - s.pair.select (!d)⟩))
          let _ ← queryNet (.inr .deliver)
          return (.inr .ack, { s with s2rDelivered := true, sentCipher := some cipher })
        | none => pure (.inr .ack, s)
      else pure (.inr .ack, { s with s2rDelivered := true, sentCipher := some cipher })
    else pure (.inr .ack, s)
  | .inr .abort =>
    if !s.s2rDelivered then do
      let _ ← queryNet (.inr .abort)
      return (.inr .ack, { s with aborted := true })
    else pure (.inr .ack, s)

/-- Initial state sampler of `helperOTSim` when helper `2 ∉ C`. -/
private noncomputable def helperOTSimInit (M : Type) [AddCommGroup M] [Fintype M]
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
noncomputable def helperOTSim (M : Type) [AddCommGroup M] [Fintype M] :
    Adversary 3 (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M))
      (RoutedNetQ 3 (OTInput M) OTBackdoor) (RoutedNetR (OTOutput M) OTBackdoorReply) :=
  fun _ C => {
    State := HelperOTSimState M
    init := helperOTSimInit M C
    handle q s := helperOTSimHandle C q s }

private theorem isQB_bind {ι : Type} {spec : ι → Type} {α β : Type}
    {p : OracleComp spec α} {f : α → OracleComp spec β} {m n k : ℕ}
    (hp : p.IsQueryBounded m) (hf : ∀ a, (f a).IsQueryBounded n) (hle : m + n ≤ k) :
    (p >>= f).IsQueryBounded k :=
  (hp.bind hf).mono hle

private theorem helperOTSimHandle_isQB (M : Type) [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (q : HelperOTNetQ M) (s : HelperOTSimState M) :
    (helperOTSimHandle C (.inr q) s).IsQueryBounded 4 := by
  have hsample (α : Type) [Fintype α] [Nonempty α] :
      (ProbOracleComp.sample (spec := netSpec (RoutedNetQ 3 (OTInput M) OTBackdoor)
        (RoutedNetR (OTOutput M) OTBackdoorReply)) (ProbComp.uniform α)).IsQueryBounded 1 :=
    Machine.isQueryBounded_sample (ProbComp.isQueryBounded_uniform α)
  have hq (n k : ℕ) (q' : RoutedNetQ 3 (OTInput M) OTBackdoor) {β}
      {f : RoutedNetR (OTOutput M) OTBackdoorReply → ProbOracleComp _ β}
      (hf : ∀ r, (f r).IsQueryBounded n) (hle : 1 + n ≤ k := by decide) :
      (queryNet q' >>= f).IsQueryBounded k :=
    isQB_bind (OracleComp.IsCostBounded.query _) hf hle
  cases q <;> dsimp only [helperOTSimHandle] <;> try split_ifs
  all_goals first
    | exact OracleComp.IsCostBounded.pure _ _
    | exact hq 0 4 _ fun _ => OracleComp.IsCostBounded.pure _ 0
    | (refine hq 1 4 _ fun r => ?_
       rcases r with _ | (_ | _ | _) <;> try exact OracleComp.IsCostBounded.pure _ 1
       dsimp only; split_ifs
       · exact (hsample Bool).bind fun _ => OracleComp.IsCostBounded.pure _ 0
       · exact OracleComp.IsCostBounded.pure _ 1)
    | (cases s.sentD with
       | none => exact OracleComp.IsCostBounded.pure _ 4
       | some _ => exact hq 1 4 _ fun _ => hq 0 1 _ fun _ => OracleComp.IsCostBounded.pure _ 0)
    | (refine hq 3 4 _ fun r => ?_
       rcases r with _ | (_ | _ | _) <;> try exact OracleComp.IsCostBounded.pure _ 3
       dsimp only; split_ifs
       · refine hq 2 3 _ fun _ => ?_
         first
         | exact (hsample M).bind fun _ => (hsample M).bind fun _ =>
             OracleComp.IsCostBounded.pure _ 0
         | (refine hq 1 2 _ fun r1 => ?_
            rcases r1 with (⟨_ | (_ | _)⟩ | _) <;> try exact OracleComp.IsCostBounded.pure _ 1
            cases s.sentD with
            | none => exact OracleComp.IsCostBounded.pure _ 1
            | some _ => exact (hsample M).bind fun _ => OracleComp.IsCostBounded.pure _ 0)
       · exact OracleComp.IsCostBounded.pure _ 3)

/-- `helperOTSim M` makes at most 4 calls per activation across `init` and `handle`. -/
theorem helperOTSim_polyBounded (M : Type) [AddCommGroup M] [Fintype M] :
    (helperOTSim M).PolyBounded 4 := fun _ C => by
  rw [Polynomial.eval_ofNat]
  refine ⟨?_, fun q s => ?_⟩
  · dsimp only [helperOTSim, helperOTSimInit]
    have hu (α : Type) [Fintype α] [Nonempty α] := ProbComp.isQueryBounded_uniform α
    split_ifs
    · exact ((hu M).bind fun _ => (hu M).bind fun _ =>
        (hu Bool).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    · exact ((hu M).bind fun _ => (hu M).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    · exact ((hu Bool).bind fun _ => (hu M).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    · exact OracleComp.IsCostBounded.pure _ 4
  · rcases q with _ | q
    · exact OracleComp.IsCostBounded.pure _ 4
    · exact helperOTSimHandle_isQB M C q s

/-! ### Single-step semantics of the real and ideal executions -/

section Steps

variable {M : Type}

/-- Deterministic backdoor step of `UC.fot`, the backdoor of `HelperOT.fot`. -/
private def fotBack (q : OTBackdoor) (s : OTState M) : OTBackdoorReply × OTState M :=
  match q with
  | .query => (.status s.status, s)
  | .deliver =>
    if s.senderMsgs.isSome && s.receiverChoice.isSome && !s.aborted then
      (.ack, { s with delivered := true })
    else (.ack, s)
  | .abort => if !s.delivered then (.ack, { s with aborted := true }) else (.ack, s)

private theorem closeEval_fot (C : Finset (Fin 3)) (κ : ℕ)
    (q : RoutedNetQ 3 (OTInput M) OTBackdoor) (t : OTState M) :
    Machine.closeEval (((corruptRouter C ((fot M).toProtocol κ C)).handle (.inr q)).run t) =
      PMF.pure (routedPure C fotInput fotBack q t) := by
  rcases q with ⟨i, x⟩ | q
  · rw [routedPure_inl]
    by_cases hi : i ∈ C
    · rw [closeEval_corruptRouter_inr_inl_mem C ((fot M).toProtocol κ C) hi x t]
      simp only [hi, ↓reduceIte, IdealFunctionality.toProtocol, fot, StateT.run,
        Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_map]
      rfl
    · rw [closeEval_corruptRouter_inr_inl_notMem C ((fot M).toProtocol κ C) hi x t]
      simp only [hi, ↓reduceIte]
      rfl
  · rw [closeEval_corruptRouter_inr_inr C ((fot M).toProtocol κ C) q t, routedPure_inr]
    cases q <;> simp only [IdealFunctionality.toProtocol, fot, UC.fot, fotBack,
      StateT.run, Machine.closeEval_sample] <;> (try split_ifs) <;>
      simp only [ProbComp.eval_pure, PMF.pure_map] <;> rfl

variable [AddCommGroup M] [Fintype M]

/-- One activation of the real execution `corruptRouter C (helperOTProtocol M κ C)`. -/
private noncomputable def realStep (C : Finset (Fin 3)) :
    (q : (Fin 3 × OTInput M) ⊕ RoutedNetQ 3 (OTInput M) (HelperOTNetQ M)) → HelperOTState M →
      PMF (execSpec 3 (OTInput M) (OTOutput M) (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
        (RoutedNetR (OTOutput M) (HelperOTNetR M)) q × HelperOTState M)
  | .inl (i, x), s => PMF.pure (if i ∈ C then (none, s) else helperOTPartyStep C i x s)
  | .inr (.inl _), s => PMF.pure (.inl none, s)
  | .inr (.inr q), s => PMF.pure (.inr (helperOTNetStep C q s).fst, (helperOTNetStep C q s).snd)

private theorem closeEval_real (C : Finset (Fin 3)) (κ : ℕ)
    (q : (Fin 3 × OTInput M) ⊕ RoutedNetQ 3 (OTInput M) (HelperOTNetQ M)) (s : HelperOTState M) :
    Machine.closeEval (((corruptRouter C (helperOTProtocol M κ C)).handle q).run s) =
      realStep C q s := by
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
  · by_cases hi : i ∈ C
    · simp only [corruptRouter_handle_inl_of_mem C _ hi, realStep, hi, ↓reduceIte]
      rfl
    · simp only [corruptRouter_handle_inl_of_notMem C _ hi, realStep, hi, ↓reduceIte]
      rfl
  · by_cases hi : i ∈ C
    · rw [closeEval_corruptRouter_inr_inl_mem C (helperOTProtocol M κ C) hi x s]
      have hstep : helperOTPartyStep C i x s = (none, s) := by
        fin_cases i <;> simp_all [helperOTPartyStep]
      simp only [helperOTProtocol, StateT.run, hstep, Machine.closeEval_pure, PMF.pure_map,
        realStep]
      rfl
    · exact closeEval_corruptRouter_inr_inl_notMem C (helperOTProtocol M κ C) hi x s
  · rw [closeEval_corruptRouter_inr_inr C (helperOTProtocol M κ C) q s]
    simp only [helperOTProtocol, StateT.run, Machine.closeEval_pure, PMF.pure_map, realStep]
    rfl

/-- One activation of the ideal execution of `fot M` against `helperOTSim M`: party inputs reach
`fotInput` directly, and network queries run the simulator against `routedPure C fotInput fotBack`.
-/
private noncomputable def idealStep (C : Finset (Fin 3)) :
    (q : (Fin 3 × OTInput M) ⊕ RoutedNetQ 3 (OTInput M) (HelperOTNetQ M)) →
      HelperOTSimState M × OTState M →
      PMF (execSpec 3 (OTInput M) (OTOutput M) (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
        (RoutedNetR (OTOutput M) (HelperOTNetR M)) q × (HelperOTSimState M × OTState M))
  | .inl (i, x), s => PMF.pure (if i ∈ C then (none, s)
      else ((fotInput i x s.snd).fst, (s.fst, (fotInput i x s.snd).snd)))
  | .inr q, s => (ProbOracleComp.runWith (fun q t => PMF.pure (routedPure C fotInput fotBack q t))
      (helperOTSimHandle C q s.fst) s.snd).map fun x => (x.fst.fst, (x.fst.snd, x.snd))

private theorem closeEval_ideal (C : Finset (Fin 3)) (κ : ℕ)
    (q : (Fin 3 × OTInput M) ⊕ RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
    (sS : HelperOTSimState M) (sF : OTState M) :
    Machine.closeEval
        (((execMachine (fot M).toProtocol (helperOTSim M) κ C).handle q).run
          ((sS, sF) : HelperOTSimState M × OTState M)) =
      idealStep C q (sS, sF) := by
  rcases q with ⟨i, x⟩ | q
  · by_cases hi : i ∈ C
    · simp only [execMachine_handle_inl_of_mem _ _ κ C hi x, idealStep, hi, ↓reduceIte]
      rfl
    · refine (congrArg Machine.closeEval (execMachine_handle_inl_of_notMem (fot M).toProtocol
        (helperOTSim M) κ C hi x (sS, sF))).trans ?_
      simp only [idealStep, hi, ↓reduceIte, IdealFunctionality.toProtocol, fot, StateT.run,
        Machine.closeEval_map, Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_map]
      rfl
  · refine (congrArg Machine.closeEval
      (execMachine_handle_inr (fot M).toProtocol (helperOTSim M) κ C q (sS, sF))).trans ?_
    have horacle : (fun q t => Machine.closeEval
        (((corruptRouter C ((fot M).toProtocol κ C)).handle (.inr q)).run t)) =
        fun q t => PMF.pure (routedPure C fotInput fotBack q t) :=
      funext fun q => funext fun t => closeEval_fot C κ q t
    rw [Machine.closeEval_map, closeEval_runFrom_liftNet, horacle]
    rfl

end Steps

/-! ### Coupling invariant and kernel between ideal and real states (`2 ∉ C`) -/

section Coupling

variable {M : Type} [AddCommGroup M]

/-- Invariant of the reachable states of the ideal execution relating the simulator's state to
`fot`'s state. -/
private structure SimInv (C : Finset (Fin 3)) (sS : HelperOTSimState M) (sF : OTState M) :
    Prop where
  aborted_eq : sS.aborted = sF.aborted
  delivered_eq :
    sF.delivered = if (0 : Fin 3) ∈ C ∧ (1 : Fin 3) ∈ C then false else sS.s2rDelivered
  r2s_spec : sS.r2sDelivered = true → ∃ d, sS.sentD = some d ∧
    ((1 : Fin 3) ∈ C → (0 : Fin 3) ∉ C → sF.receiverChoice = some (xor d sS.tau)) ∧
    ((1 : Fin 3) ∉ C → sF.receiverChoice.isSome)
  s2r_spec : sS.s2rDelivered = true → ∃ d c, sS.sentD = some d ∧
    sS.sentCipher = some c ∧
    ((0 : Fin 3) ∈ C → (1 : Fin 3) ∉ C →
      sF.senderMsgs = some ⟨c.m₀ - sS.pair.select d, c.m₁ - sS.pair.select (!d)⟩) ∧
    ((0 : Fin 3) ∉ C → sF.senderMsgs.isSome)
  pre_r2s_choice : (1 : Fin 3) ∈ C → sS.r2sDelivered = false → sF.receiverChoice = none
  pre_s2r_msgs : (0 : Fin 3) ∈ C → sS.s2rDelivered = false → sF.senderMsgs = none
  s2r_implies_r2s : sS.s2rDelivered = true → sS.r2sDelivered = true

private theorem SimInv.s2r_false_of_r2s_false {C : Finset (Fin 3)} {sS : HelperOTSimState M}
    {sF : OTState M} (hs : SimInv C sS sF) (hr2s : sS.r2sDelivered = false) :
    sS.s2rDelivered = false :=
  Bool.eq_false_iff.mpr fun h => by simpa [hr2s] using hs.s2r_implies_r2s h

/-- Law of the real helper's selector bit `τ` given the ideal state. -/
private noncomputable def kernelTauPMF (C : Finset (Fin 3))
    (s : HelperOTSimState M × OTState M) : PMF Bool :=
  if (1 : Fin 3) ∈ C then PMF.pure s.fst.tau
  else if s.fst.r2sDelivered then
    match s.snd.receiverChoice, s.fst.sentD with
    | some b, some d => PMF.pure (xor b d)
    | _, _ => PMF.uniformOfFintype Bool
  else PMF.uniformOfFintype Bool

/-- Law of the real helper's mask pair `(r₀, r₁)` given the ideal state. -/
private noncomputable def kernelPairPMF [Fintype M] (C : Finset (Fin 3))
    (s : HelperOTSimState M × OTState M) : PMF (OTMessages M) :=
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

/-- The real state assigned to the ideal state `s` once the helper's selector bit `tau` and mask
pair `p` are drawn. -/
private def kernelState (C : Finset (Fin 3)) (s : HelperOTSimState M × OTState M) (tau : Bool)
    (p : OTMessages M) : HelperOTState M where
  helperPair := some p
  helperTau := tau
  senderMsgs := if (0 : Fin 3) ∈ C then none else s.snd.senderMsgs
  receiverChoice := if (1 : Fin 3) ∈ C then none else s.snd.receiverChoice
  h2sDelivered := s.fst.h2sDelivered
  h2rDelivered := s.fst.h2rDelivered
  r2sDelivered := s.fst.r2sDelivered
  s2rDelivered := s.fst.s2rDelivered
  aborted := s.fst.aborted
  sentD := s.fst.sentD
  sentCipher := s.fst.sentCipher

/-- Kernel sending an ideal state to the law of the real state it simulates: the helper's draws
not yet determined by the transcript are fresh. -/
private noncomputable def helperKernel [Fintype M] (C : Finset (Fin 3))
    (s : HelperOTSimState M × OTState M) : PMF (HelperOTState M) :=
  (kernelTauPMF C s).bind fun tau => (kernelPairPMF C s).map (kernelState C s tau)

/-- Kernel equation and invariant preservation for an activation answered deterministically on
both sides: the kernel's draws keep their laws, and the real step sends each drawn real state to
the one drawn from the new ideal state, with the same reply. -/
private theorem kernel_step_pure [Fintype M] {β : Type} (C : Finset (Fin 3))
    {s s' : HelperOTSimState M × OTState M} (r : β) (g : HelperOTState M → β × HelperOTState M)
    (htau : kernelTauPMF C s' = kernelTauPMF C s) (hpair : kernelPairPMF C s' = kernelPairPMF C s)
    (hg : ∀ tau ∈ (kernelTauPMF C s).support, ∀ p ∈ (kernelPairPMF C s).support,
      g (kernelState C s tau p) = (r, kernelState C s' tau p))
    (hinv : SimInv C s'.fst s'.snd) :
    ((helperKernel C s).bind (fun s₁ => PMF.pure (g s₁)) =
      (helperKernel C s').map fun s₁ => (r, s₁)) ∧
    ∀ y ∈ (PMF.pure (r, s')).support, SimInv C y.snd.fst y.snd.snd := by
  refine ⟨?_, fun y hy => (PMF.mem_support_pure_iff _ _).mp hy ▸ hinv⟩
  simp only [helperKernel, htau, hpair, PMF.bind_bind, PMF.pure_bind, ← PMF.bind_pure_comp,
    Function.comp_def]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun tau ht => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun p hp => ?_
  rw [hg tau ht p hp]

/-- `kernel_step_pure` for an activation that changes neither the ideal state nor the kernel. -/
private theorem kernel_step_same [Fintype M] {β : Type} (C : Finset (Fin 3))
    {s : HelperOTSimState M × OTState M} (r : β) (g : HelperOTState M → β × HelperOTState M)
    (hg : ∀ tau ∈ (kernelTauPMF C s).support, ∀ p ∈ (kernelPairPMF C s).support,
      g (kernelState C s tau p) = (r, kernelState C s tau p))
    (hinv : SimInv C s.fst s.snd) :
    ((helperKernel C s).bind (fun s₁ => PMF.pure (g s₁)) =
      (helperKernel C s).map fun s₁ => (r, s₁)) ∧
    ∀ y ∈ (PMF.pure (r, s)).support, SimInv C y.snd.fst y.snd.snd :=
  kernel_step_pure C r g rfl rfl hg hinv

/-- `kernel_step_pure` specialized to a network query whose simulator activation makes no oracle
or random calls (`helperOTSimHandle C (.inr q) sS = pure (.inr r, sS')`). -/
private theorem kernel_step_netPure [Fintype M] (C : Finset (Fin 3)) (q : HelperOTNetQ M)
    {sS : HelperOTSimState M} (sS' : HelperOTSimState M) {sF : OTState M} (r : HelperOTNetR M)
    (hsim : helperOTSimHandle C (.inr q) sS = pure (.inr r, sS'))
    (htau : kernelTauPMF C (sS', sF) = kernelTauPMF C (sS, sF))
    (hpair : kernelPairPMF C (sS', sF) = kernelPairPMF C (sS, sF))
    (hg : ∀ tau ∈ (kernelTauPMF C (sS, sF)).support, ∀ p ∈ (kernelPairPMF C (sS, sF)).support,
      helperOTNetStep C q (kernelState C (sS, sF) tau p) = (r, kernelState C (sS', sF) tau p))
    (hinv : SimInv C sS' sF) :
    ((helperKernel C (sS, sF)).bind (fun s₁ => realStep C (.inr (.inr q)) s₁) =
      (idealStep C (.inr (.inr q)) (sS, sF)).bind fun y =>
        (helperKernel C y.snd).map fun s₁ => (y.fst, s₁)) ∧
    ∀ y ∈ (idealStep C (.inr (.inr q)) (sS, sF)).support, SimInv C y.snd.fst y.snd.snd := by
  simp only [realStep, idealStep, hsim, ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind]
  refine kernel_step_pure C (Sum.inr r) _ htau hpair (fun tau ht p hp => ?_) hinv
  simp only [hg tau ht p hp]

/-- On the support of `kernelPairPMF` with corrupted receiver `1 ∈ C`, the sampled mask pair
agrees with the simulator's pair at `sS.tau`. -/
private theorem select_tau_of_mem_kernelPairPMF [Fintype M] {C : Finset (Fin 3)}
    (h1 : (1 : Fin 3) ∈ C) {sS : HelperOTSimState M} {sF : OTState M} (hs : SimInv C sS sF)
    {p : OTMessages M} (hp : p ∈ (kernelPairPMF C (sS, sF)).support) :
    p.select sS.tau = sS.pair.select sS.tau := by
  by_cases h0 : (0 : Fin 3) ∈ C
  · rw [show p = sS.pair by simpa [kernelPairPMF, h0] using hp]
  · by_cases hs2r : sS.s2rDelivered = true
    · obtain ⟨d, c, hd, hc, -, h0'⟩ := hs.s2r_spec hs2r
      obtain ⟨msgs, hm⟩ := Option.isSome_iff_exists.mp (h0' h0)
      simp only [kernelPairPMF, h0, h1, hs2r, hm, hc, hd, ↓reduceIte,
        PMF.mem_support_pure_iff] at hp
      rw [hp]; cases sS.tau <;> rfl
    · simp only [kernelPairPMF, h0, h1, hs2r, Bool.false_eq_true, ↓reduceIte,
        PMF.mem_support_map_iff] at hp
      obtain ⟨other, -, rfl⟩ := hp
      cases sS.tau <;> rfl

end Coupling

/-! ### The coupling step -/

section Step

variable {M : Type} [AddCommGroup M] [Fintype M]

/-- On the support of the kernel, the real receiver's decryption is `fot`'s output to the honest
receiver `1`. -/
private theorem receiverOut_kernelState {C : Finset (Fin 3)} (h2 : (2 : Fin 3) ∉ C)
    (h1 : (1 : Fin 3) ∉ C) {sS : HelperOTSimState M} {sF : OTState M} (hs : SimInv C sS sF)
    {tau : Bool} {p : OTMessages M} (htau : tau ∈ (kernelTauPMF C (sS, sF)).support)
    (hp : p ∈ (kernelPairPMF C (sS, sF)).support) :
    (kernelState C (sS, sF) tau p).receiverOut C = sF.receiverOutput := by
  have hdel : sS.s2rDelivered = sF.delivered := by simpa [h1] using hs.delivered_eq.symm
  simp only [HelperOTState.receiverOut, HelperOTState.effectiveToken, OTState.receiverOutput,
    kernelState, h1, h2, ↓reduceIte, Option.map_some, hs.aborted_eq, hdel]
  by_cases hd : sF.delivered = true
  · have hs2r : sS.s2rDelivered = true := hdel.trans hd
    have hr2s := hs.s2r_implies_r2s hs2r
    obtain ⟨d, c, hsd, hsc, h01, h0'⟩ := hs.s2r_spec hs2r
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((hs.r2s_spec hr2s).choose_spec.right.right h1)
    have htau' : tau = xor b d := by simpa [kernelTauPMF, h1, hr2s, hb, hsd] using htau
    by_cases h0 : (0 : Fin 3) ∈ C
    · have hp' : p = sS.pair := by simpa [kernelPairPMF, h0] using hp
      simp only [hd, hb, hsc, h01 h0 h1, htau', hp', ↓reduceIte]
      cases b <;> cases d <;> simp [OTMessages.select]
    · obtain ⟨msgs, hm⟩ := Option.isSome_iff_exists.mp (h0' h0)
      have hp' : p = ⟨if d then c.m₁ - msgs.m₁ else c.m₀ - msgs.m₀,
          if d then c.m₀ - msgs.m₀ else c.m₁ - msgs.m₁⟩ := by
        simpa [kernelPairPMF, h0, h1, hs2r, hm, hsc, hsd] using hp
      simp only [hd, hb, hsc, hm, htau', hp', ↓reduceIte]
      cases b <;> cases d <;> simp [OTMessages.select, sub_sub_cancel]
  · simp [hd]

/-- On the support of the kernel, party inputs to an honest party `i ∉ C` act on `kernelState` in
lockstep with `fotInput` acting on `sF`. -/
private theorem helperOTPartyStep_kernelState {C : Finset (Fin 3)} (h2 : (2 : Fin 3) ∉ C)
    {i : Fin 3} (hi : i ∉ C) (x : OTInput M) {sS : HelperOTSimState M} {sF : OTState M}
    (hs : SimInv C sS sF) {tau : Bool} {p : OTMessages M}
    (ht : tau ∈ (kernelTauPMF C (sS, sF)).support)
    (hp : p ∈ (kernelPairPMF C (sS, sF)).support) :
    helperOTPartyStep C i x (kernelState C (sS, sF) tau p) =
      ((fotInput i x sF).fst, kernelState C (sS, (fotInput i x sF).snd) tau p) := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> cases x <;>
    simp only [helperOTPartyStep, fotInput, hi, ↓reduceIte, Fin.reduceEq, eq_self] <;>
    first
    | (simp [receiverOut_kernelState h2 hi hs ht hp]; done)
    | (simp [kernelState, hi]; split_ifs <;> simp_all)

/-- **Coupling step.** On every ideal state satisfying `SimInv`, `helperKernel` commutes with each
activation of the real and the ideal execution, and the activation preserves `SimInv`. -/
private theorem helperKernel_step (C : Finset (Fin 3)) (h2 : (2 : Fin 3) ∉ C)
    (q : (Fin 3 × OTInput M) ⊕ RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
    (sS : HelperOTSimState M) (sF : OTState M) (hs : SimInv C sS sF) :
    ((helperKernel C (sS, sF)).bind (fun s₁ => realStep C q s₁) =
      (idealStep C q (sS, sF)).bind fun y => (helperKernel C y.snd).map fun s₁ => (y.fst, s₁)) ∧
    ∀ y ∈ (idealStep C q (sS, sF)).support, SimInv C y.snd.fst y.snd.snd := by
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
  · simp only [realStep, idealStep, PMF.pure_bind]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte]
      exact kernel_step_same (s := (sS, sF)) C none (fun s₁ => (none, s₁)) (fun _ _ _ _ => rfl) hs
    simp only [hi, ↓reduceIte]
    have hk {i : Fin 3} (hi : i ∉ C) (x : OTInput M)
        (ht : kernelTauPMF C (sS, (fotInput i x sF).snd) = kernelTauPMF C (sS, sF))
        (hp : kernelPairPMF C (sS, (fotInput i x sF).snd) = kernelPairPMF C (sS, sF))
        (hinv : SimInv C sS (fotInput i x sF).snd) :=
      kernel_step_pure C _ _ ht hp
        (fun _ h1 _ h2' => helperOTPartyStep_kernelState h2 hi x hs h1 h2') hinv
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · cases x with
      | send msgs =>
        cases hsm : sF.senderMsgs
        · have hs2r : sS.s2rDelivered = false := Bool.eq_false_iff.mpr fun h => by
            obtain ⟨-, -, -, -, -, h0'⟩ := hs.s2r_spec h; exact absurd (h0' hi) (by simp [hsm])
          refine hk hi _ (by simp [fotInput, hsm, kernelTauPMF])
            (by simp [kernelPairPMF, hs2r]) ?_
          simpa [fotInput, hsm] using { hs with
            s2r_spec := fun h => absurd h (by simp [hs2r]), pre_s2r_msgs := fun h => absurd h hi }
        · exact hk hi _ (by simp [fotInput, hsm]) (by simp [fotInput, hsm])
            (by simpa [fotInput, hsm] using hs)
      | _ => exact hk hi _ rfl rfl hs
    · cases x with
      | choose b =>
        cases hrc : sF.receiverChoice
        · have hr2s : sS.r2sDelivered = false := Bool.eq_false_iff.mpr fun h => by
            obtain ⟨-, -, -, h1'⟩ := hs.r2s_spec h; exact absurd (h1' hi) (by simp [hrc])
          have hs2r := hs.s2r_false_of_r2s_false hr2s
          refine hk hi _ (by simp [kernelTauPMF, hi, hr2s]) (by simp [kernelPairPMF, hs2r]) ?_
          simpa [fotInput, hrc] using { hs with
            r2s_spec := fun h => absurd h (by simp [hr2s])
            s2r_spec := fun h => absurd h (by simp [hs2r]), pre_r2s_choice := fun h => absurd h hi }
        · exact hk hi _ (by simp [fotInput, hrc]) (by simp [fotInput, hrc])
            (by simpa [fotInput, hrc] using hs)
      | _ => exact hk hi _ rfl rfl hs
    · exact hk hi _ rfl rfl hs
  · simp only [realStep, idealStep, helperOTSimHandle, ProbOracleComp.runWith_pure, PMF.pure_map,
      PMF.pure_bind]
    exact kernel_step_same (s := (sS, sF)) C _ _ (fun _ _ _ _ => rfl) hs
  · have hidle (q' : HelperOTNetQ M) (r : HelperOTNetR M)
        (hsim : helperOTSimHandle C (.inr q') sS = pure (.inr r, sS))
        (hnet : ∀ tau p, helperOTNetStep C q' (kernelState C (sS, sF) tau p) =
          (r, kernelState C (sS, sF) tau p)) :=
      kernel_step_netPure C q' sS r hsim rfl rfl (fun tau _ p _ => hnet tau p) hs
    cases q with
    | deliverH2S =>
      cases hh : sS.h2sDelivered
      · refine kernel_step_netPure C .deliverH2S { sS with h2sDelivered := true }
          (.helperPair (if (0 : Fin 3) ∈ C then some sS.pair else none))
          (by simp [helperOTSimHandle, hh]) rfl rfl (fun _ _ p hp => ?_) { hs with }
        by_cases h0 : (0 : Fin 3) ∈ C
        · rw [show p = sS.pair by simpa [kernelPairPMF, h0] using hp]
          simp [helperOTNetStep, kernelState, h0, h2, hh]
        · simp [helperOTNetStep, kernelState, h0, h2, hh]
      · exact hidle _ (.helperPair none) (by simp [helperOTSimHandle, hh]) fun _ _ =>
          by simp [helperOTNetStep, kernelState, hh]
    | deliverH2R =>
      by_cases hh : sS.h2rDelivered = true
      · exact hidle _ (.helperToken none) (by simp [helperOTSimHandle, hh]) fun _ _ =>
          by simp [helperOTNetStep, kernelState, hh]
      refine kernel_step_netPure C .deliverH2R { sS with h2rDelivered := true }
        (.helperToken (if (1 : Fin 3) ∈ C then some ⟨sS.tau, sS.pair.select sS.tau⟩ else none))
        (by simp [helperOTSimHandle, hh]) rfl rfl (fun tau ht p hp => ?_) { hs with }
      by_cases h1 : (1 : Fin 3) ∈ C <;> simp only [helperOTNetStep, HelperOTState.effectiveToken,
        kernelState, h1, h2, hh, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
        Option.map_some]
      rw [show tau = sS.tau by simpa [kernelTauPMF, h1] using ht,
        select_tau_of_mem_kernelPairPMF h1 hs hp]
    | deliverR2S =>
      by_cases hblk : ((1 : Fin 3) ∈ C || sS.r2sDelivered || !sS.h2rDelivered) = true
      · exact hidle _ (.bitMsg none) (by simp [helperOTSimHandle, hblk]) fun _ _ =>
          by simp only [helperOTNetStep, kernelState, hblk, ↓reduceIte]
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, Bool.not_eq_true,
        Bool.not_eq_false] at hblk
      obtain ⟨⟨h1, hr2s⟩, hh2r⟩ := hblk
      have hs2r := hs.s2r_false_of_r2s_false hr2s
      simp only [realStep, idealStep, helperOTSimHandle, h1, hr2s, hh2r, decide_false,
        Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, routedPure_inr, fotBack, OTState.status, PMF.pure_bind]
      cases hrc : sF.receiverChoice
      · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
          PMF.pure_map, PMF.pure_bind]
        exact kernel_step_same (s := (sS, sF)) C _ _ (fun _ _ _ _ => by
          simp [helperOTNetStep, kernelState, h1, hr2s, hh2r, hrc]) hs
      · rename_i b
        simp only [Option.isSome_some, ↓reduceIte, ProbOracleComp.runWith_bind, PMF.pure_map,
          ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, ProbComp.eval_uniform,
          PMF.bind_map, PMF.map_bind, Function.comp_def]
        have hxb (t : Bool) : xor b (xor b t) = t := by cases b <;> cases t <;> rfl
        refine ⟨?_, fun y hy => ?_⟩
        · simp only [helperKernel, kernelTauPMF, kernelPairPMF, helperOTNetStep, h1, h2, hr2s,
            HelperOTState.effectiveToken, kernelState, hh2r, hrc, hs2r, decide_false, Bool.false_or,
            Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_some, PMF.bind_bind,
            PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def]
          rw [← Probability.PMF.uniformOfFintype_bind_equiv ⟨(xor b ·), (xor b ·), hxb, hxb⟩]
          simp only [Equiv.coe_fn_mk, hxb]
        · simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
            PMF.mem_support_uniformOfFintype, true_and] at hy
          obtain ⟨d, rfl⟩ := hy
          exact { hs with
            r2s_spec := fun _ => ⟨d, rfl, fun h => absurd h h1, fun _ => by simp [hrc]⟩
            s2r_spec := fun h => absurd h (by simp [hs2r]), pre_r2s_choice := fun h => absurd h h1
            s2r_implies_r2s := fun _ => rfl }
    | deliverS2R =>
      by_cases hblk : ((0 : Fin 3) ∈ C || sS.s2rDelivered || !sS.h2sDelivered ||
          !sS.r2sDelivered || sS.aborted) = true
      · exact hidle _ (.pairMsg none) (by simp [helperOTSimHandle, hblk]) fun _ _ =>
          by simp only [helperOTNetStep, kernelState, hblk, ↓reduceIte]
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, Bool.not_eq_true,
        Bool.not_eq_false] at hblk
      obtain ⟨⟨⟨⟨h0, hs2r⟩, hh2s⟩, hr2s⟩, hab⟩ := hblk
      obtain ⟨d, hd, h10, h11⟩ := hs.r2s_spec hr2s
      have habF : sF.aborted = false := hs.aborted_eq ▸ hab
      simp only [realStep, idealStep, helperOTSimHandle, h0, hs2r, hh2s, hr2s, hab, decide_false,
        Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, routedPure_inr, fotBack, OTState.status, habF, Bool.not_false,
        Bool.and_true, PMF.pure_bind]
      cases hsm : sF.senderMsgs
      · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
          PMF.pure_map, PMF.pure_bind]
        exact kernel_step_same (s := (sS, sF)) C _ _ (fun _ _ _ _ => by
          simp [helperOTNetStep, HelperOTState.effectivePair, kernelState, h0, h2, hs2r, hh2s,
            hr2s, hab, hsm]) hs
      · rename_i msgs
        have hstep {b} (hb : sF.receiverChoice = some b) tau p :
            helperOTNetStep C .deliverS2R (kernelState C (sS, sF) tau p) =
              (.pairMsg (some ⟨msgs.m₀ + p.select d, msgs.m₁ + p.select (!d)⟩), kernelState C
                ({ sS with s2rDelivered := true
                           sentCipher := some ⟨msgs.m₀ + p.select d, msgs.m₁ + p.select (!d)⟩ },
                  { senderMsgs := some msgs, receiverChoice := some b, delivered := true })
                tau p) := by
          simp [helperOTNetStep, HelperOTState.effectivePair, kernelState, h0, h2, hs2r, hh2s,
            hr2s, hab, hsm, hd, hb]
        have hinv b c (hb1 : (1 : Fin 3) ∈ C → b = xor d sS.tau) :
            SimInv C { sS with h2sDelivered := true, r2sDelivered := true, s2rDelivered := true
                               aborted := false, sentD := some d, sentCipher := some c }
              { senderMsgs := some msgs, receiverChoice := some b, delivered := true } :=
          { aborted_eq := rfl, delivered_eq := by by_cases h1 : (1 : Fin 3) ∈ C <;> simp [h0, h1]
            r2s_spec := fun _ => ⟨d, rfl, fun h1 _ => by simp [hb1 h1], fun _ => by simp⟩
            s2r_spec := fun _ => ⟨d, c, rfl, rfl, fun h => absurd h h0, fun _ => by simp⟩
            pre_r2s_choice := fun _ h => absurd h (by simp), pre_s2r_msgs := fun h => absurd h h0
            s2r_implies_r2s := fun _ => rfl }
        by_cases h1 : (1 : Fin 3) ∈ C
        · have hb : sF.receiverChoice = some (xor d sS.tau) := h10 h1 h0
          simp only [Option.isSome_some, ↓reduceIte, ProbOracleComp.runWith_bind, routedPure_inr,
            ProbOracleComp.runWith_query, routedPure_inl, fotBack, fotInput, hsm, hb, habF, h1,
            Fin.reduceEq, OTState.receiverOutput, hd, Bool.not_false, Bool.and_self,
            Bool.false_eq_true, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
            ProbComp.eval_uniform, PMF.pure_bind, PMF.bind_map, PMF.map_bind, PMF.pure_map,
            Function.comp_def]
          refine ⟨?_, fun y hy => ?_⟩
          · simp only [helperKernel, kernelTauPMF, kernelPairPMF, h0, h1, hs2r, hh2s, hr2s, hab,
              hd, hstep hb, ↓reduceIte, Bool.false_eq_true, PMF.pure_bind, PMF.bind_bind,
              ← PMF.bind_pure_comp, Function.comp_def]
            conv_rhs => rw [← Probability.PMF.uniformOfFintype_bind_add_left
              (msgs.select (!(xor d sS.tau)))]
            cases sS.tau <;> cases d <;>
              simp [OTMessages.select, helperOTSimCipher, add_sub_cancel_left]
          · simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
              PMF.mem_support_uniformOfFintype, true_and] at hy
            obtain ⟨_, rfl⟩ := hy
            simpa [hh2s, hr2s, hd] using hinv _ _ fun _ => rfl
        · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h11 h1)
          simp only [Option.isSome_some, ↓reduceIte, ProbOracleComp.runWith_bind, routedPure_inr,
            ProbOracleComp.runWith_query, fotBack, hsm, hb, habF, h1, Bool.not_false, Bool.and_self,
            ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, ProbComp.eval_uniform,
            PMF.pure_bind, PMF.bind_map, PMF.map_bind, PMF.pure_map, Function.comp_def]
          refine ⟨?_, fun y hy => ?_⟩
          · simp only [helperKernel, kernelTauPMF, kernelPairPMF, h0, h1, hs2r, hh2s, hr2s, hab,
              hd, hb, hstep hb, ↓reduceIte, Bool.false_eq_true, PMF.pure_bind, PMF.bind_bind,
              ← PMF.bind_pure_comp, Function.comp_def]
            conv_rhs =>
              rw [← Probability.PMF.uniformOfFintype_bind_add_left msgs.m₀]
              enter [2, c0]
              rw [← Probability.PMF.uniformOfFintype_bind_add_left msgs.m₁]
            cases d <;> simp only [OTMessages.select, Bool.false_eq_true, ↓reduceIte,
              Bool.not_false, Bool.not_true, add_sub_cancel_left]
            pmf_swap
          · simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
              PMF.mem_support_uniformOfFintype, true_and, hd] at hy
            obtain ⟨_, _, rfl⟩ := hy
            simpa [hh2s, hr2s, hd] using hinv _ _ fun h => absurd h h1
    | corruptH2S _ | corruptH2R _ =>
      exact hidle _ .ack (by simp [helperOTSimHandle]) fun _ _ => by simp [helperOTNetStep, h2]
    | corruptR2S d =>
      by_cases hc : ((1 : Fin 3) ∈ C && !sS.r2sDelivered) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
        obtain ⟨h1, hr2s⟩ := hc
        have hs2r := hs.s2r_false_of_r2s_false hr2s
        by_cases h0 : (0 : Fin 3) ∈ C
        · exact kernel_step_netPure C (.corruptR2S d)
            { sS with r2sDelivered := true, sentD := some d } .ack
            (by simp [helperOTSimHandle, h1, hr2s, h0]) (by simp [kernelTauPMF, h1])
            (by simp [kernelPairPMF, h0])
            (fun _ _ _ _ => by simp [helperOTNetStep, kernelState, h1, hr2s])
            { hs with
              r2s_spec := fun _ => ⟨d, rfl, fun _ h => absurd h0 h, fun h => absurd h1 h⟩
              s2r_spec := fun h => absurd h (by simp [hs2r])
              pre_r2s_choice := fun _ h => absurd h (by simp), s2r_implies_r2s := fun _ => rfl }
        · have hnone : sF.receiverChoice = none := hs.pre_r2s_choice h1 hr2s
          simp only [realStep, idealStep, helperOTSimHandle, h1, hr2s, h0, decide_true,
            Bool.not_false, Bool.and_self, not_false_eq_true, ↓reduceIte, routedPure_inl, fotInput,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, Fin.reduceEq, hnone,
            Option.isNone_none, PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
          refine kernel_step_pure C _ _ (by simp [kernelTauPMF, h1])
            (by simp [kernelPairPMF, h0, h1, hs2r])
            (fun _ _ _ _ => by simp [helperOTNetStep, kernelState, h1, hr2s]) ?_
          dsimp only
          exact { hs with
            r2s_spec := fun _ => ⟨d, rfl, fun _ _ => rfl, fun h => absurd h1 h⟩
            s2r_spec := fun h => absurd h (by simp [hs2r])
            pre_r2s_choice := fun _ h => absurd h (by simp), s2r_implies_r2s := fun _ => rfl }
      · exact hidle _ .ack (by simp [helperOTSimHandle, hc]) fun _ _ =>
          by simp [helperOTNetStep, kernelState, hc]
    | corruptS2R c =>
      by_cases hc : ((0 : Fin 3) ∈ C && !sS.s2rDelivered && sS.r2sDelivered && !sS.aborted) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
        obtain ⟨⟨⟨h0, hs2r⟩, hr2s⟩, hab⟩ := hc
        obtain ⟨d, hd, -, h11⟩ := hs.r2s_spec hr2s
        by_cases h1 : (1 : Fin 3) ∈ C
        · exact kernel_step_netPure C (.corruptS2R c)
            { sS with s2rDelivered := true, sentCipher := some c } .ack
            (by simp [helperOTSimHandle, h0, hs2r, hr2s, hab, h1]) rfl (by simp [kernelPairPMF, h0])
            (fun _ _ _ _ => by simp [helperOTNetStep, kernelState, h0, hs2r, hr2s, hab])
            { hs with
              delivered_eq := by simpa [h0, h1] using hs.delivered_eq
              s2r_spec := fun _ => ⟨d, c, hd, rfl, fun _ h => absurd h1 h, fun h => absurd h0 h⟩
              pre_s2r_msgs := fun _ h => absurd h (by simp), s2r_implies_r2s := fun _ => hr2s }
        · have hnone : sF.senderMsgs = none := hs.pre_s2r_msgs h0 hs2r
          have hrc : sF.receiverChoice.isSome = true := h11 h1
          have habF : sF.aborted = false := hs.aborted_eq ▸ hab
          simp only [realStep, idealStep, helperOTSimHandle, h0, hs2r, hr2s, hab, h1, decide_true,
            Bool.not_false, Bool.and_self, not_false_eq_true, hd, ↓reduceIte, routedPure_inl,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, fotInput, hnone,
            Option.isNone_none, PMF.pure_bind, routedPure_inr, fotBack, Option.isSome_some, hrc,
            habF, ProbOracleComp.runWith_pure, PMF.pure_map]
          refine kernel_step_pure C _ _ (by simp [kernelTauPMF, hd, hr2s])
            (by simp [kernelPairPMF, h0]) (fun _ _ _ _ => by
              simp [helperOTNetStep, kernelState, h0, hs2r, hr2s, hab, hd])
            { aborted_eq := rfl, delivered_eq := by simp [h0, h1]
              r2s_spec := fun _ => ⟨d, rfl, fun h => absurd h h1, fun _ => hrc⟩
              s2r_spec := fun _ => ⟨d, c, rfl, rfl, fun _ _ => rfl, fun h => absurd h0 h⟩
              pre_r2s_choice := fun h => absurd h h1
              pre_s2r_msgs := fun _ h => absurd h (by simp), s2r_implies_r2s := fun _ => rfl }
      · exact hidle _ .ack (by simp [helperOTSimHandle, hc]) fun _ _ =>
          by simp [helperOTNetStep, kernelState, hc]
    | abort =>
      by_cases hs2r : sS.s2rDelivered = true
      · exact hidle _ .ack (by simp [helperOTSimHandle, hs2r]) fun _ _ =>
          by simp [helperOTNetStep, kernelState, hs2r]
      have hs2r' : sS.s2rDelivered = false := by simpa using hs2r
      have hdel : sF.delivered = false := by rw [hs.delivered_eq]; split_ifs <;> simp [hs2r']
      simp only [realStep, idealStep, helperOTSimHandle, hs2r', Bool.not_false, ↓reduceIte,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, routedPure_inr, fotBack, hdel,
        PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
      refine kernel_step_pure C _ _ rfl (by simp [kernelPairPMF, hs2r'])
        (fun _ _ _ _ => by simp [helperOTNetStep, kernelState, hs2r'])
        { hs with aborted_eq := rfl, delivered_eq := by simp, s2r_spec := nofun
                  pre_s2r_msgs := fun h _ => hs.pre_s2r_msgs h hs2r', s2r_implies_r2s := nofun }

end Step

/-! ### Positive realization theorems (`(2 : Fin 3) ∉ C`) -/

private theorem eval_init_ideal {M AdvQ AdvR : Type}
    (S : ExecAdversary 3 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply AdvQ AdvR)
    (C : Finset (Fin 3)) (κ : ℕ) :
    ProbComp.eval (execMachine (fot M).toProtocol S κ C).init =
      (ProbComp.eval (S κ C).init).map fun a => (a, ({ } : OTState M)) := by
  dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
    IdealFunctionality.toProtocol, fot]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, ← PMF.bind_pure_comp,
    Function.comp_def]

section Positive

variable {M : Type} [AddCommGroup M] [Fintype M]

/-- Initial states of the ideal execution satisfy `SimInv`: no channel has been delivered. -/
private theorem simInv_init (C : Finset (Fin 3)) (sS : HelperOTSimState M)
    (hsS : sS ∈ (ProbComp.eval (helperOTSimInit M C)).support) : SimInv C sS { } := by
  obtain ⟨p, t, rfl⟩ : ∃ p t, sS = ({ pair := p, tau := t } : HelperOTSimState M) := by
    unfold helperOTSimInit at hsS
    split_ifs at hsS <;> simp only [ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsS
    · obtain ⟨_, _, _, _, t, _, rfl⟩ := hsS
      exact ⟨_, t, rfl⟩
    · obtain ⟨_, _, _, _, rfl⟩ := hsS
      exact ⟨_, _, rfl⟩
    · obtain ⟨t, _, _, _, rfl⟩ := hsS
      exact ⟨_, t, rfl⟩
    · exact ⟨_, _, hsS⟩
  exact { aborted_eq := rfl, delivered_eq := by split_ifs <;> rfl
          r2s_spec := nofun, s2r_spec := nofun, pre_r2s_choice := fun _ _ => rfl
          pre_s2r_msgs := fun _ _ => rfl, s2r_implies_r2s := nofun }

/-- The kernel carries the initial law of the simulator to that of the real execution. -/
private theorem helperKernel_init_eq (C : Finset (Fin 3)) (h2 : (2 : Fin 3) ∉ C) (κ : ℕ) :
    ProbComp.eval (corruptRouter C (helperOTProtocol M κ C)).init =
      (ProbComp.eval (helperOTSimInit M C)).bind fun sS => helperKernel C (sS, { }) := by
  dsimp only [corruptRouter, helperOTProtocol, helperOTSimInit]
  by_cases h0 : (0 : Fin 3) ∈ C <;> by_cases h1 : (1 : Fin 3) ∈ C <;>
    simp only [h0, h1, h2, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind, helperKernel, kernelTauPMF,
      kernelPairPMF, kernelState, ite_self, Bool.false_eq_true, ← PMF.bind_pure_comp,
      Function.comp_def]
  · pmf_hoist (PMF.uniformOfFintype Bool)
    refine congrArg (PMF.bind (PMF.uniformOfFintype Bool)) (funext fun tau => ?_)
    cases tau <;> simp only [Bool.false_eq_true, ↓reduceIte]; pmf_swap
  · pmf_swap

end Positive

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
  refine Machine.eval_run_eq_of_kernel (corruptRouter C (helperOTProtocol M κ C))
    (execMachine (fot M).toProtocol (helperOTSim M) κ C)
    (fun s : HelperOTSimState M × OTState M => SimInv C s.fst s.snd) (helperKernel C)
    (fun q s hs => ?_) (fun q s hs y hy => ?_) ?_ ?_ (Z κ z)
  · exact (congrArg (PMF.bind (helperKernel C s))
        (funext fun s₁ => closeEval_real C κ q s₁)).trans
      ((closeEval_ideal C κ q s.fst s.snd).symm ▸ (helperKernel_step C h2 q s.fst s.snd hs).left)
  · exact (helperKernel_step C h2 q s.fst s.snd hs).right y
      (closeEval_ideal C κ q s.fst s.snd ▸ hy)
  · rw [helperKernel_init_eq C h2 κ, eval_init_ideal (helperOTSim M)]
    erw [PMF.bind_map]
    rfl
  · rw [eval_init_ideal (helperOTSim M)]
    intro s hs
    obtain ⟨sS, hsS, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    exact simInv_init C sS hsS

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
        ∀ (Z : Environment 3 (OTInput M) (OTOutput M) AdvQ AdvR) (κ : ℕ) (z : List Bool),
          advantage (helperOTProtocol M) (fot M).toProtocol A S C Z κ z = 0 := by
  have h5 : (4 : Polynomial ℕ) + 1 = 5 := by exact_mod_cast (rfl : 4 + 1 = 5)
  refine ⟨compSim (helperOTSim M) A, pA * 5 + 4, ?_, ?_, fun C h2 Z κ z => ?_⟩
  · simpa [h5] using compSim_polyBounded (helperOTSim_polyBounded M) hA
  · simpa [compSimPoly, h5] using simPolyBound_compSim (4 : Polynomial ℕ) pA
  · rw [advantage_compSim, advantage,
      eval_exec_helperOT_dummy_eq M C h2 (absorbAdversary C A Z) κ z]
    exact Game.advantage_self _

/-! ### Corrupted-helper boundary impossibility (`C = {2}`) -/

/-- Network part of `corruptHelperEnv`: the corrupted helper `2` injects the masks `(0, 0)` and
the token `τ* = false`, and `deliverR2S` exposes `d = xor σ τ* = σ` on the public `1 → 0`
channel. -/
@[expose] noncomputable def corruptHelperTail (M : Type) [AddCommGroup M] :
    ProbOracleComp (netSpec (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M))) Bool := do
  let _ ← queryNet (.inr (.corruptH2S ⟨0, 0⟩))
  let _ ← queryNet (.inr (.corruptH2R ⟨false, 0⟩))
  match ← queryNet (.inr .deliverR2S) with
  | .inr (.bitMsg (some d)) => return d
  | _ => return false

/-- Distinguishing environment for corrupted helper `C = {2}`: sender `0` sends `(0, 0)`,
receiver `1` chooses `b : Bool`, and the corrupted helper then runs `corruptHelperTail`. -/
@[expose] noncomputable def corruptHelperEnv (M : Type) [AddCommGroup M] (b : Bool) :
    Environment 3 (OTInput M) (OTOutput M)
      (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M)) := fun _ _ => do
  let _ ← queryParty 0 (.send ⟨0, 0⟩)
  let _ ← queryParty 1 (.choose b)
  liftNet (corruptHelperTail M)

private theorem corruptHelperEnv_polyBounded (M : Type) [AddCommGroup M] (b : Bool) :
    (corruptHelperEnv M b).PolyBounded 5 := fun _ _ => by
  rw [Polynomial.eval_ofNat]
  dsimp only [corruptHelperEnv, corruptHelperTail, queryParty, queryNet, ProbOracleComp.query]
  refine isQB_bind (n := 4) (OracleComp.IsCostBounded.query _) (fun _ => ?_) (by decide)
  refine isQB_bind (n := 3) (OracleComp.IsCostBounded.query _) (fun _ => ?_) (by decide)
  refine Machine.isQueryBounded_liftRightProgram _ ?_
  refine isQB_bind (n := 2) (OracleComp.IsCostBounded.query _) (fun _ => ?_) (by decide)
  refine isQB_bind (n := 1) (OracleComp.IsCostBounded.query _) (fun _ => ?_) (by decide)
  refine isQB_bind (n := 0) (OracleComp.IsCostBounded.query _) (fun r => ?_) (by decide)
  rcases r with _ | (_ | _ | _ | ⟨_ | _⟩ | _) <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem eval_exec_real_corruptHelperEnv (M : Type) [AddCommGroup M] [Fintype M]
    (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec (helperOTProtocol M) (dummyAdversary 3 _ _) {2}
      (corruptHelperEnv M b) κ z).eval = PMF.pure b := by
  rw [exec_dummyAdversary]
  simp only [Machine.run, Machine.link, corruptHelperEnv, corruptHelperTail, queryParty, queryNet,
    liftNet, Machine.liftRightProgram_bind, Machine.liftRightProgram_query, Machine.runFrom_bind,
    Machine.runFrom_query, Machine.closeProgram_bind, Machine.closeProgram_sample,
    Machine.closeProgram_map, ProbComp.eval_bind, ProbComp.eval_map]
  dsimp only [corruptRouter, routeNet, helperOTProtocol]
  simp only [Finset.mem_singleton, Fin.reduceEq, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind,
    StateT.run_map]
  dsimp only [helperOTPartyStep, helperOTNetStep, HelperOTState.effectiveToken, StateT.run]
  simp only [Finset.mem_singleton, Fin.reduceEq, Option.isNone_none, decide_true, decide_false,
    ↓reduceIte, Bool.true_and, Bool.false_or, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    Bool.xor_false, map_pure, Machine.liftRightProgram_pure, Machine.runFrom_pure,
    Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map]

/-- The routed network port of `fot` seen by a corrupted helper (`C = {2}`) once receiver `1` has
chosen: it never depends on the choice bit. -/
private def fotHelperView (M : Type) :
    Machine OracleSpec.empty
      (netSpec (RoutedNetQ 3 (OTInput M) OTBackdoor) (RoutedNetR (OTOutput M) OTBackdoorReply))
    where
  State := OTSenderViewState M
  init := pure ⟨none, false, false⟩
  handle q st :=
    pure <| match q with
      | .inl _ => (.inl none, st)
      | .inr .query =>
        (.inr (.status ⟨st.senderMsgs.isSome, true, st.delivered, st.aborted⟩), st)
      | .inr .deliver =>
        if st.senderMsgs.isSome && !st.aborted then (.inr .ack, { st with delivered := true })
        else (.inr .ack, st)
      | .inr .abort =>
        if !st.delivered then (.inr .ack, { st with aborted := true }) else (.inr .ack, st)

/-- The state of `fot` with view `st` once receiver `1` has chosen `b`. -/
private def fotHelperEmbed {M : Type} (b : Bool) (st : OTSenderViewState M) : OTState M :=
  { senderMsgs := st.senderMsgs, receiverChoice := some b, delivered := st.delivered,
    aborted := st.aborted }

/-- **Receiver privacy against a corrupted helper:** with `C = {2}` and receiver `1` having chosen
`b`, every network-port program run against `fot` factors through `fotHelperView`, which is
independent of `b`. -/
private theorem runFrom_fot_corruptHelper {M α : Type} (κ : ℕ) (b : Bool)
    (program : ProbOracleComp
      (netSpec (RoutedNetQ 3 (OTInput M) OTBackdoor) (RoutedNetR (OTOutput M) OTBackdoorReply)) α)
    (st : OTSenderViewState M) :
    (corruptRouter ({2} : Finset (Fin 3)) ((fot M).toProtocol κ {2})).runFrom (liftNet program)
        (fotHelperEmbed b st) =
      Prod.map _root_.id (fotHelperEmbed b) <$> (fotHelperView M).runFrom program st := by
  refine runFrom_liftNet_map_state (corruptRouter ({2} : Finset (Fin 3)) ((fot M).toProtocol κ {2}))
    (fotHelperView M) (fotHelperEmbed (M := M) b) (fun q st => ?_) program st
  rcases q with ⟨i, x⟩ | bq
  · fin_cases i <;> cases x <;> rcases st with ⟨_ | msgs, _ | _, _ | _⟩ <;> rfl
  · cases bq <;> rcases st with ⟨_ | msgs, _ | _, _ | _⟩ <;> rfl

/-- In the ideal world with `C = {2}`, the output of `corruptHelperEnv M b` is independent of
`b`. -/
private theorem eval_exec_ideal_corruptHelperEnv_eq (M : Type) [AddCommGroup M]
    (S : ExecAdversary 3 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply
      (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M)))
    (κ : ℕ) (z : List Bool) :
    (exec (fot M).toProtocol S {2} (corruptHelperEnv M false) κ z).eval =
      (exec (fot M).toProtocol S {2} (corruptHelperEnv M true) κ z).eval := by
  have hrun b (sS : (S κ {2}).State) :
      (execMachine (fot M).toProtocol S κ {2}).runFrom (corruptHelperEnv M b κ z) (sS, { }) =
        (fun x => (x.fst.fst, (x.fst.snd, fotHelperEmbed b x.snd))) <$> (fotHelperView M).runFrom
          ((S κ {2}).runFrom (corruptHelperTail M) sS) ⟨some ⟨0, 0⟩, false, false⟩ := by
    refine (Machine.runFrom_comp (liftAdversary (S κ {2}))
      (corruptRouter {2} ((fot M).toProtocol κ {2})) (liftNet (corruptHelperTail M)) sS
      (fotHelperEmbed b ⟨some ⟨0, 0⟩, false, false⟩)).trans ?_
    rw [Machine.runFrom_liftRight_liftRightProgram]
    erw [runFrom_fot_corruptHelper, Functor.map_map]
    rfl
  have heval b : (exec (fot M).toProtocol S {2} (corruptHelperEnv M b) κ z).eval =
      (ProbComp.eval (S κ {2}).init).bind fun sS =>
        (ProbComp.eval (Machine.closeProgram ((fotHelperView M).runFrom
          ((S κ {2}).runFrom (corruptHelperTail M) sS) ⟨some ⟨0, 0⟩, false, false⟩))).map
          fun x => x.fst.fst := by
    simp only [exec, Machine.run, Machine.link, Machine.closeProgram_bind,
      Machine.closeProgram_sample, ProbComp.eval_bind, Machine.closeProgram_map, ProbComp.eval_map,
      eval_init_ideal S]
    erw [PMF.bind_map]
    refine congrArg _ (_root_.funext fun sS => ?_)
    change PMF.map Prod.fst (ProbComp.eval (Machine.closeProgram
      ((execMachine (fot M).toProtocol S κ {2}).runFrom (corruptHelperEnv M b κ z) (sS, { })))) = _
    rw [hrun]
    erw [Machine.closeProgram_map, ProbComp.eval_map, PMF.map_comp]
    rfl
  rw [heval, heval]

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
  simp only [advantage, eval_exec_real_corruptHelperEnv, eval_exec_ideal_corruptHelperEnv_eq]
  rw [Game.advantage_comm (PMF.pure true)]
  have h01 : Game.advantage (PMF.pure false) (PMF.pure true) = 1 := by
    rw [Game.advantage_comm, Game.advantage_pure_false]
    simp [Game.succProbability, PMF.pure_apply]
  exact h01 ▸ Game.advantage_triangle _ _ _

/-- `helperOTProtocol M` does **not** UC-realize `HelperOT.fot M` across arbitrary corruptions
`C : Finset (Fin 3)` (specifically failing at `C = {2}`). -/
theorem not_realizes_helperOT (M : Type) [AddCommGroup M] [Fintype M] :
    ¬ Realizes (helperOTProtocol M) (fot M) := by
  intro hreal
  obtain ⟨S, pS, _, hadv⟩ := hreal _ _ (dummyAdversary 3 _ _) 1 (dummyAdversary_polyBounded 3 _ _)
  obtain ⟨ν, hν, hbound⟩ := hadv 5
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((hν 0).eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ≥0) < 1 / 2)))
  have hN' : ν N < (1 / 2 : ℝ≥0) := by simpa using hN N (le_refl N)
  exact lt_irrefl (1 : ℝ≥0) (lt_of_le_of_lt (le_trans (helperOT_not_realizes_corruptHelper M S N [])
    (add_le_add (hbound {2} (corruptHelperEnv M false) (corruptHelperEnv_polyBounded M false) N [])
      (hbound {2} (corruptHelperEnv M true) (corruptHelperEnv_polyBounded M true) N [])))
    ((by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1) ▸ add_lt_add hN' hN'))

end Cslib.Crypto.Protocols.UC.HelperOT
