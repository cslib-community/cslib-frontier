/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.Functionality.DuplexChannel
public import CslibFrontier.Crypto.Protocols.UC.Functionality.KeyExchange
import CslibFrontier.Languages.Probabilistic.QueryCount.Support

/-!
# Sampled-setup UC Diffie–Hellman key exchange: definitions and call budgets

This module defines the ideal functionality, hybrid protocol, composed real-world protocol, and
dummy-adversary simulator for two-party Diffie–Hellman key exchange over a two-direction
authenticated channel (`fauthDuplex`) with a **sampled group setup** `gen : ℕ → ProbComp F.Desc`
over a `DecodablePrimeOrderGroupFamily` `F`.

Sampling `d ← gen κ` at initialization (rather than fixing a deterministic sequence `desc : ℕ →
F.Desc`) matches `PrimeOrderGroupFamily.DDH (fun n => (gen n).eval)` and avoids the fixed-parameter
DDH vacuity where constant setups fail DDH. The parameter-free duplex channel
`fauthDuplex (fun _ _ => true)` carries arbitrary bit-strings; each honest party validates the
received peer share against `F.isElem (d, w)` (equivalently `F.decode d w`) before computing the
shared Diffie–Hellman key.

This is an original construction of this library adapted from Canetti and Krawczyk (*Universally
Composable Notions of Key Exchange and Secure Channels*, 2002) and [KatzLindell2020],
Construction 11.2, for the static-corruption pull-based execution model of
`CslibFrontier/Crypto/Protocols/UC/Execution.lean`. It is not a literal transcription of either
source. Key conventions:

* *Sampled setup.* Both `fkeGroup F gen` and `dhProtocol F gen` draw `d ← gen κ` at `init` and
  expose `d` on the party port (`KeGroupInput.params`) and network/backdoor port (`some d` on
  `dhProtocol`'s own network port, and `KeGroupStatus.desc` on `fkeGroup`'s backdoor).
* *Fair-coin exponent sampling.* Honest parties and the simulator draw exponents via
  `PrimeOrderGroupFamily.sampleExp` (stored reduced modulo `F.order d`), while `fkeGroup` draws an
  exact uniform group key `uniformKey F d` when `C = ∅`.
* *Lazy simulator exponent draw.* Because `dhSim F` receives `d` only when querying `fkeGroup`'s
  backdoor, it draws its pair of exponents on its first duplex-channel activation after observing
  `d`, keeping `dhSim F` independent of `gen`.
* *Scope of call budgets.* `fkeGroup_polyBounded`, `dhProtocol_polyBounded`, and
  `dhSim_polyBounded` count oracle calls and private samples only. Strict-PPT certificates and
  `Computational.EmulatesOn` under `F.DDH (fun n => (gen n).eval)` are deferred to a stacked PR
  (#6043); multi-session and adaptive-corruption extensions are tracked in #8377.

## Main definitions

* `Cslib.Crypto.Protocols.UC.uniformKey`, `Cslib.Crypto.Protocols.UC.shareWord`,
  `Cslib.Crypto.Protocols.UC.deriveKey`: group-element key sampling, public-share encoding, and
  validated Diffie–Hellman key derivation.
* `Cslib.Crypto.Protocols.UC.KeGroupInput`, `Cslib.Crypto.Protocols.UC.KeGroupStatus`,
  `Cslib.Crypto.Protocols.UC.KeGroupState`, `Cslib.Crypto.Protocols.UC.fkeGroup`: sampled-setup
  ideal key exchange functionality.
* `Cslib.Crypto.Protocols.UC.DhState`, `Cslib.Crypto.Protocols.UC.dhProtocol`,
  `Cslib.Crypto.Protocols.UC.dhReal`: the Diffie–Hellman hybrid protocol and its composition with
  `fauthDuplex (fun _ _ => true)` via `UC.compose`.
* `Cslib.Crypto.Protocols.UC.DhExps`, `Cslib.Crypto.Protocols.UC.DhSimState`,
  `Cslib.Crypto.Protocols.UC.dhSim`: the dummy-adversary simulator.

## Main results

* `Cslib.Crypto.Protocols.UC.fkeGroup_polyBounded`,
  `Cslib.Crypto.Protocols.UC.dhProtocol_polyBounded`,
  `Cslib.Crypto.Protocols.UC.dhSim_polyBounded`: call-count bounds in the call-bounded model.

## References

* R. Canetti, H. Krawczyk, *Universally Composable Notions of Key Exchange and Secure Channels*,
  2002: two-party UC key exchange over authenticated channels.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: the UC framework.
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Construction 11.2: Diffie–Hellman key exchange with sampled group parameters.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Group-word helpers -/

/-- Sample an exact uniform element of `F.Carrier d` encoded as a bit-string via `F.encode d`. -/
noncomputable def uniformKey (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    ProbComp (List Bool) := do
  let c ← ProbComp.uniform (ZMod (F.order d))
  return F.encode d (c • F.generator d)

/-- Encoded Diffie–Hellman public share corresponding to exponent `x` in group `d`. -/
def shareWord (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (x : ℕ) : List Bool :=
  F.smul (d, x, F.encode d (F.generator d))

/-- Validated Diffie–Hellman key derivation on word `w`: returns `some (F.smul (d, e, w))` when
`w` is a canonical encoding of an element of `F.Carrier d`, and `none` otherwise. -/
def deriveKey (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (e : ℕ) (w : List Bool) :
    Option (List Bool) :=
  if F.isElem (d, w) then some (F.smul (d, e, w)) else none

/-- `shareWord` encodes `(x : ZMod (F.order d)) • F.generator d`. -/
theorem shareWord_eq_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (x : ℕ) :
    shareWord F d x = F.encode d ((x : ZMod (F.order d)) • F.generator d) :=
  F.smul_encode d x (F.generator d)

/-- Reducing an exponent modulo `F.order d` does not change `shareWord`. -/
@[simp] theorem shareWord_mod (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (x : ℕ) :
    shareWord F d (x % F.order d) = shareWord F d x := by
  simp only [shareWord_eq_encode, ZMod.natCast_mod]

/-- `deriveKey` agrees with decoding `w` via `F.decode d`, scaling by `e`, and re-encoding. -/
theorem deriveKey_eq_decode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (e : ℕ)
    (w : List Bool) :
    deriveKey F d e w =
      (F.decode d w).map fun peer => F.encode d ((e : ZMod (F.order d)) • peer) := by
  cases hdec : F.decode d w with
  | none =>
    simp only [deriveKey, DecodablePrimeOrderGroupFamily.isElem, hdec]
    rfl
  | some peer =>
    have hw : w = F.encode d peer := F.encode_eq_of_decode_eq_some hdec
    subst hw
    simp only [deriveKey, F.isElem_encode, ↓reduceIte, F.smul_encode, Option.map_some]

/-- Reducing an exponent modulo `F.order d` does not change `deriveKey`. -/
@[simp] theorem deriveKey_mod (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (e : ℕ)
    (w : List Bool) : deriveKey F d (e % F.order d) w = deriveKey F d e w := by
  simp only [deriveKey_eq_decode, ZMod.natCast_mod]

/-- Every key returned by `deriveKey` is a valid encoded element of `F.Carrier d`. -/
theorem isElem_of_deriveKey_eq_some (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (e : ℕ)
    {w k : List Bool} (hk : deriveKey F d e w = some k) : F.isElem (d, k) = true := by
  rw [deriveKey_eq_decode] at hk
  rcases Option.map_eq_some_iff.mp hk with ⟨peer, -, rfl⟩
  exact F.isElem_encode d _

/-- Deriving a key with exponent `e₁` from the peer's public share for `e₂` encodes
`((e₁ : ZMod q) * e₂) • g`. -/
theorem deriveKey_shareWord (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (e₁ e₂ : ℕ) :
    deriveKey F d e₁ (shareWord F d e₂) =
      some (F.encode d (((e₁ : ZMod (F.order d)) * (e₂ : ZMod (F.order d))) • F.generator d)) := by
  rw [deriveKey_eq_decode, shareWord_eq_encode, F.decode_encode, Option.map_some, smul_smul]

/-! ### Sampled-setup ideal key exchange `fkeGroup` -/

/-- Party inputs to `fkeGroup` and `dhProtocol`: observe the sampled group description (`params`),
or initiate/poll the key exchange (`key`). -/
inductive KeGroupInput : Type
  /-- Read the sampled public group description `d` without recording a key request. -/
  | params
  /-- Record a key request (sending the party's share on first call) and poll for the key. -/
  | key
  deriving DecidableEq, Repr

/-- Backdoor reply of `fkeGroup`: the sampled group description together with both parties' key
request flags. -/
structure KeGroupStatus (F : DecodablePrimeOrderGroupFamily) : Type where
  /-- The group description sampled at initialization. -/
  desc : F.Desc
  /-- Whether party `0` has issued `KeGroupInput.key`. -/
  req0 : Bool
  /-- Whether party `1` has issued `KeGroupInput.key`. -/
  req1 : Bool

/-- Whether party `i` has requested a key according to status `st`. -/
def KeGroupStatus.req {F : DecodablePrimeOrderGroupFamily} (st : KeGroupStatus F) (i : Fin 2) :
    Bool :=
  if i = 0 then st.req0 else st.req1

/-- State of the sampled-setup ideal key exchange `fkeGroup`. -/
structure KeGroupState (F : DecodablePrimeOrderGroupFamily) : Type where
  /-- The group description sampled at initialization. -/
  desc : F.Desc
  /-- Whether at least one party is corrupted (allowing `setKey`). -/
  external : Bool
  /-- The session key word, once fixed. -/
  key : Option (List Bool)
  /-- Whether party `0` has issued `KeGroupInput.key`. -/
  req0 : Bool := false
  /-- Whether party `1` has issued `KeGroupInput.key`. -/
  req1 : Bool := false
  /-- Whether party `0` may obtain the key. -/
  out0 : Bool := false
  /-- Whether party `1` may obtain the key. -/
  out1 : Bool := false

/-- Whether party `i` has requested a key in `KeGroupState`. -/
def KeGroupState.req {F : DecodablePrimeOrderGroupFamily} (s : KeGroupState F) (i : Fin 2) :
    Bool :=
  if i = 0 then s.req0 else s.req1

/-- Record that party `i` has requested a key. -/
def KeGroupState.setReq {F : DecodablePrimeOrderGroupFamily} (s : KeGroupState F) (i : Fin 2) :
    KeGroupState F :=
  if i = 0 then { s with req0 := true } else { s with req1 := true }

/-- Whether party `i` may obtain the key in `KeGroupState`. -/
def KeGroupState.out {F : DecodablePrimeOrderGroupFamily} (s : KeGroupState F) (i : Fin 2) :
    Bool :=
  if i = 0 then s.out0 else s.out1

/-- Allow party `i` to obtain the key. -/
def KeGroupState.setOut {F : DecodablePrimeOrderGroupFamily} (s : KeGroupState F) (i : Fin 2) :
    KeGroupState F :=
  if i = 0 then { s with out0 := true } else { s with out1 := true }

/-- The status summary returned on every backdoor query of `fkeGroup`. -/
def KeGroupState.toStatus {F : DecodablePrimeOrderGroupFamily} (s : KeGroupState F) :
    KeGroupStatus F :=
  { desc := s.desc, req0 := s.req0, req1 := s.req1 }

/-- Pure step of `fkeGroup` on input `x` of party `i`. -/
def KeGroupState.input {F : DecodablePrimeOrderGroupFamily} (i : Fin 2) (x : KeGroupInput)
    (s : KeGroupState F) : Option (F.Desc ⊕ List Bool) × KeGroupState F :=
  match x with
  | .params => (some (.inl s.desc), s)
  | .key =>
    let s₁ := s.setReq i
    (if s₁.out i then Sum.inr <$> s₁.key else none, s₁)

/-- Pure step of `fkeGroup` on backdoor query `q : KeBackdoor`. Reuses `KeBackdoor` from
`CslibFrontier/Crypto/Protocols/UC/Functionality/KeyExchange.lean`; `setKey k` accepts `k` once
when `s.external` holds and `F.isElem (s.desc, k)` is true. -/
def KeGroupState.backdoor (F : DecodablePrimeOrderGroupFamily) (q : KeBackdoor)
    (s : KeGroupState F) : KeGroupStatus F × KeGroupState F :=
  let s₁ : KeGroupState F := match q with
    | .status => s
    | .deliver i => if s.key.isSome then s.setOut i else s
    | .setKey k =>
      if s.external && s.key.isNone && F.isElem (s.desc, k) then { s with key := some k } else s
  (s₁.toStatus, s₁)

/-- Two-party ideal key exchange with sampled group parameters `gen : ℕ → ProbComp F.Desc`. At
initialization it draws `d ← gen κ`; if `C = ∅` it also draws an exact uniform group element via
`uniformKey F d`, otherwise the adversary may set a valid encoded element (`F.isElem (d, k)`) once
via `KeBackdoor.setKey`. Both parties (`KeGroupInput.params`) and the adversary/simulator (via
`KeGroupStatus.desc` on every backdoor reply) can observe `d`.

This is an original construction of this library adapted from Canetti and Krawczyk (2002) and
`Cslib.Crypto.Protocols.UC.fke`, not a transcription of a published definition. -/
noncomputable def fkeGroup (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) :
    IdealFunctionality 2 KeGroupInput (F.Desc ⊕ List Bool) KeBackdoor (KeGroupStatus F) where
  State := KeGroupState F
  init κ C := do
    let d ← gen κ
    if C = ∅ then
      let k ← uniformKey F d
      return { desc := d, external := false, key := some k }
    else
      return { desc := d, external := true, key := none }
  onInput i x s := pure (KeGroupState.input i x s)
  onBackdoor q s := pure (KeGroupState.backdoor F q s)

/-! ### Diffie–Hellman protocol over `fauthDuplex` -/

/-- Network query type of `dhReal`: read the sampled group parameters (`Sum.inl ()`), or send a
corruption-routed query to the `fauthDuplex` subroutine (`Sum.inr q`). -/
abbrev DhNetQ : Type := Unit ⊕ RoutedNetQ 2 AuthInput DuplexBackdoor

/-- Network reply type of `dhReal`. Wrapping `F.Desc` in `Option` keeps the simulator total
without assuming `Inhabited F.Desc`. -/
abbrev DhNetR (F : DecodablePrimeOrderGroupFamily) : Type :=
  Option F.Desc ⊕ RoutedNetR (List Bool) (Option (List Bool))

/-- Corruption-routed network queries exposed by `dhReal`. -/
abbrev DhRealQ : Type := RoutedNetQ 2 KeGroupInput DhNetQ

/-- Corruption-routed network replies exposed by `dhReal`. -/
abbrev DhRealR (F : DecodablePrimeOrderGroupFamily) : Type :=
  RoutedNetR (F.Desc ⊕ List Bool) (DhNetR F)

/-- Corruption-routed network queries of `fkeGroup`. -/
abbrev KeGroupNetQ : Type := RoutedNetQ 2 KeGroupInput KeBackdoor

/-- Corruption-routed network replies of `fkeGroup`. -/
abbrev KeGroupNetR (F : DecodablePrimeOrderGroupFamily) : Type :=
  RoutedNetR (F.Desc ⊕ List Bool) (KeGroupStatus F)

/-- A pair of private Diffie–Hellman exponents, one per party. -/
structure DhExps : Type where
  /-- Party `0`'s exponent. -/
  exp0 : ℕ
  /-- Party `1`'s exponent. -/
  exp1 : ℕ
  deriving DecidableEq, Repr

/-- Select party `i`'s exponent from `DhExps`. -/
def DhExps.get (e : DhExps) (i : Fin 2) : ℕ :=
  if i = 0 then e.exp0 else e.exp1

/-- State of the Diffie–Hellman hybrid protocol `dhProtocol`. -/
structure DhState (F : DecodablePrimeOrderGroupFamily) : Type where
  /-- The group description sampled at session initialization. -/
  desc : F.Desc
  /-- Both parties' private exponents (reduced modulo `F.order desc` at initialization). -/
  exps : DhExps
  /-- Whether party `0` has already submitted its public share to `fauthDuplex`. -/
  started0 : Bool := false
  /-- Whether party `1` has already submitted its public share to `fauthDuplex`. -/
  started1 : Bool := false

/-- Whether party `i` has already submitted its public share. -/
def DhState.started {F : DecodablePrimeOrderGroupFamily} (s : DhState F) (i : Fin 2) : Bool :=
  if i = 0 then s.started0 else s.started1

/-- Mark party `i` as having submitted its public share. -/
def DhState.setStarted {F : DecodablePrimeOrderGroupFamily} (s : DhState F) (i : Fin 2) :
    DhState F :=
  if i = 0 then { s with started0 := true } else { s with started1 := true }

/-- Two-party Diffie–Hellman hybrid protocol over an authenticated duplex channel
(`fauthDuplex (fun _ _ => true)`), using sampled group parameters `d ← gen κ` and fair-coin
exponents from `PrimeOrderGroupFamily.sampleExp`.

Corrupted parties run no protocol code (`none`). Honest party `i` returns `some (.inl d)` on
`KeGroupInput.params`; on `KeGroupInput.key`, it submits `shareWord F d (s.exps.get i)` on its
first activation, polls its peer's slot, validates the received word via `deriveKey` (i.e.,
`F.isElem (d, w)` / `F.decode d w`), and returns `Sum.inr k` once a valid peer share has been
released. The protocol's own network port returns `some d`. -/
noncomputable def dhProtocol (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) :
    HybridProtocol 2 KeGroupInput (F.Desc ⊕ List Bool) Unit (Option F.Desc) AuthInput (List Bool) :=
  fun κ C =>
    { State := DhState F
      init := do
        let d ← gen κ
        let x0 ← F.sampleExp κ d
        let x1 ← F.sampleExp κ d
        return {
          desc := d
          exps := { exp0 := x0 % F.order d, exp1 := x1 % F.order d } }
      handle
        | .inl (i, x) => fun s =>
            if i ∈ C then pure ((none : Option (F.Desc ⊕ List Bool)), s)
            else match x with
              | .params => pure (some (.inl s.desc), s)
              | .key =>
                let e := s.exps.get i
                if !s.started i then do
                  let _ ← ProbOracleComp.query (spec := partySpec 2 AuthInput (List Bool))
                    (i, .send (shareWord F s.desc e))
                  let r ← ProbOracleComp.query (spec := partySpec 2 AuthInput (List Bool))
                    (i, .recv)
                  pure (Sum.inr <$> r.bind (deriveKey F s.desc e), s.setStarted i)
                else do
                  let r ← ProbOracleComp.query (spec := partySpec 2 AuthInput (List Bool))
                    (i, .recv)
                  pure (Sum.inr <$> r.bind (deriveKey F s.desc e), s)
        | .inr () => fun s => pure (some s.desc, s) }

/-- The real-world Diffie–Hellman protocol obtained by composing `dhProtocol F gen` with the
parameter-free two-direction authenticated channel `fauthDuplex (fun _ _ => true)`. -/
noncomputable abbrev dhReal (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) :
    Protocol 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) :=
  compose (dhProtocol F gen) (fauthDuplex fun _ _ => true).toProtocol

/-! ### Dummy-adversary simulator `dhSim` -/

/-- State of `dhSim`: lazily sampled exponents (drawn once upon the first duplex-channel query
after learning `d` from `fkeGroup`) and a local copy of `fauthDuplex (fun _ _ => true)`. -/
structure DhSimState : Type where
  /-- The sampled private exponents, once drawn after observing `d`. -/
  exps : Option DhExps := none
  /-- Local copy of the two-direction authenticated channel. -/
  auth : DuplexState
  deriving DecidableEq, Repr

/-- Obtain reduced exponents modulo `F.order d`: reuse stored exponents if already sampled, else
draw both via `PrimeOrderGroupFamily.sampleExp`. -/
noncomputable def dhResolveExps (F : DecodablePrimeOrderGroupFamily) (κ : ℕ) (d : F.Desc) :
    Option DhExps → ProbComp DhExps
  | some e => pure { exp0 := e.exp0 % F.order d, exp1 := e.exp1 % F.order d }
  | none => do
    let x0 ← F.sampleExp κ d
    let x1 ← F.sampleExp κ d
    return { exp0 := x0 % F.order d, exp1 := x1 % F.order d }

/-- Populate any empty honest slot in `auth` whose party has requested a key in `st`. -/
def dhSyncAuth (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2)) (st : KeGroupStatus F)
    (e : DhExps) (auth : DuplexState) : DuplexState :=
  let syncOne (i : Fin 2) (a : DuplexState) : DuplexState :=
    if i ∉ C ∧ st.req i then
      a.set i ((a.get i).submit (fun _ => true) (shareWord F st.desc (e.get i)))
    else a
  syncOne 1 (syncOne 0 auth)

/-- Backdoor calls that synchronize `fkeGroup` with `auth`: for each honest party `j` whose peer's
slot `1 - j` is released, either set the derived key (when `1 - j ∈ C` submitted a valid group
element) and deliver to `j`, or deliver the ideal key to `j` (when both parties are honest). Every
call is idempotent, and at most two calls are emitted in total. -/
def dhFlushBackdoor (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2)) (d : F.Desc)
    (e : DhExps) (auth : DuplexState) : List KeBackdoor :=
  let forParty (j : Fin 2) : List KeBackdoor :=
    let i : Fin 2 := 1 - j
    let slot := auth.get i
    if j ∉ C ∧ slot.released then
      if i ∈ C then
        match slot.msg.bind (deriveKey F d (e.get j)) with
        | some k => [.setKey k, .deliver j]
        | none => []
      else [.deliver j]
    else []
  forParty 0 ++ forParty 1

/-- Issue a list of `KeBackdoor` queries on the routed network port of `fkeGroup`, discarding
replies. -/
def dhCallBackdoors (F : DecodablePrimeOrderGroupFamily) (qs : List KeBackdoor) :
    ProbOracleComp (netSpec KeGroupNetQ (KeGroupNetR F)) Unit :=
  qs.foldlM (fun _ q => (fun _ => ()) <$> queryNet (NetR := KeGroupNetR F) (.inr q)) ()

/-- Ideal-world dummy-adversary simulator for `dhReal` against `fkeGroup`: independent of the
parameter sampler `gen`. It reads the sampled description `d` and request flags from `fkeGroup`'s
backdoor, lazily draws exponents via `PrimeOrderGroupFamily.sampleExp` on its first duplex-channel
query, runs a local copy of `fauthDuplex (fun _ _ => true)`, and flushes valid corrupted shares to
`fkeGroup` via `KeBackdoor.setKey` and `KeBackdoor.deliver`. -/
noncomputable def dhSim (F : DecodablePrimeOrderGroupFamily) :
    Adversary 2 DhRealQ (DhRealR F) KeGroupNetQ (KeGroupNetR F) :=
  fun κ C =>
    { State := DhSimState
      init := pure { auth := { secParam := κ } }
      handle
        | .inl _ => fun s => pure (.inl none, s)
        | .inr (.inl ()) => fun s => do
            match ← queryNet (.inr .status) with
            | .inl _ => pure (.inr (.inl none), s)
            | .inr st => pure (.inr (.inl (some st.desc)), s)
        | .inr (.inr a) => fun s => do
            match ← queryNet (.inr .status) with
            | .inl _ => pure (.inr (.inr (.inl none)), s)
            | .inr st =>
              let e ← ProbOracleComp.sample (dhResolveExps F κ st.desc s.exps)
              let auth₁ := dhSyncAuth F C st e { s.auth with secParam := κ }
              let step := DuplexState.routed (fun _ _ => true) C a auth₁
              dhCallBackdoors F (dhFlushBackdoor F C st.desc e step.2)
              pure (.inr (.inr step.1), { exps := some e, auth := step.2 }) }

/-! ### Call-count bounds -/

private theorem isQueryBounded_uniform_zmod (q : ℕ) [NeZero q] :
    (ProbComp.uniform (ZMod q)).IsQueryBounded 1 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbComp.isQueryBounded_unifFin _)

private theorem isQueryBounded_sampleList (n : ℕ) : (BitString.sampleList n).IsQueryBounded n := by
  induction n with
  | zero => exact OracleComp.IsCostBounded.pure _ 0
  | succ n ih =>
    have hbit : (ProbComp.uniform Bool).IsQueryBounded 1 :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbComp.isQueryBounded_unifFin _)
    rw [BitString.sampleList, Nat.add_comm n 1]
    exact hbit.bind fun _ => ih.bind fun _ => OracleComp.IsCostBounded.pure _ 0

private theorem isQueryBounded_sampleExp (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (d : F.Desc) : (F.sampleExp κ d).IsQueryBounded (κ + (encNat (F.order d)).length) := by
  unfold PrimeOrderGroupFamily.sampleExp ProbComp.sampleModNat ProbComp.sampleBinaryNat
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr (isQueryBounded_sampleList _))

private theorem length_dhFlushBackdoor_le (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (e : DhExps) (auth : DuplexState) :
    (dhFlushBackdoor F C d e auth).length ≤ 2 := by
  have h10 : (1 : Fin 2) - 0 = 1 := rfl
  have h11 : (1 : Fin 2) - 1 = 0 := rfl
  unfold dhFlushBackdoor
  rw [List.length_append]
  by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;>
    simp only [h10, h11, h0, h1, not_true_eq_false, not_false_eq_true, false_and, true_and,
      ↓reduceIte, List.length_nil]
  · omega
  · cases (auth.get 0).released
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil]; omega
    · simp only [↓reduceIte]
      cases (auth.get 0).msg.bind (deriveKey F d (e.get 1)) <;> simp
  · cases (auth.get 1).released
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil]; omega
    · simp only [↓reduceIte]
      cases (auth.get 1).msg.bind (deriveKey F d (e.get 0)) <;> simp
  · cases (auth.get 1).released <;> cases (auth.get 0).released <;> simp

/-- `fkeGroup F gen` is polynomially call-bounded whenever `gen` is: initialization runs `gen κ`
plus at most one uniform draw on `ZMod (F.order d)`, and every activation makes zero calls. -/
theorem fkeGroup_polyBounded (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (p : Polynomial ℕ) (hgen : ∀ κ, (gen κ).IsQueryBounded (p.eval κ)) :
    (fkeGroup F gen).toProtocol.PolyBounded (p + 1) := by
  intro κ C
  have heval : (p + 1).eval κ = p.eval κ + 1 := by
    simp only [Polynomial.eval_add, Polynomial.eval_one]
  refine ⟨?_, fun q s => ?_⟩
  · rw [heval]
    refine (hgen κ).bind fun d => ?_
    by_cases hC : C = ∅
    · simp only [hC, ↓reduceIte]
      have huk : (uniformKey F d).IsQueryBounded 1 :=
        (isQueryBounded_uniform_zmod (F.order d)).bind fun _ => OracleComp.IsCostBounded.pure _ 0
      exact huk.bind fun _ => OracleComp.IsCostBounded.pure _ 0
    · simp only [hC, ↓reduceIte]
      exact OracleComp.IsCostBounded.pure _ 1
  · rcases q with ⟨i, x⟩ | b <;>
      exact (Machine.isQueryBounded_sample (OracleComp.IsCostBounded.pure _ 0)).mono (Nat.zero_le _)

/-- `dhProtocol F gen` is polynomially call-bounded when `gen` is call-bounded by `pg` and the
binary bit-length of `F.order d` on the support of `gen κ` is bounded by `po`. Initialization makes
at most `pg.eval κ + 2 * (κ + po.eval κ)` calls, and every activation makes at most two subroutine
calls (`send` and `recv`). -/
theorem dhProtocol_polyBounded (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (pg po : Polynomial ℕ) (hgen : ∀ κ, (gen κ).IsQueryBounded (pg.eval κ))
    (hord : ∀ κ, ∀ d ∈ (gen κ).support, (encNat (F.order d)).length ≤ po.eval κ) :
    (dhProtocol F gen).PolyBounded (pg + 2 * (Polynomial.X + po) + 2) := by
  intro κ C
  have heval : (pg + 2 * (Polynomial.X + po) + 2).eval κ =
      pg.eval κ + 2 * (κ + po.eval κ) + 2 := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
  refine ⟨?_, fun q s => ?_⟩
  · have hinit : ((dhProtocol F gen κ C).init).IsQueryBounded
        (pg.eval κ + ((κ + po.eval κ) + ((κ + po.eval κ) + 0))) :=
      (hgen κ).bind_on_support fun d hd =>
        let hse : (F.sampleExp κ d).IsQueryBounded (κ + po.eval κ) :=
          (isQueryBounded_sampleExp F κ d).mono (Nat.add_le_add_left (hord κ d hd) κ)
        hse.bind fun _ => hse.bind fun _ => OracleComp.IsCostBounded.pure _ 0
    exact hinit.mono (by rw [heval]; omega)
  · refine OracleComp.IsCostBounded.mono ?_ (show 2 ≤ _ by rw [heval]; omega)
    rcases q with ⟨i, x⟩ | ⟨⟩
    · by_cases hi : i ∈ C
      · simp only [dhProtocol, hi, ↓reduceIte]
        exact OracleComp.IsCostBounded.pure _ 2
      · cases x with
        | params =>
          simp only [dhProtocol, hi, ↓reduceIte]
          exact OracleComp.IsCostBounded.pure _ 2
        | key =>
          simp only [dhProtocol, hi, ↓reduceIte, StateT.run]
          split_ifs
          · exact (OracleComp.IsCostBounded.query _).bind fun _ =>
              (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
          · exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
              OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    · exact OracleComp.IsCostBounded.pure _ 2

/-- `dhSim F` is polynomially call-bounded when `F.order d` has globally bounded bit-length
`bound`. Unlike the strict-PPT model (where `lowerWith` caps oracle reply lengths per activation,
tracked in #6043), `Machine.IsBounded` quantifies over arbitrary unconstrained oracle replies
`st.desc : F.Desc`, so bounding the fair-coin draws of `sampleExp κ st.desc` requires a uniform
bound on `(encNat (F.order d)).length`. -/
theorem dhSim_polyBounded (F : DecodablePrimeOrderGroupFamily) (bound : ℕ)
    (hord : ∀ d : F.Desc, (encNat (F.order d)).length ≤ bound) :
    (dhSim F).PolyBounded (2 * Polynomial.X + Polynomial.C (2 * bound + 3)) := by
  intro κ C
  have heval : (2 * Polynomial.X + Polynomial.C (2 * bound + 3)).eval κ =
      2 * κ + (2 * bound + 3) := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_ofNat]
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  rcases q with p | ⟨⟨⟩ | a⟩
  · exact OracleComp.IsCostBounded.pure _ _
  · have hq : (((dhSim F κ C).handle (.inr (.inl ()))).run s).IsQueryBounded (1 + 0) :=
      (OracleComp.IsCostBounded.query _).bind fun raw => by
        cases raw <;> exact OracleComp.IsCostBounded.pure _ 0
    exact hq.mono (by rw [heval]; omega)
  · have hq : (((dhSim F κ C).handle (.inr (.inr a))).run s).IsQueryBounded
        (1 + (2 * (κ + bound) + (2 + 0))) := by
      refine (OracleComp.IsCostBounded.query _).bind fun raw => ?_
      cases raw with
      | inl _ => exact OracleComp.IsCostBounded.pure _ _
      | inr st =>
        have hres : (dhResolveExps F κ st.desc s.exps).IsQueryBounded (2 * (κ + bound)) := by
          cases s.exps with
          | some _ => exact OracleComp.IsCostBounded.pure _ _
          | none =>
            have hse : (F.sampleExp κ st.desc).IsQueryBounded (κ + bound) :=
              (isQueryBounded_sampleExp F κ st.desc).mono (Nat.add_le_add_left (hord st.desc) κ)
            exact (hse.bind fun _ => hse.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono
              (by omega)
        refine (Machine.isQueryBounded_sample hres).bind fun e => ?_
        have hcall : ∀ qs : List KeBackdoor, (dhCallBackdoors F qs).IsQueryBounded qs.length := by
          intro qs
          induction qs with
          | nil => exact OracleComp.IsCostBounded.pure _ 0
          | cons b rest ih =>
            have hb : ((fun _ => ()) <$> queryNet (NetQ := KeGroupNetQ) (NetR := KeGroupNetR F)
                (.inr b)).IsQueryBounded 1 :=
              (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
            rw [List.length_cons, Nat.add_comm]
            exact hb.bind fun _ => ih
        exact ((hcall _).mono (length_dhFlushBackdoor_le F C st.desc e _)).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0
    exact hq.mono (by rw [heval]; omega)

end Cslib.Crypto.Protocols.UC
