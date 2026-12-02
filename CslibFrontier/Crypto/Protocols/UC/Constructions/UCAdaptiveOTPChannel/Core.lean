/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Protocols.UC.AdaptiveDummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel
public import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind

/-!
# Beaver–Haber erasing adaptive DH-OTP channel: core protocol and functionality

Original construction in this library's model (not a cited theorem): defines the group-domain
adaptive secure message transmission functionality `fsmtGroupAdaptive` (wrapping
`Cslib.Crypto.Protocols.UC.fsmt` via `IdealFunctionality.toAdaptive`) and the two-party
Beaver–Haber [BeaverHaber1992] erasing Diffie–Hellman one-time-pad protocol `bhOTPChannel` inside
the call-bounded snapshot adaptive UC model of `CslibFrontier.Crypto.Protocols.UC.Adaptive`
(inspired by [Canetti2020], Section 7.1.1; not Canetti's interactive Turing machine model).

## Atomic erasure schedule

Over a `DecodablePrimeOrderGroupFamily` `F` with description schedule `d : ℕ → F.Desc`, prime order
`q = F.order (d κ)`, and generator `g = F.generator (d κ)` (written additively as a
`ZMod q`-module):

1. **Sender initiation (`.inl (0, .send w)`):** on the first valid message `w` (`F.isElem`), party
   `0` draws `a ← bhUnifExp q` inside its own party handler (so `AdaptiveProtocol.withWriteOnce`
   logs `a` on `tapes 0`), publishes `A = a • g` on its authenticated `0 → 1` slot `pubA`, and
   stores `senderExp := some a` and `pendingMsg := some w`.
2. **Receiver response with atomic erasure of `b`:** once `A` is delivered to `1` (`deliveredA`),
   on party `1`'s activation (`.inl (1, _)`, or on `deliverA` if `1` was already activated before
   `A` arrived, mirroring `fsmt`'s single `receiverActive` flag), `1` draws `b ← bhUnifExp q`,
   computes `B = b • g` and `K = b • A`, immediately erases `b` (`b` is never stored in `BHState`
   or exposed in `BHView`), publishes `B` on `pubB`, and stores `recvKey := some K`. When `A` is
   delivered before `1`'s first activation, `b` is sampled inside `.inl (1, _)` so `withWriteOnce`
   records `b` on `tapes 1`.
3. **Sender key derivation and encryption with atomic erasure of `a`, `K`, `m`:** once `B` is
   delivered to `0` (`deliveredB`), on party `0`'s activation (`bhFinishSender`), `0` computes
   `K = a • B` (erasing `a`), computes `c = m + K` (erasing `K` and `m`), publishes `c` on `pubC`,
   and sets `senderSent := true`. Combining derivation and encryption in one activation matches
   `fsmt`'s single `armed`/`live` transition flag.
4. **Receiver decryption with atomic erasure of `K`:** when `c` is delivered to `1` (`deliverC`),
   `1` computes `m = c - K`, stores `delivered := some (F.encode _ m)`, and immediately erases `K`
   (`recvKey := none`). Subsequent activations of `1` return `some (F.encode _ m)`.

## Authenticated slots

Slots `pubA`, `pubB`, and `pubC` model authenticated channels (`F_auth`-style): once a value is
posted into a slot, `deliver*` accepts only that exact value. When a slot is empty and its sender
is already corrupted, the adversary may inject any valid group element — with `deliverC`
additionally gated on `!honestSubmitted` so a sender corrupted *after* submitting a valid message
while honest cannot overwrite `fsmt`'s immutable first submission.

## Main definitions

* `Cslib.Crypto.Protocols.UC.fsmtGroupReveal`, `Cslib.Crypto.Protocols.UC.fsmtGroupAdaptive`:
  group-domain adaptive wrapper around `fsmt`.
* `Cslib.Crypto.Protocols.UC.bhUnifExp`: exact uniform exponent sampler via `ProbComp.unifFin`.
* `Cslib.Crypto.Protocols.UC.BHNetQ`, `Cslib.Crypto.Protocols.UC.BHNetR`,
  `Cslib.Crypto.Protocols.UC.BHView`, `Cslib.Crypto.Protocols.UC.BHState`: typed ports, views, and
  protocol state for `bhOTPChannel`.
* `Cslib.Crypto.Protocols.UC.bhFinishSender`, `Cslib.Crypto.Protocols.UC.bhSenderStep`,
  `Cslib.Crypto.Protocols.UC.bhRecvDerive`, `Cslib.Crypto.Protocols.UC.bhRecvStep`,
  `Cslib.Crypto.Protocols.UC.bhDeliverA`, `Cslib.Crypto.Protocols.UC.bhDeliverB`,
  `Cslib.Crypto.Protocols.UC.bhDeliverC`, `Cslib.Crypto.Protocols.UC.bhNetStep`,
  `Cslib.Crypto.Protocols.UC.bhViewOf`, `Cslib.Crypto.Protocols.UC.bhOTPChannel`:
  step functions and the erasing `AdaptiveProtocol`.
* `Cslib.Crypto.Protocols.UC.bhHonestEnv`: honest-execution completeness environment.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_adaptiveExec_bhOTP_honest_complete`: honest-run completeness with
  probability `1`.

## References

* [D. Beaver, S. Haber, *Cryptographic Protocols Provably Secure Against Dynamic
  Adversaries*][BeaverHaber1992], EUROCRYPT '92, LNCS 658, pp. 307–323, 1993: erasing ephemeral
  Diffie–Hellman one-time-pad channel design.
* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020:
  Section 7.1.1 (erasing vs. non-erasing adaptive corruptions) and Section 7.2 (adaptive ideal
  functionalities).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Probability
open Machine (closeEval closeEval_pure closeEval_bind closeEval_map closeEval_sample)

/-! ### Group-domain adaptive `fsmt` -/

/-- Minimal corruption disclosure for `fsmt`: sender `0` reveals `s.msg` if submitted, and
receiver `1` reveals `s.msg` only once `s.delivered` is `true`. -/
def fsmtGroupReveal (_κ : ℕ) (s : SmtState) (i : Fin 2) : Option (List Bool) :=
  if i = 0 then s.msg else if s.delivered then s.msg else none

/-- Group-domain adaptive secure message transmission functionality wrapping `fsmt`. -/
def fsmtGroupAdaptive (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    AdaptiveProtocol 2 SmtInput (List Bool) SmtBackdoor SmtStatus (Option (List Bool)) :=
  (fsmt (fun κ w => F.isElem (d κ, w))).toAdaptive fsmtGroupReveal

/-! ### Exact uniform exponent sampler -/

/-- Uniform exponent sampler on `{0, ..., q - 1}` using one `ProbComp.unifFin (q - 1)` draw so
that `AdaptiveProtocol.withWriteOnce` logs the raw `Fin` exponent draw directly. -/
def bhUnifExp (q : ℕ) : ProbComp ℕ :=
  Fin.val <$> ProbComp.unifFin (q - 1)

/-! ### Typed network ports, party views, and state -/

/-- Typed network queries for `bhOTPChannel`: leak or deliver each of the three authenticated
message slots `A` (`0 → 1`), `B` (`1 → 0`), and `c` (`0 → 1`). -/
inductive BHNetQ : Type
  | leakA
  | deliverA (w : List Bool)
  | leakB
  | deliverB (w : List Bool)
  | leakC
  | deliverC (w : List Bool)
  deriving DecidableEq, Repr

/-- Typed network replies for `bhOTPChannel`. -/
inductive BHNetR : Type
  | leak (msg : Option (List Bool))
  | ack
  deriving DecidableEq, Repr

/-- Per-party corruption view exposing only currently un-erased local state. Receiver `1`'s
ephemeral exponent `b` is erased within the activation that samples it and never appears here;
sender `0`'s key `K = a • B` is derived and erased atomically inside `bhFinishSender`. -/
inductive BHView : Type
  | sender (exp : Option ℕ) (pendingMsg : Option (List Bool)) (sent : Bool)
  | receiver (key : Option (List Bool)) (delivered : Option (List Bool))
  deriving DecidableEq, Repr

/-- Internal machine state of `bhOTPChannel`. Receiver `1`'s exponent `b` and sender `0`'s
ephemeral key `K` are never stored. -/
@[ext] structure BHState : Type where
  /-- Authenticated `0 → 1` slot carrying `A = a • g`. -/
  pubA : Option (List Bool) := none
  /-- Value of `A` delivered to receiver `1`. -/
  deliveredA : Option (List Bool) := none
  /-- Authenticated `1 → 0` slot carrying `B = b • g`. -/
  pubB : Option (List Bool) := none
  /-- Value of `B` delivered to sender `0`. -/
  deliveredB : Option (List Bool) := none
  /-- Authenticated `0 → 1` slot carrying `c = m + K`. -/
  pubC : Option (List Bool) := none
  /-- Sender `0`'s ephemeral exponent `a`, erased upon deriving `K` and emitting `c`. -/
  senderExp : Option ℕ := none
  /-- Sender `0`'s pending message `m`, erased upon publishing `c`. -/
  pendingMsg : Option (List Bool) := none
  /-- Whether sender `0` has emitted ciphertext `c`. -/
  senderSent : Bool := false
  /-- Whether sender `0` accepted its first valid message while still honest. -/
  honestSubmitted : Bool := false
  /-- Whether receiver `1` has been activated at least once. -/
  recvActive : Bool := false
  /-- Receiver `1`'s derived key `K = b • A`, erased upon decrypting `c`. -/
  recvKey : Option (List Bool) := none
  /-- Receiver `1`'s decrypted message `m`. -/
  delivered : Option (List Bool) := none
  /-- Corrupted parties tracked via `onCorrupt`. -/
  corrupted : Finset (Fin 2) := ∅
  deriving DecidableEq

/-! ### Step functions and `bhOTPChannel` -/

/-- Step 3 (atomic derivation and encryption): when sender `0` holds `senderExp = some a`,
`pendingMsg = some wM`, and `deliveredB = some wB`, compute `K = a • B`, erase `a`, compute
`c = m + K`, publish `c`, and erase both `K` and `m`. -/
def bhFinishSender (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (s : BHState) : BHState :=
  if !s.senderSent then
    match s.senderExp, s.pendingMsg, s.deliveredB with
    | some a, some wM, some wB =>
      match F.decode desc wM, F.decode desc wB with
      | some m, some B =>
        let kElem : F.Carrier desc := (a : ZMod (F.order desc)) • B
        let cElem : F.Carrier desc := m + kElem
        { s with
          senderExp := none
          pendingMsg := none
          senderSent := true
          pubC := some (F.encode desc cElem) }
      | _, _ => s
    | _, _, _ => s
  else s

/-- Sender `0`'s party activation (`.inl (0, x)`): on the first valid `.send w`, sample `a` via
`bhUnifExp`, publish `A = a • g`, store `a` and `w`, and immediately run `bhFinishSender`. -/
def bhSenderStep (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (x : SmtInput)
    (s : BHState) : ProbOracleComp OracleSpec.empty (Option (List Bool) × BHState) :=
  match x with
  | .send w =>
    if s.pendingMsg.isNone && !s.senderSent && F.isElem (desc, w) then do
      let a ← ProbOracleComp.sample (bhUnifExp (F.order desc))
      let wA := F.encode desc ((a : ZMod (F.order desc)) • F.generator desc)
      let s₁ : BHState :=
        { s with
          pubA := some wA
          senderExp := some a
          pendingMsg := some w
          honestSubmitted := s.honestSubmitted || decide ((0 : Fin 2) ∉ s.corrupted) }
      pure (none, bhFinishSender F desc s₁)
    else
      pure (none, bhFinishSender F desc s)
  | .recv =>
    pure (none, bhFinishSender F desc s)

/-- Receiver `1`'s key-agreement response helper: draw `b ← bhUnifExp`, compute `B = b • g` and
`K = b • A`, and immediately discard `b`. -/
def bhRecvDerive (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (aElem : F.Carrier desc)
    (s : BHState) : ProbOracleComp OracleSpec.empty BHState := do
  let b ← ProbOracleComp.sample (bhUnifExp (F.order desc))
  let wB := F.encode desc ((b : ZMod (F.order desc)) • F.generator desc)
  let wK := F.encode desc ((b : ZMod (F.order desc)) • aElem)
  pure { s with pubB := some wB, recvKey := some wK }

/-- Receiver `1`'s party activation (`.inl (1, _)`): mark `recvActive := true`; if `A` has arrived
and `pubB` is empty, call `bhRecvDerive` (sampling `b` inside `.inl (1, _)` and erasing `b` before
returning); return `delivered`. -/
def bhRecvStep (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (s : BHState) :
    ProbOracleComp OracleSpec.empty (Option (List Bool) × BHState) :=
  let s₁ := { s with recvActive := true }
  if s₁.pubB.isNone then
    match s₁.deliveredA.bind (F.decode desc) with
    | some aElem => do
      let s₂ ← bhRecvDerive F desc aElem s₁
      pure (s₂.delivered, s₂)
    | none => pure (s₁.delivered, s₁)
  else
    pure (s₁.delivered, s₁)

/-- Authenticated `deliverA` step: accepts `w` if `deliveredA` is empty, `w` decodes to a group
element, and either `pubA = some w` or (`pubA = none` and `0 ∈ corrupted`). If honest `1` was
already activated prior to delivery, immediately derives `(B, K)` and erases `b`. -/
def bhDeliverA (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (w : List Bool)
    (s : BHState) : ProbOracleComp OracleSpec.empty (BHNetR × BHState) :=
  if s.deliveredA.isNone &&
      (decide (s.pubA = some w) || (s.pubA.isNone && decide ((0 : Fin 2) ∈ s.corrupted))) then
    match F.decode desc w with
    | some aElem =>
      let s₁ := { s with deliveredA := some w }
      if s₁.recvActive && decide ((1 : Fin 2) ∉ s₁.corrupted) && s₁.pubB.isNone then do
        let s₂ ← bhRecvDerive F desc aElem s₁
        pure (.ack, s₂)
      else
        pure (.ack, s₁)
    | none => pure (.ack, s)
  else
    pure (.ack, s)

/-- Authenticated `deliverB` step: accepts `w` if `deliveredB` is empty, `F.isElem (desc, w)`,
and either `pubB = some w` or (`pubB = none` and `1 ∈ corrupted`). -/
def bhDeliverB (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (w : List Bool)
    (s : BHState) : BHState :=
  if s.deliveredB.isNone && F.isElem (desc, w) &&
      (decide (s.pubB = some w) || (s.pubB.isNone && decide ((1 : Fin 2) ∈ s.corrupted))) then
    { s with deliveredB := some w }
  else s

/-- Authenticated `deliverC` step with atomic erasure of receiver key `K`: when `delivered` is
empty and `recvKey = some wK`, accepts `w` if either `pubC = some w` or (`pubC = none`,
`0 ∈ corrupted`, and `!honestSubmitted`), decrypts `m = c - K`, and clears `recvKey`. -/
def bhDeliverC (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (w : List Bool)
    (s : BHState) : BHState :=
  if s.delivered.isNone &&
      (decide (s.pubC = some w) ||
        (s.pubC.isNone && decide ((0 : Fin 2) ∈ s.corrupted) && !s.honestSubmitted)) then
    match s.recvKey.bind (F.decode desc), F.decode desc w with
    | some kElem, some cElem =>
      { s with recvKey := none, delivered := some (F.encode desc (cElem - kElem)) }
    | _, _ => s
  else s

/-- Network-port handler of `bhOTPChannel`. -/
def bhNetStep (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (q : BHNetQ) (s : BHState) :
    ProbOracleComp OracleSpec.empty (BHNetR × BHState) :=
  match q with
  | .leakA => pure (.leak s.pubA, s)
  | .deliverA w => bhDeliverA F desc w s
  | .leakB => pure (.leak s.pubB, s)
  | .deliverB w => pure (.ack, bhDeliverB F desc w s)
  | .leakC => pure (.leak s.pubC, s)
  | .deliverC w => pure (.ack, bhDeliverC F desc w s)

/-- Project `BHState` to party `i`'s currently un-erased view. -/
def bhViewOf (i : Fin 2) (s : BHState) : BHView :=
  if i = 0 then .sender s.senderExp s.pendingMsg s.senderSent
  else .receiver s.recvKey s.delivered

/-- The Beaver–Haber [BeaverHaber1992] erasing two-party DH-OTP protocol as an `AdaptiveProtocol`
with `memory := .erasing`. -/
def bhOTPChannel (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    AdaptiveProtocol 2 SmtInput (List Bool) BHNetQ BHNetR BHView where
  machine κ := {
    State := BHState
    init := pure {}
    handle
      | .inl (i, x) => fun s =>
          if i = 0 then bhSenderStep F (d κ) x s else bhRecvStep F (d κ) s
      | .inr q => fun s => bhNetStep F (d κ) q s }
  view _ i s := bhViewOf i s
  onCorrupt _ i s := { s with corrupted := insert i s.corrupted }
  memory := .erasing

/-- Applying `bhOTPChannel`'s initial corruptions inserts every party of `C₀` into `corrupted`. -/
theorem applyInitialCorruptions_bhOTPChannel (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C₀ : Finset (Fin 2)) :
    (bhOTPChannel F d).applyInitialCorruptions κ C₀ {} = { corrupted := C₀ } := by
  have hfin : List.finRange 2 = [0, 1] := by decide
  simp only [AdaptiveProtocol.applyInitialCorruptions, hfin, List.foldl_cons, List.foldl_nil,
    bhOTPChannel]
  by_cases h0 : (0 : Fin 2) ∈ C₀ <;> by_cases h1 : (1 : Fin 2) ∈ C₀ <;>
    simp only [h0, h1, ↓reduceIte] <;>
    (refine BHState.ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_;
     ext i; fin_cases i <;> simp [h0, h1])

/-! ### Router-independent honest trace and DH algebraic helpers -/

/-- Diffie–Hellman shared-key commutativity for natural-number exponents in a prime-order group. -/
theorem bhDHComm (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (a b : ℕ) :
    let q := F.order desc
    let g := F.generator desc
    (a : ZMod q) • ((b : ZMod q) • g) = (b : ZMod q) • ((a : ZMod q) • g) := by
  intro q g
  rw [smul_smul, smul_smul, mul_comm]

/-- Diffie–Hellman one-time-pad cancellation: `(m + a • (b • g)) - b • (a • g) = m`. -/
theorem bhDHCancel (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (m : F.Carrier desc) (a b : ℕ) :
    let q := F.order desc
    let g := F.generator desc
    m + (a : ZMod q) • ((b : ZMod q) • g) - (b : ZMod q) • ((a : ZMod q) • g) = m := by
  intro q g
  rw [bhDHComm F desc a b, add_sub_cancel_right]

/-- Honest `BHState` immediately after sender `0` submits `m` with exponent `a`. -/
def bhHonestStateA (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (m : F.Carrier desc) (a : ℕ) : BHState :=
  { pubA := some (F.encode desc ((a : ZMod (F.order desc)) • F.generator desc))
    senderExp := some a
    pendingMsg := some (F.encode desc m)
    honestSubmitted := true }

/-- Honest `BHState` after delivering `A` to receiver `1` (before `1`'s first activation). -/
def bhHonestStateADel (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (m : F.Carrier desc) (a : ℕ) : BHState :=
  let wA := F.encode desc ((a : ZMod (F.order desc)) • F.generator desc)
  { pubA := some wA, deliveredA := some wA, senderExp := some a,
    pendingMsg := some (F.encode desc m), honestSubmitted := true }

/-- Honest `BHState` after receiver `1` derives `B = b • g` and `K = b • A` with exponent `b`. -/
def bhHonestStateB (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (m : F.Carrier desc) (a b : ℕ) : BHState :=
  let q := F.order desc; let g := F.generator desc
  let wA := F.encode desc ((a : ZMod q) • g)
  { pubA := some wA, deliveredA := some wA
    pubB := some (F.encode desc ((b : ZMod q) • g))
    senderExp := some a, pendingMsg := some (F.encode desc m)
    honestSubmitted := true, recvActive := true
    recvKey := some (F.encode desc ((b : ZMod q) • ((a : ZMod q) • g))) }

/-- Honest `BHState` after delivering `B` to sender `0`. -/
def bhHonestStateBDel (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (m : F.Carrier desc) (a b : ℕ) : BHState :=
  let q := F.order desc; let g := F.generator desc
  let wA := F.encode desc ((a : ZMod q) • g)
  let wB := F.encode desc ((b : ZMod q) • g)
  { pubA := some wA, deliveredA := some wA, pubB := some wB, deliveredB := some wB
    senderExp := some a, pendingMsg := some (F.encode desc m)
    honestSubmitted := true, recvActive := true
    recvKey := some (F.encode desc ((b : ZMod q) • ((a : ZMod q) • g))) }

/-- Honest `BHState` after sender `0` finishes encryption and emits `c = m + a • B`. -/
def bhHonestStateC (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (m : F.Carrier desc) (a b : ℕ) : BHState :=
  let q := F.order desc; let g := F.generator desc
  let wA := F.encode desc ((a : ZMod q) • g)
  let wB := F.encode desc ((b : ZMod q) • g)
  { pubA := some wA, deliveredA := some wA, pubB := some wB, deliveredB := some wB
    pubC := some (F.encode desc (m + (a : ZMod q) • ((b : ZMod q) • g)))
    senderSent := true, honestSubmitted := true, recvActive := true
    recvKey := some (F.encode desc ((b : ZMod q) • ((a : ZMod q) • g))) }

/-- Honest step 1: sender `0` on a fresh state samples `a ← bhUnifExp` and enters `bhHonestStateA`.
-/
theorem bhSenderStep_honest_fresh (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (m : F.Carrier desc) :
    bhSenderStep F desc (.send (F.encode desc m)) {} =
      ProbOracleComp.sample (bhUnifExp (F.order desc)) >>= fun a =>
        pure (none, bhHonestStateA F desc m a) := by
  simp only [bhSenderStep, bhFinishSender, bhHonestStateA, F.isElem_encode, Finset.notMem_empty,
    Option.isNone_none, Bool.true_and, Bool.not_false, Bool.false_or, ↓reduceIte]
  rfl

/-- Honest step 2: `deliverA` on `bhHonestStateA` delivers `A` without triggering early derivation.
-/
theorem bhDeliverA_honest_fresh (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (m : F.Carrier desc) (a : ℕ) :
    bhDeliverA F desc (F.encode desc ((a : ZMod (F.order desc)) • F.generator desc))
        (bhHonestStateA F desc m a) =
      pure (.ack, bhHonestStateADel F desc m a) := by
  simp only [bhDeliverA, bhHonestStateA, bhHonestStateADel, F.decode_encode, Option.isNone_none,
    decide_true, Bool.true_or, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- Honest step 3: receiver `1` on `bhHonestStateADel` samples `b ← bhUnifExp` and enters
`bhHonestStateB`. -/
theorem bhRecvStep_honest_afterA (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (m : F.Carrier desc) (a : ℕ) :
    bhRecvStep F desc (bhHonestStateADel F desc m a) =
      ProbOracleComp.sample (bhUnifExp (F.order desc)) >>= fun b =>
        pure (none, bhHonestStateB F desc m a b) := by
  simp only [bhRecvStep, bhRecvDerive, bhHonestStateADel, bhHonestStateB,
    F.decode_encode, Option.isNone_none, Option.bind_some, ↓reduceIte, bind_assoc, pure_bind]

/-- Honest step 4: `deliverB` on `bhHonestStateB` records `deliveredB`. -/
theorem bhDeliverB_honest_afterB (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (m : F.Carrier desc) (a b : ℕ) :
    bhDeliverB F desc (F.encode desc ((b : ZMod (F.order desc)) • F.generator desc))
        (bhHonestStateB F desc m a b) =
      bhHonestStateBDel F desc m a b := by
  simp only [bhDeliverB, bhHonestStateB, bhHonestStateBDel, F.isElem_encode, Option.isNone_none,
    decide_true, Bool.true_or, Bool.true_and, ↓reduceIte]

/-- Honest step 5: sender `0` activation on `bhHonestStateBDel` finishes encryption and enters
`bhHonestStateC`. -/
theorem bhSenderStep_honest_finish (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (m : F.Carrier desc) (a b : ℕ) :
    bhSenderStep F desc .recv (bhHonestStateBDel F desc m a b) =
      pure (none, bhHonestStateC F desc m a b) := by
  simp only [bhSenderStep, bhFinishSender, bhHonestStateBDel, bhHonestStateC,
    F.decode_encode, Bool.not_false, ↓reduceIte]

/-- Honest step 6: `deliverC` on `bhHonestStateC` decrypts `m` and erases `recvKey`. -/
theorem bhDeliverC_honest_afterC (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (m : F.Carrier desc) (a b : ℕ) :
    let q := F.order desc
    let g := F.generator desc
    bhDeliverC F desc (F.encode desc (m + (a : ZMod q) • ((b : ZMod q) • g)))
        (bhHonestStateC F desc m a b) =
      { bhHonestStateC F desc m a b with
        recvKey := none, delivered := some (F.encode desc m) } := by
  simp only [bhDeliverC, bhHonestStateC, F.decode_encode, Option.isNone_none, Option.bind_some,
    decide_true, Bool.true_or, Bool.true_and, ↓reduceIte, bhDHCancel]

/-- One step of `adaptiveRouter .adaptive P κ ∅` when the router handler runs `step` and maps each
outcome `a` to `(wrap a).1` with updated inner state `(wrap a).2` via `recordSnapshot`. -/
theorem adaptiveRouter_empty_step_map {n : ℕ} {In Out NetQ NetR View α β : Type}
    (P : AdaptiveProtocol n In Out NetQ NetR View) (κ : ℕ)
    (q : AdaptivePartyQ n In ⊕ AdaptiveNetQ n In NetQ)
    (k : adaptiveProtocolSpec n In Out NetQ NetR View q →
      ProbOracleComp (adaptiveProtocolSpec n In Out NetQ NetR View) β)
    (s : (P.machine κ).State) (tr : Fin n → List View)
    (step : ProbOracleComp OracleSpec.empty α)
    (wrap : α → adaptiveProtocolSpec n In Out NetQ NetR View q × (P.machine κ).State)
    (hhandle : ((adaptiveRouter .adaptive P κ ∅).handle q).run (AdaptiveRouterState.mk s ∅ tr) =
      step >>= fun a => pure ((wrap a).1,
        AdaptiveRouterState.mk (wrap a).2 ∅ (fun j => tr j ++ [P.view κ j (wrap a).2]))) :
    let R := adaptiveRouter .adaptive P κ ∅
    (closeEval (R.runFrom (ProbOracleComp.query q >>= k) (AdaptiveRouterState.mk s ∅ tr))).map
        Prod.fst =
      (closeEval step).bind fun a =>
        (closeEval (R.runFrom (k (wrap a).1)
          (AdaptiveRouterState.mk (wrap a).2 ∅ (fun j => tr j ++ [P.view κ j (wrap a).2])))).map
          Prod.fst := by
  intro R
  refine (congrArg (PMF.map Prod.fst) (Machine.closeEval_runFrom_query_bind R q k _)).trans ?_
  have hb : closeEval ((R.handle q).run (AdaptiveRouterState.mk s ∅ tr)) =
      (closeEval step).bind fun a => PMF.pure ((wrap a).1,
        AdaptiveRouterState.mk (wrap a).2 ∅ (fun j => tr j ++ [P.view κ j (wrap a).2])) :=
    (congrArg closeEval hhandle).trans
      ((closeEval_bind _ _).trans (PMF.bind_congr_on_support _ _ _ fun _ _ => closeEval_pure _))
  exact (PMF.map_bind _ _ _).trans ((congrArg (fun μ => PMF.bind μ _) hb).trans
    ((PMF.bind_bind _ _ _).trans (PMF.bind_congr_on_support _ _ _ fun _ _ => PMF.pure_bind _ _)))

/-! ### Honest-run completeness -/

/-- Exported execution port signature for `bhOTPChannel` with the adaptive dummy adversary. -/
abbrev BHDummySpec :=
  adaptiveProtocolSpec 2 SmtInput (List Bool) BHNetQ BHNetR BHView

/-- Canonical honest-execution environment for `bhOTPChannel`: sends `m κ`, relays `A`, `B`, `c`
between honest `0` and honest `1`, polls `1`, and checks exact recovery of `F.encode (d κ) (m κ)`.
-/
def bhHonestEnv (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m : (κ : ℕ) → F.Carrier (d κ)) :
    AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView) := fun κ _ => do
  let wM := F.encode (d κ) (m κ)
  let _ ← ProbOracleComp.query (spec := BHDummySpec) (.inl (.party 0 (.send wM)))
  let rA ← ProbOracleComp.query (spec := BHDummySpec) (.inr (.net .leakA))
  let wA := match rA with | .net (.leak (some w)) => w | _ => []
  let _ ← ProbOracleComp.query (spec := BHDummySpec) (.inr (.net (.deliverA wA)))
  let _ ← ProbOracleComp.query (spec := BHDummySpec) (.inl (.party 1 .recv))
  let rB ← ProbOracleComp.query (spec := BHDummySpec) (.inr (.net .leakB))
  let wB := match rB with | .net (.leak (some w)) => w | _ => []
  let _ ← ProbOracleComp.query (spec := BHDummySpec) (.inr (.net (.deliverB wB)))
  let _ ← ProbOracleComp.query (spec := BHDummySpec) (.inl (.party 0 .recv))
  let rC ← ProbOracleComp.query (spec := BHDummySpec) (.inr (.net .leakC))
  let wC := match rC with | .net (.leak (some w)) => w | _ => []
  let _ ← ProbOracleComp.query (spec := BHDummySpec) (.inr (.net (.deliverC wC)))
  let out ← ProbOracleComp.query (spec := BHDummySpec) (.inl (.party 1 .recv))
  return match out with | some w => decide (w = wM) | none => false

private theorem bhRouter_step_party (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (i : Fin 2) (x : SmtInput)
    (k : BHDummySpec (.inl (.party i x)) → ProbOracleComp BHDummySpec Bool)
    (s : BHState) (tr : Fin 2 → List BHView) :
    let R := adaptiveRouter .adaptive (bhOTPChannel F d) κ ∅
    (closeEval (R.runFrom (ProbOracleComp.query (spec := BHDummySpec) (.inl (.party i x)) >>= k)
      (AdaptiveRouterState.mk s ∅ tr))).map Prod.fst =
      (closeEval (if i = 0 then bhSenderStep F (d κ) x s else bhRecvStep F (d κ) s)).bind
        fun p => (closeEval (R.runFrom (k p.1)
          (AdaptiveRouterState.mk p.2 ∅ (fun j => tr j ++ [bhViewOf j p.2])))).map Prod.fst :=
  adaptiveRouter_empty_step_map (bhOTPChannel F d) κ (.inl (.party i x)) k s tr _ id (by
    dsimp only [adaptiveRouter, bhOTPChannel, StateT.run]
    simp only [Finset.notMem_empty, ↓reduceIte]; rfl)

private theorem bhRouter_step_net (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (q : BHNetQ)
    (k : BHDummySpec (.inr (.net q)) → ProbOracleComp BHDummySpec Bool)
    (s : BHState) (tr : Fin 2 → List BHView) :
    let R := adaptiveRouter .adaptive (bhOTPChannel F d) κ ∅
    (closeEval (R.runFrom (ProbOracleComp.query (spec := BHDummySpec) (.inr (.net q)) >>= k)
      (AdaptiveRouterState.mk s ∅ tr))).map Prod.fst =
      (closeEval (bhNetStep F (d κ) q s)).bind fun p =>
        (closeEval (R.runFrom (k (.net p.1))
          (AdaptiveRouterState.mk p.2 ∅ (fun j => tr j ++ [bhViewOf j p.2])))).map Prod.fst :=
  adaptiveRouter_empty_step_map (bhOTPChannel F d) κ (.inr (.net q)) k s tr
    (bhNetStep F (d κ) q s) (fun p => (AdaptiveNetR.net p.1, p.2)) (by
      dsimp only [adaptiveRouter, AdaptiveProtocol.recordSnapshot, bhOTPChannel, StateT.run])

/-- Original result in this library's model: honest-run completeness showing that when both parties
are honest (`C₀ = ∅`) and `bhHonestEnv` relays `A`, `B`, and `c`, receiver `1` recovers
`F.encode (d κ) (m κ)` with probability `1`. -/
theorem eval_adaptiveExec_bhOTP_honest_complete (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (m : (κ : ℕ) → F.Carrier (d κ)) (κ : ℕ) (z : List Bool) :
    (adaptiveExec .adaptive (bhOTPChannel F d)
      (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR)
      (bhHonestEnv F d m) κ z).eval = PMF.pure true := by
  rw [adaptiveExec_dummyAdversary]
  let R := adaptiveRouter .adaptive (bhOTPChannel F d) κ ∅
  change closeEval (R.link (bhHonestEnv F d m κ z)) = PMF.pure true
  dsimp only [Machine.link, bhHonestEnv]; rw [closeEval_bind, closeEval_sample]
  let rs₀ : R.State := AdaptiveRouterState.mk {} ∅ (fun i => [bhViewOf i {}])
  have hinit : R.init.eval = PMF.pure rs₀ := by
    change ProbComp.eval (pure ({} : BHState) >>= fun s₀ =>
      pure (AdaptiveRouterState.mk ((bhOTPChannel F d).applyInitialCorruptions κ ∅ s₀) ∅
        (fun i => [bhViewOf i ((bhOTPChannel F d).applyInitialCorruptions κ ∅ s₀)]) :
        R.State)) = PMF.pure rs₀
    rw [pure_bind, applyInitialCorruptions_bhOTPChannel, ProbComp.eval_pure]
    rfl
  have hne : (1 : Fin 2) ≠ 0 := by decide
  rw [hinit, PMF.pure_bind, closeEval_map]
  refine (bhRouter_step_party F d κ 0 (.send (F.encode (d κ) (m κ))) _ _ _).trans ?_
  simp only [↓reduceIte, bhSenderStep_honest_fresh, closeEval_bind, closeEval_sample, PMF.bind_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun a _ => ?_).trans (PMF.bind_const _ _)
  rw [closeEval_pure, PMF.pure_bind]
  refine (bhRouter_step_net F d κ .leakA _ _ _).trans ?_
  rw [bhNetStep, closeEval_pure, PMF.pure_bind, show (bhHonestStateA F (d κ) (m κ) a).pubA =
    some (F.encode (d κ) ((a : ZMod (F.order (d κ))) • F.generator (d κ))) from rfl]
  dsimp only
  refine (bhRouter_step_net F d κ (.deliverA _) _ _ _).trans ?_
  rw [bhNetStep, bhDeliverA_honest_fresh, closeEval_pure, PMF.pure_bind]
  refine (bhRouter_step_party F d κ 1 .recv _ _ _).trans ?_
  simp only [hne, ↓reduceIte, bhRecvStep_honest_afterA, closeEval_bind, closeEval_sample,
    PMF.bind_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun b _ => ?_).trans (PMF.bind_const _ _)
  rw [closeEval_pure, PMF.pure_bind]
  refine (bhRouter_step_net F d κ .leakB _ _ _).trans ?_
  rw [bhNetStep, closeEval_pure, PMF.pure_bind, show (bhHonestStateB F (d κ) (m κ) a b).pubB =
    some (F.encode (d κ) ((b : ZMod (F.order (d κ))) • F.generator (d κ))) from rfl]
  dsimp only
  refine (bhRouter_step_net F d κ (.deliverB _) _ _ _).trans ?_
  rw [bhNetStep, bhDeliverB_honest_afterB, closeEval_pure, PMF.pure_bind]
  refine (bhRouter_step_party F d κ 0 .recv _ _ _).trans ?_
  simp only [↓reduceIte, bhSenderStep_honest_finish, closeEval_pure, PMF.pure_bind]
  refine (bhRouter_step_net F d κ .leakC _ _ _).trans ?_
  rw [bhNetStep, closeEval_pure, PMF.pure_bind, show (bhHonestStateC F (d κ) (m κ) a b).pubC =
    some (F.encode (d κ) (m κ + (a : ZMod (F.order (d κ))) •
      ((b : ZMod (F.order (d κ))) • F.generator (d κ)))) from rfl]
  dsimp only
  refine (bhRouter_step_net F d κ (.deliverC _) _ _ _).trans ?_
  rw [bhNetStep, bhDeliverC_honest_afterC, closeEval_pure, PMF.pure_bind]
  refine (bhRouter_step_party F d κ 1 .recv _ _ _).trans ?_
  simp only [hne, ↓reduceIte, bhRecvStep, bhHonestStateC, Option.isNone_some, Bool.false_eq_true,
    closeEval_pure, PMF.pure_bind, decide_true]
  exact (congrArg (PMF.map Prod.fst) (closeEval_pure _)).trans (PMF.pure_bind _ _)

end Cslib.Crypto.Protocols.UC
