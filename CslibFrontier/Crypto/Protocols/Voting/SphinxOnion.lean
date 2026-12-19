/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.ElGamalMixnet
public import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Algebra.Module.ZModPrimeOrder
import CslibFrontier.Tactic.UniformRelabel

/-!
# Algebraic Sphinx Onion Routing and Exact-PMF Verifiable Mixnet Cascades

This module formalizes two anonymity primitives in an algebraic and exact-`PMF` model:

1. **Algebraic Sphinx layered onion routing** ([DanezisGoldberg2009]; [CamenischLysyanskaya2005]):
   fixed-size `L`-slot headers carrying a blinded group element `α_i`, a masked/shifted routing
   vector `Fin L → RoutingSlot`, and a per-hop MAC (`verifyHopMac`), paired with layered-masked
   payloads. Multi-hop wrapping (`wrapOnion`) and hop-by-hop peeling (`peelRoute`) preserve the
   `Fin L` routing-vector shape across hops, recover the exact original payload and group element
   (`peelRoute_wrapOnion_payload`, `peelRoute_wrapOnion_groupElem`), expose each hop's routing
   instruction in order whenever `k ≤ L` (`peelRoute_wrapOnion_routing`), and validate hop MACs
   (`verifyHopMac_wrapHop`, `verifyHopMac_tampered_false`). In the idealized uniform-key model
   where per-hop blinding scalars and stream masks are fresh uniform draws in a prime-order group,
   an honest Sphinx hop achieves exact `0`-advantage unlinkability
   (`sphinx_onionUnlinkability_advantage_zero`).
2. **Exact-PMF verifiable `k`-server ElGamal mixnet cascades** ([Chaum1981]) built directly on
   `Cslib.Crypto.Protocols.ElGamalMixnet`: `VerifiableMixnet` cascades preserve the exact
   multiset of plaintexts (`map_dec_mixCascade`, `VerifiableMixnet.map_dec_run`), collapse into a
   single equivalent mix server (`mixCascade_eq_mixStep_composeCascade`,
   `VerifiableMixnet.run_eq_mixStep_composeCascade`), generate verified hop-by-hop transcripts
   (`VerifiableMixnet.transcript`, `VerifiableMixnet.verifyMixCascade_transcript`,
   `verifyMixCascade_preserves_multiset`), and achieve **honest-node shuffle anonymity**
   (`mixCascadeDist_eq_of_honest_node`, `mixnetUnlinkability_advantage_zero_of_honest_node`): as
   long as at least one server `j : Fin k` in the cascade runs an honest uniform ElGamal shuffle,
   the entire cascade output law is invariant under plaintext permutations (`Game.advantage = 0`),
   even when the remaining `k - 1` servers are maliciously chosen and the adversary knows `sk`.

## Model and scope

* All security bounds in this module are **exact and information-theoretic** (`Game.advantage = 0`),
  modeling per-hop Sphinx stream masks and blinding exponents as fresh uniform values (idealizing
  PRF/stream-cipher expansion from fresh Diffie–Hellman shared secrets in [DanezisGoldberg2009])
  and modeling per-hop mix shuffle checks via explicit `(π, r)` shuffle witnesses. Computational
  DDH/PRF instantiations of Sphinx key derivation and zero-knowledge shuffle proofs (Neff,
  Bayer–Groth) are out of scope.
* **Checked witnesses**: `brokenOnion_unlinkability_advantage_one` and
  `allCorruptMixnet_unlinkability_advantage_one` exhibit broken onion/mixnet configurations with
  exact `Game.advantage = 1`; `honestSphinx_unlinkability_nonvacuous` and
  `honestMixnet_unlinkability_nonvacuous` certify concrete honest instances over `ZMod 5` with
  `Game.advantage = 0 < 1` (including a 3-server cascade with corrupted endpoints and a single
  honest middle server).

## Main definitions

* `Cslib.Crypto.Protocols.Voting.SphinxOnion.OnionLayer`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.SphinxHeader`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.SphinxPacket`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.SphinxRoute`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.OnionScheme`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.SphinxHopKey`: Sphinx onion domain structures.
* `Cslib.Crypto.Protocols.Voting.SphinxOnion.sphinxScheme`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.verifyHopMac`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.wrapOnion`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.peelRoute`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.peelRouteSlots`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.sphinxHopDist`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.onionUnlinkabilityGame`: algebraic Sphinx routing,
  hop MAC verification, and canonical unlinkability experiment.
* `Cslib.Crypto.Protocols.Voting.SphinxOnion.MixServer`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.VerifiableMixnet`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.MixTranscript`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.mixCascade`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.composeCascade`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.mixCascadeDist`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.mixnetUnlinkabilityGame`: verifiable `k`-server
  ElGamal mixnet cascade structures, transcripts, executions, and unlinkability game.

## Main results

* `Cslib.Crypto.Protocols.Voting.SphinxOnion.peelRoute_wrapOnion_payload`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.peelRoute_wrapOnion_groupElem`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.peelRoute_wrapOnion_routing`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.verifyHopMac_wrapHop`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.verifyHopMac_tampered_false`: algebraic multi-hop
  Sphinx correctness and hop MAC verification/tampering checks.
* `Cslib.Crypto.Protocols.Voting.SphinxOnion.sphinxHopDist_eq`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.sphinx_onionUnlinkability_advantage_zero`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.sphinx_onionUnlinkability_indistinguishableWithin`:
  idealized uniform-key `0`-advantage Sphinx hop unlinkability.
* `Cslib.Crypto.Protocols.Voting.SphinxOnion.map_dec_mixCascade`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.VerifiableMixnet.map_dec_run`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.VerifiableMixnet.verifyMixCascade_transcript`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.verifyMixCascade_preserves_multiset`: `k`-server
  cascade multiset preservation, transcript completeness, and per-hop transcript soundness.
* `Cslib.Crypto.Protocols.Voting.SphinxOnion.mixCascadeDist_eq_of_honest_node`,
  `mixnetUnlinkability_advantage_zero_of_honest_node`,
  `mixnetUnlinkability_indistinguishableWithin_of_honest_node`: exact `0`-advantage honest-node
  mixnet cascade anonymity.
* `Cslib.Crypto.Protocols.Voting.SphinxOnion.brokenOnion_unlinkability_advantage_one`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.allCorruptMixnet_unlinkability_advantage_one`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.honestSphinx_unlinkability_nonvacuous`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.honestMixnet_unlinkability_nonvacuous`: checked
  `advantage = 1` attack witnesses and `advantage = 0 < 1` non-vacuity witnesses.

## References

* [D. L. Chaum, *Untraceable Electronic Mail, Return Addresses, and Digital Pseudonyms*,
  CACM 1981][Chaum1981].
* [J. Camenisch, A. Lysyanskaya, *A Formal Treatment of Onion Routing*,
  CRYPTO 2005][CamenischLysyanskaya2005].
* [G. Danezis, I. Goldberg, *Sphinx: A Compact and Provably Secure Mix Format*,
  IEEE S&P 2009][DanezisGoldberg2009].
-/

public section

namespace Cslib.Crypto.Protocols.Voting.SphinxOnion

open Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.ElGamalMixnet
open scoped NNReal

/-! ### Sphinx onion routing domain structures -/

/-- A single onion encryption layer pairing its per-hop key material, integrity/routing tag, and
masked payload state. -/
@[ext]
structure OnionLayer (Key Payload Tag : Type*) where
  /-- Per-hop key or blinding state governing this onion layer. -/
  hopKey : Key
  /-- Per-hop header authentication or routing tag. -/
  tag : Tag
  /-- Payload state at this layer. -/
  maskedPayload : Payload

/-- Fixed-shape `L`-slot Sphinx packet header ([DanezisGoldberg2009]): carries a blinded group
element `groupElem`, an `L`-slot routing vector `routingInfo` whose length `L` stays constant
across hops, and a per-hop MAC `mac`. -/
@[ext]
structure SphinxHeader (GroupElem RoutingSlot Tag : Type*) (L : ℕ) where
  /-- Blinded ephemeral group element `α_i`, updated at each hop by scalar blinding. -/
  groupElem : GroupElem
  /-- Fixed-length `L`-slot routing vector shifted left and re-padded at every hop. -/
  routingInfo : Fin L → RoutingSlot
  /-- Per-hop authentication tag verifying header integrity. -/
  mac : Tag

/-- A complete Sphinx onion packet pairing a constant-shape header with a layered-masked payload. -/
@[ext]
structure SphinxPacket (GroupElem RoutingSlot Tag Payload : Type*) (L : ℕ) where
  /-- Constant-length Sphinx routing header. -/
  header : SphinxHeader GroupElem RoutingSlot Tag L
  /-- Layered-encrypted payload body. -/
  payload : Payload

/-- A `k`-hop Sphinx route specifying the ordered sequence of mix nodes and per-hop shared keys. -/
@[ext]
structure SphinxRoute (NodeId Key : Type*) (k : ℕ) where
  /-- Ordered sequence of `k` routing slots / mix node identifiers along the path. -/
  hops : Fin k → NodeId
  /-- Per-hop blinding and stream-masking keys shared between sender and hop `i`. -/
  sharedKeys : Fin k → Key

/-- Abstract layered onion wrapping and peeling interface preserving header length `L`. -/
structure OnionScheme (GroupElem RoutingSlot Tag Payload Key : Type*) (L : ℕ) where
  /-- Wrap one onion layer for routing instruction `slot` under `key`. -/
  wrapHop : Key → RoutingSlot →
    SphinxPacket GroupElem RoutingSlot Tag Payload L →
    SphinxPacket GroupElem RoutingSlot Tag Payload L
  /-- Peel one onion layer under `key`, blinding the group element, shifting and padding routing
  slots, updating the MAC, and unblinding one layer of the payload. -/
  peelHop : Key →
    SphinxPacket GroupElem RoutingSlot Tag Payload L →
    SphinxPacket GroupElem RoutingSlot Tag Payload L

/-- Project the outermost `OnionLayer` snapshot of a Sphinx packet under a given hop `key`. -/
@[expose] def packetOnionLayer {GroupElem RoutingSlot Tag Payload Key : Type*} {L : ℕ}
    (key : Key) (pkt : SphinxPacket GroupElem RoutingSlot Tag Payload L) :
    OnionLayer Key Payload Tag :=
  ⟨key, pkt.header.mac, pkt.payload⟩

/-- Field projections of `packetOnionLayer`. -/
@[simp, scoped grind =]
theorem packetOnionLayer_maskedPayload {GroupElem RoutingSlot Tag Payload Key : Type*} {L : ℕ}
    (key : Key) (pkt : SphinxPacket GroupElem RoutingSlot Tag Payload L) :
    (packetOnionLayer key pkt).maskedPayload = pkt.payload := rfl

/-- Per-hop Sphinx key bundle for an additive `ZMod q`-module header group, `L`-slot routing
vector, MAC type `Tag`, and additive payload group `Payload`. -/
@[ext]
structure SphinxHopKey (q L : ℕ) (RoutingSlot Tag Payload : Type*) where
  /-- Invertible group blinding factor `b ∈ (ZMod q)ˣ` applied as `b • α` when peeling. -/
  blinding : (ZMod q)ˣ
  /-- Per-hop stream mask added to all `L` routing slots when wrapping and subtracted on peel. -/
  routeMask : Fin L → RoutingSlot
  /-- Fresh padding slot appended at position `L - 1` after shifting left on peel. -/
  padSlot : RoutingSlot
  /-- Header MAC installed when wrapping this hop. -/
  hopMac : Tag
  /-- Header MAC exposed to the next hop after peeling. -/
  nextMac : Tag
  /-- Per-hop additive payload mask added when wrapping and subtracted on peel. -/
  payloadMask : Payload

/-- Equivalence unpacking `SphinxHopKey` into a nested product of its six components. -/
@[expose] def SphinxHopKey.equivProd {q L : ℕ} {RoutingSlot Tag Payload : Type*} :
    SphinxHopKey q L RoutingSlot Tag Payload ≃
      (ZMod q)ˣ × (Fin L → RoutingSlot) × RoutingSlot × Tag × Tag × Payload where
  toFun k := (k.blinding, k.routeMask, k.padSlot, k.hopMac, k.nextMac, k.payloadMask)
  invFun
    | (b, rm, pad, hm, nm, pm) => ⟨b, rm, pad, hm, nm, pm⟩
  left_inv _ := rfl
  right_inv
    | (_, _, _, _, _, _) => rfl

/-- Finitely many Sphinx hop keys when the modulus is nonzero and component types are finite. -/
instance SphinxHopKey.instFintype {q L : ℕ} {RoutingSlot Tag Payload : Type*} [NeZero q]
    [Fintype RoutingSlot] [Fintype Tag] [Fintype Payload] :
    Fintype (SphinxHopKey q L RoutingSlot Tag Payload) :=
  Fintype.ofEquiv _ SphinxHopKey.equivProd.symm

/-- Nonemptiness of `SphinxHopKey` whenever component types are nonempty. -/
instance SphinxHopKey.instNonempty {q L : ℕ} {RoutingSlot Tag Payload : Type*}
    [Nonempty RoutingSlot] [Nonempty Tag] [Nonempty Payload] :
    Nonempty (SphinxHopKey q L RoutingSlot Tag Payload) :=
  ⟨⟨1, fun _ => Classical.arbitrary RoutingSlot, Classical.arbitrary RoutingSlot,
    Classical.arbitrary Tag, Classical.arbitrary Tag, Classical.arbitrary Payload⟩⟩

/-! ### Fixed-length routing slot shifts and multi-hop Sphinx correctness -/

/-- Insert `head` at slot `0` and shift existing routing slots right by one, keeping fixed length
`L` (discarding slot `L - 1`). -/
@[expose] def shiftRight {α : Type*} {L : ℕ} (head : α) (r : Fin L → α) : Fin L → α :=
  fun j => if h : j.val = 0 then head else r ⟨j.val - 1, by omega⟩

/-- Shift routing slots left by one (dropping slot `0`) and append `pad` at slot `L - 1`,
preserving fixed length `L`. -/
@[expose] def shiftLeftPad {α : Type*} {L : ℕ} (pad : α) (r : Fin L → α) : Fin L → α :=
  fun j => if h : j.val + 1 < L then r ⟨j.val + 1, h⟩ else pad

/-- Reading slot `0` of `shiftRight head r` returns `head`. -/
@[simp, scoped grind =]
theorem shiftRight_zero {α : Type*} {L : ℕ} (hL : 0 < L) (head : α) (r : Fin L → α) :
    shiftRight head r ⟨0, hL⟩ = head := rfl

/-- Reading slot `i + 1` of `shiftRight head r` returns `r i`. -/
@[scoped grind =]
theorem shiftRight_succ {α : Type*} {L : ℕ} (head : α) (r : Fin L → α) {i : ℕ} (hi : i + 1 < L) :
    shiftRight head r ⟨i + 1, hi⟩ = r ⟨i, by omega⟩ := by
  simp only [shiftRight, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]

/-- Reading slot `i` (`i + 1 < L`) of `shiftLeftPad pad r` returns `r (i + 1)`. -/
@[scoped grind =]
theorem shiftLeftPad_lt {α : Type*} {L : ℕ} (pad : α) (r : Fin L → α) {i : ℕ} (hi : i + 1 < L) :
    shiftLeftPad pad r ⟨i, by omega⟩ = r ⟨i + 1, hi⟩ := by
  simp only [shiftLeftPad, hi, ↓reduceDIte]

/-- Reading the final slot `L - 1` of `shiftLeftPad pad r` returns `pad`. -/
@[scoped grind =]
theorem shiftLeftPad_last {α : Type*} {L : ℕ} (hL : 0 < L) (pad : α) (r : Fin L → α) :
    shiftLeftPad pad r ⟨L - 1, by omega⟩ = pad := by
  have hnot : ¬ (L - 1 + 1 < L) := by omega
  simp only [shiftLeftPad, hnot, ↓reduceDIte]

/-- Shifting right and then shifting left recovers every slot `j` strictly before the end
(`j.val + 1 < L`). -/
@[scoped grind =]
theorem shiftLeftPad_shiftRight {α : Type*} {L : ℕ} (pad head : α) (r : Fin L → α) (j : Fin L)
    (hj : j.val + 1 < L) :
    shiftLeftPad pad (shiftRight head r) j = r j := by
  simp only [shiftLeftPad, hj, ↓reduceDIte, shiftRight, Nat.succ_ne_zero, Nat.add_sub_cancel,
    Fin.eta]

section SphinxAlgebra

variable {q L : ℕ} {G Slot Tag Payload : Type*}
  [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup Slot] [AddCommGroup Payload]

/-- **Algebraic Sphinx onion scheme** ([DanezisGoldberg2009]):
* `wrapHop` applies inverse blinding `b⁻¹ • α`, inserts `slot` at index `0` via `shiftRight`,
  masks all `L` routing slots with `routeMask`, sets `hopMac`, and masks `payload` by adding
  `payloadMask`.
* `peelHop` blinds `α ↦ b • α`, unmasks and shifts the routing vector left with trailing `padSlot`,
  sets `nextMac`, and unmasks `payload` by subtracting `payloadMask`. -/
@[expose] def sphinxScheme (q L : ℕ) (G Slot Tag Payload : Type*)
    [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup Slot] [AddCommGroup Payload] :
    OnionScheme G Slot Tag Payload (SphinxHopKey q L Slot Tag Payload) L where
  wrapHop key slot pkt :=
    ⟨⟨key.blinding⁻¹ • pkt.header.groupElem,
      fun j => shiftRight slot pkt.header.routingInfo j + key.routeMask j,
      key.hopMac⟩,
      pkt.payload + key.payloadMask⟩
  peelHop key pkt :=
    ⟨⟨key.blinding • pkt.header.groupElem,
      shiftLeftPad key.padSlot (fun j => pkt.header.routingInfo j - key.routeMask j),
      key.nextMac⟩,
      pkt.payload - key.payloadMask⟩

/-- Extract the active hop routing instruction at slot `0` by unmasking `routingInfo 0`. -/
@[expose] def extractHopSlot (hL : 0 < L) (key : SphinxHopKey q L Slot Tag Payload)
    (pkt : SphinxPacket G Slot Tag Payload L) : Slot :=
  pkt.header.routingInfo ⟨0, hL⟩ - key.routeMask ⟨0, hL⟩

/-- Verify the per-hop header authentication tag `pkt.header.mac` against `key.hopMac`. -/
@[expose] def verifyHopMac [DecidableEq Tag] (key : SphinxHopKey q L Slot Tag Payload)
    (pkt : SphinxPacket G Slot Tag Payload L) : Bool :=
  decide (pkt.header.mac = key.hopMac)

/-- Strip one payload mask layer directly from an `OnionLayer` snapshot. -/
@[expose] def peelOnionLayer (layer : OnionLayer (SphinxHopKey q L Slot Tag Payload) Payload Tag) :
    Payload :=
  layer.maskedPayload - layer.hopKey.payloadMask

/-- Wrapping a packet installs the exact hop MAC expected by `verifyHopMac`. -/
@[simp, scoped grind =]
theorem verifyHopMac_wrapHop [DecidableEq Tag] (key : SphinxHopKey q L Slot Tag Payload)
    (slot : Slot) (pkt : SphinxPacket G Slot Tag Payload L) :
    verifyHopMac key ((sphinxScheme q L G Slot Tag Payload).wrapHop key slot pkt) = true := by
  simp only [verifyHopMac, sphinxScheme, decide_true]

omit [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup Slot] [AddCommGroup Payload] in
/-- **Tampered hop MAC rejection**: replacing `pkt.header.mac` with any `badMac ≠ key.hopMac`
causes `verifyHopMac` to reject (`false`). -/
theorem verifyHopMac_tampered_false [DecidableEq Tag] (key : SphinxHopKey q L Slot Tag Payload)
    (pkt : SphinxPacket G Slot Tag Payload L) {badMac : Tag} (hne : badMac ≠ key.hopMac) :
    verifyHopMac key ⟨⟨pkt.header.groupElem, pkt.header.routingInfo, badMac⟩, pkt.payload⟩ =
      false := by
  simp only [verifyHopMac, decide_eq_false hne]

/-- Peeling the outermost `OnionLayer` of a wrapped packet recovers the exact inner payload. -/
@[simp, scoped grind =]
theorem peelOnionLayer_wrapHop (key : SphinxHopKey q L Slot Tag Payload) (slot : Slot)
    (pkt : SphinxPacket G Slot Tag Payload L) :
    peelOnionLayer (packetOnionLayer key
      ((sphinxScheme q L G Slot Tag Payload).wrapHop key slot pkt)) = pkt.payload := by
  simp only [peelOnionLayer, packetOnionLayer, sphinxScheme, add_sub_cancel_right]

/-- The `OnionLayer` snapshot of a wrapped packet carries `key.hopMac` as its tag. -/
@[simp, scoped grind =]
theorem packetOnionLayer_wrapHop_tag (key : SphinxHopKey q L Slot Tag Payload) (slot : Slot)
    (pkt : SphinxPacket G Slot Tag Payload L) :
    (packetOnionLayer key ((sphinxScheme q L G Slot Tag Payload).wrapHop key slot pkt)).tag =
      key.hopMac := rfl

/-- Single-hop round-trip on the group element: `peelHop` cancels `wrapHop`'s inverse blinding. -/
@[simp, scoped grind =]
theorem peelHop_wrapHop_groupElem (key : SphinxHopKey q L Slot Tag Payload) (slot : Slot)
    (pkt : SphinxPacket G Slot Tag Payload L) :
    ((sphinxScheme q L G Slot Tag Payload).peelHop key
      ((sphinxScheme q L G Slot Tag Payload).wrapHop key slot pkt)).header.groupElem =
        pkt.header.groupElem := by
  simp only [sphinxScheme, Units.smul_def, smul_smul, Units.mul_inv, one_smul]

/-- Single-hop round-trip on the payload: `peelHop` cancels `wrapHop`'s payload mask. -/
@[simp, scoped grind =]
theorem peelHop_wrapHop_payload (key : SphinxHopKey q L Slot Tag Payload) (slot : Slot)
    (pkt : SphinxPacket G Slot Tag Payload L) :
    ((sphinxScheme q L G Slot Tag Payload).peelHop key
      ((sphinxScheme q L G Slot Tag Payload).wrapHop key slot pkt)).payload = pkt.payload := by
  simp only [sphinxScheme, add_sub_cancel_right]

/-- Single-hop routing instruction recovery: unmasking slot `0` after `wrapHop` returns `slot`. -/
@[simp, scoped grind =]
theorem extractHopSlot_wrapHop (hL : 0 < L) (key : SphinxHopKey q L Slot Tag Payload) (slot : Slot)
    (pkt : SphinxPacket G Slot Tag Payload L) :
    extractHopSlot hL key ((sphinxScheme q L G Slot Tag Payload).wrapHop key slot pkt) = slot := by
  simp only [extractHopSlot, sphinxScheme, shiftRight_zero, add_sub_cancel_right]

/-- Single-hop routing tail recovery: for every slot `j` with `j.val + 1 < L`, peeling a wrapped
packet restores `pkt.header.routingInfo j`. -/
@[scoped grind =]
theorem peelHop_wrapHop_routingInfo (key : SphinxHopKey q L Slot Tag Payload) (slot : Slot)
    (pkt : SphinxPacket G Slot Tag Payload L) (j : Fin L) (hj : j.val + 1 < L) :
    ((sphinxScheme q L G Slot Tag Payload).peelHop key
      ((sphinxScheme q L G Slot Tag Payload).wrapHop key slot pkt)).header.routingInfo j =
        pkt.header.routingInfo j := by
  simp only [sphinxScheme, add_sub_cancel_right]
  exact shiftLeftPad_shiftRight key.padSlot slot pkt.header.routingInfo j hj

/-- Drop the first hop of a `(k + 1)`-hop `SphinxRoute`. -/
@[expose] def routeTail {NodeId Key : Type*} {k : ℕ} (route : SphinxRoute NodeId Key (k + 1)) :
    SphinxRoute NodeId Key k :=
  ⟨Fin.tail route.hops, Fin.tail route.sharedKeys⟩

/-- Multi-hop onion wrapping along a `k`-hop `SphinxRoute`: wraps from innermost hop `k - 1`
outward to hop `0` so hop `0` peels first. -/
@[expose] def wrapOnion : ∀ {k : ℕ},
    SphinxRoute Slot (SphinxHopKey q L Slot Tag Payload) k →
    SphinxPacket G Slot Tag Payload L →
    SphinxPacket G Slot Tag Payload L
  | 0, _, pkt => pkt
  | _ + 1, route, pkt =>
    (sphinxScheme q L G Slot Tag Payload).wrapHop (route.sharedKeys 0) (route.hops 0)
      (wrapOnion (routeTail route) pkt)

/-- Multi-hop hop-by-hop onion peeling along a `k`-hop `SphinxRoute` in order `0, 1, …, k - 1`. -/
@[expose] def peelRoute : ∀ {k : ℕ},
    SphinxRoute Slot (SphinxHopKey q L Slot Tag Payload) k →
    SphinxPacket G Slot Tag Payload L →
    SphinxPacket G Slot Tag Payload L
  | 0, _, pkt => pkt
  | _ + 1, route, pkt =>
    peelRoute (routeTail route)
      ((sphinxScheme q L G Slot Tag Payload).peelHop (route.sharedKeys 0) pkt)

/-- Record the routing instruction exposed at slot `0` at each hop `0, 1, …, k - 1` during
hop-by-hop peeling. -/
@[expose] def peelRouteSlots (hL : 0 < L) : ∀ {k : ℕ},
    SphinxRoute Slot (SphinxHopKey q L Slot Tag Payload) k →
    SphinxPacket G Slot Tag Payload L →
    Fin k → Slot
  | 0, _, _ => Fin.elim0
  | _ + 1, route, pkt =>
    Fin.cons (extractHopSlot hL (route.sharedKeys 0) pkt)
      (peelRouteSlots hL (routeTail route)
        ((sphinxScheme q L G Slot Tag Payload).peelHop (route.sharedKeys 0) pkt))

/-- `wrapOnion` at `0` hops is the identity. -/
@[simp, scoped grind =]
theorem wrapOnion_zero (route : SphinxRoute Slot (SphinxHopKey q L Slot Tag Payload) 0)
    (pkt : SphinxPacket G Slot Tag Payload L) :
    wrapOnion route pkt = pkt := rfl

/-- `peelRoute` at `0` hops is the identity. -/
@[simp, scoped grind =]
theorem peelRoute_zero (route : SphinxRoute Slot (SphinxHopKey q L Slot Tag Payload) 0)
    (pkt : SphinxPacket G Slot Tag Payload L) :
    peelRoute route pkt = pkt := rfl

/-- Shared congruence helper: any packet projection whose single-hop peel depends only on that
projection is preserved across multi-hop `peelRoute` executions. -/
private theorem peelRoute_proj_congr {α : Type*} (proj : SphinxPacket G Slot Tag Payload L → α)
    (hstep : ∀ (key : SphinxHopKey q L Slot Tag Payload) {p₁ p₂},
      proj p₁ = proj p₂ →
      proj ((sphinxScheme q L G Slot Tag Payload).peelHop key p₁) =
        proj ((sphinxScheme q L G Slot Tag Payload).peelHop key p₂)) :
    ∀ {m : ℕ} (r : SphinxRoute Slot (SphinxHopKey q L Slot Tag Payload) m)
      {p₁ p₂ : SphinxPacket G Slot Tag Payload L},
      proj p₁ = proj p₂ → proj (peelRoute r p₁) = proj (peelRoute r p₂)
  | 0, _, _, _, h => h
  | _ + 1, r, _, _, h => peelRoute_proj_congr proj hstep (routeTail r) (hstep (r.sharedKeys 0) h)

/-- **Algebraic multi-hop Sphinx payload correctness** ([DanezisGoldberg2009];
[CamenischLysyanskaya2005]): peeling a `k`-hop wrapped onion recovers the exact original payload. -/
theorem peelRoute_wrapOnion_payload : ∀ {k : ℕ}
    (route : SphinxRoute Slot (SphinxHopKey q L Slot Tag Payload) k)
    (pkt : SphinxPacket G Slot Tag Payload L),
    (peelRoute route (wrapOnion route pkt)).payload = pkt.payload
  | 0, _, _ => rfl
  | _ + 1, route, pkt =>
    (peelRoute_proj_congr SphinxPacket.payload (fun _ _ _ hp => by simp only [sphinxScheme, hp])
      (routeTail route) (peelHop_wrapHop_payload _ _ _)).trans
      (peelRoute_wrapOnion_payload (routeTail route) pkt)

/-- **Algebraic multi-hop Sphinx group-element correctness**: peeling a `k`-hop wrapped onion
recovers the exact initial group element `pkt.header.groupElem`. -/
theorem peelRoute_wrapOnion_groupElem : ∀ {k : ℕ}
    (route : SphinxRoute Slot (SphinxHopKey q L Slot Tag Payload) k)
    (pkt : SphinxPacket G Slot Tag Payload L),
    (peelRoute route (wrapOnion route pkt)).header.groupElem = pkt.header.groupElem
  | 0, _, _ => rfl
  | _ + 1, route, pkt =>
    (peelRoute_proj_congr (fun p => p.header.groupElem)
      (fun _ _ _ hg => by simp only [sphinxScheme, hg])
      (routeTail route) (peelHop_wrapHop_groupElem _ _ _)).trans
      (peelRoute_wrapOnion_groupElem (routeTail route) pkt)

/-- Two packets whose routing vectors agree on the first `k` slots (`k ≤ L`) expose identical
hop-by-hop routing slots across any `k`-hop `peelRouteSlots`. -/
private theorem peelRouteSlots_congr (hL : 0 < L) : ∀ {k : ℕ} (_hk : k ≤ L)
    (route : SphinxRoute Slot (SphinxHopKey q L Slot Tag Payload) k)
    {p₁ p₂ : SphinxPacket G Slot Tag Payload L},
    (∀ j : Fin L, j.val < k → p₁.header.routingInfo j = p₂.header.routingInfo j) →
    peelRouteSlots hL route p₁ = peelRouteSlots hL route p₂
  | 0, _, _, _, _, _ => funext fun i => Fin.elim0 i
  | k + 1, hk, route, p₁, p₂, hagree => by
    simp only [peelRouteSlots]
    have h0 : extractHopSlot hL (route.sharedKeys 0) p₁ =
        extractHopSlot hL (route.sharedKeys 0) p₂ := by
      simp only [extractHopSlot, hagree ⟨0, hL⟩ (Nat.zero_lt_succ k)]
    have htail :
        peelRouteSlots hL (routeTail route)
          ((sphinxScheme q L G Slot Tag Payload).peelHop (route.sharedKeys 0) p₁) =
        peelRouteSlots hL (routeTail route)
          ((sphinxScheme q L G Slot Tag Payload).peelHop (route.sharedKeys 0) p₂) := by
      refine peelRouteSlots_congr hL (Nat.le_of_succ_le hk) (routeTail route) fun j hj => ?_
      have hj1 : j.val + 1 < L := by omega
      simp only [sphinxScheme, shiftLeftPad, hj1, ↓reduceDIte]
      rw [hagree ⟨j.val + 1, hj1⟩ (Nat.succ_lt_succ hj)]
    rw [h0, htail]

/-- **Multi-hop Sphinx routing correctness** ([DanezisGoldberg2009]): whenever the route length
fits within the fixed header slot budget (`k ≤ L`, `0 < L`), peeling `wrapOnion route pkt` exposes
the exact routing instruction `route.hops i` at every hop `i : Fin k`. -/
theorem peelRoute_wrapOnion_routing (hL : 0 < L) : ∀ {k : ℕ} (_hk : k ≤ L)
    (route : SphinxRoute Slot (SphinxHopKey q L Slot Tag Payload) k)
    (pkt : SphinxPacket G Slot Tag Payload L),
    peelRouteSlots hL route (wrapOnion route pkt) = route.hops
  | 0, _, route, _ => funext fun i => Fin.elim0 i
  | k + 1, hk, route, pkt => by
    simp only [peelRouteSlots, wrapOnion, extractHopSlot_wrapHop]
    have htail :
        peelRouteSlots hL (routeTail route)
          ((sphinxScheme q L G Slot Tag Payload).peelHop (route.sharedKeys 0)
            ((sphinxScheme q L G Slot Tag Payload).wrapHop (route.sharedKeys 0) (route.hops 0)
              (wrapOnion (routeTail route) pkt))) =
        Fin.tail route.hops := by
      have hcongr := peelRouteSlots_congr hL (Nat.le_of_succ_le hk) (routeTail route)
        (p₁ := (sphinxScheme q L G Slot Tag Payload).peelHop (route.sharedKeys 0)
          ((sphinxScheme q L G Slot Tag Payload).wrapHop (route.sharedKeys 0) (route.hops 0)
            (wrapOnion (routeTail route) pkt)))
        (p₂ := wrapOnion (routeTail route) pkt)
        fun j hj => peelHop_wrapHop_routingInfo _ _ _ j (by omega)
      rw [hcongr]
      exact peelRoute_wrapOnion_routing hL (Nat.le_of_succ_le hk) (routeTail route) pkt
    rw [htail]
    exact Fin.cons_self_tail route.hops

end SphinxAlgebra

/-! ### Sphinx layered-encryption unlinkability game (`Game.advantage = 0`) -/

section SphinxUnlinkability

variable {q L n : ℕ} {G Slot Tag Payload : Type*}
  [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup Slot] [AddCommGroup Payload]

variable (q) in
/-- Honest Sphinx mix hop processing a batch of `n` packets: samples a uniform permutation
`π : Equiv.Perm (Fin n)` and uniform per-packet Sphinx keys `keys`, then outputs the shuffled
peeled packets. -/
@[expose] noncomputable def sphinxHopDist [NeZero q]
    [Fintype Slot] [Nonempty Slot] [Fintype Tag] [Nonempty Tag]
    [Fintype Payload] [Nonempty Payload]
    (pkts : Fin n → SphinxPacket G Slot Tag Payload L) :
    PMF (Fin n → SphinxPacket G Slot Tag Payload L) :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun π =>
    (PMF.uniformOfFintype (Fin n → SphinxHopKey q L Slot Tag Payload)).map fun keys i =>
      (sphinxScheme q L G Slot Tag Payload).peelHop (keys i) (pkts (π i))

/-- Canonical `Game`-based Sphinx onion unlinkability experiment: compares two input packet
batches `(pkts₀, pkts₁)` processed by a hop distribution `hopDist` and observed by
`distinguisher`. -/
@[expose] noncomputable def onionUnlinkabilityGame
    (hopDist : (Fin n → SphinxPacket G Slot Tag Payload L) →
      PMF (Fin n → SphinxPacket G Slot Tag Payload L))
    (pkts₀ pkts₁ : Fin n → SphinxPacket G Slot Tag Payload L)
    (distinguisher : (Fin n → SphinxPacket G Slot Tag Payload L) → Game)
    (bit : Bool) : Game :=
  (hopDist (if bit then pkts₁ else pkts₀)).bind distinguisher

/-- Re-keying bijection on `SphinxHopKey` transforming the peel of `pkt₁` into the peel of `pkt₀`
given a unit scalar `u` with `pkt₁.header.groupElem = u • pkt₀.header.groupElem`. -/
private def rekeyHopEquiv (u : (ZMod q)ˣ) (pkt₀ pkt₁ : SphinxPacket G Slot Tag Payload L) :
    SphinxHopKey q L Slot Tag Payload ≃ SphinxHopKey q L Slot Tag Payload where
  toFun k :=
    { blinding := k.blinding * u⁻¹
      routeMask := fun j => k.routeMask j + (pkt₁.header.routingInfo j - pkt₀.header.routingInfo j)
      padSlot := k.padSlot
      hopMac := k.hopMac
      nextMac := k.nextMac
      payloadMask := k.payloadMask + (pkt₁.payload - pkt₀.payload) }
  invFun k :=
    { blinding := k.blinding * u
      routeMask := fun j => k.routeMask j - (pkt₁.header.routingInfo j - pkt₀.header.routingInfo j)
      padSlot := k.padSlot
      hopMac := k.hopMac
      nextMac := k.nextMac
      payloadMask := k.payloadMask - (pkt₁.payload - pkt₀.payload) }
  left_inv k := by
    ext : 1
    · exact inv_mul_cancel_right k.blinding u
    · funext j; exact add_sub_cancel_right _ _
    · rfl
    · rfl
    · rfl
    · exact add_sub_cancel_right _ _
  right_inv k := by
    ext : 1
    · exact mul_inv_cancel_right k.blinding u
    · funext j; exact sub_add_cancel _ _
    · rfl
    · rfl
    · rfl
    · exact sub_add_cancel _ _

/-- Applying `rekeyHopEquiv` aligns `peelHop` on `pkt₁` with `peelHop` on `pkt₀`. -/
private theorem peelHop_rekeyHopEquiv {u : (ZMod q)ˣ}
    {pkt₀ pkt₁ : SphinxPacket G Slot Tag Payload L}
    (hu : pkt₁.header.groupElem = u • pkt₀.header.groupElem)
    (k : SphinxHopKey q L Slot Tag Payload) :
    (sphinxScheme q L G Slot Tag Payload).peelHop (rekeyHopEquiv u pkt₀ pkt₁ k) pkt₁ =
      (sphinxScheme q L G Slot Tag Payload).peelHop k pkt₀ := by
  refine SphinxPacket.ext (SphinxHeader.ext ?_ ?_ rfl) ?_
  · simp only [sphinxScheme, rekeyHopEquiv, Equiv.coe_fn_mk, hu, Units.smul_def, smul_smul,
      Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
  · simp only [sphinxScheme, rekeyHopEquiv, Equiv.coe_fn_mk]
    congr 1
    funext j
    abel
  · simp only [sphinxScheme, rekeyHopEquiv, Equiv.coe_fn_mk]
    abel

/-- **Exact Sphinx hop output invariance**: in a prime-order group `G` (`Fintype.card G = q`),
any two input batches `pkts₀, pkts₁` with nonzero header group elements yield identical outgoing
packet distributions under `sphinxHopDist`. -/
theorem sphinxHopDist_eq [Fact q.Prime] [Fintype G]
    [Fintype Slot] [Nonempty Slot] [Fintype Tag] [Nonempty Tag]
    [Fintype Payload] [Nonempty Payload]
    (hcard : Fintype.card G = q)
    {pkts₀ pkts₁ : Fin n → SphinxPacket G Slot Tag Payload L}
    (h₀ : ∀ i, (pkts₀ i).header.groupElem ≠ 0)
    (h₁ : ∀ i, (pkts₁ i).header.groupElem ≠ 0) :
    sphinxHopDist q pkts₀ = sphinxHopDist q pkts₁ := by
  have hex : ∀ i : Fin n, ∃ u : (ZMod q)ˣ,
      (pkts₁ i).header.groupElem = u • (pkts₀ i).header.groupElem := fun i => by
    obtain ⟨u, hu⟩ := (ZMod.exists_units_smul_eq_iff_ne_zero hcard (h₀ i)).mpr (h₁ i)
    exact ⟨u, hu.symm⟩
  choose u hu using hex
  simp only [sphinxHopDist]
  congr 1
  funext π
  let e : (Fin n → SphinxHopKey q L Slot Tag Payload) ≃
      (Fin n → SphinxHopKey q L Slot Tag Payload) :=
    Equiv.piCongrRight fun i => rekeyHopEquiv (u (π i)) (pkts₀ (π i)) (pkts₁ (π i))
  relabel_uniform e with keys
  funext i
  exact (peelHop_rekeyHopEquiv (hu (π i)) (keys i)).symm

/-- **Idealized uniform-key Sphinx hop unlinkability (`Game.advantage = 0`)**
([DanezisGoldberg2009]): under fresh uniform per-hop blinding and stream masks in a prime-order
group, any two nonzero-header packet batches are perfectly unlinkable (`Game.advantage = 0`). -/
theorem sphinx_onionUnlinkability_advantage_zero [Fact q.Prime] [Fintype G]
    [Fintype Slot] [Nonempty Slot] [Fintype Tag] [Nonempty Tag]
    [Fintype Payload] [Nonempty Payload]
    (hcard : Fintype.card G = q)
    {pkts₀ pkts₁ : Fin n → SphinxPacket G Slot Tag Payload L}
    (h₀ : ∀ i, (pkts₀ i).header.groupElem ≠ 0)
    (h₁ : ∀ i, (pkts₁ i).header.groupElem ≠ 0)
    (D : (Fin n → SphinxPacket G Slot Tag Payload L) → Game) :
    Game.advantage
      (onionUnlinkabilityGame (sphinxHopDist q) pkts₀ pkts₁ D false)
      (onionUnlinkabilityGame (sphinxHopDist q) pkts₀ pkts₁ D true) = 0 := by
  simp only [onionUnlinkabilityGame, Bool.false_eq_true, ↓reduceIte]
  rw [sphinxHopDist_eq hcard h₀ h₁, Game.advantage_self]

/-- **Concrete `0`-error `Game.IndistinguishableWithin` Sphinx unlinkability** over any
security-parameter-indexed family of prime-order groups and nonzero-header packet batches. -/
theorem sphinx_onionUnlinkability_indistinguishableWithin (qF : ℕ → ℕ) (LF nF : ℕ → ℕ)
    (GF SlotF TagF PayloadF : ℕ → Type*)
    [∀ m, Fact (qF m).Prime] [∀ m, Fintype (GF m)]
    [∀ m, AddCommGroup (GF m)] [∀ m, Module (ZMod (qF m)) (GF m)]
    [∀ m, AddCommGroup (SlotF m)] [∀ m, Fintype (SlotF m)] [∀ m, Nonempty (SlotF m)]
    [∀ m, Fintype (TagF m)] [∀ m, Nonempty (TagF m)]
    [∀ m, AddCommGroup (PayloadF m)] [∀ m, Fintype (PayloadF m)] [∀ m, Nonempty (PayloadF m)]
    (hcard : ∀ m, Fintype.card (GF m) = qF m)
    (pkts₀ pkts₁ : ∀ m, Fin (nF m) → SphinxPacket (GF m) (SlotF m) (TagF m) (PayloadF m) (LF m))
    (h₀ : ∀ m i, (pkts₀ m i).header.groupElem ≠ 0)
    (h₁ : ∀ m i, (pkts₁ m i).header.groupElem ≠ 0)
    {Adversary Resource : Type*} (Within : ℕ → Resource → Adversary → Prop)
    (D : Adversary → ∀ m,
      (Fin (nF m) → SphinxPacket (GF m) (SlotF m) (TagF m) (PayloadF m) (LF m)) → Game) :
    Game.IndistinguishableWithin
      (fun A m => onionUnlinkabilityGame (sphinxHopDist (qF m)) (pkts₀ m) (pkts₁ m) (D A m) false)
      (fun A m => onionUnlinkabilityGame (sphinxHopDist (qF m)) (pkts₀ m) (pkts₁ m) (D A m) true)
      Within (fun _ _ => 0) := by
  intro m _ A _
  rw [sphinx_onionUnlinkability_advantage_zero (hcard m) (h₀ m) (h₁ m) (D A m)]

end SphinxUnlinkability

/-! ### Verifiable `k`-server ElGamal mixnet cascade -/

/-- A single ElGamal mix server holding a batch permutation `perm` and fresh re-encryption
randomness `rand`. -/
@[ext]
structure MixServer (G : Type*) (q n : ℕ) where
  /-- Secret permutation applied to the `n` input ciphertexts. -/
  perm : Equiv.Perm (Fin n)
  /-- Per-ciphertext fresh ElGamal re-encryption randomness. -/
  rand : Fin n → ZMod q

/-- A `k`-server verifiable ElGamal mixnet cascade sharing generator `generator` and public key
`publicKey`. -/
@[ext]
structure VerifiableMixnet (G : Type*) (q n k : ℕ) where
  /-- Group generator `g`. -/
  generator : G
  /-- Mixnet public key `pk`. -/
  publicKey : G
  /-- Ordered cascade of `k` mix servers (`servers 0` mixes first). -/
  servers : Fin k → MixServer G q n

/-- Public transcript of a `k`-server mix cascade recording the initial ciphertext batch
(`boards 0`), each intermediate batch, and the final output batch (`boards (Fin.last k)`). -/
@[ext]
structure MixTranscript (G : Type*) (n k : ℕ) where
  /-- Sequence of `k + 1` ciphertext batches along the cascade. -/
  boards : Fin (k + 1) → Fin n → Ciphertext G

section MixnetCascade

variable {q n : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Execute one deterministic mix server step via `ElGamalMixnet.shuffle`. -/
@[expose] def mixStep (g pk : G) (s : MixServer G q n) (cts : Fin n → Ciphertext G) :
    Fin n → Ciphertext G :=
  shuffle g pk s.perm s.rand cts

/-- Execute a `k`-server mix cascade left-to-right (`servers 0`, then `Fin.tail servers`). -/
@[expose] def mixCascade (g pk : G) : ∀ {k : ℕ},
    (Fin k → MixServer G q n) → (Fin n → Ciphertext G) → (Fin n → Ciphertext G)
  | 0, _, cts => cts
  | _ + 1, servers, cts => mixCascade g pk (Fin.tail servers) (mixStep g pk (servers 0) cts)

/-- Execute a `VerifiableMixnet` cascade on an input ciphertext vector. -/
@[expose] def VerifiableMixnet.run {k : ℕ} (M : VerifiableMixnet G q n k)
    (cts : Fin n → Ciphertext G) : Fin n → Ciphertext G :=
  mixCascade M.generator M.publicKey M.servers cts

/-- `mixCascade` with `0` servers is the identity. -/
@[simp, scoped grind =]
theorem mixCascade_zero (g pk : G) (servers : Fin 0 → MixServer G q n)
    (cts : Fin n → Ciphertext G) :
    mixCascade g pk servers cts = cts := rfl

/-- `mixCascade` unfolds cleanly at `k + 1` servers. -/
@[simp, scoped grind =]
theorem mixCascade_succ {k : ℕ} (g pk : G) (servers : Fin (k + 1) → MixServer G q n)
    (cts : Fin n → Ciphertext G) :
    mixCascade g pk servers cts =
      mixCascade g pk (Fin.tail servers) (mixStep g pk (servers 0) cts) := rfl

/-- Compose two `MixServer` steps (`s₁` followed by `s₂`) into a single equivalent `MixServer`. -/
@[expose] def composeMixServer (s₁ s₂ : MixServer G q n) : MixServer G q n :=
  ⟨s₂.perm.trans s₁.perm, fun i => s₁.rand (s₂.perm i) + s₂.rand i⟩

/-- Single-step composition matches `ElGamalMixnet.shuffle_shuffle`. -/
@[simp, scoped grind =]
theorem mixStep_mixStep (g pk : G) (s₁ s₂ : MixServer G q n) (cts : Fin n → Ciphertext G) :
    mixStep g pk s₂ (mixStep g pk s₁ cts) = mixStep g pk (composeMixServer s₁ s₂) cts :=
  shuffle_shuffle g pk s₁.perm s₂.perm s₁.rand s₂.rand cts

/-- Collapse a `k`-server cascade into a single equivalent `MixServer`. -/
@[expose] def composeCascade : ∀ {k : ℕ}, (Fin k → MixServer G q n) → MixServer G q n
  | 0, _ => ⟨Equiv.refl (Fin n), fun _ => 0⟩
  | _ + 1, servers => composeMixServer (servers 0) (composeCascade (Fin.tail servers))

/-- **Cascade composition theorem**: executing a `k`-server cascade equals executing the single
collapsed server `composeCascade servers`. -/
theorem mixCascade_eq_mixStep_composeCascade : ∀ {k : ℕ} (g pk : G)
    (servers : Fin k → MixServer G q n) (cts : Fin n → Ciphertext G),
    mixCascade g pk servers cts = mixStep g pk (composeCascade servers) cts
  | 0, g, pk, _, cts => by
    funext i
    simp only [mixCascade_zero, mixStep, composeCascade, shuffle, Equiv.refl_apply, reEnc]
    change cts i = cts i + ⟨(0 : ZMod q) • g, (0 : ZMod q) • pk + 0⟩
    simp only [zero_smul, add_zero]
    exact (add_zero (cts i)).symm
  | _ + 1, g, pk, servers, cts => by
    rw [mixCascade_succ, mixCascade_eq_mixStep_composeCascade g pk (Fin.tail servers),
      mixStep_mixStep]
    rfl

/-- **Cascade multiset preservation** ([Chaum1981]): every `k`-server ElGamal mix cascade
preserves the exact multiset of plaintexts under `pk = sk • g`. -/
theorem map_dec_mixCascade : ∀ {k : ℕ} (g : G) (sk : ZMod q)
    (servers : Fin k → MixServer G q n) (cts : Fin n → Ciphertext G),
    (Finset.univ.val.map fun i => dec sk (mixCascade g (sk • g) servers cts i)) =
      Finset.univ.val.map fun i => dec sk (cts i)
  | 0, _, _, _, _ => rfl
  | _ + 1, g, sk, servers, cts => by
    rw [mixCascade_succ, map_dec_mixCascade g sk (Fin.tail servers), mixStep]
    exact map_dec_shuffle g sk (servers 0).perm (servers 0).rand cts

/-- **Mixnet execution multiset preservation**: running any `VerifiableMixnet` `M` whose public
key satisfies `M.publicKey = sk • M.generator` preserves the exact multiset of decrypted
plaintexts. -/
theorem VerifiableMixnet.map_dec_run {k : ℕ} (M : VerifiableMixnet G q n k) (sk : ZMod q)
    (hpk : M.publicKey = sk • M.generator) (cts : Fin n → Ciphertext G) :
    (Finset.univ.val.map fun i => dec sk (M.run cts i)) =
      Finset.univ.val.map fun i => dec sk (cts i) := by
  rw [VerifiableMixnet.run, hpk]
  exact map_dec_mixCascade M.generator sk M.servers cts

/-- **Mixnet execution collapse**: running `M : VerifiableMixnet G q n k` equals running the single
collapsed server `composeCascade M.servers`. -/
theorem VerifiableMixnet.run_eq_mixStep_composeCascade {k : ℕ} (M : VerifiableMixnet G q n k)
    (cts : Fin n → Ciphertext G) :
    M.run cts = mixStep M.generator M.publicKey (composeCascade M.servers) cts :=
  mixCascade_eq_mixStep_composeCascade M.generator M.publicKey M.servers cts

/-- Build the full `MixTranscript` of intermediate batches produced by executing `servers`
sequentially on `cts`. -/
@[expose] def mkMixTranscript (g pk : G) : ∀ {k : ℕ},
    (Fin k → MixServer G q n) → (Fin n → Ciphertext G) → MixTranscript G n k
  | 0, _, cts => ⟨fun _ => cts⟩
  | _ + 1, servers, cts =>
    ⟨Fin.cons cts (mkMixTranscript g pk (Fin.tail servers) (mixStep g pk (servers 0) cts)).boards⟩

/-- Build the public `MixTranscript` produced by running `M : VerifiableMixnet G q n k` on `cts`. -/
@[expose] def VerifiableMixnet.transcript {k : ℕ} (M : VerifiableMixnet G q n k)
    (cts : Fin n → Ciphertext G) : MixTranscript G n k :=
  mkMixTranscript M.generator M.publicKey M.servers cts

/-- The initial board of `mkMixTranscript` is `cts`. -/
@[simp, scoped grind =]
theorem mkMixTranscript_boards_zero : ∀ {k : ℕ} (g pk : G) (servers : Fin k → MixServer G q n)
    (cts : Fin n → Ciphertext G),
    (mkMixTranscript g pk servers cts).boards 0 = cts
  | 0, _, _, _, _ => rfl
  | _ + 1, _, _, _, _ => rfl

/-- The final board of `mkMixTranscript` equals `mixCascade`. -/
theorem mkMixTranscript_boards_last : ∀ {k : ℕ} (g pk : G) (servers : Fin k → MixServer G q n)
    (cts : Fin n → Ciphertext G),
    (mkMixTranscript g pk servers cts).boards (Fin.last k) = mixCascade g pk servers cts
  | 0, _, _, _, _ => rfl
  | k + 1, g, pk, servers, cts => by
    simp only [← Fin.succ_last, mkMixTranscript, Fin.cons_succ, mkMixTranscript_boards_last,
      mixCascade_succ]

/-- Algebraic per-hop shuffle verification: accepts iff `outCts = mixStep g pk proof inCts`
(modeling an idealized sound zero-knowledge proof of shuffle). -/
@[expose] def verifyMixHop [DecidableEq G] (g pk : G) (inCts outCts : Fin n → Ciphertext G)
    (proof : MixServer G q n) : Bool :=
  decide (outCts = mixStep g pk proof inCts)

/-- Verify every hop `i : Fin k` in a `k`-server `MixTranscript` against per-hop proofs. -/
@[expose] def verifyMixCascade [DecidableEq G] {k : ℕ} (g pk : G)
    (tr : MixTranscript G n k) (proofs : Fin k → MixServer G q n) : Bool :=
  decide (∀ i : Fin k, verifyMixHop g pk (tr.boards i.castSucc) (tr.boards i.succ) (proofs i) =
    true)

/-- **Transcript verification completeness for `VerifiableMixnet`**: the transcript produced by
`M.transcript cts` passes `verifyMixCascade M.generator M.publicKey _ M.servers`. -/
theorem VerifiableMixnet.verifyMixCascade_transcript [DecidableEq G] {k : ℕ}
    (M : VerifiableMixnet G q n k) (cts : Fin n → Ciphertext G) :
    verifyMixCascade M.generator M.publicKey (M.transcript cts) M.servers = true := by
  have hall : ∀ {m : ℕ} (g pk : G) (servers : Fin m → MixServer G q n)
      (inCts : Fin n → Ciphertext G) (i : Fin m),
      verifyMixHop g pk ((mkMixTranscript g pk servers inCts).boards i.castSucc)
        ((mkMixTranscript g pk servers inCts).boards i.succ) (servers i) = true := by
    intro m
    induction m with
    | zero => intro _ _ _ _ i; exact Fin.elim0 i
    | succ m ih =>
      intro g pk servers inCts i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [verifyMixHop, mkMixTranscript, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ,
          mkMixTranscript_boards_zero, decide_true]
      · simp only [mkMixTranscript, Fin.castSucc_succ, Fin.cons_succ]
        exact ih g pk (Fin.tail servers) (mixStep g pk (servers 0) inCts) j
  rw [verifyMixCascade, VerifiableMixnet.transcript, decide_eq_true_eq]
  exact hall M.generator M.publicKey M.servers cts

/-- **Verifiable cascade transcript soundness**: if every hop in `tr` passes `verifyMixHop` under
`pk = sk • g`, then the final output board `tr.boards (Fin.last k)` has the exact same multiset of
decrypted plaintexts as the input board `tr.boards 0`. -/
theorem verifyMixCascade_preserves_multiset [DecidableEq G] {k : ℕ} (g : G) (sk : ZMod q)
    (tr : MixTranscript G n k) (proofs : Fin k → MixServer G q n)
    (hver : verifyMixCascade g (sk • g) tr proofs = true) :
    (Finset.univ.val.map fun i => dec sk (tr.boards (Fin.last k) i)) =
      Finset.univ.val.map fun i => dec sk (tr.boards 0 i) := by
  have hall : ∀ i : Fin k,
      tr.boards i.succ = mixStep g (sk • g) (proofs i) (tr.boards i.castSucc) := fun i =>
    of_decide_eq_true ((of_decide_eq_true hver) i)
  have hstep : ∀ m : ℕ, (hm : m ≤ k) →
      (Finset.univ.val.map fun i => dec sk (tr.boards ⟨m, Nat.lt_succ_of_le hm⟩ i)) =
        Finset.univ.val.map fun i => dec sk (tr.boards 0 i) := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      have hm' : m < k := Nat.lt_of_succ_le hm
      have hEq : tr.boards ⟨m + 1, Nat.lt_succ_of_le hm⟩ =
          mixStep g (sk • g) (proofs ⟨m, hm'⟩)
            (tr.boards ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hm')⟩) :=
        hall ⟨m, hm'⟩
      rw [hEq, mixStep, map_dec_shuffle, ih (Nat.le_of_lt hm')]
  exact hstep k le_rfl

/-! ### Honest-node mixnet cascade anonymity (`Game.advantage = 0`) -/

variable (q) in
/-- Probabilistic `k`-server mix cascade where servers with `honest i = true` run an honest uniform
ElGamal shuffle (`ElGamalMixnet.shuffleDist`) and corrupted servers (`honest i = false`) run their
fixed adversarial `corrupt i : MixServer G q n`. -/
@[expose] noncomputable def mixCascadeDist [NeZero q] (g pk : G) : ∀ {k : ℕ},
    (Fin k → Bool) → (Fin k → MixServer G q n) → (Fin n → Ciphertext G) →
    PMF (Fin n → Ciphertext G)
  | 0, _, _, cts => PMF.pure cts
  | _ + 1, honest, corrupt, cts =>
    (if honest 0 then shuffleDist q g pk cts else PMF.pure (mixStep g pk (corrupt 0) cts)).bind
      (mixCascadeDist g pk (Fin.tail honest) (Fin.tail corrupt))

variable (q) in
/-- Canonical `Game`-based mixnet cascade unlinkability experiment. -/
@[expose] noncomputable def mixnetUnlinkabilityGame [NeZero q] {k : ℕ} (g pk : G)
    (honest : Fin k → Bool) (corrupt : Fin k → MixServer G q n)
    (cts₀ cts₁ : Fin n → Ciphertext G)
    (distinguisher : (Fin n → Ciphertext G) → Game) (bit : Bool) : Game :=
  (mixCascadeDist q g pk honest corrupt (if bit then cts₁ else cts₀)).bind distinguisher

/-- **Honest-mix-node cascade distribution invariance** ([Chaum1981]): in a `k`-server ElGamal
cascade with surjective `c ↦ c • g`, if **at least one** server `j : Fin k` is honest
(`honest j = true`), then any two input ciphertext batches whose decryptions under `sk` agree up to
a permutation `σ` yield **identical** cascade output laws — regardless of the `k - 1` corrupt
servers' chosen permutations and randomness, and even against an observer knowing `sk`. -/
theorem mixCascadeDist_eq_of_honest_node [NeZero q] : ∀ {k : ℕ} {g : G},
    (Function.Surjective fun c : ZMod q => c • g) → (sk : ZMod q) →
    (honest : Fin k → Bool) → (corrupt : Fin k → MixServer G q n) →
    (∃ j : Fin k, honest j = true) →
    ∀ {cts₀ cts₁ : Fin n → Ciphertext G} (σ : Equiv.Perm (Fin n)),
    (∀ i, dec sk (cts₀ i) = dec sk (cts₁ (σ i))) →
    mixCascadeDist q g (sk • g) honest corrupt cts₀ =
      mixCascadeDist q g (sk • g) honest corrupt cts₁
  | 0, _, _, _, _, _, ⟨j, _⟩, _, _, _, _ => Fin.elim0 j
  | k + 1, g, hg, sk, honest, corrupt, ⟨j, hj⟩, cts₀, cts₁, σ, hσ => by
    simp only [mixCascadeDist]
    by_cases h0 : honest 0 = true
    · simp only [h0, ↓reduceIte]
      rw [shuffleDist_eq_of_perm hg sk σ hσ]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
      have hjne : j ≠ 0 := fun heq => h0 (heq ▸ hj)
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq_of_ne_zero hjne
      have hhonestTail : ∃ j' : Fin k, Fin.tail honest j' = true := ⟨j', hj⟩
      let π := (corrupt 0).perm
      let σ' : Equiv.Perm (Fin n) := (π.trans σ).trans π.symm
      refine mixCascadeDist_eq_of_honest_node hg sk (Fin.tail honest) (Fin.tail corrupt)
        hhonestTail σ' fun i => ?_
      simp only [mixStep, shuffle, dec_reEnc, σ', π, Equiv.trans_apply, Equiv.apply_symm_apply]
      exact hσ ((corrupt 0).perm i)

/-- **Exact `0`-advantage honest-node mixnet unlinkability** ([Chaum1981]): whenever at least one
server in a `k`-server cascade is honest and `c ↦ c • g` is surjective, any two plaintext-permuted
input batches have distinguishing advantage `0`. -/
theorem mixnetUnlinkability_advantage_zero_of_honest_node [NeZero q] {k : ℕ} {g : G}
    (hg : Function.Surjective fun c : ZMod q => c • g) (sk : ZMod q)
    (honest : Fin k → Bool) (corrupt : Fin k → MixServer G q n)
    (hhonest : ∃ j : Fin k, honest j = true)
    {cts₀ cts₁ : Fin n → Ciphertext G} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, dec sk (cts₀ i) = dec sk (cts₁ (σ i)))
    (D : (Fin n → Ciphertext G) → Game) :
    Game.advantage
      (mixnetUnlinkabilityGame q g (sk • g) honest corrupt cts₀ cts₁ D false)
      (mixnetUnlinkabilityGame q g (sk • g) honest corrupt cts₀ cts₁ D true) = 0 := by
  simp only [mixnetUnlinkabilityGame, Bool.false_eq_true, ↓reduceIte]
  rw [mixCascadeDist_eq_of_honest_node hg sk honest corrupt hhonest σ hσ, Game.advantage_self]

/-- **Concrete `0`-error `Game.IndistinguishableWithin` mixnet cascade anonymity** over any
security-parameter-indexed family of groups and cascades containing at least one honest server. -/
theorem mixnetUnlinkability_indistinguishableWithin_of_honest_node (qF nF kF : ℕ → ℕ)
    (GF : ℕ → Type*) (gF : ∀ m, GF m) (skF : ∀ m, ZMod (qF m))
    [∀ m, NeZero (qF m)] [∀ m, AddCommGroup (GF m)] [∀ m, Module (ZMod (qF m)) (GF m)]
    (honestF : ∀ m, Fin (kF m) → Bool)
    (corruptF : ∀ m, Fin (kF m) → MixServer (GF m) (qF m) (nF m))
    (cts₀ cts₁ : ∀ m, Fin (nF m) → Ciphertext (GF m))
    (hg : ∀ m, Function.Surjective fun c : ZMod (qF m) => c • gF m)
    (hhonest : ∀ m, ∃ j : Fin (kF m), honestF m j = true)
    (hperm : ∀ m, ∃ σ : Equiv.Perm (Fin (nF m)),
      ∀ i, dec (skF m) (cts₀ m i) = dec (skF m) (cts₁ m (σ i)))
    {Adversary Resource : Type*} (Within : ℕ → Resource → Adversary → Prop)
    (D : Adversary → ∀ m, (Fin (nF m) → Ciphertext (GF m)) → Game) :
    Game.IndistinguishableWithin
      (fun A m => mixnetUnlinkabilityGame (qF m) (gF m) (skF m • gF m)
        (honestF m) (corruptF m) (cts₀ m) (cts₁ m) (D A m) false)
      (fun A m => mixnetUnlinkabilityGame (qF m) (gF m) (skF m • gF m)
        (honestF m) (corruptF m) (cts₀ m) (cts₁ m) (D A m) true)
      Within (fun _ _ => 0) := by
  intro m _ A _
  obtain ⟨σ, hσ⟩ := hperm m
  exact (mixnetUnlinkability_advantage_zero_of_honest_node (hg m) (skF m) (honestF m) (corruptF m)
    (hhonest m) σ hσ (D A m)).le

end MixnetCascade

/-! ### Checked negative attack witnesses (`Game.advantage = 1`) and non-vacuity (`< 1`) -/

section Witnesses

/-- Broken onion hop that omits blinding, stream masking, and permutation (returning incoming
packets verbatim). -/
@[expose] noncomputable def brokenOnionHopDist {L n : ℕ} {G Slot Tag Payload : Type*}
    (pkts : Fin n → SphinxPacket G Slot Tag Payload L) :
    PMF (Fin n → SphinxPacket G Slot Tag Payload L) :=
  PMF.pure pkts

/-- **Negative attack witness for broken Sphinx onion hop (`Game.advantage = 1`)**: omitting
blinding, masking, and permutation allows distinguishing two swapped packet batches with distinct
header group elements `α₀ ≠ α₁` with exact advantage `1`. -/
theorem brokenOnion_unlinkability_advantage_one {L : ℕ} {G Slot Tag Payload : Type*}
    [DecidableEq G] {α₀ α₁ : G} (hne : α₀ ≠ α₁) (r : Fin L → Slot) (t : Tag) (m : Payload) :
    let p₀ : SphinxPacket G Slot Tag Payload L := ⟨⟨α₀, r, t⟩, m⟩
    let p₁ : SphinxPacket G Slot Tag Payload L := ⟨⟨α₁, r, t⟩, m⟩
    let D : (Fin 2 → SphinxPacket G Slot Tag Payload L) → Game :=
      fun out => PMF.pure (decide ((out 0).header.groupElem = α₀))
    Game.advantage
      (onionUnlinkabilityGame brokenOnionHopDist ![p₀, p₁] ![p₁, p₀] D false)
      (onionUnlinkabilityGame brokenOnionHopDist ![p₀, p₁] ![p₁, p₀] D true) = 1 := by
  intro p₀ p₁ D
  have hL :
      onionUnlinkabilityGame brokenOnionHopDist ![p₀, p₁] ![p₁, p₀] D false = PMF.pure true := by
    simp [onionUnlinkabilityGame, brokenOnionHopDist, D, p₀]
  have hR :
      onionUnlinkabilityGame brokenOnionHopDist ![p₀, p₁] ![p₁, p₀] D true = PMF.pure false := by
    simp [onionUnlinkabilityGame, brokenOnionHopDist, D, p₁, hne.symm]
  rw [hL, hR]
  exact Game.advantage_pure_of_ne Bool.false_ne_true.symm

/-- Identity mix server applying the trivial permutation and zero re-encryption randomness. -/
@[expose] def idMixServer (G : Type*) (q n : ℕ) : MixServer G q n :=
  ⟨Equiv.refl (Fin n), fun _ => 0⟩

/-- **Negative attack witness for all-corrupt / identity mixnet (`Game.advantage = 1`)**: when NO
server in a `k`-server cascade is honest (`honest := fun _ => false`) and all servers omit
permutation and re-encryption (`idMixServer`), swapping two ciphertexts with distinct plaintexts
`m₀ ≠ m₁` breaks `mixnetUnlinkabilityGame` with exact advantage `1`. -/
theorem allCorruptMixnet_unlinkability_advantage_one {q k : ℕ} [NeZero q] {G : Type*}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] (g : G) (sk : ZMod q)
    {m₀ m₁ : G} (hne : m₀ ≠ m₁) :
    let ct₀ := enc g (sk • g) m₀ (0 : ZMod q)
    let ct₁ := enc g (sk • g) m₁ (0 : ZMod q)
    let D : (Fin 2 → Ciphertext G) → Game :=
      fun out => PMF.pure (decide (dec sk (out 0) = m₀))
    Game.advantage
      (mixnetUnlinkabilityGame q g (sk • g) (fun _ : Fin k => false)
        (fun _ => idMixServer G q 2) ![ct₀, ct₁] ![ct₁, ct₀] D false)
      (mixnetUnlinkabilityGame q g (sk • g) (fun _ : Fin k => false)
        (fun _ => idMixServer G q 2) ![ct₀, ct₁] ![ct₁, ct₀] D true) = 1 := by
  intro ct₀ ct₁ D
  have hIdStep (cts : Fin 2 → Ciphertext G) :
      mixStep g (sk • g) (idMixServer G q 2) cts = cts := by
    funext i
    simp only [mixStep, idMixServer, shuffle, Equiv.refl_apply, reEnc]
    change cts i + ⟨(0 : ZMod q) • g, (0 : ZMod q) • (sk • g) + 0⟩ = cts i
    simp only [zero_smul, add_zero]
    exact add_zero (cts i)
  have hAllFalse : ∀ m (cts : Fin 2 → Ciphertext G),
      mixCascadeDist q g (sk • g) (fun _ : Fin m => false) (fun _ => idMixServer G q 2) cts =
        PMF.pure cts := by
    intro m
    induction m with
    | zero => intro cts; rfl
    | succ m ih =>
      intro cts
      simp only [mixCascadeDist, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, hIdStep]
      exact ih cts
  simp only [mixnetUnlinkabilityGame, Bool.false_eq_true, ↓reduceIte, hAllFalse, PMF.pure_bind,
    D, Matrix.cons_val_zero, ct₀, ct₁, dec_enc, decide_true, decide_eq_false hne.symm]
  exact Game.advantage_pure_of_ne Bool.false_ne_true.symm

/-- **Concrete non-vacuity witness for honest Sphinx hop (`Game.advantage = 0 < 1`)**: over the
prime-order group `ZMod 5` with `L = 3` routing slots and `n = 2` packets carrying distinct
nonzero headers `(1, 2)` vs `(2, 1)`, an honest Sphinx hop achieves `Game.advantage < 1`. -/
theorem honestSphinx_unlinkability_nonvacuous
    (D : (Fin 2 → SphinxPacket (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) 3) → Game) :
    let p₀ : SphinxPacket (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) 3 := ⟨⟨1, fun _ => 0, 0⟩, 0⟩
    let p₁ : SphinxPacket (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) 3 := ⟨⟨2, fun _ => 1, 1⟩, 1⟩
    Game.advantage
      (onionUnlinkabilityGame (sphinxHopDist 5) ![p₀, p₁] ![p₁, p₀] D false)
      (onionUnlinkabilityGame (sphinxHopDist 5) ![p₀, p₁] ![p₁, p₀] D true) < 1 := by
  intro p₀ p₁
  have h1 : (1 : ZMod 5) ≠ 0 := by decide
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h₀ : ∀ i : Fin 2, ((![p₀, p₁] : Fin 2 → _) i).header.groupElem ≠ 0 := by
    intro i
    fin_cases i
    · exact h1
    · exact h2
  have h₁ : ∀ i : Fin 2, ((![p₁, p₀] : Fin 2 → _) i).header.groupElem ≠ 0 := by
    intro i
    fin_cases i
    · exact h2
    · exact h1
  rw [sphinx_onionUnlinkability_advantage_zero (ZMod.card 5) h₀ h₁ D]
  exact zero_lt_one

/-- **Concrete non-vacuity witness for honest 3-server ElGamal mixnet (`Game.advantage = 0 < 1`)**:
over `ZMod 5` (`g = 1`, `sk = 3`), in a 3-server cascade where servers `0` and `2` are corrupted
(`honest := ![false, true, false]`) and only middle server `1` is honest, swapping ciphertexts
encrypting `0` and `1` achieves `Game.advantage < 1` for every distinguisher `D`. -/
theorem honestMixnet_unlinkability_nonvacuous
    (corrupt : Fin 3 → MixServer (ZMod 5) 5 2)
    (D : (Fin 2 → Ciphertext (ZMod 5)) → Game) :
    let ct₀ := enc (1 : ZMod 5) ((3 : ZMod 5) • (1 : ZMod 5)) (0 : ZMod 5) (0 : ZMod 5)
    let ct₁ := enc (1 : ZMod 5) ((3 : ZMod 5) • (1 : ZMod 5)) (1 : ZMod 5) (0 : ZMod 5)
    Game.advantage
      (mixnetUnlinkabilityGame 5 (1 : ZMod 5) ((3 : ZMod 5) • (1 : ZMod 5))
        ![false, true, false] corrupt ![ct₀, ct₁] ![ct₁, ct₀] D false)
      (mixnetUnlinkabilityGame 5 (1 : ZMod 5) ((3 : ZMod 5) • (1 : ZMod 5))
        ![false, true, false] corrupt ![ct₀, ct₁] ![ct₁, ct₀] D true) < 1 := by
  intro ct₀ ct₁
  have hg : Function.Surjective fun c : ZMod 5 => c • (1 : ZMod 5) :=
    fun y => ⟨y, by simp only [smul_eq_mul, mul_one]⟩
  have hhonest : ∃ j : Fin 3, (![false, true, false] : Fin 3 → Bool) j = true := ⟨1, rfl⟩
  have hperm : ∀ i : Fin 2,
      dec (3 : ZMod 5) ((![ct₀, ct₁] : Fin 2 → _) i) =
        dec (3 : ZMod 5) ((![ct₁, ct₀] : Fin 2 → _) (Equiv.swap (0 : Fin 2) 1 i)) := by
    intro i; fin_cases i <;> rfl
  rw [mixnetUnlinkability_advantage_zero_of_honest_node hg (3 : ZMod 5) ![false, true, false]
    corrupt hhonest (Equiv.swap (0 : Fin 2) 1) hperm D]
  exact zero_lt_one

end Witnesses

end Cslib.Crypto.Protocols.Voting.SphinxOnion
