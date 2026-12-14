/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Protocol
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Tactic.RealizePPT

/-!
# Certified Binary Word Ports for `fAuthGMW`-Hybrid Malicious GMW and `fsfe`

Defines total polynomial-time binary `WordPort` presentations for the ideal SFE functionality
`fsfe (MPC.circuitFunctionality n wIn wOut C)` (`sfeInputPort`, `sfePartyPort`, `sfeBackPort`,
`gmwAuthIdealNetPort`), the authenticated committed-wire functionality `fAuthGMW`
(`authGMWInputPort`, `authGMWPartyPort`, `authGMWBackPort`, `authGMWNetPort`), and the real
`fAuthGMW`-hybrid network (`gmwAuthRealNetPort`), together with finiteness witnesses and constant
encoded reply-length bounds for `GMWAuthIdealR n wOut` and `GMWAuthRealR n wOut`.

## Model boundary

Every construction belongs to this library's static-corruption, fixed-rank (`n ≥ 1`, `[NeZero n]`),
pull-based, uniform strict-PPT word model (`CslibFrontier/Crypto/Protocols/UC/PPT.lean`). No
equivalence with interactive Turing machine UC ([Canetti2020]) is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.bitStringDecoder`: total polynomial-time decoder for fixed-width
  bitstrings `BitString k` under `encBitString k`.
* `Cslib.Crypto.Protocols.UC.sfeStatusDecoder`,
  `Cslib.Crypto.Protocols.UC.authGMWGateOpDecoder`,
  `Cslib.Crypto.Protocols.UC.authGMWOutputEquiv`: total decoders and equivalences for
  `SFEStatus n`, `AuthGMWGateOp`, and `AuthGMWOutput`.
* `Cslib.Crypto.Protocols.UC.sfeInputPort`, `Cslib.Crypto.Protocols.UC.sfePartyPort`,
  `Cslib.Crypto.Protocols.UC.sfeBackPort`, `Cslib.Crypto.Protocols.UC.gmwAuthIdealNetPort`:
  binary word ports for `fsfe (MPC.circuitFunctionality n wIn wOut C)`.
* `Cslib.Crypto.Protocols.UC.authGMWInputPort`, `Cslib.Crypto.Protocols.UC.authGMWPartyPort`,
  `Cslib.Crypto.Protocols.UC.authGMWBackPort`, `Cslib.Crypto.Protocols.UC.authGMWNetPort`,
  `Cslib.Crypto.Protocols.UC.gmwAuthUnitPort`, `Cslib.Crypto.Protocols.UC.gmwAuthRealNetPort`:
  binary word ports for `fAuthGMW` and `maliciousGMWAuthProtocol`.

## Main results

* `Cslib.Crypto.Protocols.UC.finite_sfeInput`, `Cslib.Crypto.Protocols.UC.finite_sfeOutput`,
  `Cslib.Crypto.Protocols.UC.finite_sfeBackdoor`,
  `Cslib.Crypto.Protocols.UC.finite_sfeBackdoorReply`,
  `Cslib.Crypto.Protocols.UC.finite_gmwAuthIdealQ`,
  `Cslib.Crypto.Protocols.UC.finite_gmwAuthIdealR`,
  `Cslib.Crypto.Protocols.UC.finite_authGMWOutput`,
  `Cslib.Crypto.Protocols.UC.finite_authGMWBackR`,
  `Cslib.Crypto.Protocols.UC.finite_gmwAuthRealR`,
  `Cslib.Crypto.Protocols.UC.finite_finGateOp`,
  `Cslib.Crypto.Protocols.UC.finite_finWireOp`,
  `Cslib.Crypto.Protocols.UC.finite_boundedAuthState`: finiteness witnesses for fixed `n, wIn, wOut,
  M`.
* `Cslib.Crypto.Protocols.UC.length_sfePartyPort_reply_le`,
  `Cslib.Crypto.Protocols.UC.length_gmwAuthIdealNetPort_reply_le`,
  `Cslib.Crypto.Protocols.UC.length_authGMWPartyPort_reply_le`,
  `Cslib.Crypto.Protocols.UC.length_authGMWBackPort_reply_le`,
  `Cslib.Crypto.Protocols.UC.length_authGMWNetPort_reply_le`,
  `Cslib.Crypto.Protocols.UC.length_gmwAuthRealNetPort_reply_le`: constant reply-length bounds.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC framework context.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  (printed pp. 1043–1044): ideal SFE specification adapted by `fsfe`.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707): multi-party Boolean circuit evaluation.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Fixed-width bitstring decoder -/

private def bitPad : ℕ → List Bool → List Bool
  | 0, _ => []
  | k + 1, w => w.headD false :: bitPad k w.tail

private theorem bitPad_eq_ofFn (k : ℕ) (w : List Bool) :
    bitPad k w = List.ofFn (fun i : Fin k => w.getD i.val false) := by
  induction k generalizing w with
  | zero => simp [bitPad]
  | succ k ih =>
    rw [bitPad, ih w.tail, List.ofFn_succ]
    refine congrArg₂ (· :: ·) ?_ (congrArg List.ofFn (funext fun i => ?_))
    · cases w <;> rfl
    · cases w <;> simp

private theorem computable_bitPad (k : ℕ) :
    ComputableInPolyTime (bitPad k) encBits encBits := by
  induction k with
  | zero => exact ComputableInPolyTime.const []
  | succ k ih =>
    have hrec : ComputableInPolyTime (fun w : List Bool => bitPad k w.tail) encBits encBits :=
      ih.comp ComputableInPolyTime.bitsTail
    exact (by realize_ppt :
      ComputableInPolyTime (fun w : List Bool => w.headD false :: bitPad k w.tail) encBits encBits)

/-- Total polynomial-time decoder for fixed-width bitstrings `BitString k` under
`encBitString k`. -/
def bitStringDecoder (k : ℕ) : Decoder (encBitString k) where
  decode w := fun i => w.getD i.val false
  decode_enc x := funext fun i => by
    simp [encBitString_apply, List.getD_eq_getElem?_getD]
  computable := ((computable_bitPad k).of_enc_eq fun w => by
    simp [encBitString_apply, bitPad_eq_ofFn]).exists_degree

/-- Pointwise decoding formula for `bitStringDecoder`. -/
theorem bitStringDecoder_decode_eq (k : ℕ) (w : List Bool) (i : Fin k) :
    (bitStringDecoder k).decode w i = w.getD i.val false := by
  dsimp only [bitStringDecoder]

/-! ### Decoders and payload equivalences for `fsfe` -/

/-- Sum equivalence between `SFEInput In` and `Option In` (`input v ↦ some v`, `query ↦ none`). -/
@[expose] def sfeInputEquiv (In : Type) : SFEInput In ≃ Option In :=
  port_equiv% (SFEInput In ≃ Option In)
    | .input v <=> some v
    | .query <=> none

/-- Sum equivalence between `SFEOutput Out` and `Option Out`
(`output v ↦ some v`, `aborted ↦ none`). -/
@[expose] def sfeOutputEquiv (Out : Type) : SFEOutput Out ≃ Option Out :=
  port_equiv% (SFEOutput Out ≃ Option Out)
    | .output v <=> some v
    | .aborted <=> none

/-- Sum equivalence between `SFEBackdoor n` and `Option (Option (Fin n))`
(`query ↦ none`, `abort ↦ some none`, `deliver i ↦ some (some i)`). -/
@[expose] def sfeBackdoorEquiv (n : ℕ) : SFEBackdoor n ≃ Option (Option (Fin n)) :=
  port_equiv% (SFEBackdoor n ≃ Option (Option (Fin n)))
    | .query <=> none
    | .abort <=> some none
    | .deliver i <=> some (some i)

/-- Binary encoding and total polynomial-time decoder for `SFEStatus n`. -/
dec_structure encSFEStatus sfeStatusDecoder (n : ℕ) : SFEStatus n where
  submitted : (bitStringDecoder n), delivered : (bitStringDecoder n), aborted : Decoder.bool

/-- Sum equivalence between `SFEBackdoorReply n` and `Option (SFEStatus n)`
(`ack ↦ none`, `status st ↦ some st`). -/
@[expose] def sfeBackdoorReplyEquiv (n : ℕ) : SFEBackdoorReply n ≃ Option (SFEStatus n) :=
  port_equiv% (SFEBackdoorReply n ≃ Option (SFEStatus n))
    | .ack <=> none
    | .status st <=> some st

/-! ### Decoders and payload equivalences for `fAuthGMW` -/

/-- Binary encoding and total polynomial-time decoder for `AuthGMWGateOp`. -/
dec_inductive encAuthGMWGateOp authGMWGateOpDecoder authGMWGateOpEquiv : AuthGMWGateOp where
  | const : Decoder.bool
  | not : Decoder.nat
  | xor : Decoder.nat, Decoder.nat
  | and : Decoder.nat, Decoder.nat

/-- Sum payload type representing `AuthGMWWireOp n`. -/
abbrev AuthGMWWireOpSum (n : ℕ) : Type := Fin n ⊕ AuthGMWGateOp

/-- Sum equivalence between `AuthGMWWireOp n` and `AuthGMWWireOpSum n`. -/
@[expose] def authGMWWireOpEquiv (n : ℕ) : AuthGMWWireOp n ≃ AuthGMWWireOpSum n :=
  port_equiv% (AuthGMWWireOp n ≃ AuthGMWWireOpSum n)
    | .input owner <=> .inl owner
    | .gate op <=> .inr op

/-- Sum payload type representing `AuthGMWInput n`. -/
abbrev AuthGMWInputSum (n : ℕ) : Type :=
  (ℕ × Fin n × Bool) ⊕ (ℕ × AuthGMWGateOp) ⊕ (ℕ × Fin n) ⊕ ℕ ⊕ ℕ

/-- Bijective payload representation of `AuthGMWInput n` as `AuthGMWInputSum n`. -/
@[expose] def authGMWInputEquiv (n : ℕ) : AuthGMWInput n ≃ AuthGMWInputSum n where
  toFun
    | .commitInput w owner b => .inl (w, owner, b)
    | .gate w op => .inr (.inl (w, op))
    | .openTo w r => .inr (.inr (.inl (w, r)))
    | .queryWire w => .inr (.inr (.inr (.inl w)))
    | .queryOpen w => .inr (.inr (.inr (.inr w)))
  invFun
    | .inl (w, owner, b) => .commitInput w owner b
    | .inr (.inl (w, op)) => .gate w op
    | .inr (.inr (.inl (w, r))) => .openTo w r
    | .inr (.inr (.inr (.inl w))) => .queryWire w
    | .inr (.inr (.inr (.inr w))) => .queryOpen w
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | _ | _ <;> rfl

/-- Sum equivalence between `AuthGMWOutput` and `Option (Option Bool)`
(`wireReady ↦ none`, `aborted ↦ some none`, `opened b ↦ some (some b)`). -/
@[expose] def authGMWOutputEquiv : AuthGMWOutput ≃ Option (Option Bool) :=
  port_equiv% (AuthGMWOutput ≃ Option (Option Bool))
    | .wireReady <=> none
    | .aborted <=> some none
    | .opened b <=> some (some b)

/-- Sum payload type representing `AuthGMWBackQ n`. -/
abbrev AuthGMWBackQSum (n : ℕ) : Type :=
  (ℕ × AuthGMWWireOp n) ⊕ (ℕ × Fin n) ⊕ (ℕ × AuthGMWWireOp n) ⊕ (ℕ × Fin n) ⊕ Unit

/-- Bijective payload representation of `AuthGMWBackQ n` as `AuthGMWBackQSum n`. -/
@[expose] def authGMWBackQEquiv (n : ℕ) : AuthGMWBackQ n ≃ AuthGMWBackQSum n where
  toFun
    | .queryWire w op => .inl (w, op)
    | .queryOpen w r => .inr (.inl (w, r))
    | .deliverWire w op => .inr (.inr (.inl (w, op)))
    | .deliverOpen w r => .inr (.inr (.inr (.inl (w, r))))
    | .abort => .inr (.inr (.inr (.inr ())))
  invFun
    | .inl (w, op) => .queryWire w op
    | .inr (.inl (w, r)) => .queryOpen w r
    | .inr (.inr (.inl (w, op))) => .deliverWire w op
    | .inr (.inr (.inr (.inl (w, r)))) => .deliverOpen w r
    | .inr (.inr (.inr (.inr ()))) => .abort
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨⟩ <;> rfl

/-- Sum payload type representing `AuthGMWBackR n`. -/
abbrev AuthGMWBackRSum (n : ℕ) : Type :=
  (BitString n × Bool × Bool) ⊕ (BitString n × Bool × Bool) ⊕ Unit

/-- Bijective payload representation of `AuthGMWBackR n` as `AuthGMWBackRSum n`. -/
@[expose] def authGMWBackREquiv (n : ℕ) : AuthGMWBackR n ≃ AuthGMWBackRSum n where
  toFun
    | .wireStatus voted ready aborted => .inl (voted, ready, aborted)
    | .openStatus voted opened aborted => .inr (.inl (voted, opened, aborted))
    | .ack => .inr (.inr ())
  invFun
    | .inl (voted, ready, aborted) => .wireStatus voted ready aborted
    | .inr (.inl (voted, opened, aborted)) => .openStatus voted opened aborted
    | .inr (.inr ()) => .ack
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨⟩ <;> rfl

/-! ### Certified binary word ports -/

/-- Total binary word port for single-party `SFEInput (BitString wIn)` /
`SFEOutput (BitString wOut)` messages. -/
@[expose] def sfeInputPort (wIn wOut : ℕ) :
    WordPort (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) :=
  WordPort.ofEquiv (sfeInputEquiv (BitString wIn)) (Decoder.option (bitStringDecoder wIn))
    (sfeOutputEquiv (BitString wOut)) (Decoder.option (bitStringDecoder wOut))

/-- Total binary party word port for `fsfe` over `n ≥ 1` parties (`[NeZero n]`) with `wIn`-bit
inputs and `wOut`-bit outputs. Built via `WordPort.party`, so `WordPort.computable_partyIndex`
discharges party-index decoding automatically. -/
abbrev sfePartyPort (n wIn wOut : ℕ) [NeZero n] :
    WordPort (Fin n × SFEInput (BitString wIn)) (Option (SFEOutput (BitString wOut))) :=
  WordPort.party (sfeInputPort wIn wOut)

/-- Total binary backdoor word port for `n`-party `fsfe` (`[NeZero n]`). -/
@[expose] def sfeBackPort (n : ℕ) [NeZero n] : WordPort (SFEBackdoor n) (SFEBackdoorReply n) :=
  WordPort.ofEquiv (sfeBackdoorEquiv n) (Decoder.option (Decoder.option (WordPort.finDecoder n)))
    (sfeBackdoorReplyEquiv n) (Decoder.option (sfeStatusDecoder n))

/-- Total binary ideal-network word port for `fsfe (MPC.circuitFunctionality n wIn wOut C)`. -/
abbrev gmwAuthIdealNetPort (n wIn wOut : ℕ) [NeZero n] :
    WordPort (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut) :=
  WordPort.sum (sfePartyPort n wIn wOut) (sfeBackPort n)

/-- Total binary word port for single-party `AuthGMWInput n` / `AuthGMWOutput` messages, using
binary `encNat` for wire indices. -/
@[expose] def authGMWInputPort (n : ℕ) [NeZero n] :
    WordPort (AuthGMWInput n) AuthGMWOutput :=
  let dIn := Decoder.sum
    (Decoder.pair Decoder.nat (Decoder.pair (WordPort.finDecoder n) Decoder.bool))
    (Decoder.sum (Decoder.pair Decoder.nat authGMWGateOpDecoder)
      (Decoder.sum (Decoder.pair Decoder.nat (WordPort.finDecoder n))
        (Decoder.sum Decoder.nat Decoder.nat)))
  WordPort.ofEquiv (authGMWInputEquiv n) dIn
    authGMWOutputEquiv (Decoder.option (Decoder.option Decoder.bool))

/-- Total binary party word port for `fAuthGMW n` (`[NeZero n]`). -/
abbrev authGMWPartyPort (n : ℕ) [NeZero n] :
    WordPort (Fin n × AuthGMWInput n) (Option AuthGMWOutput) :=
  WordPort.party (authGMWInputPort n)

/-- Total binary backdoor word port for `fAuthGMW n` (`[NeZero n]`). -/
@[expose] def authGMWBackPort (n : ℕ) [NeZero n] :
    WordPort (AuthGMWBackQ n) (AuthGMWBackR n) :=
  let dWireOp := (Decoder.sum (WordPort.finDecoder n) authGMWGateOpDecoder).mapEquiv
    (authGMWWireOpEquiv n)
  let dQ := Decoder.sum (Decoder.pair Decoder.nat dWireOp)
    (Decoder.sum (Decoder.pair Decoder.nat (WordPort.finDecoder n))
      (Decoder.sum (Decoder.pair Decoder.nat dWireOp)
        (Decoder.sum (Decoder.pair Decoder.nat (WordPort.finDecoder n)) Decoder.unit)))
  let dBranch := Decoder.pair (bitStringDecoder n) (Decoder.pair Decoder.bool Decoder.bool)
  let dR := Decoder.sum dBranch (Decoder.sum dBranch Decoder.unit)
  WordPort.ofEquiv (authGMWBackQEquiv n) dQ (authGMWBackREquiv n) dR

/-- Total binary routed-network word port for `fAuthGMW n` (`[NeZero n]`). -/
abbrev authGMWNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR n)) :=
  WordPort.sum (authGMWPartyPort n) (authGMWBackPort n)

/-- Total binary word port for `Unit` / `Unit`. -/
@[expose] def gmwAuthUnitPort : WordPort Unit Unit :=
  WordPort.ofDecoder Decoder.unit Decoder.unit

/-- Total binary routed real-network word port for `maliciousGMWAuthProtocol n wIn wOut C`. -/
abbrev gmwAuthRealNetPort (n wIn wOut : ℕ) [NeZero n] :
    WordPort (GMWAuthRealQ n wIn) (GMWAuthRealR n wOut) :=
  WordPort.sum (sfePartyPort n wIn wOut) (WordPort.sum gmwAuthUnitPort (authGMWNetPort n))

/-! ### Finiteness witnesses for fixed parameters -/

/-- `SFEInput (BitString wIn)` is finite for every fixed `wIn`. -/
theorem finite_sfeInput (wIn : ℕ) : Finite (SFEInput (BitString wIn)) :=
  Finite.of_equiv _ (sfeInputEquiv (BitString wIn)).symm

/-- `SFEOutput (BitString wOut)` is finite for every fixed `wOut`. -/
theorem finite_sfeOutput (wOut : ℕ) : Finite (SFEOutput (BitString wOut)) :=
  Finite.of_equiv _ (sfeOutputEquiv (BitString wOut)).symm

/-- `SFEBackdoor n` is finite for every fixed `n`. -/
theorem finite_sfeBackdoor (n : ℕ) : Finite (SFEBackdoor n) :=
  Finite.of_equiv _ (sfeBackdoorEquiv n).symm

/-- `SFEStatus n` is finite for every fixed `n`. -/
theorem finite_sfeStatus (n : ℕ) : Finite (SFEStatus n) :=
  Finite.of_equiv ((Fin n → Bool) × (Fin n → Bool) × Bool)
    { toFun := fun (s, d, a) => ⟨s, d, a⟩
      invFun := fun st => (st.submitted, st.delivered, st.aborted)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- `SFEBackdoorReply n` is finite for every fixed `n`. -/
theorem finite_sfeBackdoorReply (n : ℕ) : Finite (SFEBackdoorReply n) := by
  have := finite_sfeStatus n
  exact Finite.of_equiv _ (sfeBackdoorReplyEquiv n).symm

/-- `GMWAuthIdealQ n wIn` is finite for every fixed `n` and `wIn`. -/
theorem finite_gmwAuthIdealQ (n wIn : ℕ) : Finite (GMWAuthIdealQ n wIn) := by
  have := finite_sfeInput wIn
  have := finite_sfeBackdoor n
  infer_instance

/-- `GMWAuthIdealR n wOut` is finite for every fixed `n` and `wOut`. -/
theorem finite_gmwAuthIdealR (n wOut : ℕ) : Finite (GMWAuthIdealR n wOut) := by
  have := finite_sfeOutput wOut
  have := finite_sfeBackdoorReply n
  infer_instance

/-- `AuthGMWOutput` is finite. -/
theorem finite_authGMWOutput : Finite AuthGMWOutput :=
  Finite.of_equiv _ authGMWOutputEquiv.symm

/-- `AuthGMWBackR n` is finite for every fixed `n`. -/
theorem finite_authGMWBackR (n : ℕ) : Finite (AuthGMWBackR n) :=
  Finite.of_equiv _ (authGMWBackREquiv n).symm

/-- `GMWAuthRealR n wOut` is finite for every fixed `n` and `wOut`. -/
theorem finite_gmwAuthRealR (n wOut : ℕ) : Finite (GMWAuthRealR n wOut) := by
  have := finite_sfeOutput wOut
  have := finite_authGMWOutput
  have := finite_authGMWBackR n
  infer_instance

/-- `FinGateOp M` is finite for every fixed `M`. -/
theorem finite_finGateOp (M : ℕ) : Finite (FinGateOp M) :=
  Finite.of_equiv (Bool ⊕ Fin M ⊕ (Fin M × Fin M) ⊕ (Fin M × Fin M))
    { toFun
        | .inl b => .const b
        | .inr (.inl w) => .not w
        | .inr (.inr (.inl (w₁, w₂))) => .xor w₁ w₂
        | .inr (.inr (.inr (w₁, w₂))) => .and w₁ w₂
      invFun
        | .const b => .inl b
        | .not w => .inr (.inl w)
        | .xor w₁ w₂ => .inr (.inr (.inl (w₁, w₂)))
        | .and w₁ w₂ => .inr (.inr (.inr (w₁, w₂)))
      left_inv := fun x => by rcases x with _ | _ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- `FinWireOp n M` is finite for every fixed `n` and `M`. -/
theorem finite_finWireOp (n M : ℕ) : Finite (FinWireOp n M) := by
  have := finite_finGateOp M
  exact Finite.of_equiv (Fin n ⊕ FinGateOp M)
    { toFun
        | .inl i => .input i
        | .inr op => .gate op
      invFun
        | .input i => .inl i
        | .gate op => .inr op
      left_inv := fun x => by rcases x with _ | _ <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- `BoundedAuthState n M` is finite for every fixed `n` and `M`. -/
theorem finite_boundedAuthState (n M : ℕ) : Finite (BoundedAuthState n M) := by
  have := finite_finWireOp n M
  exact Finite.of_equiv
    ((Fin M → Option Bool) × (Fin M → Fin n → Option Bool) ×
      (Fin M → Fin n → Option (FinWireOp n M)) × (Fin M → Fin n → Fin n → Bool) ×
      (Fin M → Fin n → Bool) × Bool)
    { toFun := fun (w, iv, wc, ov, op, ab) => ⟨w, iv, wc, ov, op, ab⟩
      invFun := fun b => (b.wires, b.inputVal, b.wireCmd, b.openVote, b.opened, b.aborted)
      left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }

/-! ### Constant encoded reply-length bounds -/

private theorem length_encBitString_eq (k : ℕ) (x : BitString k) :
    (encBitString k x).length = k := by
  simp [encBitString_apply]

/-- Constant reply-length upper bound for `sfePartyPort n wIn wOut`. -/
theorem length_sfePartyPort_reply_le (n wIn wOut : ℕ) [NeZero n]
    (r : Option (SFEOutput (BitString wOut))) :
    ((sfePartyPort n wIn wOut).reply r).length ≤ wOut + 2 := by
  rcases r with _ | (_ | _) <;>
    simp [sfePartyPort, WordPort.party, sfeInputPort, WordPort.ofEquiv, WordPort.ofDecoder,
      sfeOutputEquiv]

/-- Constant reply-length upper bound for `sfeBackPort n`. -/
theorem length_sfeBackPort_reply_le (n : ℕ) [NeZero n] (r : SFEBackdoorReply n) :
    ((sfeBackPort n).reply r).length ≤ 4 * n + 8 := by
  cases r with
  | ack => simp [sfeBackPort, WordPort.ofEquiv, WordPort.ofDecoder, sfeBackdoorReplyEquiv]
  | status st =>
    simp [sfeBackPort, WordPort.ofEquiv, WordPort.ofDecoder, sfeBackdoorReplyEquiv]
    omega

/-- Constant reply-length upper bound for `gmwAuthIdealNetPort n wIn wOut`. -/
theorem length_gmwAuthIdealNetPort_reply_le (n wIn wOut : ℕ) [NeZero n]
    (r : GMWAuthIdealR n wOut) :
    ((gmwAuthIdealNetPort n wIn wOut).reply r).length ≤ max wOut (4 * n) + 9 := by
  rcases r with rP | rB
  · have := length_sfePartyPort_reply_le n wIn wOut rP
    simp only [gmwAuthIdealNetPort, WordPort.sum, encSum_inl, List.length_cons]
    omega
  · have := length_sfeBackPort_reply_le n rB
    simp only [gmwAuthIdealNetPort, WordPort.sum, encSum_inr, List.length_cons]
    omega

/-- Constant reply-length upper bound for `authGMWPartyPort n`. -/
theorem length_authGMWPartyPort_reply_le (n : ℕ) [NeZero n] (r : Option AuthGMWOutput) :
    ((authGMWPartyPort n).reply r).length ≤ 4 := by
  rcases r with _ | (_ | _ | _) <;>
    simp [authGMWPartyPort, WordPort.party, authGMWInputPort, WordPort.ofEquiv,
      WordPort.ofDecoder, authGMWOutputEquiv]

/-- Constant reply-length upper bound for `authGMWBackPort n`. -/
theorem length_authGMWBackPort_reply_le (n : ℕ) [NeZero n] (r : AuthGMWBackR n) :
    ((authGMWBackPort n).reply r).length ≤ 2 * n + 10 := by
  rcases r with ⟨v, rdy, ab⟩ | ⟨v, op, ab⟩ | ⟨⟩ <;>
    simp only [authGMWBackPort, WordPort.ofEquiv, WordPort.ofDecoder, authGMWBackREquiv,
      Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk, encSum_inl,
      encSum_inr, List.length_cons, length_encProd, length_encBitString_eq, encBool_apply,
      encUnit_apply, List.length_nil] <;>
    omega

/-- Constant reply-length upper bound for `authGMWNetPort n`. -/
theorem length_authGMWNetPort_reply_le (n : ℕ) [NeZero n]
    (r : RoutedNetR AuthGMWOutput (AuthGMWBackR n)) :
    ((authGMWNetPort n).reply r).length ≤ 2 * n + 11 := by
  rcases r with rP | rB
  · have := length_authGMWPartyPort_reply_le n rP
    simp only [authGMWNetPort, WordPort.sum, encSum_inl, List.length_cons]
    omega
  · have := length_authGMWBackPort_reply_le n rB
    simp only [authGMWNetPort, WordPort.sum, encSum_inr, List.length_cons]
    omega

/-- Constant reply-length upper bound for `gmwAuthRealNetPort n wIn wOut`. -/
theorem length_gmwAuthRealNetPort_reply_le (n wIn wOut : ℕ) [NeZero n]
    (r : GMWAuthRealR n wOut) :
    ((gmwAuthRealNetPort n wIn wOut).reply r).length ≤ max wOut (2 * n) + 13 := by
  rcases r with rP | ⟨⟩ | rSub
  · have := length_sfePartyPort_reply_le n wIn wOut rP
    simp only [gmwAuthRealNetPort, WordPort.sum, encSum_inl, List.length_cons]
    omega
  · simp [gmwAuthRealNetPort, WordPort.sum, gmwAuthUnitPort, WordPort.ofDecoder]
  · have := length_authGMWNetPort_reply_le n rSub
    change (true :: true :: (authGMWNetPort n).reply rSub).length ≤ _
    simp only [List.length_cons]
    omega

end Cslib.Crypto.Protocols.UC
