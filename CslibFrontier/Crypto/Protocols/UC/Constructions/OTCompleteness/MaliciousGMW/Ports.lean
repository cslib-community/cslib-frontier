/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Protocol
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMWConcrete
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Tactic.EncLen

/-!
# Certified Binary Word Ports for `fAuthGMW`-Hybrid Malicious GMW and `fsfe`

Defines total polynomial-time binary `WordPort` presentations for the ideal SFE functionality
`fsfe (MPC.circuitFunctionality n wIn wOut C)` (`sfeInputPort`, `sfePartyPort`, `sfeBackPort`,
`gmwAuthIdealNetPort`) and the real `fAuthGMW`-hybrid network (`authGMWNetPort`, `gmwAuthUnitPort`,
`gmwAuthRealNetPort`, reusing `authGMWPartyPort`, `authGMWBackPort`, and `authGMWIdealNetPort` from
`CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMWConcrete`), together with finiteness
witnesses and constant encoded reply-length bounds for `GMWAuthIdealR n wOut` and
`GMWAuthRealR n wOut`.

## Model boundary

Every construction belongs to this library's static-corruption, fixed-rank (`n ≥ 1`, `[NeZero n]`),
pull-based, uniform strict-PPT word model (`CslibFrontier/Crypto/Protocols/UC/PPT.lean`). No
equivalence with interactive Turing machine UC ([Canetti2020]) is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.sfeStatusDecoder`: total decoder for `SFEStatus n`.
* `Cslib.Crypto.Protocols.UC.sfeInputPort`, `Cslib.Crypto.Protocols.UC.sfePartyPort`,
  `Cslib.Crypto.Protocols.UC.sfeBackPort`, `Cslib.Crypto.Protocols.UC.gmwAuthIdealNetPort`:
  binary word ports for `fsfe (MPC.circuitFunctionality n wIn wOut C)`.
* `Cslib.Crypto.Protocols.UC.authGMWNetPort`,
  `Cslib.Crypto.Protocols.UC.gmwAuthUnitPort`, `Cslib.Crypto.Protocols.UC.gmwAuthRealNetPort`:
  binary word ports for `maliciousGMWAuthProtocol` reusing `authGMWIdealNetPort`.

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
  `Cslib.Crypto.Protocols.UC.length_sfeBackPort_reply_le`,
  `Cslib.Crypto.Protocols.UC.length_gmwAuthIdealNetPort_reply_le`,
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

/-! ### Decoders and payload equivalences for `fsfe` -/

private def sfeInputEquiv (In : Type) : SFEInput In ≃ Option In :=
  port_equiv% (SFEInput In ≃ Option In)
    | .input v <=> some v
    | .query <=> none

private def sfeOutputEquiv (Out : Type) : SFEOutput Out ≃ Option Out :=
  port_equiv% (SFEOutput Out ≃ Option Out)
    | .output v <=> some v
    | .aborted <=> none

private def sfeBackdoorEquiv (n : ℕ) : SFEBackdoor n ≃ Option (Option (Fin n)) :=
  port_equiv% (SFEBackdoor n ≃ Option (Option (Fin n)))
    | .query <=> none
    | .abort <=> some none
    | .deliver i <=> some (some i)

/-- Binary encoding and total polynomial-time decoder for `SFEStatus n`. -/
dec_structure encSFEStatus sfeStatusDecoder (n : ℕ) : SFEStatus n where
  submitted : (Decoder.bitString n), delivered : (Decoder.bitString n), aborted : Decoder.bool

private def sfeBackdoorReplyEquiv (n : ℕ) : SFEBackdoorReply n ≃ Option (SFEStatus n) :=
  port_equiv% (SFEBackdoorReply n ≃ Option (SFEStatus n))
    | .ack <=> none
    | .status st <=> some st

/-! ### Certified binary word ports -/

/-- Total binary word port for single-party `SFEInput (BitString wIn)` /
`SFEOutput (BitString wOut)` messages. -/
def sfeInputPort (wIn wOut : ℕ) :
    WordPort (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) :=
  WordPort.ofEquiv (sfeInputEquiv (BitString wIn)) (Decoder.option (Decoder.bitString wIn))
    (sfeOutputEquiv (BitString wOut)) (Decoder.option (Decoder.bitString wOut))

/-- Total binary party word port for `fsfe` over `n ≥ 1` parties (`[NeZero n]`) with `wIn`-bit
inputs and `wOut`-bit outputs. Built via `WordPort.party`, so `WordPort.computable_partyIndex`
discharges party-index decoding automatically. -/
abbrev sfePartyPort (n wIn wOut : ℕ) [NeZero n] :
    WordPort (Fin n × SFEInput (BitString wIn)) (Option (SFEOutput (BitString wOut))) :=
  WordPort.party (sfeInputPort wIn wOut)

/-- Total binary backdoor word port for `n`-party `fsfe` (`[NeZero n]`). -/
def sfeBackPort (n : ℕ) [NeZero n] : WordPort (SFEBackdoor n) (SFEBackdoorReply n) :=
  WordPort.ofEquiv (sfeBackdoorEquiv n) (Decoder.option (Decoder.option (WordPort.finDecoder n)))
    (sfeBackdoorReplyEquiv n) (Decoder.option (sfeStatusDecoder n))

/-- Total binary ideal-network word port for `fsfe (MPC.circuitFunctionality n wIn wOut C)`. -/
abbrev gmwAuthIdealNetPort (n wIn wOut : ℕ) [NeZero n] :
    WordPort (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut) :=
  WordPort.sum (sfePartyPort n wIn wOut) (sfeBackPort n)

/-- Total binary routed-network word port for `fAuthGMW n` (`[NeZero n]`), reusing
`authGMWIdealNetPort n` from `Functionality.AuthGMWConcrete`. -/
abbrev authGMWNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR n)) :=
  authGMWIdealNetPort n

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
  Finite.of_equiv (Option (Option Bool))
    { toFun
        | none => .wireReady
        | some none => .aborted
        | some (some b) => .opened b
      invFun
        | .wireReady => none
        | .aborted => some none
        | .opened b => some (some b)
      left_inv := fun x => by rcases x with _ | (_ | _) <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- `AuthGMWBackR n` is finite for every fixed `n`. -/
theorem finite_authGMWBackR (n : ℕ) : Finite (AuthGMWBackR n) :=
  Finite.of_equiv
    (((Fin n → Bool) × Bool × Bool) ⊕ ((Fin n → Bool) × Bool × Bool) ⊕ Unit)
    { toFun
        | .inl (v, rdy, ab) => .wireStatus v rdy ab
        | .inr (.inl (v, op, ab)) => .openStatus v op ab
        | .inr (.inr ()) => .ack
      invFun
        | .wireStatus v rdy ab => .inl (v, rdy, ab)
        | .openStatus v op ab => .inr (.inl (v, op, ab))
        | .ack => .inr (.inr ())
      left_inv := fun x => by rcases x with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨⟩ <;> rfl
      right_inv := fun x => by cases x <;> rfl }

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
    enc_len [gmwAuthIdealNetPort, WordPort.sum]
  · have := length_sfeBackPort_reply_le n rB
    enc_len [gmwAuthIdealNetPort, WordPort.sum]

/-- Constant reply-length upper bound for `authGMWNetPort n`. -/
theorem length_authGMWNetPort_reply_le (n : ℕ) [NeZero n]
    (r : RoutedNetR AuthGMWOutput (AuthGMWBackR n)) :
    ((authGMWNetPort n).reply r).length ≤ 3 * n + 12 :=
  length_authGMWIdealNetPort_reply_le n r

/-- Constant reply-length upper bound for `gmwAuthRealNetPort n wIn wOut`. -/
theorem length_gmwAuthRealNetPort_reply_le (n wIn wOut : ℕ) [NeZero n]
    (r : GMWAuthRealR n wOut) :
    ((gmwAuthRealNetPort n wIn wOut).reply r).length ≤ max wOut (3 * n) + 14 := by
  rcases r with rP | ⟨⟩ | rSub
  · have := length_sfePartyPort_reply_le n wIn wOut rP
    enc_len [gmwAuthRealNetPort, WordPort.sum]
  · simp [gmwAuthRealNetPort, WordPort.sum, gmwAuthUnitPort, WordPort.ofDecoder]
  · have h := length_authGMWNetPort_reply_le n rSub
    enc_len [gmwAuthRealNetPort, WordPort.sum] at h ⊢

end Cslib.Crypto.Protocols.UC
