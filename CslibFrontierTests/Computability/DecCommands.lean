/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands

/-!
# Standalone tests for `dec_enc%`, `dec_structure`, and `dec_inductive`

Verifies that `CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands`
works standalone (without importing `Crypto.Protocols.UC.PortCodec` or any downstream crypto
module) for `dec_enc%`, public, private, and parameterized `dec_structure`, and `dec_inductive`.
Bit-for-bit encoded-word preservation checks for migrated public cryptographic encodings live in
`CslibFrontierTests.Crypto.Protocols.UC.PortCodec`.
-/

public section

namespace CslibFrontierTests.Computability.DecCommands

open Turing.MultiTapeTM

/-! ### Standalone smoke tests (without `UC.PortCodec`) -/

/-- Sample public record exercising standalone `dec_structure`. -/
structure PublicRec where
  /-- Boolean tag. -/
  flag : Bool
  /-- Optional unary count. -/
  count : Option ℕ
  /-- Trailing raw bitstring. -/
  payload : List Bool
  deriving DecidableEq

/-- Public framing encoding of `PublicRec` declared via standalone `dec_structure`. -/
dec_structure encPublicRec decPublicRec : PublicRec where
  flag : Decoder.bool, count : (Decoder.option Decoder.unary), payload : Decoder.bits

private structure PrivateRec where
  tag : Bool
  body : List Bool
  deriving DecidableEq

private dec_structure encPrivateRec decPrivateRec : PrivateRec where
  tag : Decoder.bool, body : Decoder.bits

/-- Parameterized record exercising standalone parameterized `dec_structure`. -/
structure ParamRec (_ : Bool) where
  /-- Numeric payload encoded via binary (`true`) or unary (`false`). -/
  val : ℕ
  /-- Trailing flag. -/
  flag : Bool

/-- Total decoder selecting binary (`true`) or unary (`false`) natural encoding. -/
def paramNatDec : (b : Bool) → Decoder (if b then encNat else encUnary)
  | true => Decoder.nat | false => Decoder.unary

/-- Public encoding of `ParamRec b` declared via standalone parameterized `dec_structure`. -/
dec_structure encParamRec decParamRec (b : Bool) : ParamRec b where
  val : (paramNatDec b), flag : Decoder.bool

private dec_structure encPrivateParamRec decPrivateParamRec (b : Bool) : ParamRec b where
  val : (paramNatDec b), flag : Decoder.bool

/-- Sample inductive type exercising standalone `dec_inductive`. -/
inductive StandaloneMsg where
  /-- Empty ping message. -/
  | ping
  /-- Tagged message carrying a flag and payload word. -/
  | send (urgent : Bool) (body : List Bool)
  /-- Final acknowledgement carrying a unary code. -/
  | ack (code : ℕ)
  deriving DecidableEq

/-- Public sum encoding of `StandaloneMsg` declared via standalone `dec_inductive`. -/
dec_inductive encStandaloneMsg decStandaloneMsg standaloneMsgEquiv : StandaloneMsg where
  | ping
  | send : Decoder.bool, Decoder.bits
  | ack : Decoder.unary

example (r : PublicRec) (p : PrivateRec) (m : StandaloneMsg) :
    (dec_enc% Decoder.bits) = encBits ∧
    (dec_enc% (Decoder.option Decoder.unary)) = encSilentOption encUnary ∧
    (dec_enc% decPublicRec) = encPublicRec ∧
    encPublicRec r =
      encProd encBool (encProd (encSilentOption encUnary) encBits) (r.flag, r.count, r.payload) ∧
    decPublicRec.decode (encPublicRec r) = r ∧
    encPrivateRec p = encProd encBool encBits (p.tag, p.body) ∧
    decPrivateRec.decode (encPrivateRec p) = p ∧
    encStandaloneMsg m =
      encSum encUnit (encSum (encProd encBool encBits) encUnary) (match m with
        | .ping => .inl ()
        | .send u b => .inr (.inl (u, b))
        | .ack c => .inr (.inr c)) ∧
    decStandaloneMsg.decode (encStandaloneMsg m) = m ∧
    encStandaloneMsg_toSum (standaloneMsgEquiv.symm (standaloneMsgEquiv m)) =
      encStandaloneMsg_toSum m :=
  ⟨rfl, rfl, rfl, rfl, decPublicRec.decode_enc r, rfl, decPrivateRec.decode_enc p,
    by cases m <;> rfl, decStandaloneMsg.decode_enc m, by simp⟩

example :
    encPublicRec ⟨true, some 2, [false]⟩ =
      [true, true, false, true, true, true, true, true, true, false, false] ∧
    encPrivateRec ⟨false, [true]⟩ = [true, false, false, true] ∧
    encStandaloneMsg .ping = [false] ∧
    encStandaloneMsg (.send true [false]) = [true, false, true, true, false, false] ∧
    encStandaloneMsg (.ack 2) = [true, true, true, true] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

example (b : Bool) (r : ParamRec b) :
    (dec_enc% (decParamRec b)) = encParamRec b ∧
    encParamRec b r = encProd (if b then encNat else encUnary) encBool (r.val, r.flag) ∧
    (decParamRec b).decode (encParamRec b r) = r ∧
    encPrivateParamRec b r = encProd (if b then encNat else encUnary) encBool (r.val, r.flag) ∧
    (decPrivateParamRec b).decode (encPrivateParamRec b r) = r ∧
    encParamRec true ⟨2, false⟩ = [true, false, true, true, false, false] ∧
    encParamRec false ⟨2, true⟩ = [true, true, true, true, false, true] :=
  ⟨rfl, rfl, (decParamRec b).decode_enc r, rfl, (decPrivateParamRec b).decode_enc r, rfl, rfl⟩

end CslibFrontierTests.Computability.DecCommands

end
