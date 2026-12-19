/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bytes
public import CslibFrontier.Computability.Probabilistic.Oracle.Codec
public import CslibFrontier.Crypto.Protocols.AEAD.Committing.AESGCMSIVHybrid
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict Oracle-PPT Efficiency Witnesses for RFC 8452 AES-GCM-SIV Reductions

This module supplies explicit word-level realizations and strict `IsOraclePPTOn` efficiency
certificates for all four security reductions introduced in `AESGCMSIV.lean` and
`AESGCMSIVHybrid.lean`:

1. `gcmSivKdf128ToBlockCipherWord` (`isOraclePPTOn_gcmSivKdf128ToBlockCipherWord`): strict
   oracle-PPT realization of the 4-query AES-128-GCM-SIV KDF reduction `gcmSivKdf128ToBlockCipher`.
2. `gcmSivKdf256ToBlockCipherWord` (`isOraclePPTOn_gcmSivKdf256ToBlockCipherWord`): strict
   oracle-PPT realization of the 6-query AES-256-GCM-SIV KDF reduction `gcmSivKdf256ToBlockCipher`.
3. `mraeKdfReductionWord` (`isOraclePPTOn_mraeKdfReductionWord`): strict oracle-PPT realization of
   the stateful per-nonce KDF MRAE reduction `mraeKdfReduction` over canonical
   `aeadTwoChannelCodec`.
4. `mraeSingleNonceHybridWord` (`isOraclePPTOn_mraeSingleNonceHybridWord`): strict oracle-PPT
   realization of the `j`-th single-nonce MRAE hybrid reduction `mraeSingleNonceHybrid` over
   canonical `aeadTwoChannelCodec`.

## Main definitions

* `Cslib.Crypto.Protocols.AEAD.Committing.fixedBytesOracleCodec`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivKdf128Codec`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivKdf256Codec`,
  `Cslib.Crypto.Protocols.AEAD.Committing.wordKdfCodec`,
  `Cslib.Crypto.Protocols.AEAD.Committing.encMRAEState`,
  `Cslib.Crypto.Protocols.AEAD.Committing.encFinFun`: canonical word codecs and state encodings.
* `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivKdf128ToBlockCipherWord`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivKdf256ToBlockCipherWord`,
  `Cslib.Crypto.Protocols.AEAD.Committing.mraeKdfReductionWord`,
  `Cslib.Crypto.Protocols.AEAD.Committing.mraeSingleNonceHybridWord`: certified word-level
  realizations of all four AES-GCM-SIV reductions.

## Main results

* `Cslib.Crypto.Protocols.AEAD.Committing.isOraclePPTOn_gcmSivKdf128ToBlockCipherWord`,
  `Cslib.Crypto.Protocols.AEAD.Committing.isOraclePPTOn_gcmSivKdf256ToBlockCipherWord`,
  `Cslib.Crypto.Protocols.AEAD.Committing.isOraclePPTOn_mraeKdfReductionWord`,
  `Cslib.Crypto.Protocols.AEAD.Committing.isOraclePPTOn_mraeSingleNonceHybridWord`: strict
  `IsOraclePPTOn` certificates for all four AES-GCM-SIV reductions.
-/

public section

namespace Cslib.Crypto.Protocols.AEAD.Committing

open Cslib Cslib.Crypto Cslib.Crypto.NonceCipher Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Canonical byte-block and word-KDF oracle codecs -/

section Codecs

/-- Single-channel word oracle codec for `FixedBytes n → FixedBytes m` using raw big-endian
`encFixedBytes`. -/
@[expose]
def fixedBytesOracleCodec (n m : ℕ) : OracleCodec Unit (FixedBytes n) fun _ => FixedBytes m where
  encodeQuery x := ((), encFixedBytes n x)
  decodeQuery req := decFixedBytes n req.2
  decodeQuery_eq_some_iff := by
    rintro ⟨⟨⟩, w⟩ x
    simp only [decFixedBytes_eq_some_iff, Prod.mk.injEq, true_and]
    exact eq_comm
  encodeReply _ := encFixedBytes m

/-- Single-channel word oracle codec for AES-128-GCM-SIV per-nonce KDF `FixedBytes 12 →
FixedBytes 16 × FixedBytes 16`. -/
@[expose]
def gcmSivKdf128Codec :
    OracleCodec Unit (FixedBytes 12) fun _ => FixedBytes 16 × FixedBytes 16 where
  encodeQuery nonce := ((), encFixedBytes 12 nonce)
  decodeQuery req := decFixedBytes 12 req.2
  decodeQuery_eq_some_iff := by
    rintro ⟨⟨⟩, w⟩ x
    simp only [decFixedBytes_eq_some_iff, Prod.mk.injEq, true_and]
    exact eq_comm
  encodeReply _ := encProd (encFixedBytes 16) (encFixedBytes 16)

/-- Single-channel word oracle codec for AES-256-GCM-SIV per-nonce KDF `FixedBytes 12 →
FixedBytes 16 × FixedBytes 32`. -/
@[expose]
def gcmSivKdf256Codec :
    OracleCodec Unit (FixedBytes 12) fun _ => FixedBytes 16 × FixedBytes 32 where
  encodeQuery nonce := ((), encFixedBytes 12 nonce)
  decodeQuery req := decFixedBytes 12 req.2
  decodeQuery_eq_some_iff := by
    rintro ⟨⟨⟩, w⟩ x
    simp only [decFixedBytes_eq_some_iff, Prod.mk.injEq, true_and]
    exact eq_comm
  encodeReply _ := encProd (encFixedBytes 16) (encFixedBytes 32)

/-- Single-channel identity word oracle codec for `List Bool → List Bool`. -/
@[expose]
def wordKdfCodec : OracleCodec Unit (List Bool) fun _ => List Bool where
  encodeQuery x := ((), x)
  decodeQuery req := some req.2
  decodeQuery_eq_some_iff := by
    rintro ⟨⟨⟩, w⟩ x
    simp [eq_comm]
  encodeReply _ := encBits

/-- Total decoder for `encSilentOption encBits`: returns `none` on `[]` and `some xs` on `_ :: xs`.
-/
@[expose]
def decSilentOptionBits : List Bool → Option (List Bool)
  | [] => none
  | _ :: xs => some xs

/-- `decSilentOptionBits` left-inverts `encSilentOption encBits`. -/
@[simp, scoped grind =]
theorem decSilentOptionBits_encSilentOption (o : Option (List Bool)) :
    decSilentOptionBits (encSilentOption encBits o) = o := by
  cases o <;> rfl

/-- Canonical word encoding of `MRAEState (List Bool) (List Bool) (List Bool) (List Bool)`. -/
enc_structure encMRAEState :
    MRAEState (List Bool) (List Bool) (List Bool) (List Bool) where
  ok : encBool,
  seenQueries : (encList (encEncQuery encBits encBits encBits)),
  log : (encList (encForgery encBits encBits encBits))

/-- Canonical word encoding of `Fin u → K'` via `encList encK' ∘ List.ofFn`. -/
@[expose]
def encFinFun (u : ℕ) {K' : Type} (encK' : K' ↪ List Bool) : (Fin u → K') ↪ List Bool :=
  (Function.Embedding.mk List.ofFn List.ofFn_injective).trans (encList encK')

/-- `encFinFun` encodes `keys : Fin u → K'` as `encList encK' (List.ofFn keys)`. -/
@[simp, scoped grind =]
theorem encFinFun_apply (u : ℕ) {K' : Type} (encK' : K' ↪ List Bool) (keys : Fin u → K') :
    encFinFun u encK' keys = encList encK' (List.ofFn keys) := rfl

end Codecs

/-! ### 2. Strict oracle-PPT certificates for `gcmSivKdf128ToBlockCipher` & `256` -/

section KdfEfficiency

private theorem gcmSivDeriveBlock_eq_finAppend (nonce : FixedBytes 12) (c : Fin 6) :
    gcmSivDeriveBlock nonce c = Fin.append (natToFixedBytesLE 4 c.val) nonce := by
  funext j
  by_cases h : j.val < 4
  · have hj : j = Fin.castAdd 12 ⟨j.val, h⟩ := Fin.ext rfl
    rw [hj, Fin.append_left]
    simp [gcmSivDeriveBlock, h]
  · have hj : j = Fin.natAdd 4 (⟨j.val - 4, by omega⟩ : Fin 12) := Fin.ext (by dsimp; omega)
    rw [hj, Fin.append_right]
    have hge : ¬ 4 + (j.val - 4) < 4 := by omega
    simp only [gcmSivDeriveBlock, Fin.val_natAdd, hge, ↓reduceDIte]
    exact congrArg nonce (Fin.ext (by dsimp; omega))

private theorem encFixedBytes_gcmSivDeriveBlock (nonce : FixedBytes 12) (c : Fin 6) :
    encFixedBytes 16 (gcmSivDeriveBlock nonce c) =
      encFixedBytes 4 (natToFixedBytesLE 4 c.val) ++ encFixedBytes 12 nonce := by
  rw [gcmSivDeriveBlock_eq_finAppend]
  exact encFixedBytes_append (natToFixedBytesLE 4 c.val) nonce

private theorem encFixedBytes_gcmSivHalfBlock (blk : FixedBytes 16) :
    encFixedBytes 8 (gcmSivHalfBlock blk) = (encFixedBytes 16 blk).take 64 :=
  encFixedBytes_take 8 (by decide) blk

private theorem joinBytes8_eq_finAppend (lo hi : FixedBytes 8) :
    joinBytes8 lo hi = Fin.append lo hi := by
  funext i
  by_cases h : i.val < 8
  · have hi' : i = Fin.castAdd 8 ⟨i.val, h⟩ := Fin.ext rfl
    rw [hi', Fin.append_left]
    simp [joinBytes8, h]
  · have hi' : i = Fin.natAdd 8 (⟨i.val - 8, by omega⟩ : Fin 8) := Fin.ext (by dsimp; omega)
    rw [hi', Fin.append_right]
    have hge : ¬ 8 + (i.val - 8) < 8 := by omega
    simp only [joinBytes8, Fin.val_natAdd, hge, ↓reduceDIte]
    exact congrArg hi (Fin.ext (by dsimp; omega))

private theorem encFixedBytes_joinBytes8 (lo hi : FixedBytes 8) :
    encFixedBytes 16 (joinBytes8 lo hi) = encFixedBytes 8 lo ++ encFixedBytes 8 hi := by
  rw [joinBytes8_eq_finAppend]
  exact encFixedBytes_append lo hi

private theorem joinBytes8Four_eq_finAppend (b0 b1 b2 b3 : FixedBytes 8) :
    joinBytes8Four b0 b1 b2 b3 = Fin.append (joinBytes8 b0 b1) (joinBytes8 b2 b3) := by
  funext i
  by_cases h1 : i.val < 16
  · have hi : i = Fin.castAdd 16 ⟨i.val, h1⟩ := Fin.ext rfl
    rw [hi, Fin.append_left]
    by_cases h0 : i.val < 8
    · simp [joinBytes8Four, joinBytes8, h0]
    · simp only [joinBytes8Four, joinBytes8, Fin.val_castAdd, h0, h1, ↓reduceDIte]
  · have hi : i = Fin.natAdd 16 (⟨i.val - 16, by omega⟩ : Fin 16) := Fin.ext (by dsimp; omega)
    rw [hi, Fin.append_right]
    have h0 : ¬ 16 + (i.val - 16) < 8 := by omega
    have h1' : ¬ 16 + (i.val - 16) < 16 := by omega
    by_cases h2 : i.val < 24
    · have h2' : 16 + (i.val - 16) < 24 := by omega
      have hsub : i.val - 16 < 8 := by omega
      simp only [joinBytes8Four, joinBytes8, Fin.val_natAdd, h0, h1', h2', hsub, ↓reduceDIte]
      exact congrArg b2 (Fin.ext (by dsimp; omega))
    · have h2' : ¬ 16 + (i.val - 16) < 24 := by omega
      have hsub : ¬ i.val - 16 < 8 := by omega
      simp only [joinBytes8Four, joinBytes8, Fin.val_natAdd, h0, h1', h2', hsub, ↓reduceDIte]
      exact congrArg b3 (Fin.ext (by dsimp; omega))

private theorem computableInPolyTime_gcmSivDeriveBlock (c : Fin 6) :
    ComputableInPolyTime (fun nonce : FixedBytes 12 => gcmSivDeriveBlock nonce c)
      (encFixedBytes 12) (encFixedBytes 16) := by
  have henc12 : ComputableInPolyTime (encFixedBytes 12) (encFixedBytes 12) encBits :=
    (ComputableInPolyTime.id' (encIn := encFixedBytes 12)).of_enc_eq fun _ => rfl
  have hbits : ComputableInPolyTime
      (fun nonce : FixedBytes 12 =>
        encFixedBytes 4 (natToFixedBytesLE 4 c.val) ++ encFixedBytes 12 nonce)
      (encFixedBytes 12) encBits :=
    ComputableInPolyTime.bitsAppend (.const _) henc12
  exact hbits.of_enc_eq fun nonce => by
    simp [encFixedBytes_gcmSivDeriveBlock]

private theorem computableInPolyTime_gcmSivHalfBlock :
    ComputableInPolyTime gcmSivHalfBlock (encFixedBytes 16) (encFixedBytes 8) := by
  have henc16 : ComputableInPolyTime (encFixedBytes 16) (encFixedBytes 16) encBits :=
    (ComputableInPolyTime.id' (encIn := encFixedBytes 16)).of_enc_eq fun _ => rfl
  have hbits : ComputableInPolyTime (fun blk : FixedBytes 16 => (encFixedBytes 16 blk).take 64)
      (encFixedBytes 16) encBits :=
    ComputableInPolyTime.bitsTakeWithInput henc16 (.const 64)
  exact hbits.of_enc_eq fun blk => by
    simp [encFixedBytes_gcmSivHalfBlock]

private theorem computableInPolyTime_joinBytes8 :
    ComputableInPolyTime (fun p : FixedBytes 8 × FixedBytes 8 => joinBytes8 p.1 p.2)
      (encProd (encFixedBytes 8) (encFixedBytes 8)) (encFixedBytes 16) := by
  have h1 : ComputableInPolyTime (fun p : FixedBytes 8 × FixedBytes 8 => encFixedBytes 8 p.1)
      (encProd (encFixedBytes 8) (encFixedBytes 8)) encBits :=
    (ComputableInPolyTime.fst (encFixedBytes 8) (encFixedBytes 8)).of_enc_eq fun _ => rfl
  have h2 : ComputableInPolyTime (fun p : FixedBytes 8 × FixedBytes 8 => encFixedBytes 8 p.2)
      (encProd (encFixedBytes 8) (encFixedBytes 8)) encBits :=
    (ComputableInPolyTime.snd (encFixedBytes 8) (encFixedBytes 8)).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.bitsAppend h1 h2).of_enc_eq fun p => by
    simp [encFixedBytes_joinBytes8]

private theorem computableInPolyTime_finAppend16 :
    ComputableInPolyTime (fun p : FixedBytes 16 × FixedBytes 16 => Fin.append p.1 p.2)
      (encProd (encFixedBytes 16) (encFixedBytes 16)) (encFixedBytes 32) := by
  have h1 : ComputableInPolyTime (fun p : FixedBytes 16 × FixedBytes 16 => encFixedBytes 16 p.1)
      (encProd (encFixedBytes 16) (encFixedBytes 16)) encBits :=
    (ComputableInPolyTime.fst (encFixedBytes 16) (encFixedBytes 16)).of_enc_eq fun _ => rfl
  have h2 : ComputableInPolyTime (fun p : FixedBytes 16 × FixedBytes 16 => encFixedBytes 16 p.2)
      (encProd (encFixedBytes 16) (encFixedBytes 16)) encBits :=
    (ComputableInPolyTime.snd (encFixedBytes 16) (encFixedBytes 16)).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.bitsAppend h1 h2).of_enc_eq fun p => by
    simpa only [encBits_apply] using encFixedBytes_append p.1 p.2

/-- Word-level realization of `gcmSivKdf128ToBlockCipher` using `fixedBytesOracleCodec 16 16` and
`gcmSivKdf128Codec`. -/
@[expose]
def gcmSivKdf128ToBlockCipherWord (A : FunctionOracleComp Unit Bool) :
    FunctionOracleComp Unit Bool :=
  (fixedBytesOracleCodec 16 16).toWord (fun _ => 128) (fun _ w => (Decoder.fixedBytes 16).decode w)
    (gcmSivKdf128ToBlockCipher (gcmSivKdf128Codec.adapt A))

/-- Word-level realization of `gcmSivKdf256ToBlockCipher` using `fixedBytesOracleCodec 16 16` and
`gcmSivKdf256Codec`. -/
@[expose]
def gcmSivKdf256ToBlockCipherWord (A : FunctionOracleComp Unit Bool) :
    FunctionOracleComp Unit Bool :=
  (fixedBytesOracleCodec 16 16).toWord (fun _ => 128) (fun _ w => (Decoder.fixedBytes 16).decode w)
    (gcmSivKdf256ToBlockCipher (gcmSivKdf256Codec.adapt A))

private def queryHalfBlock (c : Fin 6) (nonce : FixedBytes 12) :
    FunctionOracleComp Unit (FixedBytes 8) :=
  gcmSivHalfBlock <$>
    (fixedBytesOracleCodec 16 16).queryWord (fun _ => 128)
      (fun _ w => (Decoder.fixedBytes 16).decode w) (gcmSivDeriveBlock nonce c)

private def queryJoin16 (c0 c1 : Fin 6) (nonce : FixedBytes 12) :
    FunctionOracleComp Unit (FixedBytes 16) := do
  let h0 ← queryHalfBlock c0 nonce
  let h1 ← queryHalfBlock c1 nonce
  return joinBytes8 h0 h1

private def gcmSivKdf128WordBody (nonce : FixedBytes 12) : FunctionOracleComp Unit (List Bool) := do
  let kAuth ← queryJoin16 0 1 nonce
  let kEnc ← queryJoin16 2 3 nonce
  return encProd (encFixedBytes 16) (encFixedBytes 16) (kAuth, kEnc)

private def gcmSivKdf256WordBody (nonce : FixedBytes 12) : FunctionOracleComp Unit (List Bool) := do
  let kAuth ← queryJoin16 0 1 nonce
  let kEncLo ← queryJoin16 2 3 nonce
  let kEncHi ← queryJoin16 4 5 nonce
  return encProd (encFixedBytes 16) (encFixedBytes 32) (kAuth, Fin.append kEncLo kEncHi)

private def gcmSivKdf128WordHandler (req : Unit × List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  match decFixedBytes 12 req.2 with
  | none => pure []
  | some nonce => gcmSivKdf128WordBody nonce

private def gcmSivKdf256WordHandler (req : Unit × List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  match decFixedBytes 12 req.2 with
  | none => pure []
  | some nonce => gcmSivKdf256WordBody nonce

private theorem gcmSivKdf128ToBlockCipherWord_eq_simulate (A : FunctionOracleComp Unit Bool) :
    gcmSivKdf128ToBlockCipherWord A = ProbOracleComp.simulate gcmSivKdf128WordHandler A := by
  unfold gcmSivKdf128ToBlockCipherWord OracleCodec.toWord OracleCodec.adapt
    gcmSivKdf128ToBlockCipher
  rw [ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
  congr 1
  funext req
  simp only [OracleCodec.functionOracle, gcmSivKdf128Codec, gcmSivKdf128WordHandler,
    gcmSivKdf128WordBody, queryJoin16, queryHalfBlock]
  cases decFixedBytes 12 req.2 with
  | none => rfl
  | some nonce =>
    simp [ProbOracleComp.simulate_map, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      bind_assoc, bind_pure_comp, Functor.map_map]

private theorem gcmSivKdf256ToBlockCipherWord_eq_simulate (A : FunctionOracleComp Unit Bool) :
    gcmSivKdf256ToBlockCipherWord A = ProbOracleComp.simulate gcmSivKdf256WordHandler A := by
  unfold gcmSivKdf256ToBlockCipherWord OracleCodec.toWord OracleCodec.adapt
    gcmSivKdf256ToBlockCipher
  rw [ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
  congr 1
  funext req
  simp only [OracleCodec.functionOracle, gcmSivKdf256Codec, gcmSivKdf256WordHandler,
    gcmSivKdf256WordBody, queryJoin16, queryHalfBlock]
  cases decFixedBytes 12 req.2 with
  | none => rfl
  | some nonce =>
    simp [ProbOracleComp.simulate_map, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      bind_assoc, bind_pure_comp, Functor.map_map, joinBytes8Four_eq_finAppend]

private theorem isOraclePPTOn_queryHalfBlock (c : Fin 6) :
    IsOraclePPTOn (Operation := Unit) (encFixedBytes 12) (encFixedBytes 8) (queryHalfBlock c) := by
  have hencBlock : ComputableInPolyTime (fun n : FixedBytes 12 =>
      encFixedBytes 16 (gcmSivDeriveBlock n c)) (encFixedBytes 12) encBits :=
    (computableInPolyTime_gcmSivDeriveBlock c).of_enc_eq fun _ => rfl
  have hencQ : ComputableInPolyTime
      (fun n : FixedBytes 12 => (fixedBytesOracleCodec 16 16).encodeQuery (gcmSivDeriveBlock n c))
      (encFixedBytes 12) (encProd (encFinEnum Unit) encBits) :=
    ComputableInPolyTime.prod (.const ()) hencBlock
  have hdec16 : ComputableInPolyTime (Decoder.fixedBytes 16).decode encBits (encFixedBytes 16) := by
    have htake : ComputableInPolyTime
        (fun w : List Bool => (w ++ List.replicate 128 false).take 128) encBits encBits :=
      ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsAppend .id' (.const (List.replicate 128 false))) (.const 128)
    exact htake.of_enc_eq fun w => by
      simp [Decoder.fixedBytes, encFixedBytes_apply, bytesToBitsBE_bitsToFixedBytesBE]
  have hdec : ComputableInPolyTime
      (fun p : FixedBytes 12 × List Bool => (Decoder.fixedBytes 16).decode p.2)
      (encProd (encFixedBytes 12) encBits) (encFixedBytes 16) :=
    hdec16.comp (ComputableInPolyTime.snd (encFixedBytes 12) encBits)
  exact (IsOraclePPTOn.queryWord (fixedBytesOracleCodec 16 16) hencQ (.const 128) hdec).map
    computableInPolyTime_gcmSivHalfBlock

private theorem isOraclePPTOn_queryJoin16 (c0 c1 : Fin 6) :
    IsOraclePPTOn (Operation := Unit) (encFixedBytes 12) (encFixedBytes 16)
      (queryJoin16 c0 c1) := by
  have h0 := isOraclePPTOn_queryHalfBlock c0
  have h1 : IsOraclePPTOn (Operation := Unit) (encProd (encFixedBytes 12) (encFixedBytes 8))
      (encFixedBytes 8) (fun p : FixedBytes 12 × FixedBytes 8 => queryHalfBlock c1 p.1) :=
    (isOraclePPTOn_queryHalfBlock c1).preprocess (ComputableInPolyTime.fst _ _)
  have hfin : ComputableInPolyTime
      (fun p : (FixedBytes 12 × FixedBytes 8) × FixedBytes 8 => joinBytes8 p.1.2 p.2)
      (encProd (encProd (encFixedBytes 12) (encFixedBytes 8)) (encFixedBytes 8))
      (encFixedBytes 16) :=
    computableInPolyTime_joinBytes8.comp
      (ComputableInPolyTime.prod
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _))
  exact h0.bind_with (h1.bind_with hfin.isOraclePPTOn)

private theorem isOraclePPTOn_gcmSivKdf128WordBody :
    IsOraclePPTOn (Operation := Unit) (encFixedBytes 12) encBits gcmSivKdf128WordBody := by
  have h0 := isOraclePPTOn_queryJoin16 0 1
  have h1 : IsOraclePPTOn (Operation := Unit) (encProd (encFixedBytes 12) (encFixedBytes 16))
      (encFixedBytes 16) (fun p : FixedBytes 12 × FixedBytes 16 => queryJoin16 2 3 p.1) :=
    (isOraclePPTOn_queryJoin16 2 3).preprocess (ComputableInPolyTime.fst _ _)
  have hpair : ComputableInPolyTime
      (fun p : (FixedBytes 12 × FixedBytes 16) × FixedBytes 16 => (p.1.2, p.2))
      (encProd (encProd (encFixedBytes 12) (encFixedBytes 16)) (encFixedBytes 16))
      (encProd (encFixedBytes 16) (encFixedBytes 16)) :=
    ComputableInPolyTime.prod
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _)
  have hfin : ComputableInPolyTime
      (fun p : (FixedBytes 12 × FixedBytes 16) × FixedBytes 16 =>
        encProd (encFixedBytes 16) (encFixedBytes 16) (p.1.2, p.2))
      (encProd (encProd (encFixedBytes 12) (encFixedBytes 16)) (encFixedBytes 16)) encBits :=
    hpair.of_enc_eq fun _ => rfl
  exact h0.bind_with (h1.bind_with hfin.isOraclePPTOn)

private theorem isOraclePPTOn_gcmSivKdf256WordBody :
    IsOraclePPTOn (Operation := Unit) (encFixedBytes 12) encBits gcmSivKdf256WordBody := by
  have h0 := isOraclePPTOn_queryJoin16 0 1
  have h1 : IsOraclePPTOn (Operation := Unit) (encProd (encFixedBytes 12) (encFixedBytes 16))
      (encFixedBytes 16) (fun p : FixedBytes 12 × FixedBytes 16 => queryJoin16 2 3 p.1) :=
    (isOraclePPTOn_queryJoin16 2 3).preprocess (ComputableInPolyTime.fst _ _)
  have h2 : IsOraclePPTOn (Operation := Unit)
      (encProd (encProd (encFixedBytes 12) (encFixedBytes 16)) (encFixedBytes 16))
      (encFixedBytes 16)
      (fun p : (FixedBytes 12 × FixedBytes 16) × FixedBytes 16 => queryJoin16 4 5 p.1.1) :=
    (isOraclePPTOn_queryJoin16 4 5).preprocess
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hkAuth : ComputableInPolyTime
      (fun p : ((FixedBytes 12 × FixedBytes 16) × FixedBytes 16) × FixedBytes 16 => p.1.1.2)
      (encProd (encProd (encProd (encFixedBytes 12) (encFixedBytes 16)) (encFixedBytes 16))
        (encFixedBytes 16)) (encFixedBytes 16) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hloHi : ComputableInPolyTime
      (fun p : ((FixedBytes 12 × FixedBytes 16) × FixedBytes 16) × FixedBytes 16 => (p.1.2, p.2))
      (encProd (encProd (encProd (encFixedBytes 12) (encFixedBytes 16)) (encFixedBytes 16))
        (encFixedBytes 16)) (encProd (encFixedBytes 16) (encFixedBytes 16)) :=
    ComputableInPolyTime.prod
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _)
  have hfin : ComputableInPolyTime
      (fun p : ((FixedBytes 12 × FixedBytes 16) × FixedBytes 16) × FixedBytes 16 =>
        encProd (encFixedBytes 16) (encFixedBytes 32) (p.1.1.2, Fin.append p.1.2 p.2))
      (encProd (encProd (encProd (encFixedBytes 12) (encFixedBytes 16)) (encFixedBytes 16))
        (encFixedBytes 16)) encBits :=
    (ComputableInPolyTime.prod hkAuth (computableInPolyTime_finAppend16.comp hloHi)).of_enc_eq
      fun _ => rfl
  exact h0.bind_with (h1.bind_with (h2.bind_with hfin.isOraclePPTOn))

private theorem isOraclePPTOn_fixed12WordSimulate {α : Type} {input : α ↪ List Bool}
    {body : FixedBytes 12 → FunctionOracleComp Unit (List Bool)}
    {handler : Unit × List Bool → FunctionOracleComp Unit (List Bool)}
    {A : α → FunctionOracleComp Unit Bool}
    (hbody : IsOraclePPTOn (Operation := Unit) (encFixedBytes 12) encBits body)
    (hhandler : ∀ req, handler req = match decFixedBytes 12 req.2 with
      | some nonce => body nonce
      | none => pure [])
    (hA : IsOraclePPTOn input encBool A) :
    IsOraclePPTOn input encBool (fun a => ProbOracleComp.simulate handler (A a)) := by
  have hh : IsOraclePPTOn (encStatelessHandlerCall input (encFinEnum Unit)) encBits
      (fun p : α × (Unit × List Bool) => handler p.2) := by
    have hite : IsOraclePPTOn (encStatelessHandlerCall input (encFinEnum Unit)) encBits
        (fun p : α × (Unit × List Bool) =>
          if (decFixedBytes 12 p.2.2).isSome then
            body ((decFixedBytes 12 p.2.2).getD 0)
          else pure []) := by
      have _ := hbody
      have _ := ComputableInPolyTime.decFixedBytes 12
      realize_ppt [encStatelessHandlerCall]
    refine hite.congr fun p ExtState oracle ext => ?_
    refine congrArg (fun prog => ProbOracleComp.runWith oracle prog ext) ?_
    rw [hhandler]
    cases decFixedBytes 12 p.2.2 <;> rfl
  exact hA.isOraclePPTOn_simulate (handler := fun _ req => handler req)
    (ComputableInPolyTime.id' (encIn := input)) hh

/-- **Strict oracle-PPT certificate for `gcmSivKdf128ToBlockCipherWord`** (certifying
`gcmSivKdf128ToBlockCipher`): preserves `IsOraclePPTOn` for every input encoding. -/
theorem isOraclePPTOn_gcmSivKdf128ToBlockCipherWord {α : Type} {input : α ↪ List Bool}
    {A : α → FunctionOracleComp Unit Bool} (hA : IsOraclePPTOn input encBool A) :
    IsOraclePPTOn input encBool (fun a => gcmSivKdf128ToBlockCipherWord (A a)) := by
  simpa only [← gcmSivKdf128ToBlockCipherWord_eq_simulate] using
    isOraclePPTOn_fixed12WordSimulate (handler := gcmSivKdf128WordHandler)
      isOraclePPTOn_gcmSivKdf128WordBody
      (fun ⟨(), w⟩ => by simp only [gcmSivKdf128WordHandler]; cases decFixedBytes 12 w <;> rfl) hA

/-- **Strict oracle-PPT certificate for `gcmSivKdf256ToBlockCipherWord`** (certifying
`gcmSivKdf256ToBlockCipher`): preserves `IsOraclePPTOn` for every input encoding. -/
theorem isOraclePPTOn_gcmSivKdf256ToBlockCipherWord {α : Type} {input : α ↪ List Bool}
    {A : α → FunctionOracleComp Unit Bool} (hA : IsOraclePPTOn input encBool A) :
    IsOraclePPTOn input encBool (fun a => gcmSivKdf256ToBlockCipherWord (A a)) := by
  simpa only [← gcmSivKdf256ToBlockCipherWord_eq_simulate] using
    isOraclePPTOn_fixed12WordSimulate (handler := gcmSivKdf256WordHandler)
      isOraclePPTOn_gcmSivKdf256WordBody
      (fun ⟨(), w⟩ => by simp only [gcmSivKdf256WordHandler]; cases decFixedBytes 12 w <;> rfl) hA

end KdfEfficiency

/-! ### 3. Strict oracle-PPT certificate for `mraeKdfReduction` -/

section MRAEKdfEfficiency

/-- Word-level realization of `mraeKdfReduction` over canonical `aeadTwoChannelCodec` and
`wordKdfCodec`, capping external KDF key replies to `keyCap` bits. -/
@[expose]
def mraeKdfReductionWord
    (inner : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validMsg validNonce : List Bool → Bool) (keyCap : ℕ)
    (A : FunctionOracleComp Bool Bool) : FunctionOracleComp Unit Bool :=
  wordKdfCodec.toWord (fun _ => keyCap) (fun _ w => w)
    (mraeKdfReduction inner validMsg validNonce (aeadTwoChannelCodec.adapt A))

private def mraeKdfWordHandler
    (inner : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validMsg validNonce : List Bool → Bool) (keyCap : ℕ)
    (req : Bool × List Bool)
    (st : MRAEState (List Bool) (List Bool) (List Bool) (List Bool)) :
    FunctionOracleComp Unit
      (List Bool × MRAEState (List Bool) (List Bool) (List Bool) (List Bool)) :=
  if req.1 then
    match decodeDecQuery req.2 with
    | none => pure ([], st)
    | some q =>
      if st.ok && validNonce q.nonce && decide (q ∉ st.log) then do
        let k' ← List.take keyCap <$> ProbOracleComp.query ((), q.nonce)
        return (encSilentOption encBits (inner.decrypt k' q.ct q.ad q.nonce), st)
      else
        pure (encSilentOption encBits none, st)
  else
    match decodeEncQuery req.2 with
    | none => pure ([], st)
    | some q =>
      if st.ok && validMsg q.msg && validNonce q.nonce && decide (q ∉ st.seenQueries) then do
        let k' ← List.take keyCap <$> ProbOracleComp.query ((), q.nonce)
        let ct := inner.encrypt k' q.msg q.ad q.nonce
        return (encSilentOption encBits (some ct),
          ⟨true, q :: st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: st.log⟩)
      else
        pure (encSilentOption encBits none, ⟨false, st.seenQueries, st.log⟩)

private theorem runWith_mraeKdfReductionWord_eq
    (inner : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validMsg validNonce : List Bool → Bool) (keyCap : ℕ) (A : FunctionOracleComp Bool Bool)
    (ExtState : Type) (oracle : Unit × List Bool → StateT ExtState PMF (List Bool))
    (ext : ExtState) :
    ProbOracleComp.runWith oracle (mraeKdfReductionWord inner validMsg validNonce keyCap A) ext =
      ProbOracleComp.runWith oracle
        ((fun res => res.2.ok && res.1) <$>
          ((OracleComp.interpret
            (OracleComp.sumHandler
              (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
              (mraeKdfWordHandler inner validMsg validNonce keyCap))
            A).run ⟨true, [], []⟩)) ext := by
  unfold mraeKdfReductionWord mraeKdfReduction OracleCodec.toWord OracleCodec.adapt
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, ProbOracleComp.runWith_map]
  rw [ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_run_interpret,
    ProbOracleComp.runWith_run_interpret, ProbOracleComp.runWith_simulate]
  rw [PMF.map]
  congr 1
  congr 1
  congr 1
  funext ⟨ch, word⟩ ⟨st, e⟩
  simp only [StateT.run, OracleCodec.functionOracle, aeadTwoChannelCodec, mraeKdfWordHandler]
  cases ch
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hd : decodeEncQuery word with
    | none => simp only [Option.map_none, runWith_norm, pmf_norm]
    | some q =>
      simp only [Option.map_some, mraeKdfHandler, runWith_norm, pmf_norm]
      split_ifs
      · simp only [OracleCodec.queryWord, wordKdfCodec, runWith_norm, pmf_norm]; rfl
      · simp only [runWith_norm, pmf_norm]; rfl
  · simp only [↓reduceIte]
    cases hd : decodeDecQuery word with
    | none => simp only [Option.map_none, runWith_norm, pmf_norm]
    | some q =>
      simp only [Option.map_some, mraeKdfHandler, runWith_norm, pmf_norm]
      split_ifs
      · simp only [OracleCodec.queryWord, wordKdfCodec, runWith_norm, pmf_norm]; rfl
      · simp only [runWith_norm, pmf_norm]; rfl

private theorem computableInPolyTime_decodeEncQuery :
    ComputableInPolyTime decodeEncQuery encBits
      (encOption (encEncQuery encBits encBits encBits)) := by
  have h : decodeEncQuery = fun word =>
      let w₀ := undelimit word
      let rest := dropDelimited word
      let ad := undelimit rest
      let nonce := dropDelimited rest
      if delimit w₀ ++ delimit ad ++ nonce == word then some ⟨w₀, ad, nonce⟩ else none :=
    funext decodeEncQuery_eq_ite
  rw [h]
  realize_ppt

private theorem computableInPolyTime_decodeDecQuery :
    ComputableInPolyTime decodeDecQuery encBits
      (encOption (encForgery encBits encBits encBits)) := by
  have h : decodeDecQuery = fun word =>
      let w₀ := undelimit word
      let rest := dropDelimited word
      let ad := undelimit rest
      let nonce := dropDelimited rest
      if delimit w₀ ++ delimit ad ++ nonce == word then some ⟨w₀, ad, nonce⟩ else none :=
    funext decodeDecQuery_eq_ite
  rw [h]
  realize_ppt

private structure MRAEKdfCall (α : Type) where
  caller : α
  ch : Bool
  word : List Bool
  st : MRAEState (List Bool) (List Bool) (List Bool) (List Bool)

private enc_structure encMRAEKdfCall (α : Type) (input : α ↪ List Bool) : MRAEKdfCall α where
  caller : input,
  ch : encBool,
  word : encBits,
  st : encMRAEState

private theorem isOraclePPTOn_mraeKdfDecBranch {α : Type} (input : α ↪ List Bool)
    (inner : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (keyCap : ℕ)
    (hDec : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × (List Bool × List Bool) =>
        inner.decrypt p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encBits encBits) (encProd encBits encBits)) (encSilentOption encBits)) :
    IsOraclePPTOn (Operation := Unit) (encMRAEKdfCall α input) (encProd encBits encMRAEState)
      (fun c : MRAEKdfCall α =>
        let q := (decodeDecQuery c.word).getD ⟨[], [], []⟩
        do
          let k' ← List.take keyCap <$> ProbOracleComp.query ((), q.nonce)
          return (encSilentOption encBits (inner.decrypt k' q.ct q.ad q.nonce), c.st)) := by
  have _ := computableInPolyTime_decodeDecQuery
  have hq : IsOraclePPTOn (Operation := Unit) (encMRAEKdfCall α input) encBits
      (fun c : MRAEKdfCall α =>
        List.take keyCap <$>
          ProbOracleComp.query ((), ((decodeDecQuery c.word).getD ⟨[], [], []⟩).nonce)) :=
    IsOraclePPTOn.query_take () (by realize_ppt) (.const keyCap)
  have hpost : ComputableInPolyTime
      (fun p : MRAEKdfCall α × List Bool =>
        let q := (decodeDecQuery p.1.word).getD ⟨[], [], []⟩
        (encSilentOption encBits (inner.decrypt p.2 q.ct q.ad q.nonce), p.1.st))
      (encProd (encMRAEKdfCall α input) encBits) (encProd encBits encMRAEState) := by
    have harg : ComputableInPolyTime
        (fun p : MRAEKdfCall α × List Bool =>
          let q := (decodeDecQuery p.1.word).getD ⟨[], [], []⟩
          ((p.2, q.ct), (q.ad, q.nonce)))
        (encProd (encMRAEKdfCall α input) encBits)
        (encProd (encProd encBits encBits) (encProd encBits encBits)) := by
      realize_ppt
    have hd : ComputableInPolyTime
        (fun p : MRAEKdfCall α × List Bool =>
          let q := (decodeDecQuery p.1.word).getD ⟨[], [], []⟩
          encSilentOption encBits (inner.decrypt p.2 q.ct q.ad q.nonce))
        (encProd (encMRAEKdfCall α input) encBits) encBits :=
      (hDec.comp harg).of_enc_eq fun _ => rfl
    exact ComputableInPolyTime.prod hd (by realize_ppt)
  exact hq.bind_with hpost.isOraclePPTOn

private theorem isOraclePPTOn_mraeKdfEncBranch {α : Type} (input : α ↪ List Bool)
    (inner : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (keyCap : ℕ)
    (hEnc : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × (List Bool × List Bool) =>
        inner.encrypt p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encBits encBits) (encProd encBits encBits)) encBits) :
    IsOraclePPTOn (Operation := Unit) (encMRAEKdfCall α input) (encProd encBits encMRAEState)
      (fun c : MRAEKdfCall α =>
        let q := (decodeEncQuery c.word).getD ⟨[], [], []⟩
        do
          let k' ← List.take keyCap <$> ProbOracleComp.query ((), q.nonce)
          let ct := inner.encrypt k' q.msg q.ad q.nonce
          return (encSilentOption encBits (some ct),
            ⟨true, q :: c.st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: c.st.log⟩)) := by
  have _ := computableInPolyTime_decodeEncQuery
  have hq : IsOraclePPTOn (Operation := Unit) (encMRAEKdfCall α input) encBits
      (fun c : MRAEKdfCall α =>
        List.take keyCap <$>
          ProbOracleComp.query ((), ((decodeEncQuery c.word).getD ⟨[], [], []⟩).nonce)) :=
    IsOraclePPTOn.query_take () (by realize_ppt) (.const keyCap)
  have hpost : ComputableInPolyTime
      (fun p : MRAEKdfCall α × List Bool =>
        let q := (decodeEncQuery p.1.word).getD ⟨[], [], []⟩
        let ct := inner.encrypt p.2 q.msg q.ad q.nonce
        (encSilentOption encBits (some ct),
          (⟨true, q :: p.1.st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: p.1.st.log⟩ :
            MRAEState (List Bool) (List Bool) (List Bool) (List Bool))))
      (encProd (encMRAEKdfCall α input) encBits) (encProd encBits encMRAEState) := by
    have harg : ComputableInPolyTime
        (fun p : MRAEKdfCall α × List Bool =>
          let q := (decodeEncQuery p.1.word).getD ⟨[], [], []⟩
          ((p.2, q.msg), (q.ad, q.nonce)))
        (encProd (encMRAEKdfCall α input) encBits)
        (encProd (encProd encBits encBits) (encProd encBits encBits)) := by
      realize_ppt
    have hct : ComputableInPolyTime
        (fun p : MRAEKdfCall α × List Bool =>
          let q := (decodeEncQuery p.1.word).getD ⟨[], [], []⟩
          inner.encrypt p.2 q.msg q.ad q.nonce)
        (encProd (encMRAEKdfCall α input) encBits) encBits :=
      hEnc.comp harg
    have hrep : ComputableInPolyTime
        (fun p : MRAEKdfCall α × List Bool =>
          let q := (decodeEncQuery p.1.word).getD ⟨[], [], []⟩
          encSilentOption encBits (some (inner.encrypt p.2 q.msg q.ad q.nonce)))
        (encProd (encMRAEKdfCall α input) encBits) encBits :=
      (by realize_ppt : ComputableInPolyTime
        (fun p : MRAEKdfCall α × List Bool =>
          let q := (decodeEncQuery p.1.word).getD ⟨[], [], []⟩
          some (inner.encrypt p.2 q.msg q.ad q.nonce))
        (encProd (encMRAEKdfCall α input) encBits) (encSilentOption encBits)).of_enc_eq
        fun _ => rfl
    exact ComputableInPolyTime.prod hrep (by realize_ppt)
  exact hq.bind_with hpost.isOraclePPTOn

private theorem isOraclePPTOn_mraeKdfWordHandler {α : Type} (input : α ↪ List Bool)
    (inner : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validMsg validNonce : List Bool → Bool) (keyCap : ℕ)
    (hEnc : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × (List Bool × List Bool) =>
        inner.encrypt p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encBits encBits) (encProd encBits encBits)) encBits)
    (hDec : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × (List Bool × List Bool) =>
        inner.decrypt p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encBits encBits) (encProd encBits encBits)) (encSilentOption encBits))
    (hVM : ComputableInPolyTime validMsg encBits encBool)
    (hVN : ComputableInPolyTime validNonce encBits encBool) :
    IsOraclePPTOn (Operation := Unit) (encHandlerCall input encBool encMRAEState)
      (encProd encBits encMRAEState)
      (fun p : α × (Bool × List Bool) ×
          MRAEState (List Bool) (List Bool) (List Bool) (List Bool) =>
        mraeKdfWordHandler inner validMsg validNonce keyCap p.2.1 p.2.2) := by
  have _ := computableInPolyTime_decodeEncQuery
  have _ := computableInPolyTime_decodeDecQuery
  have _ := isOraclePPTOn_mraeKdfDecBranch input inner keyCap hDec
  have _ := isOraclePPTOn_mraeKdfEncBranch input inner keyCap hEnc
  have hcall : IsOraclePPTOn (Operation := Unit) (encMRAEKdfCall α input)
      (encProd encBits encMRAEState)
      (fun c : MRAEKdfCall α =>
        if c.ch then
          if (decodeDecQuery c.word).isSome then
            let q := (decodeDecQuery c.word).getD ⟨[], [], []⟩
            if c.st.ok && validNonce q.nonce && decide (q ∉ c.st.log) then
              (do
                let k' ← List.take keyCap <$> ProbOracleComp.query ((), q.nonce)
                return (encSilentOption encBits (inner.decrypt k' q.ct q.ad q.nonce), c.st))
            else pure (encSilentOption encBits none, c.st)
          else pure ([], c.st)
        else
          if (decodeEncQuery c.word).isSome then
            let q := (decodeEncQuery c.word).getD ⟨[], [], []⟩
            if c.st.ok && validMsg q.msg && validNonce q.nonce &&
                decide (q ∉ c.st.seenQueries) then
              (do
                let k' ← List.take keyCap <$> ProbOracleComp.query ((), q.nonce)
                let ct := inner.encrypt k' q.msg q.ad q.nonce
                return (encSilentOption encBits (some ct),
                  ⟨true, q :: c.st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: c.st.log⟩))
            else pure (encSilentOption encBits none, ⟨false, c.st.seenQueries, c.st.log⟩)
          else pure ([], c.st)) := by
    realize_ppt
  have hprep := hcall.preprocess
    (input := encHandlerCall input encBool encMRAEState)
    (prepare := fun p : α × (Bool × List Bool) ×
        MRAEState (List Bool) (List Bool) (List Bool) (List Bool) =>
      ⟨p.1, p.2.1.1, p.2.1.2, p.2.2⟩)
    (by realize_ppt [encHandlerCall])
  refine hprep.congr fun p ExtState oracle ext => ?_
  refine congrArg (fun prog => ProbOracleComp.runWith oracle prog ext) ?_
  simp only [mraeKdfWordHandler]
  cases p.2.1.1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases decodeEncQuery p.2.1.2 <;> rfl
  · simp only [↓reduceIte]
    cases decodeDecQuery p.2.1.2 <;> rfl

private theorem mraeKdfWordHandler_preserve
    (inner : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validMsg validNonce : List Bool → Bool) (keyCap : ℕ) (ctCap decCap : ℕ → ℕ)
    (hCtLen : ∀ k m d n, k.length ≤ keyCap → (inner.encrypt k m d n).length ≤ ctCap m.length)
    (hDecLen : ∀ k c d n m, k.length ≤ keyCap → inner.decrypt k c d n = some m →
      m.length ≤ decCap c.length)
    (req : Bool × List Bool) (st : MRAEState (List Bool) (List Bool) (List Bool) (List Bool))
    (result : List Bool × MRAEState (List Bool) (List Bool) (List Bool) (List Bool))
    (hresult : result ∈ OracleComp.support
      (mraeKdfWordHandler inner validMsg validNonce keyCap req st)) :
    let res := 8 * ctCap (undelimit req.2).length + 4 * decCap (undelimit req.2).length +
      8 * req.2.length + 32
    True ∧ result.1.length ≤ res ∧
      (encMRAEState result.2).length ≤ (encMRAEState st).length + res := by
  rcases req with ⟨ch, word⟩
  intro res
  unfold mraeKdfWordHandler at hresult
  cases ch
  · simp only [Bool.false_eq_true, ↓reduceIte] at hresult
    cases hd : decodeEncQuery word with
    | none =>
      simp only [hd] at hresult; supp_cases hresult
      exact ⟨trivial, by simp, by dsimp only [res]; omega⟩
    | some q =>
      simp only [hd] at hresult
      have hword : delimit q.msg ++ delimit q.ad ++ q.nonce = word := by
        simpa [encEncQuery_apply, encBits_apply] using (decodeEncQuery_eq_some_iff word q).mp hd
      have hmsg : q.msg = undelimit word := by
        rw [← hword, List.append_assoc, undelimit_delimit_append]
      have hqLen : (encEncQuery encBits encBits encBits q).length = word.length := by
        simpa [encEncQuery_apply, encBits_apply] using congrArg List.length hword
      have hadLen : (delimit q.ad).length + q.nonce.length ≤ word.length := by
        rw [← hword]; simp
      split_ifs at hresult
      · supp_cases hresult with ⟨_, ⟨raw, _, rfl⟩, rfl⟩
        have hct : (inner.encrypt (List.take keyCap raw) q.msg q.ad q.nonce).length ≤
            ctCap (undelimit word).length := by
          rw [← hmsg]; exact hCtLen _ _ _ _ (List.length_take_le _ _)
        refine ⟨trivial, by dsimp only [res]; simp [encSilentOption_some]; omega, ?_⟩
        have hfl : (encForgery encBits encBits encBits
            ⟨inner.encrypt (List.take keyCap raw) q.msg q.ad q.nonce, q.ad, q.nonce⟩).length ≤
            2 * ctCap (undelimit word).length + 2 + word.length := by
          have hfa : (encForgery encBits encBits encBits
              ⟨inner.encrypt (List.take keyCap raw) q.msg q.ad q.nonce, q.ad, q.nonce⟩).length =
              (delimit (inner.encrypt (List.take keyCap raw) q.msg q.ad q.nonce)).length +
                (delimit q.ad).length + q.nonce.length := by
            simp [encForgery_apply, encBits_apply, List.length_append, Nat.add_assoc]
          rw [hfa, length_delimit]; omega
        enc_len [encMRAEState_apply, res]
      · supp_cases hresult
        refine ⟨trivial, by simp [encSilentOption_none], by enc_len [encMRAEState_apply, res]⟩
  · simp only [↓reduceIte] at hresult
    cases hd : decodeDecQuery word with
    | none =>
      simp only [hd] at hresult; supp_cases hresult
      exact ⟨trivial, by simp, by dsimp only [res]; omega⟩
    | some q =>
      simp only [hd] at hresult
      have hword : delimit q.ct ++ delimit q.ad ++ q.nonce = word := by
        simpa [encForgery_apply, encBits_apply] using (decodeDecQuery_eq_some_iff word q).mp hd
      have hctw : q.ct = undelimit word := by
        rw [← hword, List.append_assoc, undelimit_delimit_append]
      split_ifs at hresult
      · supp_cases hresult with ⟨_, ⟨raw, _, rfl⟩, rfl⟩
        refine ⟨trivial, ?_, by dsimp only [res]; omega⟩
        cases hdec : inner.decrypt (List.take keyCap raw) q.ct q.ad q.nonce with
        | none => simp [encSilentOption_none]
        | some m =>
          have hm := hDecLen _ _ _ _ m (List.length_take_le _ _) hdec
          rw [hctw] at hm
          dsimp only [res]; simp [encSilentOption_some]; omega
      · supp_cases hresult
        exact ⟨trivial, by simp [encSilentOption_none], by dsimp only [res]; omega⟩

/-- **Strict oracle-PPT certificate for `mraeKdfReductionWord`** (certifying `mraeKdfReduction`):
preserves `IsOraclePPTOn` whenever `inner.encrypt`, `inner.decrypt`, `validMsg`, `validNonce`, and
output-length caps `ctCap`, `decCap` are polynomial-time computable. -/
theorem isOraclePPTOn_mraeKdfReductionWord {α : Type} {input : α ↪ List Bool}
    (inner : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validMsg validNonce : List Bool → Bool) (keyCap : ℕ) (ctCap decCap : ℕ → ℕ)
    (hEnc : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × (List Bool × List Bool) =>
        inner.encrypt p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encBits encBits) (encProd encBits encBits)) encBits)
    (hDec : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × (List Bool × List Bool) =>
        inner.decrypt p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encBits encBits) (encProd encBits encBits)) (encSilentOption encBits))
    (hVM : ComputableInPolyTime validMsg encBits encBool)
    (hVN : ComputableInPolyTime validNonce encBits encBool)
    (hCtCap : ComputableInPolyTime ctCap encUnary encUnary)
    (hDecCap : ComputableInPolyTime decCap encUnary encUnary)
    (hCtLen : ∀ k m d n, k.length ≤ keyCap → (inner.encrypt k m d n).length ≤ ctCap m.length)
    (hDecLen : ∀ k c d n m, k.length ≤ keyCap → inner.decrypt k c d n = some m →
      m.length ≤ decCap c.length)
    {A : α → FunctionOracleComp Bool Bool} (hA : IsOraclePPTOn input encBool A) :
    IsOraclePPTOn input encBool
      (fun a => mraeKdfReductionWord inner validMsg validNonce keyCap (A a)) := by
  have hhandler := isOraclePPTOn_mraeKdfWordHandler input inner validMsg validNonce keyCap
    hEnc hDec hVM hVN
  let resources (_ : α) (word : List Bool) : ℕ :=
    8 * ctCap (undelimit word).length + 4 * decCap (undelimit word).length + 8 * word.length + 32
  have hrun : IsOraclePPTOn (Operation := Unit) input (encProd encBool encMRAEState)
      (fun a =>
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (mraeKdfWordHandler inner validMsg validNonce keyCap))
          (A a)).run ⟨true, [], []⟩) := by
    refine hA.run_interpret_preprocess_open
      (prepare := id)
      (initial := fun _ =>
        (⟨true, [], []⟩ : MRAEState (List Bool) (List Bool) (List Bool) (List Bool)))
      (resources := resources)
      (ComputableInPolyTime.id' (encIn := input)) hhandler (.const _)
      (fun _ _ => True) (fun _ => trivial) (by realize_ppt [resources]) ?_
    intro _ req st _ result hresult
    exact mraeKdfWordHandler_preserve inner validMsg validNonce keyCap ctCap decCap hCtLen hDecLen
      req st result hresult
  have hmapped : IsOraclePPTOn (Operation := Unit) input encBool
      (fun a =>
        (fun res => res.2.ok && res.1) <$>
          ((OracleComp.interpret
            (OracleComp.sumHandler
              (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
              (mraeKdfWordHandler inner validMsg validNonce keyCap))
            (A a)).run ⟨true, [], []⟩)) :=
    hrun.map (by realize_ppt)
  exact hmapped.congr fun a ExtState oracle ext =>
    (runWith_mraeKdfReductionWord_eq inner validMsg validNonce keyCap (A a)
      ExtState oracle ext).symm

end MRAEKdfEfficiency

/-! ### 4. Strict oracle-PPT certificate for `mraeSingleNonceHybrid` -/

section SingleNonceHybridEfficiency

/-- Word-level realization of `mraeSingleNonceHybrid` over canonical `aeadTwoChannelCodec`. -/
@[expose]
noncomputable def mraeSingleNonceHybridWord {u : ℕ} {K' : Type} [Fintype K'] [Nonempty K']
    (inner : NonceCipher K' (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleCt : List Bool → ProbComp (List Bool))
    (validMsg validNonce : List Bool → Bool) (nonces : Fin u ↪ List Bool) (j : Fin u)
    (ctCap decCap : ℕ → ℕ) (A : FunctionOracleComp Bool Bool) :
    FunctionOracleComp Bool Bool :=
  aeadTwoChannelCodec.toWord
    (Sum.elim (fun q => ctCap q.msg.length + 1) (fun q => decCap q.ct.length + 1))
    (fun q w => match q with | .inl _ => decSilentOptionBits w | .inr _ => decSilentOptionBits w)
    (mraeSingleNonceHybrid inner sampleCt validMsg validNonce nonces j
      (aeadTwoChannelCodec.adapt A))

private def mraeSingleNonceWordHandler {u : ℕ} {K' : Type}
    (inner : NonceCipher K' (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleCt : List Bool → ProbComp (List Bool))
    (validMsg validNonce : List Bool → Bool) (nonces : Fin u ↪ List Bool) (j : Fin u)
    (ctCap decCap : ℕ → ℕ) (keys : Fin u → K')
    (req : Bool × List Bool)
    (st : MRAEState (List Bool) (List Bool) (List Bool) (List Bool)) :
    FunctionOracleComp Bool
      (List Bool × MRAEState (List Bool) (List Bool) (List Bool) (List Bool)) :=
  if req.1 then
    match decodeDecQuery req.2 with
    | none => pure ([], st)
    | some q =>
      if st.ok && validNonce q.nonce && decide (q ∉ st.log) then
        match nonceIdx nonces q.nonce with
        | none => pure (encSilentOption encBits none, st)
        | some i =>
          if i.val < j.val then pure (encSilentOption encBits none, st)
          else if i = j then do
            let raw ← List.take (decCap q.ct.length + 1) <$>
              ProbOracleComp.query (true, encForgery encBits encBits encBits q)
            return (encSilentOption encBits (decSilentOptionBits raw), st)
          else
            pure (encSilentOption encBits (inner.decrypt (keys i) q.ct q.ad q.nonce), st)
      else pure (encSilentOption encBits none, st)
  else
    match decodeEncQuery req.2 with
    | none => pure ([], st)
    | some q =>
      if st.ok && validMsg q.msg && validNonce q.nonce && decide (q ∉ st.seenQueries) then
        match nonceIdx nonces q.nonce with
        | none => pure (encSilentOption encBits none, ⟨false, st.seenQueries, st.log⟩)
        | some i =>
          if i.val < j.val then do
            let ct ← ProbOracleComp.sample (sampleCt q.msg)
            return (encSilentOption encBits (some ct),
              ⟨true, q :: st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: st.log⟩)
          else if i = j then do
            let raw ← List.take (ctCap q.msg.length + 1) <$>
              ProbOracleComp.query (false, encEncQuery encBits encBits encBits q)
            match decSilentOptionBits raw with
            | some ct =>
              return (encSilentOption encBits (some ct),
                ⟨true, q :: st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: st.log⟩)
            | none =>
              return (encSilentOption encBits none, ⟨false, st.seenQueries, st.log⟩)
          else
            let ct := inner.encrypt (keys i) q.msg q.ad q.nonce
            pure (encSilentOption encBits (some ct),
              ⟨true, q :: st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: st.log⟩)
      else pure (encSilentOption encBits none, ⟨false, st.seenQueries, st.log⟩)

private theorem runWith_mraeSingleNonceHybridWord_eq {u : ℕ} {K' : Type} [Fintype K'] [Nonempty K']
    (inner : NonceCipher K' (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleCt : List Bool → ProbComp (List Bool))
    (validMsg validNonce : List Bool → Bool) (nonces : Fin u ↪ List Bool) (j : Fin u)
    (ctCap decCap : ℕ → ℕ) (A : FunctionOracleComp Bool Bool)
    (ExtState : Type) (oracle : Bool × List Bool → StateT ExtState PMF (List Bool))
    (ext : ExtState) :
    ProbOracleComp.runWith oracle
        (mraeSingleNonceHybridWord inner sampleCt validMsg validNonce nonces j ctCap decCap A)
        ext =
      ProbOracleComp.runWith oracle
        (do
          let keys ← ProbOracleComp.sample (ProbComp.uniform (Fin u → K'))
          let res ← (OracleComp.interpret
            (OracleComp.sumHandler
              (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
              (mraeSingleNonceWordHandler inner sampleCt validMsg validNonce nonces j ctCap decCap
                keys))
            A).run ⟨true, [], []⟩
          return (res.2.ok && res.1)) ext := by
  unfold mraeSingleNonceHybridWord mraeSingleNonceHybrid OracleCodec.toWord OracleCodec.adapt
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
    ProbOracleComp.simulate_pure, ProbOracleComp.runWith_sample_bind]
  refine congrArg (PMF.bind (ProbComp.eval (ProbComp.uniform (Fin u → K'))))
    (funext fun keys => ?_)
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure]
  rw [ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_run_interpret,
    ProbOracleComp.runWith_run_interpret, ProbOracleComp.runWith_simulate]
  congr 1
  congr 1
  congr 1
  funext ⟨ch, word⟩ ⟨st, e⟩
  simp only [StateT.run, OracleCodec.functionOracle, aeadTwoChannelCodec,
    mraeSingleNonceWordHandler]
  cases ch
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hd : decodeEncQuery word with
    | none => simp only [Option.map_none, runWith_norm, pmf_norm]
    | some q =>
      simp only [Option.map_some, mraeSingleNonceHandler, runWith_norm, pmf_norm]
      split_ifs
      · cases hidx : nonceIdx nonces q.nonce with
        | none => simp only [runWith_norm, pmf_norm]; rfl
        | some i =>
          dsimp only
          split_ifs
          · simp only [runWith_norm, pmf_norm, Function.comp_def]; rfl
          · rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
            simp only [OracleCodec.queryWord, Sum.elim_inl, ProbOracleComp.runWith_map,
              ProbOracleComp.runWith_query, runWith_norm, pmf_norm, Function.comp_def]
            rw [PMF.map]
            congr 1; funext ⟨raw, e'⟩
            cases hdec : decSilentOptionBits (List.take (ctCap q.msg.length + 1) raw) <;>
              (simp [hdec, runWith_norm, pmf_norm]; rfl)
          · simp only [runWith_norm, pmf_norm]; rfl
      · simp only [runWith_norm, pmf_norm]; rfl
  · simp only [↓reduceIte]
    cases hd : decodeDecQuery word with
    | none => simp only [Option.map_none, runWith_norm, pmf_norm]
    | some q =>
      simp only [Option.map_some, mraeSingleNonceHandler, runWith_norm, pmf_norm]
      split_ifs
      · cases hidx : nonceIdx nonces q.nonce with
        | none => simp only [runWith_norm, pmf_norm]; rfl
        | some i =>
          dsimp only
          split_ifs
          · simp only [runWith_norm, pmf_norm]; rfl
          · rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
            simp only [OracleCodec.queryWord, Sum.elim_inr, ProbOracleComp.runWith_map,
              ProbOracleComp.runWith_query, runWith_norm, pmf_norm, Function.comp_def]
            rw [PMF.map]; rfl
          · simp only [runWith_norm, pmf_norm]; rfl
      · simp only [runWith_norm, pmf_norm]; rfl

private theorem eval_replicate_map_ofFn_uniform {u : ℕ} {K' : Type} [Fintype K'] [Nonempty K']
    (defaultK : K') (sampleKey' : ProbComp K')
    (hunif : ProbComp.eval sampleKey' = PMF.uniformOfFintype K') :
    ProbComp.eval ((fun xs : List K' => fun i : Fin u => xs.getD i.val defaultK) <$>
        OracleComp.replicate u sampleKey') =
      PMF.uniformOfFintype (Fin u → K') := by
  induction u with
  | zero =>
    ext f
    have hf : f = (fun i : Fin 0 => ([] : List K').getD i.val defaultK) := funext fun i => i.elim0
    simp [OracleComp.replicate_zero, pmf_norm, PMF.uniformOfFintype_apply, hf]
  | succ u ih =>
    rw [OracleComp.replicate_succ]
    simp only [ProbComp.eval_map, ProbComp.eval_bind, hunif, PMF.map_bind]
    have hstep : ∀ k : K',
        ((ProbComp.eval (OracleComp.replicate u sampleKey')).map
          fun xs : List K' => fun i : Fin (u + 1) => (k :: xs).getD i.val defaultK) =
          (PMF.uniformOfFintype (Fin u → K')).map (Fin.cons k) := by
      intro k
      rw [← ih, ProbComp.eval_map, PMF.map_comp]
      refine congrArg (fun g => (ProbComp.eval (OracleComp.replicate u sampleKey')).map g) ?_
      funext xs i
      refine Fin.cases rfl (fun _ => rfl) i
    have hbind : ((PMF.uniformOfFintype K').bind fun k =>
          (ProbComp.eval (OracleComp.replicate u sampleKey')).map
            fun xs : List K' => fun i : Fin (u + 1) => (k :: xs).getD i.val defaultK) =
        (PMF.uniformOfFintype K').bind fun k =>
          (PMF.uniformOfFintype (Fin u → K')).map (Fin.cons k) :=
      congrArg (PMF.bind (PMF.uniformOfFintype K')) (funext hstep)
    simp only [PMF.map_comp, Function.comp_def]
    rw [hbind]
    let e : K' × (Fin u → K') ≃ (Fin (u + 1) → K') :=
      { toFun := fun (k, f) => Fin.cons k f
        invFun := fun g => (g 0, fun i => g i.succ)
        left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl)
        right_inv := fun _ => funext fun i => Fin.cases rfl (fun _ => rfl) i }
    have hprod : ((PMF.uniformOfFintype K').bind fun k =>
        (PMF.uniformOfFintype (Fin u → K')).map fun f => (k, f)) =
        PMF.uniformOfFintype (K' × (Fin u → K')) := by
      classical
      have hneK : (Fintype.card K' : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      ext ⟨k, f⟩
      simp only [PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype,
        Fintype.card_prod, Nat.cast_mul, Prod.mk.injEq]
      have hinner : ∀ a : K',
          (∑ b : Fin u → K', if k = a ∧ f = b then (Fintype.card (Fin u → K') : ENNReal)⁻¹
            else 0) =
            if k = a then (Fintype.card (Fin u → K') : ENNReal)⁻¹ else 0 := by
        intro a; by_cases hka : k = a <;> simp [hka]
      simp only [hinner, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        ENNReal.mul_inv (Or.inl hneK) (Or.inl (ENNReal.natCast_ne_top _))]
    calc
      (PMF.uniformOfFintype K').bind (fun k => (PMF.uniformOfFintype (Fin u → K')).map (Fin.cons k))
          = ((PMF.uniformOfFintype K').bind fun k =>
              (PMF.uniformOfFintype (Fin u → K')).map fun f => (k, f)).map e := by
            simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, e, Equiv.coe_fn_mk]
      _ = (PMF.uniformOfFintype (K' × (Fin u → K'))).map e := by rw [hprod]
      _ = PMF.uniformOfFintype (Fin (u + 1) → K') := PMF.uniformOfFintype_map_equiv e

private theorem isPPTOn_uniformFinFun {u : ℕ} {K' : Type} [Fintype K'] [Nonempty K']
    (encK' : K' ↪ List Bool) (defaultK : K') (sampleKey' : ProbComp K')
    (hsample : IsPPTOn encUnit encK' fun _ => sampleKey')
    (hunif : ProbComp.eval sampleKey' = PMF.uniformOfFintype K') :
    IsPPTOn encUnit (encFinFun u encK') (fun _ : Unit => ProbComp.uniform (Fin u → K')) := by
  have hrep : IsPPTOn encUnit (encList encK')
      (fun _ : Unit => OracleComp.replicate u sampleKey') :=
    hsample.replicate (.const u)
  have hproj : ComputableInPolyTime
      (fun xs : List K' => fun i : Fin u => xs.getD i.val defaultK)
      (encList encK') (encFinFun u encK') := by
    have hstep : ∀ (n : ℕ) (f : Fin n → List K' → K'),
        (∀ i, ComputableInPolyTime (f i) (encList encK') encK') →
        ComputableInPolyTime (fun xs => List.ofFn (fun i => f i xs))
          (encList encK') (encList encK') := by
      intro n
      induction n with
      | zero => intro f _; simpa using (ComputableInPolyTime.const ([] : List K'))
      | succ n ih =>
        intro f hf
        have _ := hf 0
        have _ := ih (fun i => f i.succ) (fun i => hf i.succ)
        have hcons : ComputableInPolyTime
            (fun xs => f 0 xs :: List.ofFn (fun i : Fin n => f i.succ xs))
            (encList encK') (encList encK') := by
          realize_ppt
        simpa only [List.ofFn_succ] using hcons
    have hofFn := hstep u (fun i xs => xs.getD i.val defaultK) (fun i => by realize_ppt)
    exact hofFn.of_enc_eq fun _ => rfl
  refine (hrep.map hproj).congr fun _ => ?_
  simpa only [ProbComp.eval_uniform] using
    eval_replicate_map_ofFn_uniform (u := u) defaultK sampleKey' hunif

private theorem computableInPolyTime_nonceIdx {u : ℕ} (nonces : Fin u ↪ List Bool) :
    ComputableInPolyTime (nonceIdx nonces) encBits (encSilentOption (encFinEnum (Fin u))) := by
  have hstep : ∀ (ls : List (Fin u)),
      ComputableInPolyTime (fun w : List Bool => ls.find? fun i => decide (nonces i = w))
        encBits (encSilentOption (encFinEnum (Fin u))) := by
    intro ls
    induction ls with
    | nil => exact ComputableInPolyTime.const none
    | cons a tl ih =>
      have hite : ComputableInPolyTime
          (fun w : List Bool => if nonces a == w then some a else
            tl.find? fun i => decide (nonces i = w))
          encBits (encSilentOption (encFinEnum (Fin u))) := by
        realize_ppt
      refine hite.of_enc_eq fun w => ?_
      simp only [List.find?_cons]
      by_cases h : nonces a = w <;> simp [h]
  exact hstep (List.finRange u)

private theorem computableInPolyTime_finFunLookup {u : ℕ} {K' : Type}
    (encK' : K' ↪ List Bool) (defaultK : K') :
    ComputableInPolyTime (fun p : (Fin u → K') × Fin u => p.1 p.2)
      (encProd (encFinFun u encK') (encFinEnum (Fin u))) encK' := by
  have hof : ComputableInPolyTime (fun keys : Fin u → K' => List.ofFn keys)
      (encFinFun u encK') (encList encK') :=
    (ComputableInPolyTime.id' (encIn := encFinFun u encK')).of_enc_eq fun _ => rfl
  have _ : ComputableInPolyTime (fun i : Fin u => i.val) (encFinEnum (Fin u)) encUnary := by
    realize_ppt
  have hlist : ComputableInPolyTime
      (fun p : (Fin u → K') × Fin u => (List.ofFn p.1).getD p.2.val defaultK)
      (encProd (encFinFun u encK') (encFinEnum (Fin u))) encK' := by
    realize_ppt
  refine hlist.of_enc_eq fun ⟨keys, i⟩ => ?_
  simp [List.getD_eq_getElem?_getD, i.isLt]

private theorem computableInPolyTime_decSilentOptionBits :
    ComputableInPolyTime decSilentOptionBits encBits (encSilentOption encBits) := by
  have hite : ComputableInPolyTime
      (fun w : List Bool => if w.isEmpty then none else some w.tail)
      encBits (encSilentOption encBits) := by
    realize_ppt
  refine hite.of_enc_eq fun w => ?_
  cases w <;> rfl

private structure HybridCall (α K' : Type) (u : ℕ) where
  caller : α
  keys : Fin u → K'
  ch : Bool
  word : List Bool
  st : MRAEState (List Bool) (List Bool) (List Bool) (List Bool)

private enc_structure encHybridCall (α : Type) (K' : Type) (u : ℕ)
    (input : α ↪ List Bool) (encK' : K' ↪ List Bool) : HybridCall α K' u where
  caller : input,
  keys : (encFinFun u encK'),
  ch : encBool,
  word : encBits,
  st : encMRAEState

private def hybridEncFwdBody {u : ℕ} {α K' : Type} (ctCap : ℕ → ℕ)
    (c : HybridCall α K' u) :
    FunctionOracleComp Bool
      (List Bool × MRAEState (List Bool) (List Bool) (List Bool) (List Bool)) :=
  let q := (decodeEncQuery c.word).getD ⟨[], [], []⟩
  do
    let raw ← List.take (ctCap q.msg.length + 1) <$>
      ProbOracleComp.query (false, encEncQuery encBits encBits encBits q)
    match decSilentOptionBits raw with
    | some ct =>
      return (encSilentOption encBits (some ct),
        ⟨true, q :: c.st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: c.st.log⟩)
    | none =>
      return (encSilentOption encBits none, ⟨false, c.st.seenQueries, c.st.log⟩)

private def hybridDecFwdBody {u : ℕ} {α K' : Type} (decCap : ℕ → ℕ)
    (c : HybridCall α K' u) :
    FunctionOracleComp Bool
      (List Bool × MRAEState (List Bool) (List Bool) (List Bool) (List Bool)) :=
  let q := (decodeDecQuery c.word).getD ⟨[], [], []⟩
  do
    let raw ← List.take (decCap q.ct.length + 1) <$>
      ProbOracleComp.query (true, encForgery encBits encBits encBits q)
    return (encSilentOption encBits (decSilentOptionBits raw), c.st)

private def hybridEncSampleBody {u : ℕ} {α K' : Type}
    (sampleCt : List Bool → ProbComp (List Bool)) (c : HybridCall α K' u) :
    FunctionOracleComp Bool
      (List Bool × MRAEState (List Bool) (List Bool) (List Bool) (List Bool)) :=
  let q := (decodeEncQuery c.word).getD ⟨[], [], []⟩
  do
    let ct ← ProbOracleComp.sample (sampleCt q.msg)
    return (encSilentOption encBits (some ct),
      ⟨true, q :: c.st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: c.st.log⟩)

private theorem isOraclePPTOn_hybridEncFwd {u : ℕ} {α K' : Type}
    (input : α ↪ List Bool) (encK' : K' ↪ List Bool) (ctCap : ℕ → ℕ)
    (hCtCap : ComputableInPolyTime ctCap encUnary encUnary) :
    IsOraclePPTOn (Operation := Bool) (encHybridCall α K' u input encK')
      (encProd encBits encMRAEState) (hybridEncFwdBody ctCap) := by
  have _ := computableInPolyTime_decodeEncQuery
  have _ := computableInPolyTime_decSilentOptionBits
  have hq : IsOraclePPTOn (Operation := Bool) (encHybridCall α K' u input encK') encBits
      (fun c : HybridCall α K' u =>
        let q := (decodeEncQuery c.word).getD ⟨[], [], []⟩
        List.take (ctCap q.msg.length + 1) <$>
          ProbOracleComp.query (false, encEncQuery encBits encBits encBits q)) :=
    IsOraclePPTOn.query_take false (by realize_ppt) (by realize_ppt)
  have hpost : ComputableInPolyTime
      (fun p : HybridCall α K' u × List Bool =>
        let q := (decodeEncQuery p.1.word).getD ⟨[], [], []⟩
        if (decSilentOptionBits p.2).isSome then
          let ct := (decSilentOptionBits p.2).getD []
          (encSilentOption encBits (some ct),
            (⟨true, q :: p.1.st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: p.1.st.log⟩ :
              MRAEState (List Bool) (List Bool) (List Bool) (List Bool)))
        else
          (encSilentOption encBits none,
            (⟨false, p.1.st.seenQueries, p.1.st.log⟩ :
              MRAEState (List Bool) (List Bool) (List Bool) (List Bool))))
      (encProd (encHybridCall α K' u input encK') encBits) (encProd encBits encMRAEState) := by
    have hrepSome : ComputableInPolyTime
        (fun p : HybridCall α K' u × List Bool =>
          encSilentOption encBits (some ((decSilentOptionBits p.2).getD [])))
        (encProd (encHybridCall α K' u input encK') encBits) encBits :=
      (by realize_ppt : ComputableInPolyTime
        (fun p : HybridCall α K' u × List Bool => some ((decSilentOptionBits p.2).getD []))
        (encProd (encHybridCall α K' u input encK') encBits)
        (encSilentOption encBits)).of_enc_eq fun _ => rfl
    realize_ppt
  have hbind := hq.bind_with
    (second := fun c raw =>
      pure (let q := (decodeEncQuery c.word).getD ⟨[], [], []⟩
        if (decSilentOptionBits raw).isSome then
          let ct := (decSilentOptionBits raw).getD []
          (encSilentOption encBits (some ct),
            (⟨true, q :: c.st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: c.st.log⟩ :
              MRAEState (List Bool) (List Bool) (List Bool) (List Bool)))
        else
          (encSilentOption encBits none,
            (⟨false, c.st.seenQueries, c.st.log⟩ :
              MRAEState (List Bool) (List Bool) (List Bool) (List Bool)))))
    hpost.isOraclePPTOn
  refine hbind.congr fun c ExtState oracle ext => ?_
  refine congrArg (fun prog => ProbOracleComp.runWith oracle prog ext) ?_
  simp only [hybridEncFwdBody]
  congr 1; funext raw
  cases decSilentOptionBits raw <;> rfl

private theorem isOraclePPTOn_hybridDecFwd {u : ℕ} {α K' : Type}
    (input : α ↪ List Bool) (encK' : K' ↪ List Bool) (decCap : ℕ → ℕ)
    (hDecCap : ComputableInPolyTime decCap encUnary encUnary) :
    IsOraclePPTOn (Operation := Bool) (encHybridCall α K' u input encK')
      (encProd encBits encMRAEState) (hybridDecFwdBody decCap) := by
  have _ := computableInPolyTime_decodeDecQuery
  have _ := computableInPolyTime_decSilentOptionBits
  have hq : IsOraclePPTOn (Operation := Bool) (encHybridCall α K' u input encK') encBits
      (fun c : HybridCall α K' u =>
        let q := (decodeDecQuery c.word).getD ⟨[], [], []⟩
        List.take (decCap q.ct.length + 1) <$>
          ProbOracleComp.query (true, encForgery encBits encBits encBits q)) :=
    IsOraclePPTOn.query_take true (by realize_ppt) (by realize_ppt)
  have hpost : ComputableInPolyTime
      (fun p : HybridCall α K' u × List Bool =>
        (encSilentOption encBits (decSilentOptionBits p.2), p.1.st))
      (encProd (encHybridCall α K' u input encK') encBits) (encProd encBits encMRAEState) := by
    have h1 : ComputableInPolyTime
        (fun p : HybridCall α K' u × List Bool =>
          encSilentOption encBits (decSilentOptionBits p.2))
        (encProd (encHybridCall α K' u input encK') encBits) encBits :=
      (computableInPolyTime_decSilentOptionBits.comp (ComputableInPolyTime.snd _ _)).of_enc_eq
        fun _ => rfl
    exact ComputableInPolyTime.prod h1 (by realize_ppt)
  exact hq.bind_with hpost.isOraclePPTOn

private theorem isOraclePPTOn_hybridEncSample {u : ℕ} {α K' : Type}
    (input : α ↪ List Bool) (encK' : K' ↪ List Bool)
    (sampleCt : List Bool → ProbComp (List Bool)) (hSampleCt : IsPPTOn encBits encBits sampleCt) :
    IsOraclePPTOn (Operation := Bool) (encHybridCall α K' u input encK')
      (encProd encBits encMRAEState) (hybridEncSampleBody sampleCt) := by
  have _ := computableInPolyTime_decodeEncQuery
  have hs : IsPPTOn (encHybridCall α K' u input encK') encBits
      (fun c : HybridCall α K' u => sampleCt ((decodeEncQuery c.word).getD ⟨[], [], []⟩).msg) :=
    hSampleCt.preprocess (by realize_ppt)
  have hpost : ComputableInPolyTime
      (fun p : HybridCall α K' u × List Bool =>
        let q := (decodeEncQuery p.1.word).getD ⟨[], [], []⟩
        (encSilentOption encBits (some p.2),
          (⟨true, q :: p.1.st.seenQueries, ⟨p.2, q.ad, q.nonce⟩ :: p.1.st.log⟩ :
            MRAEState (List Bool) (List Bool) (List Bool) (List Bool))))
      (encProd (encHybridCall α K' u input encK') encBits) (encProd encBits encMRAEState) := by
    have hrep : ComputableInPolyTime
        (fun p : HybridCall α K' u × List Bool => encSilentOption encBits (some p.2))
        (encProd (encHybridCall α K' u input encK') encBits) encBits :=
      (by realize_ppt : ComputableInPolyTime
        (fun p : HybridCall α K' u × List Bool => some p.2)
        (encProd (encHybridCall α K' u input encK') encBits)
        (encSilentOption encBits)).of_enc_eq fun _ => rfl
    exact ComputableInPolyTime.prod hrep (by realize_ppt)
  exact (hs.isOraclePPTOn (Operation := Bool)).bind_with hpost.isOraclePPTOn

private theorem isOraclePPTOn_mraeSingleNonceWordHandler {u : ℕ} {K' α : Type}
    (encK' : K' ↪ List Bool) (defaultK : K') (input : α ↪ List Bool)
    (inner : NonceCipher K' (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleCt : List Bool → ProbComp (List Bool))
    (validMsg validNonce : List Bool → Bool) (nonces : Fin u ↪ List Bool) (j : Fin u)
    (ctCap decCap : ℕ → ℕ)
    (hEnc : ComputableInPolyTime
      (fun p : (K' × List Bool) × (List Bool × List Bool) =>
        inner.encrypt p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encK' encBits) (encProd encBits encBits)) encBits)
    (hDec : ComputableInPolyTime
      (fun p : (K' × List Bool) × (List Bool × List Bool) =>
        inner.decrypt p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encK' encBits) (encProd encBits encBits)) (encSilentOption encBits))
    (hSampleCt : IsPPTOn encBits encBits sampleCt)
    (hVM : ComputableInPolyTime validMsg encBits encBool)
    (hVN : ComputableInPolyTime validNonce encBits encBool)
    (hCtCap : ComputableInPolyTime ctCap encUnary encUnary)
    (hDecCap : ComputableInPolyTime decCap encUnary encUnary) :
    IsOraclePPTOn (Operation := Bool)
      (encHandlerCall (encProd input (encFinFun u encK')) encBool encMRAEState)
      (encProd encBits encMRAEState)
      (fun p =>
        mraeSingleNonceWordHandler inner sampleCt validMsg validNonce nonces j ctCap decCap
          p.1.2 p.2.1 p.2.2) := by
  have _ := computableInPolyTime_decodeEncQuery
  have _ := computableInPolyTime_decodeDecQuery
  have _ := computableInPolyTime_nonceIdx nonces
  have _ := isOraclePPTOn_hybridEncFwd (u := u) input encK' ctCap hCtCap
  have _ := isOraclePPTOn_hybridDecFwd (u := u) input encK' decCap hDecCap
  have _ := isOraclePPTOn_hybridEncSample (u := u) input encK' sampleCt hSampleCt
  have _ : ComputableInPolyTime (fun i : Fin u => i.val) (encFinEnum (Fin u)) encUnary := by
    realize_ppt
  have hkeyDec : ComputableInPolyTime
      (fun c : HybridCall α K' u =>
        c.keys ((nonceIdx nonces ((decodeDecQuery c.word).getD ⟨[], [], []⟩).nonce).getD j))
      (encHybridCall α K' u input encK') encK' := by
    have hpair : ComputableInPolyTime
        (fun c : HybridCall α K' u =>
          (c.keys, (nonceIdx nonces ((decodeDecQuery c.word).getD ⟨[], [], []⟩).nonce).getD j))
        (encHybridCall α K' u input encK')
        (encProd (encFinFun u encK') (encFinEnum (Fin u))) := by
      realize_ppt
    exact (computableInPolyTime_finFunLookup (u := u) encK' defaultK).comp hpair
  have hkeyEnc : ComputableInPolyTime
      (fun c : HybridCall α K' u =>
        c.keys ((nonceIdx nonces ((decodeEncQuery c.word).getD ⟨[], [], []⟩).nonce).getD j))
      (encHybridCall α K' u input encK') encK' := by
    have hpair : ComputableInPolyTime
        (fun c : HybridCall α K' u =>
          (c.keys, (nonceIdx nonces ((decodeEncQuery c.word).getD ⟨[], [], []⟩).nonce).getD j))
        (encHybridCall α K' u input encK')
        (encProd (encFinFun u encK') (encFinEnum (Fin u))) := by
      realize_ppt
    exact (computableInPolyTime_finFunLookup (u := u) encK' defaultK).comp hpair
  have _ : ComputableInPolyTime
      (fun c : HybridCall α K' u =>
        let q := (decodeDecQuery c.word).getD ⟨[], [], []⟩
        let i := (nonceIdx nonces q.nonce).getD j
        encSilentOption encBits (inner.decrypt (c.keys i) q.ct q.ad q.nonce))
      (encHybridCall α K' u input encK') encBits := by
    have harg : ComputableInPolyTime
        (fun c : HybridCall α K' u =>
          let q := (decodeDecQuery c.word).getD ⟨[], [], []⟩
          ((c.keys ((nonceIdx nonces q.nonce).getD j), q.ct), (q.ad, q.nonce)))
        (encHybridCall α K' u input encK')
        (encProd (encProd encK' encBits) (encProd encBits encBits)) :=
      ComputableInPolyTime.prod
        (ComputableInPolyTime.prod hkeyDec (by realize_ppt)) (by realize_ppt)
    exact (hDec.comp harg).of_enc_eq fun _ => rfl
  have hEncLocal : ComputableInPolyTime
      (fun c : HybridCall α K' u =>
        let q := (decodeEncQuery c.word).getD ⟨[], [], []⟩
        let i := (nonceIdx nonces q.nonce).getD j
        inner.encrypt (c.keys i) q.msg q.ad q.nonce)
      (encHybridCall α K' u input encK') encBits := by
    have harg : ComputableInPolyTime
        (fun c : HybridCall α K' u =>
          let q := (decodeEncQuery c.word).getD ⟨[], [], []⟩
          ((c.keys ((nonceIdx nonces q.nonce).getD j), q.msg), (q.ad, q.nonce)))
        (encHybridCall α K' u input encK')
        (encProd (encProd encK' encBits) (encProd encBits encBits)) :=
      ComputableInPolyTime.prod
        (ComputableInPolyTime.prod hkeyEnc (by realize_ppt)) (by realize_ppt)
    exact hEnc.comp harg
  have hEncLocalRep : ComputableInPolyTime
      (fun c : HybridCall α K' u =>
        let q := (decodeEncQuery c.word).getD ⟨[], [], []⟩
        let i := (nonceIdx nonces q.nonce).getD j
        encSilentOption encBits (some (inner.encrypt (c.keys i) q.msg q.ad q.nonce)))
      (encHybridCall α K' u input encK') encBits :=
    ((ComputableInPolyTime.optionSome encBits).comp hEncLocal).of_enc_eq fun _ => rfl
  have _ : ComputableInPolyTime
      (fun c : HybridCall α K' u =>
        let q := (decodeEncQuery c.word).getD ⟨[], [], []⟩
        let i := (nonceIdx nonces q.nonce).getD j
        let ct := inner.encrypt (c.keys i) q.msg q.ad q.nonce
        (encSilentOption encBits (some ct),
          (⟨true, q :: c.st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: c.st.log⟩ :
            MRAEState (List Bool) (List Bool) (List Bool) (List Bool))))
      (encHybridCall α K' u input encK') (encProd encBits encMRAEState) := by
    have hst : ComputableInPolyTime
        (fun c : HybridCall α K' u =>
          let q := (decodeEncQuery c.word).getD ⟨[], [], []⟩
          let i := (nonceIdx nonces q.nonce).getD j
          let ct := inner.encrypt (c.keys i) q.msg q.ad q.nonce
          (⟨true, q :: c.st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: c.st.log⟩ :
            MRAEState (List Bool) (List Bool) (List Bool) (List Bool)))
        (encHybridCall α K' u input encK') encMRAEState := by
      have hfog : ComputableInPolyTime
          (fun c : HybridCall α K' u =>
            let q := (decodeEncQuery c.word).getD ⟨[], [], []⟩
            let i := (nonceIdx nonces q.nonce).getD j
            (⟨inner.encrypt (c.keys i) q.msg q.ad q.nonce, q.ad, q.nonce⟩ :
              Forgery (List Bool) (List Bool) (List Bool)))
          (encHybridCall α K' u input encK') (encForgery encBits encBits encBits) := by
        realize_ppt
      realize_ppt
    exact ComputableInPolyTime.prod hEncLocalRep hst
  have hcall : IsOraclePPTOn (Operation := Bool) (encHybridCall α K' u input encK')
      (encProd encBits encMRAEState)
      (fun c : HybridCall α K' u =>
        if c.ch then
          if (decodeDecQuery c.word).isSome then
            let q := (decodeDecQuery c.word).getD ⟨[], [], []⟩
            if c.st.ok && validNonce q.nonce && decide (q ∉ c.st.log) then
              if (nonceIdx nonces q.nonce).isSome then
                let i := (nonceIdx nonces q.nonce).getD j
                if i.val < j.val then pure (encSilentOption encBits none, c.st)
                else if i = j then hybridDecFwdBody decCap c
                else pure (encSilentOption encBits (inner.decrypt (c.keys i) q.ct q.ad q.nonce),
                  c.st)
              else pure (encSilentOption encBits none, c.st)
            else pure (encSilentOption encBits none, c.st)
          else pure ([], c.st)
        else
          if (decodeEncQuery c.word).isSome then
            let q := (decodeEncQuery c.word).getD ⟨[], [], []⟩
            if c.st.ok && validMsg q.msg && validNonce q.nonce &&
                decide (q ∉ c.st.seenQueries) then
              if (nonceIdx nonces q.nonce).isSome then
                let i := (nonceIdx nonces q.nonce).getD j
                if i.val < j.val then hybridEncSampleBody sampleCt c
                else if i = j then hybridEncFwdBody ctCap c
                else
                  let ct := inner.encrypt (c.keys i) q.msg q.ad q.nonce
                  pure (encSilentOption encBits (some ct),
                    ⟨true, q :: c.st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: c.st.log⟩)
              else pure (encSilentOption encBits none, ⟨false, c.st.seenQueries, c.st.log⟩)
            else pure (encSilentOption encBits none, ⟨false, c.st.seenQueries, c.st.log⟩)
          else pure ([], c.st)) := by
    realize_ppt
  have hprep := hcall.preprocess
    (input := encHandlerCall (encProd input (encFinFun u encK')) encBool encMRAEState)
    (prepare := fun p => ⟨p.1.1, p.1.2, p.2.1.1, p.2.1.2, p.2.2⟩)
    (by realize_ppt [encHandlerCall])
  refine hprep.congr fun p ExtState oracle ext => ?_
  refine congrArg (fun prog => ProbOracleComp.runWith oracle prog ext) ?_
  simp only [mraeSingleNonceWordHandler, hybridEncFwdBody, hybridDecFwdBody, hybridEncSampleBody]
  cases p.2.1.1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hd : decodeEncQuery p.2.1.2 with
    | none => rfl
    | some q =>
      simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]
      by_cases hok : (p.2.2.ok && validMsg q.msg && validNonce q.nonce &&
          decide (q ∉ p.2.2.seenQueries)) = true
      · simp only [hok, ↓reduceIte]
        cases nonceIdx nonces q.nonce with
        | none => rfl
        | some i => simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]
      · simp only [hok, Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]
    cases hd : decodeDecQuery p.2.1.2 with
    | none => rfl
    | some q =>
      simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]
      by_cases hok : (p.2.2.ok && validNonce q.nonce && decide (q ∉ p.2.2.log)) = true
      · simp only [hok, ↓reduceIte]
        cases nonceIdx nonces q.nonce with
        | none => rfl
        | some i => simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]
      · simp only [hok, Bool.false_eq_true, ↓reduceIte]

private theorem hybridEncStep_bounds (ctCap decCap : ℕ → ℕ) (word ct : List Bool)
    (q : EncQuery (List Bool) (List Bool) (List Bool))
    (st : MRAEState (List Bool) (List Bool) (List Bool) (List Bool))
    (hword : delimit q.msg ++ delimit q.ad ++ q.nonce = word)
    (hct : ct.length ≤ ctCap q.msg.length) :
    let res := 8 * ctCap (undelimit word).length + 4 * decCap (undelimit word).length +
      8 * word.length + 32
    True ∧ (encSilentOption encBits (some ct)).length ≤ res ∧
      (encMRAEState ⟨true, q :: st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: st.log⟩).length ≤
        (encMRAEState st).length + res := by
  intro res
  have hmsg : q.msg = undelimit word := by
    rw [← hword, List.append_assoc, undelimit_delimit_append]
  have hqLen : (encEncQuery encBits encBits encBits q).length = word.length := by
    simpa [encEncQuery_apply, encBits_apply] using congrArg List.length hword
  have hadLen : (delimit q.ad).length + q.nonce.length ≤ word.length := by
    rw [← hword]; simp
  rw [hmsg] at hct
  refine ⟨trivial, by dsimp only [res]; simp [encSilentOption_some]; omega, ?_⟩
  have hfl : (encForgery encBits encBits encBits ⟨ct, q.ad, q.nonce⟩).length ≤
      2 * ctCap (undelimit word).length + 2 + word.length := by
    have hfa : (encForgery encBits encBits encBits ⟨ct, q.ad, q.nonce⟩).length =
        (delimit ct).length + (delimit q.ad).length + q.nonce.length := by
      simp [encForgery_apply, encBits_apply, List.length_append, Nat.add_assoc]
    rw [hfa, length_delimit]; omega
  enc_len [encMRAEState_apply, res]

private theorem mraeSingleNonceWordHandler_preserve_enc {u : ℕ} {K' : Type}
    (inner : NonceCipher K' (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleCt : List Bool → ProbComp (List Bool))
    (validMsg validNonce : List Bool → Bool) (nonces : Fin u ↪ List Bool) (j : Fin u)
    (ctCap decCap : ℕ → ℕ) (keys : Fin u → K')
    (hCtLen : ∀ k m d n, (inner.encrypt k m d n).length ≤ ctCap m.length)
    (hSampleCtLen : ∀ m ct, ct ∈ (ProbComp.eval (sampleCt m)).support → ct.length ≤ ctCap m.length)
    (word : List Bool) (st : MRAEState (List Bool) (List Bool) (List Bool) (List Bool))
    (result : List Bool × MRAEState (List Bool) (List Bool) (List Bool) (List Bool))
    (hresult : result ∈ OracleComp.support
      (mraeSingleNonceWordHandler inner sampleCt validMsg validNonce nonces j ctCap decCap keys
        (false, word) st)) :
    let res := 8 * ctCap (undelimit word).length + 4 * decCap (undelimit word).length +
      8 * word.length + 32
    True ∧ result.1.length ≤ res ∧
      (encMRAEState result.2).length ≤ (encMRAEState st).length + res := by
  intro res
  unfold mraeSingleNonceWordHandler at hresult
  simp only [Bool.false_eq_true, ↓reduceIte] at hresult
  cases hd : decodeEncQuery word with
  | none =>
    simp only [hd] at hresult; supp_cases hresult
    exact ⟨trivial, by simp, by dsimp only [res]; omega⟩
  | some q =>
    simp only [hd] at hresult
    have hword : delimit q.msg ++ delimit q.ad ++ q.nonce = word := by
      simpa [encEncQuery_apply, encBits_apply] using (decodeEncQuery_eq_some_iff word q).mp hd
    split_ifs at hresult
    · cases hidx : nonceIdx nonces q.nonce with
      | none =>
        simp only [hidx] at hresult; supp_cases hresult
        exact ⟨trivial, by simp [encSilentOption_none], by enc_len [encMRAEState_apply, res]⟩
      | some i =>
        simp only [hidx] at hresult
        split_ifs at hresult
        · supp_cases hresult with ⟨ct, hctSupp, rfl⟩
          change ct ∈ OracleComp.support (ProbOracleComp.sample (sampleCt q.msg)) at hctSupp
          rw [ProbOracleComp.support_sample] at hctSupp
          exact hybridEncStep_bounds ctCap decCap word ct q st hword
            (hSampleCtLen q.msg ct hctSupp)
        · supp_cases hresult with ⟨_, ⟨raw, _, rfl⟩, hres⟩
          cases hso : decSilentOptionBits (List.take (ctCap q.msg.length + 1) raw) with
          | none =>
            simp only [hso] at hres; supp_cases hres
            exact ⟨trivial, by simp [encSilentOption_none], by enc_len [encMRAEState_apply, res]⟩
          | some ct =>
            simp only [hso] at hres; supp_cases hres
            have hct : ct.length ≤ ctCap q.msg.length := by
              have htk := List.length_take_le (ctCap q.msg.length + 1) raw
              cases hw : List.take (ctCap q.msg.length + 1) raw with
              | nil => simp [hw, decSilentOptionBits] at hso
              | cons _ tl =>
                simp only [hw, decSilentOptionBits, Option.some.injEq] at hso
                subst hso; rw [hw, List.length_cons] at htk; omega
            exact hybridEncStep_bounds ctCap decCap word ct q st hword hct
        · supp_cases hresult
          exact hybridEncStep_bounds ctCap decCap word _ q st hword
            (hCtLen (keys i) q.msg q.ad q.nonce)
    · supp_cases hresult
      exact ⟨trivial, by simp [encSilentOption_none], by enc_len [encMRAEState_apply, res]⟩

private theorem mraeSingleNonceWordHandler_preserve_dec {u : ℕ} {K' : Type}
    (inner : NonceCipher K' (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleCt : List Bool → ProbComp (List Bool))
    (validMsg validNonce : List Bool → Bool) (nonces : Fin u ↪ List Bool) (j : Fin u)
    (ctCap decCap : ℕ → ℕ) (keys : Fin u → K')
    (hDecLen : ∀ k c d n m, inner.decrypt k c d n = some m → m.length ≤ decCap c.length)
    (word : List Bool) (st : MRAEState (List Bool) (List Bool) (List Bool) (List Bool))
    (result : List Bool × MRAEState (List Bool) (List Bool) (List Bool) (List Bool))
    (hresult : result ∈ OracleComp.support
      (mraeSingleNonceWordHandler inner sampleCt validMsg validNonce nonces j ctCap decCap keys
        (true, word) st)) :
    let res := 8 * ctCap (undelimit word).length + 4 * decCap (undelimit word).length +
      8 * word.length + 32
    True ∧ result.1.length ≤ res ∧
      (encMRAEState result.2).length ≤ (encMRAEState st).length + res := by
  intro res
  unfold mraeSingleNonceWordHandler at hresult
  simp only [↓reduceIte] at hresult
  cases hd : decodeDecQuery word with
  | none =>
    simp only [hd] at hresult; supp_cases hresult
    exact ⟨trivial, by simp, by dsimp only [res]; omega⟩
  | some q =>
    simp only [hd] at hresult
    have hword : delimit q.ct ++ delimit q.ad ++ q.nonce = word := by
      simpa [encForgery_apply, encBits_apply] using (decodeDecQuery_eq_some_iff word q).mp hd
    have hctw : q.ct = undelimit word := by
      rw [← hword, List.append_assoc, undelimit_delimit_append]
    split_ifs at hresult
    · cases hidx : nonceIdx nonces q.nonce with
      | none =>
        simp only [hidx] at hresult; supp_cases hresult
        exact ⟨trivial, by simp [encSilentOption_none], by dsimp only [res]; omega⟩
      | some i =>
        simp only [hidx] at hresult
        split_ifs at hresult
        · supp_cases hresult
          exact ⟨trivial, by simp [encSilentOption_none], by dsimp only [res]; omega⟩
        · supp_cases hresult with ⟨_, ⟨raw, _, rfl⟩, rfl⟩
          refine ⟨trivial, ?_, by dsimp only [res]; omega⟩
          have htk := List.length_take_le (decCap q.ct.length + 1) raw
          cases hw : List.take (decCap q.ct.length + 1) raw with
          | nil => simp [decSilentOptionBits, encSilentOption_none]
          | cons _ tl =>
            rw [hw, List.length_cons] at htk; rw [hctw] at htk
            dsimp only [res]; simp [decSilentOptionBits, encSilentOption_some]; omega
        · supp_cases hresult
          refine ⟨trivial, ?_, by dsimp only [res]; omega⟩
          cases hdec : inner.decrypt (keys i) q.ct q.ad q.nonce with
          | none => simp [encSilentOption_none]
          | some m =>
            have hm := hDecLen (keys i) q.ct q.ad q.nonce m hdec
            rw [hctw] at hm
            dsimp only [res]; simp [encSilentOption_some]; omega
    · supp_cases hresult
      exact ⟨trivial, by simp [encSilentOption_none], by dsimp only [res]; omega⟩

/-- **Strict oracle-PPT certificate for `mraeSingleNonceHybridWord`** (certifying
`mraeSingleNonceHybrid`): preserves `IsOraclePPTOn` whenever keys can be sampled uniformly in PPT
and `inner.encrypt`, `inner.decrypt`, `sampleCt`, `validMsg`, `validNonce`, and output caps `ctCap`,
`decCap` are polynomial-time computable. -/
theorem isOraclePPTOn_mraeSingleNonceHybridWord {u : ℕ} {K' : Type} [Fintype K'] [Nonempty K']
    {α : Type} (encK' : K' ↪ List Bool) (defaultK : K') (sampleKey' : ProbComp K')
    (hsampleKey : IsPPTOn encUnit encK' fun _ => sampleKey')
    (hunifKey : ProbComp.eval sampleKey' = PMF.uniformOfFintype K')
    {input : α ↪ List Bool}
    (inner : NonceCipher K' (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleCt : List Bool → ProbComp (List Bool))
    (validMsg validNonce : List Bool → Bool) (nonces : Fin u ↪ List Bool) (j : Fin u)
    (ctCap decCap : ℕ → ℕ)
    (hEnc : ComputableInPolyTime
      (fun p : (K' × List Bool) × (List Bool × List Bool) =>
        inner.encrypt p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encK' encBits) (encProd encBits encBits)) encBits)
    (hDec : ComputableInPolyTime
      (fun p : (K' × List Bool) × (List Bool × List Bool) =>
        inner.decrypt p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encK' encBits) (encProd encBits encBits)) (encSilentOption encBits))
    (hSampleCt : IsPPTOn encBits encBits sampleCt)
    (hVM : ComputableInPolyTime validMsg encBits encBool)
    (hVN : ComputableInPolyTime validNonce encBits encBool)
    (hCtCap : ComputableInPolyTime ctCap encUnary encUnary)
    (hDecCap : ComputableInPolyTime decCap encUnary encUnary)
    (hCtLen : ∀ k m d n, (inner.encrypt k m d n).length ≤ ctCap m.length)
    (hSampleCtLen : ∀ m ct, ct ∈ (ProbComp.eval (sampleCt m)).support → ct.length ≤ ctCap m.length)
    (hDecLen : ∀ k c d n m, inner.decrypt k c d n = some m → m.length ≤ decCap c.length)
    {A : α → FunctionOracleComp Bool Bool} (hA : IsOraclePPTOn input encBool A) :
    IsOraclePPTOn input encBool
      (fun a => mraeSingleNonceHybridWord inner sampleCt validMsg validNonce nonces j
        ctCap decCap (A a)) := by
  have hhandler := isOraclePPTOn_mraeSingleNonceWordHandler encK' defaultK input inner sampleCt
    validMsg validNonce nonces j ctCap decCap hEnc hDec hSampleCt hVM hVN hCtCap hDecCap
  let resources (_ : α × (Fin u → K')) (word : List Bool) : ℕ :=
    8 * ctCap (undelimit word).length + 4 * decCap (undelimit word).length + 8 * word.length + 32
  have hrun : IsOraclePPTOn (Operation := Bool) (encProd input (encFinFun u encK'))
      (encProd encBool encMRAEState)
      (fun p =>
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (mraeSingleNonceWordHandler inner sampleCt validMsg validNonce nonces j ctCap decCap
              p.2))
          (A p.1)).run ⟨true, [], []⟩) := by
    refine hA.run_interpret_preprocess_open
      (prepare := Prod.fst)
      (initial := fun _ =>
        (⟨true, [], []⟩ : MRAEState (List Bool) (List Bool) (List Bool) (List Bool)))
      (resources := resources)
      (ComputableInPolyTime.fst input (encFinFun u encK')) hhandler (.const _)
      (fun _ _ => True) (fun _ => trivial) (by realize_ppt [resources]) ?_
    rintro ⟨_, keys⟩ ⟨ch, word⟩ st _ result hresult
    cases ch
    · exact mraeSingleNonceWordHandler_preserve_enc inner sampleCt validMsg validNonce nonces j
        ctCap decCap keys hCtLen hSampleCtLen word st result hresult
    · exact mraeSingleNonceWordHandler_preserve_dec inner sampleCt validMsg validNonce nonces j
        ctCap decCap keys hDecLen word st result hresult
  have hkeys : IsPPTOn input (encFinFun u encK') (fun _ : α => ProbComp.uniform (Fin u → K')) :=
    (isPPTOn_uniformFinFun encK' defaultK sampleKey' hsampleKey hunifKey).preprocess (.const ())
  have hbody : IsOraclePPTOn (Operation := Bool) (encProd input (encFinFun u encK')) encBool
      (fun p => do
        let res ← (OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (mraeSingleNonceWordHandler inner sampleCt validMsg validNonce nonces j ctCap decCap
              p.2))
          (A p.1)).run ⟨true, [], []⟩
        return (res.2.ok && res.1)) := by
    simpa only [bind_pure_comp] using hrun.map (by realize_ppt)
  have hfull := (hkeys.isOraclePPTOn (Operation := Bool)).bind_with
    (second := fun a keys => do
      let res ← (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (mraeSingleNonceWordHandler inner sampleCt validMsg validNonce nonces j ctCap decCap
            keys))
        (A a)).run ⟨true, [], []⟩
      return (res.2.ok && res.1))
    hbody
  exact hfull.congr fun a ExtState oracle ext =>
    (runWith_mraeSingleNonceHybridWord_eq inner sampleCt validMsg validNonce nonces j ctCap decCap
      (A a) ExtState oracle ext).symm

end SingleNonceHybridEfficiency

end Cslib.Crypto.Protocols.AEAD.Committing
