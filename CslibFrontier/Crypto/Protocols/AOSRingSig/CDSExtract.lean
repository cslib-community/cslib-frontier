/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AOSRingSig.Anonymity
public import CslibFrontier.Crypto.Protocols.AOSRingSig.Forking
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.PPT

/-!
# CDS Fork Extraction and Shared Fork-State Invariants

This module provides the CDS verification and transcript-extraction functions
(`cdsVerifyCheck`, `cdsForkIdx`, `cdsForkExtract`, `cdsForkCoord`), the shared fork-state
invariant (`RingForkInv`), and CDS transcript extraction correctness.

## Main definitions

* `Cslib.Crypto.Protocols.AOSRingSig.cdsVerifyCheck`,
  `Cslib.Crypto.Protocols.AOSRingSig.cdsForkIdx`,
  `Cslib.Crypto.Protocols.AOSRingSig.cdsForkExtract`,
  `Cslib.Crypto.Protocols.AOSRingSig.cdsForkCoord`: CDS verification and extraction helpers.
* `Cslib.Crypto.Protocols.AOSRingSig.RingForkInv`: shared fork-runner state invariant.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.AOSRingSig

open Turing.MultiTapeTM
open Cslib.Crypto
open Cslib.Crypto.Game
open Cslib.Crypto.Protocols.ROMSignature
open Cslib.OracleComp
open Cslib.Probability
open Cslib.RandomOracle
open scoped NNReal

section CDSForking

open PrimeOrderGroupFamily Turing.MultiTapeTM Cslib.Probability Cslib.Crypto.Protocols.ROMSignature

section CDSForkFns
variable (F : PrimeOrderGroupFamily)

/-- Verifies a forged CDS signature against the recorded RO table and signed-message log. -/
def cdsVerifyCheck (d : F.Desc) (ringW : List (List Bool)) (width : ℕ)
    (st : RingForkState) (msg sigWord : List Bool) : Bool :=
  let (ok, coms, chals) := cdsVerifyPrecheck F d ringW sigWord
  let point := encRingHashInput ⟨ringW, msg, encList encBits coms⟩
  let lk := st.table.lookup point
  let hWord := lk.getD []
  ok && !st.log.contains msg && lk.isSome && (hWord.length == width) &&
    (sumMod (F.order d) chals == ofBits hWord % F.order d)

/-- CDS fork-index selector: extracts the RO cache position matching the challenge hash input of a
valid forged signature on a fresh message. -/
def cdsForkIdx (d : F.Desc) (ringW : List (List Bool)) (width : ℕ)
    (out : (List Bool × List Bool) × RingForkState) : Option ℕ :=
  let ((msg, sigWord), st) := out
  if cdsVerifyCheck F d ringW width st msg sigWord then
    let (_, coms, _) := cdsVerifyPrecheck F d ringW sigWord
    let point := encRingHashInput ⟨ringW, msg, encList encBits coms⟩
    (List.range st.roKeys.length).find? fun i =>
      st.roKeys.reverse.getD i [] == point
  else none

/-- CDS discrete-log extractor: recovers the encoded witness scalar from two forked transcripts
satisfying `cdsForkCoord`. -/
def cdsForkExtract (d : F.Desc) (ringW : List (List Bool)) (_width : ℕ)
    (out1 out2 : (List Bool × List Bool) × RingForkState) : List Bool :=
  let ((_, sigW1), _) := out1
  let ((_, sigW2), _) := out2
  let sig1 := decoderCDSRingSigWord.decode sigW1
  let sig2 := decoderCDSRingSigWord.decode sigW2
  let iOpt := (List.range ringW.length).find? fun i =>
    !(sig1.chals.getD i [] == sig2.chals.getD i [])
  iOpt.elim [] fun i =>
    (extractNat (F.order d)
      (ofBits (sig1.chals.getD i [])) (ofBits (sig1.resps.getD i []))
      (ofBits (sig2.chals.getD i [])) (ofBits (sig2.resps.getD i []))).bits

/-- Recovers the signer's ring coordinate `Fin m` from two CDS transcripts sharing the same
challenge-hash RO query index. -/
def cdsForkCoord (ringW : List (List Bool)) (m : ℕ)
    (out1 out2 : (List Bool × List Bool) × RingForkState) : Option (Fin m) :=
  let ((_, sigW1), _) := out1
  let ((_, sigW2), _) := out2
  let sig1 := decoderCDSRingSigWord.decode sigW1
  let sig2 := decoderCDSRingSigWord.decode sigW2
  match (List.range ringW.length).find? fun i =>
      !(sig1.chals.getD i [] == sig2.chals.getD i []) with
  | none => none
  | some i => if hi : i < m then some ⟨i, hi⟩ else none

/-- Input type for CDS signature verification and fork-index polynomial-time checks. -/
abbrev CDSCheckIn (F : PrimeOrderGroupFamily) :=
  F.Desc × List (List Bool) × ℕ × (List Bool × List Bool) × RingForkState

/-- Input pair type for CDS two-transcript fork extraction polynomial-time checks. -/
abbrev CDSForkPairIn (F : PrimeOrderGroupFamily) :=
  F.Desc × List (List Bool) × ℕ ×
    ((List Bool × List Bool) × RingForkState) ×
    ((List Bool × List Bool) × RingForkState)

private lemma computableInPolyTime_cdsVerifyHashInput :
    ComputableInPolyTime
      (fun p : CDSCheckIn F =>
        encRingHashInput ⟨p.2.1, p.2.2.2.1.1,
          encList encBits (cdsVerifyPrecheck F p.1 p.2.1 p.2.2.2.1.2).2.1⟩)
      (encProd F.encDesc (encProd (encList encBits) (encProd encNat
        (encProd (encProd encBits encBits) encRingForkState))))
      encBits := by
  let encIn : CDSCheckIn F ↪ List Bool :=
    encProd F.encDesc (encProd (encList encBits) (encProd encNat
      (encProd (encProd encBits encBits) encRingForkState)))
  have hd : ComputableInPolyTime (fun p : CDSCheckIn F => p.1) encIn F.encDesc :=
    ComputableInPolyTime.fst _ _
  have hp2 := ComputableInPolyTime.snd F.encDesc
    (encProd (encList encBits) (encProd encNat (encProd (encProd encBits encBits)
      encRingForkState)))
  have hring : ComputableInPolyTime (fun p : CDSCheckIn F => p.2.1) encIn (encList encBits) :=
    (ComputableInPolyTime.fst _ _).comp hp2
  have hp222 := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hp2)
  have hmsg : ComputableInPolyTime (fun p : CDSCheckIn F => p.2.2.2.1.1) encIn encBits :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hp222)
  have hsig : ComputableInPolyTime (fun p : CDSCheckIn F => p.2.2.2.1.2) encIn encBits :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hp222)
  have hpre21 := (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp
      (computableInPolyTime_cdsVerifyPrecheck F hd hring hsig))
  have hcom : ComputableInPolyTime (fun p : CDSCheckIn F =>
      encList encBits (cdsVerifyPrecheck F p.1 p.2.1 p.2.2.2.1.2).2.1)
      encIn encBits := ComputableInPolyTime.encoding_comp hpre21
  have hhash : ComputableInPolyTime (fun p : CDSCheckIn F =>
      RingHashInput.mk p.2.1 p.2.2.2.1.1
        (encList encBits (cdsVerifyPrecheck F p.1 p.2.1 p.2.2.2.1.2).2.1))
      encIn encRingHashInput := by
    have _ := hring; have _ := hmsg; have _ := hcom
    fun_prop
  exact ComputableInPolyTime.encoding_comp hhash

private lemma computableInPolyTime_cdsVerifyCheck :
    ComputableInPolyTime
      (fun p : CDSCheckIn F =>
        cdsVerifyCheck F p.1 p.2.1 p.2.2.1 p.2.2.2.2 p.2.2.2.1.1 p.2.2.2.1.2)
      (encProd F.encDesc (encProd (encList encBits) (encProd encNat
        (encProd (encProd encBits encBits) encRingForkState))))
      encBool := by
  let encIn : CDSCheckIn F ↪ List Bool :=
    encProd F.encDesc (encProd (encList encBits) (encProd encNat
      (encProd (encProd encBits encBits) encRingForkState)))
  have hd : ComputableInPolyTime (fun p : CDSCheckIn F => p.1) encIn F.encDesc :=
    ComputableInPolyTime.fst _ _
  have hp2 := ComputableInPolyTime.snd F.encDesc
    (encProd (encList encBits) (encProd encNat (encProd (encProd encBits encBits)
      encRingForkState)))
  have hring : ComputableInPolyTime (fun p : CDSCheckIn F => p.2.1) encIn (encList encBits) :=
    (ComputableInPolyTime.fst _ _).comp hp2
  have hp22 := (ComputableInPolyTime.snd _ _).comp hp2
  have hw : ComputableInPolyTime (fun p : CDSCheckIn F => p.2.2.1) encIn encNat :=
    (ComputableInPolyTime.fst _ _).comp hp22
  have hp222 := (ComputableInPolyTime.snd _ _).comp hp22
  have hmsg : ComputableInPolyTime (fun p : CDSCheckIn F => p.2.2.2.1.1) encIn encBits :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hp222)
  have hsig : ComputableInPolyTime (fun p : CDSCheckIn F => p.2.2.2.1.2) encIn encBits :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hp222)
  have hst : ComputableInPolyTime (fun p : CDSCheckIn F => p.2.2.2.2) encIn encRingForkState :=
    (ComputableInPolyTime.snd _ _).comp hp222
  have hpre := computableInPolyTime_cdsVerifyPrecheck F hd hring hsig
  have hpre1 := (ComputableInPolyTime.fst _ _).comp hpre
  have hpre22 := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hpre)
  have hpt := computableInPolyTime_cdsVerifyHashInput F
  have htbl : ComputableInPolyTime (fun p : CDSCheckIn F => p.2.2.2.2.table)
      encIn (encList (encProd encBits encBits)) := by
    have _ := hst; fun_prop
  have hlog : ComputableInPolyTime (fun p : CDSCheckIn F => p.2.2.2.2.log)
      encIn (encList encBits) := by
    have _ := hst; fun_prop
  have hlk := ComputableInPolyTime.listLookup_with htbl hpt
  have hhWord : ComputableInPolyTime (fun p : CDSCheckIn F =>
      (p.2.2.2.2.table.lookup (encRingHashInput ⟨p.2.1, p.2.2.2.1.1,
        encList encBits (cdsVerifyPrecheck F p.1 p.2.1 p.2.2.2.1.2).2.1⟩)).getD [])
      encIn encBits := by
    have _ := hlk; fun_prop
  have hhWordLen :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.length_bits.comp hhWord)
  have hord := F.computableInPolyTime_order.comp hd
  have hsumEq := (computableInPolyTime_sumMod hord hpre22).beq
    (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.bitsToNat.comp hhWord) hord)
  have hnotLog : ComputableInPolyTime
      (fun p : CDSCheckIn F => !p.2.2.2.2.log.contains p.2.2.2.1.1) encIn encBool := by
    have _ := hlog; have _ := hmsg; fun_prop
  have hsome : ComputableInPolyTime (fun p : CDSCheckIn F =>
      (p.2.2.2.2.table.lookup (encRingHashInput ⟨p.2.1, p.2.2.2.1.1,
        encList encBits (cdsVerifyPrecheck F p.1 p.2.1 p.2.2.2.1.2).2.1⟩)).isSome)
      encIn encBool := by
    have _ := hlk; fun_prop
  have hAnd : ComputableInPolyTime (fun q : Bool × Bool => q.1 && q.2)
      (encProd encBool encBool) encBool := by fun_prop
  have h123 := hAnd.comp ((hAnd.comp (hpre1.prod hnotLog)).prod hsome)
  unfold cdsVerifyCheck
  exact hAnd.comp ((hAnd.comp (h123.prod (hhWordLen.beq hw))).prod hsumEq)

/-- Polynomial-time computability of `cdsForkIdx`. -/
theorem computableInPolyTime_cdsForkIdx :
    ComputableInPolyTime
      (fun p : CDSCheckIn F =>
        cdsForkIdx F p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd F.encDesc (encProd (encList encBits) (encProd encNat
        (encProd (encProd encBits encBits) encRingForkState))))
      (encOption encUnary) := by
  let encIn : CDSCheckIn F ↪ List Bool :=
    encProd F.encDesc (encProd (encList encBits) (encProd encNat
      (encProd (encProd encBits encBits) encRingForkState)))
  have hchk := computableInPolyTime_cdsVerifyCheck F
  have hp2 := ComputableInPolyTime.snd F.encDesc
    (encProd (encList encBits) (encProd encNat (encProd (encProd encBits encBits)
      encRingForkState)))
  have hring := (ComputableInPolyTime.fst _ _).comp hp2
  have hp222 := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hp2)
  have hmsg := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hp222)
  have hsig := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hp222)
  have hst := (ComputableInPolyTime.snd _ _).comp hp222
  have hro : ComputableInPolyTime (fun p : CDSCheckIn F => p.2.2.2.2.roKeys) encIn
      (encList encBits) := by
    have _ := hst; fun_prop
  have hrange : ComputableInPolyTime (fun p : CDSCheckIn F => List.range p.2.2.2.2.roKeys.length)
      encIn (encList encUnary) := ComputableInPolyTime.range.comp (by
    have _ := hro; fun_prop)
  have hp1 := ComputableInPolyTime.fst encIn encUnary
  have hrev : ComputableInPolyTime (fun p : CDSCheckIn F × ℕ => p.1.2.2.2.2.roKeys.reverse)
      (encProd encIn encUnary) (encList encBits) := by
    have _ := hro.comp hp1; fun_prop
  have hget := ComputableInPolyTime.listGetDWithInput hrev
    (ComputableInPolyTime.snd encIn encUnary) []
  have hpt : ComputableInPolyTime (fun p : CDSCheckIn F × ℕ =>
      encRingHashInput ⟨p.1.2.1, p.1.2.2.2.1.1,
        encList encBits (cdsVerifyPrecheck F p.1.1 p.1.2.1 p.1.2.2.2.1.2).2.1⟩)
      (encProd encIn encUnary) encBits := by
    have _ := computableInPolyTime_cdsVerifyPrecheck F
      ((ComputableInPolyTime.fst _ _).comp hp1)
      (hring.comp hp1) (hsig.comp hp1)
    have _ := hmsg.comp hp1
    fun_prop
  have htest := (by fun_prop : ComputableInPolyTime
    (fun q : List Bool × List Bool => q.1 == q.2) (encProd encBits encBits) encBool).comp
    (hget.prod hpt)
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun p : CDSCheckIn F => fun i : ℕ =>
      p.2.2.2.2.roKeys.reverse.getD i [] ==
        encRingHashInput ⟨p.2.1, p.2.2.2.1.1,
          encList encBits (cdsVerifyPrecheck F p.1 p.2.1 p.2.2.2.1.2).2.1⟩)
    hrange htest
  unfold cdsForkIdx
  exact ComputableInPolyTime.ite hchk hfind (ComputableInPolyTime.const none)

private lemma computableInPolyTime_cdsForkExtractIdx :
    ComputableInPolyTime
      (fun p : CDSForkPairIn F =>
        (List.range p.2.1.length).find? fun i =>
          !((decoderCDSRingSigWord.decode p.2.2.2.1.1.2).chals.getD i [] ==
            (decoderCDSRingSigWord.decode p.2.2.2.2.1.2).chals.getD i []))
      (encProd F.encDesc (encProd (encList encBits) (encProd encNat
        (encProd (encProd (encProd encBits encBits) encRingForkState)
          (encProd (encProd encBits encBits) encRingForkState)))))
      (encOption encUnary) := by
  let encIn : CDSForkPairIn F ↪ List Bool :=
    encProd F.encDesc (encProd (encList encBits) (encProd encNat
      (encProd (encProd (encProd encBits encBits) encRingForkState)
        (encProd (encProd encBits encBits) encRingForkState))))
  have hp2 := ComputableInPolyTime.snd F.encDesc
    (encProd (encList encBits) (encProd encNat
      (encProd (encProd (encProd encBits encBits) encRingForkState)
        (encProd (encProd encBits encBits) encRingForkState))))
  have hring := (ComputableInPolyTime.fst _ _).comp hp2
  have hp222 := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hp2)
  have hs1 := decoderCDSRingSigWord.computableInPolyTime.comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp hp222)))
  have hs2 := decoderCDSRingSigWord.computableInPolyTime.comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp hp222)))
  have hrange : ComputableInPolyTime (fun p : CDSForkPairIn F => List.range p.2.1.length)
      encIn (encList encUnary) := ComputableInPolyTime.range.comp (by
    have _ := hring; fun_prop)
  have hp1 := ComputableInPolyTime.fst encIn encUnary
  have hch1 := (by fun_prop : ComputableInPolyTime CDSRingSigWord.chals
    encCDSRingSigWord (encList encBits)).comp (hs1.comp hp1)
  have hch2 := (by fun_prop : ComputableInPolyTime CDSRingSigWord.chals
    encCDSRingSigWord (encList encBits)).comp (hs2.comp hp1)
  have hc1 := ComputableInPolyTime.listGetDWithInput hch1
    (ComputableInPolyTime.snd encIn encUnary) []
  have hc2 := ComputableInPolyTime.listGetDWithInput hch2
    (ComputableInPolyTime.snd encIn encUnary) []
  have htest := (by fun_prop : ComputableInPolyTime
    (fun q : List Bool × List Bool => !(q.1 == q.2)) (encProd encBits encBits) encBool).comp
    (hc1.prod hc2)
  exact ComputableInPolyTime.findWithInput
    (test := fun p : CDSForkPairIn F => fun i : ℕ =>
      !((decoderCDSRingSigWord.decode p.2.2.2.1.1.2).chals.getD i [] ==
        (decoderCDSRingSigWord.decode p.2.2.2.2.1.2).chals.getD i []))
    hrange htest

/-- Polynomial-time computability of `cdsForkExtract`. -/
theorem computableInPolyTime_cdsForkExtract :
    ComputableInPolyTime
      (fun p : CDSForkPairIn F =>
        cdsForkExtract F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd F.encDesc (encProd (encList encBits) (encProd encNat
        (encProd (encProd (encProd encBits encBits) encRingForkState)
          (encProd (encProd encBits encBits) encRingForkState)))))
      encBits := by
  let encIn : CDSForkPairIn F ↪ List Bool :=
    encProd F.encDesc (encProd (encList encBits) (encProd encNat
      (encProd (encProd (encProd encBits encBits) encRingForkState)
        (encProd (encProd encBits encBits) encRingForkState))))
  have hfind := computableInPolyTime_cdsForkExtractIdx F
  have hp1 := ComputableInPolyTime.fst encIn encUnary
  have hd' : ComputableInPolyTime (fun p : CDSForkPairIn F × ℕ => p.1.1)
      (encProd encIn encUnary) F.encDesc :=
    (ComputableInPolyTime.fst _ _).comp hp1
  have hp2 := (ComputableInPolyTime.snd _ _).comp hp1
  have hp222 := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hp2)
  have hs1' := decoderCDSRingSigWord.computableInPolyTime.comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp hp222)))
  have hs2' := decoderCDSRingSigWord.computableInPolyTime.comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp hp222)))
  have hi := ComputableInPolyTime.snd encIn encUnary
  have hch1 := (by fun_prop : ComputableInPolyTime CDSRingSigWord.chals
    encCDSRingSigWord (encList encBits)).comp hs1'
  have hres1 := (by fun_prop : ComputableInPolyTime CDSRingSigWord.resps
    encCDSRingSigWord (encList encBits)).comp hs1'
  have hch2 := (by fun_prop : ComputableInPolyTime CDSRingSigWord.chals
    encCDSRingSigWord (encList encBits)).comp hs2'
  have hres2 := (by fun_prop : ComputableInPolyTime CDSRingSigWord.resps
    encCDSRingSigWord (encList encBits)).comp hs2'
  have hc1 := ComputableInPolyTime.bitsToNat.comp
    (ComputableInPolyTime.listGetDWithInput hch1 hi [])
  have hz1 := ComputableInPolyTime.bitsToNat.comp
    (ComputableInPolyTime.listGetDWithInput hres1 hi [])
  have hc2 := ComputableInPolyTime.bitsToNat.comp
    (ComputableInPolyTime.listGetDWithInput hch2 hi [])
  have hz2 := ComputableInPolyTime.bitsToNat.comp
    (ComputableInPolyTime.listGetDWithInput hres2 hi [])
  have hext := (ComputableInPolyTime.of_eq (f := Nat.bits) (encIn := encNat) (encOut := encBits)
    (fun _ => rfl)).comp (computableInPolyTime_extractNat hd' hc1 hz1 hc2 hz2)
  unfold cdsForkExtract
  exact ComputableInPolyTime.optionElimWithInput hfind (ComputableInPolyTime.const []) hext

end CDSForkFns

section CDSStateInv

variable (F : PrimeOrderGroupFamily)

/-- Invariant linking `RingForkState` table entries, RO keys, and signing logs. -/
structure RingForkInv {width : ℕ} (ringW : List (List Bool))
    (answers : List (BitString width)) (defaultAns : BitString width)
    (st : RingForkState) : Prop where
  roNodup : st.roKeys.Nodup
  roLen : st.roKeys.length = st.count
  roMem : ∀ k ∈ st.roKeys, (st.table.lookup k).isSome
  tableSrc : ∀ k v, st.table.lookup k = some v →
    k ∈ st.roKeys ∨ ∃ msg pt, k = encRingHashInput ⟨ringW, msg, pt⟩ ∧ msg ∈ st.log
  roVal : ∀ (i : ℕ) (hi : i < st.roKeys.reverse.length) (msg pt : List Bool),
    st.roKeys.reverse[i] = encRingHashInput ⟨ringW, msg, pt⟩ →
    msg ∉ st.log →
    st.table.lookup st.roKeys.reverse[i] = some (List.ofFn (answers.getD i defaultAns))

/-- Proof that `ringForkInitState` satisfies `RingForkInv`. -/
theorem ringForkInv_init {width : ℕ} (ringW : List (List Bool))
    (answers : List (BitString width)) (defaultAns : BitString width) :
    RingForkInv ringW answers defaultAns ringForkInitState where
  roNodup := List.nodup_nil
  roLen := rfl
  roMem k hk := by simp [ringForkInitState] at hk
  tableSrc k v hv := by simp [ringForkInitState] at hv
  roVal i hi := by simp [ringForkInitState] at hi

private lemma ringForkInv_step_ro_miss {width : ℕ} {ringW : List (List Bool)}
    {answers : List (BitString width)} {defaultAns : BitString width} {st : RingForkState}
    (hinv : RingForkInv ringW answers defaultAns st) {key : List Bool}
    (hlk : st.table.lookup key = none) :
    let ans := List.ofFn (answers.getD st.count defaultAns)
    let st' := { st with
      table := (key, ans) :: st.table
      roKeys := key :: st.roKeys
      count := st.count + 1 }
    RingForkInv ringW answers defaultAns st' := by
  intro ans st'
  have hnotMem : key ∉ st.roKeys := fun h => by
    have hs := hinv.roMem key h; simp [hlk] at hs
  refine ⟨List.nodup_cons.mpr ⟨hnotMem, hinv.roNodup⟩, by simp [st', hinv.roLen], ?_, ?_, ?_⟩
  · intro k hk
    simp only [st', List.mem_cons] at hk
    rcases hk with rfl | hk
    · simp [st', List.lookup]
    · simp only [st', List.lookup]; split <;> [simp; exact hinv.roMem k hk]
  · intro k v hv
    simp only [st', List.lookup] at hv
    split at hv
    · next hkq => exact Or.inl (by simp [st', beq_iff_eq.mp hkq])
    · rcases hinv.tableSrc k v hv with h | ⟨m, pt, rfl, hm⟩
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr ⟨m, pt, rfl, hm⟩
  · intro i hi msg pt hrev hnotLog
    have hi' : i < st.roKeys.reverse.length + 1 := by simpa [st'] using hi
    have hget : st'.roKeys.reverse[i] =
        (st.roKeys.reverse ++ [key])[i]'(by simpa [st'] using hi) := by
      simp [st', List.reverse_cons]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hilt | rfl
    · have hrev' : st.roKeys.reverse[i] = encRingHashInput ⟨ringW, msg, pt⟩ := by
        rw [List.getElem_append_left hilt] at hget; exact hget.symm.trans hrev
      have hne : st.roKeys.reverse[i] ≠ key := fun h => hnotMem (List.mem_reverse.mp (h ▸ by simp))
      have hEq : st'.roKeys.reverse[i] = st.roKeys.reverse[i] := by
        rw [hget, List.getElem_append_left hilt]
      rw [hEq]; simp only [st', List.lookup, beq_false_of_ne hne]
      exact hinv.roVal i hilt msg pt hrev' hnotLog
    · have hEq : st'.roKeys.reverse[st.roKeys.reverse.length] = key := by
        rw [hget, List.getElem_append_right le_rfl]; simp
      have hlen : st.roKeys.reverse.length = st.count := by simp [hinv.roLen]
      rw [hEq]; simp only [st', List.lookup, beq_self_eq_true, hlen]; rfl

private lemma ringForkInv_step_sign_updates {width : ℕ} {ringW : List (List Bool)}
    {answers : List (BitString width)} {defaultAns : BitString width} {st : RingForkState}
    (hinv : RingForkInv ringW answers defaultAns st) (qMsg : List Bool)
    (updates : List (List Bool × List Bool))
    (hupd : ∀ p ∈ updates, ∃ pt, p.1 = encRingHashInput ⟨ringW, qMsg, pt⟩) :
    RingForkInv ringW answers defaultAns
      { st with
        table := updates ++ st.table
        log := qMsg :: st.log
        used := st.used + 1 } := by
  have hlog : ∀ (l : List (List Bool × List Bool)),
      (∀ p ∈ l, ∃ pt, p.1 = encRingHashInput ⟨ringW, qMsg, pt⟩) →
      RingForkInv ringW answers defaultAns
        { st with table := l ++ st.table, log := qMsg :: st.log, used := st.used + 1 } := by
    intro l hl
    induction l with
    | nil =>
      refine ⟨hinv.roNodup, hinv.roLen, hinv.roMem, ?_, ?_⟩
      · intro k v hv
        rcases hinv.tableSrc k v hv with h | ⟨m, pt, rfl, hm⟩
        · exact Or.inl h
        · exact Or.inr ⟨m, pt, rfl, List.mem_cons_of_mem _ hm⟩
      · intro i hi msg pt hrev hnotLog
        exact hinv.roVal i hi msg pt hrev fun h => hnotLog (List.mem_cons_of_mem _ h)
    | cons hd tl ih =>
      have ih' := ih fun p hp => hl p (List.mem_cons_of_mem _ hp)
      obtain ⟨pt0, hpt0⟩ := hl hd List.mem_cons_self
      refine ⟨ih'.roNodup, ih'.roLen, ?_, ?_, ?_⟩
      · intro k hk; simp only [List.cons_append, List.lookup]
        split <;> [simp; exact ih'.roMem k hk]
      · intro k v hv; simp only [List.cons_append, List.lookup] at hv
        split at hv
        · next hkq => exact Or.inr ⟨qMsg, pt0, by rw [beq_iff_eq.mp hkq, hpt0], List.mem_cons_self⟩
        · exact ih'.tableSrc k v hv
      · intro i hi msg pt hrev hnotLog
        have hne : st.roKeys.reverse[i] ≠ hd.1 := fun heq => by
          have hm : msg = qMsg := congrArg RingHashInput.msg
            (encRingHashInput.injective (hrev.symm.trans (heq.trans hpt0)))
          exact hnotLog (by simp [hm])
        dsimp only
        rw [List.cons_append, List.lookup, beq_false_of_ne hne]
        exact ih'.roVal i hi msg pt hrev hnotLog
  exact hlog updates hupd

/-- Preservation of `RingForkInv` across `ringForkOracleStep` runs. -/
theorem runWithAnswers_ringForkOracleStep_inv {α : Type} {width k : ℕ} (isAOS : Bool)
    (d : F.Desc) (ringW : List (List Bool)) (items : List RingSimRaw)
    (answers : List (BitString width)) (defaultAns : BitString width)
    {prog : OracleComp ROMSignature.RawWordSpec α} (hk : prog.IsQueryBounded k)
    (st : RingForkState) (hinv : RingForkInv ringW answers defaultAns st) :
    match OracleComp.runWithAnswers defaultAns
      ((OracleComp.interpret (ringForkOracleStep F d ringW width isAOS items) prog).run st)
      (answers.drop st.count) with
    | ((_, st'), _) => RingForkInv ringW answers defaultAns st' := by
  induction hk generalizing st with
  | pure a _ => simpa using hinv
  | liftBind op cont _ _ ih =>
    rcases op with ⟨b, word⟩
    cases b with
    | false =>
      have hstep := ringForkStepPure_op_false_eq F d ringW width isAOS items [] word st
      simp only [interp_norm, hstep, OracleComp.runWithAnswers_bind, OracleComp.runWithAnswers_pure,
        List.length_nil, List.drop_zero]
      dsimp only [ringForkStepPure]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hcond : ((encRingSignQuery (decoderRingSignQuery.decode word) == word) &&
          ((decoderRingSignQuery.decode word).signer < ringW.length)) = true
      · simp only [hcond, ↓reduceIte]
        cases isAOS with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, cdsSimBuild]
          exact ih _ _ (ringForkInv_step_sign_updates hinv _ _ fun p hp => by
            rcases List.mem_singleton.mp hp with rfl; exact ⟨_, rfl⟩)
        | true =>
          simp only [↓reduceIte]
          exact ih _ _ (ringForkInv_step_sign_updates hinv _ _ fun p hp => by
            dsimp only [aosSimBuild] at hp
            rcases List.mem_map.mp hp with ⟨⟨_, _⟩, -, rfl⟩; exact ⟨_, rfl⟩)
      · have hcondF : ((encRingSignQuery (decoderRingSignQuery.decode word) == word) &&
            ((decoderRingSignQuery.decode word).signer < ringW.length)) = false :=
          Bool.eq_false_iff.mpr hcond
        simp only [hcondF, Bool.false_eq_true, ↓reduceIte]
        exact ih _ _ hinv
    | true =>
      cases hlk : st.table.lookup word with
      | some ans =>
        have hstep1 : ((ringForkOracleStep F d ringW width isAOS items (true, word)).run st) =
            pure (ans, st) := by simp [ringForkOracleStep, StateT.run, hlk]
        simpa only [interp_norm, hstep1, OracleComp.runWithAnswers_bind,
          OracleComp.runWithAnswers_pure, List.length_nil, List.drop_zero] using ih ans st hinv
      | none =>
        have hstep1 : ((ringForkOracleStep F d ringW width isAOS items (true, word)).run st) =
            OracleComp.query word >>= fun w => pure (List.ofFn w,
              { st with
                table := (word, List.ofFn w) :: st.table
                roKeys := word :: st.roKeys
                count := st.count + 1 }) := by
          simp only [ringForkOracleStep, StateT.run, ↓reduceIte, hlk]
        have hhd :
            (answers.drop st.count).headD defaultAns = answers.getD st.count defaultAns := by
          cases h : answers[st.count]? with
          | none =>
            simp [List.headD, List.getD, h, List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp h)]
          | some x =>
            obtain ⟨hlt, hx⟩ := List.getElem?_eq_some_iff.mp h
            rw [List.drop_eq_getElem_cons hlt, hx]; simp [List.headD, List.getD, h]
        have hdrop1 : (answers.drop st.count).tail = answers.drop (st.count + 1) := by
          rw [List.tail_drop, Nat.add_comm]
        have hstepInv := ringForkInv_step_ro_miss hinv hlk
        rw [← hhd] at hstepInv
        simpa only [interp_norm, hstep1, bind_assoc, pure_bind,
          OracleComp.runWithAnswers_query_bind, hdrop1, List.length_cons] using ih _ _ hstepInv

end CDSStateInv

section CDSExtract

variable (F : PrimeOrderGroupFamily)

private lemma cdsVerifyCheck_roKey_eq {d : F.Desc} {ringW : List (List Bool)} {width : ℕ}
    {answers : List (BitString width)} {defaultAns : BitString width} {st : RingForkState}
    (hinv : RingForkInv ringW answers defaultAns st) {msg sigWord : List Bool}
    (hchk : cdsVerifyCheck F d ringW width st msg sigWord = true) :
    let commits := (cdsVerifyPrecheck F d ringW sigWord).2.1
    let point := encRingHashInput ⟨ringW, msg, encList encBits commits⟩
    ∃ (j : ℕ) (hj : j < st.roKeys.reverse.length),
      (List.range st.roKeys.length).find? (fun i => st.roKeys.reverse.getD i [] == point) =
        some j ∧
      st.roKeys.reverse[j]'hj = point ∧
      st.table.lookup point = some (List.ofFn (answers.getD j defaultAns)) := by
  intro commits point
  dsimp only [cdsVerifyCheck] at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
  rcases hchk with ⟨⟨⟨⟨_, hnotLog⟩, hsome⟩, _⟩, _⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
  have hmem : point ∈ st.roKeys := by
    rcases hinv.tableSrc point v hv with h | ⟨m', _, heq, hm'⟩
    · exact h
    · exfalso
      have hmsg : msg = m' := congrArg RingHashInput.msg (encRingHashInput.injective heq)
      rw [← hmsg] at hm'
      exact absurd hm' (by simpa using hnotLog)
  have hmemRev : point ∈ st.roKeys.reverse := List.mem_reverse.mpr hmem
  have hex : ∃ i ∈ List.range st.roKeys.length,
      (st.roKeys.reverse.getD i [] == point) = true := by
    obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hmemRev
    refine ⟨j, List.mem_range.mpr (by simpa using hj), ?_⟩
    simp [List.getD, List.getElem?_eq_getElem hj, hjEq]
  obtain ⟨k, hkmem, hkeq⟩ := hex
  obtain ⟨j, hfind⟩ := Option.isSome_iff_exists.mp
    ((List.find?_isSome (p := fun i => st.roKeys.reverse.getD i [] == point)).mpr
      ⟨k, hkmem, hkeq⟩)
  have hspec := List.find?_eq_some_iff_append.mp hfind
  have hjRange : j ∈ List.range st.roKeys.length := List.mem_of_find?_eq_some hfind
  have hjLt : j < st.roKeys.reverse.length := by simpa using List.mem_range.mp hjRange
  have hjEq : st.roKeys.reverse[j] = point := by
    have hbeq := hspec.1
    simp only [List.getD, List.getElem?_eq_getElem hjLt, Option.getD_some] at hbeq
    exact beq_iff_eq.mp hbeq
  refine ⟨j, hjLt, hfind, hjEq, ?_⟩
  rw [← hjEq]
  exact hinv.roVal j hjLt msg (encList encBits commits) hjEq (by simpa using hnotLog)

/-- Existence of a matching CDS fork coordinate when verification succeeds. -/
theorem cdsForkIdx_eq_some {d : F.Desc} {ringW : List (List Bool)} {width : ℕ}
    {answers : List (BitString width)} {defaultAns : BitString width}
    {msg sig : List Bool} {st : RingForkState}
    (hinv : RingForkInv ringW answers defaultAns st)
    (hchk : cdsVerifyCheck F d ringW width st msg sig = true) :
    ∃ (j : ℕ) (hj : j < st.roKeys.reverse.length),
      cdsForkIdx F d ringW width ((msg, sig), st) = some j ∧
      st.roKeys.reverse[j]'hj = encRingHashInput ⟨ringW, msg,
        encList encBits (let (_, coms, _) := cdsVerifyPrecheck F d ringW sig; coms)⟩ ∧
      st.table.lookup (encRingHashInput ⟨ringW, msg,
        encList encBits (let (_, coms, _) := cdsVerifyPrecheck F d ringW sig; coms)⟩) =
        some (List.ofFn (answers.getD j defaultAns)) := by
  obtain ⟨j, hj, hfind, hrev, hlk⟩ := cdsVerifyCheck_roKey_eq F hinv hchk
  refine ⟨j, hj, ?_, hrev, hlk⟩
  simp only [cdsForkIdx, hchk, ↓reduceIte, hfind]

private lemma cdsFork_decode_verify {d : F.Desc} {m width : ℕ} [NeZero m]
    (ring : Fin m → F.Carrier d) {msg sig : List Bool} {st : RingForkState}
    {h : BitString width}
    (hchk : cdsVerifyCheck F d (List.ofFn fun i => F.encode d (ring i)) width st msg sig = true)
    (hlk : st.table.lookup (encRingHashInput ⟨List.ofFn fun i => F.encode d (ring i),
      msg, encList encBits (cdsVerifyPrecheck F d (List.ofFn fun i => F.encode d (ring i))
        sig).2.1⟩) = some (List.ofFn h)) :
    ∃ com : Fin m → F.Carrier d, ∃ ch z : Fin m → ZMod (F.order d),
      decoderCDSRingSigWord.decode sig =
        ⟨List.ofFn fun i => F.encode d (com i),
         List.ofFn fun i => F.encScalar d (ch i),
         List.ofFn fun i => F.encScalar d (z i)⟩ ∧
      (∀ i, z i • F.generator d = com i + ch i • ring i) ∧
      sumMod (F.order d) (List.ofFn fun i => F.encScalar d (ch i)) =
        ofBits (List.ofFn h) % F.order d := by
  have hpreBool : (cdsVerifyPrecheck F d (List.ofFn fun i => F.encode d (ring i))
      sig).1 = true := by
    dsimp only [cdsVerifyCheck] at hchk
    simp only [Bool.and_eq_true] at hchk
    exact hchk.1.1.1.1
  obtain ⟨com, ch, z, hsig, hrel⟩ := (cdsVerifyPrecheck_eq_true_iff F ring _).mp hpreBool
  have hdec : decoderCDSRingSigWord.decode sig =
      ⟨List.ofFn fun i => F.encode d (com i),
       List.ofFn fun i => F.encScalar d (ch i),
       List.ofFn fun i => F.encScalar d (z i)⟩ := by
    rw [hsig, decoderCDSRingSigWord.decode_enc]
  have hs : sumMod (F.order d) (cdsVerifyPrecheck F d (List.ofFn fun i => F.encode d (ring i))
      sig).2.2 = ofBits (List.ofFn h) % F.order d := by
    have h' := hchk
    simp only [cdsVerifyCheck, hlk, Option.getD_some, beq_iff_eq, Bool.and_eq_true] at h'
    exact h'.2
  refine ⟨com, ch, z, hdec, hrel, ?_⟩
  simpa [cdsVerifyPrecheck, hdec] using hs

/-- Lookup characterization for the CDS fork coordinate. -/
theorem cdsForkCoord_find {d : F.Desc} {m width : ℕ} [NeZero m]
    (hwOrd : 2 ^ width ≤ F.order d) (ring : Fin m → F.Carrier d)
    {msg1 sig1 : List Bool} {st1 : RingForkState} {msg2 sig2 : List Bool} {st2 : RingForkState}
    {h1 h2 : BitString width} (hne : h1 ≠ h2)
    (hchk1 : cdsVerifyCheck F d (List.ofFn fun i => F.encode d (ring i)) width st1 msg1 sig1 = true)
    (hchk2 : cdsVerifyCheck F d (List.ofFn fun i => F.encode d (ring i)) width st2 msg2 sig2 = true)
    (hlk1 :
      let (_, coms1, _) := cdsVerifyPrecheck F d (List.ofFn fun i => F.encode d (ring i)) sig1
      st1.table.lookup (encRingHashInput ⟨List.ofFn fun i => F.encode d (ring i),
        msg1, encList encBits coms1⟩) = some (List.ofFn h1))
    (hlk2 :
      let (_, coms2, _) := cdsVerifyPrecheck F d (List.ofFn fun i => F.encode d (ring i)) sig2
      st2.table.lookup (encRingHashInput ⟨List.ofFn fun i => F.encode d (ring i),
        msg2, encList encBits coms2⟩) = some (List.ofFn h2)) :
    ∃ idx, (List.range (List.ofFn fun i => F.encode d (ring i)).length).find? (fun i =>
      !((decoderCDSRingSigWord.decode sig1).chals.getD i [] ==
        (decoderCDSRingSigWord.decode sig2).chals.getD i [])) = some idx ∧ idx < m := by
  obtain ⟨_, ch1, _, hdec1, _, hsum1⟩ := cdsFork_decode_verify F ring hchk1 hlk1
  obtain ⟨_, ch2, _, hdec2, _, hsum2⟩ := cdsFork_decode_verify F ring hchk2 hlk2
  have hlt1 : ofBits (List.ofFn h1) < F.order d :=
    lt_of_lt_of_le (by simpa [List.length_ofFn] using ofBits_lt_two_pow (List.ofFn h1)) hwOrd
  have hlt2 : ofBits (List.ofFn h2) < F.order d :=
    lt_of_lt_of_le (by simpa [List.length_ofFn] using ofBits_lt_two_pow (List.ofFn h2)) hwOrd
  have hneOfBits : ofBits (List.ofFn h1) ≠ ofBits (List.ofFn h2) := fun heq => hne (by
    have := congrArg (toBitString width) heq; simpa [toBitString_ofBits] using this)
  have hneSum : ch1 ≠ ch2 := fun heq => hneOfBits (by
    have h1eq := hsum1
    rw [heq, hsum2, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1eq
    exact h1eq.symm)
  have hexIdx : ∃ i : Fin m, F.encScalar d (ch1 i) ≠ F.encScalar d (ch2 i) := by
    by_contra hall
    exact hneSum (funext fun i => (F.encScalar d).injective
      (not_not.mp fun hc => hall ⟨i, hc⟩))
  obtain ⟨i, hneCh⟩ := hexIdx
  have hfindSome : ∃ idx, (List.range (List.ofFn fun i => F.encode d (ring i)).length).find?
      (fun k => !((decoderCDSRingSigWord.decode sig1).chals.getD k [] ==
        (decoderCDSRingSigWord.decode sig2).chals.getD k [])) = some idx := by
    refine Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨i.val, ?_, ?_⟩)
    · simp [i.isLt]
    · simp [hdec1, hdec2, List.getD, i.isLt, hneCh]
  obtain ⟨idx, hfind⟩ := hfindSome
  have hidxLt : idx < m := by
    simpa using List.mem_range.mp (List.mem_of_find?_eq_some hfind)
  exact ⟨idx, hfind, hidxLt⟩

/-- Correctness of CDS discrete-log witness extraction from two transcripts. -/
theorem cdsForkCoord_and_extract {d : F.Desc} {m width : ℕ} [NeZero m]
    (hwOrd : 2 ^ width ≤ F.order d)
    (ring : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i : Fin m, ring i = sks i • F.generator d)
    {msg1 sig1 : List Bool} {st1 : RingForkState} {msg2 sig2 : List Bool} {st2 : RingForkState}
    {h1 h2 : BitString width} (hne : h1 ≠ h2)
    (hchk1 : cdsVerifyCheck F d (List.ofFn fun i => F.encode d (ring i)) width st1 msg1 sig1 = true)
    (hchk2 : cdsVerifyCheck F d (List.ofFn fun i => F.encode d (ring i)) width st2 msg2 sig2 = true)
    (hlk1 :
      let (_, coms1, _) := cdsVerifyPrecheck F d (List.ofFn fun i => F.encode d (ring i)) sig1
      st1.table.lookup (encRingHashInput ⟨List.ofFn fun i => F.encode d (ring i),
        msg1, encList encBits coms1⟩) = some (List.ofFn h1))
    (hlk2 :
      let (_, coms2, _) := cdsVerifyPrecheck F d (List.ofFn fun i => F.encode d (ring i)) sig2
      st2.table.lookup (encRingHashInput ⟨List.ofFn fun i => F.encode d (ring i),
        msg2, encList encBits coms2⟩) = some (List.ofFn h2))
    (hcomEq :
      (let (_, coms1, _) := cdsVerifyPrecheck F d (List.ofFn fun i => F.encode d (ring i)) sig1
      coms1) =
      (let (_, coms2, _) := cdsVerifyPrecheck F d (List.ofFn fun i => F.encode d (ring i)) sig2
      coms2)) :
    let ringW := List.ofFn fun i => F.encode d (ring i)
    (cdsForkCoord ringW m ((msg1, sig1), st1) ((msg2, sig2), st2)).isSome = true ∧
      ∀ jStar : Fin m, cdsForkCoord ringW m ((msg1, sig1), st1) ((msg2, sig2), st2) = some jStar →
        cdsForkExtract F d ringW width ((msg1, sig1), st1) ((msg2, sig2), st2) =
          F.encScalar d (sks jStar) := by
  intro ringW
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  obtain ⟨com1, ch1, z1, hdec1, hrel1, _⟩ := cdsFork_decode_verify F ring hchk1 hlk1
  obtain ⟨com2, ch2, z2, hdec2, hrel2, _⟩ := cdsFork_decode_verify F ring hchk2 hlk2
  obtain ⟨idx, hfind, hidxLt⟩ := cdsForkCoord_find F hwOrd ring hne hchk1 hchk2 hlk1 hlk2
  refine ⟨by dsimp only [cdsForkCoord]; rw [hfind]; simp [hidxLt], fun jStar hjStar => ?_⟩
  have hjIdx : idx = jStar.val := by
    dsimp only [cdsForkCoord] at hjStar
    rw [hfind] at hjStar
    simp only [hidxLt, ↓reduceDIte, Option.some.injEq] at hjStar
    exact congrArg Fin.val hjStar
  have hneChalW : !((decoderCDSRingSigWord.decode sig1).chals.getD idx [] ==
      (decoderCDSRingSigWord.decode sig2).chals.getD idx []) = true :=
    (List.find?_eq_some_iff_append.mp hfind).1
  have hchNe : ch1 jStar ≠ ch2 jStar := fun heq => by
    simp [hdec1, hdec2, List.getD, hjIdx, heq] at hneChalW
  have hcomW : (List.ofFn fun i => F.encode d (com1 i)) =
      (List.ofFn fun i => F.encode d (com2 i)) := by
    simpa [cdsVerifyPrecheck, hdec1, hdec2] using hcomEq
  have hcomEqJ : com1 jStar = com2 jStar :=
    F.encode_injective d (by simpa using congrArg (·[jStar.val]?) hcomW)
  have hsmulEq : (z1 jStar - ch1 jStar * sks jStar) • F.generator d =
      (z2 jStar - ch2 jStar * sks jStar) • F.generator d := by
    have h1' := hrel1 jStar
    have h2' := hrel2 jStar
    rw [hkeys jStar, smul_smul] at h1' h2'
    rw [sub_smul, sub_smul, h1', h2', hcomEqJ, mul_comm (ch1 jStar), mul_comm (ch2 jStar)]
    abel
  have hskEq : sks jStar = (ch1 jStar - ch2 jStar)⁻¹ * (z1 jStar - z2 jStar) := by
    have hdiff := F.smul_generator_injective d hsmulEq
    have hmul : (ch1 jStar - ch2 jStar) * sks jStar = z1 jStar - z2 jStar := by
      rw [sub_eq_sub_iff_add_eq_add] at hdiff
      linear_combination -hdiff
    rw [← hmul, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hchNe), one_mul]
  have hExtVal : extractNat (F.order d) (ch1 jStar).val (z1 jStar).val
      (ch2 jStar).val (z2 jStar).val = (sks jStar).val := by
    have hcast : ((extractNat (F.order d) (ch1 jStar).val (z1 jStar).val
        (ch2 jStar).val (z2 jStar).val : ℕ) : ZMod (F.order d)) = sks jStar := by
      rw [extractNat_zmod_val hchNe, ← hskEq]
    have hltExt : extractNat (F.order d) (ch1 jStar).val (z1 jStar).val
        (ch2 jStar).val (z2 jStar).val < F.order d := by
      unfold extractNat; exact Nat.mod_lt _ (F.prime_order d).pos
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hltExt] using congrArg ZMod.val hcast
  have hgetFn : ∀ (f : Fin m → ZMod (F.order d)),
      (List.ofFn fun i => F.encScalar d (f i)).getD idx [] = F.encScalar d (f jStar) := fun f => by
    simp [List.getD, hjIdx]
  dsimp only [cdsForkExtract]
  rw [hfind]
  simp only [Option.elim_some, hdec1, hdec2, hgetFn]
  simp only [PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply,
    ofBits_bits, hExtVal]

end CDSExtract


section SharedHelpers

/-- Commutation between `List.lookup` and mapping the second projection. -/
theorem list_lookup_map_snd {α β γ : Type} [BEq α] (f : β → γ) (k : α) (l : List (α × β)) :
    (l.map fun p => (p.1, f p.2)).lookup k = (l.lookup k).map f := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.lookup]
    split
    · rfl
    · exact ih


/-- Statistical distance preservation when mapping states across `ProbOracleComp.runWith`. -/
theorem closeTo_runWith_map_state {σ₁ σ₂ α : Type}
    (step₁ : Bool × List Bool → σ₁ → PMF (List Bool × σ₁))
    (step₂ : Bool × List Bool → σ₂ → PMF (List Bool × σ₂))
    (f : σ₁ → σ₂) (ε : ℝ≥0)
    (hstep : ∀ q s, CloseTo ((step₁ q s).map fun (r, s') => (r, f s')) (step₂ q (f s)) ε)
    {Q : ℕ} (prog : FunctionOracleComp Bool α)
    (hQ : ProbOracleComp.IsQueryBounded prog Q) (s : σ₁) :
    CloseTo
      ((ProbOracleComp.runWith step₁ prog s).map fun (a, s') => (a, f s'))
      (ProbOracleComp.runWith step₂ prog (f s))
      ((Q : ℝ≥0) * ε) := by
  induction hQ generalizing s with
  | pure a n =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
    exact fun _ => le_add_of_nonneg_right bot_le
  | liftBind q cont m hcont ih =>
    cases q with
    | inl c =>
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind, PMF.map_bind]
      have hcoin : ((ProbOracleComp.runWith step₁ (OracleComp.query (Sum.inl c)) s).map
            fun (r, s') => (r, f s')) =
          ProbOracleComp.runWith step₂ (OracleComp.query (Sum.inl c)) (f s) := by
        simp [ProbOracleComp.runWith_eq_run_interpret, sumHandler, PMF.map_bind, PMF.pure_map]
      rw [← hcoin, PMF.bind_map]
      simpa only [Sum.elim_inl, add_zero] using CloseTo.bind_right _ fun p _ => ih p.1 p.2
    | inr req =>
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind, PMF.map_bind]
      have hq1 : ProbOracleComp.runWith step₁ (OracleComp.query (Sum.inr req)) s = step₁ req s := by
        simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_query, sumHandler,
          StateT.run]
      have hq2 : ProbOracleComp.runWith step₂ (OracleComp.query (Sum.inr req)) (f s) =
          step₂ req (f s) := by
        simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_query, sumHandler,
          StateT.run]
      rw [hq1, hq2]
      have h1 : CloseTo
          ((step₁ req s).bind fun p =>
            (ProbOracleComp.runWith step₁ (cont p.1) p.2).map fun (a, s') => (a, f s'))
          ((step₁ req s).bind fun p =>
            ProbOracleComp.runWith step₂ (cont p.1) (f p.2))
          ((m : ℝ≥0) * ε) :=
        CloseTo.bind_right _ fun p _ => ih p.1 p.2
      have h2 : CloseTo
          ((step₁ req s).bind fun p =>
            ProbOracleComp.runWith step₂ (cont p.1) (f p.2))
          ((step₂ req (f s)).bind fun p =>
            ProbOracleComp.runWith step₂ (cont p.1) p.2)
          ε := by
        have hm' : ((step₁ req s).bind fun p =>
              ProbOracleComp.runWith step₂ (cont p.1) (f p.2)) =
            ((step₁ req s).map fun (r, s') => (r, f s')).bind
              (fun p => ProbOracleComp.runWith step₂ (cont p.1) p.2) := by
          rw [PMF.bind_map]; rfl
        rw [hm']
        exact CloseTo.bind_left (hstep req s) _
      simpa [Sum.elim_inr, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm] using
        h1.trans h2


end SharedHelpers

end CDSForking

end Cslib.Crypto.Protocols.AOSRingSig
