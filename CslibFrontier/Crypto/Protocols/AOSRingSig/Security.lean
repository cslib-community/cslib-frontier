/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AOSRingSig.Anonymity
public import CslibFrontier.Crypto.Protocols.AOSRingSig.Forking
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Iteration.Add
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Presample
import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
import CslibFrontier.Languages.Probabilistic.RandomOracle.Represented
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT

/-!
# Word-Level ROM Security of CDS-Style and Homogeneous Schnorr AOS Ring Signatures

This module proves end-to-end asymptotic random-oracle security for the strict-PPT / oracle-PPT
word implementations of CDS-style (`cdsRingSign`, `cdsRingVerify`) and homogeneous Schnorr AOS
(`aosRingSign`, `aosRingVerify`) ring signatures in `AOSRingSig.Scheme`:

1. **Fixed-ring word-ROM EUF-CMA (`RingEUFCMA`):** adaptive chosen-message, chosen-signer
   existential unforgeability over an honestly generated `ringKeyGen` ring against any uniform
   `IsOraclePPT` forger receiving `(d, ringW)` and making adaptive `RingSignQuery` signing calls
   and random-oracle queries. Assuming an `IsPPT F.encDesc (fun n _ => setup n)` setup sampler
   satisfying `PrimeOrderGroupFamily.DiscreteLog`, unary polynomial-time `w` and `ringSize`
   schedules with `0 < ringSize n`, `n ≤ w n`, and `2 ^ (w n) ≤ F.order d` for all `d` in
   `(setup n).eval.support`, both schemes are `RingEUFCMA` secure (`DiscreteLog.cdsRingEufCma`
   and `DiscreteLog.aosRingEufCma`).
2. **Fixed-ring word-ROM Signer Anonymity (`RingAnonymous`):** re-exported from
   `AOSRingSig.Anonymity` (`cdsRingAnonymous` and `aosRingAnonymous`).

## Scope

Like `AOSRingSig.Anonymity`, both `ringEufCmaGame` and `ringAnonGame` model **fixed-ring**
security over one honestly sampled homogeneous Schnorr ring `ringW` (`ringKeyGen`):
`ringEufCmaGame` exposes no `Corrupt` oracle, and neither game covers chosen subrings,
adversarially chosen public keys, or heterogeneous RSA/discrete-log rings (unlike
Abe–Ohkubo–Suzuki, ASIACRYPT 2002, and Bender–Katz–Morselli 2006). Note also that the AOS
cyclic-chain paper is not in `references.bib`, and no section, theorem, or page numbers are
claimed against `[CramerDamgardSchoenmakers1994]` or Abe–Ohkubo–Suzuki.

## Main definitions

* `Cslib.Crypto.Protocols.AOSRingSig.ringEufCmaGame`,
  `Cslib.Crypto.Protocols.AOSRingSig.RingEUFCMA`: word-level ROM existential unforgeability game
  and asymptotic security predicate.
* `Cslib.Crypto.Protocols.AOSRingSig.ringAnonGame`,
  `Cslib.Crypto.Protocols.AOSRingSig.RingAnonymous`: word-level full-key-exposure ROM signer
  anonymity game and asymptotic indistinguishability predicate.
* `Cslib.Crypto.Protocols.AOSRingSig.cdsForkingAdversary`,
  `Cslib.Crypto.Protocols.AOSRingSig.aosForkingAdversary`: explicit strict-PPT discrete-logarithm
  forking reductions.

## Main results

* `Cslib.Crypto.Protocols.AOSRingSig.DiscreteLog.cdsRingEufCma`: CDS-style ring signature ROM
  EUF-CMA under `PrimeOrderGroupFamily.DiscreteLog`.
* `Cslib.Crypto.Protocols.AOSRingSig.DiscreteLog.aosRingEufCma`: homogeneous Schnorr AOS ring
  signature ROM EUF-CMA under `PrimeOrderGroupFamily.DiscreteLog`.
* `Cslib.Crypto.Protocols.AOSRingSig.cdsRingAnonymous`: CDS-style word-ROM signer anonymity.
* `Cslib.Crypto.Protocols.AOSRingSig.aosRingAnonymous`: homogeneous Schnorr AOS word-ROM signer
  anonymity.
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

private abbrev CDSCheckIn (F : PrimeOrderGroupFamily) :=
  F.Desc × List (List Bool) × ℕ × (List Bool × List Bool) × RingForkState

private abbrev CDSForkPairIn (F : PrimeOrderGroupFamily) :=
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

private lemma computableInPolyTime_cdsForkIdx :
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

private lemma computableInPolyTime_cdsForkExtract :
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

private structure RingForkInv {width : ℕ} (ringW : List (List Bool))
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

private lemma ringForkInv_init {width : ℕ} (ringW : List (List Bool))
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

private lemma runWithAnswers_ringForkOracleStep_inv {α : Type} {width k : ℕ} (isAOS : Bool)
    (d : F.Desc) (ringW : List (List Bool)) (items : List RingSimRaw)
    (answers : List (BitString width)) (defaultAns : BitString width)
    {prog : OracleComp ROMSignature.RawWordSpec α} (hk : prog.IsQueryBounded k)
    (st : RingForkState) (hinv : RingForkInv ringW answers defaultAns st) :
    RingForkInv ringW answers defaultAns
      (OracleComp.runWithAnswers defaultAns
        ((OracleComp.interpret (ringForkOracleStep F d ringW width isAOS items) prog).run st)
        (answers.drop st.count)).1.2 := by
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

private lemma cdsForkIdx_eq_some {d : F.Desc} {ringW : List (List Bool)} {width : ℕ}
    {answers : List (BitString width)} {defaultAns : BitString width}
    {out : (List Bool × List Bool) × RingForkState}
    (hinv : RingForkInv ringW answers defaultAns out.2)
    (hchk : cdsVerifyCheck F d ringW width out.2 out.1.1 out.1.2 = true) :
    ∃ (j : ℕ) (hj : j < out.2.roKeys.reverse.length),
      cdsForkIdx F d ringW width out = some j ∧
      out.2.roKeys.reverse[j]'hj = encRingHashInput ⟨ringW, out.1.1,
        encList encBits (cdsVerifyPrecheck F d ringW out.1.2).2.1⟩ ∧
      out.2.table.lookup (encRingHashInput ⟨ringW, out.1.1,
        encList encBits (cdsVerifyPrecheck F d ringW out.1.2).2.1⟩) =
        some (List.ofFn (answers.getD j defaultAns)) := by
  obtain ⟨j, hj, hfind, hrev, hlk⟩ := cdsVerifyCheck_roKey_eq F hinv hchk
  refine ⟨j, hj, ?_, hrev, hlk⟩
  simp only [cdsForkIdx, hchk, ↓reduceIte, hfind]

private lemma cdsFork_decode_verify {d : F.Desc} {m width : ℕ} [NeZero m]
    (ring : Fin m → F.Carrier d) {out : (List Bool × List Bool) × RingForkState}
    {h : BitString width}
    (hchk : cdsVerifyCheck F d (List.ofFn fun i => F.encode d (ring i)) width
      out.2 out.1.1 out.1.2 = true)
    (hlk : out.2.table.lookup (encRingHashInput ⟨List.ofFn fun i => F.encode d (ring i),
      out.1.1, encList encBits (cdsVerifyPrecheck F d (List.ofFn fun i => F.encode d (ring i))
        out.1.2).2.1⟩) = some (List.ofFn h)) :
    ∃ com : Fin m → F.Carrier d, ∃ ch z : Fin m → ZMod (F.order d),
      decoderCDSRingSigWord.decode out.1.2 =
        ⟨List.ofFn fun i => F.encode d (com i),
         List.ofFn fun i => F.encScalar d (ch i),
         List.ofFn fun i => F.encScalar d (z i)⟩ ∧
      (∀ i, z i • F.generator d = com i + ch i • ring i) ∧
      sumMod (F.order d) (List.ofFn fun i => F.encScalar d (ch i)) =
        ofBits (List.ofFn h) % F.order d := by
  have hpreBool : (cdsVerifyPrecheck F d (List.ofFn fun i => F.encode d (ring i))
      out.1.2).1 = true := by
    dsimp only [cdsVerifyCheck] at hchk
    simp only [Bool.and_eq_true] at hchk
    exact hchk.1.1.1.1
  obtain ⟨com, ch, z, hsig, hrel⟩ := (cdsVerifyPrecheck_eq_true_iff F ring _).mp hpreBool
  have hdec : decoderCDSRingSigWord.decode out.1.2 =
      ⟨List.ofFn fun i => F.encode d (com i),
       List.ofFn fun i => F.encScalar d (ch i),
       List.ofFn fun i => F.encScalar d (z i)⟩ := by
    rw [hsig, decoderCDSRingSigWord.decode_enc]
  have hs : sumMod (F.order d) (cdsVerifyPrecheck F d (List.ofFn fun i => F.encode d (ring i))
      out.1.2).2.2 = ofBits (List.ofFn h) % F.order d := by
    have h' := hchk
    simp only [cdsVerifyCheck, hlk, Option.getD_some, beq_iff_eq, Bool.and_eq_true] at h'
    exact h'.2
  refine ⟨com, ch, z, hdec, hrel, ?_⟩
  simpa [cdsVerifyPrecheck, hdec] using hs

private lemma cdsForkCoord_find {d : F.Desc} {m width : ℕ} [NeZero m]
    (hwOrd : 2 ^ width ≤ F.order d) (ring : Fin m → F.Carrier d)
    {out1 out2 : (List Bool × List Bool) × RingForkState} {h1 h2 : BitString width} (hne : h1 ≠ h2)
    (hchk1 : cdsVerifyCheck F d (List.ofFn fun i => F.encode d (ring i)) width
      out1.2 out1.1.1 out1.1.2 = true)
    (hchk2 : cdsVerifyCheck F d (List.ofFn fun i => F.encode d (ring i)) width
      out2.2 out2.1.1 out2.1.2 = true)
    (hlk1 : out1.2.table.lookup (encRingHashInput ⟨List.ofFn fun i => F.encode d (ring i),
      out1.1.1, encList encBits (cdsVerifyPrecheck F d (List.ofFn fun i => F.encode d (ring i))
        out1.1.2).2.1⟩) = some (List.ofFn h1))
    (hlk2 : out2.2.table.lookup (encRingHashInput ⟨List.ofFn fun i => F.encode d (ring i),
      out2.1.1, encList encBits (cdsVerifyPrecheck F d (List.ofFn fun i => F.encode d (ring i))
        out2.1.2).2.1⟩) = some (List.ofFn h2)) :
    ∃ idx, (List.range (List.ofFn fun i => F.encode d (ring i)).length).find? (fun i =>
      !((decoderCDSRingSigWord.decode out1.1.2).chals.getD i [] ==
        (decoderCDSRingSigWord.decode out2.1.2).chals.getD i [])) = some idx ∧ idx < m := by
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
      (fun k => !((decoderCDSRingSigWord.decode out1.1.2).chals.getD k [] ==
        (decoderCDSRingSigWord.decode out2.1.2).chals.getD k [])) = some idx := by
    refine Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨i.val, ?_, ?_⟩)
    · simp [i.isLt]
    · simp [hdec1, hdec2, List.getD, i.isLt, hneCh]
  obtain ⟨idx, hfind⟩ := hfindSome
  have hidxLt : idx < m := by
    simpa using List.mem_range.mp (List.mem_of_find?_eq_some hfind)
  exact ⟨idx, hfind, hidxLt⟩

private lemma cdsForkCoord_and_extract {d : F.Desc} {m width : ℕ} [NeZero m]
    (hwOrd : 2 ^ width ≤ F.order d)
    (ring : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i : Fin m, ring i = sks i • F.generator d)
    {out1 out2 : (List Bool × List Bool) × RingForkState}
    {h1 h2 : BitString width} (hne : h1 ≠ h2)
    (hchk1 : cdsVerifyCheck F d (List.ofFn fun i => F.encode d (ring i)) width
      out1.2 out1.1.1 out1.1.2 = true)
    (hchk2 : cdsVerifyCheck F d (List.ofFn fun i => F.encode d (ring i)) width
      out2.2 out2.1.1 out2.1.2 = true)
    (hlk1 : out1.2.table.lookup (encRingHashInput ⟨List.ofFn fun i => F.encode d (ring i),
      out1.1.1, encList encBits (cdsVerifyPrecheck F d (List.ofFn fun i => F.encode d (ring i))
        out1.1.2).2.1⟩) = some (List.ofFn h1))
    (hlk2 : out2.2.table.lookup (encRingHashInput ⟨List.ofFn fun i => F.encode d (ring i),
      out2.1.1, encList encBits (cdsVerifyPrecheck F d (List.ofFn fun i => F.encode d (ring i))
        out2.1.2).2.1⟩) = some (List.ofFn h2))
    (hcomEq : (cdsVerifyPrecheck F d (List.ofFn fun i => F.encode d (ring i))
        out1.1.2).2.1 =
      (cdsVerifyPrecheck F d (List.ofFn fun i => F.encode d (ring i))
        out2.1.2).2.1) :
    let ringW := List.ofFn fun i => F.encode d (ring i)
    (cdsForkCoord ringW m out1 out2).isSome = true ∧
      ∀ jStar : Fin m, cdsForkCoord ringW m out1 out2 = some jStar →
        cdsForkExtract F d ringW width out1 out2 = F.encScalar d (sks jStar) := by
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
  have hneChalW : !((decoderCDSRingSigWord.decode out1.1.2).chals.getD idx [] ==
      (decoderCDSRingSigWord.decode out2.1.2).chals.getD idx []) = true :=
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

section CDSReduction

variable (F : PrimeOrderGroupFamily)

private lemma list_lookup_map_snd {α β γ : Type} [BEq α] (f : β → γ) (k : α) (l : List (α × β)) :
    (l.map fun p => (p.1, f p.2)).lookup k = (l.lookup k).map f := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.lookup]
    split
    · rfl
    · exact ih

private lemma cdsEufReal_to_ideal_step (n : ℕ) {d : F.Desc} (w : ℕ)
    (ringW skWords : List (List Bool))
    (hring : ∀ pk ∈ ringW, ∃ x : F.Carrier d, pk = F.encode d x)
    (q : Bool × List Bool) (state : List (List Bool × BitString w) × List (List Bool)) :
    CloseTo (ringEufCmaStep F (cdsRingSign F) n d w ringW skWords q state)
      (ringEufCmaStep F (fun _ => cdsRingSignIdeal F) n d w ringW skWords q state)
      (((2 * ringW.length + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) := by
  dsimp only [ringEufCmaStep]
  split_ifs with h1 h2
  · exact (CloseTo.refl _).mono bot_le
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    exact (closeTo_wordCacheRunWith_cdsRingSign F n d w ringW hring
      (decoderRingSignQuery.decode q.2).signer
      (skWords.getD (decoderRingSignQuery.decode q.2).signer [])
      (decoderRingSignQuery.decode q.2).msg state.1).map _
  · exact (CloseTo.refl _).mono bot_le

private def cdsEufActive (ringLen : ℕ) (req : List Bool) : Bool :=
  let q := decoderRingSignQuery.decode req
  (encRingSignQuery q == req) && (q.signer < ringLen)

private noncomputable def cdsEufPoint (d : F.Desc) (ringW : List (List Bool))
    (req : List Bool)
    (c : ZMod (F.order d) × (Fin ringW.length → ZMod (F.order d)) ×
      (Fin ringW.length → ZMod (F.order d))) : List Bool :=
  let q := decoderRingSignQuery.decode req
  let commits := cdsCommitList F d (F.encode d (F.generator d)) ringW q.signer c.1.val
    (List.ofFn fun i => (c.2.1 i).val) (List.ofFn fun i => (c.2.2 i).val)
  encRingHashInput ⟨ringW, q.msg, encList encBits commits⟩

private noncomputable def cdsEufFinish (d : F.Desc) (w : ℕ) (ringW skWords : List (List Bool))
    (req : List Bool)
    (c : ZMod (F.order d) × (Fin ringW.length → ZMod (F.order d)) ×
      (Fin ringW.length → ZMod (F.order d)))
    (h : BitString w) (log : List (List Bool)) : List Bool × List (List Bool) :=
  let q := decoderRingSignQuery.decode req
  let commits := cdsCommitList F d (F.encode d (F.generator d)) ringW q.signer c.1.val
    (List.ofFn fun i => (c.2.1 i).val) (List.ofFn fun i => (c.2.2 i).val)
  (cdsFinishSig (F.order d) q.signer (ofBits (skWords.getD q.signer [])) c.1.val commits
    (List.ofFn fun i => (c.2.1 i).val) (List.ofFn fun i => (c.2.2 i).val) (List.ofFn h),
    q.msg :: log)

private lemma cdsEufPoint_inj (d : F.Desc) (ringW : List (List Bool)) (req : List Bool)
    (hact : cdsEufActive ringW.length req = true)
    (cs ss : Fin ringW.length → ZMod (F.order d)) (r₁ r₂ : ZMod (F.order d))
    (h : cdsEufPoint F d ringW req (r₁, cs, ss) =
      cdsEufPoint F d ringW req (r₂, cs, ss)) : r₁ = r₂ := by
  dsimp only [cdsEufPoint] at h
  have h1 := congrArg (·.point) (encRingHashInput.injective h)
  have h2 := (encList encBits).injective h1
  have hidx : (decoderRingSignQuery.decode req).signer < ringW.length := by
    simp only [cdsEufActive, Bool.and_eq_true, decide_eq_true_eq] at hact
    exact hact.2
  have hget := congrArg (·[(decoderRingSignQuery.decode req).signer]?) h2
  simp only [cdsCommitList, List.getElem?_map, List.getElem?_zipIdx,
    List.getElem?_eq_getElem hidx, Option.map_some, zero_add, beq_self_eq_true, ↓reduceIte,
    Option.some.injEq, F.smul_encode, ZMod.natCast_zmod_val] at hget
  exact F.smul_generator_injective d (F.encode_injective d hget)

private lemma cdsEufStep_eq_lazy_active (n : ℕ) (d : F.Desc) (w : ℕ)
    (ringW skWords : List (List Bool)) (req : List Bool)
    (hact : cdsEufActive ringW.length req = true)
    (state : List (List Bool × BitString w) × List (List Bool)) :
    ringEufCmaStep F (fun _ => cdsRingSignIdeal F) n d w ringW skWords (false, req) state =
      OracleComp.interpret
        (RandomOracle.lazyProgramHandler (PMF.uniformOfFintype (BitString w))
          (cdsEufActive ringW.length) (fun _ _ log => PMF.pure ([], log))
          (cdsAnonSamplePre F d ringW.length) (cdsEufPoint F d ringW)
          (cdsEufFinish F d w ringW skWords))
        (ROMSignature.wordQuery (ofFnEmb w) false req) state := by
  have hact' := hact
  simp only [cdsEufActive, Bool.and_eq_true, decide_eq_true_eq] at hact'
  have hlt : (decoderRingSignQuery.decode req).signer < ringW.length := hact'.2
  have hcond : (ringW.length == 0 || !decide (
      (decoderRingSignQuery.decode req).signer < ringW.length)) = false := by
    simp [Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt), hlt]
  dsimp only [ringEufCmaStep]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_left_iff.mpr fun h => absurd (by simpa [cdsEufActive] using hact) h]
  simp only [wordCacheRunWith, cdsRingSignIdeal, hcond, Bool.false_eq_true, ↓reduceIte,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbComp.eval_uniform,
    ProbComp.eval_replicate_iid]
  simp_rw [PMF.map_bind]
  rw [PMF.iid_eq_pi, Probability.PMF.pi_uniformOfFintype]
  simp only [PMF.map_comp, Function.comp_def, PMF.bind_map, List.map_ofFn]
  simp only [ROMSignature.wordQuery, RandomOracle.lazyProgramHandler, hact, dite_true,
    OracleComp.interpret_query, cdsAnonSamplePre, cdsEufPoint, cdsEufFinish]
  rw [← Probability.PMF.uniformOfFintype_prod, ← Probability.PMF.uniformOfFintype_prod]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.bind_map,
    Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun r => congrArg (PMF.bind _) (funext fun cs =>
    congrArg (PMF.bind _) (funext fun ss => ?_)))
  simp only [memoize]
  split <;> simp [List.take_of_length_le]

private lemma cdsEufStep_eq_lazy {α : Type} (n : ℕ) (d : F.Desc) (w : ℕ)
    (ringW skWords : List (List Bool)) (prog : FunctionOracleComp Bool α)
    (state : List (List Bool × BitString w) × List (List Bool)) :
    ProbOracleComp.runWith
        (ringEufCmaStep F (fun _ => cdsRingSignIdeal F) n d w ringW skWords) prog state =
      ProbOracleComp.runWith
        (RandomOracle.lazyProgramHandler (PMF.uniformOfFintype (BitString w))
          (cdsEufActive ringW.length) (fun _ _ log => PMF.pure ([], log))
          (cdsAnonSamplePre F d ringW.length) (cdsEufPoint F d ringW)
          (cdsEufFinish F d w ringW skWords))
        (ROMSignature.routeWordProgram (ofFnEmb w) prog) state := by
  have hstep : ∀ (q : Bool × List Bool) (s : List (List Bool × BitString w) × List (List Bool)),
      ringEufCmaStep F (fun _ => cdsRingSignIdeal F) n d w ringW skWords q s =
        OracleComp.interpret
          (RandomOracle.lazyProgramHandler (PMF.uniformOfFintype (BitString w))
            (cdsEufActive ringW.length) (fun _ _ log => PMF.pure ([], log))
            (cdsAnonSamplePre F d ringW.length) (cdsEufPoint F d ringW)
            (cdsEufFinish F d w ringW skWords))
          (ROMSignature.wordQuery (ofFnEmb w) q.1 q.2) s := by
    rintro ⟨op, req⟩ s
    cases op with
    | true =>
      dsimp only [ringEufCmaStep, ROMSignature.wordQuery]
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), OracleComp.interpret_map,
        OracleComp.interpret_query]
      change PMF.map _ _ = StateT.run (⇑(ofFnEmb w) <$> _) s
      rw [StateT.run_map]
      simp only [RandomOracle.lazyProgramHandler, ofFnEmb, Function.Embedding.coeFn_mk,
        StateT.run, PMF.monad_map_eq_map, PMF.map_comp, Function.comp_def]
    | false =>
      by_cases hact : cdsEufActive ringW.length req = true
      · exact cdsEufStep_eq_lazy_active F n d w ringW skWords req hact s
      · have hact' : ((encRingSignQuery (decoderRingSignQuery.decode req) == req) &&
            decide ((decoderRingSignQuery.decode req).signer < ringW.length)) = false :=
          Bool.eq_false_iff.mpr (by simpa only [cdsEufActive] using hact)
        simp only [ringEufCmaStep, hact', Bool.false_eq_true, ↓reduceIte, ROMSignature.wordQuery,
          RandomOracle.lazyProgramHandler, hact, dite_false, OracleComp.interpret_query]
        simp
  rw [ROMSignature.run_interpret_routeWordProgram, ProbOracleComp.runWith_eq_run_interpret,
    ProbOracleComp.runWith_eq_run_interpret]
  exact congrArg (fun h => (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) h) prog).run state)
    (funext fun q => funext fun s => hstep q s)

private lemma cdsSim_cPi_val {q w m : ℕ} [NeZero q] (hqPos : 0 < q) (π : Fin m)
    (h : BitString w) (cs : Fin m → ZMod q) :
    let cSum : ZMod q := ∑ i : Fin m, if i = π then 0 else cs i
    let cPi : ZMod q := (ofBits (List.ofFn h) : ZMod q) - cSum
    (ofBits (List.ofFn h) + q - cdsOtherSum q π.val (List.ofFn fun i => (cs i).val) % q) % q =
      cPi.val := by
  intro cSum cPi
  have hz : ((cdsOtherSum q π.val (List.ofFn fun i => (cs i).val) : ℕ) : ZMod q) = cSum := by
    rw [cdsOtherSum_ofFn_cast q π cs, ← Finset.sum_subtype (Finset.univ.filter (· ≠ π))
      (fun _ => by simp) cs, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by by_cases hi : i = π <;> simp [hi]
  have hcast : cdsOtherSum q π.val (List.ofFn fun i => (cs i).val) % q = cSum.val := by
    simpa [ZMod.val_natCast] using congrArg ZMod.val hz
  have hle : cdsOtherSum q π.val (List.ofFn fun i => (cs i).val) % q ≤
      ofBits (List.ofFn h) + q := (Nat.mod_lt _ hqPos).le.trans (Nat.le_add_left _ _)
  have hc : (((ofBits (List.ofFn h) + q -
      cdsOtherSum q π.val (List.ofFn fun i => (cs i).val) % q : ℕ) : ZMod q)) = cPi := by
    rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero, hcast,
      ZMod.natCast_zmod_val]
  simpa [ZMod.val_natCast] using congrArg ZMod.val hc

private lemma cdsSimCommits_shift_eq {d : F.Desc} {w m : ℕ}
    (ring : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i : Fin m, ring i = sks i • F.generator d)
    (π : Fin m) (h : BitString w) (cs ss : Fin m → ZMod (F.order d)) (r : ZMod (F.order d)) :
    let ringW := List.ofFn fun i => F.encode d (ring i)
    let cSum : ZMod (F.order d) := ∑ i : Fin m, if i = π then 0 else cs i
    let cPi : ZMod (F.order d) := (ofBits (List.ofFn h) : ZMod (F.order d)) - cSum
    let ss' := Function.update ss π (r + cPi * sks π)
    let raw : RingSimRaw := ⟨[List.ofFn h], List.ofFn fun i => (cs i).val,
      List.ofFn fun i => (ss' i).val⟩
    cdsSimCommits F d ringW w π.val raw =
      cdsCommitList F d (F.encode d (F.generator d)) ringW π.val r.val
        (List.ofFn fun i => (cs i).val) (List.ofFn fun i => (ss i).val) := by
  intro ringW cSum cPi ss' raw
  have hpiVal := cdsSim_cPi_val (F.prime_order d).pos π h cs
  have hringW : ringW = List.ofFn fun i => F.encode d (sks i • F.generator d) := by
    simp only [ringW, hkeys]
  rw [hringW]
  refine List.ext_getElem (by simp [cdsSimCommits, cdsCommitList]) fun k hk _ => ?_
  have hkm : k < m := by simpa [cdsSimCommits] using hk
  let kf : Fin m := ⟨k, hkm⟩
  have hget : ∀ (f : Fin m → ℕ), (List.ofFn f).getD k 0 = f kf := fun f => by
    simp [hkm, kf]
  simp only [cdsSimCommits, cdsCommitList, raw, List.getElem_map, List.getElem_zipIdx,
    List.getElem_ofFn, zero_add, hget]
  simp only [takeBitsNat_eq, List.getD, List.getElem?_cons_zero, Option.getD_some,
    List.take_of_length_le (by simp : (List.ofFn h).length ≤ w)]
  have hsub : ∀ a : ZMod (F.order d),
      (((F.order d - a.val % F.order d) % F.order d : ℕ) : ZMod (F.order d)) = -a := fun a => by
    rw [Nat.mod_eq_of_lt a.val_lt, ZMod.natCast_mod, Nat.cast_sub a.val_lt.le,
      ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
  by_cases hkpi : k = π.val
  · have hEq : kf = π := Fin.ext hkpi
    simp only [hEq, hkpi, beq_self_eq_true, ↓reduceIte, ss', Function.update_self,
      F.smul_encode, F.add_encode]
    rw [hpiVal, show (⟨π.val, by rw [← hkpi]; exact hkm⟩ : Fin m) = π from Fin.ext rfl,
      smul_smul, ← add_smul]
    congr 2
    rw [Nat.mod_eq_of_lt (r + cPi * sks π).val_lt, ZMod.natCast_zmod_val, hsub cPi,
      ZMod.natCast_zmod_val]
    ring
  · have hne : kf ≠ π := fun heq => hkpi (congrArg Fin.val heq)
    have hfinK : (⟨k, by simpa [cdsSimCommits] using hk⟩ : Fin m) = kf := rfl
    simp only [hfinK, beq_false_of_ne hkpi, Bool.false_eq_true, ↓reduceIte, ss',
      Function.update_of_ne hne, F.smul_encode, F.add_encode]
    refine congrArg (F.encode d) (congrArg₂ (· + ·) ?_ ?_)
    · exact congrArg (· • F.generator d) (by simp [Nat.mod_eq_of_lt (ss kf).val_lt])
    · exact congrArg (· • (sks kf • F.generator d)) (by simp [hsub])

private lemma cdsSimBuild_shift_eq {d : F.Desc} {w m : ℕ}
    (ring : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i : Fin m, ring i = sks i • F.generator d)
    (π : Fin m) (msg : List Bool) (h : BitString w) (cs ss : Fin m → ZMod (F.order d))
    (r : ZMod (F.order d)) :
    let ringW := List.ofFn fun i => F.encode d (ring i)
    let cSum : ZMod (F.order d) := ∑ i : Fin m, if i = π then 0 else cs i
    let cPi : ZMod (F.order d) := (ofBits (List.ofFn h) : ZMod (F.order d)) - cSum
    let ss' := Function.update ss π (r + cPi * sks π)
    let raw : RingSimRaw := ⟨[List.ofFn h], List.ofFn fun i => (cs i).val,
      List.ofFn fun i => (ss' i).val⟩
    (cdsSimBuild F d ringW w π.val msg raw).2 =
      cdsFinishSig (F.order d) π.val (sks π).val r.val
        (cdsCommitList F d (F.encode d (F.generator d)) ringW π.val r.val
          (List.ofFn fun i => (cs i).val) (List.ofFn fun i => (ss i).val))
        (List.ofFn fun i => (cs i).val) (List.ofFn fun i => (ss i).val) (List.ofFn h) := by
  intro ringW cSum cPi ss' raw
  have hcom := cdsSimCommits_shift_eq F ring sks hkeys π h cs ss r
  have hpiVal := cdsSim_cPi_val (F.prime_order d).pos π h cs
  dsimp only [cdsSimBuild, cdsFinishSig]
  rw [hcom]
  congr 1; congr 1
  · simp only [cdsSimChals, raw, ringW, takeBitsNat_eq, List.getD, List.getElem?_cons_zero,
      Option.getD_some, List.take_of_length_le (by simp : (List.ofFn h).length ≤ w)]
    refine List.ext_getElem (by simp) fun k hk _ => ?_
    have hkm : k < m := by simpa using hk
    let kf : Fin m := ⟨k, hkm⟩
    have hget : ((List.ofFn fun i => (cs i).val)[k]?.getD 0) = (cs kf).val := by
      simp [hkm, kf]
    simp only [List.getElem_map, List.getElem_zipIdx, zero_add, List.getElem_ofFn]
    rw [hget]
  · simp only [cdsSimResps, raw, ringW]
    refine List.ext_getElem (by simp) fun k hk _ => ?_
    have hkm : k < m := by simpa using hk
    let kf : Fin m := ⟨k, hkm⟩
    have hget : (List.ofFn fun i => (ss' i).val).getD k 0 = (ss' kf).val := by
      simp [List.getD, hkm, kf]
    simp only [List.getElem_map, List.getElem_zipIdx, zero_add, List.getElem_ofFn, hget, ss']
    by_cases hkpi : k = π.val
    · have hEq : kf = π := Fin.ext hkpi
      have hsub : (r.val + cPi.val * (sks π).val) % F.order d = (r + cPi * sks π).val := by
        rw [← ZMod.val_natCast (F.order d) (r.val + cPi.val * (sks π).val)]
        congr 1; simp
      simp only [hEq, hkpi, beq_self_eq_true, ↓reduceIte, Function.update_self,
        Nat.mod_eq_of_lt (r + cPi * sks π).val_lt]
      rw [hpiVal, hsub]
    · have hne : kf ≠ π := fun h => hkpi (congrArg Fin.val h)
      simp only [beq_false_of_ne hkpi, Bool.false_eq_true, ↓reduceIte,
        Function.update_of_ne hne, Nat.mod_eq_of_lt (ss _).val_lt]
      rfl

private noncomputable def cdsSimStepIdeal (d : F.Desc) (w : ℕ) (ringW : List (List Bool)) :
    (q : List Bool ⊕ List Bool) →
      StateT (List (List Bool × BitString w) × List (List Bool)) PMF
        (OracleSpec.sum (fun _ => List Bool) (fun _ => BitString w) q)
  | Sum.inr pt, state =>
    (memoize (fun _ => PMF.uniformOfFintype (BitString w)) pt state.1).map
      fun (ans, cache') => (ans, (cache', state.2))
  | Sum.inl req, state =>
    if cdsEufActive ringW.length req then
      (PMF.uniformOfFintype (BitString w)).bind fun h =>
        (PMF.uniformOfFintype (Fin ringW.length → ZMod (F.order d))).bind fun cs =>
          (PMF.uniformOfFintype (Fin ringW.length → ZMod (F.order d))).map fun ss =>
            let q := decoderRingSignQuery.decode req
            let raw : RingSimRaw := ⟨[List.ofFn h], List.ofFn fun i => (cs i).val,
              List.ofFn fun i => (ss i).val⟩
            let commits := cdsSimCommits F d ringW w q.signer raw
            let sigW := (cdsSimBuild F d ringW w q.signer q.msg raw).2
            (sigW, ((encRingHashInput ⟨ringW, q.msg, encList encBits commits⟩, h) :: state.1,
              q.msg :: state.2))
    else
      PMF.pure ([], state)

private lemma cdsEufOverwrite_eq_simIdeal {d : F.Desc} {w m : ℕ}
    (ring : Fin m → F.Carrier d) (skWords : List (List Bool))
    (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i : Fin m, ring i = sks i • F.generator d)
    (hsk : ∀ i : Fin m, skWords.getD i.val [] = F.encScalar d (sks i)) :
    let ringW := List.ofFn fun i => F.encode d (ring i)
    ∀ (prog : ProbOracleComp (OracleSpec.sum (fun _ => List Bool) fun _ => BitString w)
        (List Bool × List Bool))
      (state : List (List Bool × BitString w) × List (List Bool)),
      ProbOracleComp.runWith
          (RandomOracle.overwriteProgramHandler (PMF.uniformOfFintype (BitString w))
            (cdsEufActive ringW.length) (fun _ _ log => PMF.pure ([], log))
            (cdsAnonSamplePre F d ringW.length) (cdsEufPoint F d ringW)
            (cdsEufFinish F d w ringW skWords)) prog state =
        ProbOracleComp.runWith (cdsSimStepIdeal F d w ringW) prog state := by
  intro ringW prog state
  rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret]
  refine congrArg (fun h => (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) h) prog).run state)
    (funext fun q => funext fun st => ?_)
  rcases q with req | pt
  · by_cases hact : cdsEufActive ringW.length req = true
    · have hact' := hact
      simp only [cdsEufActive, Bool.and_eq_true, decide_eq_true_eq] at hact'
      let m' := ringW.length
      have : NeZero m' := ⟨Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hact'.2)⟩
      have hiLt : ∀ i : Fin m', i.val < m := fun i => by simpa [m', ringW] using i.isLt
      let ring' : Fin m' → F.Carrier d := fun i => ring ⟨i.val, hiLt i⟩
      let sks' : Fin m' → ZMod (F.order d) := fun i => sks ⟨i.val, hiLt i⟩
      have hring' : ringW = List.ofFn fun i => F.encode d (ring' i) := by
        refine List.ext_getElem (by simp [m']) fun i hi _ => ?_
        simp [ringW, ring']
      have hkeys' : ∀ i : Fin m', ring' i = sks' i • F.generator d := fun i => hkeys _
      let π : Fin m' := ⟨(decoderRingSignQuery.decode req).signer, hact'.2⟩
      have hskPi : ofBits (skWords.getD π.val []) = (sks' π).val := by
        have hsk0 := hsk ⟨π.val, hiLt π⟩
        dsimp only at hsk0
        exact (congrArg ofBits hsk0).trans (by
          simp [sks', PrimeOrderGroupFamily.encScalar, encNat_apply, ofBits_bits])
      simp only [RandomOracle.overwriteProgramHandler, cdsSimStepIdeal, hact, dite_true, ↓reduceIte,
        cdsAnonSamplePre, cdsEufPoint, cdsEufFinish, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure]
      conv_lhs => rw [PMF.bind_comm]
      refine congrArg (PMF.bind _) (funext fun h => ?_)
      rw [← Probability.PMF.uniformOfFintype_prod]
      simp only [PMF.bind_bind, PMF.bind_map, ← Probability.PMF.uniformOfFintype_prod]
      rw [PMF.bind_comm]
      refine congrArg (PMF.bind _) (funext fun cs => ?_)
      let cSum : ZMod (F.order d) := ∑ i : Fin m', if i = π then 0 else cs i
      let cPi : ZMod (F.order d) := (ofBits (List.ofFn h) : ZMod (F.order d)) - cSum
      conv_rhs =>
        rw [← Probability.PMF.uniformOfFintype_update π, PMF.map_bind]
        simp only [PMF.map_comp, Function.comp_def]
        rw [← Probability.PMF.uniformOfFintype_map_equiv
          ⟨(· + cPi * sks' π), (· - cPi * sks' π),
            fun x => by simp, fun x => by simp⟩,
          PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun r =>
        congrArg (fun f => PMF.map f _) (funext fun ss => ?_))
      have hcom := cdsSimCommits_shift_eq F ring' sks' hkeys' π h cs ss r
      have hsig := cdsSimBuild_shift_eq F ring' sks' hkeys' π
        (decoderRingSignQuery.decode req).msg h cs ss r
      rw [← hring'] at hcom hsig
      rw [hskPi]
      simp only [Equiv.coe_fn_mk]
      rw [show (decoderRingSignQuery.decode req).signer = π.val from rfl, hcom, hsig]
    · have hactF : cdsEufActive ringW.length req = false := Bool.eq_false_iff.mpr hact
      simp [RandomOracle.overwriteProgramHandler, cdsSimStepIdeal, hactF]
  · rfl

private lemma cdsSimCommits_mod (d : F.Desc) (ringW : List (List Bool)) (w signer : ℕ)
    (hs : List (List Bool)) (cs ss : List ℕ) :
    cdsSimCommits F d ringW w signer ⟨hs, cs.map (· % F.order d), ss.map (· % F.order d)⟩ =
      cdsSimCommits F d ringW w signer ⟨hs, cs, ss⟩ := by
  simp only [cdsSimCommits, cdsOtherSum_map_mod]
  refine List.map_congr_left fun (pk, i) _ => ?_
  have hget : ∀ (l : List ℕ),
      (l.map (· % F.order d)).getD i 0 % F.order d = l.getD i 0 % F.order d := fun l => by
    cases h : l[i]? <;> simp [List.getD, h, Nat.mod_mod_of_dvd _ (dvd_refl _)]
  simp only [hget]

private lemma cdsSimBuild_mod (d : F.Desc) (ringW : List (List Bool)) (w signer : ℕ)
    (msg : List Bool) (hs : List (List Bool)) (cs ss : List ℕ) :
    cdsSimBuild F d ringW w signer msg ⟨hs, cs.map (· % F.order d), ss.map (· % F.order d)⟩ =
      cdsSimBuild F d ringW w signer msg ⟨hs, cs, ss⟩ := by
  have hcom := cdsSimCommits_mod F d ringW w signer hs cs ss
  have hget : ∀ (l : List ℕ) (i : ℕ),
      (l.map (· % F.order d)).getD i 0 % F.order d = l.getD i 0 % F.order d := by
    intro l i; cases h : l[i]? <;> simp [List.getD, h, Nat.mod_mod_of_dvd _ (dvd_refl _)]
  dsimp only [cdsSimBuild]
  rw [hcom]
  congr 1; congr 1; congr 1
  · simp only [cdsSimChals, cdsOtherSum_map_mod]
    exact List.map_congr_left fun x _ => by rw [hget]
  · simp only [cdsSimResps]
    exact List.map_congr_left fun x _ => by rw [hget]

private lemma uniform_fin_eval_head {α : Type} [Fintype α] [Nonempty α] (m : ℕ) (hm : 0 < m) :
    ((PMF.uniformOfFintype (Fin m → α)).map fun hs : Fin m → α => hs ⟨0, hm⟩) =
      PMF.uniformOfFintype α := by
  classical
  ext a
  simp only [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
  have hsum : ∑ hs : Fin m → α, (if a = hs ⟨0, hm⟩ then (↑(Fintype.card (Fin m → α)) : ENNReal)⁻¹
      else 0) =
      ∑ hs ∈ Finset.univ.filter (fun hs : Fin m → α => a = hs ⟨0, hm⟩),
        (↑(Fintype.card (Fin m → α)) : ENNReal)⁻¹ := by
    rw [Finset.sum_filter]
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun hs : Fin m → α => a = hs ⟨0, hm⟩)).card *
      Fintype.card α = Fintype.card (Fin m → α) := by
    have hbij : Finset.univ.filter (fun hs : Fin m → α => a = hs ⟨0, hm⟩) ≃
        ({i : Fin m // i ≠ ⟨0, hm⟩} → α) :=
      { toFun := fun ⟨hs, _⟩ i => hs i.val
        invFun := fun g => ⟨fun i => if h : i = ⟨0, hm⟩ then a else g ⟨i, h⟩,
          by simp⟩
        left_inv := fun ⟨hs, hhs⟩ => Subtype.ext (funext fun i => by
          by_cases hi : i = ⟨0, hm⟩
          · subst hi; simpa using (Finset.mem_filter.mp hhs).2
          · simp [hi])
        right_inv := fun g => funext fun ⟨i, hi⟩ => by simp [hi] }
    have hcardEq : (Finset.univ.filter (fun hs : Fin m → α => a = hs ⟨0, hm⟩)).card =
        Fintype.card ({i : Fin m // i ≠ ⟨0, hm⟩} → α) := by
      rw [← Fintype.card_coe]; exact Fintype.card_congr hbij
    rw [hcardEq, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
    calc Fintype.card α ^ (m - 1) * Fintype.card α
        = Fintype.card α ^ (m - 1 + 1) := (pow_succ _ _).symm
      _ = Fintype.card α ^ m := by rw [hm1]
  have hpos : (Fintype.card α : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htop : (Fintype.card α : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← ENNReal.mul_left_inj hpos htop]
  calc (↑(Finset.univ.filter fun hs : Fin m → α => a = hs ⟨0, hm⟩).card *
          (↑(Fintype.card (Fin m → α)) : ENNReal)⁻¹) * ↑(Fintype.card α)
      = ↑((Finset.univ.filter fun hs : Fin m → α => a = hs ⟨0, hm⟩).card * Fintype.card α) *
          (↑(Fintype.card (Fin m → α)) : ENNReal)⁻¹ := by
        simp only [Nat.cast_mul]; ring
    _ = ↑(Fintype.card (Fin m → α)) * (↑(Fintype.card (Fin m → α)) : ENNReal)⁻¹ := by
        rw [hcard]
    _ = 1 :=
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _)
    _ = (↑(Fintype.card α) : ENNReal)⁻¹ * ↑(Fintype.card α) :=
        (ENNReal.inv_mul_cancel hpos htop).symm

private lemma cdsSimStepIdeal_closeTo_sampleExp_active_lhs (d : F.Desc) (w : ℕ)
    (ringW : List (List Bool)) (req : List Bool) (hact : cdsEufActive ringW.length req = true)
    (st : List (List Bool × BitString w) × List (List Bool)) :
    ((OracleComp.interpret (cdsSimStepIdeal F d w ringW)
        (ROMSignature.wordQuery (ofFnEmb w) false req) st).map
      fun (a, c, l) => (a, (c.map fun p => (p.1, List.ofFn p.2), l))) =
    (PMF.uniformOfFintype (BitString w)).bind (fun h =>
      ((PMF.uniformOfFintype (Fin ringW.length → ZMod (F.order d))).map
          (fun f => List.ofFn fun i => (f i).val)).bind fun cs =>
        ((PMF.uniformOfFintype (Fin ringW.length → ZMod (F.order d))).map
            (fun f => List.ofFn fun i => (f i).val)).bind fun ss =>
          let raw : RingSimRaw := ⟨[List.ofFn h], cs, ss⟩
          let sq := decoderRingSignQuery.decode req
          let res := cdsSimBuild F d ringW w sq.signer sq.msg raw
          PMF.pure (res.2, (res.1 ++ st.1.map fun p => (p.1, List.ofFn p.2),
            sq.msg :: st.2))) := by
  simp only [ROMSignature.wordQuery, OracleComp.interpret_query, cdsSimStepIdeal, hact, ↓reduceIte,
    PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun h => congrArg (PMF.bind _) (funext fun cs => ?_))
  dsimp only [PMF.map, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun ss => congrArg PMF.pure ?_)
  simp only [cdsSimBuild, takeBitsNat_eq, List.getD, List.getElem?_cons_zero, Option.getD_some,
    List.take_of_length_le (by simp : (List.ofFn (_ : BitString w)).length ≤ w),
    List.singleton_append]
  rfl

private lemma cdsSimStepIdeal_closeTo_sampleExp_active_rhs (n : ℕ) (d : F.Desc) (w : ℕ)
    (ringW : List (List Bool)) (hm : 0 < ringW.length) (req : List Bool)
    (hact' : ((encRingSignQuery (decoderRingSignQuery.decode req) == req) &&
      decide ((decoderRingSignQuery.decode req).signer < ringW.length)) = true)
    (st : List (List Bool × BitString w) × List (List Bool)) :
    ringForkStepSampleExp F false d n w ringW (false, req)
      (st.1.map fun p => (p.1, List.ofFn p.2), st.2) =
    (PMF.uniformOfFintype (BitString w)).bind (fun h =>
      ((ProbComp.eval (OracleComp.replicate ringW.length (F.sampleExp n d))).map
          (List.map (· % F.order d))).bind fun cs =>
        ((ProbComp.eval (OracleComp.replicate ringW.length (F.sampleExp n d))).map
            (List.map (· % F.order d))).bind fun ss =>
          let raw : RingSimRaw := ⟨[List.ofFn h], cs, ss⟩
          let sq := decoderRingSignQuery.decode req
          let res := cdsSimBuild F d ringW w sq.signer sq.msg raw
          PMF.pure (res.2, (res.1 ++ st.1.map fun p => (p.1, List.ofFn p.2),
            sq.msg :: st.2))) := by
  simp only [ringForkStepSampleExp, Bool.false_eq_true, ↓reduceIte, hact', sampleRingSimRaw,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_replicate_sampleList, Function.comp_def,
    PMF.map_bind, PMF.bind_map, PMF.pure_map]
  conv_rhs => rw [← uniform_fin_eval_head ringW.length hm, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun hs => congrArg (PMF.bind _) (funext fun cs =>
    congrArg (PMF.bind _) (funext fun ss => congrArg PMF.pure ?_)))
  have hget0 : (List.map List.ofFn (List.ofFn hs)).getD 0 [] =
      ([List.ofFn (hs ⟨0, hm⟩)] : List (List Bool)).getD 0 [] := by
    simp [List.getD, hm]
  have hhs :
      cdsSimBuild F d ringW w (decoderRingSignQuery.decode req).signer
          (decoderRingSignQuery.decode req).msg ⟨List.map List.ofFn (List.ofFn hs), cs, ss⟩ =
        cdsSimBuild F d ringW w (decoderRingSignQuery.decode req).signer
          (decoderRingSignQuery.decode req).msg ⟨[List.ofFn (hs ⟨0, hm⟩)], cs, ss⟩ := by
    simp only [cdsSimBuild, cdsSimCommits, cdsSimChals, cdsSimResps, hget0]
  rw [hhs]
  exact congrArg (fun x => (x.2, (x.1 ++ st.1.map fun p => (p.1, List.ofFn p.2),
    (decoderRingSignQuery.decode req).msg :: st.2)))
    (cdsSimBuild_mod F d ringW w (decoderRingSignQuery.decode req).signer
      (decoderRingSignQuery.decode req).msg [List.ofFn (hs ⟨0, hm⟩)] cs ss).symm

private lemma cdsSimStepIdeal_closeTo_sampleExp_active (n : ℕ) (d : F.Desc) (w : ℕ)
    (ringW : List (List Bool)) (hm : 0 < ringW.length) (req : List Bool)
    (hact : cdsEufActive ringW.length req = true)
    (st : List (List Bool × BitString w) × List (List Bool)) :
    CloseTo
      ((OracleComp.interpret (cdsSimStepIdeal F d w ringW)
          (ROMSignature.wordQuery (ofFnEmb w) false req) st).map
        fun (a, c, l) => (a, (c.map fun p => (p.1, List.ofFn p.2), l)))
      (ringForkStepSampleExp F false d n w ringW (false, req)
        (st.1.map fun p => (p.1, List.ofFn p.2), st.2))
      (((2 * ringW.length : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) := by
  have hact' : ((encRingSignQuery (decoderRingSignQuery.decode req) == req) &&
      decide ((decoderRingSignQuery.decode req).signer < ringW.length)) = true := hact
  have hcloseZMod :
      CloseTo
        ((PMF.uniformOfFintype (Fin ringW.length → ZMod (F.order d))).map
          (fun f => List.ofFn fun i => (f i).val))
        ((ProbComp.eval (OracleComp.replicate ringW.length (F.sampleExp n d))).map
          (List.map (· % F.order d)))
        ((ringW.length : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) := by
    have hc := (closeTo_replicate_sampleExp_mod_uniform F n d ringW.length).symm
    rw [ProbComp.eval_replicate_iid, ProbComp.eval_uniform, PMF.iid_eq_pi,
      Probability.PMF.pi_uniformOfFintype, PMF.map_comp, Function.comp_def] at hc
    simpa only [List.map_ofFn, Function.comp_def] using hc
  have hclose := (CloseTo.refl (PMF.uniformOfFintype (BitString w))).bind fun h _ =>
    hcloseZMod.bind fun cs _ => hcloseZMod.bind fun ss _ =>
      let raw : RingSimRaw := ⟨[List.ofFn h], cs, ss⟩
      let sq := decoderRingSignQuery.decode req
      let res := cdsSimBuild F d ringW w sq.signer sq.msg raw
      CloseTo.refl (PMF.pure
        (res.2, (res.1 ++ st.1.map fun p => (p.1, List.ofFn p.2), sq.msg :: st.2)))
  have hle : (((0 : ℝ≥0) + (↑ringW.length * (1 / 2 ^ n : ℝ≥0) +
      (↑ringW.length * (1 / 2 ^ n : ℝ≥0) + 0))) : ℝ≥0) ≤
      (((2 * ringW.length : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) := by
    simp only [zero_add, add_zero, Nat.cast_mul, Nat.cast_ofNat]; ring_nf; rfl
  rw [cdsSimStepIdeal_closeTo_sampleExp_active_lhs F d w ringW req hact st,
    cdsSimStepIdeal_closeTo_sampleExp_active_rhs F n d w ringW hm req hact' st]
  exact hclose.mono (ENNReal.coe_le_coe.mpr hle)

private lemma cdsSimStepIdeal_closeTo_sampleExp (n : ℕ) (d : F.Desc) (w : ℕ)
    (ringW : List (List Bool)) (hm : 0 < ringW.length) (q : Bool × List Bool)
    (st : List (List Bool × BitString w) × List (List Bool)) :
    CloseTo
      ((OracleComp.interpret (cdsSimStepIdeal F d w ringW)
          (ROMSignature.wordQuery (ofFnEmb w) q.1 q.2) st).map
        fun (a, c, l) => (a, (c.map fun p => (p.1, List.ofFn p.2), l)))
      (ringForkStepSampleExp F false d n w ringW q
        (st.1.map fun p => (p.1, List.ofFn p.2), st.2))
      (((2 * ringW.length : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) := by
  rcases q with ⟨op, req⟩
  cases op with
  | true =>
    simp only [ROMSignature.wordQuery, OracleComp.interpret_map, OracleComp.interpret_query,
      ringForkStepSampleExp, ↓reduceIte, list_lookup_map_snd]
    have hst := StateT.run_map (ofFnEmb w) (cdsSimStepIdeal F d w ringW (Sum.inr req)) st
    dsimp only [StateT.run] at hst
    rw [hst]
    simp only [cdsSimStepIdeal, memoize, ofFnEmb, Function.Embedding.coeFn_mk,
      PMF.monad_map_eq_map, PMF.map_comp, Function.comp_def]
    cases st.1.lookup req with
    | some ans =>
      simp only [Option.map_some, PMF.monad_pure_eq_pure, PMF.pure_map]
      exact (CloseTo.refl _).mono bot_le
    | none =>
      simp only [Option.map_none, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
      exact (CloseTo.refl _).mono bot_le
  | false =>
    by_cases hact : cdsEufActive ringW.length req = true
    · exact cdsSimStepIdeal_closeTo_sampleExp_active F n d w ringW hm req hact st
    · have hactF : cdsEufActive ringW.length req = false := Bool.eq_false_iff.mpr hact
      have hact' : ((encRingSignQuery (decoderRingSignQuery.decode req) == req) &&
          decide ((decoderRingSignQuery.decode req).signer < ringW.length)) = false := hactF
      simp only [ROMSignature.wordQuery, OracleComp.interpret_query, cdsSimStepIdeal,
        ringForkStepSampleExp, hact, Bool.false_eq_true, ↓reduceIte, hact', PMF.pure_map]
      exact (CloseTo.refl _).mono bot_le

private lemma cdsEuf_lazy_closeTo_overwrite {d : F.Desc} (w : ℕ)
    (ringW skWords : List (List Bool)) {Q : ℕ}
    (prog : FunctionOracleComp Bool (List Bool × List Bool))
    (hQ : ProbOracleComp.IsQueryBounded prog Q) :
    CloseTo
      (ProbOracleComp.runWith
        (RandomOracle.lazyProgramHandler (PMF.uniformOfFintype (BitString w))
          (cdsEufActive ringW.length) (fun _ _ log => PMF.pure ([], log))
          (cdsAnonSamplePre F d ringW.length) (cdsEufPoint F d ringW)
          (cdsEufFinish F d w ringW skWords))
        (ROMSignature.routeWordProgram (ofFnEmb w) prog) ([], []))
      (ProbOracleComp.runWith
        (RandomOracle.overwriteProgramHandler (PMF.uniformOfFintype (BitString w))
          (cdsEufActive ringW.length) (fun _ _ log => PMF.pure ([], log))
          (cdsAnonSamplePre F d ringW.length) (cdsEufPoint F d ringW)
          (cdsEufFinish F d w ringW skWords))
        (ROMSignature.routeWordProgram (ofFnEmb w) prog) ([], []))
      (((Q * Q + Q.choose 2 : ℕ) : ℝ≥0) * (1 / F.order d : ℝ≥0)) := by
  obtain ⟨hqS, hqH⟩ := isCostBounded_routeWord (ofFnEmb w) hQ
  have hclose := RandomOracle.closeTo_runWith_lazyProgramHandler_overwriteProgramHandler_choose_two
    (PMF.uniformOfFintype (BitString w)) (cdsEufActive ringW.length)
    (fun _ _ log => PMF.pure ([], log)) (cdsAnonSamplePre F d ringW.length)
    (cdsEufPoint F d ringW) (cdsEufFinish F d w ringW skWords)
    (δ := (1 / F.order d : ℝ≥0))
    (fun req hact y => by
      have h := pmf_map_inj_on_fst_le
        (PMF.uniformOfFintype ((Fin ringW.length → ZMod (F.order d)) ×
          (Fin ringW.length → ZMod (F.order d))))
        (fun r p => cdsEufPoint F d ringW req (r, p.1, p.2))
        (fun p r₁ r₂ heq => cdsEufPoint_inj F d ringW req hact p.1 p.2 r₁ r₂ heq) y
      have hprod : ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
          (PMF.uniformOfFintype ((Fin ringW.length → ZMod (F.order d)) ×
            (Fin ringW.length → ZMod (F.order d)))).map fun p =>
            cdsEufPoint F d ringW req (r, p.1, p.2)) =
          (cdsAnonSamplePre F d ringW.length req).map (cdsEufPoint F d ringW req) := by
        rw [cdsAnonSamplePre]
        conv_rhs =>
          rw [← Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
          simp only [PMF.map_comp, Function.comp_def]
      rw [hprod] at h
      simpa [ZMod.card, one_div] using h)
    hqS hqH [] []
  simpa only [List.length_nil, mul_zero, zero_add, ENNReal.coe_mul, ENNReal.coe_natCast] using
    hclose

private noncomputable def cdsVerifyFinishTable (d : F.Desc) (ringW : List (List Bool))
    (width : ℕ) (st : List (List Bool × List Bool) × List (List Bool))
    (msg sigWord : List Bool) : PMF Bool :=
  let pre := cdsVerifyPrecheck F d ringW sigWord
  if !pre.1 || st.2.contains msg then PMF.pure false
  else
    let point := encRingHashInput ⟨ringW, msg, encList encBits pre.2.1⟩
    match st.1.lookup point with
    | some hWord =>
      PMF.pure ((hWord.length == width) &&
        decide (sumMod (F.order d) pre.2.2 == ofBits hWord % F.order d))
    | none =>
      (PMF.uniformOfFintype (BitString width)).map fun h =>
        decide (sumMod (F.order d) pre.2.2 == ofBits (List.ofFn h) % F.order d)

private lemma cdsVerify_wordCacheRunWith_eq_finishTable (d : F.Desc) (w : ℕ)
    (ringW : List (List Bool)) (cache : List (List Bool × BitString w))
    (signed : List (List Bool)) (msg sigWord : List Bool) :
    ((wordCacheRunWith w (cdsRingVerify F d w ringW msg sigWord) cache).bind fun (ok, _) =>
      PMF.pure (ok && !signed.contains msg)) =
      cdsVerifyFinishTable F d ringW w
        (cache.map fun p => (p.1, List.ofFn p.2), signed) msg sigWord := by
  dsimp only [wordCacheRunWith, cdsRingVerify, cdsVerifyFinishTable]
  by_cases hpre : (cdsVerifyPrecheck F d ringW sigWord).1 = true
  · have hnot : (!(cdsVerifyPrecheck F d ringW sigWord).1) = false := by simp [hpre]
    simp only [hnot, Bool.false_eq_true, ↓reduceIte, Bool.false_or, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      PMF.bind_bind, PMF.bind_map, list_lookup_map_snd, memoize]
    by_cases hmem : signed.contains msg = true
    · simp only [hmem, ↓reduceIte, Bool.not_true, Bool.and_false, PMF.bind_const]
    · have hmemF : signed.contains msg = false := Bool.eq_false_iff.mpr hmem
      simp only [hmemF, Bool.not_false, Bool.and_true]
      cases cache.lookup
          (encRingHashInput ⟨ringW, msg,
            encList encBits (cdsVerifyPrecheck F d ringW sigWord).2.1⟩) with
      | some ans =>
        simp [PMF.pure_bind, List.take_of_length_le (by simp : (List.ofFn ans).length ≤ w)]
      | none =>
        simp only [Option.map_none, Prod.map_apply, id_eq, PMF.monad_bind_eq_bind,
          PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, PMF.map, Function.comp_def,
          List.take_of_length_le (by simp : (List.ofFn (_ : BitString w)).length ≤ w)]
        rfl
  · have hpreF : (cdsVerifyPrecheck F d ringW sigWord).1 = false :=
      Bool.eq_false_iff.mpr hpre
    simp [hpreF, ProbOracleComp.runWith_pure]

/-- Discrete-log reduction adversary for the CDS-style ring signature EUF-CMA game, wrapping
`ringForkAdversary` with the CDS fork-index selector and secret-key extractor. -/
noncomputable def cdsForkingAdversary {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w ringSize : ℕ → ℕ) (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) :=
  ringForkAdversary F machine c e keyC keyD w ringSize false
    (fun (d, ringW, width, _aux, out) => cdsForkIdx F d ringW width out)
    (fun (d, ringW, width, _aux, out1, out2) => cdsForkExtract F d ringW width out1 out2)
    n input

private lemma computableInPolyTime_cdsDropIdx :
    ComputableInPolyTime
      (fun p : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
          ((List Bool × List Bool) × RingForkState) => (p.1, p.2.1, p.2.2.1, p.2.2.2.2))
      (encProd F.encDesc (encProd (encList encBits) (encProd encNat
        (encProd (encProd encUnary encUnary)
          (encProd (encProd encBits encBits) encRingForkState)))))
      (encProd F.encDesc (encProd (encList encBits) (encProd encNat
        (encProd (encProd encBits encBits) encRingForkState)))) :=
  (ComputableInPolyTime.fst _ _).prod
    (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).prod
      (((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.snd _ _))).prod
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))))))

private lemma computableInPolyTime_cdsDropExt :
    ComputableInPolyTime
      (fun p : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
          ((List Bool × List Bool) × RingForkState) ×
          ((List Bool × List Bool) × RingForkState) =>
        (p.1, p.2.1, p.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2))
      (encProd F.encDesc (encProd (encList encBits) (encProd encNat
        (encProd (encProd encUnary encUnary)
          (encProd (encProd (encProd encBits encBits) encRingForkState)
            (encProd (encProd encBits encBits) encRingForkState))))))
      (encProd F.encDesc (encProd (encList encBits) (encProd encNat
        (encProd (encProd (encProd encBits encBits) encRingForkState)
          (encProd (encProd encBits encBits) encRingForkState))))) :=
  (ComputableInPolyTime.fst _ _).prod
    (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).prod
      (((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.snd _ _))).prod
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))))))

private lemma computableInPolyTime_cdsForkIdxAux :
    ComputableInPolyTime
      (fun p : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
          ((List Bool × List Bool) × RingForkState) =>
        cdsForkIdx F p.1 p.2.1 p.2.2.1 p.2.2.2.2)
      (encProd F.encDesc (encProd (encList encBits) (encProd encNat
        (encProd (encProd encUnary encUnary)
          (encProd (encProd encBits encBits) encRingForkState)))))
      (encOption encUnary) :=
  ((computableInPolyTime_cdsForkIdx F).comp (computableInPolyTime_cdsDropIdx F)).of_enc_eq
    fun _ => rfl

private lemma computableInPolyTime_cdsForkExtractAux :
    ComputableInPolyTime
      (fun p : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
          ((List Bool × List Bool) × RingForkState) ×
          ((List Bool × List Bool) × RingForkState) =>
        cdsForkExtract F p.1 p.2.1 p.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encProd F.encDesc (encProd (encList encBits) (encProd encNat
        (encProd (encProd encUnary encUnary)
          (encProd (encProd (encProd encBits encBits) encRingForkState)
            (encProd (encProd encBits encBits) encRingForkState))))))
      encBits :=
  ((computableInPolyTime_cdsForkExtract F).comp (computableInPolyTime_cdsDropExt F)).of_enc_eq
    fun _ => rfl

/-- Strict-PPT complexity certificate for `cdsForkingAdversary`. -/
theorem isPPTOn_cdsForkingAdversary {k : ℕ} {Control : Type} [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    {w ringSize : ℕ → ℕ} (hwComp : ComputableInPolyTime w encUnary encUnary)
    (hringComp : ComputableInPolyTime ringSize encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun p => cdsForkingAdversary F machine c e keyC keyD w ringSize p.1 p.2) := by
  unfold cdsForkingAdversary
  exact isPPTOn_ringForkAdversary F machine c e keyC keyD hwComp hringComp false
    (computableInPolyTime_cdsForkIdxAux F) (computableInPolyTime_cdsForkExtractAux F)

private lemma cdsEufStep_real_closeTo_ideal {n : ℕ} {d : F.Desc} {w m Q : ℕ}
    (ringW skWords : List (List Bool)) (hring : ∀ pk ∈ ringW, ∃ x : F.Carrier d, pk = F.encode d x)
    (hlen : ringW.length = m)
    (prog : FunctionOracleComp Bool (List Bool × List Bool))
    (hQ : ProbOracleComp.IsQueryBounded prog Q) :
    CloseTo
      (ProbOracleComp.runWith (ringEufCmaStep F (cdsRingSign F) n d w ringW skWords) prog ([], []))
      (ProbOracleComp.runWith (ringEufCmaStep F (fun _ => cdsRingSignIdeal F) n d w ringW skWords)
        prog ([], []))
      ((Q : ℝ≥0) * (((2 * m + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0))) := by
  subst hlen
  exact closeTo_runWith_of_probQueryBounded _ _
    (fun q s => cdsEufReal_to_ideal_step F n w ringW skWords hring q s) hQ ([], [])

private lemma closeTo_runWith_map_state {σ₁ σ₂ α : Type}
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

private lemma cdsEuf_ideal_replay_closeTo {n : ℕ} {d : F.Desc} {w m Q : ℕ} [NeZero m]
    (ring : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ring i = sks i • F.generator d)
    (prog : FunctionOracleComp Bool (List Bool × List Bool))
    (hQ : ProbOracleComp.IsQueryBounded prog Q) :
    let ringW := List.ofFn fun i => F.encode d (ring i)
    let skWords := List.ofFn fun i => F.encScalar d (sks i)
    let castSt : List (List Bool × BitString w) × List (List Bool) →
        List (List Bool × List Bool) × List (List Bool) :=
      fun st => (st.1.map fun p => (p.1, List.ofFn p.2), st.2)
    CloseTo
      ((ProbOracleComp.runWith (ringEufCmaStep F (fun _ => cdsRingSignIdeal F) n d w ringW skWords)
          prog ([], [])).map fun (a, s) => (a, castSt s))
      (ProbOracleComp.runWith
          (fun q s => ringForkStepSampleExp F false d n w ringW q s)
          prog ([], []))
      (((Q * Q + Q.choose 2 : ℕ) : ℝ≥0) * (1 / F.order d : ℝ≥0) +
        (Q : ℝ≥0) * (((2 * m : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0))) := by
  intro ringW skWords castSt
  rw [cdsEufStep_eq_lazy F n d w ringW skWords prog ([], [])]
  have h1 := (cdsEuf_lazy_closeTo_overwrite F (d := d) w ringW skWords prog hQ).map
    (fun (a, s) => (a, castSt s))
  have hsk : ∀ i : Fin m, skWords.getD i.val [] = F.encScalar d (sks i) := fun i => by
    simp [skWords, List.getD_eq_getElem?_getD]
  have h2 := cdsEufOverwrite_eq_simIdeal F ring skWords sks hkeys hsk
    (ROMSignature.routeWordProgram (ofFnEmb w) prog) ([], [])
  have hlen : ringW.length = m := by simp [ringW]
  have hm : 0 < ringW.length := by rw [hlen]; exact Nat.pos_of_ne_zero (NeZero.ne m)
  let simStep : Bool × List Bool → List (List Bool × BitString w) × List (List Bool) →
      PMF (List Bool × List (List Bool × BitString w) × List (List Bool)) :=
    fun q st => OracleComp.interpret (cdsSimStepIdeal F d w ringW)
      (ROMSignature.wordQuery (ofFnEmb w) q.1 q.2) st
  have hstep : ∀ q st, CloseTo ((simStep q st).map fun (r, s') => (r, castSt s'))
      (ringForkStepSampleExp F false d n w ringW q (castSt st))
      (((2 * ringW.length : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) := fun q st => by
    have hs := cdsSimStepIdeal_closeTo_sampleExp F n d w ringW hm q st
    rw [← ENNReal.coe_mul] at hs
    exact hs
  have h3 := closeTo_runWith_map_state simStep
    (fun q s => ringForkStepSampleExp F false d n w ringW q s)
    castSt (((2 * ringW.length : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) hstep prog hQ ([], [])
  have hroute : ProbOracleComp.runWith (cdsSimStepIdeal F d w ringW)
      (ROMSignature.routeWordProgram (ofFnEmb w) prog) ([], []) =
      ProbOracleComp.runWith simStep prog ([], []) :=
    ROMSignature.run_interpret_routeWordProgram (ofFnEmb w) prog (cdsSimStepIdeal F d w ringW)
      ([], [])
  have h3' : CloseTo
      ((ProbOracleComp.runWith (cdsSimStepIdeal F d w ringW)
          (ROMSignature.routeWordProgram (ofFnEmb w) prog) ([], [])).map
        fun (a, s) => (a, castSt s))
      (ProbOracleComp.runWith (fun q s => ringForkStepSampleExp F false d n w ringW q s)
        prog ([], []))
      ((Q : ℝ≥0) * (((2 * m : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0))) := by
    rw [hroute]
    simpa [hlen, castSt, ENNReal.coe_mul] using h3
  exact h1.trans (h2 ▸ h3')

private lemma cdsEuf_real_replay_le {n : ℕ} {d : F.Desc} {w m Q : ℕ} [NeZero m]
    (ring : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ring i = sks i • F.generator d)
    (prog : FunctionOracleComp Bool (List Bool × List Bool))
    (hQ : ProbOracleComp.IsQueryBounded prog Q) :
    let ringW := List.ofFn fun i => F.encode d (ring i)
    let skWords := List.ofFn fun i => F.encScalar d (sks i)
    CloseTo
      ((ProbOracleComp.runWith (ringEufCmaStep F (cdsRingSign F) n d w ringW skWords)
          prog ([], [])).bind fun ((msg, sig), st) =>
        (wordCacheRunWith w (cdsRingVerify F d w ringW msg sig) st.1).map
          fun (ok, _) => decide (ok = true ∧ msg ∉ st.2))
      ((ProbOracleComp.runWith (fun q s => ringForkStepSampleExp F false d n w ringW q s)
          prog ([], [])).bind fun ((msg, sig), st) =>
        cdsVerifyFinishTable F d ringW w st msg sig)
      ((Q : ℝ≥0) * (((2 * m + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) +
        (((Q * Q + Q.choose 2 : ℕ) : ℝ≥0) * (1 / F.order d : ℝ≥0) +
          (Q : ℝ≥0) * (((2 * m : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)))) := by
  intro ringW skWords
  have hhring : ∀ pk ∈ ringW, ∃ x : F.Carrier d, pk = F.encode d x := fun pk hpk => by
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hpk
    simp only [ringW, List.getElem_ofFn] at heq
    exact ⟨ring ⟨i, by simpa [ringW] using hi⟩, heq.symm⟩
  have hlen : ringW.length = m := by simp [ringW]
  have hreal := CloseTo.bind_left
    (cdsEufStep_real_closeTo_ideal F (n := n) ringW skWords hhring hlen prog hQ)
    (fun ((msg, sig), st) =>
      (wordCacheRunWith w (cdsRingVerify F d w ringW msg sig) st.1).map
        fun (ok, _) => decide (ok = true ∧ msg ∉ st.2))
  let castSt : List (List Bool × BitString w) × List (List Bool) →
      List (List Bool × List Bool) × List (List Bool) :=
    fun st => (st.1.map fun p => (p.1, List.ofFn p.2), st.2)
  have hcast :
      ((ProbOracleComp.runWith (ringEufCmaStep F (fun _ => cdsRingSignIdeal F) n d w ringW skWords)
          prog ([], [])).bind fun ((msg, sig), st) =>
        (wordCacheRunWith w (cdsRingVerify F d w ringW msg sig) st.1).map
          fun (ok, _) => decide (ok = true ∧ msg ∉ st.2)) =
      (((ProbOracleComp.runWith (ringEufCmaStep F (fun _ => cdsRingSignIdeal F) n d w ringW skWords)
          prog ([], [])).map fun (a, s) => (a, castSt s)).bind fun ((msg, sig), st) =>
        cdsVerifyFinishTable F d ringW w st msg sig) := by
    rw [PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun ((msg, sig), st) => ?_)
    exact cdsVerify_wordCacheRunWith_eq_finishTable F d w ringW st.1 st.2 msg sig
  have hideal := CloseTo.bind_left
    (cdsEuf_ideal_replay_closeTo F (n := n) (w := w) ring sks hkeys prog hQ)
    (fun ((msg, sig), st) => cdsVerifyFinishTable F d ringW w st msg sig)
  rw [← hcast] at hideal
  exact hreal.trans hideal

private noncomputable def cdsEufErr (Q m n w0 : ℕ) : ℝ≥0 :=
  (Q : ℝ≥0) * (((2 * m + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) +
    ((Q * Q + Q.choose 2 : ℕ) : ℝ≥0) * (1 / 2 ^ w0 : ℝ≥0) +
    (Q : ℝ≥0) * (((2 * m : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) +
    (2 ^ w0 : ℝ≥0)⁻¹

private lemma negligible_cdsEufErr {w Q m : ℕ → ℕ} (hw : ∀ n, n ≤ w n)
    (hQ : PolynomiallyBounded Q) (hm : PolynomiallyBounded m) :
    Negligible (fun n => cdsEufErr (Q n) (m n) n (w n)) := by
  have hpow : Negligible (fun n => (1 / 2 ^ n : ℝ≥0)) := by
    simpa [one_div, inv_pow] using negligible_geometric (show (1 / 2 : ℝ≥0) < 1 by norm_num)
  have hpowW : Negligible (fun n => (1 / 2 ^ w n : ℝ≥0)) :=
    negligible_of_le hpow fun n => one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.pow_le_pow_right (by omega) (hw n))
  have hch : PolynomiallyBounded (fun n => (Q n).choose 2) :=
    (hQ.mul hQ).mono (Filter.Eventually.of_forall fun n => by
      simpa [Nat.choose_two_right] using
        (Nat.div_le_self (Q n * (Q n - 1)) 2).trans (Nat.mul_le_mul_left (Q n) (Nat.sub_le _ _)))
  have h1 : Negligible (fun n =>
      (Q n : ℝ≥0) * (((2 * m n + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0))) := by
    simpa only [Nat.cast_mul, mul_assoc] using
      negligible_poly_mul
        (hQ.mul (((PolynomiallyBounded.const 2).mul hm).add (PolynomiallyBounded.const 1))) hpow
  have h2 : Negligible (fun n => ((Q n * Q n + (Q n).choose 2 : ℕ) : ℝ≥0) * (1 / 2 ^ w n : ℝ≥0)) :=
    negligible_poly_mul ((hQ.mul hQ).add hch) hpowW
  have h3 : Negligible (fun n => (Q n : ℝ≥0) * (((2 * m n : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0))) := by
    simpa only [Nat.cast_mul, mul_assoc] using
      negligible_poly_mul (hQ.mul ((PolynomiallyBounded.const 2).mul hm)) hpow
  have h4 : Negligible (fun n => (2 ^ w n : ℝ≥0)⁻¹) := by
    simpa [one_div] using hpowW
  exact ((h1.add h2).add h3).add h4

private noncomputable def cdsCheckFinish (d : F.Desc) (ringW : List (List Bool)) (w : ℕ)
    (st : List (List Bool × List Bool) × List (List Bool)) (msg sig : List Bool) : PMF Bool :=
  PMF.pure (cdsVerifyCheck F d ringW w
    { table := st.1, roKeys := [], log := st.2, count := 0, used := 0 } msg sig)

private lemma cdsVerifyCheck_ignore_extra (d : F.Desc) (ringW : List (List Bool)) (w : ℕ)
    (st : RingForkState) (msg sig : List Bool) :
    cdsVerifyCheck F d ringW w
        { table := st.table, roKeys := [], log := st.log, count := 0, used := 0 } msg sig =
      cdsVerifyCheck F d ringW w st msg sig := rfl

private lemma cdsEuf_finishTable_le_check (d : F.Desc) (w : ℕ) (hwq : 2 ^ w ≤ F.order d)
    (ringW : List (List Bool)) (st : List (List Bool × List Bool) × List (List Bool))
    (msg sig : List Bool) :
    cdsVerifyFinishTable F d ringW w st msg sig true ≤
      cdsCheckFinish F d ringW w st msg sig true + (2 ^ w : ENNReal)⁻¹ := by
  dsimp only [cdsVerifyFinishTable, cdsCheckFinish, cdsVerifyCheck]
  cases hpre : (cdsVerifyPrecheck F d ringW sig).1
  · simp
  · cases hmem : st.2.contains msg
    · simp only [Bool.not_true, Bool.false_or, Bool.true_and]
      let point := encRingHashInput ⟨ringW, msg,
        encList encBits (cdsVerifyPrecheck F d ringW sig).2.1⟩
      cases hlk : st.1.lookup point with
      | some hWord =>
        simp only [Option.isSome_some, Option.getD_some, PMF.pure_apply]
        exact le_self_add
      | none =>
        refine le_trans (uniform_ofBits_mod_eq_le (F.order d) w hwq _) le_add_self
    · simp

private lemma cdsCheckFinish_online_le {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w : ℕ → ℕ) (n : ℕ) (d : F.Desc) (ringW : List (List Bool)) (_hm : 0 < ringW.length)
    (items : List RingSimRaw) (coins : List Bool)
    (ans : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n)) :
    let Q := savedCoinBudget c e keyC keyD n
    let raw := ROMSignature.savedWordReplay machine
      (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
      c e keyC keyD (n, encProd F.encDesc (encList encBits) (d, ringW), coins)
    let rw := OracleComp.runWithAnswers (fun _ : Fin (w n) => false)
      ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) false items) raw).run
        ringForkInitState) (List.ofFn ans)
    (cdsCheckFinish F d ringW (w n) (rw.1.2.table, rw.1.2.log) rw.1.1.1 rw.1.1.2) true ≤
      (if (OracleComp.validIndex Q rw.2.length
        (cdsForkIdx F d ringW (w n) rw.1)).isSome = true then (1 : ENNReal) else 0) +
        (2 ^ w n : ENNReal)⁻¹ := by
  intro Q raw rw
  dsimp only [cdsCheckFinish]
  rw [cdsVerifyCheck_ignore_extra]
  by_cases hchk : cdsVerifyCheck F d ringW (w n) rw.1.2 rw.1.1.1 rw.1.1.2 = true
  · have hraw := ROMSignature.isQueryBounded_savedWordReplay machine
      (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
      (fun op word => OracleComp.IsCostBounded.query (op, word))
      c e keyC keyD n (encProd F.encDesc (encList encBits) (d, ringW)) coins
    have hinv : RingForkInv ringW (List.ofFn ans) (fun _ : Fin (w n) => false) rw.1.2 := by
      simpa [rw, raw, ringForkInitState] using
        runWithAnswers_ringForkOracleStep_inv F false d ringW items (List.ofFn ans)
          (fun _ : Fin (w n) => false) hraw ringForkInitState
          (ringForkInv_init ringW (List.ofFn ans) (fun _ : Fin (w n) => false))
    obtain ⟨j, hj, hidx, _, _⟩ := cdsForkIdx_eq_some F hinv hchk
    have hro : rw.1.2.roKeys.reverse = rw.2 := by
      simpa [rw, raw, ringForkInitState] using
        roKeys_reverse_eq_queries F d ringW (w n) false items (List.ofFn ans)
          (fun _ : Fin (w n) => false) raw ringForkInitState
    have hjRw : j < rw.2.length := hro ▸ hj
    have hq : j < Q := hjRw.trans_le
      ((isQueryBounded_ringForkOracleStep F d ringW (w n) false items hraw
        ringForkInitState).length_runWithAnswers_le (fun _ => false) (List.ofFn ans))
    simp [PMF.pure_apply, hchk, hidx, OracleComp.validIndex, hjRw, hq]
  · simp [PMF.pure_apply, hchk]

private lemma cdsEuf_ideal_replay_bind_le {n : ℕ} {d : F.Desc} {w m Q : ℕ} [NeZero m]
    (ring : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ring i = sks i • F.generator d) (hwq : 2 ^ w ≤ F.order d)
    (prog : FunctionOracleComp Bool (List Bool × List Bool))
    (hQ : ProbOracleComp.IsQueryBounded prog Q) :
    let ringW := List.ofFn fun i => F.encode d (ring i)
    let skWords := List.ofFn fun i => F.encScalar d (sks i)
    ((ProbOracleComp.runWith (ringEufCmaStep F (cdsRingSign F) n d w ringW skWords)
        prog ([], [])).bind fun ((msg, sig), st) =>
      (wordCacheRunWith w (cdsRingVerify F d w ringW msg sig) st.1).bind fun (ok, _) =>
        PMF.pure (ok && !st.2.contains msg)) true ≤
      ((ProbOracleComp.runWith (fun q s => ringForkStepSampleExp F false d n w ringW q s)
          prog ([], [])).bind fun ((msg, sig), st) =>
        cdsCheckFinish F d ringW w st msg sig) true +
        (cdsEufErr Q m n w : ENNReal) := by
  intro ringW skWords
  have h1 := cdsEuf_real_replay_le F (n := n) (w := w) ring sks hkeys prog hQ {true}
  simp only [PMF.toOuterMeasure_apply_singleton] at h1
  have heq :
      ((ProbOracleComp.runWith (ringEufCmaStep F (cdsRingSign F) n d w ringW skWords)
          prog ([], [])).bind fun ((msg, sig), st) =>
        (wordCacheRunWith w (cdsRingVerify F d w ringW msg sig) st.1).bind fun (ok, _) =>
          PMF.pure (ok && !st.2.contains msg)) =
      ((ProbOracleComp.runWith (ringEufCmaStep F (cdsRingSign F) n d w ringW skWords)
          prog ([], [])).bind fun ((msg, sig), st) =>
        (wordCacheRunWith w (cdsRingVerify F d w ringW msg sig) st.1).map
          fun (ok, _) => decide (ok = true ∧ msg ∉ st.2)) := by
    refine congrArg (PMF.bind _) (funext fun ((msg, sig), st) => ?_)
    dsimp only
    rw [← PMF.bind_pure_comp]
    refine congrArg (PMF.bind _) (funext fun (ok, _) => ?_)
    cases ok <;> simp
  rw [heq]
  have h2 :
      ((ProbOracleComp.runWith (fun q s => ringForkStepSampleExp F false d n w ringW q s)
          prog ([], [])).bind fun ((msg, sig), st) =>
        cdsVerifyFinishTable F d ringW w st msg sig) true ≤
      ((ProbOracleComp.runWith (fun q s => ringForkStepSampleExp F false d n w ringW q s)
          prog ([], [])).bind fun ((msg, sig), st) =>
        cdsCheckFinish F d ringW w st msg sig) true + (2 ^ w : ENNReal)⁻¹ := by
    rw [PMF.bind_apply, PMF.bind_apply]
    have hterm : ∀ out :
        (List Bool × List Bool) × (List (List Bool × List Bool) × List (List Bool)),
        (ProbOracleComp.runWith (fun q s => ringForkStepSampleExp F false d n w ringW q s)
          prog ([], [])) out * cdsVerifyFinishTable F d ringW w out.2 out.1.1 out.1.2 true ≤
        (ProbOracleComp.runWith (fun q s => ringForkStepSampleExp F false d n w ringW q s)
          prog ([], [])) out *
          (cdsCheckFinish F d ringW w out.2 out.1.1 out.1.2 true + (2 ^ w : ENNReal)⁻¹) :=
      fun out => mul_le_mul_of_nonneg_left
        (cdsEuf_finishTable_le_check F d w hwq ringW out.2 out.1.1 out.1.2) bot_le
    refine (tsum_le_tsum hterm).trans ?_
    simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, le_refl]
  have hqle : ((1 / F.order d : ℝ≥0) : ENNReal) ≤ ((1 / 2 ^ w : ℝ≥0) : ENNReal) := by
    exact_mod_cast one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast hwq : (2 ^ w : ℝ≥0) ≤ F.order d)
  refine (h1.trans (add_le_add h2 le_rfl)).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  calc (2 ^ w : ENNReal)⁻¹ + ((Q : ENNReal) * (((2 * m + 1 : ℕ) : ENNReal) * (1 / 2 ^ n : ℝ≥0)) +
      (((Q * Q + Q.choose 2 : ℕ) : ENNReal) * (1 / F.order d : ℝ≥0) +
        (Q : ENNReal) * (((2 * m : ℕ) : ENNReal) * (1 / 2 ^ n : ℝ≥0))))
      ≤ (2 ^ w : ENNReal)⁻¹ + ((Q : ENNReal) * (((2 * m + 1 : ℕ) : ENNReal) * (1 / 2 ^ n : ℝ≥0)) +
          (((Q * Q + Q.choose 2 : ℕ) : ENNReal) * (1 / 2 ^ w : ℝ≥0) +
            (Q : ENNReal) * (((2 * m : ℕ) : ENNReal) * (1 / 2 ^ n : ℝ≥0)))) := by
        gcongr
    _ = (cdsEufErr Q m n w : ENNReal) := by
      simp only [cdsEufErr, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast,
        ENNReal.coe_inv (by positivity : (2 ^ w : ℝ≥0) ≠ 0),
        ENNReal.coe_pow, ENNReal.coe_ofNat, one_div]
      ring





private lemma cdsFork_onTapes_prep {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w : ℕ → ℕ) (n : ℕ) (d : F.Desc) (ringW : List (List Bool))
    (items : List RingSimRaw) (coins : List Bool) (aux : ℕ × ℕ)
    (h1 h2 : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n))
    (j : Fin (savedCoinBudget c e keyC keyD n))
    (rw1 rw2 : (Option ℕ × ((List Bool × List Bool) × RingForkState)) × List (List Bool))
    (hon : Forking.onTapes (OracleComp.forkingAlgorithm (fun _ => false)
      (savedCoinBudget c e keyC keyD n)
      (ringForkProgram F machine c e keyC keyD w false
        (fun p => cdsForkIdx F p.1 p.2.1 p.2.2.1 p.2.2.2.2) n))
      (d, ringW, items, coins, aux) h1 h2 = some (j, rw1, rw2)) :
    h1 j ≠ h2 j ∧
      cdsVerifyCheck F d ringW (w n) rw1.1.2.2 rw1.1.2.1.1 rw1.1.2.1.2 = true ∧
      cdsVerifyCheck F d ringW (w n) rw2.1.2.2 rw2.1.2.1.1 rw2.1.2.1.2 = true ∧
      rw1.1.2.2.table.lookup (encRingHashInput ⟨ringW, rw1.1.2.1.1,
        encList encBits (cdsVerifyPrecheck F d ringW rw1.1.2.1.2).2.1⟩) =
        some (List.ofFn (h1 j)) ∧
      rw2.1.2.2.table.lookup (encRingHashInput ⟨ringW, rw2.1.2.1.1,
        encList encBits (cdsVerifyPrecheck F d ringW rw2.1.2.1.2).2.1⟩) =
        some (List.ofFn (h2 j)) ∧
      (cdsVerifyPrecheck F d ringW rw1.1.2.1.2).2.1 =
        (cdsVerifyPrecheck F d ringW rw2.1.2.1.2).2.1 := by
  obtain ⟨hne, hidx1, hidx2, hrw1, hrw2, hro1, hro2, hlt1, hlt2, ⟨q, hq1, hq2⟩, _⟩ :=
    forking_onTapes_ringForkProgram_props F machine c e keyC keyD w false
      (fun p => cdsForkIdx F p.1 p.2.1 p.2.2.1 p.2.2.2.2) n d ringW items coins aux h1 h2
      j rw1 rw2 hon
  have hchk1 : cdsVerifyCheck F d ringW (w n) rw1.1.2.2 rw1.1.2.1.1 rw1.1.2.1.2 = true := by
    by_contra hc; simp [cdsForkIdx, hc] at hidx1
  have hchk2 : cdsVerifyCheck F d ringW (w n) rw2.1.2.2 rw2.1.2.1.1 rw2.1.2.1.2 = true := by
    by_contra hc; simp [cdsForkIdx, hc] at hidx2
  have hraw := ROMSignature.isQueryBounded_savedWordReplay machine
    (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
    (fun op word => OracleComp.IsCostBounded.query (op, word))
    c e keyC keyD n (encProd F.encDesc (encList encBits) (d, ringW)) coins
  have hinv1 : RingForkInv ringW (List.ofFn h1) (fun _ => false) rw1.1.2.2 := by
    simpa [hrw1, ringForkInitState] using
      runWithAnswers_ringForkOracleStep_inv F false d ringW items (List.ofFn h1)
        (fun _ => false) hraw ringForkInitState
        (ringForkInv_init ringW (List.ofFn h1) (fun _ => false))
  have hinv2 : RingForkInv ringW (List.ofFn (Forking.splice j h1 h2))
      (fun _ => false) rw2.1.2.2 := by
    simpa [hrw2, ringForkInitState] using
      runWithAnswers_ringForkOracleStep_inv F false d ringW items
        (List.ofFn (Forking.splice j h1 h2)) (fun _ => false) hraw ringForkInitState
        (ringForkInv_init ringW (List.ofFn (Forking.splice j h1 h2)) (fun _ => false))
  obtain ⟨j1, hj1, hidx1', hrev1, hlk1⟩ := cdsForkIdx_eq_some F hinv1 hchk1
  obtain ⟨j2, hj2, hidx2', hrev2, hlk2⟩ := cdsForkIdx_eq_some F hinv2 hchk2
  have hj1Eq : j1 = j.val := Option.some.inj (hidx1'.symm.trans hidx1)
  have hj2Eq : j2 = j.val := Option.some.inj (hidx2'.symm.trans hidx2)
  subst j1 j2
  have hqEq : rw1.1.2.2.roKeys.reverse[j.val]'hj1 = rw2.1.2.2.roKeys.reverse[j.val]'hj2 := by
    have ha : rw1.1.2.2.roKeys.reverse[j.val]? = some q := hro1.symm ▸ hq1
    have hb : rw2.1.2.2.roKeys.reverse[j.val]? = some q := hro2.symm ▸ hq2
    rw [List.getElem?_eq_getElem hj1] at ha
    rw [List.getElem?_eq_getElem hj2] at hb
    exact Option.some.inj (ha.trans hb.symm)
  have hptEq := hrev1.symm.trans (hqEq.trans hrev2)
  have hinj := encRingHashInput.injective hptEq
  have hcom : (cdsVerifyPrecheck F d ringW rw1.1.2.1.2).2.1 =
      (cdsVerifyPrecheck F d ringW rw2.1.2.1.2).2.1 :=
    (encList encBits).injective (congrArg RingHashInput.point hinj)
  have hlk1' : rw1.1.2.2.table.lookup (encRingHashInput ⟨ringW, rw1.1.2.1.1,
      encList encBits (cdsVerifyPrecheck F d ringW rw1.1.2.1.2).2.1⟩) =
      some (List.ofFn (h1 j)) := by
    simpa [List.getD, List.getElem?_eq_getElem (by simp : j.val < (List.ofFn h1).length)] using
      hlk1
  have hlk2' : rw2.1.2.2.table.lookup (encRingHashInput ⟨ringW, rw2.1.2.1.1,
      encList encBits (cdsVerifyPrecheck F d ringW rw2.1.2.1.2).2.1⟩) =
      some (List.ofFn (h2 j)) := by
    simpa [List.getD, List.getElem?_eq_getElem (by simp :
        j.val < (List.ofFn (Forking.splice j h1 h2)).length), Forking.splice] using hlk2
  exact ⟨hne, hchk1, hchk2, hlk1', hlk2', hcom⟩

/-- If the Prime-Order Group Family satisfies `PrimeOrderGroupFamily.DiscreteLog`, then the
word-level CDS-style ring signature scheme is fixed-ring `RingEUFCMA` secure in the random
oracle model (over an honestly sampled `ringKeyGen` ring with no corruption oracle). -/
theorem DiscreteLog.cdsRingEufCma (F : PrimeOrderGroupFamily)
    {setup : ℕ → ProbComp F.Desc} (hsetup : IsPPT F.encDesc (fun n _ => setup n))
    (hDL : F.DiscreteLog (fun n => (setup n).eval))
    {w ringSize : ℕ → ℕ}
    (hwComp : ComputableInPolyTime w encUnary encUnary)
    (hringComp : ComputableInPolyTime ringSize encUnary encUnary)
    (hringPos : ∀ n, 0 < ringSize n)
    (hw : ∀ n, n ≤ w n)
    (hwq : ∀ n, ∀ d ∈ (setup n).eval.support, 2 ^ (w n) ≤ F.order d) :
    RingEUFCMA F (cdsRingSign F) (cdsRingVerify F) setup w ringSize := by
  refine ringEufCma_of_discreteLog_bridge F hsetup hDL hwComp hringComp hringPos hw hwq false
    (cdsRingSign F) (cdsRingVerify F)
    (fun p => cdsForkIdx F p.1 p.2.1 p.2.2.1 p.2.2.2.2)
    (fun p => cdsForkExtract F p.1 p.2.1 p.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    (fun ringW m _aux => cdsForkCoord ringW m) (cdsCheckFinish F) cdsEufErr
    (computableInPolyTime_cdsForkIdxAux F) (computableInPolyTime_cdsForkExtractAux F)
    (fun Q m hQ hm => negligible_cdsEufErr hw hQ hm)
    (fun ring sks hkeys _ hwq0 prog hQ => cdsEuf_ideal_replay_bind_le F ring sks hkeys hwq0 prog hQ)
    (fun machine c e keyC keyD n d ringW hm items coins ans => by
      have hle := cdsCheckFinish_online_le F machine c e keyC keyD w n d ringW hm items coins ans
      dsimp only [ringForkAuxFactor, ringForkAuxSample]
      simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind, Nat.cast_one,
        one_mul, PMF.pure_apply]
      by_cases hv : (OracleComp.validIndex (savedCoinBudget c e keyC keyD n)
          (OracleComp.runWithAnswers (fun _ => false)
            ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) false items)
              (ROMSignature.savedWordReplay machine
                (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
                c e keyC keyD (n, encProd F.encDesc (encList encBits) (d, ringW), coins))).run
              ringForkInitState) (List.ofFn ans)).2.length
          (cdsForkIdx F d ringW (w n)
            (OracleComp.runWithAnswers (fun _ => false)
              ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) false items)
                (ROMSignature.savedWordReplay machine
                  (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
                  c e keyC keyD (n, encProd F.encDesc (encList encBits) (d, ringW), coins))).run
                ringForkInitState) (List.ofFn ans)).1)).isSome = true
      · simp only [hv, ↓reduceIte] at hle ⊢; exact hle
      · simp only [hv, Bool.true_eq_false, ↓reduceIte] at hle ⊢; exact hle)
    (fun machine c e keyC keyD n _ d hd ringW items coins aux h1 h2 j rw1 rw2
        ⟨ring, hring⟩ hon => by
      subst hring
      obtain ⟨hne, hchk1, hchk2, hlk1, hlk2, _⟩ :=
        cdsFork_onTapes_prep F machine c e keyC keyD w n d _ items coins aux h1 h2 j rw1 rw2 hon
      obtain ⟨idx, hfind, hidxLt⟩ :=
        cdsForkCoord_find F (hwq n d hd) ring hne hchk1 hchk2 hlk1 hlk2
      dsimp only [cdsForkCoord]
      rw [hfind]
      simp [hidxLt])
    (fun machine c e keyC keyD n _ d hd α jStar skRest items coins aux h1 h2 j rw1 rw2
        hon hc => by
      let sks : Fin (ringSize n) → ZMod (F.order d) := fun i => if i = jStar then α else skRest i
      let ring : Fin (ringSize n) → F.Carrier d := fun i => sks i • F.generator d
      have hringEq : embedDL F (α • F.generator d) jStar skRest =
          List.ofFn fun i => F.encode d (ring i) := by
        dsimp only [embedDL, ring, sks]
        exact congrArg List.ofFn (funext fun i => by split_ifs <;> rfl)
      rw [hringEq] at hon hc ⊢
      obtain ⟨hne, hchk1, hchk2, hlk1, hlk2, hcom⟩ :=
        cdsFork_onTapes_prep F machine c e keyC keyD w n d _ items coins aux h1 h2 j rw1 rw2 hon
      have hce := (cdsForkCoord_and_extract F (hwq n d hd) ring sks (fun _ => rfl) hne
        hchk1 hchk2 hlk1 hlk2 hcom).2 jStar hc
      simpa [sks] using hce)

end CDSReduction

end CDSForking

/-! ### Homogeneous Schnorr AOS Word-ROM EUF-CMA via Cyclic-Chain Forking -/

section AOSForking

open PrimeOrderGroupFamily Turing.MultiTapeTM Cslib.Probability Cslib.Crypto.Protocols.ROMSignature

variable (F : PrimeOrderGroupFamily)

section AOSForkFns

/-- Canonical structural and scalar precheck for an encoded AOS ring signature. -/
def aosVerifyPrecheckWord (d : F.Desc) (ringW : List (List Bool)) (width : ℕ)
    (sigWord : List Bool) : Bool :=
  let sig := decoderAOSRingSigWord.decode sigWord
  (encAOSRingSigWord sig == sigWord) && !ringW.isEmpty &&
    (sig.resps.length == ringW.length) && (sig.c0.length == width) &&
    (sig.resps.all fun s => isCanonicalScalar (F.order d) s)

/-- One cyclic-chain verification step over an explicit RO table `table`. -/
def aosTableStep (d : F.Desc) (width : ℕ) (ringW : List (List Bool))
    (msg : List Bool) (resps : List (List Bool)) (table : List (List Bool × List Bool))
    (st : Bool × List Bool) (i : ℕ) : Bool × List Bool :=
  let point := encRingHashInput ⟨ringW, msg,
    F.schnorrRecoverCommitBits (d, ringW.getD i [], st.2, resps.getD i [])⟩
  let lk := table.lookup point
  let hWord := lk.getD []
  (st.1 && lk.isSome && (hWord.length == width), takeBitsNat width hWord)

/-- Evaluates the first `k` cyclic-chain steps over `table`, tracking validity and the entering
challenge word. -/
def aosWalkAt (d : F.Desc) (width : ℕ) (ringW : List (List Bool))
    (table : List (List Bool × List Bool)) (msg sigWord : List Bool) (k : ℕ) :
    Bool × List Bool :=
  let sig := decoderAOSRingSigWord.decode sigWord
  (List.range k).foldl (aosTableStep F d width ringW msg sig.resps table) (true, sig.c0)

/-- The `k`-th RO hash input along the AOS cyclic verification chain. -/
def aosPointAt (d : F.Desc) (width : ℕ) (ringW : List (List Bool))
    (table : List (List Bool × List Bool)) (msg sigWord : List Bool) (k : ℕ) : List Bool :=
  let sig := decoderAOSRingSigWord.decode sigWord
  let st := aosWalkAt F d width ringW table msg sigWord k
  encRingHashInput ⟨ringW, msg,
    F.schnorrRecoverCommitBits (d, ringW.getD k [], st.2, sig.resps.getD k [])⟩

/-- Verifies a forged AOS signature against the recorded RO table and signed-message log. -/
def aosVerifyCheck (d : F.Desc) (ringW : List (List Bool)) (width : ℕ)
    (st : RingForkState) (msg sigWord : List Bool) : Bool :=
  let sig := decoderAOSRingSigWord.decode sigWord
  let fin := aosWalkAt F d width ringW st.table msg sigWord ringW.length
  aosVerifyPrecheckWord F d ringW width sigWord && !st.log.contains msg && fin.1 &&
    (fin.2 == sig.c0)

/-- AOS fork-index selector parameterized by guessed ring edge `(k, t) = aux`. -/
def aosForkIdx (d : F.Desc) (ringW : List (List Bool)) (width : ℕ) (aux : ℕ × ℕ)
    (out : (List Bool × List Bool) × RingForkState) : Option ℕ :=
  let m := ringW.length
  let (k, t) := aux
  let ((msg, sigWord), st) := out
  if aosVerifyCheck F d ringW width st msg sigWord && (k < m) &&
      (t < st.roKeys.length) then
    let ptK := aosPointAt F d width ringW st.table msg sigWord k
    if st.roKeys.reverse.getD t [] == ptK then
      let predK := if k == 0 then m - 1 else k - 1
      let ptPred := aosPointAt F d width ringW st.table msg sigWord predK
      match (List.range st.roKeys.length).find? fun i =>
          st.roKeys.reverse.getD i [] == ptPred with
      | some j => if t ≤ j then some j else none
      | none => none
    else none
  else none

/-- AOS discrete-log extractor from two forked transcripts sharing target coordinate `aux.1`. -/
def aosForkExtract (d : F.Desc) (ringW : List (List Bool)) (width : ℕ) (aux : ℕ × ℕ)
    (out1 out2 : (List Bool × List Bool) × RingForkState) : List Bool :=
  let ((msg1, sigW1), st1) := out1
  let ((msg2, sigW2), st2) := out2
  let sig1 := decoderAOSRingSigWord.decode sigW1
  let sig2 := decoderAOSRingSigWord.decode sigW2
  let c1 := (aosWalkAt F d width ringW st1.table msg1 sigW1 aux.1).2
  let c2 := (aosWalkAt F d width ringW st2.table msg2 sigW2 aux.1).2
  (extractNat (F.order d)
    (ofBits c1) (ofBits (sig1.resps.getD aux.1 []))
    (ofBits c2) (ofBits (sig2.resps.getD aux.1 []))).bits

/-- Recovers the target ring coordinate `Fin m` from the sampled auxiliary index `aux.1`. -/
def aosForkCoord (_ringW : List (List Bool)) (m : ℕ) (aux : ℕ × ℕ)
    (_out1 _out2 : (List Bool × List Bool) × RingForkState) : Option (Fin m) :=
  if hm : aux.1 < m then some ⟨aux.1, hm⟩ else none

/-- Discrete-log reduction adversary for the homogeneous Schnorr AOS ring signature EUF-CMA game. -/
noncomputable def aosForkingAdversary {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w ringSize : ℕ → ℕ) (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) :=
  ringForkAdversary F machine c e keyC keyD w ringSize true
    (fun (d, ringW, width, aux, out) => aosForkIdx F d ringW width aux out)
    (fun (d, ringW, width, aux, out1, out2) => aosForkExtract F d ringW width aux out1 out2)
    n input

private abbrev AOSWalkIn (F : PrimeOrderGroupFamily) :=
  F.Desc × ℕ × List (List Bool) × List (List Bool × List Bool) × List Bool × List Bool × ℕ

private abbrev encAOSWalkIn (F : PrimeOrderGroupFamily) : AOSWalkIn F ↪ List Bool :=
  encProd F.encDesc (encProd encNat (encProd (encList encBits)
    (encProd (encList (encProd encBits encBits)) (encProd encBits (encProd encBits encUnary)))))

private lemma computableInPolyTime_aosVerifyPrecheckWord :
    ComputableInPolyTime
      (fun p : F.Desc × List (List Bool) × ℕ × List Bool =>
        aosVerifyPrecheckWord F p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd F.encDesc (encProd (encList encBits) (encProd encNat encBits))) encBool := by
  let encIn := encProd F.encDesc (encProd (encList encBits) (encProd encNat encBits))
  have hd : ComputableInPolyTime (fun p => p.1) encIn F.encDesc := ComputableInPolyTime.fst _ _
  have hr : ComputableInPolyTime (fun p => p.2.1) encIn (encList encBits) := by fun_prop
  have hw : ComputableInPolyTime (fun p => p.2.2.1) encIn encNat := by fun_prop
  have hsigW : ComputableInPolyTime (fun p => p.2.2.2) encIn encBits := by fun_prop
  have hdec := decoderAOSRingSigWord.computableInPolyTime.comp hsigW
  have hc0Len : ComputableInPolyTime
      (fun p => (decoderAOSRingSigWord.decode p.2.2.2).c0.length) encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.length_bits.comp (by have _ := hdec; fun_prop))
  have hrLen : ComputableInPolyTime
      (fun p => (decoderAOSRingSigWord.decode p.2.2.2).resps.length) encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encBits).comp (by have _ := hdec; fun_prop))
  have hringLen : ComputableInPolyTime (fun p => p.2.1.length) encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.length_list encBits).comp hr)
  have hencSig : ComputableInPolyTime
      (fun p => encAOSRingSigWord (decoderAOSRingSigWord.decode p.2.2.2)) encIn encBits :=
    ComputableInPolyTime.encoding_comp hdec
  have hresps : ComputableInPolyTime
      (fun p => (decoderAOSRingSigWord.decode p.2.2.2).resps) encIn (encList encBits) := by
    have _ := hdec; fun_prop
  have hall : ComputableInPolyTime
      (fun p => (decoderAOSRingSigWord.decode p.2.2.2).resps.all fun s =>
        isCanonicalScalar (F.order p.1) s) encIn encBool := by
    refine ComputableInPolyTime.allWithInput hresps ?_
    have _ := F.computableInPolyTime_order_comp (hd.comp (ComputableInPolyTime.fst encIn encBits))
    have _ := ComputableInPolyTime.snd encIn encBits
    fun_prop
  have h1 : ComputableInPolyTime
      (fun p => encAOSRingSigWord (decoderAOSRingSigWord.decode p.2.2.2) == p.2.2.2)
      encIn encBool := hencSig.beq hsigW
  have h2 : ComputableInPolyTime (fun p => !p.2.1.isEmpty) encIn encBool := by
    have _ := hr; fun_prop
  have h3 := hrLen.beq hringLen
  have h4 := hc0Len.beq hw
  have hAnd : ComputableInPolyTime (fun q : Bool × Bool => q.1 && q.2)
      (encProd encBool encBool) encBool := by fun_prop
  exact hAnd.comp ((hAnd.comp ((hAnd.comp ((hAnd.comp (h1.prod h2)).prod h3)).prod h4)).prod hall)

private lemma computableInPolyTime_aosTableStep :
    ComputableInPolyTime
      (fun p : ((F.Desc × ℕ × List (List Bool) × List Bool × List (List Bool) ×
          List (List Bool × List Bool)) × (Bool × List Bool)) × ℕ =>
        aosTableStep F p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2.1 p.1.1.2.2.2.2.1
          p.1.1.2.2.2.2.2 p.1.2 p.2)
      (encProd (encProd (encProd F.encDesc (encProd encNat (encProd (encList encBits)
        (encProd encBits (encProd (encList encBits) (encList (encProd encBits encBits)))))))
        (encProd encBool encBits)) encUnary)
      (encProd encBool encBits) := by
  let encP := encProd F.encDesc (encProd encNat (encProd (encList encBits)
    (encProd encBits (encProd (encList encBits) (encList (encProd encBits encBits))))))
  let encIn := encProd (encProd encP (encProd encBool encBits)) encUnary
  have hp1 : ComputableInPolyTime (fun p => p.1.1) encIn encP := by fun_prop
  have hst : ComputableInPolyTime (fun p => p.1.2) encIn (encProd encBool encBits) := by fun_prop
  have hi : ComputableInPolyTime (fun p => p.2) encIn encUnary := by fun_prop
  have hpk := ComputableInPolyTime.listGetDWithInput
    (by have _ := hp1; fun_prop : ComputableInPolyTime (fun p => p.1.1.2.2.1) encIn
      (encList encBits)) hi []
  have hresp := ComputableInPolyTime.listGetDWithInput
    (by have _ := hp1; fun_prop : ComputableInPolyTime (fun p => p.1.1.2.2.2.2.1) encIn
      (encList encBits)) hi []
  have hpt : ComputableInPolyTime
      (fun p => encRingHashInput ⟨p.1.1.2.2.1, p.1.1.2.2.2.1,
        F.schnorrRecoverCommitBits (p.1.1.1, p.1.1.2.2.1.getD p.2 [], p.1.2.2,
          p.1.1.2.2.2.2.1.getD p.2 [])⟩) encIn encBits := by
    have _ := hp1; have _ := hst; have _ := hpk; have _ := hresp; fun_prop
  have hlk := ComputableInPolyTime.listLookup_with
    (by have _ := hp1; fun_prop : ComputableInPolyTime (fun p => p.1.1.2.2.2.2.2) encIn
      (encList (encProd encBits encBits))) hpt
  have hhWord : ComputableInPolyTime
      (fun p => (p.1.1.2.2.2.2.2.lookup (encRingHashInput ⟨p.1.1.2.2.1, p.1.1.2.2.2.1,
        F.schnorrRecoverCommitBits (p.1.1.1, p.1.1.2.2.1.getD p.2 [], p.1.2.2,
          p.1.1.2.2.2.2.1.getD p.2 [])⟩)).getD []) encIn encBits := by
    have _ := hlk; fun_prop
  have hhLen : ComputableInPolyTime
      (fun p => ((p.1.1.2.2.2.2.2.lookup (encRingHashInput ⟨p.1.1.2.2.1, p.1.1.2.2.2.1,
        F.schnorrRecoverCommitBits (p.1.1.1, p.1.1.2.2.1.getD p.2 [], p.1.2.2,
          p.1.1.2.2.2.2.1.getD p.2 [])⟩)).getD []).length) encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.length_bits.comp hhWord)
  have hw : ComputableInPolyTime (fun p => p.1.1.2.1) encIn encNat := by
    have _ := hp1; fun_prop
  have htake := computableInPolyTime_takeBitsNat.comp (hw.prod hhWord)
  have hsome : ComputableInPolyTime
      (fun p => (p.1.1.2.2.2.2.2.lookup (encRingHashInput ⟨p.1.1.2.2.1, p.1.1.2.2.2.1,
        F.schnorrRecoverCommitBits (p.1.1.1, p.1.1.2.2.1.getD p.2 [], p.1.2.2,
          p.1.1.2.2.2.2.1.getD p.2 [])⟩)).isSome) encIn encBool := by
    have _ := hlk; fun_prop
  have hAnd : ComputableInPolyTime (fun q : Bool × Bool => q.1 && q.2)
      (encProd encBool encBool) encBool := by fun_prop
  exact (hAnd.comp ((hAnd.comp (((ComputableInPolyTime.fst _ _).comp hst).prod hsome)).prod
    (hhLen.beq hw))).prod htake

private lemma aosTableStep_len_le {d : F.Desc} {width : ℕ} {ringW : List (List Bool)}
    {msg : List Bool} {resps : List (List Bool)} {table : List (List Bool × List Bool)}
    (st : Bool × List Bool) (i : ℕ) :
    (aosTableStep F d width ringW msg resps table st i).2.length ≤
      (encList (encProd encBits encBits) table).length := by
  dsimp only [aosTableStep]
  let pt := encRingHashInput ⟨ringW, msg,
    F.schnorrRecoverCommitBits (d, ringW.getD i [], st.2, resps.getD i [])⟩
  have ht : (takeBitsNat width ((table.lookup pt).getD [])).length ≤
      ((table.lookup pt).getD []).length := by simp [takeBitsNat_eq]
  refine ht.trans ?_
  cases hlk : table.lookup pt with
  | none => simp
  | some v =>
    have hmem : (pt, v) ∈ table := by
      clear ht
      induction table with
      | nil => simp at hlk
      | cons hd tl ih =>
        rcases hd with ⟨a, b⟩
        by_cases ha : pt == a
        · simp only [List.lookup_cons, ha, Option.some.injEq] at hlk
          subst hlk; simp [beq_iff_eq.mp ha]
        · have hb : (pt == a) = false := Bool.eq_false_iff.mpr ha
          simp only [List.lookup_cons, hb] at hlk
          exact List.mem_cons_of_mem _ (ih hlk)
    have hle := length_le_encList_of_mem (encProd encBits encBits) hmem
    have hv : v.length ≤ (encProd encBits encBits (pt, v)).length := by enc_len
    exact hv.trans hle

private lemma computableInPolyTime_aosWalkAt :
    ComputableInPolyTime
      (fun p : AOSWalkIn F =>
        aosWalkAt F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
      (encAOSWalkIn F) (encProd encBool encBits) := by
  let encP := encProd F.encDesc (encProd encNat (encProd (encList encBits) (encProd encBits
    (encProd (encList encBits) (encList (encProd encBits encBits))))))
  have hdec : ComputableInPolyTime
      (fun p : AOSWalkIn F => decoderAOSRingSigWord.decode p.2.2.2.2.2.1)
      (encAOSWalkIn F) encAOSRingSigWord :=
    decoderAOSRingSigWord.computableInPolyTime.comp (by fun_prop)
  have htbl : ComputableInPolyTime (fun p : AOSWalkIn F => p.2.2.2.1)
      (encAOSWalkIn F) (encList (encProd encBits encBits)) := by fun_prop
  have hinit : ComputableInPolyTime
      (fun p : AOSWalkIn F => (true, (decoderAOSRingSigWord.decode p.2.2.2.2.2.1).c0))
      (encAOSWalkIn F) (encProd encBool encBits) := by have _ := hdec; fun_prop
  have hbd := (hinit.polyBounded_length.add
    ((PolyBounded.const 2).mul htbl.polyBounded_length)).add (PolyBounded.const 20)
  unfold aosWalkAt
  refine ComputableInPolyTime.foldlWith_inv (encP := encP) (encA := encUnary)
    (encL := encList encUnary)
    (par := fun p : AOSWalkIn F => (p.1, p.2.1, p.2.2.1, p.2.2.2.2.1,
      (decoderAOSRingSigWord.decode p.2.2.2.2.2.1).resps, p.2.2.2.1))
    (list := fun p : AOSWalkIn F => List.range p.2.2.2.2.2.2)
    (init := fun p : AOSWalkIn F => (true, (decoderAOSRingSigWord.decode p.2.2.2.2.2.1).c0))
    (step := fun q acc i => aosTableStep F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2
      acc i)
    (by have _ := hdec; fun_prop) (ComputableInPolyTime.range.comp (by fun_prop)) hinit
    (computableInPolyTime_aosTableStep F)
    (fun p acc => acc.2.length ≤
      (decoderAOSRingSigWord.decode p.2.2.2.2.2.1).c0.length +
        (encList (encProd encBits encBits) p.2.2.2.1).length)
    (fun p => Nat.le_add_right _ _)
    (fun p acc _ _ _ => (aosTableStep_len_le F acc _).trans (Nat.le_add_left _ _))
    hbd fun p acc hinv => ?_
  simp only [length_encProd, encBool_apply, encBits_apply, List.length_cons,
    List.length_nil] at hinv ⊢
  omega

private lemma computableInPolyTime_aosPointAt :
    ComputableInPolyTime
      (fun p : AOSWalkIn F =>
        aosPointAt F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
      (encAOSWalkIn F) encBits := by
  have hdec : ComputableInPolyTime
      (fun p : AOSWalkIn F => decoderAOSRingSigWord.decode p.2.2.2.2.2.1)
      (encAOSWalkIn F) encAOSRingSigWord :=
    decoderAOSRingSigWord.computableInPolyTime.comp (by fun_prop)
  have hwalk := computableInPolyTime_aosWalkAt F
  have hpk := ComputableInPolyTime.listGetDWithInput
    (by fun_prop : ComputableInPolyTime (fun p : AOSWalkIn F => p.2.2.1) (encAOSWalkIn F)
      (encList encBits))
    (by fun_prop : ComputableInPolyTime (fun p : AOSWalkIn F => p.2.2.2.2.2.2) (encAOSWalkIn F)
      encUnary) []
  have hresp := ComputableInPolyTime.listGetDWithInput
    (by have _ := hdec; fun_prop : ComputableInPolyTime
      (fun p : AOSWalkIn F => (decoderAOSRingSigWord.decode p.2.2.2.2.2.1).resps)
      (encAOSWalkIn F) (encList encBits))
    (by fun_prop : ComputableInPolyTime (fun p : AOSWalkIn F => p.2.2.2.2.2.2) (encAOSWalkIn F)
      encUnary) []
  have _ := hwalk; have _ := hpk; have _ := hresp
  unfold aosPointAt; fun_prop

private lemma computableInPolyTime_aosVerifyCheck :
    ComputableInPolyTime
      (fun p : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
          ((List Bool × List Bool) × RingForkState) =>
        aosVerifyCheck F p.1 p.2.1 p.2.2.1 p.2.2.2.2.2 p.2.2.2.2.1.1 p.2.2.2.2.1.2)
      (encProd F.encDesc (encProd (encList encBits) (encProd encNat
        (encProd (encProd encUnary encUnary)
          (encProd (encProd encBits encBits) encRingForkState))))) encBool := by
  let encIn := encProd F.encDesc (encProd (encList encBits) (encProd encNat
    (encProd (encProd encUnary encUnary)
      (encProd (encProd encBits encBits) encRingForkState))))
  have hd : ComputableInPolyTime (fun p => p.1) encIn F.encDesc := ComputableInPolyTime.fst _ _
  have hp2 := ComputableInPolyTime.snd F.encDesc
    (encProd (encList encBits) (encProd encNat (encProd (encProd encUnary encUnary)
      (encProd (encProd encBits encBits) encRingForkState))))
  have hr : ComputableInPolyTime (fun p => p.2.1) encIn (encList encBits) :=
    (ComputableInPolyTime.fst _ _).comp hp2
  have hp22 := (ComputableInPolyTime.snd _ _).comp hp2
  have hw : ComputableInPolyTime (fun p => p.2.2.1) encIn encNat :=
    (ComputableInPolyTime.fst _ _).comp hp22
  have hp2222 := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hp22)
  have hmsg : ComputableInPolyTime (fun p => p.2.2.2.2.1.1) encIn encBits :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hp2222)
  have hsig : ComputableInPolyTime (fun p => p.2.2.2.2.1.2) encIn encBits :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hp2222)
  have hst : ComputableInPolyTime (fun p => p.2.2.2.2.2) encIn encRingForkState :=
    (ComputableInPolyTime.snd _ _).comp hp2222
  have htbl : ComputableInPolyTime (fun p => p.2.2.2.2.2.table) encIn
      (encList (encProd encBits encBits)) := by have _ := hst; fun_prop
  have hlog : ComputableInPolyTime (fun p => p.2.2.2.2.2.log) encIn (encList encBits) := by
    have _ := hst; fun_prop
  have hlen : ComputableInPolyTime (fun p => p.2.1.length) encIn encUnary :=
    (ComputableInPolyTime.length_list encBits).comp hr
  have hpre := (computableInPolyTime_aosVerifyPrecheckWord F).comp
    (hd.prod (hr.prod (hw.prod hsig)))
  have hwalk := (computableInPolyTime_aosWalkAt F).comp
    (hd.prod (hw.prod (hr.prod (htbl.prod (hmsg.prod (hsig.prod hlen))))))
  have hdec := decoderAOSRingSigWord.computableInPolyTime.comp hsig
  have hc0 : ComputableInPolyTime (fun p => (decoderAOSRingSigWord.decode p.2.2.2.2.1.2).c0)
      encIn encBits := by have _ := hdec; fun_prop
  have hlogc : ComputableInPolyTime (fun p => !p.2.2.2.2.2.log.contains p.2.2.2.2.1.1)
      encIn encBool := by have _ := hlog; have _ := hmsg; fun_prop
  have hfin1 : ComputableInPolyTime
      (fun p => (aosWalkAt F p.1 p.2.2.1 p.2.1 p.2.2.2.2.2.table p.2.2.2.2.1.1
        p.2.2.2.2.1.2 p.2.1.length).1) encIn encBool :=
    (ComputableInPolyTime.fst _ _).comp hwalk
  have hfin2 : ComputableInPolyTime
      (fun p => (aosWalkAt F p.1 p.2.2.1 p.2.1 p.2.2.2.2.2.table p.2.2.2.2.1.1
        p.2.2.2.2.1.2 p.2.1.length).2) encIn encBits :=
    (ComputableInPolyTime.snd _ _).comp hwalk
  have hAnd : ComputableInPolyTime (fun q : Bool × Bool => q.1 && q.2)
      (encProd encBool encBool) encBool := by fun_prop
  exact hAnd.comp ((hAnd.comp ((hAnd.comp (hpre.prod hlogc)).prod hfin1)).prod (hfin2.beq hc0))

private lemma computableInPolyTime_aosForkPredFind :
    ComputableInPolyTime
      (fun p : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
          ((List Bool × List Bool) × RingForkState) =>
        match (List.range p.2.2.2.2.2.roKeys.length).find? (fun i =>
            p.2.2.2.2.2.roKeys.reverse.getD i [] ==
              aosPointAt F p.1 p.2.2.1 p.2.1 p.2.2.2.2.2.table p.2.2.2.2.1.1 p.2.2.2.2.1.2
                (if p.2.2.2.1.1 == 0 then p.2.1.length - 1 else p.2.2.2.1.1 - 1)) with
          | some j => if p.2.2.2.1.2 ≤ j then some j else none
          | none => none)
      (encProd F.encDesc (encProd (encList encBits) (encProd encNat
        (encProd (encProd encUnary encUnary)
          (encProd (encProd encBits encBits) encRingForkState))))) (encOption encUnary) := by
  let encIn := encProd F.encDesc (encProd (encList encBits) (encProd encNat
    (encProd (encProd encUnary encUnary)
      (encProd (encProd encBits encBits) encRingForkState))))
  have hr : ComputableInPolyTime (fun p => p.2.1) encIn (encList encBits) := by fun_prop
  have hk : ComputableInPolyTime (fun p => p.2.2.2.1.1) encIn encUnary := by fun_prop
  have hmU := (ComputableInPolyTime.length_list encBits).comp hr
  have hpredIdx : ComputableInPolyTime
      (fun p => if p.2.2.2.1.1 == 0 then p.2.1.length - 1 else p.2.2.2.1.1 - 1)
      encIn encUnary :=
    ComputableInPolyTime.ite (hk.beq (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.unary_sub' hmU (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.unary_sub' hk (ComputableInPolyTime.const 1))
  have hptPred := (computableInPolyTime_aosPointAt F).comp
    (by have _ := hpredIdx; fun_prop : ComputableInPolyTime
      (fun p => (p.1, p.2.2.1, p.2.1, p.2.2.2.2.2.table, p.2.2.2.2.1.1, p.2.2.2.2.1.2,
        if p.2.2.2.1.1 == 0 then p.2.1.length - 1 else p.2.2.2.1.1 - 1)) encIn (encAOSWalkIn F))
  have hrange : ComputableInPolyTime (fun p => List.range p.2.2.2.2.2.roKeys.length)
      encIn (encList encUnary) := ComputableInPolyTime.range.comp (by fun_prop)
  have hrev1 : ComputableInPolyTime (fun q : _ × ℕ => q.1.2.2.2.2.2.roKeys.reverse)
      (encProd encIn encUnary) (encList encBits) := by fun_prop
  have hgetI := ComputableInPolyTime.listGetDWithInput hrev1
    (ComputableInPolyTime.snd encIn encUnary) []
  have htest := ((by fun_prop : ComputableInPolyTime (fun q : List Bool × List Bool => q.1 == q.2)
    (encProd encBits encBits) encBool).comp
    (hgetI.prod (hptPred.comp (ComputableInPolyTime.fst _ _)))).of_enc_eq (encD := encBool)
    (fun _ => rfl)
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun p i => p.2.2.2.2.2.roKeys.reverse.getD i [] ==
      aosPointAt F p.1 p.2.2.1 p.2.1 p.2.2.2.2.2.table p.2.2.2.2.1.1 p.2.2.2.2.1.2
        (if p.2.2.2.1.1 == 0 then p.2.1.length - 1 else p.2.2.2.1.1 - 1)) hrange htest
  have hbody : ComputableInPolyTime
      (fun q : (F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
          ((List Bool × List Bool) × RingForkState)) × ℕ =>
        if q.1.2.2.2.1.2 ≤ q.2 then some q.2 else none)
      (encProd encIn encUnary) (encOption encUnary) :=
    (ComputableInPolyTime.ite
      (ComputableInPolyTime.unary_le'
        (by fun_prop : ComputableInPolyTime (fun q : _ × ℕ => q.1.2.2.2.1.2)
          (encProd encIn encUnary) encUnary)
        (ComputableInPolyTime.snd encIn encUnary))
      ((ComputableInPolyTime.optionSome encUnary).comp (ComputableInPolyTime.snd encIn encUnary))
      (ComputableInPolyTime.const none)).of_enc_eq fun q => by
        dsimp only [Function.comp_apply]
        by_cases h : q.1.2.2.2.1.2 ≤ q.2 <;> simp [h]
  exact (ComputableInPolyTime.optionElimWithInput hfind (ComputableInPolyTime.const none)
    hbody).of_enc_eq (encD := encOption encUnary)
    fun p => by cases (List.range p.2.2.2.2.2.roKeys.length).find? _ <;> rfl

private lemma computableInPolyTime_aosForkIdx :
    ComputableInPolyTime
      (fun p : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
          ((List Bool × List Bool) × RingForkState) =>
        aosForkIdx F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd F.encDesc (encProd (encList encBits) (encProd encNat
        (encProd (encProd encUnary encUnary)
          (encProd (encProd encBits encBits) encRingForkState))))) (encOption encUnary) := by
  let encIn := encProd F.encDesc (encProd (encList encBits) (encProd encNat
    (encProd (encProd encUnary encUnary)
      (encProd (encProd encBits encBits) encRingForkState))))
  have hchk := computableInPolyTime_aosVerifyCheck F
  have hr : ComputableInPolyTime (fun p => p.2.1) encIn (encList encBits) := by fun_prop
  have hk : ComputableInPolyTime (fun p => p.2.2.2.1.1) encIn encUnary := by fun_prop
  have ht : ComputableInPolyTime (fun p => p.2.2.2.1.2) encIn encUnary := by fun_prop
  have hptK := (computableInPolyTime_aosPointAt F).comp
    (by fun_prop : ComputableInPolyTime
      (fun p => (p.1, p.2.2.1, p.2.1, p.2.2.2.2.2.table, p.2.2.2.2.1.1, p.2.2.2.2.1.2,
        p.2.2.2.1.1)) encIn (encAOSWalkIn F))
  have hmU := (ComputableInPolyTime.length_list encBits).comp hr
  have hgetT := ComputableInPolyTime.listGetDWithInput
    (by fun_prop : ComputableInPolyTime (fun p => p.2.2.2.2.2.roKeys.reverse) encIn
      (encList encBits)) ht []
  have hres := computableInPolyTime_aosForkPredFind F
  have hAnd : ComputableInPolyTime (fun q : Bool × Bool => q.1 && q.2)
      (encProd encBool encBool) encBool := by fun_prop
  have hroLen : ComputableInPolyTime (fun p => p.2.2.2.2.2.roKeys.length) encIn encUnary := by
    fun_prop
  have hcond1 := hAnd.comp ((hAnd.comp (hchk.prod (ComputableInPolyTime.unary_lt' hk hmU))).prod
    (ComputableInPolyTime.unary_lt' ht hroLen))
  have hmain := ComputableInPolyTime.ite hcond1
    (ComputableInPolyTime.ite (hgetT.beq hptK) hres (ComputableInPolyTime.const none))
    (ComputableInPolyTime.const none)
  exact hmain.of_enc_eq fun p => by dsimp only [aosForkIdx]; rfl

private lemma computableInPolyTime_aosForkExtract :
    ComputableInPolyTime
      (fun p : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
          ((List Bool × List Bool) × RingForkState) ×
          ((List Bool × List Bool) × RingForkState) =>
        aosForkExtract F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encProd F.encDesc (encProd (encList encBits) (encProd encNat
        (encProd (encProd encUnary encUnary)
          (encProd (encProd (encProd encBits encBits) encRingForkState)
            (encProd (encProd encBits encBits) encRingForkState)))))) encBits := by
  let encIn := encProd F.encDesc (encProd (encList encBits) (encProd encNat
    (encProd (encProd encUnary encUnary)
      (encProd (encProd (encProd encBits encBits) encRingForkState)
        (encProd (encProd encBits encBits) encRingForkState)))))
  have hd : ComputableInPolyTime (fun p => p.1) encIn F.encDesc := ComputableInPolyTime.fst _ _
  have hp2 := ComputableInPolyTime.snd F.encDesc
    (encProd (encList encBits) (encProd encNat (encProd (encProd encUnary encUnary)
      (encProd (encProd (encProd encBits encBits) encRingForkState)
        (encProd (encProd encBits encBits) encRingForkState)))))
  have hr : ComputableInPolyTime (fun p => p.2.1) encIn (encList encBits) :=
    (ComputableInPolyTime.fst _ _).comp hp2
  have hp22 := (ComputableInPolyTime.snd _ _).comp hp2
  have hw : ComputableInPolyTime (fun p => p.2.2.1) encIn encNat :=
    (ComputableInPolyTime.fst _ _).comp hp22
  have hp222 := (ComputableInPolyTime.snd _ _).comp hp22
  have hk : ComputableInPolyTime (fun p => p.2.2.2.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hp222)
  have hpOut := (ComputableInPolyTime.snd _ _).comp hp222
  have ho1 := (ComputableInPolyTime.fst _ _).comp hpOut
  have ho2 := (ComputableInPolyTime.snd _ _).comp hpOut
  have hm1 : ComputableInPolyTime (fun p => p.2.2.2.2.1.1.1) encIn encBits :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp ho1)
  have hsig1W : ComputableInPolyTime (fun p => p.2.2.2.2.1.1.2) encIn encBits :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp ho1)
  have hst1 : ComputableInPolyTime (fun p => p.2.2.2.2.1.2.table) encIn
      (encList (encProd encBits encBits)) := by
    have _ := (ComputableInPolyTime.snd _ _).comp ho1; fun_prop
  have hm2 : ComputableInPolyTime (fun p => p.2.2.2.2.2.1.1) encIn encBits :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp ho2)
  have hsig2W : ComputableInPolyTime (fun p => p.2.2.2.2.2.1.2) encIn encBits :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp ho2)
  have hst2 : ComputableInPolyTime (fun p => p.2.2.2.2.2.2.table) encIn
      (encList (encProd encBits encBits)) := by
    have _ := (ComputableInPolyTime.snd _ _).comp ho2; fun_prop
  have hs1 := decoderAOSRingSigWord.computableInPolyTime.comp hsig1W
  have hs2 := decoderAOSRingSigWord.computableInPolyTime.comp hsig2W
  have hw1 := (computableInPolyTime_aosWalkAt F).comp
    (hd.prod (hw.prod (hr.prod (hst1.prod (hm1.prod (hsig1W.prod hk))))))
  have hw2 := (computableInPolyTime_aosWalkAt F).comp
    (hd.prod (hw.prod (hr.prod (hst2.prod (hm2.prod (hsig2W.prod hk))))))
  have hc1 := ComputableInPolyTime.bitsToNat.comp ((ComputableInPolyTime.snd _ _).comp hw1)
  have hc2 := ComputableInPolyTime.bitsToNat.comp ((ComputableInPolyTime.snd _ _).comp hw2)
  have hz1 := ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.listGetDWithInput
    (by have _ := hs1; fun_prop : ComputableInPolyTime
      (fun p => (decoderAOSRingSigWord.decode p.2.2.2.2.1.1.2).resps) encIn (encList encBits))
    hk [])
  have hz2 := ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.listGetDWithInput
    (by have _ := hs2; fun_prop : ComputableInPolyTime
      (fun p => (decoderAOSRingSigWord.decode p.2.2.2.2.2.1.2).resps) encIn (encList encBits))
    hk [])
  exact (ComputableInPolyTime.of_eq (f := Nat.bits) (encIn := encNat) (encOut := encBits)
    (fun _ => rfl)).comp (computableInPolyTime_extractNat hd hc1 hz1 hc2 hz2)

/-- Strict-PPT complexity certificate for `aosForkingAdversary`. -/
theorem isPPTOn_aosForkingAdversary {k : ℕ} {Control : Type} [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    {w ringSize : ℕ → ℕ} (hwComp : ComputableInPolyTime w encUnary encUnary)
    (hringComp : ComputableInPolyTime ringSize encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun p => aosForkingAdversary F machine c e keyC keyD w ringSize p.1 p.2) := by
  unfold aosForkingAdversary
  exact isPPTOn_ringForkAdversary F machine c e keyC keyD hwComp hringComp true
    (computableInPolyTime_aosForkIdx F) (computableInPolyTime_aosForkExtract F)

end AOSForkFns

section AOSExtract

private lemma aosWalkAt_succ {d : F.Desc} {width : ℕ} {ringW : List (List Bool)}
    {table : List (List Bool × List Bool)} {msg sigWord : List Bool} (k : ℕ) :
    aosWalkAt F d width ringW table msg sigWord (k + 1) =
      aosTableStep F d width ringW msg (decoderAOSRingSigWord.decode sigWord).resps table
        (aosWalkAt F d width ringW table msg sigWord k) k := by
  simp [aosWalkAt, List.range_succ]

private lemma aosWalkAt_fst_le {d : F.Desc} {width : ℕ} {ringW : List (List Bool)}
    {table : List (List Bool × List Bool)} {msg sigWord : List Bool} {k n : ℕ}
    (hkn : k ≤ n) (hn : (aosWalkAt F d width ringW table msg sigWord n).1 = true) :
    (aosWalkAt F d width ringW table msg sigWord k).1 = true := by
  induction n with
  | zero => rw [Nat.le_zero.mp hkn]; exact hn
  | succ n ih =>
    rcases Nat.le_succ_iff.mp hkn with hkn' | rfl
    · refine ih hkn' ?_
      rw [aosWalkAt_succ] at hn
      dsimp only [aosTableStep] at hn
      exact Bool.and_elim_left (Bool.and_elim_left hn)
    · exact hn

private lemma aosVerifyCheck_step_lookup {d : F.Desc} {ringW : List (List Bool)} {width : ℕ}
    {st : RingForkState} {msg sigWord : List Bool}
    (hchk : aosVerifyCheck F d ringW width st msg sigWord = true) {i : ℕ} (hi : i < ringW.length) :
    let pt := aosPointAt F d width ringW st.table msg sigWord i
    (st.table.lookup pt).isSome = true ∧ ((st.table.lookup pt).getD []).length = width := by
  simp only [aosVerifyCheck, Bool.and_eq_true] at hchk
  have hstep : (aosWalkAt F d width ringW st.table msg sigWord (i + 1)).1 = true :=
    aosWalkAt_fst_le F hi hchk.1.2
  rw [aosWalkAt_succ] at hstep
  dsimp only [aosTableStep, aosPointAt] at hstep ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at hstep
  exact ⟨hstep.1.2, hstep.2⟩

private lemma aosVerifyCheck_roKey_at {d : F.Desc} {ringW : List (List Bool)} {width : ℕ}
    {answers : List (BitString width)} {defaultAns : BitString width} {st : RingForkState}
    (hinv : RingForkInv ringW answers defaultAns st) {msg sigWord : List Bool}
    (hchk : aosVerifyCheck F d ringW width st msg sigWord = true) {i : ℕ} (hi : i < ringW.length) :
    let pt := aosPointAt F d width ringW st.table msg sigWord i
    ∃ idx, idx < st.roKeys.length ∧
      (List.range st.roKeys.length).find? (fun j => st.roKeys.reverse.getD j [] == pt) =
        some idx ∧
      st.roKeys.reverse.getD idx [] = pt ∧
      st.table.lookup pt = some (List.ofFn (answers.getD idx defaultAns)) := by
  intro pt
  have hnotLog : msg ∉ st.log := by
    simp only [aosVerifyCheck, Bool.and_eq_true, Bool.not_eq_true'] at hchk
    simpa [List.contains_iff_mem] using hchk.1.1.2
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (aosVerifyCheck_step_lookup F hchk hi).1
  have hmem : pt ∈ st.roKeys := by
    rcases hinv.tableSrc pt v hv with h | ⟨msg', pt', hpt, hm'⟩
    · exact h
    · exfalso
      have hm : msg = msg' := congrArg RingHashInput.msg (encRingHashInput.injective hpt)
      exact hnotLog (hm ▸ hm')
  obtain ⟨idx, hidxLt, hrev⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hmem)
  have hrevLt : idx < st.roKeys.length := by simpa using hidxLt
  have hfindSome : ∃ j, (List.range st.roKeys.length).find?
      (fun k => st.roKeys.reverse.getD k [] == pt) = some j := by
    refine Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨idx, ?_, ?_⟩)
    · simp [hrevLt]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxLt, hrev]
  obtain ⟨j, hj⟩ := hfindSome
  have hjMem := List.find?_eq_some_iff_append.mp hj
  have hjLt : j < st.roKeys.length := List.mem_range.mp (List.mem_of_find?_eq_some hj)
  have hjRevLt : j < st.roKeys.reverse.length := by simpa using hjLt
  have hjEq : st.roKeys.reverse[j]'hjRevLt = pt := by
    have hbeq := hjMem.1
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjRevLt, beq_iff_eq] using hbeq
  have hlk := hinv.roVal j hjRevLt msg _ hjEq hnotLog
  rw [hjEq] at hlk
  exact ⟨j, hjLt, hj,
    by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjRevLt, hjEq], hlk⟩

private lemma aosForkIdx_exists_aux {d : F.Desc} {ringW : List (List Bool)} {width : ℕ}
    {answers : List (BitString width)} {defaultAns : BitString width} {st : RingForkState}
    (hinv : RingForkInv ringW answers defaultAns st) {msg sigWord : List Bool}
    (hchk : aosVerifyCheck F d ringW width st msg sigWord = true) :
    ∃ kStar tStar jStar : ℕ, kStar < ringW.length ∧ tStar < st.roKeys.length ∧
      aosForkIdx F d ringW width (kStar, tStar) ((msg, sigWord), st) = some jStar := by
  have hmPos : 0 < ringW.length := by
    cases ringW with
    | nil => simp [aosVerifyCheck, aosVerifyPrecheckWord] at hchk
    | cons _ _ => simp
  have : Nonempty (Fin ringW.length) := ⟨⟨0, hmPos⟩⟩
  let idxOf : Fin ringW.length → ℕ := fun i =>
    ((List.range st.roKeys.length).find? fun j =>
      st.roKeys.reverse.getD j [] == aosPointAt F d width ringW st.table msg sigWord i.val).getD 0
  obtain ⟨kStar, -, hkMin⟩ := Finset.exists_min_image Finset.univ idxOf Finset.univ_nonempty
  obtain ⟨tStar, htLt, hfindK, hgetK, -⟩ := aosVerifyCheck_roKey_at F hinv hchk kStar.isLt
  have htEq : idxOf kStar = tStar := by dsimp only [idxOf]; rw [hfindK]; rfl
  let predK := if kStar.val == 0 then ringW.length - 1 else kStar.val - 1
  have hpredLt : predK < ringW.length := by dsimp only [predK]; split <;> omega
  obtain ⟨jStar, _, hfindPred, -, -⟩ := aosVerifyCheck_roKey_at F hinv hchk hpredLt
  have htle : tStar ≤ jStar := by
    have hjEq : idxOf ⟨predK, hpredLt⟩ = jStar := by dsimp only [idxOf]; rw [hfindPred]; rfl
    rw [← htEq, ← hjEq]
    exact hkMin ⟨predK, hpredLt⟩ (Finset.mem_univ _)
  refine ⟨kStar.val, tStar, jStar, kStar.isLt, htLt, ?_⟩
  dsimp only [aosForkIdx]
  simp only [hchk, kStar.isLt, decide_true, Bool.and_self, htLt, ↓reduceIte, hgetK,
    beq_self_eq_true]
  change (match (List.range st.roKeys.length).find? (fun i =>
      st.roKeys.reverse.getD i [] ==
        aosPointAt F d width ringW st.table msg sigWord predK) with
      | some j => if tStar ≤ j then some j else none | none => none) = some jStar
  rw [hfindPred]
  simp [htle]

private lemma aosForkIdx_eq_some {d : F.Desc} {ringW : List (List Bool)} {width : ℕ}
    {aux : ℕ × ℕ} {out : (List Bool × List Bool) × RingForkState} {j : ℕ}
    (hidx : aosForkIdx F d ringW width aux out = some j) :
    aosVerifyCheck F d ringW width out.2 out.1.1 out.1.2 = true ∧
      aux.1 < ringW.length ∧ aux.2 ≤ j ∧
      aux.2 < out.2.roKeys.length ∧ j < out.2.roKeys.length ∧
      out.2.roKeys.reverse.getD aux.2 [] =
        aosPointAt F d width ringW out.2.table out.1.1 out.1.2 aux.1 ∧
      out.2.roKeys.reverse.getD j [] =
        aosPointAt F d width ringW out.2.table out.1.1 out.1.2
          (if aux.1 == 0 then ringW.length - 1 else aux.1 - 1) := by
  dsimp only [aosForkIdx] at hidx
  split at hidx
  case isFalse => contradiction
  case isTrue hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    split at hidx
    case isFalse => contradiction
    case isTrue hpt =>
      cases hf : (List.range out.2.roKeys.length).find? (fun i =>
          out.2.roKeys.reverse.getD i [] ==
            aosPointAt F d width ringW out.2.table out.1.1 out.1.2
              (if aux.1 == 0 then ringW.length - 1 else aux.1 - 1)) with
      | none => rw [hf] at hidx; simp at hidx
      | some j0 =>
        rw [hf] at hidx
        dsimp only at hidx
        split_ifs at hidx with hle
        obtain rfl := Option.some.inj hidx
        have hm := List.find?_eq_some_iff_append.mp hf
        exact ⟨hc.1.1, hc.1.2, hle, hc.2, List.mem_range.mp (List.mem_of_find?_eq_some hf),
          beq_iff_eq.mp hpt, beq_iff_eq.mp hm.1⟩

private lemma aosWalkAt_enter_eq_of_lookup {d : F.Desc} {ringW : List (List Bool)} {width : ℕ}
    {st : RingForkState} {msg sigWord : List Bool} {ans : BitString width}
    (hchk : aosVerifyCheck F d ringW width st msg sigWord = true)
    {k : ℕ} (hk : k < ringW.length)
    (hlk : st.table.lookup (aosPointAt F d width ringW st.table msg sigWord
        (if k == 0 then ringW.length - 1 else k - 1)) = some (List.ofFn ans)) :
    (aosWalkAt F d width ringW st.table msg sigWord k).2 = List.ofFn ans := by
  let predK := if k == 0 then ringW.length - 1 else k - 1
  have hstep : (aosWalkAt F d width ringW st.table msg sigWord (predK + 1)).2 = List.ofFn ans := by
    rw [aosWalkAt_succ]
    dsimp only [aosTableStep]
    change takeBitsNat width ((st.table.lookup
        (aosPointAt F d width ringW st.table msg sigWord predK)).getD []) = List.ofFn ans
    rw [hlk]
    simp [takeBitsNat_eq, List.length_ofFn]
  by_cases hk0 : k = 0
  · subst hk0
    have hpred : predK + 1 = ringW.length := by
      simp only [predK, beq_self_eq_true, ↓reduceIte]; omega
    simp only [aosVerifyCheck, Bool.and_eq_true, beq_iff_eq] at hchk
    have h0 : (aosWalkAt F d width ringW st.table msg sigWord 0).2 =
        (aosWalkAt F d width ringW st.table msg sigWord ringW.length).2 := by
      simpa [aosWalkAt] using hchk.2.symm
    rw [h0, ← hpred]
    exact hstep
  · have hpred : predK + 1 = k := by
      simp only [predK, beq_false_of_ne hk0, Bool.false_eq_true, ↓reduceIte]; omega
    simpa [hpred] using hstep

private lemma nodup_getD_eq_idx {α : Type} [Inhabited α] {l : List α} (hn : l.Nodup)
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (heq : l.getD i default = l.getD j default) :
    i = j := by
  have hElem : l[i]'hi = l[j]'hj := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj] using heq
  exact (hn.getElem_inj_iff (i := i) (j := j) (hi := hi) (hj := hj)).mp hElem

private lemma aosFork_onTapes_prep {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w : ℕ → ℕ) (n : ℕ) (d : F.Desc) (ringW : List (List Bool))
    (items : List RingSimRaw) (coins : List Bool) (aux : ℕ × ℕ)
    (h1 h2 : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n))
    (j : Fin (savedCoinBudget c e keyC keyD n))
    (rw1 rw2 : (Option ℕ × ((List Bool × List Bool) × RingForkState)) × List (List Bool))
    (hon : Forking.onTapes (OracleComp.forkingAlgorithm (fun _ => false)
      (savedCoinBudget c e keyC keyD n)
      (ringForkProgram F machine c e keyC keyD w true
        (fun p => aosForkIdx F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) n))
      (d, ringW, items, coins, aux) h1 h2 = some (j, rw1, rw2)) :
    h1 j ≠ h2 j ∧ aux.1 < ringW.length ∧
      (aosWalkAt F d (w n) ringW rw1.1.2.2.table rw1.1.2.1.1 rw1.1.2.1.2 aux.1).2 =
        List.ofFn (h1 j) ∧
      (aosWalkAt F d (w n) ringW rw2.1.2.2.table rw2.1.2.1.1 rw2.1.2.1.2 aux.1).2 =
        List.ofFn (h2 j) ∧
      F.schnorrRecoverCommitBits (d, ringW.getD aux.1 [], List.ofFn (h1 j),
        (decoderAOSRingSigWord.decode rw1.1.2.1.2).resps.getD aux.1 []) =
      F.schnorrRecoverCommitBits (d, ringW.getD aux.1 [], List.ofFn (h2 j),
        (decoderAOSRingSigWord.decode rw2.1.2.1.2).resps.getD aux.1 []) := by
  obtain ⟨hne, hidx1, hidx2, hrw1, hrw2, hro1, hro2, hlt1, hlt2, ⟨q, hq1, hq2⟩, htake⟩ :=
    forking_onTapes_ringForkProgram_props F machine c e keyC keyD w true
      (fun p => aosForkIdx F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) n d ringW items coins aux
      h1 h2 j rw1 rw2 hon
  obtain ⟨hchk1, hk, htj1, ht1, hj1, hrevK1, hrevP1⟩ := aosForkIdx_eq_some F hidx1
  obtain ⟨hchk2, -, -, ht2, hj2, hrevK2, hrevP2⟩ := aosForkIdx_eq_some F hidx2
  have hraw := ROMSignature.isQueryBounded_savedWordReplay machine
    (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
    (fun op word => OracleComp.IsCostBounded.query (op, word))
    c e keyC keyD n (encProd F.encDesc (encList encBits) (d, ringW)) coins
  have hinv1 : RingForkInv ringW (List.ofFn h1) (fun _ => false) rw1.1.2.2 := by
    simpa [hrw1, ringForkInitState] using runWithAnswers_ringForkOracleStep_inv F true d ringW items
      (List.ofFn h1) (fun _ => false) hraw ringForkInitState
      (ringForkInv_init ringW (List.ofFn h1) (fun _ => false))
  have hinv2 : RingForkInv ringW (List.ofFn (Forking.splice j h1 h2))
      (fun _ => false) rw2.1.2.2 := by
    simpa [hrw2, ringForkInitState] using runWithAnswers_ringForkOracleStep_inv F true d ringW items
      (List.ofFn (Forking.splice j h1 h2)) (fun _ => false) hraw ringForkInitState
      (ringForkInv_init ringW (List.ofFn (Forking.splice j h1 h2)) (fun _ => false))
  have hpredLt : (if aux.1 == 0 then ringW.length - 1 else aux.1 - 1) < ringW.length := by
    dsimp only at hk; split <;> omega
  obtain ⟨j1, hj1Lt, -, hj1Get, hj1Lk⟩ := aosVerifyCheck_roKey_at F hinv1 hchk1 hpredLt
  obtain ⟨j2, hj2Lt, -, hj2Get, hj2Lk⟩ := aosVerifyCheck_roKey_at F hinv2 hchk2 hpredLt
  have hj1Eq : j1 = j.val :=
    nodup_getD_eq_idx (List.nodup_reverse.mpr hinv1.roNodup)
      (by simpa using hj1Lt) (by simpa using hj1) (hj1Get.trans hrevP1.symm)
  have hj2Eq : j2 = j.val :=
    nodup_getD_eq_idx (List.nodup_reverse.mpr hinv2.roNodup)
      (by simpa using hj2Lt) (by simpa using hj2) (hj2Get.trans hrevP2.symm)
  have hptK : aosPointAt F d (w n) ringW rw1.1.2.2.table rw1.1.2.1.1 rw1.1.2.1.2 aux.1 =
      aosPointAt F d (w n) ringW rw2.1.2.2.table rw2.1.2.1.1 rw2.1.2.1.2 aux.1 := by
    have htLt : aux.2 < j.val + 1 := Nat.lt_succ_of_le htj1
    have htakeAt := congrArg (·[aux.2]?) htake
    rw [List.getElem?_take_of_lt htLt, List.getElem?_take_of_lt htLt, ← hro1, ← hro2] at htakeAt
    have h1g : rw1.1.2.2.roKeys.reverse.getD aux.2 [] =
        rw2.1.2.2.roKeys.reverse.getD aux.2 [] := by
      simp [List.getD, htakeAt]
    exact hrevK1.symm.trans (h1g.trans hrevK2)
  have hc1 : (aosWalkAt F d (w n) ringW rw1.1.2.2.table rw1.1.2.1.1 rw1.1.2.1.2 aux.1).2 =
      List.ofFn (h1 j) := aosWalkAt_enter_eq_of_lookup F hchk1 hk (by
    simpa [hj1Eq, List.getD, List.getElem?_eq_getElem (by simp : j.val < (List.ofFn h1).length)]
      using hj1Lk)
  have hc2 : (aosWalkAt F d (w n) ringW rw2.1.2.2.table rw2.1.2.1.1 rw2.1.2.1.2 aux.1).2 =
      List.ofFn (h2 j) := aosWalkAt_enter_eq_of_lookup F hchk2 hk (by
    simpa [hj2Eq, List.getD, List.getElem?_eq_getElem (by
      simp : j.val < (List.ofFn (Forking.splice j h1 h2)).length), Forking.splice] using hj2Lk)
  have hrec := congrArg RingHashInput.point (encRingHashInput.injective hptK)
  exact ⟨hne, hk, hc1, hc2, by simpa [aosPointAt, hc1, hc2] using hrec⟩

private lemma aosFork_extract_eq_aux {d : F.Desc} [Fact (F.order d).Prime]
    {α : ZMod (F.order d)} {c1 z1 c2 z2 : ℕ} (hne : (c1 : ZMod (F.order d)) ≠ c2)
    (hrec : ((z1 : ZMod (F.order d)) • F.generator d -
        (c1 : ZMod (F.order d)) • (α • F.generator d)) =
      ((z2 : ZMod (F.order d)) • F.generator d - (c2 : ZMod (F.order d)) • (α • F.generator d))) :
    extractNat (F.order d) c1 z1 c2 z2 = α.val := by
  have hsmul : ((z1 : ZMod (F.order d)) - (c1 : ZMod (F.order d)) * α) • F.generator d =
      ((z2 : ZMod (F.order d)) - (c2 : ZMod (F.order d)) * α) • F.generator d := by
    simpa only [sub_smul, smul_smul, mul_comm] using hrec
  have hdiff := F.smul_generator_injective d hsmul
  have hmul : ((c1 : ZMod (F.order d)) - c2) * α = (z1 : ZMod (F.order d)) - z2 := by
    rw [sub_eq_sub_iff_add_eq_add] at hdiff; linear_combination -hdiff
  have hα : α = ((c1 : ZMod (F.order d)) - c2)⁻¹ * ((z1 : ZMod (F.order d)) - z2) := by
    rw [← hmul, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_mul]
  have hcast : (extractNat (F.order d) c1 z1 c2 z2 : ZMod (F.order d)) = α := by
    rw [extractNat_cast hne, ← hα]
  have hlt : extractNat (F.order d) c1 z1 c2 z2 < F.order d := by
    unfold extractNat; exact Nat.mod_lt _ (F.prime_order d).pos
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] using congrArg ZMod.val hcast

private lemma aosFork_extract_eq {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w ringSize : ℕ → ℕ) (n : ℕ) {d : F.Desc} (hwOrd : 2 ^ w n ≤ F.order d)
    (α : ZMod (F.order d)) (jStar : Fin (ringSize n))
    (skRest : Fin (ringSize n) → ZMod (F.order d))
    (items : List RingSimRaw) (coins : List Bool) (aux : ℕ × ℕ)
    (h1 h2 : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n))
    (j : Fin (savedCoinBudget c e keyC keyD n))
    (rw1 rw2 : (Option ℕ × ((List Bool × List Bool) × RingForkState)) × List (List Bool))
    (hon : Forking.onTapes (OracleComp.forkingAlgorithm (fun _ => false)
      (savedCoinBudget c e keyC keyD n)
      (ringForkProgram F machine c e keyC keyD w true
        (fun p => aosForkIdx F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) n))
      (d, embedDL F (α • F.generator d) jStar skRest, items, coins, aux) h1 h2 = some (j, rw1, rw2))
    (hcoord : aosForkCoord (embedDL F (α • F.generator d) jStar skRest) (ringSize n) aux
      rw1.1.2 rw2.1.2 = some jStar) :
    aosForkExtract F d (embedDL F (α • F.generator d) jStar skRest) (w n) aux rw1.1.2 rw2.1.2 =
      F.encScalar d α := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  obtain ⟨hne, -, hc1, hc2, hrec⟩ := aosFork_onTapes_prep F machine c e keyC keyD w n d
    (embedDL F (α • F.generator d) jStar skRest) items coins aux h1 h2 j rw1 rw2 hon
  have haux : aux.1 = jStar.val := by
    dsimp only [aosForkCoord] at hcoord
    split_ifs at hcoord with hm
    exact congrArg Fin.val (Option.some.inj hcoord)
  have hpk : (embedDL F (α • F.generator d) jStar skRest).getD aux.1 [] =
      F.encode d (α • F.generator d) := by
    simp [embedDL, List.getD, haux]
  rw [hpk, F.schnorrRecoverCommitBits_encode, F.schnorrRecoverCommitBits_encode] at hrec
  have hlt1 : ofBits (List.ofFn (h1 j)) < F.order d :=
    lt_of_lt_of_le (by simpa [List.length_ofFn] using ofBits_lt_two_pow (List.ofFn (h1 j))) hwOrd
  have hlt2 : ofBits (List.ofFn (h2 j)) < F.order d :=
    lt_of_lt_of_le (by simpa [List.length_ofFn] using ofBits_lt_two_pow (List.ofFn (h2 j))) hwOrd
  have hneN : ofBits (List.ofFn (h1 j)) ≠ ofBits (List.ofFn (h2 j)) := fun heq => hne (by
    have := congrArg (toBitString (w n)) heq; simpa [toBitString_ofBits] using this)
  have hneZ : (ofBits (List.ofFn (h1 j)) : ZMod (F.order d)) ≠
      (ofBits (List.ofFn (h2 j)) : ZMod (F.order d)) := by
    intro hze
    have hv := congrArg ZMod.val hze
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
    exact hneN hv
  have hExtVal := aosFork_extract_eq_aux F hneZ (F.encode_injective d hrec)
  dsimp only [aosForkExtract]
  rw [hc1, hc2]
  simp only [PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply, hExtVal]

end AOSExtract

section AOSSimulation

private noncomputable def aosCheckFinish (d : F.Desc) (ringW : List (List Bool)) (w : ℕ)
    (st : List (List Bool × List Bool) × List (List Bool)) (msg sig : List Bool) : PMF Bool :=
  PMF.pure (aosVerifyCheck F d ringW w
    { table := st.1, roKeys := [], log := st.2, count := 0, used := 0 } msg sig)

private lemma aosVerifyCheck_ignore_extra (d : F.Desc) (ringW : List (List Bool)) (w : ℕ)
    (st : RingForkState) (msg sig : List Bool) :
    aosVerifyCheck F d ringW w
        { table := st.table, roKeys := [], log := st.log, count := 0, used := 0 } msg sig =
      aosVerifyCheck F d ringW w st msg sig := rfl

private lemma aosCheckFinish_online_le {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w : ℕ → ℕ) (n : ℕ) (d : F.Desc) (ringW : List (List Bool)) (hm : 0 < ringW.length)
    (items : List RingSimRaw) (coins : List Bool)
    (ans : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n)) :
    let Q := savedCoinBudget c e keyC keyD n
    let raw := ROMSignature.savedWordReplay machine
      (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
      c e keyC keyD (n, encProd F.encDesc (encList encBits) (d, ringW), coins)
    let rw := OracleComp.runWithAnswers (fun _ : Fin (w n) => false)
      ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) true items) raw).run
        ringForkInitState) (List.ofFn ans)
    (aosCheckFinish F d ringW (w n) (rw.1.2.table, rw.1.2.log) rw.1.1.1 rw.1.1.2) true ≤
      (ringForkAuxFactor true ringW.length Q : ENNReal) *
        ((ProbComp.eval (ringForkAuxSample ringW.length Q true)).bind fun aux =>
          PMF.pure (OracleComp.validIndex Q rw.2.length
            (aosForkIdx F d ringW (w n) aux rw.1)).isSome) true +
        (2 ^ w n : ENNReal)⁻¹ := by
  intro Q raw rw
  dsimp only [aosCheckFinish]
  rw [aosVerifyCheck_ignore_extra]
  by_cases hchk : aosVerifyCheck F d ringW (w n) rw.1.2 rw.1.1.1 rw.1.1.2 = true
  · have hraw := ROMSignature.isQueryBounded_savedWordReplay machine
      (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
      (fun op word => OracleComp.IsCostBounded.query (op, word))
      c e keyC keyD n (encProd F.encDesc (encList encBits) (d, ringW)) coins
    have hinv : RingForkInv ringW (List.ofFn ans) (fun _ : Fin (w n) => false) rw.1.2 := by
      simpa [rw, raw, ringForkInitState] using
        runWithAnswers_ringForkOracleStep_inv F true d ringW items (List.ofFn ans)
          (fun _ : Fin (w n) => false) hraw ringForkInitState
          (ringForkInv_init ringW (List.ofFn ans) (fun _ : Fin (w n) => false))
    obtain ⟨kStar, tStar, jStar, hkLt, htLt, hidx⟩ := aosForkIdx_exists_aux F hinv hchk
    obtain ⟨-, _, htj, _, hj, _, _⟩ := aosForkIdx_eq_some F hidx
    have hro : rw.1.2.roKeys.reverse = rw.2 := by
      simpa [rw, raw, ringForkInitState] using
        roKeys_reverse_eq_queries F d ringW (w n) true items (List.ofFn ans)
          (fun _ : Fin (w n) => false) raw ringForkInitState
    have hjRw : jStar < rw.2.length := hro ▸ by simpa using hj
    have hlenLe : rw.2.length ≤ Q :=
      (isQueryBounded_ringForkOracleStep F d ringW (w n) true items hraw
        ringForkInitState).length_runWithAnswers_le (fun _ => false) (List.ofFn ans)
    have hq : jStar < Q := hjRw.trans_le hlenLe
    have hroLen : rw.1.2.roKeys.length ≤ Q := by simpa [← hro] using hlenLe
    have htQ : tStar < max Q 1 := lt_of_lt_of_le (htLt.trans_le hroLen) (le_max_left Q 1)
    have hge := ringForkAuxSample_true_apply_ge hm ⟨kStar, hkLt⟩ ⟨tStar, htQ⟩
    have hval : (OracleComp.validIndex Q rw.2.length
        (aosForkIdx F d ringW (w n) (kStar, tStar) rw.1)).isSome = true := by
      simp [OracleComp.validIndex, hidx, hjRw, hq]
    have hterm : ((ringForkAuxFactor true ringW.length Q : ENNReal) *
        (ProbComp.eval (ringForkAuxSample ringW.length Q true)) (kStar, tStar)) ≤
        (ringForkAuxFactor true ringW.length Q : ENNReal) *
          ((ProbComp.eval (ringForkAuxSample ringW.length Q true)).bind fun aux =>
            PMF.pure (OracleComp.validIndex Q rw.2.length
              (aosForkIdx F d ringW (w n) aux rw.1)).isSome) true := by
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      rw [PMF.bind_apply]
      refine le_trans (by simp [hval]) (le_tsum _ (kStar, tStar))
    have h1 : (1 : ENNReal) ≤ (ringForkAuxFactor true ringW.length Q : ENNReal) *
        (ProbComp.eval (ringForkAuxSample ringW.length Q true)) (kStar, tStar) := by
      have hmNe : (ringForkAuxFactor true ringW.length Q : ENNReal) ≠ 0 := by
        dsimp only [ringForkAuxFactor]
        simp only [↓reduceIte, Nat.cast_mul]
        exact mul_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hm.ne'))
          (Nat.cast_ne_zero.mpr (by omega))
      have htop : (ringForkAuxFactor true ringW.length Q : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
      rw [← ENNReal.mul_inv_cancel hmNe htop]
      exact mul_le_mul_of_nonneg_left (by simpa [ringForkAuxFactor] using hge) bot_le
    simpa [PMF.pure_apply, hchk] using (h1.trans hterm).trans le_self_add
  · simp [PMF.pure_apply, hchk]

private lemma aosStepPt_inj_of_skNz {d : F.Desc} {w m : ℕ} [Fact (F.order d).Prime]
    (hwq : 2 ^ w ≤ F.order d) (ring : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ring i = sks i • F.generator d) (hskNz : ∀ i, sks i ≠ 0)
    (msg : List Bool) (resps : List (List Bool)) (i : Fin m) :
    Function.Injective fun ans : BitString w =>
      aosStepPt F d (List.ofFn fun j => F.encode d (ring j)) msg resps i.val (List.ofFn ans) := by
  intro a₁ a₂ hEq
  have hpt := congrArg RingHashInput.point (encRingHashInput.injective hEq)
  have hpk : (List.ofFn fun j => F.encode d (ring j)).getD i.val [] = F.encode d (ring i) := by
    simp [List.getD_eq_getElem?_getD, i.isLt]
  simp only [hpk, F.schnorrRecoverCommitBits_encode] at hpt
  have hAlg := sub_right_inj.mp (F.encode_injective d hpt)
  rw [hkeys i, smul_smul, smul_smul] at hAlg
  have hScal : (ofBits (List.ofFn a₁) : ZMod (F.order d)) * sks i =
      (ofBits (List.ofFn a₂) : ZMod (F.order d)) * sks i :=
    F.smul_generator_injective d hAlg
  have hZ : (ofBits (List.ofFn a₁) : ZMod (F.order d)) =
      (ofBits (List.ofFn a₂) : ZMod (F.order d)) := mul_right_cancel₀ (hskNz i) hScal
  have hlt₁ : ofBits (List.ofFn a₁) < F.order d :=
    lt_of_lt_of_le (by simpa [List.length_ofFn] using ofBits_lt_two_pow (List.ofFn a₁)) hwq
  have hlt₂ : ofBits (List.ofFn a₂) < F.order d :=
    lt_of_lt_of_le (by simpa [List.length_ofFn] using ofBits_lt_two_pow (List.ofFn a₂)) hwq
  have hN : ofBits (List.ofFn a₁) = ofBits (List.ofFn a₂) := by
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] using
      congrArg ZMod.val hZ
  have hB := congrArg (toBitString w) hN
  simpa [toBitString_ofBits] using hB

private lemma sum_uniform_ite_elem_le {w : ℕ} (l : List (List Bool)) {f : BitString w → List Bool}
    (hf : Function.Injective f) :
    ∑' ans : BitString w, (PMF.uniformOfFintype (BitString w)) ans *
        (if l.elem (f ans) then (1 : ENNReal) else 0) ≤
      (l.length : ENNReal) * (2 ^ w : ENNReal)⁻¹ := by
  induction l with
  | nil => simp
  | cons k tl ih =>
    have hsplit : ∀ ans : BitString w,
        (PMF.uniformOfFintype (BitString w)) ans *
            (if (k :: tl).elem (f ans) then (1 : ENNReal) else 0) ≤
          (PMF.uniformOfFintype (BitString w)) ans * (if f ans = k then (1 : ENNReal) else 0) +
            (PMF.uniformOfFintype (BitString w)) ans *
              (if tl.elem (f ans) then (1 : ENNReal) else 0) := by
      intro ans
      by_cases h1 : f ans = k <;> simp [h1]
    have hhead : ∑' ans : BitString w, (PMF.uniformOfFintype (BitString w)) ans *
        (if f ans = k then (1 : ENNReal) else 0) ≤ (2 ^ w : ENNReal)⁻¹ := by
      by_cases hex : ∃ a : BitString w, f a = k
      · obtain ⟨a, ha⟩ := hex
        rw [tsum_eq_single a fun b hb => by
          have hne : f b ≠ k := fun h => hb (hf (h.trans ha.symm))
          simp [hne]]
        simp [ha, PMF.uniformOfFintype_apply]
      · simp [not_exists.mp hex]
    calc ∑' ans : BitString w, (PMF.uniformOfFintype (BitString w)) ans *
            (if (k :: tl).elem (f ans) then (1 : ENNReal) else 0)
        ≤ ∑' ans : BitString w, ((PMF.uniformOfFintype (BitString w)) ans *
              (if f ans = k then (1 : ENNReal) else 0) +
            (PMF.uniformOfFintype (BitString w)) ans *
              (if tl.elem (f ans) then (1 : ENNReal) else 0)) := tsum_le_tsum hsplit
      _ = (∑' ans : BitString w, (PMF.uniformOfFintype (BitString w)) ans *
              (if f ans = k then (1 : ENNReal) else 0)) +
            (∑' ans : BitString w, (PMF.uniformOfFintype (BitString w)) ans *
              (if tl.elem (f ans) then (1 : ENNReal) else 0)) := tsum_add
      _ ≤ (2 ^ w : ENNReal)⁻¹ + (tl.length : ENNReal) * (2 ^ w : ENNReal)⁻¹ :=
          add_le_add hhead ih
      _ = ((k :: tl).length : ENNReal) * (2 ^ w : ENNReal)⁻¹ := by
          simp [add_mul, add_comm]

private lemma aosWalkStep_miss_le_succ {d : F.Desc} {w m : ℕ} [Fact (F.order d).Prime]
    (hwq : 2 ^ w ≤ F.order d) (ring : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ring i = sks i • F.generator d) (hskNz : ∀ i, sks i ≠ 0)
    (msg : List Bool) (resps : List (List Bool)) (c0 : List Bool) (rem' start : ℕ)
    (hltNext : start + 1 < m) (cStart : List Bool) (cache : List (List Bool × BitString w))
    (hmiss : cache.lookup (aosStepPt F d (List.ofFn fun j => F.encode d (ring j)) msg resps
      start cStart) = none)
    (ih : ∀ (c1 : List Bool) (ca1 : List (List Bool × BitString w)),
      ca1.lookup (aosStepPt F d (List.ofFn fun j => F.encode d (ring j)) msg resps
        (start + 1) c1) = none →
      ((wordCacheRunWith w (OracleComp.iterate (rem' + 1)
          (aosWalkStep F d w (List.ofFn fun j => F.encode d (ring j)) msg resps)
          (start + 1, c1)) ca1).map fun ((_, cEnd), _) => decide (cEnd = c0)) true ≤
        ((rem' + 1) * (ca1.length + (rem' + 1)) : ℕ) * (2 ^ w : ENNReal)⁻¹) :
    ((wordCacheRunWith w (OracleComp.iterate (rem' + 2)
        (aosWalkStep F d w (List.ofFn fun j => F.encode d (ring j)) msg resps)
        (start, cStart)) cache).map fun ((_, cEnd), _) => decide (cEnd = c0)) true ≤
      ((rem' + 2) * (cache.length + (rem' + 2)) : ℕ) * (2 ^ w : ENNReal)⁻¹ := by
  let ringW := List.ofFn fun j => F.encode d (ring j)
  let ptStart := aosStepPt F d ringW msg resps start cStart
  dsimp only [aosStepPt] at hmiss
  rw [OracleComp.iterate_succ_bind]
  simp only [wordCacheRunWith, ProbOracleComp.runWith_bind, aosWalkStep, memoize,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map,
    Prod.map_apply, id_eq, hmiss, PMF.bind_bind, PMF.pure_bind, PMF.bind_apply]
  have hfn : (fun p : (ℕ × List Bool) × List (List Bool × BitString w) => decide (p.1.2 = c0)) =
      fun ((_, cEnd), _) => decide (cEnd = c0) := by funext ⟨⟨_, _⟩, _⟩; rfl
  rw [← hfn]
  have hsplit : ∀ ans : BitString w,
      ((wordCacheRunWith w (OracleComp.iterate (rem' + 1) (aosWalkStep F d w ringW msg resps)
          (start + 1, List.take w (List.ofFn ans))) ((ptStart, ans) :: cache)).map
          fun x => decide (x.1.2 = c0)) true ≤
        (if (ptStart :: cache.map Prod.fst).elem
            (aosStepPt F d ringW msg resps (start + 1) (List.ofFn ans)) then (1 : ENNReal) else 0) +
          (((rem' + 1) * (cache.length + 1 + (rem' + 1)) : ℕ) * (2 ^ w : ENNReal)⁻¹) := by
    intro ans
    by_cases hel : (ptStart :: cache.map Prod.fst).elem
        (aosStepPt F d ringW msg resps (start + 1) (List.ofFn ans)) = true
    · simp only [hel, ↓reduceIte]; exact le_trans (PMF.coe_le_one _ _) le_self_add
    · have helF : (ptStart :: cache.map Prod.fst).elem
          (aosStepPt F d ringW msg resps (start + 1) (List.ofFn ans)) = false :=
        Bool.eq_false_iff.mpr hel
      have hmem : aosStepPt F d ringW msg resps (start + 1) (List.ofFn ans) ∉
          ((ptStart, ans) :: cache).map Prod.fst := by simpa [List.elem_eq_mem] using helF
      have hmissNext : (((ptStart, ans) :: cache).lookup
          (aosStepPt F d ringW msg resps (start + 1) (List.ofFn ans))) = none := by
        simp only [List.lookup_eq_none_iff]
        intro p hp
        exact bne_iff_ne.mpr fun heq => hmem (List.mem_map.mpr ⟨p, hp, heq.symm⟩)
      have hih := ih (List.ofFn ans) ((ptStart, ans) :: cache) hmissNext
      have htake : List.take w (List.ofFn ans) = List.ofFn ans :=
        List.take_of_length_le (by simp : (List.ofFn ans).length ≤ w)
      rw [htake, helF, ← hfn]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      exact hih
  have hsum := tsum_le_tsum fun ans : BitString w =>
    mul_le_mul_of_nonneg_left (hsplit ans)
      (bot_le : (0 : ENNReal) ≤ (PMF.uniformOfFintype (BitString w)) ans)
  refine (le_of_eq (tsum_congr fun _ => rfl)).trans (hsum.trans ?_)
  simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  refine (add_le_add (sum_uniform_ite_elem_le (ptStart :: cache.map Prod.fst)
    (aosStepPt_inj_of_skNz F hwq ring sks hkeys hskNz msg resps ⟨start + 1, hltNext⟩))
    le_rfl).trans ?_
  simp only [List.length_cons, List.length_map, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ bot_le
  norm_cast
  nlinarith

private lemma aosWalkStep_miss_le {d : F.Desc} {w m : ℕ} [Fact (F.order d).Prime]
    (hwq : 2 ^ w ≤ F.order d) (ring : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ring i = sks i • F.generator d) (hskNz : ∀ i, sks i ≠ 0)
    (msg : List Bool) (resps : List (List Bool)) (c0 : List Bool) (rem : ℕ) :
    ∀ (start : ℕ), start + (rem + 1) = m → ∀ (cStart : List Bool)
      (cache : List (List Bool × BitString w)),
      cache.lookup (aosStepPt F d (List.ofFn fun j => F.encode d (ring j)) msg resps
        start cStart) = none →
      ((wordCacheRunWith w (OracleComp.iterate (rem + 1)
          (aosWalkStep F d w (List.ofFn fun j => F.encode d (ring j)) msg resps)
          (start, cStart)) cache).map fun ((_, cEnd), _) => decide (cEnd = c0)) true ≤
        ((rem + 1) * (cache.length + (rem + 1)) : ℕ) * (2 ^ w : ENNReal)⁻¹ := by
  let ringW := List.ofFn fun j => F.encode d (ring j)
  induction rem with
  | zero =>
    intro start _ cStart cache hmiss
    dsimp only [aosStepPt] at hmiss
    rw [OracleComp.iterate_succ_bind]
    simp only [OracleComp.iterate_zero, wordCacheRunWith, aosWalkStep, memoize,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq, hmiss, PMF.bind_bind, PMF.pure_bind,
      PMF.bind_apply, PMF.pure_apply, mul_ite, mul_one, mul_zero]
    have hinj : Function.Injective (fun ans : BitString w => List.take w (List.ofFn ans)) := by
      intro a₁ a₂ h
      have h' : List.ofFn a₁ = List.ofFn a₂ := by
        simpa [List.take_of_length_le (by simp : (List.ofFn a₁).length ≤ w),
          List.take_of_length_le (by simp : (List.ofFn a₂).length ≤ w)] using h
      exact List.ofFn_injective h'
    have hle : ∑' ans : BitString w, (if (decide (List.take w (List.ofFn ans) = c0) = true) then
        (PMF.uniformOfFintype (BitString w)) ans else 0) ≤ (2 ^ w : ENNReal)⁻¹ := by
      by_cases hex : ∃ a : BitString w, List.take w (List.ofFn a) = c0
      · obtain ⟨a, ha⟩ := hex
        rw [tsum_eq_single a fun b hb => by
          have hne : List.take w (List.ofFn b) ≠ c0 := fun h => hb (hinj (h.trans ha.symm))
          simp [hne]]
        simp [ha, PMF.uniformOfFintype_apply]
      · simp [not_exists.mp hex]
    refine (le_of_eq (tsum_congr fun a => ?_)).trans
      (hle.trans (le_mul_of_one_le_left bot_le ?_))
    · by_cases hd : List.take w (List.ofFn a) = c0 <;> simp [hd]
    · exact_mod_cast Nat.mul_pos (Nat.succ_pos 0) (Nat.add_pos_right cache.length (Nat.succ_pos 0))
  | succ rem' ih =>
    intro start hrem cStart cache hmiss
    exact aosWalkStep_miss_le_succ F hwq ring sks hkeys hskNz msg resps c0 rem' start
      (by omega) cStart cache hmiss (fun c1 ca1 => ih (start + 1) (by omega) c1 ca1)

private noncomputable def aosVerifyFinishTable (d : F.Desc) (ringW : List (List Bool)) (w : ℕ)
    (st : List (List Bool × BitString w) × List (List Bool)) (msg sig : List Bool) : PMF Bool :=
  (wordCacheRunWith w (aosRingVerify F d w ringW msg sig) st.1).map fun (ok, _) =>
    decide (ok = true ∧ msg ∉ st.2)

private lemma aosWalk_wordCache_match_step {d : F.Desc} {w m : ℕ} [Fact (F.order d).Prime]
    (hwq : 2 ^ w ≤ F.order d) (ring : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ring i = sks i • F.generator d) (hskNz : ∀ i, sks i ≠ 0)
    (msg sigWord : List Bool) (cache : List (List Bool × BitString w)) (i : ℕ) (hi : i + 1 ≤ m)
    (hrun : wordCacheRunWith w (OracleComp.iterate i (aosWalkStep F d w
        (List.ofFn fun j => F.encode d (ring j)) msg (decoderAOSRingSigWord.decode sigWord).resps)
        (0, (decoderAOSRingSigWord.decode sigWord).c0)) cache =
      PMF.pure ((i, (aosWalkAt F d w (List.ofFn fun j => F.encode d (ring j))
        (cache.map fun p => (p.1, List.ofFn p.2)) msg sigWord i).2), cache))
    (htrue : (aosWalkAt F d w (List.ofFn fun j => F.encode d (ring j))
      (cache.map fun p => (p.1, List.ofFn p.2)) msg sigWord i).1 = true) :
    let ringW := List.ofFn fun j => F.encode d (ring j)
    let table := cache.map fun p => (p.1, List.ofFn p.2)
    let resps := (decoderAOSRingSigWord.decode sigWord).resps
    let c0 := (decoderAOSRingSigWord.decode sigWord).c0
    (wordCacheRunWith w (OracleComp.iterate (i + 1) (aosWalkStep F d w ringW msg resps) (0, c0))
        cache = PMF.pure ((i + 1, (aosWalkAt F d w ringW table msg sigWord (i + 1)).2), cache) ∧
      (aosWalkAt F d w ringW table msg sigWord (i + 1)).1 = true) ∨
    (((wordCacheRunWith w (OracleComp.iterate m (aosWalkStep F d w ringW msg resps) (0, c0))
        cache).map fun ((_, cEnd), _) => decide (cEnd = c0)) true ≤
      (m * (cache.length + m) : ℕ) * (2 ^ w : ENNReal)⁻¹ ∧
      (aosWalkAt F d w ringW table msg sigWord m).1 = false) := by
  intro ringW table resps c0
  let cI := (aosWalkAt F d w ringW table msg sigWord i).2
  let ptI := aosStepPt F d ringW msg resps i cI
  cases hlk : cache.lookup ptI with
  | some ans =>
    left
    have hlkT : table.lookup ptI = some (List.ofFn ans) := by
      dsimp only [table]; rw [list_lookup_map_snd, hlk]; rfl
    have hwalk : aosWalkAt F d w ringW table msg sigWord (i + 1) = (true, List.ofFn ans) := by
      rw [aosWalkAt_succ]; dsimp only [aosTableStep]
      dsimp only [ptI, aosStepPt, cI] at hlkT
      rw [htrue, hlkT]; simp [takeBitsNat_eq, List.length_ofFn]
    refine ⟨?_, by simp [hwalk]⟩
    rw [OracleComp.iterate_succ]
    simp only [wordCacheRunWith, ProbOracleComp.runWith_bind] at hrun ⊢
    rw [hrun, PMF.pure_bind]
    simp only [aosWalkStep, memoize, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure]
    dsimp only [ptI, aosStepPt, cI] at hlk
    rw [hlk]
    dsimp only
    simp only [PMF.pure_map, PMF.pure_bind, Prod.map_apply, id_eq]
    simp [List.take_of_length_le (by simp : (List.ofFn ans).length ≤ w), hwalk]
  | none =>
    right
    have hlkT : table.lookup ptI = none := by
      dsimp only [table]; rw [list_lookup_map_snd, hlk]; rfl
    have hfalseI : (aosWalkAt F d w ringW table msg sigWord (i + 1)).1 = false := by
      rw [aosWalkAt_succ]; dsimp only [aosTableStep]
      dsimp only [ptI, aosStepPt, cI] at hlkT
      rw [hlkT]; simp
    have hfalseM : (aosWalkAt F d w ringW table msg sigWord m).1 = false := by
      by_contra hmT
      have h1 := aosWalkAt_fst_le F hi (Bool.eq_true_of_not_eq_false hmT)
      rw [hfalseI] at h1; contradiction
    refine ⟨?_, hfalseM⟩
    have hsplit : m = i + ((m - i - 1) + 1) := by omega
    have hit := Cslib.OracleComp.iterate_add i ((m - i - 1) + 1)
      (aosWalkStep F d w ringW msg resps) (0, c0)
    conv_lhs => rw [hsplit, hit]
    simp only [wordCacheRunWith, ProbOracleComp.runWith_bind, PMF.map_bind] at hrun ⊢
    rw [hrun, PMF.pure_bind]
    have hmissLe := aosWalkStep_miss_le F hwq ring sks hkeys hskNz msg resps c0 (m - i - 1) i
      (by omega) cI cache hlk
    refine hmissLe.trans (mul_le_mul_of_nonneg_right ?_ bot_le)
    exact_mod_cast Nat.mul_le_mul (by omega) (Nat.add_le_add_left (by omega) _)

private lemma aosWalk_wordCache_match_or_miss {d : F.Desc} {w m : ℕ} [Fact (F.order d).Prime]
    (hwq : 2 ^ w ≤ F.order d) (ring : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ring i = sks i • F.generator d) (hskNz : ∀ i, sks i ≠ 0)
    (msg sigWord : List Bool) (cache : List (List Bool × BitString w)) :
    let ringW := List.ofFn fun j => F.encode d (ring j)
    let table := cache.map fun p => (p.1, List.ofFn p.2)
    let resps := (decoderAOSRingSigWord.decode sigWord).resps
    let c0 := (decoderAOSRingSigWord.decode sigWord).c0
    ∀ i ≤ m,
      (wordCacheRunWith w (OracleComp.iterate i (aosWalkStep F d w ringW msg resps) (0, c0))
          cache = PMF.pure ((i, (aosWalkAt F d w ringW table msg sigWord i).2), cache) ∧
        (aosWalkAt F d w ringW table msg sigWord i).1 = true) ∨
      (((wordCacheRunWith w (OracleComp.iterate m (aosWalkStep F d w ringW msg resps) (0, c0))
          cache).map fun ((_, cEnd), _) => decide (cEnd = c0)) true ≤
        (m * (cache.length + m) : ℕ) * (2 ^ w : ENNReal)⁻¹ ∧
        (aosWalkAt F d w ringW table msg sigWord m).1 = false) := by
  intro ringW table resps c0 i hi
  induction i with
  | zero => left; simp [aosWalkAt, wordCacheRunWith, OracleComp.iterate_zero, c0]
  | succ i ih =>
    rcases ih (Nat.le_of_succ_le hi) with ⟨hrun, htrue⟩ | hbad
    · exact aosWalk_wordCache_match_step F hwq ring sks hkeys hskNz msg sigWord cache i hi
        hrun htrue
    · exact Or.inr hbad

private lemma aosEuf_finishTable_le_check {d : F.Desc} {w m : ℕ} [Fact (F.order d).Prime]
    (hwq : 2 ^ w ≤ F.order d) (ring : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ring i = sks i • F.generator d) (hskNz : ∀ i, sks i ≠ 0)
    (st : List (List Bool × BitString w) × List (List Bool)) (msg sig : List Bool) :
    let ringW := List.ofFn fun i => F.encode d (ring i)
    let castSt := (st.1.map fun p => (p.1, List.ofFn p.2), st.2)
    aosVerifyFinishTable F d ringW w st msg sig true ≤
      aosCheckFinish F d ringW w castSt msg sig true +
        (m * (st.1.length + m) : ℕ) * (2 ^ w : ENNReal)⁻¹ := by
  intro ringW castSt
  dsimp only [aosVerifyFinishTable, aosCheckFinish, aosVerifyCheck, aosRingVerify]
  have hpreEq : ((encAOSRingSigWord (decoderAOSRingSigWord.decode sig) == sig) &&
      !ringW.isEmpty && ((decoderAOSRingSigWord.decode sig).resps.length == ringW.length) &&
      ((decoderAOSRingSigWord.decode sig).c0.length == w) &&
      (decoderAOSRingSigWord.decode sig).resps.all (fun s => isCanonicalScalar (F.order d) s)) =
      aosVerifyPrecheckWord F d ringW w sig := rfl
  rw [hpreEq]
  by_cases hpre : aosVerifyPrecheckWord F d ringW w sig = true
  · by_cases hmem : st.2.contains msg = true
    · rw [List.contains_iff_mem] at hmem
      simp [hpre, hmem, wordCacheRunWith]
    · have hmemF : st.2.contains msg = false := Bool.eq_false_iff.mpr hmem
      have hnm : msg ∉ st.2 := by simpa [List.contains_iff_mem] using hmemF
      have hmLen : ringW.length = m := by simp [ringW]
      simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte, wordCacheRunWith,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map, hmLen]
      rcases aosWalk_wordCache_match_or_miss F hwq ring sks hkeys hskNz msg sig st.1 m le_rfl with
        ⟨hrun, htrue⟩ | ⟨hmiss, hfalse⟩
      · simp only [wordCacheRunWith] at hrun
        rw [hrun, PMF.pure_bind, PMF.pure_apply, PMF.pure_apply]
        dsimp only [castSt, ringW]; rw [hmemF, htrue]; simp [ringW, hnm]
      · have hconv : ((wordCacheRunWith w (OracleComp.iterate m (aosWalkStep F d w ringW msg
            (decoderAOSRingSigWord.decode sig).resps)
            (0, (decoderAOSRingSigWord.decode sig).c0)) st.1).bind fun x =>
            PMF.pure (decide (decide (x.1.2 == (decoderAOSRingSigWord.decode sig).c0) = true ∧
              msg ∉ st.2))) =
            ((wordCacheRunWith w (OracleComp.iterate m (aosWalkStep F d w ringW msg
              (decoderAOSRingSigWord.decode sig).resps)
              (0, (decoderAOSRingSigWord.decode sig).c0)) st.1).map fun ((_, cEnd), _) =>
              decide (cEnd = (decoderAOSRingSigWord.decode sig).c0)) := by
          rw [← PMF.bind_pure_comp]
          exact congrArg (PMF.bind _) (funext fun x => by simp [hnm])
        simp only [wordCacheRunWith] at hconv hmiss
        rw [hconv]
        simpa [ringW, hfalse, PMF.pure_apply] using hmiss.trans le_add_self
  · have hpreF : aosVerifyPrecheckWord F d ringW w sig = false := Bool.eq_false_iff.mpr hpre
    simp [hpreF, wordCacheRunWith]

private lemma aosEufStep_real_closeTo_ideal {n : ℕ} {d : F.Desc} {w m Q : ℕ}
    (ringW skWords : List (List Bool)) (hlen : ringW.length = m)
    (prog : FunctionOracleComp Bool (List Bool × List Bool))
    (hQ : ProbOracleComp.IsQueryBounded prog Q) :
    CloseTo
      (ProbOracleComp.runWith (ringEufCmaStep F (aosRingSign F) n d w ringW skWords) prog ([], []))
      (ProbOracleComp.runWith (ringEufCmaStep F (fun _ => aosRingSignIdeal F) n d w ringW skWords)
        prog ([], []))
      ((Q : ℝ≥0) * (((m + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0))) := by
  refine closeTo_runWith_of_probQueryBounded _ _ (fun ⟨op, req⟩ st => ?_) hQ ([], [])
  cases op with
  | true => exact (CloseTo.refl _).mono bot_le
  | false =>
    simp only [ringEufCmaStep, Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · have hcl := (closeTo_wordCacheRunWith_aosRingSign F n d w ringW
        (decoderRingSignQuery.decode req).signer
        (skWords.getD (decoderRingSignQuery.decode req).signer [])
        (decoderRingSignQuery.decode req).msg st.1).map
          fun (sigW, cache') => (sigW, (cache', (decoderRingSignQuery.decode req).msg :: st.2))
      simpa [hlen] using hcl
    · exact (CloseTo.refl _).mono bot_le

private noncomputable def aosEufIdealKernel (d : F.Desc) (w : ℕ)
    (ringW skWords : List (List Bool)) (req : Bool × List Bool)
    (st : AOSTblState w × List (List Bool)) :
    PMF (List Bool × (AOSTblState w × List (List Bool)) × Bool) :=
  if req.1 then
    match st.1.val.1 req.2 with
    | some ans => PMF.pure (List.ofFn ans, st, false)
    | none => (PMF.uniformOfFintype (BitString w)).map fun ans =>
        (List.ofFn ans, (aosTblInsert st.1 req.2 ans, st.2), false)
  else
    let q := decoderRingSignQuery.decode req.2
    let m := ringW.length
    if (encRingSignQuery q == req.2) && (q.signer < m) then
      let π := q.signer
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
        (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun ss =>
          let resps0 := List.ofFn fun i : Fin m => (ss i).val.bits
          let pt0 := encRingHashInput ⟨ringW, q.msg, F.schnorrCommitBits (d, r.val.bits)⟩
          let tailIdxs := (List.range (m - 1 - π)).map (π + 1 + ·)
          let headIdxs := (List.range π).map (0 + ·)
          (aosWalkPtsFlag w ((fun _ => pt0) :: aosChainStepFns F d ringW q.msg resps0 tailIdxs)
              [] (st.1, false)).bind fun (c0, st2) =>
            (aosWalkPtsFlag w (aosChainStepFns F d ringW q.msg resps0 headIdxs) c0 st2).map
              fun (cPi, st3) =>
                let sPi := F.schnorrRespondBits (d, skWords.getD π [], r.val.bits, cPi)
                let resps := resps0.zipIdx.map fun (s, i) => if i == π then sPi else s
                (encAOSRingSigWord ⟨c0, resps⟩, (st3.1, q.msg :: st.2), st3.2)
    else PMF.pure ([], st, false)

private lemma aosEufIdealKernel_map_fst_sign_valid (d : F.Desc) (w : ℕ)
    (ringW skWords : List (List Bool)) (word : List Bool)
    (cache : List (List Bool × BitString w)) (log : List (List Bool))
    (hact : ((encRingSignQuery (decoderRingSignQuery.decode word) == word) &&
      ((decoderRingSignQuery.decode word).signer < ringW.length)) = true) :
    ((ringEufCmaStep F (fun _ => aosRingSignIdeal F) 0 d w ringW skWords (false, word)
        (cache, log)).map (Prod.map id fun s => (toAOSTbl w s.1, s.2))) =
      (aosEufIdealKernel F d w ringW skWords (false, word) (toAOSTbl w cache, log)).map
        (Prod.map id Prod.fst) := by
  let q := decoderRingSignQuery.decode word
  have hlt : q.signer < ringW.length := (decide_eq_true_iff.mp (Bool.and_eq_true _ _ |>.mp hact).2)
  have hm0 : (ringW.length == 0) = false :=
    beq_false_of_ne (lt_of_le_of_lt (Nat.zero_le _) hlt).ne'
  dsimp only [q] at hlt
  simp only [ringEufCmaStep, aosEufIdealKernel, Bool.false_eq_true, ↓reduceIte, hact]
  rw [aosRingSignIdeal]
  simp only [hm0, hlt, decide_true, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    wordCacheRunWith, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    PMF.map_bind, PMF.pure_map, Function.comp_def, ProbComp.eval_uniform,
    ProbComp.eval_replicate_iid, PMF.iid_eq_pi, PMF.pi_uniformOfFintype, PMF.bind_map,
    Prod.map_apply, id_eq]
  refine congrArg (PMF.bind _) (funext fun r => congrArg (PMF.bind _) (funext fun ss => ?_))
  have hresps : (List.ofFn ss).map (fun s => (s.val % F.order d).bits) =
      List.ofFn fun i : Fin ringW.length => (ss i).val.bits := by
    simp [List.map_ofFn, Function.comp_def, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  rw [Nat.mod_eq_of_lt (ZMod.val_lt r), hresps]
  let resps0 := List.ofFn fun i : Fin ringW.length => (ss i).val.bits
  let mkSig : List Bool → List Bool → List Bool := fun c0 cPi =>
    encAOSRingSigWord ⟨c0, resps0.zipIdx.map fun (s, i) =>
      if i == q.signer then F.schnorrRespondBits (d, skWords.getD q.signer [], r.val.bits, cPi)
      else s⟩
  let fLog : List Bool × AOSTblState w → List Bool × (AOSTblState w × List (List Bool)) :=
    Prod.map id (·, q.msg :: log)
  simp only [memoize, aosWalkPtsFlag]
  rcases hlk : cache.lookup (encRingHashInput ⟨ringW, (decoderRingSignQuery.decode word).msg,
      F.schnorrCommitBits (d, r.val.bits)⟩) with _ | ans0
  · have hlk' : (toAOSTbl w cache).val.1 (encRingHashInput ⟨ringW,
        (decoderRingSignQuery.decode word).msg, F.schnorrCommitBits (d, r.val.bits)⟩) = none := hlk
    simp only [aosQueryFlag, hlk', PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def, Prod.map_apply, id_eq]
    refine congrArg (PMF.bind _) (funext fun ans0 => ?_)
    have hc := congrArg (PMF.map fLog) (aosIdealTblKernel_map_fst_cont F d w ringW q.msg resps0
      q.signer mkSig ans0 ((encRingHashInput ⟨ringW, q.msg, F.schnorrCommitBits (d, r.val.bits)⟩,
        ans0) :: cache) false)
    rw [List.take_of_length_le (by simp : (List.ofFn ans0).length ≤ w), ← toAOSTbl_cons]
    simpa [wordCacheRunWith, memoize, q, mkSig, resps0, fLog, Prod.map_apply, PMF.map_bind,
      PMF.map_comp, Function.comp_def, PMF.pure_map] using hc
  · have hlk' : (toAOSTbl w cache).val.1 (encRingHashInput ⟨ringW,
        (decoderRingSignQuery.decode word).msg, F.schnorrCommitBits (d, r.val.bits)⟩) =
        some ans0 := hlk
    simp only [aosQueryFlag, hlk', PMF.monad_pure_eq_pure, PMF.pure_bind, Prod.map_apply, id_eq]
    rw [List.take_of_length_le (by simp : (List.ofFn ans0).length ≤ w)]
    have hc := congrArg (PMF.map fLog) (aosIdealTblKernel_map_fst_cont F d w ringW q.msg resps0
      q.signer mkSig ans0 cache true)
    simpa [wordCacheRunWith, memoize, q, mkSig, resps0, fLog, Prod.map_apply, PMF.map_bind,
      PMF.map_comp, Function.comp_def, PMF.pure_map] using hc

private lemma aosEufIdealKernel_map_fst (n : ℕ) (d : F.Desc) (w : ℕ)
    (ringW skWords : List (List Bool)) (req : Bool × List Bool)
    (st : List (List Bool × BitString w) × List (List Bool)) :
    ((ringEufCmaStep F (fun _ => aosRingSignIdeal F) n d w ringW skWords req st).map
        (Prod.map id fun s => (toAOSTbl w s.1, s.2))) =
      (aosEufIdealKernel F d w ringW skWords req (toAOSTbl w st.1, st.2)).map
        (Prod.map id Prod.fst) := by
  rcases req with ⟨op, word⟩
  cases op with
  | true =>
    simp only [ringEufCmaStep, aosEufIdealKernel, ↓reduceIte, memoize]
    rcases hlk : st.1.lookup word with _ | ans
    · have hlk' : (toAOSTbl w st.1).val.1 word = none := hlk
      simp only [hlk', Function.comp_def, ← PMF.bind_pure_comp, PMF.bind_bind]
      simp [toAOSTbl_cons]
    · have hlk' : (toAOSTbl w st.1).val.1 word = some ans := hlk
      simp [hlk', PMF.pure_map]
  | false =>
    by_cases hact : ((encRingSignQuery (decoderRingSignQuery.decode word) == word) &&
        ((decoderRingSignQuery.decode word).signer < ringW.length)) = true
    · exact aosEufIdealKernel_map_fst_sign_valid F d w ringW skWords word st.1 st.2 hact
    · have hactF : ((encRingSignQuery (decoderRingSignQuery.decode word) == word) &&
          ((decoderRingSignQuery.decode word).signer < ringW.length)) = false :=
        Bool.eq_false_iff.mpr hact
      rw [ringEufCmaStep, aosEufIdealKernel]
      simp only [Bool.false_eq_true, ↓reduceIte, hactF, PMF.pure_map]
      rfl

private noncomputable def aosEufSimTblKernel (d : F.Desc) (w : ℕ) {m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d)
    (req : Bool × List Bool) (st : AOSTblState w × List (List Bool)) :
    PMF (List Bool × (AOSTblState w × List (List Bool)) × Bool) :=
  if req.1 then
    match st.1.val.1 req.2 with
    | some ans => PMF.pure (List.ofFn ans, st, false)
    | none => (PMF.uniformOfFintype (BitString w)).map fun ans =>
        (List.ofFn ans, (aosTblInsert st.1 req.2 ans, st.2), false)
  else
    let q := decoderRingSignQuery.decode req.2
    if (encRingSignQuery q == req.2) && (q.signer < ringW.length) then
      (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun ss =>
        (PMF.uniformOfFintype (Fin m → BitString w)).map fun hs =>
          let pts := aosSimPt F d ringW ringElems q.msg hs ss
          let bad := aosSimBad st.1 pts
          let st' := (List.finRange m).foldl (fun s i => aosTblInsert s (pts i) (hs i)) st.1
          let c0 := List.ofFn (hs ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩)
          let sigW := encAOSRingSigWord ⟨c0, List.ofFn fun i => F.encScalar d (ss i)⟩
          (sigW, (st', q.msg :: st.2), bad)
    else PMF.pure ([], st, false)

private lemma aosEufIdeal_drop_log {d : F.Desc} {w m : ℕ}
    (ringW skWords : List (List Bool)) (msg : List Bool) (π : Fin m)
    (st1 s1 : AOSTblState w) (log : List (List Bool)) (aOut : List Bool) :
    let sigFn := fun (r : ZMod (F.order d)) (ss : Fin m → ZMod (F.order d))
        (c0 cPi : List Bool) =>
      encAOSRingSigWord ⟨c0, (List.ofFn fun i : Fin m => (ss i).val.bits).zipIdx.map fun (s, i) =>
        if i == π.val then F.schnorrRespondBits (d, skWords.getD π.val [], r.val.bits, cPi)
        else s⟩
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
      (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun ss =>
        (aosWalkPtsFlag w ((fun _ => encRingHashInput ⟨ringW, msg,
            F.schnorrCommitBits (d, r.val.bits)⟩) :: aosChainStepFns F d ringW msg
            (List.ofFn fun i : Fin m => (ss i).val.bits)
            ((List.range (m - 1 - π.val)).map (π.val + 1 + ·))) [] (st1, false)).bind
          fun (c0, st2) =>
            (aosWalkPtsFlag w (aosChainStepFns F d ringW msg
              (List.ofFn fun i : Fin m => (ss i).val.bits)
              ((List.range π.val).map (0 + ·))) c0 st2).map fun (cPi, st3) =>
                (sigFn r ss c0 cPi, (st3.1, msg :: log), st3.2))
      (aOut, (s1, msg :: log), false) =
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
      (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun ss =>
        (aosWalkPtsFlag w ((fun _ => encRingHashInput ⟨ringW, msg,
            F.schnorrCommitBits (d, r.val.bits)⟩) :: aosChainStepFns F d ringW msg
            (List.ofFn fun i : Fin m => (ss i).val.bits)
            ((List.range (m - 1 - π.val)).map (π.val + 1 + ·))) [] (st1, false)).bind
          fun (c0, st2) =>
            (aosWalkPtsFlag w (aosChainStepFns F d ringW msg
              (List.ofFn fun i : Fin m => (ss i).val.bits)
              ((List.range π.val).map (0 + ·))) c0 st2).map fun (cPi, st3) =>
                (sigFn r ss c0 cPi, st3)) (aOut, s1, false) := by
  intro sigFn
  simp only [PMF.bind_apply, PMF.map_apply]
  refine tsum_congr fun r => congrArg (_ * ·) (tsum_congr fun ss => congrArg (_ * ·) ?_)
  refine tsum_congr fun p => congrArg (_ * ·) (tsum_congr fun x => ?_)
  rcases x with ⟨x1, x2, x3⟩
  have heq :
      ((aOut, (s1, msg :: log), false) = (sigFn r ss p.1 x1, (x2, msg :: log), x3)) ↔
        ((aOut, s1, false) = (sigFn r ss p.1 x1, x2, x3)) := by
    simp [Prod.mk.injEq]
  rw [heq]

private lemma aosEufSim_drop_log {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d)
    (msg : List Bool) (st1 s1 : AOSTblState w) (log : List (List Bool)) (aOut : List Bool) :
    ((PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun ss =>
      (PMF.uniformOfFintype (Fin m → BitString w)).map fun hs =>
        (encAOSRingSigWord ⟨List.ofFn (hs ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩),
            List.ofFn fun i => F.encScalar d (ss i)⟩,
          ((List.finRange m).foldl (fun s i => aosTblInsert s
            (aosSimPt F d ringW ringElems msg hs ss i) (hs i)) st1, msg :: log),
          aosSimBad st1 (aosSimPt F d ringW ringElems msg hs ss)))
      (aOut, (s1, msg :: log), false) =
    ((PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun ss =>
      (PMF.uniformOfFintype (Fin m → BitString w)).map fun hs =>
        (encAOSRingSigWord ⟨List.ofFn (hs ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩),
            List.ofFn fun i => F.encScalar d (ss i)⟩,
          (List.finRange m).foldl (fun s i => aosTblInsert s
            (aosSimPt F d ringW ringElems msg hs ss i) (hs i)) st1,
          aosSimBad st1 (aosSimPt F d ringW ringElems msg hs ss))) (aOut, s1, false) := by
  simp only [PMF.bind_apply, PMF.map_apply]
  refine tsum_congr fun ss => congrArg (_ * ·) (tsum_congr fun hs => ?_)
  have hc : ((aOut, (s1, msg :: log), false) = (encAOSRingSigWord ⟨List.ofFn (hs ⟨m - 1,
        Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩), List.ofFn fun i => F.encScalar d (ss i)⟩,
      ((List.finRange m).foldl (fun s i => aosTblInsert s
        (aosSimPt F d ringW ringElems msg hs ss i) (hs i)) st1, msg :: log),
      aosSimBad st1 (aosSimPt F d ringW ringElems msg hs ss))) ↔
      ((aOut, s1, false) = (encAOSRingSigWord ⟨List.ofFn (hs ⟨m - 1,
        Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩), List.ofFn fun i => F.encScalar d (ss i)⟩,
      (List.finRange m).foldl (fun s i => aosTblInsert s
        (aosSimPt F d ringW ringElems msg hs ss i) (hs i)) st1,
      aosSimBad st1 (aosSimPt F d ringW ringElems msg hs ss))) := by
    simp [Prod.mk.injEq]
  rw [hc]

private lemma aosEufIdeal_eq_sim_valid_pos {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringElems : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ringElems i = sks i • F.generator d) (msg : List Bool) (π : Fin m)
    (st1 s1 : AOSTblState w) (log : List (List Bool)) (aOut : List Bool) :
    let ringW := List.ofFn fun i => F.encode d (ringElems i)
    let skWords := List.ofFn fun i => F.encScalar d (sks i)
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
      (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun ss =>
        let resps0 := List.ofFn fun i : Fin m => (ss i).val.bits
        let pt0 := encRingHashInput ⟨ringW, msg, F.schnorrCommitBits (d, r.val.bits)⟩
        let tailIdxs := (List.range (m - 1 - π.val)).map (π.val + 1 + ·)
        let headIdxs := (List.range π.val).map (0 + ·)
        (aosWalkPtsFlag w ((fun _ => pt0) :: aosChainStepFns F d ringW msg resps0 tailIdxs)
            [] (st1, false)).bind fun (c0, st2) =>
          (aosWalkPtsFlag w (aosChainStepFns F d ringW msg resps0 headIdxs) c0 st2).map
            fun (cPi, st3) =>
              let sPi := F.schnorrRespondBits (d, skWords.getD π.val [], r.val.bits, cPi)
              (encAOSRingSigWord
                  ⟨c0, resps0.zipIdx.map fun (s, i) => if i == π.val then sPi else s⟩,
                (st3.1, msg :: log), st3.2)) (aOut, (s1, msg :: log), false) =
      ((PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun ss =>
        (PMF.uniformOfFintype (Fin m → BitString w)).map fun hs =>
          let pts := aosSimPt F d ringW ringElems msg hs ss
          let st' := (List.finRange m).foldl (fun s i => aosTblInsert s (pts i) (hs i)) st1
          let c0 := List.ofFn (hs ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩)
          (encAOSRingSigWord ⟨c0, List.ofFn fun i => F.encScalar d (ss i)⟩,
            (st', msg :: log), aosSimBad st1 pts)) (aOut, (s1, msg :: log), false) := by
  intro ringW skWords
  rw [aosEufIdeal_drop_log F ringW skWords msg π st1 s1 log aOut,
    aosEufSim_drop_log F ringW ringElems msg st1 s1 log aOut, PMF.bind_apply]
  exact aosIdealTblKernel_eq_sim_core F ringElems sks hkeys msg π st1 s1 aOut

private lemma aosEufIdeal_eq_sim_valid {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringElems : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ringElems i = sks i • F.generator d)
    (word : List Bool) (st stOut : AOSTblState w × List (List Bool)) (aOut : List Bool)
    (hact : ((encRingSignQuery (decoderRingSignQuery.decode word) == word) &&
      ((decoderRingSignQuery.decode word).signer < m)) = true) :
    let ringW := List.ofFn fun i => F.encode d (ringElems i)
    let skWords := List.ofFn fun i => F.encScalar d (sks i)
    aosEufIdealKernel F d w ringW skWords (false, word) st (aOut, stOut, false) =
      aosEufSimTblKernel F d w ringW ringElems (false, word) st (aOut, stOut, false) := by
  classical
  intro ringW skWords
  set q := decoderRingSignQuery.decode word
  have hlen : ringW.length = m := by simp [ringW]
  have hact' : ((encRingSignQuery (decoderRingSignQuery.decode word) == word) &&
      ((decoderRingSignQuery.decode word).signer < ringW.length)) = true := hlen ▸ hact
  have hlt : q.signer < m := (decide_eq_true_iff.mp (Bool.and_eq_true _ _ |>.mp hact).2)
  let π : Fin m := ⟨q.signer, hlt⟩
  dsimp only [aosEufIdealKernel, aosEufSimTblKernel]
  simp only [Bool.false_eq_true, hact', ↓reduceIte]
  let eSS : (Fin ringW.length → ZMod (F.order d)) ≃ (Fin m → ZMod (F.order d)) :=
    Equiv.piCongrLeft' (fun _ => ZMod (F.order d)) (finCongr hlen)
  have hssCast : PMF.uniformOfFintype (Fin ringW.length → ZMod (F.order d)) =
      (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).map eSS.symm :=
    (uniformOfFintype_map_equiv eSS.symm).symm
  have hofFn : ∀ ss : Fin m → ZMod (F.order d),
      (List.ofFn fun i : Fin ringW.length => (eSS.symm ss i).val.bits) =
        List.ofFn fun i : Fin m => (ss i).val.bits := fun ss =>
    List.ext_getElem (by simp [hlen]) fun i hi _ => by simp [eSS, Equiv.piCongrLeft'_apply]
  simp_rw [hssCast, PMF.bind_map, Function.comp_def, hofFn, hlen]
  by_cases hlog : stOut.2 = q.msg :: st.2
  · rcases stOut with ⟨s1, l2⟩; dsimp only at hlog; subst hlog
    exact aosEufIdeal_eq_sim_valid_pos F ringElems sks hkeys q.msg π st.1 s1 st.2 aOut
  · simp only [PMF.bind_apply, PMF.map_apply]
    trans (0 : ENNReal)
    · refine tsum_eq_zero_iff.mpr fun r => mul_eq_zero.mpr (Or.inr <|
        tsum_eq_zero_iff.mpr fun ss => mul_eq_zero.mpr (Or.inr <|
          tsum_eq_zero_iff.mpr fun p => mul_eq_zero.mpr (Or.inr <|
            tsum_eq_zero_iff.mpr fun x => ?_)))
      split_ifs with h
      · exact False.elim (hlog (congrArg (Prod.snd ∘ Prod.fst ∘ Prod.snd) h))
      · rfl
    · refine (tsum_eq_zero_iff.mpr fun ss => mul_eq_zero.mpr (Or.inr <|
        tsum_eq_zero_iff.mpr fun hs => ?_)).symm
      split_ifs with h
      · exact False.elim (hlog (congrArg (Prod.snd ∘ Prod.fst ∘ Prod.snd) h))
      · rfl

private lemma aosEufIdeal_eq_sim_good {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringElems : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ringElems i = sks i • F.generator d)
    (req : Bool × List Bool) (st stOut : AOSTblState w × List (List Bool)) (aOut : List Bool) :
    let ringW := List.ofFn fun i => F.encode d (ringElems i)
    let skWords := List.ofFn fun i => F.encScalar d (sks i)
    aosEufIdealKernel F d w ringW skWords req st (aOut, stOut, false) =
      aosEufSimTblKernel F d w ringW ringElems req st (aOut, stOut, false) := by
  intro ringW skWords
  rcases req with ⟨op, word⟩
  cases op with
  | true => simp [aosEufIdealKernel, aosEufSimTblKernel]
  | false =>
    have hlen : ringW.length = m := by simp [ringW]
    by_cases hact : ((encRingSignQuery (decoderRingSignQuery.decode word) == word) &&
        ((decoderRingSignQuery.decode word).signer < m)) = true
    · exact aosEufIdeal_eq_sim_valid F ringElems sks hkeys word st stOut aOut hact
    · have hactF : ((encRingSignQuery (decoderRingSignQuery.decode word) == word) &&
          ((decoderRingSignQuery.decode word).signer < ringW.length)) = false := by
        simpa [hlen] using Bool.eq_false_iff.mpr hact
      dsimp only [aosEufIdealKernel, aosEufSimTblKernel]
      rw [ite_eq_right_iff.mpr fun h => absurd h Bool.false_ne_true,
        ite_eq_right_iff.mpr fun h => absurd h Bool.false_ne_true,
        ite_eq_right_iff.mpr fun h => absurd h (Bool.eq_false_iff.mp hactF),
        ite_eq_right_iff.mpr fun h => absurd h (Bool.eq_false_iff.mp hactF)]

private lemma aosEufSimTbl_bad_step_true_zero {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d)
    (word : List Bool) (st0 : AOSTblState w × List (List Bool)) :
    (OracleComp.withBadFlag (aosEufSimTblKernel F d w ringW ringElems)
        (true, word) (st0, false)).toOuterMeasure {x | OracleComp.FlagBad x.2} = 0 := by
  rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
  intro x
  simp only [OracleComp.withBadFlag, aosEufSimTblKernel, ↓reduceIte, Bool.false_or,
    Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs with hx
  · cases st0.1.val.1 word with
    | none =>
      rw [PMF.map_apply, tsum_eq_zero_iff]; intro y
      split_ifs with hxy
      · rw [PMF.map_apply, tsum_eq_zero_iff]; intro ans
        split_ifs with hy <;> simp_all [OracleComp.FlagBad]
      · rfl
    | some v =>
      rw [PMF.pure_map, PMF.pure_apply]
      split_ifs with hx' <;> simp_all [OracleComp.FlagBad]
  · rfl

private lemma aosEufSimTbl_bad_step_le {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d)
    (req : Bool × List Bool) (st : (AOSTblState w × List (List Bool)) × Bool)
    (hst : ¬OracleComp.FlagBad st) :
    (OracleComp.withBadFlag (aosEufSimTblKernel F d w ringW ringElems) req st).toOuterMeasure
        {x | OracleComp.FlagBad x.2} ≤
      ((if req.1 then 0 else m) * st.1.1.val.2.card + (if req.1 then 0 else m).choose 2 : ℕ) *
        (F.order d : ENNReal)⁻¹ := by
  rcases st with ⟨st0, b0⟩
  have hb0 : b0 = false := by cases b0 <;> simp_all [OracleComp.FlagBad]
  subst hb0
  rcases req with ⟨op, word⟩
  cases op with
  | true => exact (aosEufSimTbl_bad_step_true_zero F ringW ringElems word st0).symm ▸ bot_le
  | false =>
    dsimp only
    by_cases hact : ((encRingSignQuery (decoderRingSignQuery.decode word) == word) &&
        ((decoderRingSignQuery.decode word).signer < ringW.length)) = true
    · let q := decoderRingSignQuery.decode word
      have hmap : (OracleComp.withBadFlag (aosEufSimTblKernel F d w ringW ringElems) (false, word)
            (st0, false)).toOuterMeasure {x | OracleComp.FlagBad x.2} =
          ((OracleComp.withBadFlag (aosEufSimTblKernel F d w ringW ringElems) (false, word)
            (st0, false)).map fun x => x.2.2) true := by
        rw [PMF.toOuterMeasure_apply, PMF.map_apply]
        refine tsum_congr fun x => ?_
        by_cases hx : x.2.2 = true <;> simp [OracleComp.FlagBad, hx, Ne.symm]
      rw [hmap]
      simp only [OracleComp.withBadFlag, aosEufSimTblKernel, Bool.false_eq_true, ↓reduceIte,
        hact, Bool.false_or, ← PMF.bind_pure_comp, Function.comp_def, PMF.bind_bind,
        PMF.pure_bind]
      exact aosSimTbl_bad_bind_true_le F ringW ringElems q.msg st0.1
    · have hz : (OracleComp.withBadFlag (aosEufSimTblKernel F d w ringW ringElems) (false, word)
          (st0, false)).toOuterMeasure {x | OracleComp.FlagBad x.2} = 0 := by
        rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
        intro x
        simp only [OracleComp.withBadFlag, aosEufSimTblKernel, Bool.false_eq_true, ↓reduceIte,
          hact, Bool.false_or, PMF.pure_map, Prod.map_apply, id_eq]
        by_cases hx : x = ([], st0, false)
        · subst hx; simp [OracleComp.FlagBad]
        · simp [PMF.pure_apply, hx]
      rw [hz]; exact bot_le

private lemma aosTblInsert_foldl_card_le {w : ℕ} {α : Type} (k : α → List Bool)
    (v : α → BitString w) (l : List α) (s : AOSTblState w) :
    (l.foldl (fun acc x => aosTblInsert acc (k x) (v x)) s).val.2.card ≤
      s.val.2.card + l.length := by
  induction l generalizing s with
  | nil => simp
  | cons x xs ih =>
    have h1 := Nat.add_le_add_right (aosTblInsert_card_le s (k x) (v x)) xs.length
    exact (ih _).trans (by
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 xs.length] using h1)

private lemma aosEufSimTbl_hgrow {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d)
    (req : Bool × List Bool) (st : (AOSTblState w × List (List Bool)) × Bool)
    (hst : ¬OracleComp.FlagBad st)
    (x : List Bool × (AOSTblState w × List (List Bool)) × Bool)
    (hx : x ∈ (OracleComp.withBadFlag (aosEufSimTblKernel F d w ringW ringElems) req st).support)
    (_hgood : ¬OracleComp.FlagBad x.2) :
    x.2.1.1.val.2.card ≤
      st.1.1.val.2.card + (if req.1 then 0 else m) + (if req.1 then 1 else 0) := by
  rcases req with ⟨op, word⟩; rcases st with ⟨⟨st0, log0⟩, b0⟩; rcases x with ⟨a, ⟨st1, log1⟩, b1⟩
  have hb0 : b0 = false := by cases b0 <;> simp_all [OracleComp.FlagBad]
  subst hb0
  cases op with
  | true =>
    simp only [OracleComp.withBadFlag, aosEufSimTblKernel, ↓reduceIte, Bool.false_or,
      PMF.mem_support_map_iff] at hx
    rcases hx with ⟨⟨_, ⟨st2, _⟩, _⟩, hx1, hx2⟩
    rcases Prod.mk.inj hx2 with ⟨rfl, hx3⟩; rcases Prod.mk.inj hx3 with ⟨hx4, _⟩
    rcases Prod.mk.inj hx4 with ⟨rfl, rfl⟩
    cases hlk : st0.val.1 word <;> simp only [hlk, PMF.mem_support_pure_iff,
      PMF.mem_support_map_iff, Prod.mk.injEq] at hx1
    · rcases hx1 with ⟨ans, -, rfl, ⟨rfl, _⟩, _⟩; exact aosTblInsert_card_le st0 word ans
    · rcases hx1 with ⟨-, ⟨rfl, _⟩, -⟩; simp
  | false =>
    simp only [OracleComp.withBadFlag, aosEufSimTblKernel, Bool.false_eq_true, ↓reduceIte,
      Bool.false_or, PMF.mem_support_map_iff] at hx
    rcases hx with ⟨⟨_, ⟨st2, _⟩, _⟩, hx1, hx2⟩
    rcases Prod.mk.inj hx2 with ⟨rfl, hx3⟩; rcases Prod.mk.inj hx3 with ⟨hx4, _⟩
    rcases Prod.mk.inj hx4 with ⟨rfl, rfl⟩
    by_cases hact : ((encRingSignQuery (decoderRingSignQuery.decode word) == word) &&
        ((decoderRingSignQuery.decode word).signer < ringW.length)) = true
    · simp only [hact, ↓reduceIte, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hx1
      rcases hx1 with ⟨ss, _, hs, _, _, ⟨rfl, _⟩, _⟩
      exact (aosTblInsert_foldl_card_le (aosSimPt F d ringW ringElems
        (decoderRingSignQuery.decode word).msg hs ss) hs (List.finRange m) st0).trans
          (by simp)
    · simp only [hact, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hx1
      rcases hx1 with ⟨-, ⟨rfl, _⟩, -⟩; simp

private lemma aosEufSimTbl_bad_run_le {d : F.Desc} {w m Q : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d)
    (prog : FunctionOracleComp Bool (List Bool × List Bool))
    (hQ : ProbOracleComp.IsQueryBounded prog Q) :
    (ProbOracleComp.runWith
        (OracleComp.withBadFlag (aosEufSimTblKernel F d w ringW ringElems))
        prog ((toAOSTbl w [], []), false)).toOuterMeasure {x | OracleComp.FlagBad x.2} ≤
      ((Q * m * Q + (Q * m).choose 2 : ℕ) : ENNReal) * (F.order d : ENNReal)⁻¹ := by
  have hle := ProbOracleComp.toOuterMeasure_bad_choose_two_cost_le
    (handler := OracleComp.withBadFlag (aosEufSimTblKernel F d w ringW ringElems))
    (bad := fun x : (AOSTblState w × List (List Bool)) × Bool => OracleComp.FlagBad x)
    (fun req => if req.1 then 0 else m) (fun req => if req.1 then 1 else 0)
    (fun s => s.1.1.val.2.card) (F.order d : ENNReal)⁻¹
    (aosEufSimTbl_bad_step_le F ringW ringElems) (aosEufSimTbl_hgrow F ringW ringElems)
    (isCostBounded_scale_elim hQ m _ (fun q => by cases q.1 <;> simp))
    (by simpa [mul_one] using isCostBounded_scale_elim hQ 1 _ (fun q => by cases q.1 <;> simp))
    (s := ((toAOSTbl w [], []), false)) (by simp [OracleComp.FlagBad])
  simpa [toAOSTbl] using hle

private lemma aosEufIdeal_to_simTbl {n : ℕ} {d : F.Desc} {w m Q : ℕ} [NeZero m]
    (ring : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ring i = sks i • F.generator d)
    (prog : FunctionOracleComp Bool (List Bool × List Bool))
    (hQ : ProbOracleComp.IsQueryBounded prog Q) :
    let ringW := List.ofFn fun i => F.encode d (ring i)
    let skWords := List.ofFn fun i => F.encScalar d (sks i)
    CloseTo
      ((ProbOracleComp.runWith (ringEufCmaStep F (fun _ => aosRingSignIdeal F) n d w ringW skWords)
          prog ([], [])).map (Prod.map id fun s => (toAOSTbl w s.1, s.2)))
      (ProbOracleComp.runWith
          (fun req st => (aosEufSimTblKernel F d w ringW ring req st).map (Prod.map id Prod.fst))
          prog (toAOSTbl w [], []))
      (((Q * m * Q + (Q * m).choose 2 : ℕ) : ℝ≥0) * (1 / F.order d : ℝ≥0)) := by
  intro ringW skWords
  have hm := runWith_map_snd
    (ringEufCmaStep F (fun _ => aosRingSignIdeal F) n d w ringW skWords)
    (fun req st => (aosEufIdealKernel F d w ringW skWords req st).map (Prod.map id Prod.fst))
    (fun s => (toAOSTbl w s.1, s.2))
    (fun req s => aosEufIdealKernel_map_fst F n d w ringW skWords req s) hQ ([], [])
  rw [← ProbOracleComp.runWith_withBadFlag_map_fst (aosEufIdealKernel F d w ringW skWords)
      _ (fun _ _ => rfl) prog (toAOSTbl w [], []) false] at hm
  have hR : ProbOracleComp.runWith
        (fun req st => (aosEufSimTblKernel F d w ringW ring req st).map (Prod.map id Prod.fst))
        prog (toAOSTbl w [], []) =
      (ProbOracleComp.runWith (OracleComp.withBadFlag (aosEufSimTblKernel F d w ringW ring))
        prog ((toAOSTbl w [], []), false)).map (Prod.map id Prod.fst) :=
    (ProbOracleComp.runWith_withBadFlag_map_fst (aosEufSimTblKernel F d w ringW ring)
      _ (fun _ _ => rfl) prog (toAOSTbl w [], []) false).symm
  have hIU := ProbOracleComp.identicalUntilBad_withBadFlag
    (aosEufIdealKernel F d w ringW skWords) (aosEufSimTblKernel F d w ringW ring)
    (fun req st aOut stOut => aosEufIdeal_eq_sim_good F ring sks hkeys req st stOut aOut)
  have hc := (hIU.closeTo_run prog ((toAOSTbl w [], []), false)).map (Prod.map id Prod.fst)
  rw [hIU.bad_eq] at hc
  rw [hm, hR]
  refine hc.mono ?_
  simpa [ENNReal.coe_mul, one_div] using aosEufSimTbl_bad_run_le F ringW ring prog hQ

private noncomputable def aosEufSimCacheKernel (d : F.Desc) (w : ℕ) {m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ring : Fin m → F.Carrier d) (req : Bool × List Bool)
    (st : List (List Bool × BitString w) × List (List Bool)) :
    PMF (List Bool × (List (List Bool × BitString w) × List (List Bool))) :=
  if req.1 then
    (memoize (fun _ => PMF.uniformOfFintype (BitString w)) req.2 st.1).map
      fun (ans, cache') => (List.ofFn ans, (cache', st.2))
  else
    let q := decoderRingSignQuery.decode req.2
    if (encRingSignQuery q == req.2) && (q.signer < ringW.length) then
      (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun ss =>
        (PMF.uniformOfFintype (Fin m → BitString w)).map fun hs =>
          let pts := aosSimPt F d ringW ring q.msg hs ss
          let updates := (List.finRange m).reverse.map fun off =>
            let idx : Fin m := ⟨(q.signer + off.val) % m, Nat.mod_lt _ (NeZero.pos m)⟩
            (pts idx, hs idx)
          let c0 := List.ofFn (hs ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩)
          let sigW := encAOSRingSigWord ⟨c0, List.ofFn fun i => F.encScalar d (ss i)⟩
          (sigW, (updates ++ st.1, q.msg :: st.2))
    else PMF.pure ([], st)

private lemma toAOSTbl_append_foldr {w : ℕ} (updates cache : List (List Bool × BitString w)) :
    toAOSTbl w (updates ++ cache) =
      updates.foldr (fun p acc => aosTblInsert acc p.1 p.2) (toAOSTbl w cache) := by
  induction updates with
  | nil => rfl
  | cons p tl ih => dsimp only [List.cons_append, List.foldr_cons]; rw [toAOSTbl_cons, ih]

private lemma aosTblInsert_foldl_ext {w : ℕ} {α : Type} (k : α → List Bool)
    (v : α → BitString w) (l : List α) (hk : (l.map k).Nodup) (st : AOSTblState w) :
    (l.foldl (fun acc x => aosTblInsert acc (k x) (v x)) st).val.2 =
        (l.map k).toFinset ∪ st.val.2 ∧
      ∀ z, (l.foldl (fun acc x => aosTblInsert acc (k x) (v x)) st).val.1 z =
        match l.find? (fun x => k x == z) with
        | some x => some (v x)
        | none => st.val.1 z := by
  induction l generalizing st with
  | nil => simp
  | cons x tl ih =>
    have hnd := List.nodup_cons.mp hk
    obtain ⟨hS, hV⟩ := ih hnd.2 (aosTblInsert st (k x) (v x))
    refine ⟨?_, fun z => ?_⟩
    · rw [List.foldl_cons, hS]
      ext y; simp only [List.map_cons, List.toFinset_cons, Finset.mem_union, Finset.mem_insert,
        aosTblInsert]; tauto
    · rw [List.foldl_cons, hV z, List.find?_cons]
      by_cases hxz : k x == z
      · have hxzEq : k x = z := beq_iff_eq.mp hxz
        have hnone : tl.find? (fun y => k y == z) = none :=
          List.find?_eq_none.mpr fun y hy hyz =>
            hnd.1 (List.mem_map.mpr ⟨y, hy, (beq_iff_eq.mp hyz).trans hxzEq.symm⟩)
        simp [hnone, aosTblInsert, hxzEq]
      · have hne : z ≠ k x := fun heq => hxz (beq_iff_eq.mpr heq.symm)
        simp [hxz, aosTblInsert, hne]

private lemma toAOSTbl_aosSimCache_eq_foldl {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ring : Fin m → F.Carrier d) (msg : List Bool)
    (hs : Fin m → BitString w) (ss : Fin m → ZMod (F.order d))
    (signer : ℕ) (cache : List (List Bool × BitString w))
    (hinj : Function.Injective (aosSimPt F d ringW ring msg hs ss)) :
    let pts := aosSimPt F d ringW ring msg hs ss
    let rot : Fin m → Fin m := fun off => ⟨(signer + off.val) % m, Nat.mod_lt _ (NeZero.pos m)⟩
    let updates := (List.finRange m).reverse.map fun off => (pts (rot off), hs (rot off))
    toAOSTbl w (updates ++ cache) =
      (List.finRange m).foldl (fun s i => aosTblInsert s (pts i) (hs i)) (toAOSTbl w cache) := by
  intro pts rot updates
  have hrotInj : Function.Injective rot := fun a b hab => by
    have hv : (signer + a.val) % m = (signer + b.val) % m := congrArg Fin.val hab
    have hz : ((signer + a.val : ℕ) : ZMod m) = ((signer + b.val : ℕ) : ZMod m) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hv
    push_cast at hz
    have hzv := congrArg ZMod.val (add_left_cancel hz)
    exact Fin.ext (by simpa [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt,
      Nat.mod_eq_of_lt b.isLt] using hzv)
  have hnd1 : ((List.finRange m).map pts).Nodup :=
    (List.nodup_finRange m).map hinj
  have hnd2 : (((List.finRange m).map rot).map pts).Nodup :=
    ((List.nodup_finRange m).map hrotInj).map hinj
  have hmem : ∀ i : Fin m, i ∈ (List.finRange m).map rot := fun i => by
    have hsurj : Function.Surjective rot := Finite.injective_iff_surjective.mp hrotInj
    obtain ⟨off, hoff⟩ := hsurj i
    exact List.mem_map.mpr ⟨off, List.mem_finRange off, hoff⟩
  have hfold : updates.foldr (fun p acc => aosTblInsert acc p.1 p.2) (toAOSTbl w cache) =
      ((List.finRange m).map rot).foldl (fun acc i => aosTblInsert acc (pts i) (hs i))
        (toAOSTbl w cache) := by
    dsimp only [updates]
    rw [List.foldr_map, List.foldr_reverse]
    dsimp only
    symm; exact List.foldl_map
  rw [toAOSTbl_append_foldr, hfold]
  obtain ⟨hS1, hV1⟩ := aosTblInsert_foldl_ext pts hs ((List.finRange m).map rot) hnd2
    (toAOSTbl w cache)
  obtain ⟨hS2, hV2⟩ := aosTblInsert_foldl_ext pts hs (List.finRange m) hnd1 (toAOSTbl w cache)
  refine Subtype.ext (Prod.ext (funext fun z => ?_) ?_)
  · rw [hV1 z, hV2 z]
    cases h1 : ((List.finRange m).map rot).find? (fun i => pts i == z) with
    | some i =>
      have hi : pts i == z := List.find?_some (p := fun j => pts j == z) h1
      have h2 : (List.finRange m).find? (fun j => pts j == z) = some i := by
        cases h2' : (List.finRange m).find? (fun j => pts j == z) with
        | some j =>
          have hj : pts j == z := List.find?_some (p := fun j => pts j == z) h2'
          exact congrArg some (hinj ((beq_iff_eq.mp hj).trans (beq_iff_eq.mp hi).symm))
        | none => exact False.elim (List.find?_eq_none.mp h2' i (List.mem_finRange i) hi)
      rw [h2]
    | none =>
      have h2 : (List.finRange m).find? (fun j => pts j == z) = none :=
        List.find?_eq_none.mpr fun j _ => List.find?_eq_none.mp h1 j (hmem j)
      rw [h2]
  · rw [hS1, hS2]
    congr 1; ext z; simp only [List.mem_toFinset]
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · rw [List.mem_map] at hz; rcases hz with ⟨i, _, rfl⟩
      exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    · rw [List.mem_map] at hz; rcases hz with ⟨i, _, rfl⟩
      exact List.mem_map.mpr ⟨i, hmem i, rfl⟩

private lemma aosEufSimCache_step_closeTo_simTbl_per_hs {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ring : Fin m → F.Carrier d)
    (q : RingSignQuery) (st : List (List Bool × BitString w) × List (List Bool))
    (hs : Fin m → BitString w) :
    let castT : List (List Bool × BitString w) × List (List Bool) →
        AOSTblState w × List (List Bool) := fun s => (toAOSTbl w s.1, s.2)
    let uSS := PMF.uniformOfFintype (Fin m → ZMod (F.order d))
    CloseTo
      (uSS.bind fun ss =>
        let pts := aosSimPt F d ringW ring q.msg hs ss
        let updates := (List.finRange m).reverse.map fun off =>
          let idx : Fin m := ⟨(q.signer + off.val) % m, Nat.mod_lt _ (NeZero.pos m)⟩
          (pts idx, hs idx)
        let c0 := List.ofFn (hs ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩)
        let sigW := encAOSRingSigWord ⟨c0, List.ofFn fun i => F.encScalar d (ss i)⟩
        PMF.pure (sigW, castT (updates ++ st.1, q.msg :: st.2)))
      (uSS.bind fun ss =>
        let pts := aosSimPt F d ringW ring q.msg hs ss
        let st' := (List.finRange m).foldl (fun s i => aosTblInsert s (pts i) (hs i))
          (toAOSTbl w st.1)
        let c0 := List.ofFn (hs ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩)
        let sigW := encAOSRingSigWord ⟨c0, List.ofFn fun i => F.encScalar d (ss i)⟩
        PMF.pure (sigW, (st', q.msg :: st.2)))
      ((m * (toAOSTbl w st.1).val.2.card + m.choose 2 : ℕ) * (F.order d : ENNReal)⁻¹) := by
  intro castT uSS
  refine (CloseTo.bind_right_tsum (err := fun ss =>
      if aosSimBad (toAOSTbl w st.1) (aosSimPt F d ringW ring q.msg hs ss) = true
      then 1 else 0) uSS fun ss _ => ?_).mono ?_
  · by_cases hb : aosSimBad (toAOSTbl w st.1) (aosSimPt F d ringW ring q.msg hs ss) = true
    · simp only [hb, ↓reduceIte]
      exact fun s => le_add_of_le_right (by
        rw [PMF.toOuterMeasure_apply]
        exact (tsum_le_tsum fun x =>
          Set.indicator_apply_le fun _ => le_rfl).trans_eq (PMF.tsum_coe _))
    · have hinj : Function.Injective (aosSimPt F d ringW ring q.msg hs ss) :=
        fun i j hij => by
          by_contra hne
          exact hb (Bool.or_eq_true _ _ |>.mpr (Or.inr (decide_eq_true_eq.mpr ⟨i, j, hne, hij⟩)))
      simp only [hb, Bool.false_eq_true, ↓reduceIte, castT,
        toAOSTbl_aosSimCache_eq_foldl F ringW ring q.msg hs ss q.signer st.1 hinj]
      exact CloseTo.refl _
  · have hbadSum : (∑' ss, uSS ss * if aosSimBad (toAOSTbl w st.1)
        (aosSimPt F d ringW ring q.msg hs ss) = true then (1 : ENNReal) else 0) =
        uSS.toOuterMeasure {ss | aosSimBad (toAOSTbl w st.1)
          (aosSimPt F d ringW ring q.msg hs ss) = true} := by
      rw [PMF.toOuterMeasure_apply]
      exact tsum_congr fun ss => by split_ifs <;> simp [*]
    refine le_trans (tsum_le_tsum fun ss => ?_) (le_of_eq hbadSum |>.trans
      (aosSimTbl_bad_per_hs F ringW ring q.msg (toAOSTbl w st.1) hs))
    split_ifs <;> simp

private lemma aosEufSimCache_step_closeTo_simTbl {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ring : Fin m → F.Carrier d) (req : Bool × List Bool)
    (st : List (List Bool × BitString w) × List (List Bool)) :
    let castT : List (List Bool × BitString w) × List (List Bool) →
        AOSTblState w × List (List Bool) := fun s => (toAOSTbl w s.1, s.2)
    CloseTo
      ((aosEufSimCacheKernel F d w ringW ring req st).map (Prod.map id castT))
      ((aosEufSimTblKernel F d w ringW ring req (castT st)).map (Prod.map id Prod.fst))
      ((m * st.1.length + m.choose 2 : ℕ) * (F.order d : ENNReal)⁻¹) := by
  intro castT
  rcases req with ⟨op, word⟩
  cases op with
  | true =>
    simp only [aosEufSimCacheKernel, aosEufSimTblKernel, ↓reduceIte, memoize]
    rcases hlk : st.1.lookup word with _ | ans
    · have hlk' : (toAOSTbl w st.1).val.1 word = none := hlk
      simp only [hlk', Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
        PMF.map_bind, PMF.pure_map, PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq,
        castT, toAOSTbl_cons]
      exact (CloseTo.refl _).mono bot_le
    · have hlk' : (toAOSTbl w st.1).val.1 word = some ans := hlk
      simp only [hlk', Probability.PMF.monad_pure_eq_pure, PMF.pure_map, Prod.map_apply, id_eq,
        castT]
      exact (CloseTo.refl _).mono bot_le
  | false =>
    by_cases hact : ((encRingSignQuery (decoderRingSignQuery.decode word) == word) &&
        ((decoderRingSignQuery.decode word).signer < ringW.length)) = true
    · have hact' : ((encRingSignQuery (decoderRingSignQuery.decode word) == word) &&
          ((decoderRingSignQuery.decode word).signer < ringW.length)) = true := hact
      set q := decoderRingSignQuery.decode word
      let uHS := PMF.uniformOfFintype (Fin m → BitString w)
      let uSS := PMF.uniformOfFintype (Fin m → ZMod (F.order d))
      dsimp only [aosEufSimCacheKernel, aosEufSimTblKernel]
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [q] at hact'
      simp only [hact', ↓reduceIte, PMF.map_bind, PMF.map_comp, Function.comp_def,
        Prod.map_apply, id_eq]
      conv => arg 1; arg 2; ext ss; rw [← PMF.bind_pure_comp]
      conv => arg 2; arg 2; ext ss; rw [← PMF.bind_pure_comp]
      rw [PMF.bind_comm, PMF.bind_comm uSS]
      have hcard : (toAOSTbl w st.1).val.2.card ≤ st.1.length := by
        simpa [toAOSTbl] using (List.toFinset_card_le (st.1.map Prod.fst)).trans_eq (by simp)
      refine (CloseTo.bind_right_tsum uHS fun hs _ =>
        aosEufSimCache_step_closeTo_simTbl_per_hs F ringW ring q st hs).mono ?_
      rw [ENNReal.tsum_mul_right, uHS.tsum_coe, one_mul]
      have hmCard : m * (toAOSTbl w st.1).val.2.card + m.choose 2 ≤ m * st.1.length + m.choose 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left m hcard) _
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmCard) bot_le
    · have hactF : ((encRingSignQuery (decoderRingSignQuery.decode word) == word) &&
          ((decoderRingSignQuery.decode word).signer < ringW.length)) = false :=
        Bool.eq_false_iff.mpr hact
      rw [aosEufSimCacheKernel, aosEufSimTblKernel]
      simp only [Bool.false_eq_true, ↓reduceIte, hactF, PMF.pure_map]
      exact (CloseTo.refl _).mono bot_le

private lemma aosEufSimCache_step_len_le {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ring : Fin m → F.Carrier d) (req : Bool × List Bool)
    (st : List (List Bool × BitString w) × List (List Bool))
    {x : List Bool × (List (List Bool × BitString w) × List (List Bool))}
    (hx : x ∈ (aosEufSimCacheKernel F d w ringW ring req st).support) :
    x.2.1.length ≤ st.1.length + m := by
  rcases req with ⟨op, word⟩
  cases op with
  | true =>
    simp only [aosEufSimCacheKernel, ↓reduceIte, PMF.mem_support_map_iff] at hx
    rcases hx with ⟨⟨_, c'⟩, hc', hcEq⟩
    cases Prod.mk.inj hcEq with | intro _ hst' =>
    rw [← hst']
    cases hlk : st.1.lookup word with
    | none =>
      rw [memoize_of_none _ _ _ hlk] at hc'
      simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hc'
      rcases hc' with ⟨_, _, hc'⟩
      dsimp only
      rw [(Prod.mk.inj hc').2]
      exact Nat.add_le_add_left (NeZero.pos m) _
    | some _ =>
      rw [memoize_of_some _ _ _ _ hlk] at hc'
      simp only [PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hc'
      dsimp only
      rw [(Prod.mk.inj hc').2]
      exact Nat.le_add_right _ _
  | false =>
    dsimp only [aosEufSimCacheKernel] at hx
    by_cases hact : ((encRingSignQuery (decoderRingSignQuery.decode word) == word) &&
        ((decoderRingSignQuery.decode word).signer < ringW.length)) = true
    · simp only [Bool.false_eq_true, ↓reduceIte, hact, PMF.mem_support_bind_iff,
        PMF.mem_support_map_iff] at hx
      rcases hx with ⟨_, _, _, _, _, rfl⟩; simp; omega
    · have hactF := Bool.eq_false_iff.mpr hact
      simp only [Bool.false_eq_true, ↓reduceIte, hactF, PMF.mem_support_pure_iff] at hx
      rw [Prod.mk.inj hx |>.2]; simp

private lemma runWith_query_inl {Query : Type} {spec : Query → Type} {σ : Type}
    (step : (q : Query) → σ → PMF (spec q × σ)) (u : ℕ) (st : σ) :
    ProbOracleComp.runWith step (OracleComp.query (Sum.inl u)) st =
      (ProbComp.unifOracle u).map (·, st) := by
  simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_query,
    OracleComp.sumHandler, StateT.run, StateT.lift, Probability.PMF.monad_bind_eq_bind,
    Probability.PMF.monad_pure_eq_pure, PMF.map]
  rfl

private lemma runWith_query_inr {Query : Type} {spec : Query → Type} {σ : Type}
    (step : (q : Query) → σ → PMF (spec q × σ)) (req : Query) (st : σ) :
    ProbOracleComp.runWith step (OracleComp.query (Sum.inr req)) st = step req st := by
  simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_query,
    OracleComp.sumHandler, StateT.run]

private lemma aosEufSimCache_run_len_le {d : F.Desc} {w m Q : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ring : Fin m → F.Carrier d)
    (prog : FunctionOracleComp Bool (List Bool × List Bool))
    (hQ : ProbOracleComp.IsQueryBounded prog Q)
    (st : List (List Bool × BitString w) × List (List Bool))
    {x : (List Bool × List Bool) × (List (List Bool × BitString w) × List (List Bool))}
    (hx : x ∈ (ProbOracleComp.runWith (aosEufSimCacheKernel F d w ringW ring) prog st).support) :
    x.2.1.length ≤ st.1.length + Q * m := by
  induction hQ generalizing st with
  | pure a _ =>
    simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hx
    rw [hx]; simp
  | liftBind q cont k hcont ih =>
    rcases q with u | req
    · rw [ProbOracleComp.runWith_bind, runWith_query_inl, PMF.bind_map,
        PMF.mem_support_bind_iff] at hx
      rcases hx with ⟨r, _, hr⟩
      simp only [Sum.elim_inl, add_zero]
      exact (ih r st hr).trans (by omega)
    · rw [ProbOracleComp.runWith_bind, runWith_query_inr, PMF.mem_support_bind_iff] at hx
      rcases hx with ⟨⟨a, st'⟩, hstep, hcont'⟩
      have h1 := aosEufSimCache_step_len_le F ringW ring req st hstep
      dsimp only at h1
      simp only [Sum.elim_inr]
      exact (ih a st' hcont').trans (by rw [Nat.add_mul, one_mul]; omega)

private lemma aosEufSimCache_step_sum_le {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ring : Fin m → F.Carrier d) (req : Bool × List Bool)
    (st : List (List Bool × BitString w) × List (List Bool)) (k : ℕ) :
    ∑' p, (aosEufSimCacheKernel F d w ringW ring req st) p *
        (((k * (m * (p.2.1.length + k * m) + m.choose 2) : ℕ) : ENNReal) *
          (F.order d : ENNReal)⁻¹) ≤
      ((k * (m * (st.1.length + m + k * m) + m.choose 2) : ℕ) : ENNReal) *
        (F.order d : ENNReal)⁻¹ := by
  have hsub : ∀ p ∈ (aosEufSimCacheKernel F d w ringW ring req st).support,
      ((k * (m * (p.2.1.length + k * m) + m.choose 2) : ℕ) : ENNReal) * (F.order d : ENNReal)⁻¹ ≤
      ((k * (m * (st.1.length + m + k * m) + m.choose 2) : ℕ) : ENNReal) *
        (F.order d : ENNReal)⁻¹ := fun p hp => by
    have hlen := aosEufSimCache_step_len_le F ringW ring req st hp
    have hm : k * (m * (p.2.1.length + k * m) + m.choose 2) ≤
        k * (m * (st.1.length + m + k * m) + m.choose 2) :=
      Nat.mul_le_mul_left k (Nat.add_le_add_right
        (Nat.mul_le_mul_left m (Nat.add_le_add_right hlen _)) _)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) bot_le
  calc _ ≤ ∑' p, (aosEufSimCacheKernel F d w ringW ring req st) p *
        ((k * (m * (st.1.length + m + k * m) + m.choose 2) : ℕ) * (F.order d : ENNReal)⁻¹) :=
      tsum_le_tsum fun p => by
        by_cases hp : p ∈ (aosEufSimCacheKernel F d w ringW ring req st).support
        · exact mul_le_mul_of_nonneg_left (hsub p hp) bot_le
        · have h0 : aosEufSimCacheKernel F d w ringW ring req st p = 0 := by
            rw [PMF.apply_eq_zero_iff]; exact hp
          simp [h0]
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private lemma aosEufSimCache_closeTo_simTbl_aux {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ring : Fin m → F.Carrier d)
    {k : ℕ} (p : FunctionOracleComp Bool (List Bool × List Bool))
    (hp : ProbOracleComp.IsQueryBounded p k)
    (st : List (List Bool × BitString w) × List (List Bool)) :
    let castT : List (List Bool × BitString w) × List (List Bool) →
        AOSTblState w × List (List Bool) := fun s => (toAOSTbl w s.1, s.2)
    CloseTo
      ((ProbOracleComp.runWith (aosEufSimCacheKernel F d w ringW ring) p st).map
        (Prod.map id castT))
      (ProbOracleComp.runWith
        (fun req s => (aosEufSimTblKernel F d w ringW ring req s).map (Prod.map id Prod.fst))
        p (castT st))
      ((k * (m * (st.1.length + k * m) + m.choose 2) : ℕ) * (F.order d : ENNReal)⁻¹) := by
  intro castT
  induction hp generalizing st with
  | pure a _ =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
    exact fun _ => le_add_of_nonneg_right bot_le
  | liftBind q cont k hcont ih =>
    rcases q with u | req
    · rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind, PMF.map_bind,
        runWith_query_inl, runWith_query_inl, PMF.bind_map, PMF.bind_map]
      simp only [Function.comp_def, Sum.elim_inl, add_zero]
      exact CloseTo.bind_right _ fun r _ => ih r st
    · rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind, PMF.map_bind,
        runWith_query_inr, runWith_query_inr]
      have h1 : CloseTo
          ((aosEufSimCacheKernel F d w ringW ring req st).bind fun p =>
            (ProbOracleComp.runWith (aosEufSimCacheKernel F d w ringW ring) (cont p.1)
              p.2).map (Prod.map id castT))
          ((aosEufSimCacheKernel F d w ringW ring req st).bind fun p =>
            ProbOracleComp.runWith (fun req s => (aosEufSimTblKernel F d w ringW ring req s).map
              (Prod.map id Prod.fst)) (cont p.1) (castT p.2))
          ((k * (m * (st.1.length + m + k * m) + m.choose 2) : ℕ) * (F.order d : ENNReal)⁻¹) :=
        (CloseTo.bind_right_tsum (aosEufSimCacheKernel F d w ringW ring req st)
          fun p _ => ih p.1 p.2).mono (aosEufSimCache_step_sum_le F ringW ring req st k)
      have h2 := CloseTo.bind_left (aosEufSimCache_step_closeTo_simTbl F ringW ring req st)
        fun p => ProbOracleComp.runWith
          (fun req s => (aosEufSimTblKernel F d w ringW ring req s).map (Prod.map id Prod.fst))
          (cont p.1) p.2
      have hm' : ((aosEufSimCacheKernel F d w ringW ring req st).bind fun p =>
            ProbOracleComp.runWith (fun req s => (aosEufSimTblKernel F d w ringW ring req s).map
              (Prod.map id Prod.fst)) (cont p.1) (castT p.2)) =
          ((aosEufSimCacheKernel F d w ringW ring req st).map (Prod.map id castT)).bind
            fun p => ProbOracleComp.runWith (fun req s =>
              (aosEufSimTblKernel F d w ringW ring req s).map (Prod.map id Prod.fst))
              (cont p.1) p.2 := by rw [PMF.bind_map]; rfl
      rw [hm'] at h1
      refine (h1.trans h2).mono ?_
      have hnat : k * (m * (st.1.length + m + k * m) + m.choose 2) +
          (m * st.1.length + m.choose 2) ≤
          (k + 1) * (m * (st.1.length + (k + 1) * m) + m.choose 2) := by
        ring_nf; nlinarith
      simp only [Sum.elim_inr]; rw [← add_mul]
      simpa only [Nat.cast_add] using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnat) bot_le

private lemma aosEufSimCache_closeTo_simTbl {d : F.Desc} {w m Q : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ring : Fin m → F.Carrier d)
    (prog : FunctionOracleComp Bool (List Bool × List Bool))
    (hQ : ProbOracleComp.IsQueryBounded prog Q) :
    let castT : List (List Bool × BitString w) × List (List Bool) →
        AOSTblState w × List (List Bool) := fun s => (toAOSTbl w s.1, s.2)
    CloseTo
      ((ProbOracleComp.runWith (aosEufSimCacheKernel F d w ringW ring) prog ([], [])).map
        (Prod.map id castT))
      (ProbOracleComp.runWith
        (fun req s => (aosEufSimTblKernel F d w ringW ring req s).map (Prod.map id Prod.fst))
        prog (toAOSTbl w [], []))
      ((Q * (m * (Q * m) + m.choose 2) : ℕ) * (F.order d : ENNReal)⁻¹) := by
  simpa using aosEufSimCache_closeTo_simTbl_aux F ringW ring prog hQ ([], [])

private lemma aosSimPoint_eq_aosSimPt {d : F.Desc} {w m : ℕ} [NeZero m]
    (ring : Fin m → F.Carrier d) (msg : List Bool) (hs : Fin m → BitString w)
    (ss : Fin m → ZMod (F.order d)) (signer offset : ℕ) :
    let ringW := List.ofFn fun j => F.encode d (ring j)
    let raw : RingSimRaw := ⟨List.ofFn fun j => List.ofFn (hs j), [],
      List.ofFn fun j => (ss j).val⟩
    let i : Fin m := ⟨(signer + offset) % m, Nat.mod_lt _ (NeZero.pos m)⟩
    encRingHashInput ⟨ringW, msg, aosSimPoint F d ringW w signer raw offset⟩ =
      aosSimPt F d ringW ring msg hs ss i := by
  intro ringW raw i
  have hlen : ringW.length = m := by simp [ringW]
  have hpIdx : (i.val + m - 1) % m < m := Nat.mod_lt _ (NeZero.pos m)
  have hhGet : raw.hs[(i.val + m - 1) % m]?.getD [] =
      List.ofFn (hs ⟨(i.val + m - 1) % m, hpIdx⟩) := by
    simp [raw, hpIdx]
  have hsGet : raw.ss[i.val]?.getD 0 % F.order d = (ss i).val := by
    simp [raw, i.isLt, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  have hpkGet : ringW[i.val]?.getD [] = F.encode d (ring i) := by
    simp [ringW, i.isLt]
  have hcEq : ((ofBits (takeBitsNat w (raw.hs[(i.val + m - 1) % m]?.getD [])) : ℕ) :
      ZMod (F.order d)) = aosSimChallengeIn F d hs i := by
    rw [hhGet, takeBitsNat_eq, List.take_of_length_le (by simp : (List.ofFn _).length ≤ w)]
    simp [aosSimChallengeIn]
  dsimp only [aosSimPoint, aosSimPt]
  rw [hlen, show (signer + offset) % m = i.val from rfl, hsGet, hpkGet, F.smul_encode,
    F.smul_encode, F.add_encode, Nat.mod_mod, ZMod.natCast_mod,
    ZMod.natCast_sub_mod_eq_neg, hcEq]
  simp [sub_eq_add_neg, neg_smul]

private lemma aosEufSimCache_step_lhs {d : F.Desc} {w m : ℕ} [NeZero m]
    (ring : Fin m → F.Carrier d) (word : List Bool)
    (st : List (List Bool × BitString w) × List (List Bool))
    (hact : ((encRingSignQuery (decoderRingSignQuery.decode word) == word) &&
      ((decoderRingSignQuery.decode word).signer <
        (List.ofFn fun i => F.encode d (ring i)).length)) = true) :
    let ringW := List.ofFn fun i => F.encode d (ring i)
    let castSt : List (List Bool × BitString w) × List (List Bool) →
        List (List Bool × List Bool) × List (List Bool) :=
      fun s => (s.1.map fun p => (p.1, List.ofFn p.2), s.2)
    ((aosEufSimCacheKernel F d w ringW ring (false, word) st).map (Prod.map id castSt)) =
      ((PMF.uniformOfFintype (Fin m → ZMod (F.order d))).map
        (fun ss => List.ofFn fun i => (ss i).val)).bind fun ss =>
          (PMF.uniformOfFintype (Fin m → BitString w)).map fun hs =>
            let q := decoderRingSignQuery.decode word
            let res := aosSimBuild F d ringW w q.signer q.msg
              ⟨List.ofFn (fun j => List.ofFn (hs j)), [], ss⟩
            (res.2, (res.1 ++ st.1.map fun p => (p.1, List.ofFn p.2), q.msg :: st.2)) := by
  intro ringW castSt
  have hlen : ringW.length = m := by simp [ringW]
  have hact' : ((encRingSignQuery (decoderRingSignQuery.decode word) == word) &&
      ((decoderRingSignQuery.decode word).signer < ringW.length)) = true := hact
  dsimp only [aosEufSimCacheKernel]
  simp only [Bool.false_eq_true, hact', ↓reduceIte]
  simp only [PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun ss => ?_)
  simp only [← PMF.bind_pure_comp, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun hs => congrArg PMF.pure ?_)
  simp only [aosSimBuild, cdsSimResps, hlen, takeBitsNat_eq,
    List.take_of_length_le (by simp : (List.ofFn (hs _)).length ≤ w), List.getD,
    List.getElem?_ofFn, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one, ↓reduceDIte,
    Option.getD_some, Prod.map_apply, id_eq, castSt]
  refine Prod.ext (congrArg encAOSRingSigWord (congrArg (AOSRingSigWord.mk _) ?_))
      (Prod.ext ?_ rfl)
  · refine List.ext_getElem (by simp [hlen]) fun k hk _ => ?_
    have hkm : k < m := by simpa [hlen] using hk
    simp only [hkm, PrimeOrderGroupFamily.encScalar, List.getElem_ofFn, List.getElem_map,
      List.getElem_zipIdx, zero_add, Option.getD_some, ↓reduceDIte]
    exact congrArg Nat.bits (Nat.mod_eq_of_lt (ZMod.val_lt _)).symm
  rw [List.map_append, List.map_map]
  have hsub : List.map (fun x : List Bool × ℕ => (encRingHashInput
      ⟨ringW, (decoderRingSignQuery.decode word).msg, aosSimPoint F d ringW w
        (decoderRingSignQuery.decode word).signer
        ⟨List.ofFn fun j => List.ofFn (hs j), [], List.ofFn fun i => (ss i).val⟩ x.2⟩,
      List.take w (List.ofFn (hs ⟨((decoderRingSignQuery.decode word).signer + x.2) % m,
        Nat.mod_lt _ (NeZero.pos m)⟩)))) ringW.zipIdx =
      (List.finRange m).map fun off =>
        let idx : Fin m := ⟨((decoderRingSignQuery.decode word).signer + off.val) % m,
          Nat.mod_lt _ (NeZero.pos m)⟩
        (aosSimPt F d ringW ring (decoderRingSignQuery.decode word).msg hs ss idx,
          List.ofFn (hs idx)) := by
    refine List.ext_getElem (by simp [hlen]) fun k hk _ => ?_
    have hkm : k < m := by simpa [hlen] using hk
    simp only [List.getElem_map, List.getElem_zipIdx, zero_add, List.getElem_finRange,
      List.take_of_length_le (by simp : (List.ofFn (hs _)).length ≤ w)]
    exact Prod.ext (aosSimPoint_eq_aosSimPt F ring (decoderRingSignQuery.decode word).msg
      hs ss (decoderRingSignQuery.decode word).signer k) rfl
  rw [List.map_reverse, List.map_reverse]
  simp only [Function.comp_def, Nat.mod_lt _ (NeZero.pos m), ↓reduceDIte, Option.getD_some]
  exact congrArg (· ++ _) (congrArg List.reverse hsub.symm)

private lemma aosEufSimCache_step_rhs {n : ℕ} {d : F.Desc} {w m : ℕ}
    (ring : Fin m → F.Carrier d) (word : List Bool)
    (st : List (List Bool × BitString w) × List (List Bool))
    (hact : ((encRingSignQuery (decoderRingSignQuery.decode word) == word) &&
      ((decoderRingSignQuery.decode word).signer <
        (List.ofFn fun i => F.encode d (ring i)).length)) = true) :
    let ringW := List.ofFn fun i => F.encode d (ring i)
    let castSt : List (List Bool × BitString w) × List (List Bool) →
        List (List Bool × List Bool) × List (List Bool) :=
      fun s => (s.1.map fun p => (p.1, List.ofFn p.2), s.2)
    ringForkStepSampleExp F true d n w ringW (false, word) (castSt st) =
      ((ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).map
        (List.map (· % F.order d))).bind fun ss =>
          (PMF.uniformOfFintype (Fin m → BitString w)).map fun hs =>
            let q := decoderRingSignQuery.decode word
            let res := aosSimBuild F d ringW w q.signer q.msg
              ⟨List.ofFn (fun j => List.ofFn (hs j)), [], ss⟩
            (res.2, (res.1 ++ st.1.map fun p => (p.1, List.ofFn p.2), q.msg :: st.2)) := by
  intro ringW castSt
  have hlen : ringW.length = m := by simp [ringW]
  have hact' : ((encRingSignQuery (decoderRingSignQuery.decode word) == word) &&
      ((decoderRingSignQuery.decode word).signer < ringW.length)) = true := hact
  dsimp only [ringForkStepSampleExp]
  simp only [Bool.false_eq_true, hact', ↓reduceIte]
  simp only [sampleRingSimRaw, hlen, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_replicate_sampleList, PMF.map_bind, PMF.bind_map, PMF.pure_map,
    Function.comp_def]
  conv_rhs =>
    simp only [← PMF.bind_pure_comp, Function.comp_def]
    rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun hs => ?_)
  have hmod : ∀ (hs' : Fin m → BitString w) (cs ss : List ℕ),
      aosSimBuild F d ringW w (decoderRingSignQuery.decode word).signer
        (decoderRingSignQuery.decode word).msg ⟨List.map List.ofFn (List.ofFn hs'), cs, ss⟩ =
      aosSimBuild F d ringW w (decoderRingSignQuery.decode word).signer
        (decoderRingSignQuery.decode word).msg
        ⟨List.ofFn fun j => List.ofFn (hs' j), [], ss.map (· % F.order d)⟩ := by
    intro hs' cs ss
    have hget : ∀ k : ℕ,
        (ss.map (· % F.order d))[k]?.getD 0 % F.order d = ss[k]?.getD 0 % F.order d :=
      fun k => by rcases hk : ss[k]? with _ | v <;> simp [hk]
    have hgetD : ∀ k : ℕ,
        (ss.map (· % F.order d)).getD k 0 % F.order d = ss.getD k 0 % F.order d :=
      fun k => by simp only [List.getD_eq_getElem?_getD, hget]
    simp only [aosSimBuild, cdsSimResps, aosSimPoint, List.map_ofFn,
      Function.comp_def, hget, hgetD]
  simp_rw [hmod, PMF.bind_const]; rfl

private lemma aosEufSimCache_step_closeTo_forkSampleExp {n : ℕ} {d : F.Desc} {w m : ℕ} [NeZero m]
    (ring : Fin m → F.Carrier d) (req : Bool × List Bool)
    (st : List (List Bool × BitString w) × List (List Bool)) :
    let ringW := List.ofFn fun i => F.encode d (ring i)
    let castSt : List (List Bool × BitString w) × List (List Bool) →
        List (List Bool × List Bool) × List (List Bool) :=
      fun s => (s.1.map fun p => (p.1, List.ofFn p.2), s.2)
    CloseTo
      ((aosEufSimCacheKernel F d w ringW ring req st).map (Prod.map id castSt))
      (ringForkStepSampleExp F true d n w ringW req (castSt st))
      ((m : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) := by
  intro ringW castSt
  rcases req with ⟨op, word⟩
  cases op with
  | true =>
    dsimp only [castSt]
    simp only [aosEufSimCacheKernel, ringForkStepSampleExp, ↓reduceIte, memoize,
      list_lookup_map_snd]
    cases hlk : st.1.lookup word with
    | none =>
      dsimp only
      simp only [Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
        PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq]
      rw [← PMF.bind_pure_comp (f := fun wAns => (List.ofFn wAns,
        (word, List.ofFn wAns) :: st.1.map fun p => (p.1, List.ofFn p.2), st.2))]
      exact (CloseTo.refl _).mono bot_le
    | some ans =>
      dsimp only
      simp only [Probability.PMF.monad_pure_eq_pure, PMF.pure_map, Prod.map_apply, id_eq]
      exact (CloseTo.refl _).mono bot_le
  | false =>
    by_cases hact : ((encRingSignQuery (decoderRingSignQuery.decode word) == word) &&
        ((decoderRingSignQuery.decode word).signer < ringW.length)) = true
    · have hclose : CloseTo
          ((PMF.uniformOfFintype (Fin m → ZMod (F.order d))).map
            (fun ss => List.ofFn fun i => (ss i).val))
          ((ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).map
            (List.map (· % F.order d)))
          ((m : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) := by
        have hc := (closeTo_replicate_sampleExp_mod_uniform F n d m).symm
        rw [ProbComp.eval_replicate_iid, ProbComp.eval_uniform, PMF.iid_eq_pi,
          Probability.PMF.pi_uniformOfFintype, PMF.map_comp, Function.comp_def] at hc
        simpa only [List.map_ofFn, Function.comp_def] using hc
      have hpair := hclose.bind fun ss _ =>
        (CloseTo.refl (PMF.uniformOfFintype (Fin m → BitString w))).map fun hs =>
          let q := decoderRingSignQuery.decode word
          let res := aosSimBuild F d ringW w q.signer q.msg
            ⟨List.ofFn (fun j => List.ofFn (hs j)), [], ss⟩
          (res.2, (res.1 ++ st.1.map fun p => (p.1, List.ofFn p.2), q.msg :: st.2))
      rw [aosEufSimCache_step_lhs F ring word st hact,
        aosEufSimCache_step_rhs F ring word st hact]
      simpa using hpair
    · have hactF : ((encRingSignQuery (decoderRingSignQuery.decode word) == word) &&
          ((decoderRingSignQuery.decode word).signer < ringW.length)) = false :=
        Bool.eq_false_iff.mpr hact
      rw [aosEufSimCacheKernel, ringForkStepSampleExp]
      simp only [Bool.false_eq_true, ↓reduceIte, hactF, PMF.pure_map, Prod.map_apply, id_eq]
      exact (CloseTo.refl _).mono bot_le

private lemma aosEufSimCache_closeTo_forkSampleExp {n : ℕ} {d : F.Desc} {w m Q : ℕ} [NeZero m]
    (ring : Fin m → F.Carrier d) (prog : FunctionOracleComp Bool (List Bool × List Bool))
    (hQ : ProbOracleComp.IsQueryBounded prog Q) :
    let ringW := List.ofFn fun i => F.encode d (ring i)
    let castSt : List (List Bool × BitString w) × List (List Bool) →
        List (List Bool × List Bool) × List (List Bool) :=
      fun s => (s.1.map fun p => (p.1, List.ofFn p.2), s.2)
    CloseTo
      ((ProbOracleComp.runWith (aosEufSimCacheKernel F d w ringW ring) prog ([], [])).map
        (Prod.map id castSt))
      (ProbOracleComp.runWith (fun q s => ringForkStepSampleExp F true d n w ringW q s)
        prog ([], []))
      ((Q : ℝ≥0) * ((m : ℝ≥0) * (1 / 2 ^ n : ℝ≥0))) := by
  exact closeTo_runWith_map_state
    (aosEufSimCacheKernel F d w (List.ofFn fun i => F.encode d (ring i)) ring)
    (fun q s => ringForkStepSampleExp F true d n w (List.ofFn fun i => F.encode d (ring i)) q s)
    (fun s => (s.1.map fun p => (p.1, List.ofFn p.2), s.2))
    ((m : ℝ≥0) * (1 / 2 ^ n : ℝ≥0))
    (fun req st => aosEufSimCache_step_closeTo_forkSampleExp F ring req st) prog hQ ([], [])

private noncomputable def aosWalkTbl (d : F.Desc) (w : ℕ) (ringW : List (List Bool))
    (msg : List Bool) (resps : List (List Bool)) :
    ℕ → ℕ → List Bool → AOSTblState w → PMF (List Bool)
  | 0, _, c, _ => PMF.pure c
  | count + 1, start, c, st =>
    let pt := encRingHashInput ⟨ringW, msg,
      F.schnorrRecoverCommitBits (d, ringW.getD start [], c, resps.getD start [])⟩
    match st.val.1 pt with
    | some ans => aosWalkTbl d w ringW msg resps count (start + 1) (List.ofFn ans) st
    | none => (PMF.uniformOfFintype (BitString w)).bind fun ans =>
        aosWalkTbl d w ringW msg resps count (start + 1) (List.ofFn ans) (aosTblInsert st pt ans)

private lemma wordCacheRunWith_aosWalkStep_eq_aosWalkTbl (d : F.Desc) (w : ℕ)
    (ringW : List (List Bool)) (msg : List Bool) (resps : List (List Bool))
    (count start : ℕ) (c0 : List Bool) (cache : List (List Bool × BitString w)) :
    ((wordCacheRunWith w (OracleComp.iterate count (aosWalkStep F d w ringW msg resps)
        (start, c0)) cache).map fun x => x.1.2) =
      aosWalkTbl F d w ringW msg resps count start c0 (toAOSTbl w cache) := by
  induction count generalizing start c0 cache with
  | zero => simp [wordCacheRunWith, OracleComp.iterate_zero, aosWalkTbl]
  | succ count ih =>
    rw [OracleComp.iterate_succ_bind]
    simp only [wordCacheRunWith, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.map_bind, memoize,
      aosWalkStep, aosWalkTbl]
    rcases hlk : cache.lookup (encRingHashInput ⟨ringW, msg,
        F.schnorrRecoverCommitBits (d, ringW.getD start [], c0, resps.getD start [])⟩) with
      _ | ans
    · have hlk' : (toAOSTbl w cache).val.1 (encRingHashInput ⟨ringW, msg,
          F.schnorrRecoverCommitBits (d, ringW.getD start [], c0, resps.getD start [])⟩) =
          none := hlk
      simp only [hlk', PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_comp,
        PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, Prod.map_apply, id_eq]
      refine congrArg (PMF.bind _) (funext fun ans => ?_)
      rw [List.take_of_length_le (by simp : (List.ofFn ans).length ≤ w), ← toAOSTbl_cons]
      exact ih (start + 1) (List.ofFn ans) _
    · have hlk' : (toAOSTbl w cache).val.1 (encRingHashInput ⟨ringW, msg,
          F.schnorrRecoverCommitBits (d, ringW.getD start [], c0, resps.getD start [])⟩) =
          some ans := hlk
      simp only [hlk', PMF.monad_pure_eq_pure, PMF.pure_map, PMF.pure_bind, Prod.map_apply,
        id_eq]
      rw [List.take_of_length_le (by simp : (List.ofFn ans).length ≤ w)]
      exact ih (start + 1) (List.ofFn ans) cache

private noncomputable def aosVerifyFinishAOSTbl (d : F.Desc) (ringW : List (List Bool))
    (w : ℕ) (st : AOSTblState w × List (List Bool)) (msg sig : List Bool) : PMF Bool :=
  let s := decoderAOSRingSigWord.decode sig
  if aosVerifyPrecheckWord F d ringW w sig && !st.2.contains msg then
    (aosWalkTbl F d w ringW msg s.resps ringW.length 0 s.c0 st.1).map fun cEnd => cEnd == s.c0
  else PMF.pure false

private lemma aosVerifyFinishTable_eq_aosTbl (d : F.Desc) (ringW : List (List Bool))
    (w : ℕ) (st : List (List Bool × BitString w) × List (List Bool)) (msg sig : List Bool) :
    aosVerifyFinishTable F d ringW w st msg sig =
      aosVerifyFinishAOSTbl F d ringW w (toAOSTbl w st.1, st.2) msg sig := by
  dsimp only [aosVerifyFinishTable, aosVerifyFinishAOSTbl, aosRingVerify]
  have hpre : ((encAOSRingSigWord (decoderAOSRingSigWord.decode sig) == sig) &&
      !ringW.isEmpty && ((decoderAOSRingSigWord.decode sig).resps.length == ringW.length) &&
      ((decoderAOSRingSigWord.decode sig).c0.length == w) &&
      (decoderAOSRingSigWord.decode sig).resps.all (fun s => isCanonicalScalar (F.order d) s)) =
      aosVerifyPrecheckWord F d ringW w sig := rfl
  rw [hpre]
  by_cases hc : (aosVerifyPrecheckWord F d ringW w sig && !st.2.contains msg) = true
  · have hm : msg ∉ st.2 := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      simpa [List.contains_iff_mem] using hc.2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    simp only [hc.1, hc.2, ↓reduceIte, Bool.not_true, Bool.false_eq_true, wordCacheRunWith,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map]
    rw [← wordCacheRunWith_aosWalkStep_eq_aosWalkTbl, PMF.map_comp]
    simp only [← PMF.bind_pure_comp, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun x => ?_)
    simp [hm, beq_eq_decide]
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [Bool.and_eq_false_iff] at hcF
    rcases hcF with h1 | h2
    · simp [h1, wordCacheRunWith]
    · simp only [Bool.not_eq_false'] at h2
      have hm : msg ∈ st.2 := List.contains_iff_mem.mp h2
      simp only [hc, Bool.false_eq_true, ↓reduceIte, hm, wordCacheRunWith,
        decide_false, not_true, and_false]
      exact PMF.map_const _ false

private noncomputable def aosEufErr (Q m n w0 : ℕ) : ℝ≥0 :=
  (Q : ℝ≥0) * (((m + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) +
    ((Q * m * Q + (Q * m).choose 2 : ℕ) : ℝ≥0) * (1 / 2 ^ w0 : ℝ≥0) +
    ((Q * (m * (Q * m) + m.choose 2) : ℕ) : ℝ≥0) * (1 / 2 ^ w0 : ℝ≥0) +
    (Q : ℝ≥0) * ((m : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) +
    ((m * (Q * m + m) : ℕ) : ℝ≥0) * (1 / 2 ^ w0 : ℝ≥0)

private lemma negligible_aosEufErr {w Q m : ℕ → ℕ} (hw : ∀ n, n ≤ w n)
    (hQ : PolynomiallyBounded Q) (hm : PolynomiallyBounded m) :
    Negligible (fun n => aosEufErr (Q n) (m n) n (w n)) := by
  have hpow : Negligible (fun n => (1 / 2 ^ n : ℝ≥0)) := by
    simpa [one_div, inv_pow] using negligible_geometric (show (1 / 2 : ℝ≥0) < 1 by norm_num)
  have hpowW : Negligible (fun n => (1 / 2 ^ w n : ℝ≥0)) :=
    negligible_of_le hpow fun n => one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.pow_le_pow_right (by omega) (hw n))
  have hch : ∀ f : ℕ → ℕ, PolynomiallyBounded f →
      PolynomiallyBounded (fun n => (f n).choose 2) := fun f hf =>
    (hf.mul hf).mono (Filter.Eventually.of_forall fun n => by
      simpa [Nat.choose_two_right] using
        (Nat.div_le_self (f n * (f n - 1)) 2).trans (Nat.mul_le_mul_left (f n) (Nat.sub_le _ _)))
  have hqm : PolynomiallyBounded (fun n => Q n * m n) := hQ.mul hm
  have h1 := negligible_poly_mul (hQ.mul (hm.add (PolynomiallyBounded.const 1))) hpow
  have h2 := negligible_poly_mul ((hqm.mul hQ).add (hch _ hqm)) hpowW
  have h3 := negligible_poly_mul (hQ.mul ((hm.mul hqm).add (hch _ hm))) hpowW
  have h4 := negligible_poly_mul hqm hpow
  have h5 := negligible_poly_mul (hm.mul (hqm.add hm)) hpowW
  convert ((((h1.add h2).add h3).add h4).add h5) using 1
  ext n; simp [aosEufErr, mul_assoc]

private lemma aosEuf_simCache_finish_le_check {d : F.Desc} {w m Q : ℕ} [NeZero m]
    (ring : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ring i = sks i • F.generator d) (hskNz : ∀ i, sks i ≠ 0)
    (hwq : 2 ^ w ≤ F.order d) (prog : FunctionOracleComp Bool (List Bool × List Bool))
    (hQ : ProbOracleComp.IsQueryBounded prog Q) :
    let ringW := List.ofFn fun i => F.encode d (ring i)
    let castSt : List (List Bool × BitString w) × List (List Bool) →
        List (List Bool × List Bool) × List (List Bool) :=
      fun s => (s.1.map fun p => (p.1, List.ofFn p.2), s.2)
    ((ProbOracleComp.runWith (aosEufSimCacheKernel F d w ringW ring) prog ([], [])).bind
        fun ((msg, sig), st) => aosVerifyFinishTable F d ringW w st msg sig) true ≤
      ((ProbOracleComp.runWith (aosEufSimCacheKernel F d w ringW ring) prog ([], [])).bind
        fun ((msg, sig), st) => aosCheckFinish F d ringW w (castSt st) msg sig) true +
        ((m * (Q * m + m) : ℕ) : ENNReal) * (2 ^ w : ENNReal)⁻¹ := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  intro ringW castSt
  calc ((ProbOracleComp.runWith (aosEufSimCacheKernel F d w ringW ring) prog ([], [])).bind
        fun ((msg, sig), st) => aosVerifyFinishTable F d ringW w st msg sig) true
      ≤ ∑' out, (ProbOracleComp.runWith (aosEufSimCacheKernel F d w ringW ring) prog ([], [])) out *
          ((aosCheckFinish F d ringW w (castSt out.2) out.1.1 out.1.2) true +
            ((m * (Q * m + m) : ℕ) : ENNReal) * (2 ^ w : ENNReal)⁻¹) := by
        rw [PMF.bind_apply]
        refine tsum_le_tsum fun out => ?_
        by_cases hs : out ∈ (ProbOracleComp.runWith (aosEufSimCacheKernel F d w ringW ring)
            prog ([], [])).support
        · have hlen : out.2.1.length ≤ Q * m := by
            simpa using aosEufSimCache_run_len_le F ringW ring prog hQ ([], []) hs
          have hmul : m * (out.2.1.length + m) ≤ m * (Q * m + m) :=
            Nat.mul_le_mul_left m (Nat.add_le_add_right hlen m)
          have hf := (aosEuf_finishTable_le_check F hwq ring sks hkeys hskNz out.2 out.1.1
            out.1.2).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr hmul) (bot_le : (0 : ENNReal) ≤ (2 ^ w : ENNReal)⁻¹)))
          exact mul_le_mul_of_nonneg_left hf bot_le
        · have h0 : ProbOracleComp.runWith (aosEufSimCacheKernel F d w ringW ring) prog
              ([], []) out = 0 := by rw [PMF.apply_eq_zero_iff]; exact hs
          simp [h0]
    _ = ((ProbOracleComp.runWith (aosEufSimCacheKernel F d w ringW ring) prog ([], [])).bind
          fun ((msg, sig), st) => aosCheckFinish F d ringW w (castSt st) msg sig) true +
          ((m * (Q * m + m) : ℕ) : ENNReal) * (2 ^ w : ENNReal)⁻¹ := by
        rw [PMF.bind_apply]
        simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private lemma aosEuf_ideal_replay_bind_le {n : ℕ} {d : F.Desc} {w m Q : ℕ} [NeZero m]
    (ring : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ring i = sks i • F.generator d) (hskNz : ∀ i, sks i ≠ 0)
    (hwq : 2 ^ w ≤ F.order d) (prog : FunctionOracleComp Bool (List Bool × List Bool))
    (hQ : ProbOracleComp.IsQueryBounded prog Q) :
    let ringW := List.ofFn fun i => F.encode d (ring i)
    let skWords := List.ofFn fun i => F.encScalar d (sks i)
    ((ProbOracleComp.runWith (ringEufCmaStep F (aosRingSign F) n d w ringW skWords)
        prog ([], [])).bind fun ((msg, sig), st) =>
      (wordCacheRunWith w (aosRingVerify F d w ringW msg sig) st.1).bind fun (ok, _) =>
        PMF.pure (ok && !st.2.contains msg)) true ≤
      ((ProbOracleComp.runWith (fun q s => ringForkStepSampleExp F true d n w ringW q s)
          prog ([], [])).bind fun ((msg, sig), st) =>
        aosCheckFinish F d ringW w st msg sig) true +
        (aosEufErr Q m n w : ENNReal) := by
  intro ringW skWords
  let castT : List (List Bool × BitString w) × List (List Bool) →
      AOSTblState w × List (List Bool) := fun s => (toAOSTbl w s.1, s.2)
  let castSt : List (List Bool × BitString w) × List (List Bool) →
      List (List Bool × List Bool) × List (List Bool) :=
    fun s => (s.1.map fun p => (p.1, List.ofFn p.2), s.2)
  have h1 := (CloseTo.bind_left (aosEufStep_real_closeTo_ideal F (d := d) (n := n) (w := w) ringW
    skWords (by simp [ringW] : ringW.length = m) prog hQ) fun ((msg, sig), st) =>
      aosVerifyFinishTable F d ringW w st msg sig) {true}
  have h2 := (CloseTo.bind_left (aosEufIdeal_to_simTbl F (n := n) ring sks hkeys prog hQ)
    fun ((msg, sig), st) => aosVerifyFinishAOSTbl F d ringW w st msg sig) {true}
  have h3 := (CloseTo.bind_left (aosEufSimCache_closeTo_simTbl F ringW ring prog hQ).symm
    fun ((msg, sig), st) => aosVerifyFinishAOSTbl F d ringW w st msg sig) {true}
  have h4 := (CloseTo.bind_left (aosEufSimCache_closeTo_forkSampleExp F (n := n) (w := w) ring
    prog hQ) fun ((msg, sig), st) => aosCheckFinish F d ringW w st msg sig) {true}
  have h5 := aosEuf_simCache_finish_le_check F ring sks hkeys hskNz hwq prog hQ
  simp only [PMF.toOuterMeasure_apply_singleton, PMF.bind_map, Function.comp_def,
    Prod.map, id_eq] at h1 h2 h3 h4
  dsimp only at h1 h2 h3 h4 h5
  have hcon1 : ((ProbOracleComp.runWith (ringEufCmaStep F (aosRingSign F) n d w ringW skWords)
        prog ([], [])).bind fun ((msg, sig), st) =>
      (wordCacheRunWith w (aosRingVerify F d w ringW msg sig) st.1).bind fun (ok, _) =>
        PMF.pure (ok && !st.2.contains msg)) =
      (ProbOracleComp.runWith (ringEufCmaStep F (aosRingSign F) n d w ringW skWords)
        prog ([], [])).bind fun ((msg, sig), st) =>
          aosVerifyFinishTable F d ringW w st msg sig := by
    refine congrArg (PMF.bind _) (funext fun ((msg, sig), st) => ?_)
    dsimp only [aosVerifyFinishTable]; rw [← PMF.bind_pure_comp]
    exact congrArg (PMF.bind _) (funext fun (ok, _) => by cases ok <;> simp)
  have hcon2 : ∀ step : Bool × List Bool →
        StateT (List (List Bool × BitString w) × List (List Bool)) PMF (List Bool),
      ((ProbOracleComp.runWith step prog ([], [])).bind fun x =>
          aosVerifyFinishAOSTbl F d ringW w (castT x.2) x.1.1 x.1.2) =
        (ProbOracleComp.runWith step prog ([], [])).bind fun x =>
          aosVerifyFinishTable F d ringW w x.2 x.1.1 x.1.2 := fun step =>
    congrArg (PMF.bind _) (funext fun x => (aosVerifyFinishTable_eq_aosTbl F d ringW w x.2 x.1.1
      x.1.2).symm)
  rw [hcon1]; rw [hcon2 _] at h2 h3
  have hcomb := h1.trans (add_le_add (h2.trans (add_le_add (h3.trans (add_le_add
    (h5.trans (add_le_add h4 le_rfl)) le_rfl)) le_rfl)) le_rfl)
  have hqleE : (F.order d : ENNReal)⁻¹ ≤ (2 ^ w : ENNReal)⁻¹ :=
    ENNReal.inv_le_inv.mpr (by exact_mod_cast hwq)
  have hw0 : (2 ^ w : ℝ≥0) ≠ 0 := pow_ne_zero w two_ne_zero
  refine hcomb.trans ?_
  simp only [aosEufErr, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast,
    ENNReal.coe_inv hw0, ENNReal.coe_pow, ENNReal.coe_ofNat, one_div]
  trans ((ProbOracleComp.runWith (fun q s => ringForkStepSampleExp F true d n w ringW q s)
        prog ([], [])).bind fun x => aosCheckFinish F d ringW w x.2 x.1.1 x.1.2) true +
      (Q : ENNReal) * ((m : ENNReal) * (2 ^ n : ENNReal)⁻¹) +
      ((m * (Q * m + m) : ℕ) : ENNReal) * (2 ^ w : ENNReal)⁻¹ +
      ((Q * (m * (Q * m) + m.choose 2) : ℕ) : ENNReal) * (2 ^ w : ENNReal)⁻¹ +
      ((Q * m * Q + (Q * m).choose 2 : ℕ) : ENNReal) * (2 ^ w : ENNReal)⁻¹ +
      (Q : ENNReal) * (((m + 1 : ℕ) : ENNReal) * (2 ^ n : ENNReal)⁻¹)
  · gcongr <;> (push_cast; first | exact le_rfl | exact hqleE)
  · refine le_of_eq ?_
    push_cast
    simp only [ENNReal.inv_pow]
    ring

end AOSSimulation

section AOSReduction

/-- If the Prime-Order Group Family satisfies `PrimeOrderGroupFamily.DiscreteLog`, then the
word-level homogeneous Schnorr AOS ring signature scheme is fixed-ring `RingEUFCMA` secure in
the random oracle model (over an honestly sampled `ringKeyGen` ring with no corruption oracle). -/
theorem DiscreteLog.aosRingEufCma (F : PrimeOrderGroupFamily)
    {setup : ℕ → ProbComp F.Desc} (hsetup : IsPPT F.encDesc (fun n _ => setup n))
    (hDL : F.DiscreteLog (fun n => (setup n).eval))
    {w ringSize : ℕ → ℕ}
    (hwComp : ComputableInPolyTime w encUnary encUnary)
    (hringComp : ComputableInPolyTime ringSize encUnary encUnary)
    (hringPos : ∀ n, 0 < ringSize n)
    (hw : ∀ n, n ≤ w n)
    (hwq : ∀ n, ∀ d ∈ (setup n).eval.support, 2 ^ (w n) ≤ F.order d) :
    RingEUFCMA F (aosRingSign F) (aosRingVerify F) setup w ringSize := by
  refine ringEufCma_of_discreteLog_bridge F hsetup hDL hwComp hringComp hringPos hw hwq true
    (aosRingSign F) (aosRingVerify F)
    (fun p => aosForkIdx F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (fun p => aosForkExtract F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    aosForkCoord (aosCheckFinish F) aosEufErr
    (computableInPolyTime_aosForkIdx F) (computableInPolyTime_aosForkExtract F)
    (fun Q m hQ hm => negligible_aosEufErr hw hQ hm)
    (fun ring sks hkeys hskNz hwq0 prog hQ =>
      aosEuf_ideal_replay_bind_le F ring sks hkeys hskNz hwq0 prog hQ)
    (fun machine c e keyC keyD n d ringW hm items coins ans =>
      aosCheckFinish_online_le F machine c e keyC keyD w n d ringW hm items coins ans)
    (fun machine c e keyC keyD n _ d _ ringW items coins aux h1 h2 j rw1 rw2
        ⟨ring, hring⟩ hon => by
      subst hring
      obtain ⟨-, hlt, -⟩ := aosFork_onTapes_prep F machine c e keyC keyD w n d _ items coins aux
        h1 h2 j rw1 rw2 hon
      have hlt' : aux.1 < ringSize n := by simpa using hlt
      dsimp only [aosForkCoord]
      simp [hlt'])
    (fun machine c e keyC keyD n _ d hd α jStar skRest items coins aux h1 h2 j rw1 rw2
        hon hc =>
      aosFork_extract_eq F machine c e keyC keyD w ringSize n (hwq n d hd) α jStar skRest items
        coins aux h1 h2 j rw1 rw2 hon hc)

end AOSReduction

end AOSForking

end Cslib.Crypto.Protocols.AOSRingSig
