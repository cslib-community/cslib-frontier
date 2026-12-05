/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AOSRingSig.Anonymity
public import CslibFrontier.Languages.Probabilistic.Forking
public import CslibFrontier.Probability.Forking
import CslibFrontier.Foundations.Control.Monad.StateT
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.ZMod.NatCast
public import CslibFrontier.Computability.Probabilistic.BoundedUniform
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Game.Order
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
# Shared Word-Level Forking Reduction Runner and Discrete-Logarithm Bridge

This module provides the shared executable signing simulator (`RingForkRunner`), strict-PPT
forking adversary (`RingForkAdversary`), and discrete-logarithm reduction bridge
(`RingForkBridge`) instantiated by both CDS-style and homogeneous Schnorr AOS fixed-ring EUF-CMA
proofs.

## Scope

Infrastructure only: parameterizes the two-pass forking reduction over a fixed-ring,
no-corruption signing oracle (`ringForkStepPure`) and leaves protocol-specific extractors and
hybrid bounds to `AOSRingSig.Security`.

## Main definitions

* `Cslib.Crypto.Protocols.AOSRingSig.RingForkState`: state of the deterministic forkable oracle
  runner (`table`, `roKeys`, `log`, `count`, `used`).
* `Cslib.Crypto.Protocols.AOSRingSig.ringForkStepPure`,
  `Cslib.Crypto.Protocols.AOSRingSig.ringForkRun`: polynomial-time oracle simulation step and
  full replay runner.
* `Cslib.Crypto.Protocols.AOSRingSig.ringForkAdversary`,
  `Cslib.Crypto.Protocols.AOSRingSig.ringForkProgram`: uniform strict-PPT two-pass discrete-log
  forking adversary and raw `BitString` forking wrapper.

## Main results

* `Cslib.Crypto.Protocols.AOSRingSig.isPPTOn_ringForkRun`: uniform strict-PPT certificate for
  `ringForkRun`.
* `Cslib.Crypto.Protocols.AOSRingSig.ringEufCma_of_discreteLog_bridge`: shared reduction from
  fixed-ring word-ROM `RingEUFCMA` to `PrimeOrderGroupFamily.DiscreteLog`.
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

section RingForkRunner

variable (F : PrimeOrderGroupFamily)

private lemma length_delimit_le_of_le (a b : List Bool) (k : ℕ) (h : a.length ≤ b.length + k) :
    (delimit a).length ≤ (delimit b).length + 2 * k := by
  enc_len

/-- Truncates `bs` to its first `min bs.length width` bits. -/
def takeBitsNat (width : ℕ) (bs : List Bool) : List Bool :=
  bs.take (min bs.length width)

lemma takeBitsNat_eq (width : ℕ) (bs : List Bool) :
    takeBitsNat width bs = bs.take width := by
  simp only [takeBitsNat, List.take_eq_take_iff]
  omega

@[fun_prop]
theorem computableInPolyTime_takeBitsNat :
    ComputableInPolyTime (fun p : ℕ × List Bool => takeBitsNat p.1 p.2)
      (encProd encNat encBits) encBits := by
  have hlen : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.length)
      (encProd encNat encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd _ _)
  exact ComputableInPolyTime.bitsTakeWithInput (by fun_prop)
    (ComputableInPolyTime.binary_min_unary' hlen (ComputableInPolyTime.fst _ _))

/-- Pre-sampled random scalars for one simulated signing query (`hs`, `cs`, `ss`). -/
structure RingSimRaw where
  /-- Pre-sampled random-oracle reply word(s). -/
  hs : List (List Bool)
  /-- Pre-sampled challenge scalars. -/
  cs : List ℕ
  /-- Pre-sampled response scalars. -/
  ss : List ℕ
deriving DecidableEq, Inhabited

/-- Canonical encoding of `RingSimRaw`. -/
enc_structure encRingSimRaw : RingSimRaw where
  hs : (encList encBits), cs : (encList encNat), ss : (encList encNat)

/-- Read-only simulation banks shared across CDS and AOS forking reductions. -/
structure RingForkBanks where
  /-- Encoded public keys in the ring. -/
  ringW : List (List Bool)
  /-- Random-oracle digest width in bits. -/
  width : ℕ
  /-- `false` for CDS, `true` for AOS. -/
  isAOS : Bool
  /-- Pre-sampled simulated signing randomness list. -/
  items : List RingSimRaw
  /-- Pre-sampled fresh random-oracle reply words. -/
  answers : List (List Bool)
deriving DecidableEq, Inhabited

/-- Canonical encoding of `RingForkBanks`. -/
enc_structure encRingForkBanks : RingForkBanks where
  ringW : (encList encBits), width : encNat, isAOS : encBool,
  items : (encList encRingSimRaw), answers : (encList encBits)

/-- Stateful RO cache, RO query key log, signed-message log, fresh-query count, and signing item
cursor used by the shared executable forking runner. -/
structure RingForkState where
  /-- Memoized RO cache mapping input words to reply words. -/
  table : List (List Bool × List Bool)
  /-- Fresh RO query keys in reverse chronological order (`roKeys.length = count`). -/
  roKeys : List (List Bool)
  /-- Logged signing query messages. -/
  log : List (List Bool)
  /-- Number of fresh RO queries answered from `answers`. -/
  count : ℕ
  /-- Number of signing queries answered from `items`. -/
  used : ℕ
deriving DecidableEq, Inhabited

/-- Canonical encoding of a list-backed ring-signature RO cache. -/
abbrev encRingTable : List (List Bool × List Bool) ↪ List Bool :=
  encList (encProd encBits encBits)

/-- Canonical encoding of `RingForkState`. -/
enc_structure encRingForkState : RingForkState where
  table : encRingTable, roKeys : (encList encBits),
  log : (encList encBits), count : encUnary, used : encUnary

/-- Canonical encoding of a ring-forking replay output `((msg, sig), st)`. -/
abbrev encRingForkOut : ((List Bool × List Bool) × RingForkState) ↪ List Bool :=
  encProd (encProd encBits encBits) encRingForkState

/-- Canonical encoding of the fork-index selector input `(d, ringW, width, aux, out)`. -/
abbrev encRingForkIdxIn (F : PrimeOrderGroupFamily) :
    (F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) × ((List Bool × List Bool) × RingForkState)) ↪
      List Bool :=
  encProd F.encDesc (encProd (encList encBits) (encProd encNat
    (encProd (encProd encUnary encUnary) encRingForkOut)))

private abbrev CDSSimInput (F : PrimeOrderGroupFamily) :=
  F.Desc × List (List Bool) × ℕ × ℕ × List Bool × RingSimRaw

private abbrev encCDSSimInput : CDSSimInput F ↪ List Bool :=
  encProd F.encDesc (encProd (encList encBits) (encProd encNat
    (encProd encNat (encProd encBits encRingSimRaw))))

private theorem computableInPolyTime_cdsSimH {γ : Type} {encIn : γ ↪ List Bool}
    {width : γ → ℕ} {raw : γ → RingSimRaw}
    (hw : ComputableInPolyTime width encIn encNat)
    (hraw : ComputableInPolyTime raw encIn encRingSimRaw) :
    ComputableInPolyTime (fun a => takeBitsNat (width a) ((raw a).hs.getD 0 []))
      encIn encBits := by
  have hhs : ComputableInPolyTime (fun a => (raw a).hs.getD 0 []) encIn encBits :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (ComputableInPolyTime.const 0) []
  exact (computableInPolyTime_takeBitsNat).comp (hw.prod hhs)

private theorem computableInPolyTime_cdsSimCPi {γ : Type} {encIn : γ ↪ List Bool}
    {q width signer : γ → ℕ} {raw : γ → RingSimRaw}
    (hq : ComputableInPolyTime q encIn encNat)
    (hw : ComputableInPolyTime width encIn encNat)
    (hsig : ComputableInPolyTime signer encIn encNat)
    (hraw : ComputableInPolyTime raw encIn encRingSimRaw) :
    ComputableInPolyTime (fun a =>
        (ofBits (takeBitsNat (width a) ((raw a).hs.getD 0 [])) + q a -
          cdsOtherSum (q a) (signer a) (raw a).cs % q a) % q a)
      encIn encNat := by
  have hof : ComputableInPolyTime
      (fun a => ofBits (takeBitsNat (width a) ((raw a).hs.getD 0 []))) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (computableInPolyTime_cdsSimH hw hraw)
  have hoth : ComputableInPolyTime (fun a => cdsOtherSum (q a) (signer a) (raw a).cs % q a)
      encIn encNat :=
    ComputableInPolyTime.binary_mod'
      (computableInPolyTime_cdsOtherSum hq hsig (by fun_prop)) hq
  exact ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_sub' (ComputableInPolyTime.binary_add' hof hq) hoth) hq

/-- Simulated commitment words for a single CDS signing query. -/
def cdsSimCommits (d : F.Desc) (ringW : List (List Bool)) (width signer : ℕ)
    (raw : RingSimRaw) : List (List Bool) :=
  let q := F.order d
  let gW := F.encode d (F.generator d)
  let hBits := takeBitsNat width (raw.hs.getD 0 [])
  let cPi := (ofBits hBits + q - cdsOtherSum q signer raw.cs % q) % q
  ringW.zipIdx.map fun (pk, i) =>
    let s := raw.ss.getD i 0 % q
    let c := if i == signer then cPi else raw.cs.getD i 0 % q
    F.add (d, F.smul (d, s, gW), F.smul (d, (q - c % q) % q, pk))

/-- Simulated challenge words for a single CDS signing query. -/
def cdsSimChals (d : F.Desc) (ringW : List (List Bool)) (width signer : ℕ)
    (raw : RingSimRaw) : List (List Bool) :=
  let q := F.order d
  let hBits := takeBitsNat width (raw.hs.getD 0 [])
  let cPi := (ofBits hBits + q - cdsOtherSum q signer raw.cs % q) % q
  ringW.zipIdx.map fun (_, i) => (if i == signer then cPi else raw.cs.getD i 0 % q).bits

/-- Simulated response words for a single ring signing query (CDS or AOS). -/
def cdsSimResps (d : F.Desc) (ringW : List (List Bool)) (raw : RingSimRaw) : List (List Bool) :=
  let q := F.order d
  ringW.zipIdx.map fun (_, i) => (raw.ss.getD i 0 % q).bits

private abbrev CDSPartInput (F : PrimeOrderGroupFamily) :=
  F.Desc × List (List Bool) × ℕ × ℕ × RingSimRaw

private abbrev encCDSPartInput : CDSPartInput F ↪ List Bool :=
  encProd F.encDesc (encProd (encList encBits) (encProd encNat (encProd encNat encRingSimRaw)))

private theorem computableInPolyTime_cdsSimCommitsParts :
    ComputableInPolyTime
      (fun a : CDSPartInput F => cdsSimCommits F a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)
      (encCDSPartInput F) (encList encBits) ∧
    ComputableInPolyTime
      (fun a : CDSPartInput F => cdsSimChals F a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)
      (encCDSPartInput F) (encList encBits) := by
  let encCtx := encProd (encCDSPartInput F) (encProd encBits encUnary)
  have hzip : ComputableInPolyTime (fun a : CDSPartInput F => a.2.1.zipIdx)
      (encCDSPartInput F) (encList (encProd encBits encUnary)) :=
    (ComputableInPolyTime.zipIdx encBits).comp (by fun_prop)
  have hiU : ComputableInPolyTime (fun p : CDSPartInput F × List Bool × ℕ => p.2.2)
      encCtx encUnary := by fun_prop
  have hiN := ComputableInPolyTime.unary_to_binary.comp hiU
  have hd : ComputableInPolyTime (fun p : CDSPartInput F × List Bool × ℕ => p.1.1)
      encCtx F.encDesc := by fun_prop
  have hq := F.computableInPolyTime_order_comp hd
  have hw : ComputableInPolyTime (fun p : CDSPartInput F × List Bool × ℕ => p.1.2.2.1)
      encCtx encNat := by fun_prop
  have hsig : ComputableInPolyTime (fun p : CDSPartInput F × List Bool × ℕ => p.1.2.2.2.1)
      encCtx encNat := by fun_prop
  have hraw : ComputableInPolyTime (fun p : CDSPartInput F × List Bool × ℕ => p.1.2.2.2.2)
      encCtx encRingSimRaw := by fun_prop
  have hcPi := computableInPolyTime_cdsSimCPi hq hw hsig hraw
  have hss := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.listGetDWithInput
      (by fun_prop : ComputableInPolyTime
        (fun p : CDSPartInput F × List Bool × ℕ => p.1.2.2.2.2.ss) encCtx (encList encNat))
      hiU 0) hq
  have hcs := (hiN.beq hsig).ite' hcPi
    (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.listGetDWithInput
        (by fun_prop : ComputableInPolyTime
          (fun p : CDSPartInput F × List Bool × ℕ => p.1.2.2.2.2.cs) encCtx (encList encNat))
        hiU 0) hq)
  have hexp := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_sub' hq (ComputableInPolyTime.binary_mod' hcs hq)) hq
  unfold cdsSimCommits cdsSimChals
  refine ⟨ComputableInPolyTime.mapWithInput hzip ?_, ComputableInPolyTime.mapWithInput hzip ?_⟩
  · exact F.computableInPolyTime_add_comp hd
      (F.computableInPolyTime_smul_comp hd hss (F.computableInPolyTime_encode_generator hd))
      (F.computableInPolyTime_smul_comp hd hexp (by fun_prop))
  · exact (ComputableInPolyTime.of_eq (f := Nat.bits) (encIn := encNat) (encOut := encBits)
      (fun _ => rfl)).comp hcs

@[fun_prop]
private theorem computableInPolyTime_cdsSimCommits {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {ringW : γ → List (List Bool)} {width signer : γ → ℕ}
    {raw : γ → RingSimRaw}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hr : ComputableInPolyTime ringW encIn (encList encBits))
    (hw : ComputableInPolyTime width encIn encNat)
    (hs : ComputableInPolyTime signer encIn encNat)
    (hraw : ComputableInPolyTime raw encIn encRingSimRaw) :
    ComputableInPolyTime (fun a => cdsSimCommits F (d a) (ringW a) (width a) (signer a) (raw a))
      encIn (encList encBits) :=
  (computableInPolyTime_cdsSimCommitsParts F).1.comp
    (hd.prod (hr.prod (hw.prod (hs.prod hraw))))

@[fun_prop]
private theorem computableInPolyTime_cdsSimChals {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {ringW : γ → List (List Bool)} {width signer : γ → ℕ}
    {raw : γ → RingSimRaw}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hr : ComputableInPolyTime ringW encIn (encList encBits))
    (hw : ComputableInPolyTime width encIn encNat)
    (hs : ComputableInPolyTime signer encIn encNat)
    (hraw : ComputableInPolyTime raw encIn encRingSimRaw) :
    ComputableInPolyTime (fun a => cdsSimChals F (d a) (ringW a) (width a) (signer a) (raw a))
      encIn (encList encBits) :=
  (computableInPolyTime_cdsSimCommitsParts F).2.comp
    (hd.prod (hr.prod (hw.prod (hs.prod hraw))))

@[fun_prop]
private theorem computableInPolyTime_cdsSimResps {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {ringW : γ → List (List Bool)} {raw : γ → RingSimRaw}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hr : ComputableInPolyTime ringW encIn (encList encBits))
    (hraw : ComputableInPolyTime raw encIn encRingSimRaw) :
    ComputableInPolyTime (fun a => cdsSimResps F (d a) (ringW a) (raw a))
      encIn (encList encBits) := by
  let encCtx := encProd (encProd F.encDesc (encProd (encList encBits) encRingSimRaw))
    (encProd encBits encUnary)
  have hzip : ComputableInPolyTime (fun a : F.Desc × List (List Bool) × RingSimRaw => a.2.1.zipIdx)
      (encProd F.encDesc (encProd (encList encBits) encRingSimRaw))
      (encList (encProd encBits encUnary)) :=
    (ComputableInPolyTime.zipIdx encBits).comp (by fun_prop)
  have hq := F.computableInPolyTime_order_comp
    (by fun_prop : ComputableInPolyTime
      (fun p : (F.Desc × List (List Bool) × RingSimRaw) × List Bool × ℕ => p.1.1) encCtx F.encDesc)
  have hssL : ComputableInPolyTime
      (fun p : (F.Desc × List (List Bool) × RingSimRaw) × List Bool × ℕ => p.1.2.2.ss)
      encCtx (encList encNat) := by fun_prop
  have hiU : ComputableInPolyTime
      (fun p : (F.Desc × List (List Bool) × RingSimRaw) × List Bool × ℕ => p.2.2)
      encCtx encUnary := by fun_prop
  have hs := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.listGetDWithInput hssL hiU 0) hq
  have hs' := (ComputableInPolyTime.of_eq (f := Nat.bits) (encIn := encNat) (encOut := encBits)
    (fun _ => rfl)).comp hs
  unfold cdsSimResps
  exact (ComputableInPolyTime.mapWithInput
    (f := fun (a : F.Desc × List (List Bool) × RingSimRaw) (e : List Bool × ℕ) =>
      (a.2.2.ss.getD e.2 0 % F.order a.1).bits)
    hzip (by simpa only [Function.comp_def] using hs')).comp (hd.prod (hr.prod hraw))

/-- Executable deterministic simulator for a single CDS signing query using zero secret keys. -/
def cdsSimBuild (d : F.Desc) (ringW : List (List Bool)) (width signer : ℕ)
    (msg : List Bool) (raw : RingSimRaw) : List (List Bool × List Bool) × List Bool :=
  let hBits := takeBitsNat width (raw.hs.getD 0 [])
  let commits := cdsSimCommits F d ringW width signer raw
  let chals := cdsSimChals F d ringW width signer raw
  let resps := cdsSimResps F d ringW raw
  ([(encRingHashInput ⟨ringW, msg, encList encBits commits⟩, hBits)],
    encCDSRingSigWord ⟨commits, chals, resps⟩)

@[fun_prop]
private theorem computableInPolyTime_cdsSimBuild :
    ComputableInPolyTime
      (fun p : CDSSimInput F =>
        cdsSimBuild F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encCDSSimInput F)
      (encProd encRingTable encBits) := by
  have hh := computableInPolyTime_cdsSimH
    (by fun_prop : ComputableInPolyTime (fun a : CDSSimInput F => a.2.2.1)
      (encCDSSimInput F) encNat)
    (by fun_prop : ComputableInPolyTime (fun a : CDSSimInput F => a.2.2.2.2.2)
      (encCDSSimInput F) encRingSimRaw)
  have hhash : ComputableInPolyTime (fun a : CDSSimInput F =>
      RingHashInput.mk a.2.1 a.2.2.2.2.1
        (encList encBits (cdsSimCommits F a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.2)))
      (encCDSSimInput F) encRingHashInput := by fun_prop
  have hpt := ComputableInPolyTime.encoding_comp hhash
  have hword : ComputableInPolyTime (fun a : CDSSimInput F =>
      CDSRingSigWord.mk (cdsSimCommits F a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.2)
        (cdsSimChals F a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.2)
        (cdsSimResps F a.1 a.2.1 a.2.2.2.2.2))
      (encCDSSimInput F) encCDSRingSigWord := by fun_prop
  have hsig := ComputableInPolyTime.encoding_comp hword
  unfold cdsSimBuild
  exact (ComputableInPolyTime.cons' (hpt.prod hh) (ComputableInPolyTime.const [])).prod hsig

/-- Simulated commitment word at offset `offset` for a single AOS signing query. -/
def aosSimPoint (d : F.Desc) (ringW : List (List Bool)) (width signer : ℕ)
    (raw : RingSimRaw) (offset : ℕ) : List Bool :=
  let m := ringW.length
  let q := F.order d
  let gW := F.encode d (F.generator d)
  let i := (signer + offset) % m
  let c := ofBits (takeBitsNat width (raw.hs[(i + m - 1) % m]?.getD [])) % q
  let s := raw.ss[i]?.getD 0 % q
  let pk := ringW[i]?.getD []
  F.add (d, F.smul (d, s, gW), F.smul (d, (q - c % q) % q, pk))

private abbrev AOSPointInput (F : PrimeOrderGroupFamily) :=
  CDSPartInput F × ℕ

private abbrev encAOSPointInput : AOSPointInput F ↪ List Bool :=
  encProd (encCDSPartInput F) encUnary

@[fun_prop]
private theorem computableInPolyTime_aosSimPoint :
    ComputableInPolyTime
      (fun p : AOSPointInput F =>
        aosSimPoint F p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2)
      (encAOSPointInput F) encBits := by
  have hd : ComputableInPolyTime (fun p : AOSPointInput F => p.1.1)
      (encAOSPointInput F) F.encDesc := by fun_prop
  have hq := F.computableInPolyTime_order_comp hd
  have hring : ComputableInPolyTime (fun p : AOSPointInput F => p.1.2.1)
      (encAOSPointInput F) (encList encBits) := by fun_prop
  have hm := ComputableInPolyTime.length_list_binary' hring
  have hoff := ComputableInPolyTime.unary_to_binary.comp
    (by fun_prop : ComputableInPolyTime (fun p : AOSPointInput F => p.2)
      (encAOSPointInput F) encUnary)
  have hsigner : ComputableInPolyTime (fun p : AOSPointInput F => p.1.2.2.2.1)
      (encAOSPointInput F) encNat := by fun_prop
  have hi := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' hsigner hoff) hm
  have hiprev := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_sub' (ComputableInPolyTime.binary_add' hi hm)
      (ComputableInPolyTime.const 1)) hm
  have hhsL : ComputableInPolyTime (fun p : AOSPointInput F => p.1.2.2.2.2.hs)
      (encAOSPointInput F) (encList encBits) := by fun_prop
  have hssL : ComputableInPolyTime (fun p : AOSPointInput F => p.1.2.2.2.2.ss)
      (encAOSPointInput F) (encList encNat) := by fun_prop
  have hwL : ComputableInPolyTime (fun p : AOSPointInput F => p.1.2.2.1)
      (encAOSPointInput F) encNat := by fun_prop
  have hhs_prev := computableInPolyTime_takeBitsNat.comp
    (hwL.prod (ComputableInPolyTime.optionGetDWithInput
      (ComputableInPolyTime.listGetElem?_binary_with hhsL hiprev)
      (ComputableInPolyTime.const [])))
  have hc := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.bitsToNat.comp hhs_prev) hq
  have hs := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.optionGetDWithInput
      (ComputableInPolyTime.listGetElem?_binary_with hssL hi) (ComputableInPolyTime.const 0)) hq
  have hpk := ComputableInPolyTime.optionGetDWithInput
    (ComputableInPolyTime.listGetElem?_binary_with hring hi) (ComputableInPolyTime.const [])
  have hexp := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_sub' hq (ComputableInPolyTime.binary_mod' hc hq)) hq
  unfold aosSimPoint
  exact F.computableInPolyTime_add_comp hd
    (F.computableInPolyTime_smul_comp hd hs (F.computableInPolyTime_encode_generator hd))
    (F.computableInPolyTime_smul_comp hd hexp hpk)

/-- Executable deterministic simulator for a single AOS signing query using zero secret keys. -/
def aosSimBuild (d : F.Desc) (ringW : List (List Bool)) (width signer : ℕ)
    (msg : List Bool) (raw : RingSimRaw) : List (List Bool × List Bool) × List Bool :=
  let m := ringW.length
  let c0 := takeBitsNat width (raw.hs[m - 1]?.getD [])
  let resps := cdsSimResps F d ringW raw
  let updates := ringW.zipIdx.reverse.map fun (_, offset) =>
    let e := aosSimPoint F d ringW width signer raw offset
    let i := (signer + offset) % m
    (encRingHashInput ⟨ringW, msg, e⟩, takeBitsNat width (raw.hs[i]?.getD []))
  (updates, encAOSRingSigWord ⟨c0, resps⟩)

private theorem computableInPolyTime_aosSimUpdates :
    ComputableInPolyTime (fun a : CDSSimInput F => a.2.1.zipIdx.reverse.map fun (_, offset) =>
      let m := a.2.1.length
      let e := aosSimPoint F a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.2 offset
      let i := (a.2.2.2.1 + offset) % m
      (encRingHashInput ⟨a.2.1, a.2.2.2.2.1, e⟩,
        takeBitsNat a.2.2.1 (a.2.2.2.2.2.hs[i]?.getD [])))
      (encCDSSimInput F) (encList (encProd encBits encBits)) := by
  let encCtx := encProd (encCDSSimInput F) (encProd encBits encUnary)
  have hrev : ComputableInPolyTime (fun a : CDSSimInput F => a.2.1.zipIdx.reverse)
      (encCDSSimInput F) (encList (encProd encBits encUnary)) :=
    (ComputableInPolyTime.listReverse _).comp
      ((ComputableInPolyTime.zipIdx encBits).comp (by fun_prop))
  refine ComputableInPolyTime.mapWithInput hrev ?_
  have hringL : ComputableInPolyTime (fun p : CDSSimInput F × List Bool × ℕ => p.1.2.1)
      encCtx (encList encBits) := by fun_prop
  have hm := ComputableInPolyTime.length_list_binary' hringL
  have hoff := ComputableInPolyTime.unary_to_binary.comp
    (by fun_prop : ComputableInPolyTime (fun p : CDSSimInput F × List Bool × ℕ => p.2.2)
      encCtx encUnary)
  have hsigner : ComputableInPolyTime (fun p : CDSSimInput F × List Bool × ℕ => p.1.2.2.2.1)
      encCtx encNat := by fun_prop
  have hi := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' hsigner hoff) hm
  have hhsL : ComputableInPolyTime
      (fun p : CDSSimInput F × List Bool × ℕ => p.1.2.2.2.2.2.hs)
      encCtx (encList encBits) := by fun_prop
  have hwL : ComputableInPolyTime (fun p : CDSSimInput F × List Bool × ℕ => p.1.2.2.1)
      encCtx encNat := by fun_prop
  have hhs_i := computableInPolyTime_takeBitsNat.comp
    (hwL.prod (ComputableInPolyTime.optionGetDWithInput
      (ComputableInPolyTime.listGetElem?_binary_with hhsL hi) (ComputableInPolyTime.const [])))
  have hptIn : ComputableInPolyTime (fun p : CDSSimInput F × List Bool × ℕ =>
      ((p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2.1, p.1.2.2.2.2.2), p.2.2))
      encCtx (encAOSPointInput F) := by fun_prop
  have he := (computableInPolyTime_aosSimPoint F).comp hptIn
  have hhash : ComputableInPolyTime (fun p : CDSSimInput F × List Bool × ℕ =>
      RingHashInput.mk p.1.2.1 p.1.2.2.2.2.1
        (aosSimPoint F p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.2 p.2.2))
      encCtx encRingHashInput := by
    have _ := he
    have hmsg : ComputableInPolyTime
        (fun p : CDSSimInput F × List Bool × ℕ => p.1.2.2.2.2.1) encCtx encBits := by
      fun_prop
    fun_prop
  exact (ComputableInPolyTime.encoding_comp hhash).prod hhs_i

@[fun_prop]
private theorem computableInPolyTime_aosSimBuild :
    ComputableInPolyTime
      (fun p : CDSSimInput F =>
        aosSimBuild F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encCDSSimInput F)
      (encProd encRingTable encBits) := by
  have hm0 := ComputableInPolyTime.length_list_binary'
    (by fun_prop : ComputableInPolyTime (fun a : CDSSimInput F => a.2.1)
      (encCDSSimInput F) (encList encBits))
  have hc0 : ComputableInPolyTime (fun a : CDSSimInput F =>
      takeBitsNat a.2.2.1 (a.2.2.2.2.2.hs[a.2.1.length - 1]?.getD []))
      (encCDSSimInput F) encBits := by
    have hidx := ComputableInPolyTime.binary_sub' hm0 (ComputableInPolyTime.const 1)
    have hhsA : ComputableInPolyTime (fun a : CDSSimInput F => a.2.2.2.2.2.hs)
        (encCDSSimInput F) (encList encBits) := by fun_prop
    have hget := ComputableInPolyTime.optionGetDWithInput
      (ComputableInPolyTime.listGetElem?_binary_with hhsA hidx)
      (ComputableInPolyTime.const [])
    have hwA : ComputableInPolyTime (fun a : CDSSimInput F => a.2.2.1)
        (encCDSSimInput F) encNat := by fun_prop
    exact computableInPolyTime_takeBitsNat.comp (hwA.prod hget)
  have hword : ComputableInPolyTime (fun a : CDSSimInput F =>
      AOSRingSigWord.mk
        (takeBitsNat a.2.2.1 (a.2.2.2.2.2.hs[a.2.1.length - 1]?.getD []))
        (cdsSimResps F a.1 a.2.1 a.2.2.2.2.2))
      (encCDSSimInput F) encAOSRingSigWord := by fun_prop
  have hsig := ComputableInPolyTime.encoding_comp hword
  unfold aosSimBuild
  exact (computableInPolyTime_aosSimUpdates F).prod hsig

/-- Deterministic shared step for both CDS and AOS executable forking replay. -/
def ringForkStepPure (d : F.Desc) (banks : RingForkBanks) (req : Bool × List Bool)
    (st : RingForkState) : List Bool × RingForkState :=
  if req.1 then
    (st.table.lookup req.2).elim
      (let ans := takeBitsNat banks.width (banks.answers.getD st.count [])
       (ans, { st with
         table := (req.2, ans) :: st.table
         roKeys := req.2 :: st.roKeys
         count := st.count + 1 }))
      (fun ans => (ans, st))
  else
    let q := decoderRingSignQuery.decode req.2
    if (encRingSignQuery q == req.2) && (q.signer < banks.ringW.length) then
      let raw := banks.items.getD st.used default
      let res := if banks.isAOS then
        aosSimBuild F d banks.ringW banks.width q.signer q.msg raw
      else
        cdsSimBuild F d banks.ringW banks.width q.signer q.msg raw
      (res.2, { st with
        table := res.1 ++ st.table
        log := q.msg :: st.log
        used := st.used + 1 })
    else
      ([], st)

private abbrev ForkStepInput (F : PrimeOrderGroupFamily) :=
  (F.Desc × RingForkBanks) × (Bool × List Bool) × RingForkState

private abbrev encForkStepInput : ForkStepInput F ↪ List Bool :=
  encProd (encProd F.encDesc encRingForkBanks) (encProd (encProd encBool encBits) encRingForkState)

private theorem computableInPolyTime_ringForkStepRO :
    ComputableInPolyTime (fun p : ForkStepInput F =>
      (p.2.2.table.lookup p.2.1.2).elim
        (let ans := takeBitsNat p.1.2.width (p.1.2.answers.getD p.2.2.count [])
         (ans, { p.2.2 with
           table := (p.2.1.2, ans) :: p.2.2.table
           roKeys := p.2.1.2 :: p.2.2.roKeys
           count := p.2.2.count + 1 }))
        (fun ans => (ans, p.2.2)))
      (encForkStepInput F) (encProd encBits encRingForkState) := by
  have hlkp : ComputableInPolyTime (fun p : ForkStepInput F => p.2.2.table.lookup p.2.1.2)
      (encForkStepInput F) (encSilentOption encBits) :=
    ComputableInPolyTime.listLookup_with (by fun_prop) (by fun_prop)
  have hw : ComputableInPolyTime (fun p : ForkStepInput F => p.1.2.width)
      (encForkStepInput F) encNat := by fun_prop
  have hansL : ComputableInPolyTime (fun p : ForkStepInput F => p.1.2.answers)
      (encForkStepInput F) (encList encBits) := by fun_prop
  have hcnt : ComputableInPolyTime (fun p : ForkStepInput F => p.2.2.count)
      (encForkStepInput F) encUnary := by fun_prop
  have hans := computableInPolyTime_takeBitsNat.comp
    (hw.prod (ComputableInPolyTime.listGetDWithInput hansL hcnt []))
  have hmiss : ComputableInPolyTime (fun p : ForkStepInput F =>
      let ans := takeBitsNat p.1.2.width (p.1.2.answers.getD p.2.2.count [])
      (ans, { p.2.2 with
        table := (p.2.1.2, ans) :: p.2.2.table
        roKeys := p.2.1.2 :: p.2.2.roKeys
        count := p.2.2.count + 1 }))
      (encForkStepInput F) (encProd encBits encRingForkState) := by
    have _ := hans
    fun_prop
  exact ComputableInPolyTime.optionElimWithInput hlkp hmiss
    (body := fun p ans => (ans, p.2.2)) (by fun_prop)

@[fun_prop]
private theorem computableInPolyTime_ringForkStepPure :
    ComputableInPolyTime
      (fun p : ForkStepInput F => ringForkStepPure F p.1.1 p.1.2 p.2.1 p.2.2)
      (encForkStepInput F) (encProd encBits encRingForkState) := by
  have hq : ComputableInPolyTime (fun p : ForkStepInput F => decoderRingSignQuery.decode p.2.1.2)
      (encForkStepInput F) encRingSignQuery :=
    decoderRingSignQuery.computableInPolyTime.comp (by fun_prop)
  have hringW : ComputableInPolyTime (fun p : ForkStepInput F => p.1.2.ringW)
      (encForkStepInput F) (encList encBits) := by fun_prop
  have hcond : ComputableInPolyTime (fun p : ForkStepInput F =>
      (encRingSignQuery (decoderRingSignQuery.decode p.2.1.2) == p.2.1.2) &&
        ((decoderRingSignQuery.decode p.2.1.2).signer < p.1.2.ringW.length))
      (encForkStepInput F) encBool := by
    have hm := ComputableInPolyTime.length_list_binary' hringW
    have hbeq : ComputableInPolyTime (fun p : ForkStepInput F =>
        encRingSignQuery (decoderRingSignQuery.decode p.2.1.2) == p.2.1.2)
        (encForkStepInput F) encBool :=
      (ComputableInPolyTime.encoding_comp hq).beq (by fun_prop)
    have hlt := ComputableInPolyTime.binary_lt'
      (by fun_prop : ComputableInPolyTime
        (fun p : ForkStepInput F => (decoderRingSignQuery.decode p.2.1.2).signer)
        (encForkStepInput F) encNat) hm
    fun_prop
  have hitems : ComputableInPolyTime (fun p : ForkStepInput F => p.1.2.items)
      (encForkStepInput F) (encList encRingSimRaw) := by fun_prop
  have hused : ComputableInPolyTime (fun p : ForkStepInput F => p.2.2.used)
      (encForkStepInput F) encUnary := by fun_prop
  have hraw := ComputableInPolyTime.listGetDWithInput hitems hused default
  have hsimIn : ComputableInPolyTime (fun p : ForkStepInput F =>
      (p.1.1, p.1.2.ringW, p.1.2.width, (decoderRingSignQuery.decode p.2.1.2).signer,
        (decoderRingSignQuery.decode p.2.1.2).msg, p.1.2.items.getD p.2.2.used default))
      (encForkStepInput F) (encCDSSimInput F) := by
    have _ := hq
    have _ := hraw
    fun_prop
  have haosB : ComputableInPolyTime (fun p : ForkStepInput F => p.1.2.isAOS)
      (encForkStepInput F) encBool := by fun_prop
  have hres := haosB.ite'
    ((computableInPolyTime_aosSimBuild F).comp hsimIn)
    ((computableInPolyTime_cdsSimBuild F).comp hsimIn)
  have hsign : ComputableInPolyTime (fun p : ForkStepInput F =>
      let q := decoderRingSignQuery.decode p.2.1.2
      let res := if p.1.2.isAOS then
        aosSimBuild F p.1.1 p.1.2.ringW p.1.2.width q.signer q.msg
          (p.1.2.items.getD p.2.2.used default)
      else
        cdsSimBuild F p.1.1 p.1.2.ringW p.1.2.width q.signer q.msg
          (p.1.2.items.getD p.2.2.used default)
      (res.2, { p.2.2 with
        table := res.1 ++ p.2.2.table
        log := q.msg :: p.2.2.log
        used := p.2.2.used + 1 }))
      (encForkStepInput F) (encProd encBits encRingForkState) := by
    have _ := hres
    fun_prop
  have hreq1 : ComputableInPolyTime (fun p : ForkStepInput F => p.2.1.1)
      (encForkStepInput F) encBool := by fun_prop
  unfold ringForkStepPure
  exact hreq1.ite' (computableInPolyTime_ringForkStepRO F) (hcond.ite' hsign (by fun_prop))

/-- Caller payload bundling the security parameter, adversary input word, replay banks, and
saved coins alongside the group description. -/
structure RingForkCallerData where
  /-- Security parameter. -/
  n : ℕ
  /-- Adversary input word. -/
  inputWord : List Bool
  /-- Replay banks. -/
  banks : RingForkBanks
  /-- Saved-coin tape. -/
  coins : List Bool
deriving DecidableEq, Inhabited

/-- Canonical encoding of `RingForkCallerData`. -/
enc_structure encRingForkCallerData : RingForkCallerData where
  n : encUnary, inputWord : encBits, banks : encRingForkBanks, coins : encBits

/-- Initial state for the shared executable forking runner. -/
def ringForkInitState : RingForkState :=
  { table := [], roKeys := [], log := [], count := 0, used := 0 }

private lemma length_encList_append {α : Type} (enc : α ↪ List Bool) (xs ys : List α) :
    (encList enc (xs ++ ys)).length = (encList enc xs).length + (encList enc ys).length := by
  induction xs with
  | nil => simp [encList_nil]
  | cons x xs ih => simp only [List.cons_append, encList_cons, List.length_append, ih, add_assoc]

private lemma length_encRingForkState_step_le (table' : List (List Bool × List Bool))
    (roKeys' log' : List (List Bool)) (count' used' : ℕ) (st : RingForkState) {B : ℕ}
    (ht : (encList (encProd encBits encBits) table').length ≤
      (encList (encProd encBits encBits) st.table).length + B)
    (hr : (encList encBits roKeys').length ≤ (encList encBits st.roKeys).length + B)
    (hl : (encList encBits log').length ≤ (encList encBits st.log).length + B)
    (hc : count' = st.count ∨ count' = st.count + 1)
    (hu : used' = st.used ∨ used' = st.used + 1) :
    (encRingForkState ⟨table', roKeys', log', count', used'⟩).length ≤
      (encRingForkState st).length + 6 * B + 12 := by
  have htc := length_delimit_le_of_le _ _ _ ht
  have hrc := length_delimit_le_of_le _ _ _ hr
  have hlc := length_delimit_le_of_le _ _ _ hl
  have hc1 : (encUnary count').length ≤ (encUnary st.count).length + 1 := by
    rcases hc with rfl | rfl <;> enc_len
  have hc2 := length_delimit_le_of_le _ _ _ hc1
  have hu1 : (encUnary used').length ≤ (encUnary st.used).length + 1 := by
    rcases hu with rfl | rfl <;> enc_len
  have hu2 := length_delimit_le_of_le _ _ _ hu1
  enc_len [encRingForkState_apply, encRingTable]

/-- Shared executable forking runner evaluating `savedWordReplay` against `ringForkStepPure`. -/
noncomputable def ringForkRun {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (caller : F.Desc × RingForkCallerData) :
    ProbComp ((List Bool × List Bool) × RingForkState) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (fun request state => pure (ringForkStepPure F caller.1 caller.2.banks request state)))
    (savedWordReplay machine (fun op word => ProbOracleComp.query (op, word)) c e keyC keyD
      (caller.2.n, caller.2.inputWord, caller.2.coins))).run ringForkInitState

private lemma ringSimBuild_length_bound :
    ∃ C D : ℕ, ∀ (d : F.Desc) (ringW : List (List Bool)) (width signer : ℕ)
      (msg : List Bool) (raw : RingSimRaw),
      (encProd (encList (encProd encBits encBits)) encBits
        (cdsSimBuild F d ringW width signer msg raw)).length ≤
        C * ((encCDSSimInput F (d, ringW, width, signer, msg, raw)).length + 1) ^ D ∧
      (encProd (encList (encProd encBits encBits)) encBits
        (aosSimBuild F d ringW width signer msg raw)).length ≤
        C * ((encCDSSimInput F (d, ringW, width, signer, msg, raw)).length + 1) ^ D := by
  obtain ⟨t1, _, ht1, _, hr1⟩ := computableInPolyTime_cdsSimBuild F
  obtain ⟨C1, D1, hC1⟩ := polynomiallyBounded_iff_le.mp ht1
  obtain ⟨t2, _, ht2, _, hr2⟩ := computableInPolyTime_aosSimBuild F
  obtain ⟨C2, D2, hC2⟩ := polynomiallyBounded_iff_le.mp ht2
  refine ⟨max C1 C2, max D1 D2, fun d ringW width signer msg raw => ?_⟩
  let x : CDSSimInput F := (d, ringW, width, signer, msg, raw)
  have h1 := (hr1.length_le x).trans (hC1 (encCDSSimInput F x).length)
  have h2 := (hr2.length_le x).trans (hC2 (encCDSSimInput F x).length)
  have hbase : 1 ≤ (encCDSSimInput F x).length + 1 := Nat.le_add_left 1 _
  exact ⟨h1.trans (Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right hbase (le_max_left _ _))),
    h2.trans (Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_right hbase (le_max_right _ _)))⟩

private def RingForkInvariant (caller : F.Desc × RingForkCallerData)
    (st : RingForkState) : Prop :=
  ∀ e ∈ st.table, e.2.length ≤ (encRingForkBanks caller.2.banks).length + 4

private def ringForkBudget (C D K0 : ℕ) (caller : F.Desc × RingForkCallerData)
    (word : List Bool) : ℕ :=
  (10 * C * (4 * K0) ^ D + 200) *
    ((encProd F.encDesc encRingForkCallerData caller).length + word.length + 1) ^ (D + 1) +
    200

private lemma ringForkBudget_lin_ge (C D K0 : ℕ) (caller : F.Desc × RingForkCallerData)
    (word : List Bool) :
    200 * ((encProd F.encDesc encRingForkCallerData caller).length + word.length + 1) + 200 ≤
      ringForkBudget F C D K0 caller word := by
  dsimp only [ringForkBudget]
  have hL : (encProd F.encDesc encRingForkCallerData caller).length + word.length + 1 ≤
      ((encProd F.encDesc encRingForkCallerData caller).length + word.length + 1) ^ (D + 1) :=
    Nat.le_self_pow (Nat.succ_ne_zero D) _
  have h200 : 200 * ((encProd F.encDesc encRingForkCallerData caller).length + word.length + 1) ≤
      (10 * C * (4 * K0) ^ D + 200) *
        ((encProd F.encDesc encRingForkCallerData caller).length + word.length + 1) ^ (D + 1) :=
    Nat.mul_le_mul (Nat.le_add_left _ _) hL
  omega

private lemma computableInPolyTime_ringForkBudget (C D K0 : ℕ) :
    ComputableInPolyTime (fun p : (F.Desc × RingForkCallerData) × List Bool =>
        ringForkBudget F C D K0 p.1 p.2)
      (encProd (encProd F.encDesc encRingForkCallerData) encBits) encUnary := by
  have hL : ComputableInPolyTime (fun p : (F.Desc × RingForkCallerData) × List Bool =>
      (encProd F.encDesc encRingForkCallerData p.1).length)
      (encProd (encProd F.encDesc encRingForkCallerData) encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp
      (ComputableInPolyTime.encoding_comp (ComputableInPolyTime.fst _ _))
  have hW : ComputableInPolyTime (fun p : (F.Desc × RingForkCallerData) × List Bool =>
      p.2.length)
      (encProd (encProd F.encDesc encRingForkCallerData) encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd _ _)
  unfold ringForkBudget
  fun_prop

private lemma list_getD_length_le_encList {α : Type} (enc : α ↪ List Bool)
    (xs : List α) (i : ℕ) (d : α) :
    (enc (xs.getD i d)).length ≤ (encList enc xs).length + (enc d).length := by
  rw [List.getD_eq_getElem?_getD]
  cases h : xs[i]? with
  | none => simp
  | some x =>
    have hx := length_le_encList_of_mem enc (List.mem_of_getElem? h)
    simp only [Option.getD_some]
    omega

private lemma mem_table_takeBitsNat_le (d : F.Desc) (ringW : List (List Bool))
    (width signer : ℕ) (msg : List Bool) (raw : RingSimRaw) (isAOS : Bool)
    {e : List Bool × List Bool}
    (he : e ∈ (if isAOS then aosSimBuild F d ringW width signer msg raw
      else cdsSimBuild F d ringW width signer msg raw).1) :
    e.2.length ≤ (encRingSimRaw raw).length := by
  cases isAOS with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, cdsSimBuild, List.mem_singleton] at he
    subst he
    dsimp only
    have h1 : (takeBitsNat width (raw.hs.getD 0 [])).length ≤ (raw.hs.getD 0 []).length := by
      simp [takeBitsNat_eq]
    have h2 := list_getD_length_le_encList encBits raw.hs 0 []
    simp only [encBits_apply, List.length_nil, add_zero] at h2
    have hhs : (encList encBits raw.hs).length ≤ (encRingSimRaw raw).length := by
      enc_len [encRingSimRaw_apply]
    omega
  | true =>
    simp only [↓reduceIte, aosSimBuild, List.mem_map] at he
    rcases he with ⟨⟨_, offset⟩, _, hEq⟩
    let idx := (signer + offset) % ringW.length
    have h1 : (takeBitsNat width (raw.hs[idx]?.getD [])).length ≤
        (raw.hs[idx]?.getD []).length := by simp [takeBitsNat_eq]
    have h2 : (raw.hs[idx]?.getD []).length ≤ (encList encBits raw.hs).length := by
      have hg := list_getD_length_le_encList encBits raw.hs idx []
      rw [List.getD_eq_getElem?_getD] at hg
      simpa only [encBits_apply, List.length_nil, add_zero] using hg
    have hhs : (encList encBits raw.hs).length ≤ (encRingSimRaw raw).length := by
      enc_len [encRingSimRaw_apply]
    have hrw : e.2 = takeBitsNat width (raw.hs[idx]?.getD []) := congrArg Prod.snd hEq.symm
    rw [hrw]
    omega

private lemma ringForkStep_preserves_ro (caller : F.Desc × RingForkCallerData)
    (C D : ℕ) (word : List Bool) (st : RingForkState) (hinv : RingForkInvariant F caller st) :
    let res := ringForkStepPure F caller.1 caller.2.banks (true, word) st
    let bud := ringForkBudget F C D ((encRingSimRaw default).length + 20) caller word
    RingForkInvariant F caller res.2 ∧ res.1.length ≤ bud ∧
      (encRingForkState res.2).length ≤ (encRingForkState st).length + bud := by
  simp only [ringForkStepPure, ↓reduceIte]
  have hbanks : (encRingForkBanks caller.2.banks).length ≤
      (encProd F.encDesc encRingForkCallerData caller).length := by
    enc_len [encRingForkCallerData_apply]
  have hlin := ringForkBudget_lin_ge F C D ((encRingSimRaw default).length + 20) caller word
  cases hl : st.table.lookup word with
  | some ans =>
    simp only [Option.elim_some]
    have hans := hinv (word, ans) (by
      obtain ⟨_, _, hlist, -⟩ := List.lookup_eq_some_iff.mp hl
      rw [hlist]
      simp)
    dsimp only [ringForkBudget] at hlin hans ⊢
    exact ⟨hinv, by omega, by simp⟩
  | none =>
    simp only [Option.elim_none]
    let rawAns := caller.2.banks.answers.getD st.count []
    let ans := takeBitsNat caller.2.banks.width rawAns
    have hans1 : ans.length ≤ rawAns.length := by simp [ans, takeBitsNat_eq]
    have hans2 := list_getD_length_le_encList encBits caller.2.banks.answers st.count []
    simp only [encBits_apply, List.length_nil, add_zero] at hans2
    have hans3 : ans.length ≤ (encRingForkBanks caller.2.banks).length := by
      have ha : (encList encBits caller.2.banks.answers).length ≤
          (encRingForkBanks caller.2.banks).length := by enc_len [encRingForkBanks_apply]
      dsimp only [ans, rawAns] at hans1 ⊢
      omega
    let B := 4 * word.length + 2 * (encRingForkBanks caller.2.banks).length + 8
    have hstep := length_encRingForkState_step_le
      ((word, ans) :: st.table) (word :: st.roKeys) st.log (st.count + 1) st.used st
      (B := B) (by enc_len) (by enc_len) (by simp) (Or.inr rfl) (Or.inl rfl)
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hans3.trans (Nat.le_add_right _ _)
      · exact hinv e he
    · dsimp only [ringForkBudget, rawAns, ans] at hlin hans3 ⊢; omega
    · dsimp only [ringForkBudget, rawAns, ans, B] at hlin hstep ⊢; omega

private lemma ringForkStep_sign_table_inv (caller : F.Desc × RingForkCallerData)
    (q : RingSignQuery) (st : RingForkState) (hinv : RingForkInvariant F caller st) :
    let raw := caller.2.banks.items.getD st.used default
    let simOut := if caller.2.banks.isAOS then
      aosSimBuild F caller.1 caller.2.banks.ringW caller.2.banks.width q.signer q.msg raw
    else
      cdsSimBuild F caller.1 caller.2.banks.ringW caller.2.banks.width q.signer q.msg raw
    RingForkInvariant F caller { st with
      table := simOut.1 ++ st.table, log := q.msg :: st.log, used := st.used + 1 } := by
  intro raw simOut e he
  simp only [List.mem_append] at he
  rcases he with he | he
  · have hval := mem_table_takeBitsNat_le F caller.1 caller.2.banks.ringW
      caller.2.banks.width q.signer q.msg raw caller.2.banks.isAOS he
    cases hget : caller.2.banks.items[st.used]? with
    | none =>
      have hdef : raw = default := by simp [raw, List.getD_eq_getElem?_getD, hget]
      dsimp only [simOut] at he
      rw [hdef] at he
      cases hA : caller.2.banks.isAOS with
      | false =>
        simp only [hA, Bool.false_eq_true, ↓reduceIte, cdsSimBuild, List.mem_singleton] at he
        have hrw : e.2 = takeBitsNat caller.2.banks.width ((default : RingSimRaw).hs.getD 0 []) :=
          congrArg Prod.snd he
        have hdhs : (default : RingSimRaw).hs = [] := rfl
        simp [hrw, takeBitsNat_eq, hdhs]
      | true =>
        simp only [hA, ↓reduceIte, aosSimBuild, List.mem_map] at he
        rcases he with ⟨⟨_, offset⟩, _, hEq⟩
        have hrw : e.2 = takeBitsNat caller.2.banks.width ((default : RingSimRaw).hs[
            (q.signer + offset) % caller.2.banks.ringW.length]?.getD []) :=
          congrArg Prod.snd hEq.symm
        have hdhs : (default : RingSimRaw).hs = [] := rfl
        simp [hrw, takeBitsNat_eq, hdhs]
    | some r =>
      have hr1 := length_le_encList_of_mem encRingSimRaw (List.mem_of_getElem? hget)
      have hr2 : raw = r := by simp [raw, List.getD_eq_getElem?_getD, hget]
      rw [hr2] at hval
      enc_len [encRingForkBanks_apply] at hr1 ⊢
  · exact hinv e he

private lemma ringForkStep_sign_sim_bound (caller : F.Desc × RingForkCallerData)
    {C D : ℕ}
    (hsim : ∀ (d : F.Desc) (ringW : List (List Bool)) (width signer : ℕ)
        (msg : List Bool) (raw : RingSimRaw),
      (encProd (encList (encProd encBits encBits)) encBits
        (cdsSimBuild F d ringW width signer msg raw)).length ≤
        C * ((encCDSSimInput F (d, ringW, width, signer, msg, raw)).length + 1) ^ D ∧
      (encProd (encList (encProd encBits encBits)) encBits
        (aosSimBuild F d ringW width signer msg raw)).length ≤
        C * ((encCDSSimInput F (d, ringW, width, signer, msg, raw)).length + 1) ^ D)
    (word : List Bool) (st : RingForkState)
    (hqword : (encRingSignQuery (decoderRingSignQuery.decode word)).length = word.length) :
    let q := decoderRingSignQuery.decode word
    let raw := caller.2.banks.items.getD st.used default
    let simOut := if caller.2.banks.isAOS then
      aosSimBuild F caller.1 caller.2.banks.ringW caller.2.banks.width q.signer q.msg raw
    else
      cdsSimBuild F caller.1 caller.2.banks.ringW caller.2.banks.width q.signer q.msg raw
    (encProd (encList (encProd encBits encBits)) encBits simOut).length ≤
      C * (4 * ((encRingSimRaw default).length + 20)) ^ D *
        ((encProd F.encDesc encRingForkCallerData caller).length + word.length + 1) ^ (D + 1) := by
  intro q raw simOut
  have hraw := list_getD_length_le_encList encRingSimRaw caller.2.banks.items st.used default
  have hcaller : (F.encDesc caller.1).length + (encList encBits caller.2.banks.ringW).length +
      (encNat caller.2.banks.width).length + (encList encRingSimRaw caller.2.banks.items).length ≤
      (encProd F.encDesc encRingForkCallerData caller).length := by
    enc_len [encRingForkCallerData_apply, encRingForkBanks_apply]
  have hin : (encCDSSimInput F (caller.1, caller.2.banks.ringW, caller.2.banks.width,
      q.signer, q.msg, raw)).length + 1 ≤
      4 * ((encRingSimRaw default).length + 20) *
        ((encProd F.encDesc encRingForkCallerData caller).length + word.length + 1) := by
    have hL1 : (encNat q.signer).length + (encBits q.msg).length ≤ word.length := by
      dsimp only [q]
      enc_len [encRingSignQuery_apply] at hqword ⊢
    have hL2 : (encCDSSimInput F (caller.1, caller.2.banks.ringW, caller.2.banks.width,
        q.signer, q.msg, raw)).length + 1 ≤
        2 * (F.encDesc caller.1).length + 2 * (encList encBits caller.2.banks.ringW).length +
          2 * (encNat caller.2.banks.width).length + 2 * (encNat q.signer).length +
          2 * (encBits q.msg).length + (encRingSimRaw raw).length + 20 := by
      enc_len at hraw hcaller hL1 ⊢
    have hK1 : 1 ≤ (encRingSimRaw default).length + 20 := by omega
    nlinarith
  have h0 := hsim caller.1 caller.2.banks.ringW caller.2.banks.width q.signer q.msg raw
  have h1 : (encProd (encList (encProd encBits encBits)) encBits simOut).length ≤
      C * ((encCDSSimInput F (caller.1, caller.2.banks.ringW, caller.2.banks.width,
        q.signer, q.msg, raw)).length + 1) ^ D := by
    cases hA : caller.2.banks.isAOS <;> simp only [simOut, hA, ↓reduceIte, Bool.false_eq_true]
    · exact h0.1
    · exact h0.2
  have h2 := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hin D)
  rw [Nat.mul_pow, ← Nat.mul_assoc] at h2
  have h3 : ((encProd F.encDesc encRingForkCallerData caller).length + word.length + 1) ^ D ≤
      ((encProd F.encDesc encRingForkCallerData caller).length + word.length + 1) ^ (D + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ D)
  exact h1.trans (h2.trans (Nat.mul_le_mul_left _ h3))

private lemma ringForkStep_preserves_sign (caller : F.Desc × RingForkCallerData)
    {C D : ℕ}
    (hsim : ∀ (d : F.Desc) (ringW : List (List Bool)) (width signer : ℕ)
        (msg : List Bool) (raw : RingSimRaw),
      (encProd (encList (encProd encBits encBits)) encBits
        (cdsSimBuild F d ringW width signer msg raw)).length ≤
        C * ((encCDSSimInput F (d, ringW, width, signer, msg, raw)).length + 1) ^ D ∧
      (encProd (encList (encProd encBits encBits)) encBits
        (aosSimBuild F d ringW width signer msg raw)).length ≤
        C * ((encCDSSimInput F (d, ringW, width, signer, msg, raw)).length + 1) ^ D)
    (word : List Bool) (st : RingForkState) (hinv : RingForkInvariant F caller st) :
    let res := ringForkStepPure F caller.1 caller.2.banks (false, word) st
    let bud := ringForkBudget F C D ((encRingSimRaw default).length + 20) caller word
    RingForkInvariant F caller res.2 ∧ res.1.length ≤ bud ∧
      (encRingForkState res.2).length ≤ (encRingForkState st).length + bud := by
  simp only [ringForkStepPure, Bool.false_eq_true, ↓reduceIte]
  by_cases hcond :
      (encRingSignQuery (decoderRingSignQuery.decode word) == word) &&
        ((decoderRingSignQuery.decode word).signer < caller.2.banks.ringW.length)
  · simp only [hcond, ↓reduceIte]
    have hcond' := hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond'
    let q := decoderRingSignQuery.decode word
    let raw := caller.2.banks.items.getD st.used default
    let simOut := if caller.2.banks.isAOS then
      aosSimBuild F caller.1 caller.2.banks.ringW caller.2.banks.width q.signer q.msg raw
    else
      cdsSimBuild F caller.1 caller.2.banks.ringW caller.2.banks.width q.signer q.msg raw
    have hqword : (encRingSignQuery q).length = word.length := by rw [hcond'.1]
    have hbd_sim := ringForkStep_sign_sim_bound F caller hsim word st hqword
    have htab_len : (encList (encProd encBits encBits) simOut.1).length + simOut.2.length ≤
        (encProd (encList (encProd encBits encBits)) encBits simOut).length := by
      have h0 : (encList (encProd encBits encBits) simOut.1).length +
          (encBits simOut.2).length ≤
          (encProd (encList (encProd encBits encBits)) encBits simOut).length := by enc_len
      simpa only [encBits_apply] using h0
    have hmsg : q.msg.length ≤ word.length := by
      have hm1 : (encBits q.msg).length ≤ word.length := by
        enc_len [encRingSignQuery_apply] at hqword ⊢
      simpa only [encBits_apply] using hm1
    have hstep := length_encRingForkState_step_le
      (simOut.1 ++ st.table) st.roKeys (q.msg :: st.log) st.count (st.used + 1) st
      (B := (encProd (encList (encProd encBits encBits)) encBits simOut).length +
        2 * word.length + 4)
      (by rw [length_encList_append]; omega) (by simp) (by enc_len) (Or.inl rfl) (Or.inr rfl)
    have hlin := ringForkBudget_lin_ge F C D ((encRingSimRaw default).length + 20) caller word
    have h10 : 10 * (C * (4 * ((encRingSimRaw default).length + 20)) ^ D *
        ((encProd F.encDesc encRingForkCallerData caller).length + word.length + 1) ^ (D + 1)) ≤
        ringForkBudget F C D ((encRingSimRaw default).length + 20) caller word := by
      dsimp only [ringForkBudget]
      simp only [Nat.add_mul, Nat.mul_assoc]
      exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    have hInv := ringForkStep_sign_table_inv F caller q st hinv
    dsimp only [simOut] at hbd_sim htab_len hstep
    refine ⟨hInv, ?_, ?_⟩
    · dsimp only [q, raw] at hbd_sim htab_len ⊢; omega
    · dsimp only [q, raw] at hbd_sim hstep ⊢; omega
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hinv, by simp, by simp⟩

/-- **The shared executable forking runner is strict PPT** in `(d, callerData)` for every guarded
replay machine. -/
theorem isPPTOn_ringForkRun {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    IsPPTOn (encProd F.encDesc encRingForkCallerData)
      encRingForkOut
      (ringForkRun F machine c e keyC keyD) := by
  obtain ⟨C, D, hsim⟩ := ringSimBuild_length_bound F
  let K0 := (encRingSimRaw default).length + 20
  have hhandler : IsPPTOn
      (encHandlerCall (encProd F.encDesc encRingForkCallerData) encBool encRingForkState)
      (encProd encBits encRingForkState)
      (fun ⟨caller, request, state⟩ =>
        pure (ringForkStepPure F caller.1 caller.2.banks request state)) := by
    have hcomp : ComputableInPolyTime
        (fun p : (F.Desc × RingForkCallerData) × (Bool × List Bool) × RingForkState =>
          ringForkStepPure F p.1.1 p.1.2.banks p.2.1 p.2.2)
        (encHandlerCall (encProd F.encDesc encRingForkCallerData) encBool encRingForkState)
        (encProd encBits encRingForkState) :=
      (computableInPolyTime_ringForkStepPure F).comp
        (by fun_prop : ComputableInPolyTime
          (fun p : (F.Desc × RingForkCallerData) × (Bool × List Bool) × RingForkState =>
            ((p.1.1, p.1.2.banks), p.2))
          (encHandlerCall (encProd F.encDesc encRingForkCallerData) encBool encRingForkState)
          (encForkStepInput F))
    exact hcomp.isPPTOn
  refine (isOraclePPTOn_savedWordReplay machine c e keyC keyD).run_interpret_preprocess
    (input := encProd F.encDesc encRingForkCallerData)
    (operationEncoding := encBool) (stateEncoding := encRingForkState)
    (handler := fun caller request state =>
      pure (ringForkStepPure F caller.1 caller.2.banks request state))
    (prepare := fun caller : F.Desc × RingForkCallerData =>
      (caller.2.n, caller.2.inputWord, caller.2.coins))
    (initial := fun _ => ringForkInitState)
    (resources := ringForkBudget F C D K0)
    (by fun_prop) hhandler (ComputableInPolyTime.const _)
    (RingForkInvariant F) (fun _ _ => by simp [ringForkInitState])
    (computableInPolyTime_ringForkBudget F C D K0) ?_
  intro caller request state hstate result hresult
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hresult
  subst hresult
  rcases request with ⟨op, word⟩
  cases op with
  | true => exact ringForkStep_preserves_ro F caller C D word state hstate
  | false => exact ringForkStep_preserves_sign F caller hsim word state hstate

/-- Oracle-program counterpart of `ringForkStepPure`: direct fresh RO queries call
`OracleComp.query` in `BitString width` and push the key onto `roKeys`; signing queries
deterministically evaluate `cdsSimBuild`/`aosSimBuild` on `items[st.used]?`. -/
noncomputable def ringForkOracleStep (d : F.Desc) (ringW : List (List Bool)) (width : ℕ)
    (isAOS : Bool) (items : List RingSimRaw) (req : Bool × List Bool) :
    StateT RingForkState (OracleComp (fun _ : List Bool => BitString width)) (List Bool) :=
  fun st =>
    if req.1 then
      match st.table.lookup req.2 with
      | some ans => pure (ans, st)
      | none => do
        let wAns ← OracleComp.query req.2
        let ans := List.ofFn wAns
        pure (ans, { st with
          table := (req.2, ans) :: st.table
          roKeys := req.2 :: st.roKeys
          count := st.count + 1 })
    else
      let q := decoderRingSignQuery.decode req.2
      if (encRingSignQuery q == req.2) && (q.signer < ringW.length) then
        let raw := items.getD st.used default
        let res := if isAOS then
          aosSimBuild F d ringW width q.signer q.msg raw
        else
          cdsSimBuild F d ringW width q.signer q.msg raw
        pure (res.2, { st with
          table := res.1 ++ st.table
          log := q.msg :: st.log
          used := st.used + 1 })
      else
        pure ([], st)

private abbrev ringForkProbHandler (d : F.Desc) (banks : RingForkBanks)
    (q : Bool × List Bool) : StateT RingForkState ProbComp (List Bool) :=
  fun s => pure (ringForkStepPure F d banks q s)

lemma ringForkStepPure_op_false_eq (d : F.Desc) (ringW : List (List Bool)) (width : ℕ)
    (isAOS : Bool) (items : List RingSimRaw) (answers : List (List Bool)) (word : List Bool)
    (st : RingForkState) :
    ((ringForkOracleStep F d ringW width isAOS items (false, word)).run st) =
      pure (ringForkStepPure F d ⟨ringW, width, isAOS, items, answers⟩ (false, word) st) := by
  simp only [ringForkOracleStep, ringForkStepPure, StateT.run, Bool.false_eq_true, ↓reduceIte]
  cases hcond :
      (encRingSignQuery (decoderRingSignQuery.decode word) == word) &&
        ((decoderRingSignQuery.decode word).signer < ringW.length) <;>
    simp

private lemma ringForkStepPure_op_false_cnt (d : F.Desc) (ringW : List (List Bool)) (width : ℕ)
    (isAOS : Bool) (items : List RingSimRaw) (answers : List (List Bool)) (word : List Bool)
    (st : RingForkState) :
    (ringForkStepPure F d ⟨ringW, width, isAOS, items, answers⟩ (false, word) st).2.count =
        st.count ∧
      (ringForkStepPure F d ⟨ringW, width, isAOS, items, answers⟩ (false, word) st).2.roKeys =
        st.roKeys := by
  simp only [ringForkStepPure, Bool.false_eq_true, ↓reduceIte]
  cases hcond :
      (encRingSignQuery (decoderRingSignQuery.decode word) == word) &&
        ((decoderRingSignQuery.decode word).signer < ringW.length) <;>
    simp

private lemma runWithAnswers_ringForkStepPure_ro_none {α : Type} (d : F.Desc)
    (ringW : List (List Bool)) (width : ℕ) (isAOS : Bool) (items : List RingSimRaw)
    (answers : List (BitString width)) (defaultAns : BitString width)
    (word : List Bool) (cont : List Bool → OracleComp ROMSignature.RawWordSpec α) {n : ℕ}
    (st : RingForkState) (hlk : st.table.lookup word = none) (hidx : st.count < answers.length)
    (ih : ∀ a (st' : RingForkState), st'.count + n ≤ answers.length →
      let run := OracleComp.runWithAnswers defaultAns
        ((OracleComp.interpret (ringForkOracleStep F d ringW width isAOS items) (cont a)).run st')
        (answers.drop st'.count)
      ProbComp.eval ((OracleComp.interpret
          (ringForkProbHandler F d ⟨ringW, width, isAOS, items, answers.map List.ofFn⟩)
          (cont a)).run st') = PMF.pure run.1 ∧
        run.1.2.count = st'.count + run.2.length ∧ run.2.length ≤ n ∧
        run.1.2.roKeys = run.2.reverse ++ st'.roKeys)
    (hcntLe : st.count + 1 + n ≤ answers.length) :
    let prog := OracleComp.query (spec := ROMSignature.RawWordSpec) (true, word) >>= cont
    let run := OracleComp.runWithAnswers defaultAns
      ((OracleComp.interpret (ringForkOracleStep F d ringW width isAOS items) prog).run st)
      (answers.drop st.count)
    ProbComp.eval ((OracleComp.interpret
        (ringForkProbHandler F d ⟨ringW, width, isAOS, items, answers.map List.ofFn⟩)
        prog).run st) = PMF.pure run.1 ∧
      run.1.2.count = st.count + run.2.length ∧ run.2.length ≤ n + 1 ∧
      run.1.2.roKeys = run.2.reverse ++ st.roKeys := by
  let a0 := answers[st.count]
  have ha0 : answers[st.count]? = some a0 := List.getElem?_eq_some_iff.mpr ⟨hidx, rfl⟩
  have hdrop : (answers.drop st.count).headD defaultAns = a0 := by
    rw [List.drop_eq_getElem_cons hidx]
    rfl
  have hdrop1 : (answers.drop st.count).tail = answers.drop (st.count + 1) := by
    rw [List.tail_drop, Nat.add_comm]
  have hget : (answers.map List.ofFn).getD st.count [] = List.ofFn a0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, ha0]
    rfl
  have htake : takeBitsNat width (List.ofFn a0) = List.ofFn a0 := by
    rw [takeBitsNat_eq, List.take_of_length_le (by simp)]
  let st' : RingForkState :=
    { st with
      table := (word, List.ofFn a0) :: st.table
      roKeys := word :: st.roKeys
      count := st.count + 1 }
  have hstep1 : ((ringForkOracleStep F d ringW width isAOS items (true, word)).run st) =
      OracleComp.query word >>= fun w => pure (List.ofFn w, { st with
        table := (word, List.ofFn w) :: st.table
        roKeys := word :: st.roKeys
        count := st.count + 1 }) := by
    simp only [ringForkOracleStep, StateT.run, ↓reduceIte, hlk]
  have hstep2 : (ringForkProbHandler F d ⟨ringW, width, isAOS, items, answers.map List.ofFn⟩
      (true, word)).run st = pure (List.ofFn a0, st') := by
    dsimp only [ringForkProbHandler, ringForkStepPure, StateT.run]
    simp only [↓reduceIte, hlk, Option.elim_none]
    rw [hget, htake]
  obtain ⟨heval, hcnt, hlen, hro⟩ := ih (List.ofFn a0) st' (by dsimp [st']; exact hcntLe)
  dsimp only [st'] at hcnt hlen
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [interp_norm, pmf_norm, hstep1, hstep2, bind_assoc, pure_bind, hdrop, hdrop1,
      OracleComp.runWithAnswers_query_bind, st'] using heval
  · simp only [interp_norm, hstep1, bind_assoc, pure_bind, OracleComp.runWithAnswers_query_bind,
      hdrop, hdrop1, List.length_cons]
    omega
  · simp only [interp_norm, hstep1, bind_assoc, pure_bind, OracleComp.runWithAnswers_query_bind,
      hdrop, hdrop1, List.length_cons]
    omega
  · simp only [interp_norm, hstep1, bind_assoc, pure_bind, OracleComp.runWithAnswers_query_bind,
      hdrop, hdrop1, List.reverse_cons, List.append_assoc, List.singleton_append]
    simpa [st'] using hro

private lemma runWithAnswers_ringForkStepPure_eq {α : Type} (d : F.Desc)
    (ringW : List (List Bool)) (width : ℕ) (isAOS : Bool) (items : List RingSimRaw)
    (answers : List (BitString width)) (defaultAns : BitString width)
    {prog : OracleComp ROMSignature.RawWordSpec α} {k : ℕ} (hk : prog.IsQueryBounded k)
    (st : RingForkState) (hcount : st.count + k ≤ answers.length) :
    let run := OracleComp.runWithAnswers defaultAns
      ((OracleComp.interpret (ringForkOracleStep F d ringW width isAOS items) prog).run st)
      (answers.drop st.count)
    ProbComp.eval ((OracleComp.interpret
        (ringForkProbHandler F d ⟨ringW, width, isAOS, items, answers.map List.ofFn⟩)
        prog).run st) = PMF.pure run.1 ∧
      run.1.2.count = st.count + run.2.length ∧
      run.2.length ≤ k ∧
      run.1.2.roKeys = run.2.reverse ++ st.roKeys := by
  induction hk generalizing st with
  | pure a n => simp [ProbComp.eval_pure]
  | liftBind q cont n hcont ih =>
    rcases q with ⟨op, word⟩
    cases op with
    | false =>
      have hstep1 := ringForkStepPure_op_false_eq F d ringW width isAOS items
        (answers.map List.ofFn) word st
      have hstep2 : (ringForkProbHandler F d ⟨ringW, width, isAOS, items, answers.map List.ofFn⟩
          (false, word)).run st =
          pure (ringForkStepPure F d ⟨ringW, width, isAOS, items, answers.map List.ofFn⟩
            (false, word) st) := rfl
      obtain ⟨hcntEq, hroEq⟩ := ringForkStepPure_op_false_cnt F d ringW width isAOS items
        (answers.map List.ofFn) word st
      let res := ringForkStepPure F d ⟨ringW, width, isAOS, items, answers.map List.ofFn⟩
        (false, word) st
      obtain ⟨heval, hcnt, hlen, hro⟩ := ih res.1 res.2 (by rw [hcntEq]; omega)
      dsimp only [res] at heval hcnt hlen hro
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [interp_norm, pmf_norm, hstep1, hstep2, hcntEq, OracleComp.runWithAnswers_bind,
          OracleComp.runWithAnswers_pure, List.length_nil, List.drop_zero] using heval
      · simpa only [interp_norm, hstep1, hcntEq, OracleComp.runWithAnswers_bind,
          OracleComp.runWithAnswers_pure, List.drop_zero, List.length_nil, add_zero,
          List.nil_append] using hcnt
      · simpa only [interp_norm, hstep1, hcntEq, OracleComp.runWithAnswers_bind,
          OracleComp.runWithAnswers_pure, List.drop_zero, List.length_nil, List.nil_append] using
          hlen.trans (Nat.le_succ n)
      · simpa only [interp_norm, hstep1, hcntEq, hroEq, OracleComp.runWithAnswers_bind,
          OracleComp.runWithAnswers_pure, List.drop_zero, List.length_nil, List.reverse_nil,
          List.nil_append] using hro
    | true =>
      cases hlk : st.table.lookup word with
      | some ans =>
        have hstep1 : ((ringForkOracleStep F d ringW width isAOS items (true, word)).run st) =
            pure (ans, st) := by simp [ringForkOracleStep, StateT.run, hlk]
        have hstep2 : (ringForkProbHandler F d ⟨ringW, width, isAOS, items, answers.map List.ofFn⟩
            (true, word)).run st = pure (ans, st) := by
          simp [ringForkProbHandler, ringForkStepPure, hlk, StateT.run]
        obtain ⟨heval, hcnt, hlen, hro⟩ := ih ans st (by omega)
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa only [interp_norm, pmf_norm, hstep1, hstep2, OracleComp.runWithAnswers_bind,
            OracleComp.runWithAnswers_pure, List.length_nil, List.drop_zero] using heval
        · simpa only [interp_norm, hstep1, OracleComp.runWithAnswers_bind,
            OracleComp.runWithAnswers_pure, List.drop_zero, List.length_nil, add_zero,
            List.nil_append] using hcnt
        · simpa only [interp_norm, hstep1, OracleComp.runWithAnswers_bind,
            OracleComp.runWithAnswers_pure, List.drop_zero, List.length_nil, List.nil_append] using
            hlen.trans (Nat.le_succ n)
        · simpa only [interp_norm, hstep1, OracleComp.runWithAnswers_bind,
            OracleComp.runWithAnswers_pure, List.drop_zero, List.length_nil, List.reverse_nil,
            List.nil_append] using hro
      | none =>
        exact runWithAnswers_ringForkStepPure_ro_none F d ringW width isAOS items answers
          defaultAns word cont st hlk (by omega) ih (by omega)

end RingForkRunner

section RingForkAdversary

open PrimeOrderGroupFamily Turing.MultiTapeTM Cslib.Probability Cslib.Crypto.Protocols.ROMSignature

private lemma le_bind_sampleUniformInterval {m a : ℕ} [NeZero m]
    (test : ℕ → PMF Bool) :
    ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ a) *
        ((PMF.uniformOfFintype (Fin m)).bind (fun j => test j.val)) true ≤
      ((ProbComp.sampleUniformInterval m a).eval.bind
        (fun opt => test (opt.getD 0))) true := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hnonneg : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ a := by
    have : (1 / 2 : ℝ) ^ a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  rw [PMF.bind_apply, PMF.bind_apply, tsum_fintype, Finset.mul_sum]
  calc
    ∑ j : Fin m, ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ a) *
        ((PMF.uniformOfFintype (Fin m)) j * test j.val true)
      = ∑ j : Fin m, ENNReal.ofReal ((1 - (1 / 2 : ℝ) ^ a) / m) * test j.val true := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [PMF.uniformOfFintype_apply, Fintype.card_fin, ← mul_assoc,
          ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hm), ENNReal.ofReal_natCast]
        simp only [div_eq_mul_inv]
    _ ≤ ∑ j : Fin m, (ProbComp.sampleUniformInterval m a).eval (some j.val) *
          test j.val true := by
        refine Finset.sum_le_sum fun j _ => ?_
        gcongr
        exact ProbComp.le_eval_sampleUniformInterval_some hm a j.isLt
    _ ≤ ∑' opt : Option ℕ, (ProbComp.sampleUniformInterval m a).eval opt *
          test (opt.getD 0) true := by
        let f : Fin m ↪ Option ℕ :=
          ⟨fun j => some j.val, fun _ _ h => Fin.ext (Option.some.inj h)⟩
        have hmap : ∑ j : Fin m, (ProbComp.sampleUniformInterval m a).eval (some j.val) *
              test j.val true =
            ∑ opt ∈ Finset.univ.map f, (ProbComp.sampleUniformInterval m a).eval opt *
              test (opt.getD 0) true := by
          rw [Finset.sum_map]
          rfl
        rw [hmap]
        exact sum_le_tsum _

private lemma bits_eq_bodd_cons_div2 {n : ℕ} (hn : 0 < n) :
    n.bits = n.bodd :: (n / 2).bits := by
  conv_lhs => rw [← Nat.bit_bodd_div2 n]
  exact Nat.bits_append_bit (n / 2) n.bodd fun h0 => by
    by_contra hbf
    simp only [Bool.not_eq_true] at hbf
    have h1 := Nat.bit_bodd_div2 n
    rw [Nat.div2_val, h0, hbf] at h1
    simp [Nat.bit_val] at h1
    omega

private lemma bits_length_mono {a b : ℕ} (hab : a ≤ b) : a.bits.length ≤ b.bits.length := by
  induction b using Nat.strong_induction_on generalizing a with
  | _ b ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · have hb : 0 < b := lt_of_lt_of_le ha hab
      rw [bits_eq_bodd_cons_div2 ha, bits_eq_bodd_cons_div2 hb, List.length_cons, List.length_cons]
      exact Nat.succ_le_succ (ih (b / 2) (Nat.div_lt_self hb (by norm_num))
        (Nat.div_le_div_right hab))

private lemma poly_length_of_cpt {α β : Type} {f : α → β} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} (h : ComputableInPolyTime f encIn encOut) :
    ∃ c d, ∀ a, (encOut (f a)).length ≤ c * ((encIn a).length + 1) ^ d := by
  obtain ⟨c, d, hbd⟩ := h.isPPTOn.length_le
  exact ⟨c, d, fun a => hbd a (f a) (by simp [ProbComp.eval_pure])⟩

private lemma encList_bits_length_bound (B : ℕ) (xs : List (List Bool))
    (hxs : ∀ x ∈ xs, x.length ≤ B) :
    (encList encBits xs).length ≤ 2 * xs.length * (B + 1) + 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : x.length ≤ B := hxs x List.mem_cons_self
    have htl := ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)
    have hcons : (encList encBits (x :: xs)).length ≤
        2 * x.length + (encList encBits xs).length + 1 := by enc_len
    simp only [List.length_cons]
    nlinarith

private lemma groupElem_base_bound (F : PrimeOrderGroupFamily) (c₀ e₀ oC oD gC gD : ℕ) :
    ∃ CB eB, ∀ n d, (F.encDesc d).length ≤ c₀ * (n + 1) ^ e₀ →
      (F.order d).bits.length ≤ oC * ((F.encDesc d).length + 1) ^ oD →
      (F.encode d (F.generator d)).length ≤ gC * ((F.encDesc d).length + 1) ^ gD →
      ∀ a : ZMod (F.order d), a.val.bits.length ≤ (F.order d).bits.length →
        (encProd F.encDesc (encProd encNat encBits)
          (d, a.val, F.encode d (F.generator d))).length + 1 ≤ CB * (n + 1) ^ eB := by
  let pE := max 1 (max oD gD)
  let eB := max 1 e₀ * pE
  let CB := (c₀ + 1) ^ pE * (2 * oC + gC + 2) + 4
  refine ⟨CB, eB, fun n d hdLen hoL hgL a haL => ?_⟩
  have hp1 : (F.encDesc d).length + 1 ≤ (c₀ + 1) * (n + 1) ^ max 1 e₀ := by
    have he0 : (n + 1) ^ e₀ ≤ (n + 1) ^ max 1 e₀ :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
    nlinarith [Nat.one_le_pow (max 1 e₀) (n + 1) (Nat.succ_pos n)]
  have hpowE : ((F.encDesc d).length + 1) ^ pE ≤ (c₀ + 1) ^ pE * (n + 1) ^ eB :=
    (Nat.pow_le_pow_left hp1 pE).trans_eq (by rw [Nat.mul_pow, ← Nat.pow_mul])
  have hp2 : ((F.encDesc d).length + 1) ^ oD ≤ (c₀ + 1) ^ pE * (n + 1) ^ eB :=
    (Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans
      hpowE
  have hp3 : ((F.encDesc d).length + 1) ^ gD ≤ (c₀ + 1) ^ pE * (n + 1) ^ eB :=
    (Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans
      hpowE
  have hdec : (encProd F.encDesc (encProd encNat encBits)
      (d, a.val, F.encode d (F.generator d))).length ≤
      2 * (F.encDesc d).length + 2 * (encNat a.val).length +
        (F.encode d (F.generator d)).length + 2 := by enc_len
  have he1 : (n + 1) ^ e₀ ≤ (n + 1) ^ eB := Nat.pow_le_pow_right (Nat.succ_pos _)
    (le_trans (le_max_right 1 e₀) (Nat.le_mul_of_pos_right _ (by omega)))
  have hcPow : 1 ≤ (c₀ + 1) ^ pE := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h1n : 1 ≤ (n + 1) ^ eB := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hcLe : c₀ ≤ (c₀ + 1) ^ pE := le_trans (Nat.le_succ c₀) (Nat.le_self_pow (by omega) _)
  have hdB : (F.encDesc d).length ≤ (c₀ + 1) ^ pE * (n + 1) ^ eB :=
    hdLen.trans (Nat.mul_le_mul hcLe he1)
  have hoB : oC * ((F.encDesc d).length + 1) ^ oD ≤ oC * (c₀ + 1) ^ pE * (n + 1) ^ eB := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hp2
  have hgB : gC * ((F.encDesc d).length + 1) ^ gD ≤ gC * (c₀ + 1) ^ pE * (n + 1) ^ eB := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hp3
  simp only [encNat_apply] at hdec
  dsimp only [CB]
  nlinarith

private lemma groupElem_enc_length_bound (F : PrimeOrderGroupFamily) (c₀ e₀ : ℕ) :
    ∃ C1 e1, ∀ n d, (F.encDesc d).length ≤ c₀ * (n + 1) ^ e₀ →
      ∀ a : ZMod (F.order d), (F.encode d (a • F.generator d)).length ≤ C1 * (n + 1) ^ e1 := by
  obtain ⟨oC, oD, hoBd⟩ := poly_length_of_cpt F.computableInPolyTime_order
  obtain ⟨gC, gD, hgBd⟩ := poly_length_of_cpt F.computableInPolyTime_generator
  obtain ⟨sC, sD, hsBd⟩ := poly_length_of_cpt F.computableInPolyTime_smul
  obtain ⟨CB, eB, hbase⟩ := groupElem_base_bound F c₀ e₀ oC oD gC gD
  refine ⟨sC * CB ^ sD, eB * sD, fun n d hdLen a => ?_⟩
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hsm : F.encode d (a • F.generator d) =
      F.smul (d, a.val, F.encode d (F.generator d)) := by
    rw [F.smul_encode, ZMod.natCast_zmod_val]
  have haLen : a.val.bits.length ≤ (F.order d).bits.length :=
    bits_length_mono (Nat.le_of_lt a.val_lt)
  have h1 := hbase n d hdLen (by simpa [encNat_apply] using hoBd d)
    (by simpa [encBits_apply] using hgBd d) a haLen
  rw [hsm]
  refine (hsBd (d, a.val, F.encode d (F.generator d))).trans ?_
  calc
    sC * ((encProd F.encDesc (encProd encNat encBits)
        (d, a.val, F.encode d (F.generator d))).length + 1) ^ sD
      ≤ sC * (CB * (n + 1) ^ eB) ^ sD := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 sD)
    _ = (sC * CB ^ sD) * (n + 1) ^ (eB * sD) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]

private lemma exists_poly_length_groupRing (F : PrimeOrderGroupFamily)
    {setup : ℕ → ProbComp F.Desc}
    (hsetupLen : ∃ c₀ e₀, ∀ n, ∀ d ∈ (setup n).eval.support,
      (F.encDesc d).length ≤ c₀ * (n + 1) ^ e₀)
    {ringSize : ℕ → ℕ} (hringBd : ∃ rC rD, ∀ n, ringSize n ≤ rC * (n + 1) ^ rD) :
    ∃ keyC keyD, ∀ n d ringW, d ∈ (setup n).eval.support →
      ringW.length ≤ ringSize n →
      (∀ pk ∈ ringW, ∃ a : ZMod (F.order d), pk = F.encode d (a • F.generator d)) →
      (encProd F.encDesc (encList encBits) (d, ringW)).length ≤ keyC * (n + 1) ^ keyD := by
  obtain ⟨c₀, e₀, hdesc⟩ := hsetupLen
  obtain ⟨rC, rD, hrBd⟩ := hringBd
  obtain ⟨C1, e1, hpkBd⟩ := groupElem_enc_length_bound F c₀ e₀
  refine ⟨2 * c₀ + 2 * rC * (C1 + 1) + 2, e₀ + rD + e1, ?_⟩
  intro n d ringW hd hlen hmem
  have hdLen : (F.encDesc d).length ≤ c₀ * (n + 1) ^ e₀ := hdesc n d hd
  have hlist := encList_bits_length_bound (C1 * (n + 1) ^ e1) ringW fun pk hpkMem => by
    obtain ⟨a, rfl⟩ := hmem pk hpkMem
    exact hpkBd n d hdLen a
  have hpair : (encProd F.encDesc (encList encBits) (d, ringW)).length ≤
      2 * (F.encDesc d).length + (encList encBits ringW).length + 1 := by enc_len
  have hring := hlen.trans (hrBd n)
  have hmul : 2 * ringW.length * (C1 * (n + 1) ^ e1 + 1) ≤
      2 * rC * (C1 + 1) * (n + 1) ^ (rD + e1) := by
    have h1 : C1 * (n + 1) ^ e1 + 1 ≤ (C1 + 1) * (n + 1) ^ e1 := by
      nlinarith [Nat.one_le_pow e1 (n + 1) (Nat.succ_pos n)]
    calc
      2 * ringW.length * (C1 * (n + 1) ^ e1 + 1)
        ≤ 2 * (rC * (n + 1) ^ rD) * ((C1 + 1) * (n + 1) ^ e1) := by
          rw [Nat.mul_assoc 2, Nat.mul_assoc 2]
          exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul hring h1)
      _ = 2 * rC * (C1 + 1) * (n + 1) ^ (rD + e1) := by rw [Nat.pow_add]; ring
  have hp1 : (n + 1) ^ e₀ ≤ (n + 1) ^ (e₀ + rD + e1) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  have hp2 : (n + 1) ^ (rD + e1) ≤ (n + 1) ^ (e₀ + rD + e1) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  have h1p : 1 ≤ (n + 1) ^ (e₀ + rD + e1) := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hd2 : 2 * (F.encDesc d).length ≤ 2 * c₀ * (n + 1) ^ (e₀ + rD + e1) := by
    have := Nat.mul_le_mul_left (2 * c₀) hp1
    linarith [Nat.mul_le_mul_left 2 hdLen]
  have hmul2 : 2 * rC * (C1 + 1) * (n + 1) ^ (rD + e1) ≤
      2 * rC * (C1 + 1) * (n + 1) ^ (e₀ + rD + e1) := Nat.mul_le_mul_left _ hp2
  have h1p2 : 2 ≤ 2 * (n + 1) ^ (e₀ + rD + e1) := by linarith [h1p]
  calc
    (encProd F.encDesc (encList encBits) (d, ringW)).length
      ≤ 2 * (F.encDesc d).length + (encList encBits ringW).length + 1 := hpair
    _ ≤ 2 * c₀ * (n + 1) ^ (e₀ + rD + e1) + 2 * rC * (C1 + 1) * (n + 1) ^ (e₀ + rD + e1) +
        2 * (n + 1) ^ (e₀ + rD + e1) := by linarith
    _ = (2 * c₀ + 2 * rC * (C1 + 1) + 2) * (n + 1) ^ (e₀ + rD + e1) := by ring

section FVar
variable (F : PrimeOrderGroupFamily)

/-- Sample pre-generated randomness (`hs`, `cs`, `ss`) for one simulated ring signing query. -/
noncomputable def sampleRingSimRaw (n : ℕ) (d : F.Desc) (m width : ℕ) :
    ProbComp RingSimRaw := do
  let hs ← OracleComp.replicate m (BitString.sampleList width)
  let cs ← OracleComp.replicate m (F.sampleExp n d)
  let ss ← OracleComp.replicate m (F.sampleExp n d)
  return ⟨hs, cs, ss⟩

private lemma isPPTOn_sampleRingSimRaw :
    IsPPTOn (encProd encUnary (encProd F.encDesc (encProd encUnary encUnary))) encRingSimRaw
      (fun p => sampleRingSimRaw F p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let encIn := encProd encUnary (encProd F.encDesc (encProd encUnary encUnary))
  have hhs : IsPPTOn encIn (encList encBits)
      (fun p => OracleComp.replicate p.2.2.1 (BitString.sampleList p.2.2.2)) :=
    (isPPTOn_sampleList.preprocess (by fun_prop)).replicate (by fun_prop)
  have hcs : IsPPTOn (encProd encIn (encList encBits)) (encList encNat)
      (fun p => OracleComp.replicate p.1.2.2.1 (F.sampleExp p.1.1 p.1.2.1)) :=
    (F.isPPTOn_sampleExp (by fun_prop) (by fun_prop)).replicate (by fun_prop)
  have hss : IsPPTOn (encProd (encProd encIn (encList encBits)) (encList encNat)) (encList encNat)
      (fun p => OracleComp.replicate p.1.1.2.2.1 (F.sampleExp p.1.1.1 p.1.1.2.1)) :=
    (F.isPPTOn_sampleExp (by fun_prop) (by fun_prop)).replicate (by fun_prop)
  have hraw : ComputableInPolyTime
      (fun p : ((ℕ × F.Desc × ℕ × ℕ) × List (List Bool)) × List ℕ × List ℕ =>
        (⟨p.1.2, p.2.1, p.2.2⟩ : RingSimRaw))
      (encProd (encProd encIn (encList encBits)) (encProd (encList encNat) (encList encNat)))
      encRingSimRaw := by fun_prop
  have hmap := IsPPTOn.map_pair hss (by fun_prop : ComputableInPolyTime
    (fun p : (((ℕ × F.Desc × ℕ × ℕ) × List (List Bool)) × List ℕ) × List ℕ =>
      (⟨p.1.1.2, p.1.2, p.2⟩ : RingSimRaw))
    (encProd (encProd (encProd encIn (encList encBits)) (encList encNat)) (encList encNat))
    encRingSimRaw)
  unfold sampleRingSimRaw
  exact (IsPPTOn.bind_pair hhs (IsPPTOn.bind_pair hcs hmap)).congr fun _ => rfl

/-- Word-level embedding of discrete-log challenge `yWord` at index `jStar` inside a ring of size
`m`. -/
def embedDLWord (d : F.Desc) (m : ℕ) (yWord : List Bool) (jStar : ℕ)
    (skWords : List ℕ) : List (List Bool) :=
  (List.range m).map fun i =>
    if i == jStar then yWord
    else F.smul (d, skWords.getD i 0, F.encode d (F.generator d))

private lemma computableInPolyTime_embedDLWord :
    ComputableInPolyTime
      (fun p : F.Desc × List Bool × ℕ × ℕ × List ℕ =>
        embedDLWord F p.1 p.2.2.1 p.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd F.encDesc (encProd encBits (encProd encUnary (encProd encUnary (encList encNat)))))
      (encList encBits) := by
  let T := F.Desc × List Bool × ℕ × ℕ × List ℕ
  let encIn : T ↪ List Bool :=
    encProd F.encDesc (encProd encBits (encProd encUnary (encProd encUnary (encList encNat))))
  have hp1 : ComputableInPolyTime (fun p : T × ℕ => p.1) (encProd encIn encUnary) encIn :=
    ComputableInPolyTime.fst _ _
  have hd : ComputableInPolyTime (fun p : T × ℕ => p.1.1) (encProd encIn encUnary) F.encDesc :=
    (ComputableInPolyTime.fst _ _).comp hp1
  have hp12 : ComputableInPolyTime (fun p : T × ℕ => p.1.2) (encProd encIn encUnary)
      (encProd encBits (encProd encUnary (encProd encUnary (encList encNat)))) :=
    (ComputableInPolyTime.snd _ _).comp hp1
  have hy : ComputableInPolyTime (fun p : T × ℕ => p.1.2.1) (encProd encIn encUnary) encBits :=
    (ComputableInPolyTime.fst _ _).comp hp12
  have hm : ComputableInPolyTime (fun p : T => p.2.2.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hp122 : ComputableInPolyTime (fun p : T × ℕ => p.1.2.2.2) (encProd encIn encUnary)
      (encProd encUnary (encList encNat)) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hp12)
  have hj : ComputableInPolyTime (fun p : T × ℕ => p.1.2.2.2.1)
      (encProd encIn encUnary) encUnary := (ComputableInPolyTime.fst _ _).comp hp122
  have hsks : ComputableInPolyTime (fun p : T × ℕ => p.1.2.2.2.2)
      (encProd encIn encUnary) (encList encNat) := (ComputableInPolyTime.snd _ _).comp hp122
  have hi : ComputableInPolyTime (fun p : T × ℕ => p.2) (encProd encIn encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hgen : ComputableInPolyTime (fun p : T × ℕ => F.encode p.1.1 (F.generator p.1.1))
      (encProd encIn encUnary) encBits := F.computableInPolyTime_generator.comp hd
  have hsk := ComputableInPolyTime.listGetDWithInput hsks hi 0
  have hsm : ComputableInPolyTime
      (fun p : T × ℕ =>
        F.smul (p.1.1, p.1.2.2.2.2.getD p.2 0, F.encode p.1.1 (F.generator p.1.1)))
      (encProd encIn encUnary) encBits :=
    F.computableInPolyTime_smul.comp (hd.prod (hsk.prod hgen))
  have hcond : ComputableInPolyTime (fun p : T × ℕ => p.2 == p.1.2.2.2.1)
      (encProd encIn encUnary) encBool :=
    (by fun_prop : ComputableInPolyTime (fun q : ℕ × ℕ => q.1 == q.2)
      (encProd encUnary encUnary) encBool).comp (hi.prod hj)
  have hstep := ComputableInPolyTime.ite hcond hy hsm
  unfold embedDLWord
  exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hm) hstep

private lemma embedDLWord_eq_embedDL (d : F.Desc) {m : ℕ} (y : F.Carrier d) (jStar : Fin m)
    (skRest : Fin m → ZMod (F.order d)) :
    embedDLWord F d m (F.encode d y) jStar.val (List.ofFn fun i => (skRest i).val) =
      embedDL F y jStar skRest := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  apply List.ext_getElem (by simp [embedDLWord, embedDL])
  intro i hi1 hi2
  have hi : i < m := by simpa [embedDLWord] using hi1
  simp only [embedDLWord, embedDL, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  by_cases hij : i = jStar.val
  · simp [hij]
  · have hget : (List.ofFn fun k : Fin m => (skRest k).val).getD i 0 =
        (skRest ⟨i, hi⟩).val := by
      simp [List.getD_eq_getElem?_getD, hi]
    have hne : (⟨i, hi⟩ : Fin m) ≠ jStar := fun h => hij (congrArg Fin.val h)
    simp only [hij, beq_iff_eq, ↓reduceIte, hget]
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne), F.smul_encode, ZMod.natCast_zmod_val]

/-- Key setup for the shared discrete-log forking reduction, embedding challenge `yWord` at a
uniformly sampled ring position. -/
noncomputable def ringForkKeySetup (n m : ℕ) (d : F.Desc) (yWord : List Bool) :
    ProbComp (List (List Bool)) := do
  let jOpt ← ProbComp.sampleUniformInterval m (n + 1)
  let skWords ← OracleComp.replicate m (F.sampleExp n d)
  return embedDLWord F d m yWord (jOpt.getD 0) skWords

private lemma isPPTOn_ringForkKeySetup {ringSize : ℕ → ℕ}
    (hringComp : ComputableInPolyTime ringSize encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) (encList encBits)
      (fun p => ringForkKeySetup F p.1 (ringSize p.1) p.2.1 p.2.2) := by
  let encIn := encProd encUnary (encProd F.encDesc encBits)
  have hrIn : ComputableInPolyTime (fun p : ℕ × F.Desc × List Bool => ringSize p.1)
      encIn encUnary := hringComp.comp (ComputableInPolyTime.fst _ _)
  have hj : IsPPTOn encIn (encOption encUnary)
      (fun p => ProbComp.sampleUniformInterval (ringSize p.1) (p.1 + 1)) :=
    isPPTOn_sampleUniformInterval hrIn (by fun_prop)
  have hsk : IsPPTOn (encProd encIn (encOption encUnary)) (encList encNat)
      (fun p => OracleComp.replicate (ringSize p.1.1) (F.sampleExp p.1.1 p.1.2.1)) :=
    (F.isPPTOn_sampleExp (by fun_prop) (by fun_prop)).replicate (hrIn.comp (by fun_prop))
  let enc2 := encProd (encProd encIn (encOption encUnary)) (encList encNat)
  have hd : ComputableInPolyTime (fun p : ((ℕ × F.Desc × List Bool) × Option ℕ) × List ℕ =>
      p.1.1.2.1) enc2 F.encDesc := by fun_prop
  have hy : ComputableInPolyTime (fun p : ((ℕ × F.Desc × List Bool) × Option ℕ) × List ℕ =>
      p.1.1.2.2) enc2 encBits := by fun_prop
  have hm : ComputableInPolyTime (fun p : ((ℕ × F.Desc × List Bool) × Option ℕ) × List ℕ =>
      ringSize p.1.1.1) enc2 encUnary := hrIn.comp (by fun_prop)
  have hjD : ComputableInPolyTime (fun p : ((ℕ × F.Desc × List Bool) × Option ℕ) × List ℕ =>
      p.1.2.getD 0) enc2 encUnary :=
    ComputableInPolyTime.optionGetDWithInput (by fun_prop) (by fun_prop)
  have hskL : ComputableInPolyTime (fun p : ((ℕ × F.Desc × List Bool) × Option ℕ) × List ℕ =>
      p.2) enc2 (encList encNat) := ComputableInPolyTime.snd _ _
  have hemb := (computableInPolyTime_embedDLWord F).comp
    (hd.prod (hy.prod (hm.prod (hjD.prod hskL))))
  unfold ringForkKeySetup
  exact IsPPTOn.congr (IsPPTOn.bind_pair hj (IsPPTOn.map_pair hsk hemb)) fun _ => rfl

/-- Sample simulation randomness, saved adversary coins, and fresh RO answer bank for the shared
forking reduction. -/
noncomputable def ringForkBanksSample (c e keyC keyD : ℕ) (w ringSize : ℕ → ℕ)
    (isAOS : Bool) (n : ℕ) (d : F.Desc) (ringW : List (List Bool)) :
    ProbComp RingForkCallerData := do
  let m := ringSize n
  let width := w n
  let qBound := savedCoinBudget c e keyC keyD n
  let inputWord := encProd F.encDesc (encList encBits) (d, ringW)
  let items ← OracleComp.replicate qBound (sampleRingSimRaw F n d m width)
  let coins ← BitString.sampleList qBound
  let ans1 ← OracleComp.replicate qBound (BitString.sampleList width)
  return ⟨n, inputWord, ⟨ringW, width, isAOS, items, ans1⟩, coins⟩

private lemma isPPTOn_ringForkBanksSample (c e keyC keyD : ℕ) {w ringSize : ℕ → ℕ}
    (hwComp : ComputableInPolyTime w encUnary encUnary)
    (hringComp : ComputableInPolyTime ringSize encUnary encUnary) (isAOS : Bool) :
    IsPPTOn (encProd encUnary (encProd F.encDesc (encList encBits))) encRingForkCallerData
      (fun p => ringForkBanksSample F c e keyC keyD w ringSize isAOS p.1 p.2.1 p.2.2) := by
  let encIn := encProd encUnary (encProd F.encDesc (encList encBits))
  have hQ : ComputableInPolyTime (fun p : ℕ × F.Desc × List (List Bool) =>
      savedCoinBudget c e keyC keyD p.1) encIn encUnary := by
    unfold savedCoinBudget; fun_prop
  have hwIn : ComputableInPolyTime (fun p : ℕ × F.Desc × List (List Bool) => w p.1)
      encIn encUnary := hwComp.comp (ComputableInPolyTime.fst _ _)
  have hrIn : ComputableInPolyTime (fun p : ℕ × F.Desc × List (List Bool) => ringSize p.1)
      encIn encUnary := hringComp.comp (ComputableInPolyTime.fst _ _)
  have harg : ComputableInPolyTime (fun p : ℕ × F.Desc × List (List Bool) =>
      (p.1, p.2.1, ringSize p.1, w p.1))
      encIn (encProd encUnary (encProd F.encDesc (encProd encUnary encUnary))) :=
    (ComputableInPolyTime.fst _ _).prod
      (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).prod
        (hrIn.prod hwIn))
  have hit := ((isPPTOn_sampleRingSimRaw F).preprocess harg).replicate hQ
  have hcoins : IsPPTOn (encProd encIn (encList encRingSimRaw)) encBits
      (fun p => BitString.sampleList (savedCoinBudget c e keyC keyD p.1.1)) :=
    isPPTOn_sampleList.preprocess (hQ.comp (ComputableInPolyTime.fst _ _))
  have hans1 : IsPPTOn (encProd (encProd encIn (encList encRingSimRaw)) encBits) (encList encBits)
      (fun p => OracleComp.replicate (savedCoinBudget c e keyC keyD p.1.1.1)
        (BitString.sampleList (w p.1.1.1))) :=
    (isPPTOn_sampleList.preprocess
      (hwIn.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))).replicate
      (hQ.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  let encFin :=
    encProd (encProd (encProd encIn (encList encRingSimRaw)) encBits) (encList encBits)
  have hinp : ComputableInPolyTime
      (fun p : (((ℕ × F.Desc × List (List Bool)) × List RingSimRaw) × List Bool) ×
          List (List Bool) => p.1.1.1)
      encFin encIn :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hwNat : ComputableInPolyTime
      (fun p : (((ℕ × F.Desc × List (List Bool)) × List RingSimRaw) × List Bool) ×
          List (List Bool) => w p.1.1.1.1)
      encFin encNat := (ComputableInPolyTime.unary_to_binary.comp hwIn).comp hinp
  have hfin : ComputableInPolyTime
      (fun p : (((ℕ × F.Desc × List (List Bool)) × List RingSimRaw) × List Bool) ×
          List (List Bool) =>
        (⟨p.1.1.1.1, encProd F.encDesc (encList encBits) (p.1.1.1.2.1, p.1.1.1.2.2),
          ⟨p.1.1.1.2.2, w p.1.1.1.1, isAOS, p.1.1.2, p.2⟩, p.1.2⟩ : RingForkCallerData))
      encFin encRingForkCallerData := by
    have _ := hinp; have _ := hwNat; fun_prop
  unfold ringForkBanksSample
  exact IsPPTOn.congr (IsPPTOn.bind_pair hit
    (IsPPTOn.bind_pair hcoins (IsPPTOn.map_pair hans1 hfin))) fun _ => rfl

/-- Sample auxiliary random coordinates `(k, t)` via exact dyadic sampling when `isAOS` is
true, or `(0, 0)` deterministically otherwise. -/
noncomputable def ringForkAuxSample (m Q : ℕ) (isAOS : Bool) : ProbComp (ℕ × ℕ) :=
  if isAOS then do
    let k ← ProbComp.sampleDyadicIndex (m - 1)
    let t ← ProbComp.sampleDyadicIndex (max Q 1 - 1)
    return (k, t)
  else
    return (0, 0)

/-- Online coordinate-guess normalization factor (`4 * m * max Q 1` for AOS, `1` for CDS). -/
def ringForkAuxFactor (isAOS : Bool) (m Q : ℕ) : ℕ :=
  if isAOS then 4 * m * max Q 1 else 1

private lemma isPPTOn_ringForkAuxSample (isAOS : Bool) :
    IsPPTOn (encProd encUnary encUnary) (encProd encUnary encUnary)
      (fun p : ℕ × ℕ => ringForkAuxSample p.1 p.2 isAOS) := by
  cases isAOS with
  | false =>
    simpa [ringForkAuxSample] using
      (ComputableInPolyTime.const (0, 0) :
        ComputableInPolyTime _ (encProd encUnary encUnary) (encProd encUnary encUnary)).isPPTOn
  | true =>
    have hm1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 - 1)
        (encProd encUnary encUnary) encUnary :=
      ComputableInPolyTime.unary_sub' (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.const 1)
    have hq1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => max p.1.2 1 - 1)
        (encProd (encProd encUnary encUnary) encUnary) encUnary :=
      ComputableInPolyTime.unary_sub'
        (ComputableInPolyTime.unary_max.comp
          (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
            (ComputableInPolyTime.const 1)))
        (ComputableInPolyTime.const 1)
    have hk := isPPTOn_sampleDyadicIndex hm1
    have ht := isPPTOn_sampleDyadicIndex hq1
    have hpair : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => (p.1.2, p.2))
        (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary)
        (encProd encUnary encUnary) :=
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _)
    unfold ringForkAuxSample
    exact IsPPTOn.congr (IsPPTOn.bind_pair hk (IsPPTOn.map_pair ht hpair)) fun _ => rfl

lemma ringForkAuxSample_true_apply_ge {m Q : ℕ} (hm : 0 < m) (k : Fin m)
    (t : Fin (max Q 1)) :
    (4 * m * max Q 1 : ENNReal)⁻¹ ≤
      (ProbComp.eval (ringForkAuxSample m Q true)) (k.val, t.val) := by
  have hkLt : k.val < dyadicSize (m - 1) :=
    Nat.lt_of_le_of_lt (Nat.le_sub_one_of_lt k.isLt) (lt_dyadicSize _)
  have htLt : t.val < dyadicSize (max Q 1 - 1) :=
    Nat.lt_of_le_of_lt (Nat.le_sub_one_of_lt t.isLt) (lt_dyadicSize _)
  have hdm : dyadicSize (m - 1) ≤ 2 * m := by
    simpa [Nat.sub_add_cancel hm] using dyadicSize_le (m - 1)
  have hdq : dyadicSize (max Q 1 - 1) ≤ 2 * max Q 1 := by
    have hqPos : 0 < max Q 1 := lt_of_lt_of_le Nat.zero_lt_one (le_max_right Q 1)
    simpa [Nat.sub_add_cancel hqPos] using dyadicSize_le (max Q 1 - 1)
  have hev : ∀ b (x : ℕ) (hx : x < dyadicSize b),
      (ProbComp.eval (ProbComp.sampleDyadicIndex b)) x = (dyadicSize b : ENNReal)⁻¹ :=
    fun b x hx => by
      rw [ProbComp.eval_sampleDyadicIndex]
      simpa [PMF.uniformOfFintype_apply] using
        PMF.map_apply_of_injective (p := PMF.uniformOfFintype (Fin (dyadicSize b)))
          Fin.val_injective ⟨x, hx⟩
  have hmInv : (2 * m : ENNReal)⁻¹ ≤
      (ProbComp.eval (ProbComp.sampleDyadicIndex (m - 1))) k.val := by
    rw [hev (m - 1) k.val hkLt]
    exact ENNReal.inv_le_inv.mpr (by exact_mod_cast hdm)
  have hqInv : (2 * max Q 1 : ENNReal)⁻¹ ≤
      (ProbComp.eval (ProbComp.sampleDyadicIndex (max Q 1 - 1))) t.val := by
    rw [hev (max Q 1 - 1) t.val htLt]
    exact ENNReal.inv_le_inv.mpr (by exact_mod_cast hdq)
  have hprod : (4 * m * max Q 1 : ENNReal)⁻¹ =
      (2 * m : ENNReal)⁻¹ * (2 * max Q 1 : ENNReal)⁻¹ := by
    rw [← ENNReal.mul_inv (a := (2 * m : ENNReal)) (b := (2 * max Q 1 : ENNReal))
      (Or.inr (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _)))
      (Or.inl (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _)))]
    congr 1; ring
  rw [hprod]
  simp only [ringForkAuxSample, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
  rw [PMF.bind_apply]
  refine le_trans ?_ (le_tsum _ k.val)
  rw [PMF.bind_apply]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_tsum _ t.val) bot_le)
  simp only [PMF.pure_apply, ↓reduceIte, mul_one]
  exact mul_le_mul' hmInv hqInv

/-- First pass of the shared ring-signature forking reduction, returning caller data, auxiliary
sampled coordinates, and pass-1 transcript. -/
noncomputable def ringForkPass1 {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w ringSize : ℕ → ℕ) (isAOS : Bool) (n : ℕ) (input : F.Desc × List Bool) :
    ProbComp ((RingForkCallerData × (ℕ × ℕ)) × ((List Bool × List Bool) × RingForkState)) := do
  let ringW ← ringForkKeySetup F n (ringSize n) input.1 input.2
  let aux ← ringForkAuxSample (ringSize n) (savedCoinBudget c e keyC keyD n) isAOS
  let caller1 ← ringForkBanksSample F c e keyC keyD w ringSize isAOS n input.1 ringW
  let out1 ← ringForkRun F machine c e keyC keyD (input.1, caller1)
  return ((caller1, aux), out1)

private lemma isPPTOn_ringForkPass1 {k : ℕ} {Control : Type} [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    {w ringSize : ℕ → ℕ} (hwComp : ComputableInPolyTime w encUnary encUnary)
    (hringComp : ComputableInPolyTime ringSize encUnary encUnary) (isAOS : Bool) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits))
      (encProd (encProd encRingForkCallerData (encProd encUnary encUnary))
        (encProd (encProd encBits encBits) encRingForkState))
      (fun p => ringForkPass1 F machine c e keyC keyD w ringSize isAOS p.1 p.2) := by
  let encIn := encProd encUnary (encProd F.encDesc encBits)
  let encAux := encProd encUnary encUnary
  let enc1 := encProd encIn (encList encBits)
  let enc2 := encProd enc1 encAux
  let enc3 := encProd enc2 encRingForkCallerData
  let enc4 := encProd enc3 (encProd (encProd encBits encBits) encRingForkState)
  have hkey := isPPTOn_ringForkKeySetup F hringComp
  have hQ : ComputableInPolyTime (fun p : (ℕ × F.Desc × List Bool) × List (List Bool) =>
      savedCoinBudget c e keyC keyD p.1.1) enc1 encUnary := by
    unfold savedCoinBudget; fun_prop
  have hr1 : ComputableInPolyTime (fun p : (ℕ × F.Desc × List Bool) × List (List Bool) =>
      ringSize p.1.1) enc1 encUnary := hringComp.comp (by fun_prop)
  have haux := (isPPTOn_ringForkAuxSample isAOS).preprocess (hr1.prod hQ)
  have harg1 : ComputableInPolyTime
      (fun p : ((ℕ × F.Desc × List Bool) × List (List Bool)) × (ℕ × ℕ) =>
        (p.1.1.1, p.1.1.2.1, p.1.2))
      enc2 (encProd encUnary (encProd F.encDesc (encList encBits))) := by fun_prop
  have hbanks := (isPPTOn_ringForkBanksSample F c e keyC keyD hwComp hringComp isAOS).preprocess
    harg1
  have harg2 : ComputableInPolyTime
      (fun p : (((ℕ × F.Desc × List Bool) × List (List Bool)) × (ℕ × ℕ)) × RingForkCallerData =>
        (p.1.1.1.2.1, p.2))
      enc3 (encProd F.encDesc encRingForkCallerData) := by fun_prop
  have hrun := (isPPTOn_ringForkRun F machine c e keyC keyD).preprocess harg2
  have hret : ComputableInPolyTime
      (fun p : ((((ℕ × F.Desc × List Bool) × List (List Bool)) × (ℕ × ℕ)) ×
          RingForkCallerData) × ((List Bool × List Bool) × RingForkState) =>
        ((p.1.2, p.1.1.2), p.2))
      enc4 (encProd (encProd encRingForkCallerData encAux)
        (encProd (encProd encBits encBits) encRingForkState)) := by fun_prop
  unfold ringForkPass1
  exact IsPPTOn.congr (IsPPTOn.bind_pair hkey (IsPPTOn.bind_pair haux
    (IsPPTOn.bind_pair hbanks (IsPPTOn.map_pair hrun hret)))) fun _ => rfl

/-- Shared two-pass forking reduction adversary parameterized by fork-index selector `idxFn` and
discrete-log extractor `extractFn`. -/
noncomputable def ringForkAdversary {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w ringSize : ℕ → ℕ) (isAOS : Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (extractFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) ×
      ((List Bool × List Bool) × RingForkState) → List Bool)
    (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) := do
  let pass1 ← ringForkPass1 F machine c e keyC keyD w ringSize isAOS n input
  let d := input.1
  let ((caller1, aux), out1) := pass1
  let ringW := caller1.banks.ringW
  let j1 := (idxFn (d, ringW, w n, aux, out1)).getD 0
  let ans2 ← OracleComp.replicate (savedCoinBudget c e keyC keyD n) (BitString.sampleList (w n))
  let banks2 : RingForkBanks :=
    { caller1.banks with answers := caller1.banks.answers.take j1 ++ ans2.drop j1 }
  let out2 ← ringForkRun F machine c e keyC keyD (d, { caller1 with banks := banks2 })
  return extractFn (d, ringW, w n, aux, out1, out2)

private lemma isPPTOn_ringForkAdversary_pass2 {k : ℕ} {Control : Type} [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    {w : ℕ → ℕ} (hwComp : ComputableInPolyTime w encUnary encUnary)
    {idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ}
    (hidx : ComputableInPolyTime idxFn (encRingForkIdxIn F) (encOption encUnary)) :
    let encIn := encProd encUnary (encProd F.encDesc encBits)
    let encOut1 := encProd (encProd encRingForkCallerData (encProd encUnary encUnary))
      encRingForkOut
    let encP2 := encProd (encProd encIn encOut1) (encList encBits)
    IsPPTOn encP2 encRingForkOut
      (fun p =>
        let j1 := (idxFn (p.1.1.2.1, p.1.2.1.1.banks.ringW, w p.1.1.1, p.1.2.1.2,
          p.1.2.2)).getD 0
        ringForkRun F machine c e keyC keyD (p.1.1.2.1,
          { p.1.2.1.1 with banks :=
            { p.1.2.1.1.banks with
              answers := p.1.2.1.1.banks.answers.take j1 ++ p.2.drop j1 } })) := by
  let encIn := encProd encUnary (encProd F.encDesc encBits)
  let encOut1 := encProd (encProd encRingForkCallerData (encProd encUnary encUnary))
    (encProd (encProd encBits encBits) encRingForkState)
  let encP2 := encProd (encProd encIn encOut1) (encList encBits)
  have hp12 : ComputableInPolyTime
      (fun p : ((ℕ × F.Desc × List Bool) × ((RingForkCallerData × (ℕ × ℕ)) ×
        ((List Bool × List Bool) × RingForkState))) × List (List Bool) => p.1)
      encP2 (encProd encIn encOut1) := ComputableInPolyTime.fst _ _
  have hd : ComputableInPolyTime (fun p => p.1.1.2.1) encP2 F.encDesc := by
    have _ := hp12; fun_prop
  have hc1 : ComputableInPolyTime (fun p => p.1.2.1.1) encP2 encRingForkCallerData := by
    have _ := hp12; fun_prop
  have haux : ComputableInPolyTime (fun p => p.1.2.1.2) encP2 (encProd encUnary encUnary) := by
    have _ := hp12; fun_prop
  have ho1 : ComputableInPolyTime (fun p => p.1.2.2) encP2
      (encProd (encProd encBits encBits) encRingForkState) := by
    have _ := hp12; fun_prop
  have hwN : ComputableInPolyTime (fun p => w p.1.1.1) encP2 encNat :=
    (ComputableInPolyTime.unary_to_binary.comp hwComp).comp
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hp12))
  have hrW : ComputableInPolyTime (fun p => p.1.2.1.1.banks.ringW) encP2 (encList encBits) := by
    have _ := hc1; fun_prop
  have hj1 : ComputableInPolyTime
      (fun p => (idxFn (p.1.1.2.1, p.1.2.1.1.banks.ringW, w p.1.1.1, p.1.2.1.2,
        p.1.2.2)).getD 0)
      encP2 encUnary :=
    ComputableInPolyTime.optionGetDWithInput
      (hidx.comp (hd.prod (hrW.prod (hwN.prod (haux.prod ho1))))) (by fun_prop)
  have hans1 : ComputableInPolyTime (fun p => p.1.2.1.1.banks.answers) encP2 (encList encBits) := by
    have _ := hc1; fun_prop
  have htake := (ComputableInPolyTime.takeUnary encBits).comp (hans1.prod hj1)
  have hdrop := (ComputableInPolyTime.dropUnary (encA := encBits)).comp
    ((ComputableInPolyTime.snd _ _).prod hj1)
  have hbanks2 : ComputableInPolyTime
      (fun p =>
        let j1 := (idxFn (p.1.1.2.1, p.1.2.1.1.banks.ringW, w p.1.1.1, p.1.2.1.2,
          p.1.2.2)).getD 0
        (p.1.1.2.1, ({ p.1.2.1.1 with banks :=
          { p.1.2.1.1.banks with answers := p.1.2.1.1.banks.answers.take j1 ++ p.2.drop j1 } } :
          RingForkCallerData)))
      encP2 (encProd F.encDesc encRingForkCallerData) := by
    have _ := hd; have _ := hc1; have _ := htake; have _ := hdrop; fun_prop
  exact (isPPTOn_ringForkRun F machine c e keyC keyD).preprocess hbanks2

lemma isPPTOn_ringForkAdversary {k : ℕ} {Control : Type} [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    {w ringSize : ℕ → ℕ} (hwComp : ComputableInPolyTime w encUnary encUnary)
    (hringComp : ComputableInPolyTime ringSize encUnary encUnary) (isAOS : Bool)
    {idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ}
    {extractFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) ×
      ((List Bool × List Bool) × RingForkState) → List Bool}
    (hidx : ComputableInPolyTime idxFn (encRingForkIdxIn F) (encOption encUnary))
    (hext : ComputableInPolyTime extractFn
      (encProd F.encDesc (encProd (encList encBits) (encProd encNat
        (encProd (encProd encUnary encUnary)
          (encProd encRingForkOut encRingForkOut)))))
      encBits) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun p => ringForkAdversary F machine c e keyC keyD w ringSize isAOS idxFn extractFn
        p.1 p.2) := by
  let encIn := encProd encUnary (encProd F.encDesc encBits)
  let encOut1 := encProd (encProd encRingForkCallerData (encProd encUnary encUnary))
    (encProd (encProd encBits encBits) encRingForkState)
  let encP2 := encProd (encProd encIn encOut1) (encList encBits)
  let encP3 := encProd encP2 (encProd (encProd encBits encBits) encRingForkState)
  have hp1 := isPPTOn_ringForkPass1 F machine c e keyC keyD hwComp hringComp isAOS
  have hQ : ComputableInPolyTime (fun p : (ℕ × F.Desc × List Bool) × _ =>
      savedCoinBudget c e keyC keyD p.1.1) (encProd encIn encOut1) encUnary := by
    unfold savedCoinBudget; fun_prop
  have hw1 : ComputableInPolyTime (fun p : (ℕ × F.Desc × List Bool) × _ => w p.1.1)
      (encProd encIn encOut1) encUnary := hwComp.comp (by fun_prop)
  have hans2 : IsPPTOn (encProd encIn encOut1) (encList encBits)
      (fun p => OracleComp.replicate (savedCoinBudget c e keyC keyD p.1.1)
        (BitString.sampleList (w p.1.1))) :=
    (isPPTOn_sampleList.preprocess hw1).replicate hQ
  have hp2 := isPPTOn_ringForkAdversary_pass2 F machine c e keyC keyD hwComp hidx
  have hf3 : ComputableInPolyTime (fun p => p.1) encP3 encP2 := ComputableInPolyTime.fst _ _
  have hf12 : ComputableInPolyTime (fun p => p.1.1) encP3 (encProd encIn encOut1) :=
    (ComputableInPolyTime.fst _ _).comp hf3
  have hd : ComputableInPolyTime (fun p => p.1.1.1.2.1) encP3 F.encDesc := by
    have _ := hf12; fun_prop
  have hrW : ComputableInPolyTime (fun p => p.1.1.2.1.1.banks.ringW) encP3 (encList encBits) := by
    have _ := hf12; fun_prop
  have haux : ComputableInPolyTime (fun p => p.1.1.2.1.2) encP3 (encProd encUnary encUnary) := by
    have _ := hf12; fun_prop
  have hwN : ComputableInPolyTime (fun p => w p.1.1.1.1) encP3 encNat :=
    (ComputableInPolyTime.unary_to_binary.comp hwComp).comp
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hf12))
  have ho1 : ComputableInPolyTime (fun p => p.1.1.2.2) encP3
      (encProd (encProd encBits encBits) encRingForkState) := by
    have _ := hf12; fun_prop
  have ho2 : ComputableInPolyTime (fun p => p.2) encP3
      (encProd (encProd encBits encBits) encRingForkState) := ComputableInPolyTime.snd _ _
  have hext' := hext.comp (hd.prod (hrW.prod (hwN.prod (haux.prod (ho1.prod ho2)))))
  unfold ringForkAdversary
  exact IsPPTOn.congr (IsPPTOn.bind_pair hp1
    (IsPPTOn.bind_pair hans2 (IsPPTOn.map_pair hp2 hext'))) fun _ => rfl

end FVar

end RingForkAdversary

section RingForkBridge

open PrimeOrderGroupFamily Turing.MultiTapeTM Cslib.Probability Cslib.Crypto.Protocols.ROMSignature

variable (F : PrimeOrderGroupFamily)

/-- Single-step RO/signing oracle kernel over an explicit bitstring RO cache for forking coin
factorization. -/
noncomputable def ringForkStepSampleExp (isAOS : Bool) (d : F.Desc)
    (n width : ℕ) (ringW : List (List Bool)) (q : Bool × List Bool) :
    StateT (List (List Bool × List Bool) × List (List Bool)) PMF
      (ROMSignature.RawWordSpec q) :=
  fun st =>
  if q.1 then
    match st.1.lookup q.2 with
    | some ans => PMF.pure (ans, st)
    | none => (PMF.uniformOfFintype (BitString width)).map fun wAns =>
        let ans := List.ofFn wAns
        (ans, ((q.2, ans) :: st.1, st.2))
  else
    let sq := decoderRingSignQuery.decode q.2
    if (encRingSignQuery sq == q.2) && (sq.signer < ringW.length) then
      (ProbComp.eval (sampleRingSimRaw F n d ringW.length width)).map fun raw =>
        let res := if isAOS then aosSimBuild F d ringW width sq.signer sq.msg raw
          else cdsSimBuild F d ringW width sq.signer sq.msg raw
        (res.2, (res.1 ++ st.1, sq.msg :: st.2))
    else
      PMF.pure ([], st)

lemma isQueryBounded_ringForkOracleStep {α : Type} (d : F.Desc)
    (ringW : List (List Bool)) (width : ℕ) (isAOS : Bool) (items : List RingSimRaw)
    {prog : OracleComp ROMSignature.RawWordSpec α} {k : ℕ} (hk : prog.IsQueryBounded k)
    (st : RingForkState) :
    ((OracleComp.interpret (ringForkOracleStep F d ringW width isAOS items) prog).run
      st).IsQueryBounded k := by
  induction hk generalizing st with
  | pure a n => exact OracleComp.IsCostBounded.pure _ n
  | liftBind q cont n _ ih =>
    rcases q with ⟨op, word⟩
    rw [OracleComp.run_interpret_bind, OracleComp.run_interpret_query]
    cases op with
    | true =>
      dsimp only [ringForkOracleStep, StateT.run]
      simp only [↓reduceIte]
      cases st.table.lookup word with
      | some ans =>
        simp only [pure_bind]
        exact (ih ans st).mono (Nat.le_succ n)
      | none =>
        simp only [bind_assoc, pure_bind]
        have hbd := (OracleComp.IsCostBounded.query (cost := fun _ => 1) word).bind (m := n)
          fun wAns => ih (List.ofFn wAns)
            { st with
              table := (word, List.ofFn wAns) :: st.table
              roKeys := word :: st.roKeys
              count := st.count + 1 }
        exact hbd.mono (by omega)
    | false =>
      dsimp only [ringForkOracleStep, StateT.run]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hact : ((encRingSignQuery (decoderRingSignQuery.decode word) == word) &&
          ((decoderRingSignQuery.decode word).signer < ringW.length)) = true
      · simp only [hact, ↓reduceIte, pure_bind]
        exact (ih _ _).mono (Nat.le_succ n)
      · have hactF : ((encRingSignQuery (decoderRingSignQuery.decode word) == word) &&
            ((decoderRingSignQuery.decode word).signer < ringW.length)) = false :=
          Bool.eq_false_iff.mpr hact
        simp only [hactF, Bool.false_eq_true, ↓reduceIte, pure_bind]
        exact (ih [] st).mono (Nat.le_succ n)

private lemma ringFork_banks_equiv_online_sign {α : Type} (isAOS : Bool) (d : F.Desc)
    (n width Q : ℕ) (ringW : List (List Bool)) (word : List Bool)
    (cont : List Bool → OracleComp ROMSignature.RawWordSpec α) (k : ℕ)
    (prefixItems : List RingSimRaw) (st : RingForkState) (hpref : prefixItems.length = st.used)
    (hused : st.used + (k + 1) ≤ Q) (cnt : ℕ)
    (ih : ∀ a prefix' (st' : RingForkState), prefix'.length = st'.used → st'.used + k ≤ Q →
      ∀ cnt',
        ((ProbComp.eval
            (OracleComp.replicate (Q - st'.used) (sampleRingSimRaw F n d ringW.length width))).bind
            fun tail =>
          StateT.run (OracleComp.interpret OracleComp.countingUniform
            (StateT.run (OracleComp.interpret
              (ringForkOracleStep F d ringW width isAOS (prefix' ++ tail))
              (cont a)) st')) cnt').map
          (fun ((r, sf), _) => (r, (sf.table, sf.log))) =
        StateT.run (OracleComp.interpret (ringForkStepSampleExp F isAOS d n width ringW)
          (cont a)) (st'.table, st'.log)) :
    ((ProbComp.eval
        (OracleComp.replicate (Q - st.used) (sampleRingSimRaw F n d ringW.length width))).bind
        fun tail =>
      StateT.run (OracleComp.interpret OracleComp.countingUniform
        (StateT.run (OracleComp.interpret
          (ringForkOracleStep F d ringW width isAOS (prefixItems ++ tail))
          (OracleComp.query (spec := ROMSignature.RawWordSpec) (false, word) >>= cont)) st))
        cnt).map
      (fun ((r, sf), _) => (r, (sf.table, sf.log))) =
    StateT.run (OracleComp.interpret (ringForkStepSampleExp F isAOS d n width ringW)
      (OracleComp.query (spec := ROMSignature.RawWordSpec) (false, word) >>= cont))
      (st.table, st.log) := by
  simp only [interp_norm]
  dsimp only [StateT.run, ringForkOracleStep, ringForkStepSampleExp]
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hact : ((encRingSignQuery (decoderRingSignQuery.decode word) == word) &&
      ((decoderRingSignQuery.decode word).signer < ringW.length)) = true
  · have hsub : Q - st.used = (Q - (st.used + 1)) + 1 := by omega
    simp only [hact, ↓reduceIte, interp_norm, Cslib.StateT.pure_apply, PMF.monad_pure_eq_pure,
      PMF.monad_bind_eq_bind, PMF.pure_bind]
    rw [hsub, OracleComp.replicate_succ, ProbComp.eval_bind]
    simp only [ProbComp.eval_map, PMF.map_bind, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun raw => ?_)
    have hget : ∀ tail, (prefixItems ++ raw :: tail).getD st.used default = raw := fun tail => by
      simp [List.getD, hpref]
    have hpref' : (prefixItems ++ [raw]).length = st.used + 1 := by simp [hpref]
    let q := decoderRingSignQuery.decode word
    let res := if isAOS then aosSimBuild F d ringW width q.signer q.msg raw
      else cdsSimBuild F d ringW width q.signer q.msg raw
    let st' : RingForkState :=
      { st with table := res.1 ++ st.table, log := q.msg :: st.log, used := st.used + 1 }
    have hih := ih res.2 (prefixItems ++ [raw]) st' hpref' (by dsimp only [st']; omega) cnt
    simp only [List.append_assoc, List.singleton_append] at hih
    dsimp only [st', res, q] at hih
    rw [← PMF.map_bind]
    refine Eq.trans ?_ hih
    refine congrArg (PMF.map _) (congrArg (PMF.bind _) (funext fun tail => ?_))
    simp only [hget tail]
    rfl
  · have hactF : ((encRingSignQuery (decoderRingSignQuery.decode word) == word) &&
        ((decoderRingSignQuery.decode word).signer < ringW.length)) = false :=
      Bool.eq_false_iff.mpr hact
    simp only [hactF, Bool.false_eq_true, ↓reduceIte, interp_norm, Cslib.StateT.pure_apply,
      PMF.monad_pure_eq_pure, PMF.monad_bind_eq_bind, PMF.pure_bind]
    exact ih [] prefixItems st hpref (by omega) cnt

private lemma ringFork_banks_equiv_online {α : Type} (isAOS : Bool) (d : F.Desc)
    (n width Q : ℕ) (ringW : List (List Bool))
    {prog : OracleComp ROMSignature.RawWordSpec α} {k : ℕ} (hk : prog.IsQueryBounded k)
    (prefixItems : List RingSimRaw) (st : RingForkState) (hpref : prefixItems.length = st.used)
    (hused : st.used + k ≤ Q) (cnt : ℕ) :
    ((ProbComp.eval
        (OracleComp.replicate (Q - st.used) (sampleRingSimRaw F n d ringW.length width))).bind
        fun tail =>
      StateT.run (OracleComp.interpret OracleComp.countingUniform
        (StateT.run (OracleComp.interpret
          (ringForkOracleStep F d ringW width isAOS (prefixItems ++ tail)) prog) st))
        cnt).map
      (fun ((r, sf), _) => (r, (sf.table, sf.log))) =
    StateT.run (OracleComp.interpret (ringForkStepSampleExp F isAOS d n width ringW) prog)
      (st.table, st.log) := by
  induction hk generalizing prefixItems st cnt with
  | pure a m =>
    simp only [OracleComp.run_interpret_pure, PMF.monad_pure_eq_pure, PMF.pure_map, PMF.bind_const]
  | liftBind q cont m hcont ih =>
    rcases q with ⟨op, word⟩
    cases op with
    | false =>
      exact ringFork_banks_equiv_online_sign F isAOS d n width Q ringW word cont m
        prefixItems st hpref hused cnt (fun a p' st' hp hu c' => ih a p' st' hp hu c')
    | true =>
      simp only [interp_norm]
      dsimp only [StateT.run, ringForkOracleStep, ringForkStepSampleExp]
      simp only [↓reduceIte]
      cases st.table.lookup word with
      | some ans =>
        simp only [interp_norm, Cslib.StateT.pure_apply, PMF.monad_pure_eq_pure,
          PMF.monad_bind_eq_bind, PMF.pure_bind]
        exact ih ans prefixItems st hpref (by omega) cnt
      | none =>
        simp only [interp_norm, Cslib.StateT.bind_apply, Cslib.StateT.pure_apply,
          OracleComp.countingUniform,
          PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.bind_map,
          PMF.bind_bind, Function.comp_def]
        rw [PMF.bind_comm]
        simp only [PMF.pure_bind]
        refine congrArg (PMF.bind _) (funext fun wAns => ?_)
        let st' : RingForkState :=
          { st with
            table := (word, List.ofFn wAns) :: st.table
            roKeys := word :: st.roKeys
            count := st.count + 1 }
        rw [← PMF.map_bind]
        exact ih (List.ofFn wAns) prefixItems st' hpref (by dsimp only [st']; omega) (cnt + 1)

/-- Forking-lemma wrapper running the PTM forger via `savedWordReplay` over raw `BitString (w n)`
RO answers and returning `(idxFn (...), forgerOut, st)`. -/
noncomputable def ringForkProgram {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w : ℕ → ℕ) (isAOS : Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (n : ℕ) (s : F.Desc × List (List Bool) × List RingSimRaw × List Bool × (ℕ × ℕ)) :
    OracleComp (fun _ : List Bool => BitString (w n))
      (Option ℕ × ((List Bool × List Bool) × RingForkState)) := do
  let (d, ringW, items, coins, aux) := s
  let inputWord := encProd F.encDesc (encList encBits) (d, ringW)
  let raw := ROMSignature.savedWordReplay machine
    (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
    c e keyC keyD (n, inputWord, coins)
  let out ← (OracleComp.interpret
    (ringForkOracleStep F d ringW (w n) isAOS items) raw).run ringForkInitState
  return (idxFn (d, ringW, w n, aux, out), out)

private lemma isQueryBounded_ringForkProgram {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w : ℕ → ℕ) (isAOS : Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (n : ℕ) (s : F.Desc × List (List Bool) × List RingSimRaw × List Bool × (ℕ × ℕ)) :
    (ringForkProgram F machine c e keyC keyD w isAOS idxFn n s).IsQueryBounded
      (savedCoinBudget c e keyC keyD n) := by
  dsimp only [ringForkProgram]
  have hraw := ROMSignature.isQueryBounded_savedWordReplay machine
    (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
    (fun op word => OracleComp.IsCostBounded.query (op, word))
    c e keyC keyD n (encProd F.encDesc (encList encBits) (s.1, s.2.1)) s.2.2.2.1
  have hinterp := isQueryBounded_ringForkOracleStep F s.1 s.2.1 (w n) isAOS s.2.2.1 hraw
    ringForkInitState
  exact (hinterp.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)

private lemma runWithAnswers_ringForkProgram_eq {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w : ℕ → ℕ) (isAOS : Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (n : ℕ) (s : F.Desc × List (List Bool) × List RingSimRaw × List Bool × (ℕ × ℕ))
    (defaultAns : BitString (w n)) (answers : List (BitString (w n))) :
    let inputWord := encProd F.encDesc (encList encBits) (s.1, s.2.1)
    let raw := ROMSignature.savedWordReplay machine
      (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
      c e keyC keyD (n, inputWord, s.2.2.2.1)
    let rw := OracleComp.runWithAnswers defaultAns
      ((OracleComp.interpret (ringForkOracleStep F s.1 s.2.1 (w n) isAOS s.2.2.1) raw).run
        ringForkInitState) answers
    OracleComp.runWithAnswers defaultAns
        (ringForkProgram F machine c e keyC keyD w isAOS idxFn n s) answers =
      ((idxFn (s.1, s.2.1, w n, s.2.2.2.2, rw.1), rw.1), rw.2) := by
  intro inputWord raw rw
  simp only [ringForkProgram, rw, raw, inputWord, OracleComp.runWithAnswers_bind,
    OracleComp.runWithAnswers_pure, List.append_nil]

private lemma ringEufCma_replay_eq {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (signAlg : ℕ → F.Desc → ℕ → List (List Bool) → ℕ → List Bool → List Bool →
      WordOracleComp Unit (List Bool))
    (verifyAlg : F.Desc → ℕ → List (List Bool) → List Bool → List Bool →
      WordOracleComp Unit Bool)
    {forger : ℕ → List Bool → WordOracleComp Bool (List Bool × List Bool)}
    (hreplay : ∀ n pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
        ProbOracleComp.runWith oracle (encProd encBits encBits <$> forger n pk) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
            ProbOracleComp.runWith oracle
              (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
                (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
                (encProd encUnary encBits (n, pk))) s)
    (n : ℕ) (d : F.Desc) (w : ℕ) (ringW skWords : List (List Bool))
    (hlen : (encProd F.encDesc (encList encBits) (d, ringW)).length ≤ keyC * (n + 1) ^ keyD) :
    (let inputWord := encProd F.encDesc (encList encBits) (d, ringW)
     (ProbOracleComp.runWith (ringEufCmaStep F signAlg n d w ringW skWords)
        (forger n inputWord) ([], [])).bind fun ((msg, sigWord), cache', signedMsgs) =>
      (wordCacheRunWith w (verifyAlg d w ringW msg sigWord) cache').bind fun (ok, _) =>
        PMF.pure (ok && !signedMsgs.contains msg)) =
      ((BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
        let inputWord := encProd F.encDesc (encList encBits) (d, ringW)
        let replay := ROMSignature.savedWordReplay machine
          (fun op word => ProbOracleComp.query (op, word))
          c e keyC keyD (n, inputWord, coins)
        (ProbOracleComp.runWith (ringEufCmaStep F signAlg n d w ringW skWords)
            replay ([], [])).bind fun ((msg, sigWord), cache', signedMsgs) =>
          (wordCacheRunWith w (verifyAlg d w ringW msg sigWord) cache').bind fun (ok, _) =>
            PMF.pure (ok && !signedMsgs.contains msg)) := by
  let inputWord := encProd F.encDesc (encList encBits) (d, ringW)
  dsimp only
  have hdec : (ProbOracleComp.runWith (ringEufCmaStep F signAlg n d w ringW skWords)
      (forger n inputWord) ([], [])) =
      (ProbOracleComp.runWith (ringEufCmaStep F signAlg n d w ringW skWords)
        (encProd encBits encBits <$> forger n inputWord) ([], [])).map
        (Prod.map (Decoder.bits.pair Decoder.bits).decode id) := by
    rw [ProbOracleComp.runWith_map, PMF.map_comp]
    have hid : Prod.map (Decoder.bits.pair Decoder.bits).decode
        (id : List (List Bool × BitString w) × List (List Bool) → _) ∘
        Prod.map (encProd encBits encBits) id = id :=
      funext fun ⟨p, st⟩ => Prod.ext ((Decoder.bits.pair Decoder.bits).decode_enc p) rfl
    rw [hid, PMF.map_id]
  rw [hdec, hreplay n inputWord hlen, PMF.map_bind, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun coins => ?_)
  rw [← ProbOracleComp.runWith_map]
  simp only [ROMSignature.savedWordReplay, inputWord, hlen, ↓reduceIte]

private lemma ringFork_banks_equiv_online_finish_inner {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w : ℕ → ℕ) (isAOS : Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (n : ℕ) (d : F.Desc) (ringW : List (List Bool)) (items : List RingSimRaw) (coins : List Bool)
    (finish : List (List Bool × List Bool) × List (List Bool) → List Bool → List Bool → PMF Bool)
    (hfin : ∀ (ans : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n)),
      let Q := savedCoinBudget c e keyC keyD n
      let defaultAns : BitString (w n) := fun _ => false
      let raw := ROMSignature.savedWordReplay machine
        (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
        c e keyC keyD (n, encProd F.encDesc (encList encBits) (d, ringW), coins)
      let rw := OracleComp.runWithAnswers defaultAns
        ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) isAOS items) raw).run
          ringForkInitState)
        (List.ofFn ans)
      finish (rw.1.2.table, rw.1.2.log) rw.1.1.1 rw.1.1.2 true ≤
        (ringForkAuxFactor isAOS ringW.length Q : ENNReal) *
          ((ProbComp.eval (ringForkAuxSample ringW.length Q isAOS)).bind fun aux =>
            PMF.pure (OracleComp.validIndex Q rw.2.length
              (idxFn (d, ringW, w n, aux, rw.1))).isSome) true +
          (2 ^ w n : ENNReal)⁻¹) :
    let Q := savedCoinBudget c e keyC keyD n
    let raw := ROMSignature.savedWordReplay machine
      (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
      c e keyC keyD (n, encProd F.encDesc (encList encBits) (d, ringW), coins)
    (((OracleComp.interpret OracleComp.countingUniform
        ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) isAOS items) raw).run
          ringForkInitState)).run 0).bind fun x =>
        finish (x.1.2.table, x.1.2.log) x.1.1.1 x.1.1.2) true ≤
      (ringForkAuxFactor isAOS ringW.length Q : ENNReal) *
        ((ProbComp.eval (ringForkAuxSample ringW.length Q isAOS)).bind fun aux =>
          ((OracleComp.interpret OracleComp.countingUniform
            (ringForkProgram F machine c e keyC keyD w isAOS idxFn n
              (d, ringW, items, coins, aux))).run 0).bind fun run =>
            PMF.pure (OracleComp.validIndex Q run.2 (OracleComp.forkNamedPosition run)).isSome)
              true +
        (2 ^ w n : ENNReal)⁻¹ := by
  intro Q raw
  let defaultAns : BitString (w n) := fun _ => false
  have hprog : ∀ aux,
      ((OracleComp.interpret OracleComp.countingUniform
          (ringForkProgram F machine c e keyC keyD w isAOS idxFn n
            (d, ringW, items, coins, aux))).run 0) =
        (PMF.uniformOfFintype (Fin Q → BitString (w n))).map fun ans =>
          let r := OracleComp.runWithAnswers defaultAns
            (ringForkProgram F machine c e keyC keyD w isAOS idxFn n
              (d, ringW, items, coins, aux)) (List.ofFn ans)
          (r.1, 0 + r.2.length) := fun aux =>
    OracleComp.run_interpret_countingUniform_eq defaultAns
      (ringForkProgram F machine c e keyC keyD w isAOS idxFn n (d, ringW, items, coins, aux))
      (isQueryBounded_ringForkProgram F machine c e keyC keyD w isAOS idxFn n
        (d, ringW, items, coins, aux)) 0
  have hraw := OracleComp.run_interpret_countingUniform_eq defaultAns
    ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) isAOS items) raw).run
      ringForkInitState)
    (isQueryBounded_ringForkOracleStep F d ringW (w n) isAOS items
      (ROMSignature.isQueryBounded_savedWordReplay machine _
        (fun op word => OracleComp.IsCostBounded.query (op, word)) c e keyC keyD n _ _)
      ringForkInitState) 0
  have hcomm :
      ((ProbComp.eval (ringForkAuxSample ringW.length Q isAOS)).bind fun aux =>
        ((OracleComp.interpret OracleComp.countingUniform
          (ringForkProgram F machine c e keyC keyD w isAOS idxFn n
            (d, ringW, items, coins, aux))).run 0).bind fun run =>
          PMF.pure (OracleComp.validIndex Q run.2 (OracleComp.forkNamedPosition run)).isSome) =
      (PMF.uniformOfFintype (Fin Q → BitString (w n))).bind fun ans =>
        (ProbComp.eval (ringForkAuxSample ringW.length Q isAOS)).bind fun aux =>
          let rw := OracleComp.runWithAnswers defaultAns
            ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) isAOS items) raw).run
              ringForkInitState) (List.ofFn ans)
          PMF.pure (OracleComp.validIndex Q rw.2.length
            (idxFn (d, ringW, w n, aux, rw.1))).isSome := by
    simp only [hprog, PMF.bind_map, zero_add, runWithAnswers_ringForkProgram_eq,
      OracleComp.forkNamedPosition, OracleComp.runWithAnswersOutput]
    exact PMF.bind_comm _ _ _
  rw [hraw, hcomm, PMF.bind_map, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  have htsum : (2 ^ w n : ENNReal)⁻¹ = ∑' ans : Fin Q → BitString (w n),
      (PMF.uniformOfFintype (Fin Q → BitString (w n))) ans * (2 ^ w n : ENNReal)⁻¹ := by
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [htsum, ← tsum_add]
  refine tsum_le_tsum fun ans => ?_
  rw [← mul_assoc, mul_comm (ringForkAuxFactor isAOS ringW.length Q : ENNReal), mul_assoc,
    ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (by dsimp only [Q, raw, defaultAns]; exact hfin ans) bot_le

private lemma ringFork_banks_equiv_online_finish {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w : ℕ → ℕ) (isAOS : Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (n : ℕ) (d : F.Desc) (ringW : List (List Bool))
    (finish : List (List Bool × List Bool) × List (List Bool) → List Bool → List Bool → PMF Bool)
    (hfin : ∀ (items : List RingSimRaw) (coins : List Bool)
        (ans : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n)),
      let Q := savedCoinBudget c e keyC keyD n
      let defaultAns : BitString (w n) := fun _ => false
      let raw := ROMSignature.savedWordReplay machine
        (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
        c e keyC keyD (n, encProd F.encDesc (encList encBits) (d, ringW), coins)
      let rw := OracleComp.runWithAnswers defaultAns
        ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) isAOS items) raw).run
          ringForkInitState)
        (List.ofFn ans)
      finish (rw.1.2.table, rw.1.2.log) rw.1.1.1 rw.1.1.2 true ≤
        (ringForkAuxFactor isAOS ringW.length Q : ENNReal) *
          ((ProbComp.eval (ringForkAuxSample ringW.length Q isAOS)).bind fun aux =>
            PMF.pure (OracleComp.validIndex Q rw.2.length
              (idxFn (d, ringW, w n, aux, rw.1))).isSome) true +
          (2 ^ w n : ENNReal)⁻¹) (coins : List Bool) :
    let Q := savedCoinBudget c e keyC keyD n
    let raw := ROMSignature.savedWordReplay machine
      (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
      c e keyC keyD (n, encProd F.encDesc (encList encBits) (d, ringW), coins)
    ((ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d ringW.length (w n)))).bind
        fun _items =>
      ((OracleComp.interpret (ringForkStepSampleExp F isAOS d n (w n) ringW) raw).run
        ([], [])).bind fun ((msg, sigWord), st') => finish st' msg sigWord) true ≤
      (ringForkAuxFactor isAOS ringW.length Q : ENNReal) *
        ((ProbComp.eval (ringForkAuxSample ringW.length Q isAOS)).bind fun aux =>
          (ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d ringW.length (w n)))).bind
            fun items =>
            ((OracleComp.interpret OracleComp.countingUniform
              (ringForkProgram F machine c e keyC keyD w isAOS idxFn n
                (d, ringW, items, coins, aux))).run 0).bind fun run =>
              PMF.pure (OracleComp.validIndex Q run.2 (OracleComp.forkNamedPosition run)).isSome)
          true + (2 ^ w n : ENNReal)⁻¹ := by
  intro Q raw
  have heq : ∀ _items : List RingSimRaw,
      ((OracleComp.interpret (ringForkStepSampleExp F isAOS d n (w n) ringW) raw).run
        ([], [])) =
      ((ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d ringW.length (w n)))).bind
        fun tail =>
        ((OracleComp.interpret OracleComp.countingUniform
          ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) isAOS ([] ++ tail)) raw).run
            ringForkInitState)).run 0).map (fun ((r, sf), _) => (r, (sf.table, sf.log)))) := by
    intro _
    dsimp only [Q, raw]
    simpa only [ringForkInitState, Nat.sub_zero, PMF.map_bind] using
      (ringFork_banks_equiv_online F isAOS d n (w n) (savedCoinBudget c e keyC keyD n) ringW
        (ROMSignature.isQueryBounded_savedWordReplay machine _
          (fun op word => OracleComp.IsCostBounded.query (op, word)) c e keyC keyD n
          (encProd F.encDesc (encList encBits) (d, ringW)) coins)
        [] ringForkInitState rfl (by simp [ringForkInitState]) 0).symm
  simp only [heq ([]), List.nil_append, PMF.bind_const, PMF.bind_map, PMF.bind_bind]
  rw [PMF.bind_comm]
  have htsum : (2 ^ w n : ENNReal)⁻¹ = ∑' items : List RingSimRaw,
      (ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d ringW.length (w n)))) items *
        (2 ^ w n : ENNReal)⁻¹ := by
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left, htsum, ← tsum_add]
  refine tsum_le_tsum fun items => ?_
  have hinner := ringFork_banks_equiv_online_finish_inner F machine c e keyC keyD w isAOS idxFn
    n d ringW items coins finish (hfin items coins)
  calc (ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d ringW.length (w n)))) items *
        (((OracleComp.interpret OracleComp.countingUniform
          ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) isAOS items) raw).run
            ringForkInitState)).run 0).bind fun x =>
          finish (x.1.2.table, x.1.2.log) x.1.1.1 x.1.1.2) true
      ≤ (ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d ringW.length (w n)))) items *
          ((ringForkAuxFactor isAOS ringW.length Q : ENNReal) *
            ((ProbComp.eval (ringForkAuxSample ringW.length Q isAOS)).bind fun aux =>
              ((OracleComp.interpret OracleComp.countingUniform
                (ringForkProgram F machine c e keyC keyD w isAOS idxFn n
                  (d, ringW, items, coins, aux))).run 0).bind fun run =>
                PMF.pure (OracleComp.validIndex Q run.2
                  (OracleComp.forkNamedPosition run)).isSome) true + (2 ^ w n : ENNReal)⁻¹) :=
        mul_le_mul_of_nonneg_left hinner bot_le
    _ = (ringForkAuxFactor isAOS ringW.length Q : ENNReal) *
          ((ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d ringW.length (w n))))
              items *
            ((ProbComp.eval (ringForkAuxSample ringW.length Q isAOS)).bind fun aux =>
              ((OracleComp.interpret OracleComp.countingUniform
                (ringForkProgram F machine c e keyC keyD w isAOS idxFn n
                  (d, ringW, items, coins, aux))).run 0).bind fun run =>
                PMF.pure (OracleComp.validIndex Q run.2
                  (OracleComp.forkNamedPosition run)).isSome) true) +
        (ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d ringW.length (w n)))) items *
          (2 ^ w n : ENNReal)⁻¹ := by rw [mul_add, mul_left_comm]

private lemma ringForkKeySetup_embedDL_closeTo (n m : ℕ) (d : F.Desc) (y : F.Carrier d)
    (jStar : Fin m) :
    CloseTo
      ((ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).map
        (embedDLWord F d m (F.encode d y) jStar.val))
      ((PMF.uniformOfFintype (Fin m → ZMod (F.order d))).map
        fun skRest => embedDL F y jStar skRest)
      ((m : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hmod : ∀ skWords : List ℕ,
      embedDLWord F d m (F.encode d y) jStar.val (skWords.map (· % F.order d)) =
        embedDLWord F d m (F.encode d y) jStar.val skWords := by
    intro skWords
    refine List.ext_getElem (by simp [embedDLWord]) fun i hi _ => ?_
    have hm : i < m := by simpa [embedDLWord] using hi
    simp only [embedDLWord, List.getElem_map, List.getElem_range]
    split_ifs
    · rfl
    · by_cases hil : i < skWords.length
      · have h1 : (skWords.map (· % F.order d)).getD i 0 = skWords[i] % F.order d := by
          simp [List.getD_eq_getElem?_getD, hil]
        have h2 : skWords.getD i 0 = skWords[i] := by simp [List.getD_eq_getElem?_getD, hil]
        rw [h1, h2, F.smul_encode, F.smul_encode, ZMod.natCast_mod]
      · have hil' : (skWords.map (· % F.order d)).length ≤ i := by simpa using hil
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hil),
          List.getElem?_eq_none hil']
  have hclose := (closeTo_replicate_sampleExp_mod_uniform F n d m).map
    (embedDLWord F d m (F.encode d y) jStar.val)
  simp only [PMF.map_comp, Function.comp_def, hmod, ProbComp.eval_replicate_iid,
    PMF.iid_eq_pi, PMF.pi_uniformOfFintype, ProbComp.eval_uniform] at hclose
  rw [ProbComp.eval_replicate_iid, PMF.map_comp, Function.comp_def]
  suffices heq :
      (PMF.map (fun x : Fin m → ZMod (F.order d) =>
        embedDLWord F d m (F.encode d y) jStar.val (List.map ZMod.val (List.ofFn x)))
        (PMF.uniformOfFintype (Fin m → ZMod (F.order d)))) =
      (PMF.map (fun skRest => embedDL F y jStar skRest)
        (PMF.uniformOfFintype (Fin m → ZMod (F.order d)))) by
    rw [← heq]
    exact hclose
  refine congrArg (fun f => PMF.map f _) (funext fun skRest => ?_)
  simp only [List.map_ofFn, Function.comp_def]
  exact embedDLWord_eq_embedDL F d y jStar skRest

private noncomputable def ringForkFromKey {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w ringSize : ℕ → ℕ) (isAOS : Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (extractFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) ×
      ((List Bool × List Bool) × RingForkState) → List Bool)
    (n : ℕ) (d : F.Desc) (ringW : List (List Bool)) : ProbComp (List Bool) := do
  let aux ← ringForkAuxSample (ringSize n) (savedCoinBudget c e keyC keyD n) isAOS
  let caller1 ← ringForkBanksSample F c e keyC keyD w ringSize isAOS n d ringW
  let out1 ← ringForkRun F machine c e keyC keyD (d, caller1)
  let j1 := (idxFn (d, ringW, w n, aux, out1)).getD 0
  let ans2 ← OracleComp.replicate (savedCoinBudget c e keyC keyD n) (BitString.sampleList (w n))
  let banks2 : RingForkBanks :=
    { caller1.banks with answers := caller1.banks.answers.take j1 ++ ans2.drop j1 }
  let out2 ← ringForkRun F machine c e keyC keyD (d, { caller1 with banks := banks2 })
  return extractFn (d, ringW, w n, aux, out1, out2)

private lemma eval_ringForkAdversary_eq_keySetup {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w ringSize : ℕ → ℕ) (isAOS : Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (extractFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) ×
      ((List Bool × List Bool) × RingForkState) → List Bool)
    (n : ℕ) (d : F.Desc) (yWord : List Bool) :
    ProbComp.eval (ringForkAdversary F machine c e keyC keyD w ringSize isAOS idxFn extractFn
        n (d, yWord)) =
      (ProbComp.eval (ringForkKeySetup F n (ringSize n) d yWord)).bind fun ringW =>
        ProbComp.eval (ringForkFromKey F machine c e keyC keyD w ringSize isAOS idxFn extractFn
          n d ringW) := by
  simp only [ringForkAdversary, ringForkPass1, ringForkFromKey, ringForkBanksSample,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, bind_assoc]

private lemma eval_ringForkFromKey_eq {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w ringSize : ℕ → ℕ) (isAOS : Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (extractFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) ×
      ((List Bool × List Bool) × RingForkState) → List Bool)
    (n : ℕ) (d : F.Desc) (ringW : List (List Bool)) :
    let Q := savedCoinBudget c e keyC keyD n
    ProbComp.eval (ringForkFromKey F machine c e keyC keyD w ringSize isAOS idxFn extractFn
        n d ringW) =
      (ProbComp.eval (ringForkAuxSample (ringSize n) Q isAOS)).bind fun aux =>
        (ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d (ringSize n) (w n)))).bind
          fun items =>
          (BitString.uniformList Q).bind fun coins =>
            (PMF.uniformOfFintype (Fin Q → BitString (w n))).bind fun h1 =>
              (PMF.uniformOfFintype (Fin Q → BitString (w n))).bind fun h2 =>
                let ans1 := List.ofFn fun i : Fin Q => List.ofFn (h1 i)
                let ans2 := List.ofFn fun i : Fin Q => List.ofFn (h2 i)
                let inputWord := encProd F.encDesc (encList encBits) (d, ringW)
                let caller1 : RingForkCallerData :=
                  ⟨n, inputWord, ⟨ringW, w n, isAOS, items, ans1⟩, coins⟩
                (ProbComp.eval (ringForkRun F machine c e keyC keyD (d, caller1))).bind fun out1 =>
                  let j1 := (idxFn (d, ringW, w n, aux, out1)).getD 0
                  let banks2 : RingForkBanks :=
                    { caller1.banks with answers := ans1.take j1 ++ ans2.drop j1 }
                  (ProbComp.eval (ringForkRun F machine c e keyC keyD
                      (d, { caller1 with banks := banks2 }))).map fun out2 =>
                    extractFn (d, ringW, w n, aux, out1, out2) := by
  simp only [ringForkFromKey, ringForkBanksSample, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList, ProbComp.eval_replicate_sampleList, PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun aux =>
    congrArg (PMF.bind _) (funext fun items => congrArg (PMF.bind _) (funext fun coins => ?_)))
  simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, List.map_ofFn]
  refine congrArg (PMF.bind _) (funext fun h1 => ?_)
  rw [PMF.bind_comm]

private lemma ringFork_idealDL_step1 {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w ringSize : ℕ → ℕ) (isAOS : Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (extractFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) ×
      ((List Bool × List Bool) × RingForkState) → List Bool)
    (setup : ℕ → ProbComp F.Desc) (n : ℕ) (hm : NeZero (ringSize n)) :
    let m := ringSize n
    ((ProbComp.eval (setup n)).bind fun d =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (PMF.uniformOfFintype (Fin m)).bind fun jStar =>
          (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun skRest =>
            (ProbComp.eval (ringForkFromKey F machine c e keyC keyD w ringSize isAOS idxFn
              extractFn n d (embedDL F (α • F.generator d) jStar skRest))).map fun guess =>
              decide ((ofBits guess : ZMod (F.order d)) = α)) true ≤
      ((ProbComp.eval (setup n)).bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (PMF.uniformOfFintype (Fin m)).bind fun jStar =>
            (ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).bind fun skWords =>
              (ProbComp.eval (ringForkFromKey F machine c e keyC keyD w ringSize isAOS idxFn
                extractFn n d (embedDLWord F d m (F.encode d (α • F.generator d)) jStar.val
                  skWords))).map fun guess =>
                decide ((ofBits guess : ZMod (F.order d)) = α)) true +
        (m : ENNReal) * (1 / 2 ^ n : ℝ≥0) := by
  intro m
  have hct : CloseTo
      ((ProbComp.eval (setup n)).bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (PMF.uniformOfFintype (Fin m)).bind fun jStar =>
            (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun skRest =>
              (ProbComp.eval (ringForkFromKey F machine c e keyC keyD w ringSize isAOS idxFn
                extractFn n d (embedDL F (α • F.generator d) jStar skRest))).map fun guess =>
                decide ((ofBits guess : ZMod (F.order d)) = α))
      ((ProbComp.eval (setup n)).bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (PMF.uniformOfFintype (Fin m)).bind fun jStar =>
            (ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).bind fun skWords =>
              (ProbComp.eval (ringForkFromKey F machine c e keyC keyD w ringSize isAOS idxFn
                extractFn n d (embedDLWord F d m (F.encode d (α • F.generator d)) jStar.val
                  skWords))).map fun guess =>
                decide ((ofBits guess : ZMod (F.order d)) = α))
      ((m : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) := by
    refine CloseTo.bind_right _ fun d _ => CloseTo.bind_right _ fun α _ =>
      CloseTo.bind_right _ fun jStar _ => ?_
    have hkm := (ringForkKeySetup_embedDL_closeTo F n m d (α • F.generator d) jStar).symm.bind_left
      fun ringW => (ProbComp.eval (ringForkFromKey F machine c e keyC keyD w ringSize isAOS
        idxFn extractFn n d ringW)).map fun guess =>
          decide ((ofBits guess : ZMod (F.order d)) = α)
    simpa only [PMF.bind_map, Function.comp_def] using hkm
  simpa only [PMF.toOuterMeasure_apply_singleton, ENNReal.coe_mul, ENNReal.coe_natCast] using
    hct {true}

private lemma ringFork_idealDL_step2 {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w ringSize : ℕ → ℕ) (isAOS : Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (extractFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) ×
      ((List Bool × List Bool) × RingForkState) → List Bool)
    (setup : ℕ → ProbComp F.Desc) (n : ℕ) (hm : NeZero (ringSize n)) :
    let m := ringSize n
    ((ProbComp.eval (setup n)).bind fun d =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (PMF.uniformOfFintype (Fin m)).bind fun jStar =>
          (ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).bind fun skWords =>
            (ProbComp.eval (ringForkFromKey F machine c e keyC keyD w ringSize isAOS idxFn
              extractFn n d (embedDLWord F d m (F.encode d (α • F.generator d)) jStar.val
                skWords))).map fun guess =>
              decide ((ofBits guess : ZMod (F.order d)) = α)) true ≤
      (2 : ENNReal) * Game.succProbability (F.discreteLogGame (fun n => ProbComp.eval (setup n))
        (ringForkAdversary F machine c e keyC keyD w ringSize isAOS idxFn extractFn) n) := by
  intro m
  let adv := ringForkAdversary F machine c e keyC keyD w ringSize isAOS idxFn extractFn
  have hdl : (F.discreteLogGame (fun n => ProbComp.eval (setup n)) adv n) true =
      ((ProbComp.eval (setup n)).bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (ProbComp.eval (ProbComp.sampleUniformInterval m (n + 1))).bind fun opt =>
            (ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).bind fun skWords =>
              (ProbComp.eval (ringForkFromKey F machine c e keyC keyD w ringSize isAOS idxFn
                extractFn n d (embedDLWord F d m (F.encode d (α • F.generator d))
                  (opt.getD 0) skWords))).map fun guess =>
                decide ((ofBits guess : ZMod (F.order d)) = α)) true := by
    simp only [PrimeOrderGroupFamily.discreteLogGame, adv, eval_ringForkAdversary_eq_keySetup,
      ringForkKeySetup, ProbComp.eval_bind, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
    rfl
  have hhalf : (1 / 2 : ENNReal) ≤ ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ (n + 1)) := by
    have hp : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos n)
    have hp' : (1 / 2 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ (n + 1) := by linarith
    simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp'
  have hmul : (1 / 2 : ENNReal) *
      ((ProbComp.eval (setup n)).bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (PMF.uniformOfFintype (Fin m)).bind fun jStar =>
            (ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).bind fun skWords =>
              (ProbComp.eval (ringForkFromKey F machine c e keyC keyD w ringSize isAOS idxFn
                extractFn n d (embedDLWord F d m (F.encode d (α • F.generator d)) jStar.val
                  skWords))).map fun guess =>
                decide ((ofBits guess : ZMod (F.order d)) = α)) true ≤
      (F.discreteLogGame (fun n => ProbComp.eval (setup n)) adv n) true := by
    rw [hdl, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun d => ?_
    rw [← mul_assoc, mul_comm (1 / 2 : ENNReal), mul_assoc, PMF.bind_apply, PMF.bind_apply,
      ← ENNReal.tsum_mul_left]
    refine mul_le_mul_of_nonneg_left (tsum_le_tsum fun α => ?_) bot_le
    rw [← mul_assoc, mul_comm (1 / 2 : ENNReal), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (le_trans (mul_le_mul_of_nonneg_right hhalf bot_le)
        (le_bind_sampleUniformInterval (fun idx =>
          (ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).bind fun skWords =>
            (ProbComp.eval (ringForkFromKey F machine c e keyC keyD w ringSize isAOS idxFn
              extractFn n d (embedDLWord F d m (F.encode d (α • F.generator d)) idx
                skWords))).map fun guess => decide ((ofBits guess : ZMod (F.order d)) = α))))
      bot_le
  calc _ = (2 : ENNReal) * ((1 / 2 : ENNReal) * _) := by
        rw [← mul_assoc, one_div, ENNReal.mul_inv_cancel (by positivity) (by simp), one_mul]
    _ ≤ (2 : ENNReal) * (F.discreteLogGame (fun n => ProbComp.eval (setup n)) adv n) true :=
        mul_le_mul_of_nonneg_left hmul bot_le
    _ = (2 : ENNReal) * Game.succProbability (F.discreteLogGame (fun n => ProbComp.eval (setup n))
          (ringForkAdversary F machine c e keyC keyD w ringSize isAOS idxFn extractFn) n) := by
        rw [Game.coe_succProbability_ennreal]

private lemma ringFork_idealDL_le_dl {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w ringSize : ℕ → ℕ) (isAOS : Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (extractFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) ×
      ((List Bool × List Bool) × RingForkState) → List Bool)
    (setup : ℕ → ProbComp F.Desc) (n : ℕ) (hm : NeZero (ringSize n)) :
    let m := ringSize n
    ((ProbComp.eval (setup n)).bind fun d =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (PMF.uniformOfFintype (Fin m)).bind fun jStar =>
          (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun skRest =>
            let ringW := embedDL F (α • F.generator d) jStar skRest
            (ProbComp.eval (ringForkFromKey F machine c e keyC keyD w ringSize isAOS idxFn
              extractFn n d ringW)).map fun guess =>
              decide ((ofBits guess : ZMod (F.order d)) = α)) true ≤
      (2 : ENNReal) * Game.succProbability (F.discreteLogGame (fun n => ProbComp.eval (setup n))
        (ringForkAdversary F machine c e keyC keyD w ringSize isAOS idxFn extractFn) n) +
        (m : ENNReal) * (1 / 2 ^ n : ℝ≥0) :=
  (ringFork_idealDL_step1 F machine c e keyC keyD w ringSize isAOS idxFn extractFn setup n
    hm).trans
    (add_le_add (ringFork_idealDL_step2 F machine c e keyC keyD w ringSize isAOS idxFn
      extractFn setup n hm) le_rfl)

private lemma ringFork_runWithAnswers_eval {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w : ℕ → ℕ) (isAOS : Bool) (n : ℕ) (d : F.Desc) (ringW : List (List Bool))
    (items : List RingSimRaw) (coins : List Bool)
    (ans : List (BitString (w n)))
    (out : (List Bool × List Bool) × RingForkState)
    (hout : (OracleComp.runWithAnswers (fun _ : Fin (w n) => false)
      ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) isAOS items)
        (ROMSignature.savedWordReplay machine
          (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
          c e keyC keyD (n, encProd F.encDesc (encList encBits) (d, ringW), coins))).run
        ringForkInitState) ans).1 = out)
    (hlen : ans.length = savedCoinBudget c e keyC keyD n) :
    ProbComp.eval (ringForkRun F machine c e keyC keyD
      (d, ⟨n, encProd F.encDesc (encList encBits) (d, ringW),
        ⟨ringW, w n, isAOS, items, ans.map List.ofFn⟩, coins⟩)) = PMF.pure out := by
  let defaultAns : BitString (w n) := fun _ => false
  let raw := ROMSignature.savedWordReplay machine
    (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
    c e keyC keyD (n, encProd F.encDesc (encList encBits) (d, ringW), coins)
  have hraw : raw.IsQueryBounded (savedCoinBudget c e keyC keyD n) :=
    ROMSignature.isQueryBounded_savedWordReplay machine _
      (fun op word => OracleComp.IsCostBounded.query (op, word)) c e keyC keyD n _ _
  have hp := (runWithAnswers_ringForkStepPure_eq F d ringW (w n) isAOS items ans defaultAns
    hraw ringForkInitState (by simp [ringForkInitState, hlen])).1
  have hcnt0 : ringForkInitState.count = 0 := rfl
  rw [hcnt0, List.drop_zero] at hp
  simp only [ringForkRun, ROMSignature.interpret_sumHandler_savedWordReplay]
  rw [hp]
  exact congrArg PMF.pure hout

private lemma ringFork_onTapes_fromKey_eval {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w _ringSize : ℕ → ℕ) (isAOS : Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (_extractFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) ×
      ((List Bool × List Bool) × RingForkState) → List Bool)
    (n : ℕ) (d : F.Desc) (ringW : List (List Bool)) (items : List RingSimRaw) (coins : List Bool)
    (aux : ℕ × ℕ)
    (h1 h2 : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n))
    (j : Fin (savedCoinBudget c e keyC keyD n))
    (rw1 rw2 : (Option ℕ × ((List Bool × List Bool) × RingForkState)) × List (List Bool))
    (hon : Forking.onTapes
      (OracleComp.forkingAlgorithm (fun _ => false) (savedCoinBudget c e keyC keyD n)
        (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))
      (d, ringW, items, coins, aux) h1 h2 = some (j, rw1, rw2)) :
    let Q := savedCoinBudget c e keyC keyD n
    let inputWord := encProd F.encDesc (encList encBits) (d, ringW)
    let ans1 := List.ofFn fun i : Fin Q => List.ofFn (h1 i)
    let ans2 := List.ofFn fun i : Fin Q => List.ofFn (h2 i)
    let caller1 : RingForkCallerData := ⟨n, inputWord, ⟨ringW, w n, isAOS, items, ans1⟩, coins⟩
    let j1 := (idxFn (d, ringW, w n, aux, rw1.1.2)).getD 0
    let banks2 : RingForkBanks := { caller1.banks with answers := ans1.take j1 ++ ans2.drop j1 }
    ProbComp.eval (ringForkRun F machine c e keyC keyD (d, caller1)) = PMF.pure rw1.1.2 ∧
      j1 = j.val ∧
      ProbComp.eval (ringForkRun F machine c e keyC keyD (d, { caller1 with banks := banks2 })) =
        PMF.pure rw2.1.2 := by
  intro Q inputWord ans1 ans2 caller1 j1 banks2
  dsimp only [Forking.onTapes, OracleComp.forkingAlgorithm] at hon
  split at hon
  · contradiction
  · next j0 heq1 =>
    simp only [OracleComp.forkNamedPosition, OracleComp.runWithAnswersOutput,
      runWithAnswers_ringForkProgram_eq] at heq1
    split_ifs at hon with hc
    · simp only [Option.some.injEq, Prod.mk.injEq] at hon
      rcases hon with ⟨hj0Eq, hr1, hr2⟩; subst j0
      obtain ⟨hj1, _⟩ := OracleComp.validIndex_eq_some heq1
      have hr1' : (OracleComp.runWithAnswers (fun _ : Fin (w n) => false) ((OracleComp.interpret
          (ringForkOracleStep F d ringW (w n) isAOS items) (ROMSignature.savedWordReplay machine
            (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
            c e keyC keyD (n, inputWord, coins))).run ringForkInitState)
          (List.ofFn h1)).1 = rw1.1.2 := by
        simpa only [runWithAnswers_ringForkProgram_eq] using congrArg (fun x => x.1.2) hr1
      have hr2' : (OracleComp.runWithAnswers (fun _ : Fin (w n) => false) ((OracleComp.interpret
          (ringForkOracleStep F d ringW (w n) isAOS items) (ROMSignature.savedWordReplay machine
            (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
            c e keyC keyD (n, inputWord, coins))).run ringForkInitState)
          (List.ofFn (Forking.splice j h1 h2))).1 = rw2.1.2 := by
        simpa only [runWithAnswers_ringForkProgram_eq] using congrArg (fun x => x.1.2) hr2
      have hj1Eq : j1 = j.val := by
        dsimp only [j1]; rw [← hr1']; dsimp only [inputWord]; rw [hj1]; rfl
      have hsp : ans1.take j1 ++ ans2.drop j1 =
          (List.ofFn (Forking.splice j h1 h2)).map List.ofFn := by
        rw [hj1Eq, Forking.ofFn_splice, List.map_append, List.map_take, List.map_drop]
        simp [ans1, ans2, List.map_ofFn, Function.comp_def]; rfl
      refine ⟨?_, hj1Eq, ?_⟩
      · have hmap : ans1 = (List.ofFn h1).map List.ofFn := by
          dsimp only [ans1]; rw [List.map_ofFn]; rfl
        dsimp only [caller1]; rw [hmap]
        exact ringFork_runWithAnswers_eval F machine c e keyC keyD w isAOS n d ringW items coins
          (List.ofFn h1) rw1.1.2 hr1' (by simp)
      · rw [show banks2 = { caller1.banks with
            answers := (List.ofFn (Forking.splice j h1 h2)).map List.ofFn }
            from by simp [banks2, hsp]]
        exact ringFork_runWithAnswers_eval F machine c e keyC keyD w isAOS n d ringW items coins
          (List.ofFn (Forking.splice j h1 h2)) rw2.1.2 hr2' (by simp)

private lemma ringFork_fork_coord_le {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w ringSize : ℕ → ℕ) (isAOS : Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (coordFn : List (List Bool) → (m : ℕ) → (ℕ × ℕ) →
      ((List Bool × List Bool) × RingForkState) →
      ((List Bool × List Bool) × RingForkState) → Option (Fin m))
    (n : ℕ) (d : F.Desc)
    (hcoord : ∀ (ringW : List (List Bool)) (items : List RingSimRaw) (coins : List Bool)
        (aux : ℕ × ℕ)
        (h1 h2 : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n))
        (j : Fin (savedCoinBudget c e keyC keyD n))
        (rw1 rw2 : (Option ℕ × ((List Bool × List Bool) × RingForkState)) × List (List Bool)),
        (∃ ring : Fin (ringSize n) → F.Carrier d,
          ringW = List.ofFn fun i => F.encode d (ring i)) →
        Forking.onTapes (OracleComp.forkingAlgorithm (fun _ => false)
          (savedCoinBudget c e keyC keyD n)
          (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))
          (d, ringW, items, coins, aux) h1 h2 = some (j, rw1, rw2) →
        (coordFn ringW (ringSize n) aux rw1.1.2 rw2.1.2).isSome = true) :
    let m := ringSize n
    let Q := savedCoinBudget c e keyC keyD n
    let forkD := fun ringW : List (List Bool) =>
      (ProbComp.eval (ringForkAuxSample m Q isAOS)).bind fun aux =>
        (ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d m (w n)))).bind fun items =>
          (BitString.uniformList Q).bind fun coins =>
            (Forking.fork (PMF.pure (d, ringW, items, coins, aux))
              (OracleComp.forkingAlgorithm (fun _ => false) Q
                (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))).map fun r =>
              (aux, r)
    ((ringIdealKeyGen F d m).bind fun keys =>
      (forkD keys.1).map fun p => p.2.isSome) true ≤
      ((ringIdealKeyGen F d m).bind fun keys =>
        (forkD keys.1).map fun p =>
          (p.2.bind fun q => coordFn keys.1 m p.1 q.2.1.1.2 q.2.2.1.2).isSome) true := by
  intro m Q forkD
  refine PMF.bind_apply_mono_on_support _ _ fun keys hkeys => ?_
  obtain ⟨hlen, _, hsk⟩ := mem_support_ringIdealKeyGen F hkeys
  have hring : ∃ ring : Fin m → F.Carrier d, keys.1 = List.ofFn fun i => F.encode d (ring i) :=
    ⟨fun i => (Classical.choose (hsk i)) • F.generator d,
      List.ext_getElem (by simp [hlen]) fun i hi _ => by
        have hm' : i < m := by simpa [hlen] using hi
        have he := (Classical.choose_spec (hsk ⟨i, hm'⟩)).1
        simpa [List.getElem?_eq_getElem hi] using he⟩
  simp only [forkD, Forking.fork, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.pure_bind, PMF.map_bind]
  refine PMF.bind_apply_mono_on_support _ _ fun aux _ =>
    PMF.bind_apply_mono_on_support _ _ fun items _ =>
      PMF.bind_apply_mono_on_support _ _ fun coins _ =>
        PMF.bind_apply_mono_on_support _ _ fun h1 _ =>
          PMF.bind_apply_mono_on_support _ _ fun h2 _ => ?_
  simp only [PMF.pure_map, PMF.pure_apply]
  cases hon : Forking.onTapes (OracleComp.forkingAlgorithm (fun _ => false) Q
      (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))
      (d, keys.1, items, coins, aux) h1 h2 with
  | none => simp
  | some p =>
    rcases p with ⟨j, rw1, rw2⟩
    have hc := hcoord keys.1 items coins aux h1 h2 j rw1 rw2 hring hon
    dsimp only [m]
    simp only [Option.isSome_some, Option.bind_some, hc]
    simp

private lemma ringFork_fork_coord_div_eq {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w ringSize : ℕ → ℕ) (isAOS : Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (coordFn : List (List Bool) → (m : ℕ) → (ℕ × ℕ) →
      ((List Bool × List Bool) × RingForkState) →
      ((List Bool × List Bool) × RingForkState) → Option (Fin m))
    (n : ℕ) (d : F.Desc) (hm : NeZero (ringSize n)) :
    let m := ringSize n
    let Q := savedCoinBudget c e keyC keyD n
    let forkD := fun ringW : List (List Bool) =>
      (ProbComp.eval (ringForkAuxSample m Q isAOS)).bind fun aux =>
        (ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d m (w n)))).bind fun items =>
          (BitString.uniformList Q).bind fun coins =>
            (Forking.fork (PMF.pure (d, ringW, items, coins, aux))
              (OracleComp.forkingAlgorithm (fun _ => false) Q
                (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))).map fun r =>
              (aux, r)
    (((ringIdealKeyGen F d m).bind fun keys =>
      (forkD keys.1).map fun p =>
        (p.2.bind fun q => coordFn keys.1 m p.1 q.2.1.1.2 q.2.2.1.2).isSome) true).toReal / m =
    (((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
      (PMF.uniformOfFintype (Fin m)).bind fun jStar =>
        (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun skRest =>
          let ringW := embedDL F (α • F.generator d) jStar skRest
          (forkD ringW).map fun p =>
            decide ((p.2.bind fun q => coordFn ringW m p.1 q.2.1.1.2 q.2.2.1.2) = some jStar))
      true).toReal := by
  intro m Q forkD
  have hp := prob_eq_jStar_of_indep F (d := d) (m := m) forkD
    (fun ringW p => p.2.bind fun q => coordFn ringW m p.1 q.2.1.1.2 q.2.2.1.2)
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] at hp
  simp only [PMF.map, Function.comp_def]
  rw [← hp]
  congr 1
  have hid := congrArg (PMF.bind · fun p : Fin m × List (List Bool) =>
    (forkD p.2).bind fun q =>
      PMF.pure (decide ((q.2.bind fun r => coordFn p.2 m q.1 r.2.1.1.2 r.2.2.1.2) = some p.1)))
    (eval_embedDL_eq_ideal F d m)
  simpa only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
    using congrArg (fun μ : PMF Bool => μ true) hid.symm

private lemma ringFork_fork_coord_le_fromKey {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w ringSize : ℕ → ℕ) (isAOS : Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (extractFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) ×
      ((List Bool × List Bool) × RingForkState) → List Bool)
    (coordFn : List (List Bool) → (m : ℕ) → (ℕ × ℕ) →
      ((List Bool × List Bool) × RingForkState) →
      ((List Bool × List Bool) × RingForkState) → Option (Fin m))
    (n : ℕ) (d : F.Desc) (hm : NeZero (ringSize n))
    (hExt : ∀ (α : ZMod (F.order d)) (jStar : Fin (ringSize n))
        (skRest : Fin (ringSize n) → ZMod (F.order d))
        (items : List RingSimRaw) (coins : List Bool) (aux : ℕ × ℕ)
        (h1 h2 : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n))
        (j : Fin (savedCoinBudget c e keyC keyD n))
        (rw1 rw2 : (Option ℕ × ((List Bool × List Bool) × RingForkState)) × List (List Bool)),
        let ringW := embedDL F (α • F.generator d) jStar skRest
        Forking.onTapes (OracleComp.forkingAlgorithm (fun _ => false)
          (savedCoinBudget c e keyC keyD n)
          (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))
          (d, ringW, items, coins, aux) h1 h2 = some (j, rw1, rw2) →
        coordFn ringW (ringSize n) aux rw1.1.2 rw2.1.2 = some jStar →
        extractFn (d, ringW, w n, aux, rw1.1.2, rw2.1.2) = F.encScalar d α) :
    let m := ringSize n
    let Q := savedCoinBudget c e keyC keyD n
    let forkD := fun ringW : List (List Bool) =>
      (ProbComp.eval (ringForkAuxSample m Q isAOS)).bind fun aux =>
        (ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d m (w n)))).bind fun items =>
          (BitString.uniformList Q).bind fun coins =>
            (Forking.fork (PMF.pure (d, ringW, items, coins, aux))
              (OracleComp.forkingAlgorithm (fun _ => false) Q
                (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))).map fun r =>
              (aux, r)
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
      (PMF.uniformOfFintype (Fin m)).bind fun jStar =>
        (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun skRest =>
          let ringW := embedDL F (α • F.generator d) jStar skRest
          (forkD ringW).map fun p =>
            decide ((p.2.bind fun q => coordFn ringW m p.1 q.2.1.1.2 q.2.2.1.2) = some jStar))
        true ≤
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
      (PMF.uniformOfFintype (Fin m)).bind fun jStar =>
        (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun skRest =>
          let ringW := embedDL F (α • F.generator d) jStar skRest
          (ProbComp.eval (ringForkFromKey F machine c e keyC keyD w ringSize isAOS idxFn
            extractFn n d ringW)).map fun guess =>
            decide ((ofBits guess : ZMod (F.order d)) = α)) true := by
  intro m Q forkD
  refine PMF.bind_apply_mono_on_support _ _ fun α _ =>
    PMF.bind_apply_mono_on_support _ _ fun jStar _ =>
      PMF.bind_apply_mono_on_support _ _ fun skRest _ => ?_
  change ((forkD (embedDL F (α • F.generator d) jStar skRest)).map fun p =>
      decide ((p.2.bind fun q => coordFn (embedDL F (α • F.generator d) jStar skRest) m
        p.1 q.2.1.1.2 q.2.2.1.2) = some jStar)) true ≤
    ((ProbComp.eval (ringForkFromKey F machine c e keyC keyD w ringSize isAOS idxFn
      extractFn n d (embedDL F (α • F.generator d) jStar skRest))).map fun guess =>
      decide ((ofBits guess : ZMod (F.order d)) = α)) true
  rw [eval_ringForkFromKey_eq]
  simp only [forkD, Forking.fork, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.pure_bind, PMF.map_bind]
  refine PMF.bind_apply_mono_on_support _ _ fun aux _ =>
    PMF.bind_apply_mono_on_support _ _ fun items _ =>
      PMF.bind_apply_mono_on_support _ _ fun coins _ =>
        PMF.bind_apply_mono_on_support _ _ fun h1 _ =>
          PMF.bind_apply_mono_on_support _ _ fun h2 _ => ?_
  cases hon : Forking.onTapes (OracleComp.forkingAlgorithm (fun _ => false) Q
      (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))
      (d, embedDL F (α • F.generator d) jStar skRest, items, coins, aux) h1 h2 with
  | none => simp [PMF.pure_apply]
  | some p =>
    rcases p with ⟨j, rw1, rw2⟩
    obtain ⟨hp1, hj1, hp2⟩ := ringFork_onTapes_fromKey_eval F machine c e keyC keyD w ringSize
      isAOS idxFn extractFn n d _ items coins aux h1 h2 j rw1 rw2 hon
    simp only [hp1, hj1, PMF.pure_bind, PMF.pure_map]
    by_cases hc : coordFn (embedDL F (α • F.generator d) jStar skRest) m aux rw1.1.2 rw2.1.2 =
        some jStar
    · have he := hExt α jStar skRest items coins aux h1 h2 j rw1 rw2 hon hc
      rw [hj1] at hp2
      have hrhs : (ringForkRun F machine c e keyC keyD (d, ⟨n,
          encProd F.encDesc (encList encBits) (d, embedDL F (α • F.generator d) jStar skRest),
          ⟨embedDL F (α • F.generator d) jStar skRest, w n, isAOS, items,
            List.take (j : ℕ) (List.ofFn fun i => List.ofFn (h1 i)) ++
              List.drop (j : ℕ) (List.ofFn fun i => List.ofFn (h2 i))⟩,
          coins⟩)).eval = PMF.pure rw2.1.2 := hp2
      rw [hrhs]
      simp only [Option.bind_some, hc, PMF.pure_map, PMF.pure_apply, he,
        PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply,
        ofBits_bits, ZMod.natCast_zmod_val, decide_true, le_rfl]
    · have hff : decide (coordFn (embedDL F (α • F.generator d) jStar skRest) m aux
          rw1.1.2 rw2.1.2 = some jStar) = false := decide_eq_false hc
      simp only [Option.bind_some, hff, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte]
      exact bot_le

private lemma ringFork_fork_at_desc_le {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w ringSize : ℕ → ℕ) (isAOS : Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (extractFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) ×
      ((List Bool × List Bool) × RingForkState) → List Bool)
    (coordFn : List (List Bool) → (m : ℕ) → (ℕ × ℕ) →
      ((List Bool × List Bool) × RingForkState) →
      ((List Bool × List Bool) × RingForkState) → Option (Fin m))
    (n : ℕ) (d : F.Desc) (hm : NeZero (ringSize n))
    (hcoord : ∀ (ringW : List (List Bool)) (items : List RingSimRaw) (coins : List Bool)
        (aux : ℕ × ℕ)
        (h1 h2 : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n))
        (j : Fin (savedCoinBudget c e keyC keyD n))
        (rw1 rw2 : (Option ℕ × ((List Bool × List Bool) × RingForkState)) × List (List Bool)),
        (∃ ring : Fin (ringSize n) → F.Carrier d,
          ringW = List.ofFn fun i => F.encode d (ring i)) →
        Forking.onTapes (OracleComp.forkingAlgorithm (fun _ => false)
          (savedCoinBudget c e keyC keyD n)
          (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))
          (d, ringW, items, coins, aux) h1 h2 = some (j, rw1, rw2) →
        (coordFn ringW (ringSize n) aux rw1.1.2 rw2.1.2).isSome = true)
    (hExt : ∀ (α : ZMod (F.order d)) (jStar : Fin (ringSize n))
        (skRest : Fin (ringSize n) → ZMod (F.order d))
        (items : List RingSimRaw) (coins : List Bool) (aux : ℕ × ℕ)
        (h1 h2 : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n))
        (j : Fin (savedCoinBudget c e keyC keyD n))
        (rw1 rw2 : (Option ℕ × ((List Bool × List Bool) × RingForkState)) × List (List Bool)),
        let ringW := embedDL F (α • F.generator d) jStar skRest
        Forking.onTapes (OracleComp.forkingAlgorithm (fun _ => false)
          (savedCoinBudget c e keyC keyD n)
          (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))
          (d, ringW, items, coins, aux) h1 h2 = some (j, rw1, rw2) →
        coordFn ringW (ringSize n) aux rw1.1.2 rw2.1.2 = some jStar →
        extractFn (d, ringW, w n, aux, rw1.1.2, rw2.1.2) = F.encScalar d α) :
    let m := ringSize n
    let Q := savedCoinBudget c e keyC keyD n
    let forkD := fun ringW : List (List Bool) =>
      (ProbComp.eval (ringForkAuxSample m Q isAOS)).bind fun aux =>
        (ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d m (w n)))).bind fun items =>
          (BitString.uniformList Q).bind fun coins =>
            Forking.fork (PMF.pure (d, ringW, items, coins, aux))
              (OracleComp.forkingAlgorithm (fun _ => false) Q
                (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))
    ((ringIdealKeyGen F d m).bind fun keys => (forkD keys.1).map Option.isSome) true ≤
      (m : ENNReal) *
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (PMF.uniformOfFintype (Fin m)).bind fun jStar =>
            (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun skRest =>
              let ringW := embedDL F (α • F.generator d) jStar skRest
              (ProbComp.eval (ringForkFromKey F machine c e keyC keyD w ringSize isAOS idxFn
                extractFn n d ringW)).map fun guess =>
                decide ((ofBits guess : ZMod (F.order d)) = α)) true := by
  intro m Q forkD
  have h1 := ringFork_fork_coord_le F machine c e keyC keyD w ringSize isAOS idxFn coordFn n d
    hcoord
  have h2 := ringFork_fork_coord_div_eq F machine c e keyC keyD w ringSize isAOS idxFn coordFn n d
    hm
  have h3 := ringFork_fork_coord_le_fromKey F machine c e keyC keyD w ringSize isAOS idxFn
    extractFn coordFn n d hm hExt
  have hmPos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm.ne)
  have hmTop : (m : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top m
  have h1' : ((ringIdealKeyGen F d m).bind fun keys => (forkD keys.1).map Option.isSome) true ≤
      ((ringIdealKeyGen F d m).bind fun keys =>
        (((ProbComp.eval (ringForkAuxSample m Q isAOS)).bind fun aux =>
          (ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d m (w n)))).bind
            fun items =>
            (BitString.uniformList Q).bind fun coins =>
              (Forking.fork (PMF.pure (d, keys.1, items, coins, aux))
                (OracleComp.forkingAlgorithm (fun _ => false) Q
                  (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))).map fun r =>
                (aux, r)).map fun p =>
          (p.2.bind fun q => coordFn keys.1 m p.1 q.2.1.1.2 q.2.2.1.2).isSome)) true := by
    simpa only [forkD, PMF.map_bind, PMF.map_comp, Function.comp_def] using h1
  have hreal :
      (((ringIdealKeyGen F d m).bind fun keys => (forkD keys.1).map Option.isSome) true).toReal ≤
        ((m : ENNReal) * ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (PMF.uniformOfFintype (Fin m)).bind fun jStar =>
            (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun skRest =>
              let ringW := embedDL F (α • F.generator d) jStar skRest
              (ProbComp.eval (ringForkFromKey F machine c e keyC keyD w ringSize isAOS idxFn
                extractFn n d ringW)).map fun guess =>
                decide ((ofBits guess : ZMod (F.order d)) = α)) true).toReal := by
    have h1r := ENNReal.toReal_mono (PMF.apply_ne_top _ _) h1'
    have h3r := ENNReal.toReal_mono (PMF.apply_ne_top _ _) h3
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    exact (div_le_iff₀' hmPos).mp
      ((div_le_div_of_nonneg_right h1r (by positivity)).trans (h2.le.trans h3r))
  exact (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _)
    (ENNReal.mul_ne_top hmTop (PMF.apply_ne_top _ _))).mp hreal

private lemma ringFork_fork_le_idealDL {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w ringSize : ℕ → ℕ) (isAOS : Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (extractFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) ×
      ((List Bool × List Bool) × RingForkState) → List Bool)
    (coordFn : List (List Bool) → (m : ℕ) → (ℕ × ℕ) →
      ((List Bool × List Bool) × RingForkState) →
      ((List Bool × List Bool) × RingForkState) → Option (Fin m))
    (setup : ℕ → ProbComp F.Desc) (n : ℕ) (hm : NeZero (ringSize n))
    (hcoord : ∀ d ∈ (ProbComp.eval (setup n)).support,
      ∀ (ringW : List (List Bool)) (items : List RingSimRaw) (coins : List Bool) (aux : ℕ × ℕ)
        (h1 h2 : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n))
        (j : Fin (savedCoinBudget c e keyC keyD n))
        (rw1 rw2 : (Option ℕ × ((List Bool × List Bool) × RingForkState)) × List (List Bool)),
        (∃ ring : Fin (ringSize n) → F.Carrier d,
          ringW = List.ofFn fun i => F.encode d (ring i)) →
        Forking.onTapes (OracleComp.forkingAlgorithm (fun _ => false)
          (savedCoinBudget c e keyC keyD n)
          (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))
          (d, ringW, items, coins, aux) h1 h2 = some (j, rw1, rw2) →
        (coordFn ringW (ringSize n) aux rw1.1.2 rw2.1.2).isSome = true)
    (hExt : ∀ d ∈ (ProbComp.eval (setup n)).support,
      ∀ (α : ZMod (F.order d)) (jStar : Fin (ringSize n))
        (skRest : Fin (ringSize n) → ZMod (F.order d))
        (items : List RingSimRaw) (coins : List Bool) (aux : ℕ × ℕ)
        (h1 h2 : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n))
        (j : Fin (savedCoinBudget c e keyC keyD n))
        (rw1 rw2 : (Option ℕ × ((List Bool × List Bool) × RingForkState)) × List (List Bool)),
        let ringW := embedDL F (α • F.generator d) jStar skRest
        Forking.onTapes (OracleComp.forkingAlgorithm (fun _ => false)
          (savedCoinBudget c e keyC keyD n)
          (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))
          (d, ringW, items, coins, aux) h1 h2 = some (j, rw1, rw2) →
        coordFn ringW (ringSize n) aux rw1.1.2 rw2.1.2 = some jStar →
        extractFn (d, ringW, w n, aux, rw1.1.2, rw2.1.2) = F.encScalar d α) :
    let m := ringSize n
    let Q := savedCoinBudget c e keyC keyD n
    let first : PMF (F.Desc × List (List Bool) × List RingSimRaw × List Bool × (ℕ × ℕ)) :=
      (ProbComp.eval (setup n)).bind fun d =>
        (ringIdealKeyGen F d m).bind fun keys =>
          (ProbComp.eval (ringForkAuxSample m Q isAOS)).bind fun aux =>
            (ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d m (w n)))).bind
              fun items =>
              (BitString.uniformList Q).map fun coins => (d, keys.1, items, coins, aux)
    (Forking.fork first (OracleComp.forkingAlgorithm (fun _ => false) Q
        (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))).map Option.isSome true ≤
      (m : ENNReal) *
        ((ProbComp.eval (setup n)).bind fun d =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
            (PMF.uniformOfFintype (Fin m)).bind fun jStar =>
              (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun skRest =>
                let ringW := embedDL F (α • F.generator d) jStar skRest
                (ProbComp.eval (ringForkFromKey F machine c e keyC keyD w ringSize isAOS idxFn
                  extractFn n d ringW)).map fun guess =>
                  decide ((ofBits guess : ZMod (F.order d)) = α)) true := by
  intro m Q first
  have hLHS : (Forking.fork first (OracleComp.forkingAlgorithm (fun _ => false) Q
        (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))).map Option.isSome true =
      ((ProbComp.eval (setup n)).bind fun d =>
        (ringIdealKeyGen F d m).bind fun keys =>
          ((ProbComp.eval (ringForkAuxSample m Q isAOS)).bind fun aux =>
            (ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d m (w n)))).bind
                fun items =>
              (BitString.uniformList Q).bind fun coins =>
                Forking.fork (PMF.pure (d, keys.1, items, coins, aux))
                  (OracleComp.forkingAlgorithm (fun _ => false) Q
                    (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))).map
            Option.isSome) true := by
    simp only [first, Forking.fork, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.bind_bind, PMF.bind_map, PMF.pure_bind, PMF.map_bind, Function.comp_def]
  rw [hLHS, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun d => ?_
  by_cases hd : d ∈ (ProbComp.eval (setup n)).support
  · rw [← mul_assoc, mul_comm (m : ENNReal), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (ringFork_fork_at_desc_le F machine c e keyC keyD w ringSize isAOS idxFn extractFn coordFn
        n d hm (hcoord d hd) (hExt d hd)) bot_le
  · have hd0 : (ProbComp.eval (setup n)) d = 0 := by simpa [PMF.mem_support_iff] using hd
    simp [hd0]

private lemma isQueryBounded_savedWordReplay_prob {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (pk coins : List Bool) :
    ProbOracleComp.IsQueryBounded
      (ROMSignature.savedWordReplay machine
        (fun op word => ProbOracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
        c e keyC keyD (n, pk, coins))
      (savedCoinBudget c e keyC keyD n) := by
  dsimp only [ROMSignature.savedWordReplay]
  split_ifs with hpk
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((isQueryBounded_runCoins machine _ _).mono ?_)
    simpa only [List.length_take] using
      (Nat.min_le_left _ _).trans (clock_le_savedCoinBudget c e keyC keyD n hpk)
  · exact .pure _ _

lemma roKeys_reverse_eq_queries {α : Type} (d : F.Desc) (ringW : List (List Bool))
    (width : ℕ) (isAOS : Bool) (items : List RingSimRaw) (answers : List (BitString width))
    (defaultAns : BitString width) (prog : OracleComp ROMSignature.RawWordSpec α)
    (st : RingForkState) :
    let ((_, rwSt), rwLog) := OracleComp.runWithAnswers defaultAns
      ((OracleComp.interpret (ringForkOracleStep F d ringW width isAOS items) prog).run st)
      (answers.drop st.count)
    rwSt.roKeys.reverse = st.roKeys.reverse ++ rwLog := by
  induction prog using OracleComp.induction generalizing st with
  | pure a =>
    simp [OracleComp.runWithAnswers_pure]
  | query_bind q cont ih =>
    rcases q with ⟨op, word⟩
    rw [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind, OracleComp.run_interpret_query]
    cases op with
    | false =>
      dsimp only [ringForkOracleStep, StateT.run]
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp only [pure_bind] <;> exact ih _ _
    | true =>
      dsimp only [ringForkOracleStep, StateT.run]
      simp only [↓reduceIte]
      cases hlk : st.table.lookup word with
      | some ans =>
        simp only [pure_bind]
        exact ih ans st
      | none =>
        have hdrop : (answers.drop st.count).tail = answers.drop (st.count + 1) := by
          rw [List.tail_drop, Nat.add_comm]
        simp only [bind_assoc, pure_bind, OracleComp.runWithAnswers_query_bind, hdrop]
        have hih := ih (List.ofFn ((answers.drop st.count).headD defaultAns))
          { st with
            table := (word, List.ofFn ((answers.drop st.count).headD defaultAns)) :: st.table
            roKeys := word :: st.roKeys
            count := st.count + 1 }
        simpa [StateT.run, List.reverse_cons, List.append_assoc] using hih

lemma forking_onTapes_ringForkProgram_props {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w : ℕ → ℕ) (isAOS : Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (n : ℕ) (d : F.Desc) (ringW : List (List Bool)) (items : List RingSimRaw) (coins : List Bool)
    (aux : ℕ × ℕ)
    (h1 h2 : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n))
    (j : Fin (savedCoinBudget c e keyC keyD n))
    (rw1 rw2 : (Option ℕ × ((List Bool × List Bool) × RingForkState)) × List (List Bool))
    (hon : Forking.onTapes (OracleComp.forkingAlgorithm (fun _ => false)
      (savedCoinBudget c e keyC keyD n)
      (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))
      (d, ringW, items, coins, aux) h1 h2 = some (j, rw1, rw2)) :
    let raw := ROMSignature.savedWordReplay machine
      (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
      c e keyC keyD (n, encProd F.encDesc (encList encBits) (d, ringW), coins)
    let ((_, out1), trace1) := rw1
    let ((_, out2), trace2) := rw2
    h1 j ≠ h2 j ∧
      idxFn (d, ringW, w n, aux, out1) = some j.val ∧
      idxFn (d, ringW, w n, aux, out2) = some j.val ∧
      out1 = (OracleComp.runWithAnswers (fun _ : Fin (w n) => false)
        ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) isAOS items) raw).run
          ringForkInitState) (List.ofFn h1)).1 ∧
      out2 = (OracleComp.runWithAnswers (fun _ : Fin (w n) => false)
        ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) isAOS items) raw).run
          ringForkInitState) (List.ofFn (Forking.splice j h1 h2))).1 ∧
      out1.2.roKeys.reverse = trace1 ∧
      out2.2.roKeys.reverse = trace2 ∧
      j.val < rw1.2.length ∧
      j.val < rw2.2.length ∧
      (∃ q, rw1.2[j.val]? = some q ∧ rw2.2[j.val]? = some q) ∧
      rw1.2.take (j.val + 1) = rw2.2.take (j.val + 1) := by
  intro raw
  dsimp only [Forking.onTapes, OracleComp.forkingAlgorithm] at hon
  split at hon
  · contradiction
  · next j0 heq1 =>
    simp only [OracleComp.forkNamedPosition, OracleComp.runWithAnswersOutput] at heq1
    split_ifs at hon with hc
    · simp only [Option.some.injEq, Prod.mk.injEq] at hon
      rcases hon with ⟨hj0Eq, hr1, hr2⟩
      subst j0
      obtain ⟨hj1, hlt1⟩ := OracleComp.validIndex_eq_some heq1
      obtain ⟨hj2, hlt2⟩ := OracleComp.validIndex_eq_some hc.1
      have hrw1 : rw1.1.2 = (OracleComp.runWithAnswers (fun _ : Fin (w n) => false)
          ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) isAOS items) raw).run
            ringForkInitState) (List.ofFn h1)).1 := by
        rw [← hr1, runWithAnswers_ringForkProgram_eq]
      have hrw2 : rw2.1.2 = (OracleComp.runWithAnswers (fun _ : Fin (w n) => false)
          ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) isAOS items) raw).run
            ringForkInitState) (List.ofFn (Forking.splice j h1 h2))).1 := by
        rw [← hr2, runWithAnswers_ringForkProgram_eq]
      have hro1 : rw1.1.2.2.roKeys.reverse = rw1.2 := by
        have h' := roKeys_reverse_eq_queries F d ringW (w n) isAOS items (List.ofFn h1)
          (fun _ => false) raw ringForkInitState
        rw [← hr1]
        simpa [runWithAnswers_ringForkProgram_eq, ringForkInitState, raw] using h'
      have hro2 : rw2.1.2.2.roKeys.reverse = rw2.2 := by
        have h' := roKeys_reverse_eq_queries F d ringW (w n) isAOS items
          (List.ofFn (Forking.splice j h1 h2)) (fun _ => false) raw ringForkInitState
        rw [← hr2]
        simpa [runWithAnswers_ringForkProgram_eq, ringForkInitState, raw] using h'
      have htake : rw1.2.take (j.val + 1) = rw2.2.take (j.val + 1) := by
        rw [← hr1, ← hr2]
        refine OracleComp.take_runWithAnswers (fun _ => false) _
          (List.ext_getElem (by simp) fun i hi _ => ?_)
        simp only [List.length_take, List.length_ofFn] at hi
        simp only [List.getElem_take, List.getElem_ofFn, Forking.splice, Fin.lt_def]
        split_ifs with hlt
        · rfl
        · exfalso; exact hlt (Nat.lt_of_lt_of_le (by omega) (Nat.min_le_left _ _))
      have h1rw := hr1 ▸ hlt1
      have h2rw := hr2 ▸ hlt2
      have hq2 : rw2.2[j.val]? = some (rw1.2[j.val]'h1rw) := by
        have ht := congrArg (·[j.val]?) htake
        simpa [List.getElem?_take, Nat.lt_succ_self, List.getElem?_eq_getElem h1rw] using ht.symm
      refine ⟨hc.2, ?_, ?_, hrw1, hrw2, hro1, hro2, h1rw, h2rw, ⟨rw1.2[j.val]'h1rw,
        List.getElem?_eq_getElem h1rw, hq2⟩, htake⟩
      · simpa [runWithAnswers_ringForkProgram_eq, ← hr1] using hj1
      · simpa [runWithAnswers_ringForkProgram_eq, ← hr2] using hj2

lemma uniform_ofBits_mod_eq_le (q w : ℕ) (hwq : 2 ^ w ≤ q) (target : ℕ) :
    ((PMF.uniformOfFintype (BitString w)).map fun h =>
      decide (target == ofBits (List.ofFn h) % q)) true ≤ (2 ^ w : ENNReal)⁻¹ := by
  rw [PMF.map, Function.comp_def]
  refine (PMF.uniformOfFintype_bind_pure_apply_true_le fun h₁ h1 h₂ h2 => ?_).trans_eq
    (by simp [Fintype.card_pi])
  simp only [Set.mem_ofPred_eq, decide_eq_true_eq, beq_iff_eq] at h1 h2
  have hmodEq : ofBits (List.ofFn h₁) % q = ofBits (List.ofFn h₂) % q := h1.symm.trans h2
  have hlt₁ : ofBits (List.ofFn h₁) < q :=
    (ofBits_lt_two_pow (List.ofFn h₁)).trans_le (by simpa [List.length_ofFn] using hwq)
  have hlt₂ : ofBits (List.ofFn h₂) < q :=
    (ofBits_lt_two_pow (List.ofFn h₂)).trans_le (by simpa [List.length_ofFn] using hwq)
  rw [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmodEq
  simpa [toBitString_ofBits] using congrArg (toBitString w) hmodEq

private lemma ringEuf_singleKey_coins_le (isAOS : Bool)
    (signAlg : ℕ → F.Desc → ℕ → List (List Bool) → ℕ → List Bool → List Bool →
      WordOracleComp Unit (List Bool))
    (verifyAlg : F.Desc → ℕ → List (List Bool) → List Bool → List Bool → WordOracleComp Unit Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (checkFinish : F.Desc → List (List Bool) → ℕ →
      (List (List Bool × List Bool) × List (List Bool)) → List Bool → List Bool → PMF Bool)
    (err : ℕ → ℕ → ℕ → ℕ → ℝ≥0)
    {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w : ℕ → ℕ)
    (hIdealReplay : ∀ {n : ℕ} {d : F.Desc} {w0 m Q : ℕ} [NeZero m]
      (ring : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d)),
      (∀ i, ring i = sks i • F.generator d) → (∀ i, sks i ≠ 0) → 2 ^ w0 ≤ F.order d →
      ∀ (prog : WordOracleComp Bool (List Bool × List Bool)),
        ProbOracleComp.IsQueryBounded prog Q →
        let ringW := List.ofFn fun i => F.encode d (ring i)
        let skWords := List.ofFn fun i => F.encScalar d (sks i)
        ((ProbOracleComp.runWith (ringEufCmaStep F signAlg n d w0 ringW skWords) prog
            ([], [])).bind fun ((msg, sig), st) =>
          (wordCacheRunWith w0 (verifyAlg d w0 ringW msg sig) st.1).bind fun (ok, _) =>
            PMF.pure (ok && !st.2.contains msg)) true ≤
          ((ProbOracleComp.runWith (fun q s => ringForkStepSampleExp F isAOS d n w0 ringW q s)
              prog ([], [])).bind fun ((msg, sig), st) =>
            checkFinish d ringW w0 st msg sig) true + (err Q m n w0 : ENNReal))
    (hOnlineCheck : ∀ (n : ℕ) (d : F.Desc) (ringW : List (List Bool)), 0 < ringW.length →
      ∀ (items : List RingSimRaw) (coins : List Bool)
        (ans : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n)),
        let Q := savedCoinBudget c e keyC keyD n
        let raw := ROMSignature.savedWordReplay machine
          (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
          c e keyC keyD (n, encProd F.encDesc (encList encBits) (d, ringW), coins)
        let rw := OracleComp.runWithAnswers (fun _ : Fin (w n) => false)
          ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) isAOS items) raw).run
            ringForkInitState) (List.ofFn ans)
        (checkFinish d ringW (w n) (rw.1.2.table, rw.1.2.log) rw.1.1.1 rw.1.1.2) true ≤
          (ringForkAuxFactor isAOS ringW.length Q : ENNReal) *
            ((ProbComp.eval (ringForkAuxSample ringW.length Q isAOS)).bind fun aux =>
              PMF.pure (OracleComp.validIndex Q rw.2.length
                (idxFn (d, ringW, w n, aux, rw.1))).isSome) true +
            (2 ^ w n : ENNReal)⁻¹)
    (n : ℕ) (d : F.Desc) (m : ℕ) [NeZero m] (hwq : 2 ^ w n ≤ F.order d)
    (ring : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ring i = sks i • F.generator d) (hskNz : ∀ i, sks i ≠ 0)
    (coins : List Bool) :
    let Q := savedCoinBudget c e keyC keyD n
    let ringW := List.ofFn fun i => F.encode d (ring i)
    let skWords := List.ofFn fun i => F.encScalar d (sks i)
    ((ProbOracleComp.runWith (ringEufCmaStep F signAlg n d (w n) ringW skWords)
        (ROMSignature.savedWordReplay machine (fun op word => ProbOracleComp.query (op, word))
          c e keyC keyD (n, encProd F.encDesc (encList encBits) (d, ringW), coins))
        ([], [])).bind fun ((msg, sig), st) =>
      (wordCacheRunWith (w n) (verifyAlg d (w n) ringW msg sig) st.1).bind
        fun (ok, _) => PMF.pure (ok && !st.2.contains msg)) true ≤
      (ringForkAuxFactor isAOS m Q : ENNReal) *
        ((ProbComp.eval (ringForkAuxSample m Q isAOS)).bind fun aux =>
          (ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d m (w n)))).bind
            fun items =>
            ((OracleComp.interpret OracleComp.countingUniform
                (ringForkProgram F machine c e keyC keyD w isAOS idxFn n
                  (d, ringW, items, coins, aux))).run 0).bind
              fun run => PMF.pure (OracleComp.validIndex Q run.2
                (OracleComp.forkNamedPosition run)).isSome) true +
        ((err Q m n (w n) + (2 ^ w n : ℝ≥0)⁻¹ : ℝ≥0) : ENNReal) := by
  intro Q ringW skWords
  have hbase := hIdealReplay (n := n) ring sks hkeys hskNz hwq
    (ROMSignature.savedWordReplay machine
      (fun op word => ProbOracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
      c e keyC keyD (n, encProd F.encDesc (encList encBits) (d, ringW), coins))
    (isQueryBounded_savedWordReplay_prob machine c e keyC keyD n _ coins)
  have honline := ringFork_banks_equiv_online_finish F machine c e keyC keyD w isAOS idxFn n d
    ringW (checkFinish d ringW (w n))
    (hOnlineCheck n d ringW (by simp [ringW, Nat.pos_of_ne_zero (NeZero.ne m)])) coins
  dsimp only at honline
  have hlenR : ringW.length = m := by simp [ringW]
  rw [hlenR, PMF.bind_const] at honline
  simp only [ROMSignature.runWith_savedWordReplay, OracleComp.runWith_eq_run_interpret] at hbase ⊢
  refine (hbase.trans (add_le_add honline le_rfl)).trans_eq ?_
  simp only [ENNReal.coe_add, ENNReal.coe_inv (by positivity : (2 ^ w n : ℝ≥0) ≠ 0),
    ENNReal.coe_pow, ENNReal.coe_ofNat]
  abel

private lemma ringEuf_singleKey_bind_le (isAOS : Bool)
    (signAlg : ℕ → F.Desc → ℕ → List (List Bool) → ℕ → List Bool → List Bool →
      WordOracleComp Unit (List Bool))
    (verifyAlg : F.Desc → ℕ → List (List Bool) → List Bool → List Bool → WordOracleComp Unit Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (checkFinish : F.Desc → List (List Bool) → ℕ →
      (List (List Bool × List Bool) × List (List Bool)) → List Bool → List Bool → PMF Bool)
    (err : ℕ → ℕ → ℕ → ℕ → ℝ≥0)
    {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w : ℕ → ℕ) (adv : ℕ → List Bool → WordOracleComp Bool (List Bool × List Bool))
    (hreplay : ∀ (n : ℕ) (pk : List Bool), pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) (s : Store),
        ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adv n pk) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
            ProbOracleComp.runWith oracle
              (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
                (coins.take (c * (((encProd encUnary encBits) (n, pk)).length + 1) ^ e))
                ((encProd encUnary encBits) (n, pk))) s)
    (hIdealReplay : ∀ {n : ℕ} {d : F.Desc} {w0 m Q : ℕ} [NeZero m]
      (ring : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d)),
      (∀ i, ring i = sks i • F.generator d) → (∀ i, sks i ≠ 0) → 2 ^ w0 ≤ F.order d →
      ∀ (prog : WordOracleComp Bool (List Bool × List Bool)),
        ProbOracleComp.IsQueryBounded prog Q →
        let ringW := List.ofFn fun i => F.encode d (ring i)
        let skWords := List.ofFn fun i => F.encScalar d (sks i)
        ((ProbOracleComp.runWith (ringEufCmaStep F signAlg n d w0 ringW skWords) prog
            ([], [])).bind fun ((msg, sig), st) =>
          (wordCacheRunWith w0 (verifyAlg d w0 ringW msg sig) st.1).bind fun (ok, _) =>
            PMF.pure (ok && !st.2.contains msg)) true ≤
          ((ProbOracleComp.runWith (fun q s => ringForkStepSampleExp F isAOS d n w0 ringW q s)
              prog ([], [])).bind fun ((msg, sig), st) =>
            checkFinish d ringW w0 st msg sig) true + (err Q m n w0 : ENNReal))
    (hOnlineCheck : ∀ (n : ℕ) (d : F.Desc) (ringW : List (List Bool)), 0 < ringW.length →
      ∀ (items : List RingSimRaw) (coins : List Bool)
        (ans : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n)),
        let Q := savedCoinBudget c e keyC keyD n
        let raw := ROMSignature.savedWordReplay machine
          (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
          c e keyC keyD (n, encProd F.encDesc (encList encBits) (d, ringW), coins)
        let rw := OracleComp.runWithAnswers (fun _ : Fin (w n) => false)
          ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) isAOS items) raw).run
            ringForkInitState) (List.ofFn ans)
        (checkFinish d ringW (w n) (rw.1.2.table, rw.1.2.log) rw.1.1.1 rw.1.1.2) true ≤
          (ringForkAuxFactor isAOS ringW.length Q : ENNReal) *
            ((ProbComp.eval (ringForkAuxSample ringW.length Q isAOS)).bind fun aux =>
              PMF.pure (OracleComp.validIndex Q rw.2.length
                (idxFn (d, ringW, w n, aux, rw.1))).isSome) true +
            (2 ^ w n : ENNReal)⁻¹)
    (n : ℕ) (d : F.Desc) (m : ℕ) [NeZero m] (hwq : 2 ^ w n ≤ F.order d)
    (keys : List (List Bool) × List (List Bool)) (hk : keys ∈ (ringIdealKeyGen F d m).support)
    (hsksNz : F.encScalar d 0 ∉ keys.2)
    (hlen : (encProd F.encDesc (encList encBits) (d, keys.1)).length ≤ keyC * (n + 1) ^ keyD) :
    let Q := savedCoinBudget c e keyC keyD n
    ((ProbOracleComp.runWith (ringEufCmaStep F signAlg n d (w n) keys.1 keys.2)
        (adv n (encProd F.encDesc (encList encBits) (d, keys.1))) ([], [])).bind
      fun ((msg, sig), st) =>
        (wordCacheRunWith (w n) (verifyAlg d (w n) keys.1 msg sig) st.1).bind
          fun (ok, _) => PMF.pure (ok && !st.2.contains msg)) true ≤
      (ringForkAuxFactor isAOS m Q : ENNReal) *
        ((ProbComp.eval (ringForkAuxSample m Q isAOS)).bind fun aux =>
          (ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d m (w n)))).bind
            fun items =>
            (BitString.uniformList Q).bind fun coins =>
              ((OracleComp.interpret OracleComp.countingUniform
                  (ringForkProgram F machine c e keyC keyD w isAOS idxFn n
                    (d, keys.1, items, coins, aux))).run 0).bind
                fun run => PMF.pure (OracleComp.validIndex Q run.2
                  (OracleComp.forkNamedPosition run)).isSome) true +
        ((err Q m n (w n) + (2 ^ w n : ℝ≥0)⁻¹ : ℝ≥0) : ENNReal) := by
  intro Q
  obtain ⟨hk1, hk2, hmem⟩ := mem_support_ringIdealKeyGen F hk
  choose sks hsks using hmem
  let ring : Fin m → F.Carrier d := fun i => sks i • F.generator d
  have hrW : keys.1 = List.ofFn fun i => F.encode d (ring i) := List.ext_getElem
    (by simp [hk1]) fun i hi _ => by
      simpa [ring, List.getElem?_eq_getElem hi] using (hsks ⟨i, hk1 ▸ hi⟩).1
  have hskW : keys.2 = List.ofFn fun i => F.encScalar d (sks i) := List.ext_getElem
    (by simp [hk2]) fun i hi _ => by
      simpa [List.getElem?_eq_getElem hi] using (hsks ⟨i, hk2 ▸ hi⟩).2
  have hnz : ∀ i : Fin m, sks i ≠ 0 := fun i hi0 => by
    apply hsksNz
    rw [hskW, List.mem_iff_getElem]
    exact ⟨i.val, by simp [i.isLt], by simp [hi0]⟩
  rw [ringEufCma_replay_eq F machine c e keyC keyD signAlg verifyAlg hreplay n d (w n)
    keys.1 keys.2 hlen, PMF.bind_apply]
  have hcTerm : ∀ coins, BitString.uniformList Q coins * _ ≤ BitString.uniformList Q coins * _ :=
    fun coins => mul_le_mul_of_nonneg_left (by
      simpa only [← hrW, ← hskW] using ringEuf_singleKey_coins_le F isAOS signAlg verifyAlg idxFn
        checkFinish err machine c e keyC keyD w hIdealReplay hOnlineCheck n d m hwq ring sks
        (fun _ => rfl) hnz coins) bot_le
  refine (tsum_le_tsum hcTerm).trans ?_
  simp only [mul_add, tsum_add, mul_left_comm (BitString.uniformList Q _),
    ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (le_of_eq ?_) bot_le) le_rfl
  rw [← PMF.bind_apply, PMF.bind_comm]
  refine congrArg (fun μ => μ true) (congrArg (PMF.bind _) (funext fun aux => ?_))
  exact PMF.bind_comm _ _ _

private lemma ringIdealKeyGen_zero_sk_le (d : F.Desc) (m : ℕ) :
    (ringIdealKeyGen F d m).toOuterMeasure {keys | F.encScalar d 0 ∈ keys.2} ≤
      (m : ENNReal) * (F.order d : ENNReal)⁻¹ := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  let gen : (Fin m → ZMod (F.order d)) → List (List Bool) × List (List Bool) := fun sks =>
    (List.ofFn fun i => F.encode d (sks i • F.generator d),
      List.ofFn fun i => F.encScalar d (sks i))
  have hrep : ringIdealKeyGen F d m =
      (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).map gen := by
    simp only [ringIdealKeyGen, PrimeOrderGroupFamily.schnorrIdealKeyGen,
      PMF.iid_map, PMF.iid_eq_pi, PMF.pi_uniformOfFintype, PMF.map_comp]
    congr 1; funext sks; simp [gen, Function.comp_def, List.map_ofFn]
  have hsub : gen ⁻¹' {keys | F.encScalar d 0 ∈ keys.2} ⊆ ⋃ i : Fin m, {sks | sks i = 0} := by
    intro sks hmem
    change F.encScalar d 0 ∈ List.ofFn (fun i => F.encScalar d (sks i)) at hmem
    rw [List.mem_ofFn] at hmem
    rcases hmem with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, (F.encScalar d).injective hi⟩
  have hcoord : ∀ i : Fin m,
      (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).toOuterMeasure {sks | sks i = 0} =
        (F.order d : ENNReal)⁻¹ := fun i => by
    classical
    let e : (ZMod (F.order d) × ({j : Fin m // j ≠ i} → ZMod (F.order d))) ≃
        (Fin m → ZMod (F.order d)) :=
      { toFun := fun p j => if hj : j = i then p.1 else p.2 ⟨j, hj⟩
        invFun := fun f => (f i, fun j => f j.val)
        left_inv := fun p => Prod.ext (by simp) (funext fun j => by simp [j.property])
        right_inv := fun f => funext fun j => by by_cases hj : j = i <;> simp [hj] }
    have hmMap : (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).toOuterMeasure
        {sks | sks i = 0} =
        ((PMF.uniformOfFintype (Fin m → ZMod (F.order d))).map (fun f => f i)) 0 := by
      rw [PMF.toOuterMeasure_apply, PMF.map_apply]
      refine tsum_congr fun f => ?_
      by_cases h : f i = 0 <;> simp [h, eq_comm]
    rw [hmMap, ← uniformOfFintype_map_equiv e, PMF.map_comp, PMF.map_apply]
    simp only [Function.comp_def, e, Equiv.coe_fn_mk, ↓reduceDIte]
    rw [tsum_fintype, Fintype.sum_prod_type]
    have hsum : ∀ x : ZMod (F.order d),
        (∑ y : {j : Fin m // j ≠ i} → ZMod (F.order d),
          if 0 = x then
            (PMF.uniformOfFintype
              (ZMod (F.order d) × ({j : Fin m // j ≠ i} → ZMod (F.order d)))) (x, y)
          else 0) = if 0 = x then (F.order d : ENNReal)⁻¹ else 0 := fun x => by
      by_cases hx : x = 0
      · simp only [hx, ↓reduceIte, PMF.uniformOfFintype_apply, Fintype.card_prod,
          Fintype.card_fun, ZMod.card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Nat.cast_mul,
          ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
        rw [mul_comm (F.order d : ENNReal)⁻¹, ← mul_assoc,
          ENNReal.mul_inv_cancel
            (Nat.cast_ne_zero.mpr (pow_ne_zero _ (F.prime_order d).ne_zero))
            (ENNReal.natCast_ne_top _), one_mul]
      · simp [hx, eq_comm]
    rw [Finset.sum_congr rfl fun x _ => hsum x]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hrep, PMF.toOuterMeasure_map_apply]
  refine (PMF.toOuterMeasure_mono _ (Set.inter_subset_left.trans hsub)).trans
    ((MeasureTheory.measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, le_refl]

private lemma ringEuf_idealKeyGen_bind_le (isAOS : Bool)
    (signAlg : ℕ → F.Desc → ℕ → List (List Bool) → ℕ → List Bool → List Bool →
      WordOracleComp Unit (List Bool))
    (verifyAlg : F.Desc → ℕ → List (List Bool) → List Bool → List Bool → WordOracleComp Unit Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (checkFinish : F.Desc → List (List Bool) → ℕ →
      (List (List Bool × List Bool) × List (List Bool)) → List Bool → List Bool → PMF Bool)
    (err : ℕ → ℕ → ℕ → ℕ → ℝ≥0)
    {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w : ℕ → ℕ) (adv : ℕ → List Bool → WordOracleComp Bool (List Bool × List Bool))
    (hreplay : ∀ (n : ℕ) (pk : List Bool), pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) (s : Store),
        ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adv n pk) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
            ProbOracleComp.runWith oracle
              (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
                (coins.take (c * (((encProd encUnary encBits) (n, pk)).length + 1) ^ e))
                ((encProd encUnary encBits) (n, pk))) s)
    (hIdealReplay : ∀ {n : ℕ} {d : F.Desc} {w0 m Q : ℕ} [NeZero m]
      (ring : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d)),
      (∀ i, ring i = sks i • F.generator d) → (∀ i, sks i ≠ 0) → 2 ^ w0 ≤ F.order d →
      ∀ (prog : WordOracleComp Bool (List Bool × List Bool)),
        ProbOracleComp.IsQueryBounded prog Q →
        let ringW := List.ofFn fun i => F.encode d (ring i)
        let skWords := List.ofFn fun i => F.encScalar d (sks i)
        ((ProbOracleComp.runWith (ringEufCmaStep F signAlg n d w0 ringW skWords) prog
            ([], [])).bind fun ((msg, sig), st) =>
          (wordCacheRunWith w0 (verifyAlg d w0 ringW msg sig) st.1).bind fun (ok, _) =>
            PMF.pure (ok && !st.2.contains msg)) true ≤
          ((ProbOracleComp.runWith (fun q s => ringForkStepSampleExp F isAOS d n w0 ringW q s)
              prog ([], [])).bind fun ((msg, sig), st) =>
            checkFinish d ringW w0 st msg sig) true + (err Q m n w0 : ENNReal))
    (hOnlineCheck : ∀ (n : ℕ) (d : F.Desc) (ringW : List (List Bool)), 0 < ringW.length →
      ∀ (items : List RingSimRaw) (coins : List Bool)
        (ans : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n)),
        let Q := savedCoinBudget c e keyC keyD n
        let raw := ROMSignature.savedWordReplay machine
          (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
          c e keyC keyD (n, encProd F.encDesc (encList encBits) (d, ringW), coins)
        let rw := OracleComp.runWithAnswers (fun _ : Fin (w n) => false)
          ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) isAOS items) raw).run
            ringForkInitState) (List.ofFn ans)
        (checkFinish d ringW (w n) (rw.1.2.table, rw.1.2.log) rw.1.1.1 rw.1.1.2) true ≤
          (ringForkAuxFactor isAOS ringW.length Q : ENNReal) *
            ((ProbComp.eval (ringForkAuxSample ringW.length Q isAOS)).bind fun aux =>
              PMF.pure (OracleComp.validIndex Q rw.2.length
                (idxFn (d, ringW, w n, aux, rw.1))).isSome) true +
            (2 ^ w n : ENNReal)⁻¹)
    (n : ℕ) (d : F.Desc) (m : ℕ) [NeZero m] (hwq : 2 ^ w n ≤ F.order d)
    (hlen : ∀ keys ∈ (ringIdealKeyGen F d m).support,
      (encProd F.encDesc (encList encBits) (d, keys.1)).length ≤ keyC * (n + 1) ^ keyD) :
    let Q := savedCoinBudget c e keyC keyD n
    ((ringIdealKeyGen F d m).bind fun keys =>
      (ProbOracleComp.runWith (ringEufCmaStep F signAlg n d (w n) keys.1 keys.2)
          (adv n (encProd F.encDesc (encList encBits) (d, keys.1))) ([], [])).bind
        fun ((msg, sig), st) =>
          (wordCacheRunWith (w n) (verifyAlg d (w n) keys.1 msg sig) st.1).bind
            fun (ok, _) => PMF.pure (ok && !st.2.contains msg)) true ≤
      (ringForkAuxFactor isAOS m Q : ENNReal) *
        ((ringIdealKeyGen F d m).bind fun keys =>
          (ProbComp.eval (ringForkAuxSample m Q isAOS)).bind fun aux =>
            (ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d m (w n)))).bind
              fun items =>
              (BitString.uniformList Q).bind fun coins =>
                ((OracleComp.interpret OracleComp.countingUniform
                    (ringForkProgram F machine c e keyC keyD w isAOS idxFn n
                      (d, keys.1, items, coins, aux))).run 0).bind
                  fun run => PMF.pure (OracleComp.validIndex Q run.2
                    (OracleComp.forkNamedPosition run)).isSome) true +
        ((err Q m n (w n) + (2 ^ w n : ℝ≥0)⁻¹ +
          (m : ℝ≥0) * (2 ^ w n : ℝ≥0)⁻¹ : ℝ≥0) : ENNReal) := by
  classical
  dsimp only
  rw [PMF.bind_apply, PMF.bind_apply]
  let Q := savedCoinBudget c e keyC keyD n
  let badTerm (keys : List (List Bool) × List (List Bool)) : ENNReal :=
    if F.encScalar d 0 ∈ keys.2 then ringIdealKeyGen F d m keys else 0
  have hbad : (∑' keys, badTerm keys) ≤ (m : ENNReal) * (2 ^ w n : ENNReal)⁻¹ := by
    have hsum : (∑' keys, badTerm keys) =
        (ringIdealKeyGen F d m).toOuterMeasure {keys | F.encScalar d 0 ∈ keys.2} := by
      rw [PMF.toOuterMeasure_apply]
      exact tsum_congr fun keys => by by_cases h : F.encScalar d 0 ∈ keys.2 <;> simp [badTerm, h]
    rw [hsum]
    refine (ringIdealKeyGen_zero_sk_le F d m).trans (mul_le_mul_of_nonneg_left ?_ bot_le)
    exact ENNReal.inv_le_inv.mpr (by exact_mod_cast hwq)
  have hterm : ∀ keys : List (List Bool) × List (List Bool),
      ringIdealKeyGen F d m keys *
        ((ProbOracleComp.runWith (ringEufCmaStep F signAlg n d (w n) keys.1 keys.2)
            (adv n (encProd F.encDesc (encList encBits) (d, keys.1))) ([], [])).bind
          fun ((msg, sig), st) =>
            (wordCacheRunWith (w n) (verifyAlg d (w n) keys.1 msg sig) st.1).bind
              fun (ok, _) => PMF.pure (ok && !st.2.contains msg)) true ≤
      ringIdealKeyGen F d m keys *
        ((ringForkAuxFactor isAOS m Q : ENNReal) *
          ((ProbComp.eval (ringForkAuxSample m Q isAOS)).bind fun aux =>
            (ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d m (w n)))).bind
              fun items =>
              (BitString.uniformList Q).bind fun coins =>
                ((OracleComp.interpret OracleComp.countingUniform
                    (ringForkProgram F machine c e keyC keyD w isAOS idxFn n
                      (d, keys.1, items, coins, aux))).run 0).bind
                  fun run => PMF.pure (OracleComp.validIndex Q run.2
                    (OracleComp.forkNamedPosition run)).isSome) true +
          ((err Q m n (w n) + (2 ^ w n : ℝ≥0)⁻¹ : ℝ≥0) : ENNReal)) + badTerm keys := fun keys => by
    by_cases hk0 : ringIdealKeyGen F d m keys = 0
    · simp [hk0, badTerm]
    · by_cases hz : F.encScalar d 0 ∈ keys.2
      · have hle1 : ((ProbOracleComp.runWith (ringEufCmaStep F signAlg n d (w n) keys.1 keys.2)
            (adv n (encProd F.encDesc (encList encBits) (d, keys.1))) ([], [])).bind
          fun ((msg, sig), st) =>
            (wordCacheRunWith (w n) (verifyAlg d (w n) keys.1 msg sig) st.1).bind
              fun (ok, _) => PMF.pure (ok && !st.2.contains msg)) true ≤ 1 := PMF.coe_le_one _ _
        calc _ ≤ ringIdealKeyGen F d m keys * 1 := mul_le_mul_of_nonneg_left hle1 bot_le
          _ = 0 + badTerm keys := by simp [badTerm, hz]
          _ ≤ _ := add_le_add bot_le le_rfl
      · have hk : keys ∈ (ringIdealKeyGen F d m).support := by rw [PMF.mem_support_iff]; exact hk0
        exact (mul_le_mul_of_nonneg_left
          (ringEuf_singleKey_bind_le F isAOS signAlg verifyAlg idxFn checkFinish err machine c e
            keyC keyD w adv hreplay hIdealReplay hOnlineCheck n d m hwq keys hk hz (hlen keys hk))
          bot_le).trans le_self_add
  refine (tsum_le_tsum hterm).trans ?_
  rw [tsum_add]
  simp only [mul_add, tsum_add, mul_left_comm (ringIdealKeyGen F d m _),
    ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  simp only [ENNReal.coe_add, ENNReal.coe_mul,
    ENNReal.coe_inv (by positivity : (2 ^ w n : ℝ≥0) ≠ 0),
    ENNReal.coe_pow, ENNReal.coe_ofNat, ENNReal.coe_natCast, add_assoc]
  exact add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl hbad))

private lemma ringEuf_fixedN_acc_le (isAOS : Bool)
    (signAlg : ℕ → F.Desc → ℕ → List (List Bool) → ℕ → List Bool → List Bool →
      WordOracleComp Unit (List Bool))
    (verifyAlg : F.Desc → ℕ → List (List Bool) → List Bool → List Bool → WordOracleComp Unit Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (checkFinish : F.Desc → List (List Bool) → ℕ →
      (List (List Bool × List Bool) × List (List Bool)) → List Bool → List Bool → PMF Bool)
    (err : ℕ → ℕ → ℕ → ℕ → ℝ≥0)
    {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (setup : ℕ → ProbComp F.Desc) (w ringSize : ℕ → ℕ)
    (adv : ℕ → List Bool → WordOracleComp Bool (List Bool × List Bool))
    (hreplay : ∀ (n : ℕ) (pk : List Bool), pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) (s : Store),
        ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adv n pk) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
            ProbOracleComp.runWith oracle
              (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
                (coins.take (c * (((encProd encUnary encBits) (n, pk)).length + 1) ^ e))
                ((encProd encUnary encBits) (n, pk))) s)
    (hIdealReplay : ∀ {n : ℕ} {d : F.Desc} {w0 m Q : ℕ} [NeZero m]
      (ring : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d)),
      (∀ i, ring i = sks i • F.generator d) → (∀ i, sks i ≠ 0) → 2 ^ w0 ≤ F.order d →
      ∀ (prog : WordOracleComp Bool (List Bool × List Bool)),
        ProbOracleComp.IsQueryBounded prog Q →
        let ringW := List.ofFn fun i => F.encode d (ring i)
        let skWords := List.ofFn fun i => F.encScalar d (sks i)
        ((ProbOracleComp.runWith (ringEufCmaStep F signAlg n d w0 ringW skWords) prog
            ([], [])).bind fun ((msg, sig), st) =>
          (wordCacheRunWith w0 (verifyAlg d w0 ringW msg sig) st.1).bind fun (ok, _) =>
            PMF.pure (ok && !st.2.contains msg)) true ≤
          ((ProbOracleComp.runWith (fun q s => ringForkStepSampleExp F isAOS d n w0 ringW q s)
              prog ([], [])).bind fun ((msg, sig), st) =>
            checkFinish d ringW w0 st msg sig) true + (err Q m n w0 : ENNReal))
    (hOnlineCheck : ∀ (n : ℕ) (d : F.Desc) (ringW : List (List Bool)), 0 < ringW.length →
      ∀ (items : List RingSimRaw) (coins : List Bool)
        (ans : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n)),
        let Q := savedCoinBudget c e keyC keyD n
        let raw := ROMSignature.savedWordReplay machine
          (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
          c e keyC keyD (n, encProd F.encDesc (encList encBits) (d, ringW), coins)
        let rw := OracleComp.runWithAnswers (fun _ : Fin (w n) => false)
          ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) isAOS items) raw).run
            ringForkInitState) (List.ofFn ans)
        (checkFinish d ringW (w n) (rw.1.2.table, rw.1.2.log) rw.1.1.1 rw.1.1.2) true ≤
          (ringForkAuxFactor isAOS ringW.length Q : ENNReal) *
            ((ProbComp.eval (ringForkAuxSample ringW.length Q isAOS)).bind fun aux =>
              PMF.pure (OracleComp.validIndex Q rw.2.length
                (idxFn (d, ringW, w n, aux, rw.1))).isSome) true +
            (2 ^ w n : ENNReal)⁻¹)
    (n : ℕ) [NeZero (ringSize n)]
    (hwq : ∀ d ∈ (setup n).eval.support, 2 ^ w n ≤ F.order d)
    (hlen : ∀ d ∈ (setup n).eval.support, ∀ keys ∈ (ringIdealKeyGen F d (ringSize n)).support,
      (encProd F.encDesc (encList encBits) (d, keys.1)).length ≤ keyC * (n + 1) ^ keyD) :
    let m := ringSize n
    let Q := savedCoinBudget c e keyC keyD n
    let first : PMF (F.Desc × List (List Bool) × List RingSimRaw × List Bool × (ℕ × ℕ)) :=
      (ProbComp.eval (setup n)).bind fun d =>
        (ringIdealKeyGen F d m).bind fun keys =>
          (ProbComp.eval (ringForkAuxSample m Q isAOS)).bind fun aux =>
            (ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d m (w n)))).bind
              fun items =>
              (BitString.uniformList Q).map fun coins => (d, keys.1, items, coins, aux)
    let algProg := ringForkProgram F machine c e keyC keyD w isAOS idxFn n
    (ringEufCmaGame F signAlg verifyAlg setup w ringSize adv n) true ≤
      (ringForkAuxFactor isAOS m Q : ENNReal) *
        (first.bind fun s =>
          ((OracleComp.interpret OracleComp.countingUniform (algProg s)).run 0).bind fun run =>
            PMF.pure (OracleComp.validIndex Q run.2
              (OracleComp.forkNamedPosition run)).isSome) true +
        (((m : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) + err Q m n (w n) + (2 ^ w n : ℝ≥0)⁻¹ +
          (m : ℝ≥0) * (2 ^ w n : ℝ≥0)⁻¹ : ℝ≥0) : ENNReal) := by
  intro m Q first algProg
  let winWord (d : F.Desc) (keys : List (List Bool) × List (List Bool)) : PMF Bool :=
    (ProbOracleComp.runWith (ringEufCmaStep F signAlg n d (w n) keys.1 keys.2)
        (adv n (encProd F.encDesc (encList encBits) (d, keys.1))) ([], [])).bind
      fun ((msg, sig), st) =>
        (wordCacheRunWith (w n) (verifyAlg d (w n) keys.1 msg sig) st.1).bind
          fun (ok, _) => PMF.pure (ok && !st.2.contains msg)
  have hkg : (ringEufCmaGame F signAlg verifyAlg setup w ringSize adv n) true ≤
      ((setup n).eval.bind fun d => (ringIdealKeyGen F d m).bind (winWord d)) true +
        ((m : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) : ENNReal) := by
    simp only [ringEufCmaGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    rw [PMF.bind_apply, PMF.bind_apply]
    have hterm : ∀ d : F.Desc, (setup n).eval d * ((ProbComp.eval (ringKeyGen F n d m)).bind
        (winWord d)) true ≤ (setup n).eval d * (((ringIdealKeyGen F d m).bind (winWord d)) true +
          ((m : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) : ENNReal)) := fun d =>
      mul_le_mul_of_nonneg_left (by
        have hc := CloseTo.bind_left (closeTo_ringKeyGen F n d m).symm (winWord d) {true}
        simpa [PMF.toOuterMeasure_apply_singleton] using hc) bot_le
    refine (tsum_le_tsum hterm).trans ?_
    simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, le_refl]
  have hbind : (first.bind fun s => ((OracleComp.interpret OracleComp.countingUniform
      (algProg s)).run 0).bind fun run => PMF.pure (OracleComp.validIndex Q run.2
        (OracleComp.forkNamedPosition run)).isSome) =
      (setup n).eval.bind fun d => (ringIdealKeyGen F d m).bind fun keys =>
        (ProbComp.eval (ringForkAuxSample m Q isAOS)).bind fun aux =>
          (ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d m (w n)))).bind
            fun items => (BitString.uniformList Q).bind fun coins =>
              ((OracleComp.interpret OracleComp.countingUniform
                  (algProg (d, keys.1, items, coins, aux))).run 0).bind fun run =>
                PMF.pure (OracleComp.validIndex Q run.2
                  (OracleComp.forkNamedPosition run)).isSome := by
    simp only [first, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  have hforkAcc : ((setup n).eval.bind fun d => (ringIdealKeyGen F d m).bind (winWord d)) true ≤
      (ringForkAuxFactor isAOS m Q : ENNReal) * (first.bind fun s =>
        ((OracleComp.interpret OracleComp.countingUniform (algProg s)).run 0).bind fun run =>
          PMF.pure (OracleComp.validIndex Q run.2
            (OracleComp.forkNamedPosition run)).isSome) true +
        ((err Q m n (w n) + (2 ^ w n : ℝ≥0)⁻¹ +
          (m : ℝ≥0) * (2 ^ w n : ℝ≥0)⁻¹ : ℝ≥0) : ENNReal) := by
    rw [hbind, PMF.bind_apply, PMF.bind_apply]
    have hterm : ∀ d, (setup n).eval d * ((ringIdealKeyGen F d m).bind (winWord d)) true ≤
        (setup n).eval d * ((ringForkAuxFactor isAOS m Q : ENNReal) * _ + _) := fun d => by
      by_cases hd0 : (setup n).eval d = 0
      · simp [hd0]
      · have hd : d ∈ (setup n).eval.support := by rw [PMF.mem_support_iff]; exact hd0
        exact mul_le_mul_of_nonneg_left (by
          simpa only [Q, winWord, algProg, encProd] using ringEuf_idealKeyGen_bind_le F isAOS
            signAlg verifyAlg idxFn checkFinish err machine c e keyC keyD w adv hreplay
            hIdealReplay hOnlineCheck n d m (hwq d hd) (hlen d hd)) bot_le
    refine (tsum_le_tsum hterm).trans ?_
    simp only [Q, algProg, mul_add, tsum_add, mul_left_comm ((setup n).eval _),
      ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    exact le_rfl
  refine hkg.trans ((add_le_add hforkAcc le_rfl).trans_eq ?_)
  simp only [ENNReal.coe_add]; abel

private lemma ringEuf_fixedN_le (isAOS : Bool)
    (signAlg : ℕ → F.Desc → ℕ → List (List Bool) → ℕ → List Bool → List Bool →
      WordOracleComp Unit (List Bool))
    (verifyAlg : F.Desc → ℕ → List (List Bool) → List Bool → List Bool → WordOracleComp Unit Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (extractFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) ×
      ((List Bool × List Bool) × RingForkState) → List Bool)
    (coordFn : List (List Bool) → (m : ℕ) → (ℕ × ℕ) →
      ((List Bool × List Bool) × RingForkState) →
      ((List Bool × List Bool) × RingForkState) → Option (Fin m))
    (checkFinish : F.Desc → List (List Bool) → ℕ →
      (List (List Bool × List Bool) × List (List Bool)) → List Bool → List Bool → PMF Bool)
    (err : ℕ → ℕ → ℕ → ℕ → ℝ≥0)
    {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (setup : ℕ → ProbComp F.Desc) (w ringSize : ℕ → ℕ)
    (adv : ℕ → List Bool → WordOracleComp Bool (List Bool × List Bool))
    (hreplay : ∀ (n : ℕ) (pk : List Bool), pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) (s : Store),
        ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adv n pk) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
            ProbOracleComp.runWith oracle
              (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
                (coins.take (c * (((encProd encUnary encBits) (n, pk)).length + 1) ^ e))
                ((encProd encUnary encBits) (n, pk))) s)
    (hIdealReplay : ∀ {n : ℕ} {d : F.Desc} {w0 m Q : ℕ} [NeZero m]
      (ring : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d)),
      (∀ i, ring i = sks i • F.generator d) → (∀ i, sks i ≠ 0) → 2 ^ w0 ≤ F.order d →
      ∀ (prog : WordOracleComp Bool (List Bool × List Bool)),
        ProbOracleComp.IsQueryBounded prog Q →
        let ringW := List.ofFn fun i => F.encode d (ring i)
        let skWords := List.ofFn fun i => F.encScalar d (sks i)
        ((ProbOracleComp.runWith (ringEufCmaStep F signAlg n d w0 ringW skWords) prog
            ([], [])).bind fun ((msg, sig), st) =>
          (wordCacheRunWith w0 (verifyAlg d w0 ringW msg sig) st.1).bind fun (ok, _) =>
            PMF.pure (ok && !st.2.contains msg)) true ≤
          ((ProbOracleComp.runWith (fun q s => ringForkStepSampleExp F isAOS d n w0 ringW q s)
              prog ([], [])).bind fun ((msg, sig), st) =>
            checkFinish d ringW w0 st msg sig) true + (err Q m n w0 : ENNReal))
    (hOnlineCheck : ∀ (n : ℕ) (d : F.Desc) (ringW : List (List Bool)), 0 < ringW.length →
      ∀ (items : List RingSimRaw) (coins : List Bool)
        (ans : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n)),
        let Q := savedCoinBudget c e keyC keyD n
        let raw := ROMSignature.savedWordReplay machine
          (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
          c e keyC keyD (n, encProd F.encDesc (encList encBits) (d, ringW), coins)
        let rw := OracleComp.runWithAnswers (fun _ : Fin (w n) => false)
          ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) isAOS items) raw).run
            ringForkInitState) (List.ofFn ans)
        (checkFinish d ringW (w n) (rw.1.2.table, rw.1.2.log) rw.1.1.1 rw.1.1.2) true ≤
          (ringForkAuxFactor isAOS ringW.length Q : ENNReal) *
            ((ProbComp.eval (ringForkAuxSample ringW.length Q isAOS)).bind fun aux =>
              PMF.pure (OracleComp.validIndex Q rw.2.length
                (idxFn (d, ringW, w n, aux, rw.1))).isSome) true +
            (2 ^ w n : ENNReal)⁻¹)
    (n : ℕ) [NeZero (ringSize n)]
    (hcoord : ∀ d ∈ (ProbComp.eval (setup n)).support,
      ∀ (ringW : List (List Bool)) (items : List RingSimRaw) (coins : List Bool) (aux : ℕ × ℕ)
        (h1 h2 : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n))
        (j : Fin (savedCoinBudget c e keyC keyD n))
        (rw1 rw2 : (Option ℕ × ((List Bool × List Bool) × RingForkState)) × List (List Bool)),
        (∃ ring : Fin (ringSize n) → F.Carrier d,
          ringW = List.ofFn fun i => F.encode d (ring i)) →
        Forking.onTapes (OracleComp.forkingAlgorithm (fun _ => false)
          (savedCoinBudget c e keyC keyD n)
          (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))
          (d, ringW, items, coins, aux) h1 h2 = some (j, rw1, rw2) →
        (coordFn ringW (ringSize n) aux rw1.1.2 rw2.1.2).isSome = true)
    (hExt : ∀ d ∈ (ProbComp.eval (setup n)).support,
      ∀ (α : ZMod (F.order d)) (jStar : Fin (ringSize n))
        (skRest : Fin (ringSize n) → ZMod (F.order d))
        (items : List RingSimRaw) (coins : List Bool) (aux : ℕ × ℕ)
        (h1 h2 : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n))
        (j : Fin (savedCoinBudget c e keyC keyD n))
        (rw1 rw2 : (Option ℕ × ((List Bool × List Bool) × RingForkState)) × List (List Bool)),
        let ringW := embedDL F (α • F.generator d) jStar skRest
        Forking.onTapes (OracleComp.forkingAlgorithm (fun _ => false)
          (savedCoinBudget c e keyC keyD n)
          (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))
          (d, ringW, items, coins, aux) h1 h2 = some (j, rw1, rw2) →
        coordFn ringW (ringSize n) aux rw1.1.2 rw2.1.2 = some jStar →
        extractFn (d, ringW, w n, aux, rw1.1.2, rw2.1.2) = F.encScalar d α)
    (hwq : ∀ d ∈ (setup n).eval.support, 2 ^ w n ≤ F.order d)
    (hlen : ∀ d ∈ (setup n).eval.support, ∀ keys ∈ (ringIdealKeyGen F d (ringSize n)).support,
      (encProd F.encDesc (encList encBits) (d, keys.1)).length ≤ keyC * (n + 1) ^ keyD) :
    let m := ringSize n
    let Q := savedCoinBudget c e keyC keyD n
    let K := ringForkAuxFactor isAOS m Q
    let dlProb := (F.discreteLogGame (fun k => (setup k).eval)
      (ringForkAdversary F machine c e keyC keyD w ringSize isAOS idxFn extractFn)
      n).succProbability
    ((ringEufCmaGame F signAlg verifyAlg setup w ringSize adv n) true).toReal ≤
      (K : ℝ) * ((Q : ℝ) / (2 ^ w n : ℝ) +
        Real.sqrt ((Q : ℝ) * ((m : ℝ) * (2 * (dlProb : ℝ) + (m : ℝ) * (1 / 2 ^ n : ℝ))))) +
        ((m : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) + err Q m n (w n) + (2 ^ w n : ℝ≥0)⁻¹ +
          (m : ℝ≥0) * (2 ^ w n : ℝ≥0)⁻¹ : ℝ≥0) := by
  intro m Q K dlProb
  let first := (setup n).eval.bind fun d => (ringIdealKeyGen F d m).bind fun keys =>
    (ProbComp.eval (ringForkAuxSample m Q isAOS)).bind fun aux =>
      (ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d m (w n)))).bind fun items =>
        PMF.map (fun coins => (d, keys.1, items, coins, aux)) (BitString.uniformList Q)
  let algProg := ringForkProgram F machine c e keyC keyD w isAOS idxFn n
  let ε : ℝ≥0 := (m : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) + err Q m n (w n) + (2 ^ w n : ℝ≥0)⁻¹ +
    (m : ℝ≥0) * (2 ^ w n : ℝ≥0)⁻¹
  have hp := ringEuf_fixedN_acc_le F isAOS signAlg verifyAlg idxFn checkFinish err machine c e
    keyC keyD setup w ringSize adv hreplay hIdealReplay hOnlineCheck n hwq hlen
  have hKpos : 0 < K := by
    have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have hq0 : 0 < max Q 1 := lt_of_lt_of_le Nat.zero_lt_one (le_max_right Q 1)
    cases isAOS
    · simp only [K, ringForkAuxFactor]; exact Nat.one_pos
    · simp only [K, ringForkAuxFactor]; exact mul_pos (mul_pos (by decide) hm0) hq0
  have hKne : (K : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hKpos.ne'
  have hp' : ((K : ENNReal)⁻¹ *
        (ringEufCmaGame F signAlg verifyAlg setup w ringSize adv n) true) ≤
      (first.bind fun s => ((OracleComp.interpret OracleComp.countingUniform (algProg s)).run
        0).bind fun run => PMF.pure (OracleComp.validIndex Q run.2
        (OracleComp.forkNamedPosition run)).isSome) true + ((K : ENNReal)⁻¹ * (ε : ENNReal)) := by
    calc ((K : ENNReal)⁻¹ * _)
        ≤ (K : ENNReal)⁻¹ * ((K : ENNReal) * _ + (ε : ENNReal)) :=
          mul_le_mul_of_nonneg_left hp bot_le
      _ = ((K : ENNReal)⁻¹ * (K : ENNReal)) * _ + (K : ENNReal)⁻¹ * (ε : ENNReal) := by
          rw [mul_add, mul_assoc]
      _ = _ := by rw [ENNReal.inv_mul_cancel hKne (ENNReal.natCast_ne_top K), one_mul]
  let succ : ENNReal :=
    (m : ENNReal) * ((2 : ENNReal) * (dlProb : ENNReal) + (m : ENNReal) * (1 / 2 ^ n : ℝ≥0))
  have hfork : (Forking.fork first (OracleComp.forkingAlgorithm (fun _ => false) Q algProg)).map
      Option.isSome true ≤ succ :=
    (ringFork_fork_le_idealDL F machine c e keyC keyD w ringSize isAOS idxFn extractFn
      coordFn setup n inferInstance hcoord hExt).trans
      (mul_le_mul_of_nonneg_left
        (ringFork_idealDL_le_dl F machine c e keyC keyD w ringSize isAOS idxFn extractFn setup n
          inferInstance) bot_le)
  have hreal := OracleComp.toReal_le_add_sqrt_fork_of_le first algProg (fun _ => false)
    (fun s => isQueryBounded_ringForkProgram F machine c e keyC keyD w isAOS idxFn n s)
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hKne) ENNReal.coe_ne_top) hp' hfork
    (by simp [succ, ENNReal.mul_ne_top])
  have hmul := mul_le_mul_of_nonneg_left hreal (Nat.cast_nonneg K)
  have hL : (K : ℝ) * ((K : ENNReal)⁻¹ *
      (ringEufCmaGame F signAlg verifyAlg setup w ringSize adv n) true).toReal =
      ((ringEufCmaGame F signAlg verifyAlg setup w ringSize adv n) true).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hKpos.ne'), one_mul]
  have hR : (K : ℝ) * ((K : ENNReal)⁻¹ * (ε : ENNReal)).toReal = (ε : ℝ) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.coe_toReal,
      ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hKpos.ne'), one_mul]
  have hcard : (Fintype.card (BitString (w n)) : ℝ) = (2 ^ w n : ℝ) := by simp [Fintype.card_pi]
  have hsuccReal : succ.toReal =
      (m : ℝ) * (2 * (dlProb : ℝ) + (m : ℝ) * (1 / 2 ^ n : ℝ)) := by
    simp [succ, dlProb, ENNReal.toReal_mul, ENNReal.toReal_add, ENNReal.mul_ne_top]
  rw [hL, mul_add, mul_add, hR] at hmul
  simpa [Q, ε, hcard, hsuccReal, mul_add, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast,
    NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_div, NNReal.coe_one,
    one_div] using hmul

lemma negligible_poly_mul {p : ℕ → ℕ} {ε : ℕ → ℝ≥0}
    (hp : PolynomiallyBounded p) (hε : Negligible ε) :
    Negligible (fun n => (p n : ℝ≥0) * ε n) := by
  simpa only [mul_comm] using hε.polynomiallyBounded_mul hp

private lemma ringEufCma_ub_negligible {Q m w : ℕ → ℕ} {dlProb : ℕ → ℝ≥0}
    {err : ℕ → ℕ → ℕ → ℕ → ℝ≥0} (isAOS : Bool)
    (hqPoly : PolynomiallyBounded Q) (hmPoly : PolynomiallyBounded m)
    (hdlNeg : Negligible dlProb)
    (herrNeg : Negligible (fun n => err (Q n) (m n) n (w n))) :
    Negligible (fun n =>
      (ringForkAuxFactor isAOS (m n) (Q n) : ℝ≥0) *
        ((Q n : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) +
          NNReal.sqrt ((Q n : ℝ≥0) * ((m n : ℝ≥0) *
            (2 * dlProb n + (m n : ℝ≥0) * (1 / 2 ^ n : ℝ≥0))))) +
        ((m n : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) + err (Q n) (m n) n (w n) +
          (1 / 2 ^ n : ℝ≥0) + (m n : ℝ≥0) * (1 / 2 ^ n : ℝ≥0))) := by
  have hpow : Negligible (fun n => (1 / 2 ^ n : ℝ≥0)) := by
    simpa [one_div, inv_pow] using negligible_geometric (show (1 / 2 : ℝ≥0) < 1 by norm_num)
  have hKPoly : PolynomiallyBounded (fun n => ringForkAuxFactor isAOS (m n) (Q n)) := by
    cases isAOS with
    | false => simpa [ringForkAuxFactor] using PolynomiallyBounded.const 1
    | true =>
      refine (((PolynomiallyBounded.const 4).mul hmPoly).mul
          (hqPoly.add (PolynomiallyBounded.const 1))).mono_of_le fun n => ?_
      have hmax : max (Q n) 1 ≤ Q n + 1 := max_le (Nat.le_succ _) (Nat.le_add_left _ _)
      simpa [ringForkAuxFactor, mul_assoc] using Nat.mul_le_mul_left (4 * m n) hmax
  have hqPow := negligible_poly_mul hqPoly hpow
  have hrPow := negligible_poly_mul hmPoly hpow
  have hdl2 := (hdlNeg.const_mul 2).add hrPow
  have hrad := negligible_poly_mul hqPoly (negligible_poly_mul hmPoly hdl2)
  have hmain := negligible_poly_mul hKPoly (hqPow.add hrad.sqrt)
  exact hmain.add (((hrPow.add herrNeg).add hpow).add hrPow)

/-- Shared discrete-logarithm reduction bridge proving fixed-ring word-ROM `RingEUFCMA` for either
CDS-style (`isAOS = false`) or homogeneous Schnorr AOS (`isAOS = true`) ring signatures from an
executable fork-index selector, secret-key extractor, hybrid bound, and online finish check. -/
lemma ringEufCma_of_discreteLog_bridge
    {setup : ℕ → ProbComp F.Desc} (hsetup : IsPPT F.encDesc (fun n _ => setup n))
    (hDL : F.DiscreteLog (fun n => (setup n).eval))
    {w ringSize : ℕ → ℕ}
    (hwComp : ComputableInPolyTime w encUnary encUnary)
    (hringComp : ComputableInPolyTime ringSize encUnary encUnary)
    (hringPos : ∀ n, 0 < ringSize n) (hw : ∀ n, n ≤ w n)
    (hwq : ∀ n, ∀ d ∈ (setup n).eval.support, 2 ^ (w n) ≤ F.order d)
    (isAOS : Bool)
    (signAlg : ℕ → F.Desc → ℕ → List (List Bool) → ℕ → List Bool → List Bool →
      WordOracleComp Unit (List Bool))
    (verifyAlg : F.Desc → ℕ → List (List Bool) → List Bool → List Bool → WordOracleComp Unit Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (extractFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) ×
      ((List Bool × List Bool) × RingForkState) → List Bool)
    (coordFn : List (List Bool) → (m : ℕ) → (ℕ × ℕ) →
      ((List Bool × List Bool) × RingForkState) →
      ((List Bool × List Bool) × RingForkState) → Option (Fin m))
    (checkFinish : F.Desc → List (List Bool) → ℕ →
      (List (List Bool × List Bool) × List (List Bool)) → List Bool → List Bool → PMF Bool)
    (err : ℕ → ℕ → ℕ → ℕ → ℝ≥0)
    (hidxComp : ComputableInPolyTime idxFn (encRingForkIdxIn F) (encOption encUnary))
    (hExtComp : ComputableInPolyTime extractFn
      (encProd F.encDesc (encProd (encList encBits) (encProd encNat
        (encProd (encProd encUnary encUnary)
          (encProd encRingForkOut encRingForkOut)))))
      encBits)
    (herrNeg : ∀ Q m : ℕ → ℕ, PolynomiallyBounded Q → PolynomiallyBounded m →
      Negligible (fun n => err (Q n) (m n) n (w n)))
    (hIdealReplay : ∀ {n : ℕ} {d : F.Desc} {w0 m Q : ℕ} [NeZero m]
      (ring : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d)),
      (∀ i, ring i = sks i • F.generator d) → (∀ i, sks i ≠ 0) → 2 ^ w0 ≤ F.order d →
      ∀ (prog : WordOracleComp Bool (List Bool × List Bool)),
        ProbOracleComp.IsQueryBounded prog Q →
        let ringW := List.ofFn fun i => F.encode d (ring i)
        let skWords := List.ofFn fun i => F.encScalar d (sks i)
        ((ProbOracleComp.runWith (ringEufCmaStep F signAlg n d w0 ringW skWords) prog
            ([], [])).bind fun ((msg, sig), st) =>
          (wordCacheRunWith w0 (verifyAlg d w0 ringW msg sig) st.1).bind fun (ok, _) =>
            PMF.pure (ok && !st.2.contains msg)) true ≤
          ((ProbOracleComp.runWith (fun q s => ringForkStepSampleExp F isAOS d n w0 ringW q s)
              prog ([], [])).bind fun ((msg, sig), st) =>
            checkFinish d ringW w0 st msg sig) true + (err Q m n w0 : ENNReal))
    (hOnlineCheck : ∀ {k : ℕ} {Control : Type}
      (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
      (n : ℕ) (d : F.Desc) (ringW : List (List Bool)), 0 < ringW.length →
      ∀ (items : List RingSimRaw) (coins : List Bool)
        (ans : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n)),
        let Q := savedCoinBudget c e keyC keyD n
        let raw := ROMSignature.savedWordReplay machine
          (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
          c e keyC keyD (n, encProd F.encDesc (encList encBits) (d, ringW), coins)
        let (((rwMsg, rwSig), rwSt), rwLog) :=
          OracleComp.runWithAnswers (fun _ : Fin (w n) => false)
            ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) isAOS items) raw).run
              ringForkInitState) (List.ofFn ans)
        (checkFinish d ringW (w n) (rwSt.table, rwSt.log) rwMsg rwSig) true ≤
          (ringForkAuxFactor isAOS ringW.length Q : ENNReal) *
            ((ProbComp.eval (ringForkAuxSample ringW.length Q isAOS)).bind fun aux =>
              PMF.pure (OracleComp.validIndex Q rwLog.length
                (idxFn (d, ringW, w n, aux, ((rwMsg, rwSig), rwSt)))).isSome) true +
            (2 ^ w n : ENNReal)⁻¹)
    (hcoord : ∀ {k : ℕ} {Control : Type}
      (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
      [NeZero (ringSize n)] (d : F.Desc), d ∈ (ProbComp.eval (setup n)).support →
      ∀ (ringW : List (List Bool)) (items : List RingSimRaw) (coins : List Bool) (aux : ℕ × ℕ)
        (h1 h2 : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n))
        (j : Fin (savedCoinBudget c e keyC keyD n))
        (rw1 rw2 : (Option ℕ × ((List Bool × List Bool) × RingForkState)) × List (List Bool)),
        (∃ ring : Fin (ringSize n) → F.Carrier d,
          ringW = List.ofFn fun i => F.encode d (ring i)) →
        Forking.onTapes (OracleComp.forkingAlgorithm (fun _ => false)
          (savedCoinBudget c e keyC keyD n)
          (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))
          (d, ringW, items, coins, aux) h1 h2 = some (j, rw1, rw2) →
        let ((_, out1), _) := rw1
        let ((_, out2), _) := rw2
        (coordFn ringW (ringSize n) aux out1 out2).isSome = true)
    (hExt : ∀ {k : ℕ} {Control : Type}
      (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
      [NeZero (ringSize n)] (d : F.Desc), d ∈ (ProbComp.eval (setup n)).support →
      ∀ (α : ZMod (F.order d)) (jStar : Fin (ringSize n))
        (skRest : Fin (ringSize n) → ZMod (F.order d))
        (items : List RingSimRaw) (coins : List Bool) (aux : ℕ × ℕ)
        (h1 h2 : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n))
        (j : Fin (savedCoinBudget c e keyC keyD n))
        (rw1 rw2 : (Option ℕ × ((List Bool × List Bool) × RingForkState)) × List (List Bool)),
        let ringW := embedDL F (α • F.generator d) jStar skRest
        Forking.onTapes (OracleComp.forkingAlgorithm (fun _ => false)
          (savedCoinBudget c e keyC keyD n)
          (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))
          (d, ringW, items, coins, aux) h1 h2 = some (j, rw1, rw2) →
        let ((_, out1), _) := rw1
        let ((_, out2), _) := rw2
        coordFn ringW (ringSize n) aux out1 out2 = some jStar →
        extractFn (d, ringW, w n, aux, out1, out2) = F.encScalar d α) :
    RingEUFCMA F signAlg verifyAlg setup w ringSize := by
  refine Game.Indistinguishable.of_negligible_succProbability fun adv hadv => ?_
  have hsetupLen : ∃ c₀ e₀, ∀ n, ∀ d ∈ (setup n).eval.support,
      (F.encDesc d).length ≤ c₀ * (n + 1) ^ e₀ := by
    obtain ⟨c₀, e₀, hlen⟩ := hsetup.on.length_le
    refine ⟨c₀ * 3 ^ e₀, e₀, fun n d hd => ?_⟩
    have h0 := hlen (n, []) d hd
    have hlenA : (encProd encUnary encBits (n, [])).length + 1 ≤ 3 * (n + 1) := by simp; omega
    exact h0.trans ((Nat.mul_le_mul_left c₀ (Nat.pow_le_pow_left hlenA e₀)).trans_eq
      (by rw [Nat.mul_pow]; ring))
  have hringBd : ∃ rC rD, ∀ n, ringSize n ≤ rC * (n + 1) ^ rD := by
    obtain ⟨rC, rD, hlen⟩ := hringComp.isPPTOn.length_le
    exact ⟨rC, rD, fun n => by simpa using hlen n (ringSize n) (by simp)⟩
  have hringPoly : PolynomiallyBounded ringSize := by
    obtain ⟨rC, rD, hr⟩ := hringBd; exact polynomiallyBounded_iff_le.mpr ⟨rC, rD, hr⟩
  obtain ⟨keyC, keyD, hkeyLen⟩ := exists_poly_length_groupRing F hsetupLen hringBd
  obtain ⟨k, Control, _, machine, c, e, _, _, hreplay⟩ :=
    hadv.exists_savedCoins_of_length_le keyC keyD
  let Q := savedCoinBudget c e keyC keyD
  let dlProb : ℕ → ℝ≥0 := fun n => (F.discreteLogGame (fun m => (setup m).eval)
    (ringForkAdversary F machine c e keyC keyD w ringSize isAOS idxFn extractFn) n).succProbability
  have hdlNeg : Negligible dlProb := hDL _ (isPPTOn_ringForkAdversary F machine c e keyC keyD
    hwComp hringComp isAOS hidxComp hExtComp)
  have hqPoly := polynomiallyBounded_savedCoinBudget c e keyC keyD
  refine negligible_of_le (ringEufCma_ub_negligible isAOS hqPoly hringPoly hdlNeg
    (herrNeg Q ringSize hqPoly hringPoly)) fun n => ?_
  have : NeZero (ringSize n) := ⟨Nat.ne_of_gt (hringPos n)⟩
  have hfix := ringEuf_fixedN_le F isAOS signAlg verifyAlg idxFn extractFn coordFn checkFinish err
    machine c e keyC keyD setup w ringSize adv hreplay hIdealReplay
    (hOnlineCheck machine c e keyC keyD) n (fun d hd => hcoord machine c e keyC keyD n d hd)
    (fun d hd => hExt machine c e keyC keyD n d hd) (hwq n)
    fun d hd keys hk => by
      obtain ⟨hk1, _, hmem⟩ := mem_support_ringIdealKeyGen F hk
      exact hkeyLen n d keys.1 hd hk1.le fun pk hpk => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hpk
        obtain ⟨a, ha, _⟩ := hmem ⟨i, hk1 ▸ hi⟩
        exact ⟨a, by simpa [List.getElem?_eq_getElem hi] using ha⟩
  have hsuccEq : ((ringEufCmaGame F signAlg verifyAlg setup w ringSize adv n).succProbability :
      ℝ) = ((ringEufCmaGame F signAlg verifyAlg setup w ringSize adv n) true).toReal :=
    (ENNReal.coe_toReal _).symm.trans
      (congrArg ENNReal.toReal (ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)))
  have hpow2 : (2 ^ n : ℝ) ≤ 2 ^ w n := by exact_mod_cast Nat.pow_le_pow_right (by omega) (hw n)
  have hinvNN : (2 ^ w n : ℝ≥0)⁻¹ ≤ (1 / 2 ^ n : ℝ≥0) :=
    NNReal.coe_le_coe.mp (by simpa [one_div] using inv_anti₀ (by positivity) hpow2)
  have h1 : (Q n : ℝ) / (2 ^ w n : ℝ) ≤ (Q n : ℝ) * (1 / 2 ^ n : ℝ) := by
    rw [div_eq_mul_inv, one_div]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow2) (Nat.cast_nonneg _)
  have hrhs : ((ringSize n : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) + err (Q n) (ringSize n) n (w n) +
      (2 ^ w n : ℝ≥0)⁻¹ + (ringSize n : ℝ≥0) * (2 ^ w n : ℝ≥0)⁻¹ : ℝ≥0) ≤
      ((ringSize n : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) + err (Q n) (ringSize n) n (w n) +
        (1 / 2 ^ n : ℝ≥0) + (ringSize n : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) :=
    add_le_add (add_le_add le_rfl hinvNN) (mul_le_mul_of_nonneg_left hinvNN bot_le)
  refine NNReal.coe_le_coe.mp ?_
  rw [hsuccEq]
  refine hfix.trans ?_
  push_cast
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) (Nat.cast_nonneg _))
    (NNReal.coe_le_coe.mpr hrhs)

end RingForkBridge

end Cslib.Crypto.Protocols.AOSRingSig
