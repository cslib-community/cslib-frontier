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
public import CslibFrontier.Computability.Probabilistic.BoundedUniform
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT

/-!
# Executable Word-Level Forking Simulation Runner for Ring Signatures

This module provides the deterministic forkable oracle runner (`RingForkState`,
`ringForkStepPure`, `ringForkRun`), raw `BitString` forking wrapper (`ringForkProgram`), shared
simulation samplers (`sampleRingSimRaw`, `ringForkAuxSample`, `ringForkStepSampleExp`), and uniform
strict-PPT certificate `isPPTOn_ringForkRun`.

## Main definitions

* `Cslib.Crypto.Protocols.AOSRingSig.RingForkBanks`,
  `Cslib.Crypto.Protocols.AOSRingSig.RingForkState`: simulator banks and runner state.
* `Cslib.Crypto.Protocols.AOSRingSig.ringForkStepPure`,
  `Cslib.Crypto.Protocols.AOSRingSig.ringForkRun`,
  `Cslib.Crypto.Protocols.AOSRingSig.ringForkProgram`: deterministic oracle step, runner, and
  raw `BitString` forking wrapper.
* `Cslib.Crypto.Protocols.AOSRingSig.sampleRingSimRaw`,
  `Cslib.Crypto.Protocols.AOSRingSig.ringForkAuxSample`,
  `Cslib.Crypto.Protocols.AOSRingSig.ringForkAuxFactor`,
  `Cslib.Crypto.Protocols.AOSRingSig.ringForkStepSampleExp`: shared signing/coordinate samplers.

## Main results

* `Cslib.Crypto.Protocols.AOSRingSig.isPPTOn_ringForkRun`: uniform strict-PPT certificate.
* `Cslib.Crypto.Protocols.AOSRingSig.exists_poly_length_groupRing`: polynomial length bound for
  group and ring inputs.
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

@[fun_prop]
theorem computableInPolyTime_bitsTake :
    ComputableInPolyTime (fun p : ℕ × List Bool => p.2.take p.1)
      (encProd encNat encBits) encBits := by
  have hlen : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.length)
      (encProd encNat encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd _ _)
  have hmin := ComputableInPolyTime.bitsTakeWithInput (by fun_prop :
      ComputableInPolyTime (fun p : ℕ × List Bool => p.2) (encProd encNat encBits) encBits)
    (ComputableInPolyTime.binary_min_unary' hlen (ComputableInPolyTime.fst _ _))
  exact hmin.of_enc_eq fun p => congrArg encBits (by simp only [List.take_eq_take_iff]; omega)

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
    ComputableInPolyTime (fun a => ((raw a).hs.getD 0 []).take (width a))
      encIn encBits := by
  have hhs : ComputableInPolyTime (fun a => (raw a).hs.getD 0 []) encIn encBits :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (ComputableInPolyTime.const 0) []
  exact (computableInPolyTime_bitsTake).comp (hw.prod hhs)

private theorem computableInPolyTime_cdsSimCPi {γ : Type} {encIn : γ ↪ List Bool}
    {q width signer : γ → ℕ} {raw : γ → RingSimRaw}
    (hq : ComputableInPolyTime q encIn encNat)
    (hw : ComputableInPolyTime width encIn encNat)
    (hsig : ComputableInPolyTime signer encIn encNat)
    (hraw : ComputableInPolyTime raw encIn encRingSimRaw) :
    ComputableInPolyTime (fun a =>
        (ofBits (((raw a).hs.getD 0 []).take (width a)) + q a -
          cdsOtherSum (q a) (signer a) (raw a).cs % q a) % q a)
      encIn encNat := by
  have hof : ComputableInPolyTime
      (fun a => ofBits (((raw a).hs.getD 0 []).take (width a))) encIn encNat :=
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
  let hBits := (raw.hs.getD 0 []).take width
  let cPi := (ofBits hBits + q - cdsOtherSum q signer raw.cs % q) % q
  ringW.zipIdx.map fun (pk, i) =>
    let s := raw.ss.getD i 0 % q
    let c := if i == signer then cPi else raw.cs.getD i 0 % q
    F.add (d, F.smul (d, s, gW), F.smul (d, (q - c % q) % q, pk))

/-- Simulated challenge words for a single CDS signing query. -/
def cdsSimChals (d : F.Desc) (ringW : List (List Bool)) (width signer : ℕ)
    (raw : RingSimRaw) : List (List Bool) :=
  let q := F.order d
  let hBits := (raw.hs.getD 0 []).take width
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
  let hBits := (raw.hs.getD 0 []).take width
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
  let c := ofBits ((raw.hs[(i + m - 1) % m]?.getD []).take width) % q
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
  have hhs_prev := computableInPolyTime_bitsTake.comp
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
  let c0 := (raw.hs[m - 1]?.getD []).take width
  let resps := cdsSimResps F d ringW raw
  let updates := ringW.zipIdx.reverse.map fun (_, offset) =>
    let e := aosSimPoint F d ringW width signer raw offset
    let i := (signer + offset) % m
    (encRingHashInput ⟨ringW, msg, e⟩, (raw.hs[i]?.getD []).take width)
  (updates, encAOSRingSigWord ⟨c0, resps⟩)

private theorem computableInPolyTime_aosSimUpdates :
    ComputableInPolyTime (fun a : CDSSimInput F => a.2.1.zipIdx.reverse.map fun (_, offset) =>
      let m := a.2.1.length
      let e := aosSimPoint F a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.2 offset
      let i := (a.2.2.2.1 + offset) % m
      (encRingHashInput ⟨a.2.1, a.2.2.2.2.1, e⟩,
        (a.2.2.2.2.2.hs[i]?.getD []).take a.2.2.1))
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
  have hhs_i := computableInPolyTime_bitsTake.comp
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
      (a.2.2.2.2.2.hs[a.2.1.length - 1]?.getD []).take a.2.2.1)
      (encCDSSimInput F) encBits := by
    have hidx := ComputableInPolyTime.binary_sub' hm0 (ComputableInPolyTime.const 1)
    have hhsA : ComputableInPolyTime (fun a : CDSSimInput F => a.2.2.2.2.2.hs)
        (encCDSSimInput F) (encList encBits) := by fun_prop
    have hget := ComputableInPolyTime.optionGetDWithInput
      (ComputableInPolyTime.listGetElem?_binary_with hhsA hidx)
      (ComputableInPolyTime.const [])
    have hwA : ComputableInPolyTime (fun a : CDSSimInput F => a.2.2.1)
        (encCDSSimInput F) encNat := by fun_prop
    exact computableInPolyTime_bitsTake.comp (hwA.prod hget)
  have hword : ComputableInPolyTime (fun a : CDSSimInput F =>
      AOSRingSigWord.mk
        ((a.2.2.2.2.2.hs[a.2.1.length - 1]?.getD []).take a.2.2.1)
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
      (let ans := (banks.answers.getD st.count []).take banks.width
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
        (let ans := (p.1.2.answers.getD p.2.2.count []).take p.1.2.width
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
  have hans := computableInPolyTime_bitsTake.comp
    (hw.prod (ComputableInPolyTime.listGetDWithInput hansL hcnt []))
  have hmiss : ComputableInPolyTime (fun p : ForkStepInput F =>
      let ans := (p.1.2.answers.getD p.2.2.count []).take p.1.2.width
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
  obtain ⟨C1, D1, hC1⟩ := (computableInPolyTime_cdsSimBuild F).polyBounded_length.exists_le
  obtain ⟨C2, D2, hC2⟩ := (computableInPolyTime_aosSimBuild F).polyBounded_length.exists_le
  refine ⟨max C1 C2, max D1 D2, fun d ringW width signer msg raw => ?_⟩
  let x : CDSSimInput F := (d, ringW, width, signer, msg, raw)
  have h1 := hC1 x
  have h2 := hC2 x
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

private lemma mem_table_take_le (d : F.Desc) (ringW : List (List Bool))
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
    have h1 : ((raw.hs.getD 0 []).take width).length ≤ (raw.hs.getD 0 []).length := by simp
    have h2 := list_getD_length_le_encList encBits raw.hs 0 []
    simp only [encBits_apply, List.length_nil, add_zero] at h2
    have hhs : (encList encBits raw.hs).length ≤ (encRingSimRaw raw).length := by
      enc_len [encRingSimRaw_apply]
    omega
  | true =>
    simp only [↓reduceIte, aosSimBuild, List.mem_map] at he
    rcases he with ⟨⟨_, offset⟩, _, hEq⟩
    let idx := (signer + offset) % ringW.length
    have h1 : ((raw.hs[idx]?.getD []).take width).length ≤ (raw.hs[idx]?.getD []).length := by
      simp
    have h2 : (raw.hs[idx]?.getD []).length ≤ (encList encBits raw.hs).length := by
      have hg := list_getD_length_le_encList encBits raw.hs idx []
      rw [List.getD_eq_getElem?_getD] at hg
      simpa only [encBits_apply, List.length_nil, add_zero] using hg
    have hhs : (encList encBits raw.hs).length ≤ (encRingSimRaw raw).length := by
      enc_len [encRingSimRaw_apply]
    have hrw : e.2 = (raw.hs[idx]?.getD []).take width := congrArg Prod.snd hEq.symm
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
    let ans := rawAns.take caller.2.banks.width
    have hans1 : ans.length ≤ rawAns.length := by simp [ans]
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
  · have hval := mem_table_take_le F caller.1 caller.2.banks.ringW
      caller.2.banks.width q.signer q.msg raw caller.2.banks.isAOS he
    cases hget : caller.2.banks.items[st.used]? with
    | none =>
      have hdef : raw = default := by simp [raw, List.getD_eq_getElem?_getD, hget]
      dsimp only [simOut] at he
      rw [hdef] at he
      cases hA : caller.2.banks.isAOS with
      | false =>
        simp only [hA, Bool.false_eq_true, ↓reduceIte, cdsSimBuild, List.mem_singleton] at he
        have hrw : e.2 =
            ((default : RingSimRaw).hs.getD 0 []).take caller.2.banks.width :=
          congrArg Prod.snd he
        have hdhs : (default : RingSimRaw).hs = [] := rfl
        simp [hrw, hdhs]
      | true =>
        simp only [hA, ↓reduceIte, aosSimBuild, List.mem_map] at he
        rcases he with ⟨⟨_, offset⟩, _, hEq⟩
        have hrw : e.2 = ((default : RingSimRaw).hs[
            (q.signer + offset) % caller.2.banks.ringW.length]?.getD []).take
              caller.2.banks.width :=
          congrArg Prod.snd hEq.symm
        have hdhs : (default : RingSimRaw).hs = [] := rfl
        simp [hrw, hdhs]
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

/-- StateT probabilistic oracle handler executing `ringForkStepPure`. -/
abbrev ringForkProbHandler (d : F.Desc) (banks : RingForkBanks)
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
      let ((resOut, stOut), tr) := OracleComp.runWithAnswers defaultAns
        ((OracleComp.interpret (ringForkOracleStep F d ringW width isAOS items) (cont a)).run st')
        (answers.drop st'.count)
      ProbComp.eval ((OracleComp.interpret
          (ringForkProbHandler F d ⟨ringW, width, isAOS, items, answers.map List.ofFn⟩)
          (cont a)).run st') = PMF.pure (resOut, stOut) ∧
        stOut.count = st'.count + tr.length ∧ tr.length ≤ n ∧
        stOut.roKeys = tr.reverse ++ st'.roKeys)
    (hcntLe : st.count + 1 + n ≤ answers.length) :
    let prog := OracleComp.query (spec := ROMSignature.RawWordSpec) (true, word) >>= cont
    let ((resOut, stOut), tr) := OracleComp.runWithAnswers defaultAns
      ((OracleComp.interpret (ringForkOracleStep F d ringW width isAOS items) prog).run st)
      (answers.drop st.count)
    ProbComp.eval ((OracleComp.interpret
        (ringForkProbHandler F d ⟨ringW, width, isAOS, items, answers.map List.ofFn⟩)
        prog).run st) = PMF.pure (resOut, stOut) ∧
      stOut.count = st.count + tr.length ∧ tr.length ≤ n + 1 ∧
      stOut.roKeys = tr.reverse ++ st.roKeys := by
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
  have htake : (List.ofFn a0).take width = List.ofFn a0 :=
    List.take_of_length_le (by simp)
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
  obtain ⟨heval, hrest⟩ := ih (List.ofFn a0) st' (by dsimp [st']; exact hcntLe)
  rcases hrun : OracleComp.runWithAnswers defaultAns
      ((OracleComp.interpret (ringForkOracleStep F d ringW width isAOS items)
        (cont (List.ofFn a0))).run st') (answers.drop st'.count) with ⟨⟨resOut, stOut⟩, tr⟩
  rw [hrun] at heval hrest
  dsimp only [st'] at hrest
  obtain ⟨hcnt, hlen, hro⟩ := hrest
  refine ⟨?_, ?_⟩
  · simpa only [interp_norm, pmf_norm, hstep1, hstep2, bind_assoc, pure_bind, hdrop, hdrop1,
      OracleComp.runWithAnswers_query_bind, hrun, st'] using heval
  · simpa only [interp_norm, hstep1, bind_assoc, pure_bind, OracleComp.runWithAnswers_query_bind,
      hdrop, hdrop1, hrun, st', List.length_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append] using ⟨by omega, by omega, hro⟩

/-- Relates `OracleComp.runWithAnswers` of `ringForkOracleStep` with `ProbComp.eval` of
`ringForkProbHandler` over the same answer list. -/
theorem runWithAnswers_ringForkStepPure_eq {α : Type} (d : F.Desc)
    (ringW : List (List Bool)) (width : ℕ) (isAOS : Bool) (items : List RingSimRaw)
    (answers : List (BitString width)) (defaultAns : BitString width)
    {prog : OracleComp ROMSignature.RawWordSpec α} {k : ℕ} (hk : prog.IsQueryBounded k)
    (st : RingForkState) (hcount : st.count + k ≤ answers.length) :
    let ((resOut, stOut), tr) := OracleComp.runWithAnswers defaultAns
      ((OracleComp.interpret (ringForkOracleStep F d ringW width isAOS items) prog).run st)
      (answers.drop st.count)
    ProbComp.eval ((OracleComp.interpret
        (ringForkProbHandler F d ⟨ringW, width, isAOS, items, answers.map List.ofFn⟩)
        prog).run st) = PMF.pure (resOut, stOut) ∧
      stOut.count = st.count + tr.length ∧
      tr.length ≤ k ∧
      stOut.roKeys = tr.reverse ++ st.roKeys := by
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
      obtain ⟨heval, hrest⟩ := ih res.1 res.2 (by rw [hcntEq]; omega)
      dsimp only [res] at heval hrest
      rcases hrun : OracleComp.runWithAnswers defaultAns
          ((OracleComp.interpret (ringForkOracleStep F d ringW width isAOS items)
            (cont res.1)).run res.2) (answers.drop res.2.count) with ⟨⟨resOut, stOut⟩, tr⟩
      rw [hrun] at heval hrest
      dsimp only [res] at hrun
      rw [hcntEq] at hrun
      obtain ⟨hcnt, hlen, hro⟩ := hrest
      refine ⟨?_, ?_⟩
      · simpa only [interp_norm, pmf_norm, hstep1, hstep2, OracleComp.runWithAnswers_bind,
          OracleComp.runWithAnswers_pure, List.length_nil, List.drop_zero, hrun] using heval
      · simp only [interp_norm, hstep1, OracleComp.runWithAnswers_bind,
          OracleComp.runWithAnswers_pure, List.drop_zero, List.length_nil, List.nil_append,
          hrun]
        exact ⟨by simpa [hcntEq] using hcnt, hlen.trans (Nat.le_succ n),
          by simpa [hroEq] using hro⟩
    | true =>
      cases hlk : st.table.lookup word with
      | some ans =>
        have hstep1 : ((ringForkOracleStep F d ringW width isAOS items (true, word)).run st) =
            pure (ans, st) := by simp [ringForkOracleStep, StateT.run, hlk]
        have hstep2 : (ringForkProbHandler F d ⟨ringW, width, isAOS, items, answers.map List.ofFn⟩
            (true, word)).run st = pure (ans, st) := by
          simp [ringForkProbHandler, ringForkStepPure, hlk, StateT.run]
        obtain ⟨heval, hrest⟩ := ih ans st (by omega)
        rcases hrun : OracleComp.runWithAnswers defaultAns
            ((OracleComp.interpret (ringForkOracleStep F d ringW width isAOS items)
              (cont ans)).run st) (answers.drop st.count) with ⟨⟨resOut, stOut⟩, tr⟩
        rw [hrun] at heval hrest
        obtain ⟨hcnt, hlen, hro⟩ := hrest
        refine ⟨?_, ?_⟩
        · simpa only [interp_norm, pmf_norm, hstep1, hstep2, OracleComp.runWithAnswers_bind,
            OracleComp.runWithAnswers_pure, List.length_nil, List.drop_zero, hrun] using heval
        · simpa only [interp_norm, hstep1, OracleComp.runWithAnswers_bind,
            OracleComp.runWithAnswers_pure, List.drop_zero, List.length_nil, List.nil_append,
            hrun] using ⟨hcnt, hlen.trans (Nat.le_succ n), hro⟩
      | none =>
        exact runWithAnswers_ringForkStepPure_ro_none F d ringW width isAOS items answers
          defaultAns word cont st hlk (by omega) ih (by omega)

/-- Sample pre-generated randomness (`hs`, `cs`, `ss`) for one simulated ring signing query. -/
noncomputable def sampleRingSimRaw (n : ℕ) (d : F.Desc) (m width : ℕ) :
    ProbComp RingSimRaw := do
  let hs ← OracleComp.replicate m (BitString.sampleList width)
  let cs ← OracleComp.replicate m (F.sampleExp n d)
  let ss ← OracleComp.replicate m (F.sampleExp n d)
  return ⟨hs, cs, ss⟩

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

end RingForkRunner

section RingForkAux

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

end RingForkAux

section RingForkAdversary

open PrimeOrderGroupFamily Turing.MultiTapeTM Cslib.Probability Cslib.Crypto.Protocols.ROMSignature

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

/-- Polynomial upper bound on the encoded length of group and ring pairs. -/
theorem exists_poly_length_groupRing (F : PrimeOrderGroupFamily)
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


end RingForkAdversary

end Cslib.Crypto.Protocols.AOSRingSig
