/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.AOSRingSig.CDSExtract
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Languages.Probabilistic.Iteration.Add
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT

/-!
# AOS Cyclic-Chain Fork Extraction and Verification Simulation Setup

This module provides the AOS verification/fork-extraction functions (`aosVerifyPrecheckWord`,
`aosVerifyCheck`, `aosForkIdx`, `aosForkExtract`, `aosForkCoord`, `aosForkingAdversary`),
transcript extraction correctness, and online-check reduction setup for `AOSRingSig.Security`.

## Main definitions

* `Cslib.Crypto.Protocols.AOSRingSig.aosVerifyPrecheckWord`,
  `Cslib.Crypto.Protocols.AOSRingSig.aosTableStep`,
  `Cslib.Crypto.Protocols.AOSRingSig.aosWalkAt`,
  `Cslib.Crypto.Protocols.AOSRingSig.aosPointAt`,
  `Cslib.Crypto.Protocols.AOSRingSig.aosVerifyCheck`,
  `Cslib.Crypto.Protocols.AOSRingSig.aosForkIdx`,
  `Cslib.Crypto.Protocols.AOSRingSig.aosForkExtract`,
  `Cslib.Crypto.Protocols.AOSRingSig.aosForkCoord`: AOS verification and extraction helpers.
* `Cslib.Crypto.Protocols.AOSRingSig.aosForkingAdversary`: strict-PPT AOS forking reduction.

## Main results

* `Cslib.Crypto.Protocols.AOSRingSig.isPPTOn_aosForkingAdversary`: efficiency witness for
  `aosForkingAdversary`.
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

/-- Polynomial-time computability of `aosForkIdx`. -/
theorem computableInPolyTime_aosForkIdx :
    ComputableInPolyTime
      (fun (d, ringW, width, aux, out) => aosForkIdx F d ringW width aux out)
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
  exact hmain.of_enc_eq fun p => by
    rcases p with ⟨d, ringW, width, aux, out⟩
    dsimp only [aosForkIdx]
    rfl

/-- Polynomial-time computability of `aosForkExtract`. -/
theorem computableInPolyTime_aosForkExtract :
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

/-- Tape-level precondition lemma for AOS transcript extraction. -/
theorem aosFork_onTapes_prep {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w : ℕ → ℕ) (n : ℕ) (d : F.Desc) (ringW : List (List Bool))
    (items : List RingSimRaw) (coins : List Bool) (aux : ℕ × ℕ)
    (h1 h2 : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n))
    (j : Fin (savedCoinBudget c e keyC keyD n))
    (rw1 rw2 : (Option ℕ × ((List Bool × List Bool) × RingForkState)) × List (List Bool))
    (hon : Forking.onTapes (OracleComp.forkingAlgorithm (fun _ : Fin (w n) => false)
      (savedCoinBudget c e keyC keyD n)
      (ringForkProgram F machine c e keyC keyD w true
        (fun p => let (d, ringW, width, aux, out) := p; aosForkIdx F d ringW width aux out) n))
      (d, ringW, items, coins, aux) h1 h2 = some (j, rw1, rw2)) :
    let ((_, ((msg1, sig1), st1)), _) := rw1
    let ((_, ((msg2, sig2), st2)), _) := rw2
    h1 j ≠ h2 j ∧ aux.1 < ringW.length ∧
      (aosWalkAt F d (w n) ringW st1.table msg1 sig1 aux.1).2 = List.ofFn (h1 j) ∧
      (aosWalkAt F d (w n) ringW st2.table msg2 sig2 aux.1).2 = List.ofFn (h2 j) ∧
      F.schnorrRecoverCommitBits (d, ringW.getD aux.1 [], List.ofFn (h1 j),
        (decoderAOSRingSigWord.decode sig1).resps.getD aux.1 []) =
      F.schnorrRecoverCommitBits (d, ringW.getD aux.1 [], List.ofFn (h2 j),
        (decoderAOSRingSigWord.decode sig2).resps.getD aux.1 []) := by
  obtain ⟨hne, hidx1, hidx2, hrw1, hrw2, hro1, hro2, hlt1, hlt2, ⟨q, hq1, hq2⟩, htake⟩ :=
    forking_onTapes_ringForkProgram_props F machine c e keyC keyD w true
      (fun p => let (d, ringW, width, aux, out) := p; aosForkIdx F d ringW width aux out)
      n d ringW items coins aux h1 h2 j rw1 rw2 hon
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
    split <;> omega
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

/-- Correctness of AOS discrete-log witness extraction from two transcripts. -/
theorem aosFork_extract_eq {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w ringSize : ℕ → ℕ) (n : ℕ) {d : F.Desc} (hwOrd : 2 ^ w n ≤ F.order d)
    (α : ZMod (F.order d)) (jStar : Fin (ringSize n))
    (skRest : Fin (ringSize n) → ZMod (F.order d))
    (items : List RingSimRaw) (coins : List Bool) (aux : ℕ × ℕ)
    (h1 h2 : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n))
    (j : Fin (savedCoinBudget c e keyC keyD n))
    (rw1 rw2 : (Option ℕ × ((List Bool × List Bool) × RingForkState)) × List (List Bool))
    (hon : Forking.onTapes (OracleComp.forkingAlgorithm (fun _ : Fin (w n) => false)
      (savedCoinBudget c e keyC keyD n)
      (ringForkProgram F machine c e keyC keyD w true
        (fun p => let (d, ringW, width, aux, out) := p; aosForkIdx F d ringW width aux out) n))
      (d, embedDL F (α • F.generator d) jStar skRest, items, coins, aux) h1 h2 = some (j, rw1, rw2))
    (hcoord : let ((_, out1), _) := rw1
      let ((_, out2), _) := rw2
      aosForkCoord (embedDL F (α • F.generator d) jStar skRest) (ringSize n) aux out1 out2 =
        some jStar) :
    let ((_, out1), _) := rw1
    let ((_, out2), _) := rw2
    aosForkExtract F d (embedDL F (α • F.generator d) jStar skRest) (w n) aux out1 out2 =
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

/-- Pure-table verification check wrapper for the AOS online finish step. -/
noncomputable def aosCheckFinish (d : F.Desc) (ringW : List (List Bool)) (w : ℕ)
    (st : List (List Bool × List Bool) × List (List Bool)) (msg sig : List Bool) : PMF Bool :=
  PMF.pure (aosVerifyCheck F d ringW w
    { table := st.1, roKeys := [], log := st.2, count := 0, used := 0 } msg sig)

private lemma aosVerifyCheck_ignore_extra (d : F.Desc) (ringW : List (List Bool)) (w : ℕ)
    (st : RingForkState) (msg sig : List Bool) :
    aosVerifyCheck F d ringW w
        { table := st.table, roKeys := [], log := st.log, count := 0, used := 0 } msg sig =
      aosVerifyCheck F d ringW w st msg sig := rfl

/-- Online verification upper bound linking AOS table state with `aosCheckFinish`. -/
theorem aosCheckFinish_online_le {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w : ℕ → ℕ) (n : ℕ) (d : F.Desc) (ringW : List (List Bool)) (hm : 0 < ringW.length)
    (items : List RingSimRaw) (coins : List Bool)
    (ans : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n)) :
    let Q := savedCoinBudget c e keyC keyD n
    let raw := ROMSignature.savedWordReplay machine
      (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
      c e keyC keyD (n, encProd F.encDesc (encList encBits) (d, ringW), coins)
    let (((rwMsg, rwSig), rwSt), rwLog) := OracleComp.runWithAnswers (fun _ : Fin (w n) => false)
      ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) true items) raw).run
        ringForkInitState) (List.ofFn ans)
    (aosCheckFinish F d ringW (w n) (rwSt.table, rwSt.log) rwMsg rwSig) true ≤
      (ringForkAuxFactor true ringW.length Q : ENNReal) *
        ((ProbComp.eval (ringForkAuxSample ringW.length Q true)).bind fun aux =>
          PMF.pure (OracleComp.validIndex Q rwLog.length
            (aosForkIdx F d ringW (w n) aux ((rwMsg, rwSig), rwSt))).isSome) true +
        (2 ^ w n : ENNReal)⁻¹ := by
  intro Q raw
  let rw := OracleComp.runWithAnswers (fun _ : Fin (w n) => false)
    ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) true items) raw).run
      ringForkInitState) (List.ofFn ans)
  change (aosCheckFinish F d ringW (w n) (rw.1.2.table, rw.1.2.log) rw.1.1.1 rw.1.1.2) true ≤
    (ringForkAuxFactor true ringW.length Q : ENNReal) *
      ((ProbComp.eval (ringForkAuxSample ringW.length Q true)).bind fun aux =>
        PMF.pure (OracleComp.validIndex Q rw.2.length
          (aosForkIdx F d ringW (w n) aux rw.1)).isSome) true +
      (2 ^ w n : ENNReal)⁻¹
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

/-- Word-cache verification finish check for AOS EUF-CMA security. -/
noncomputable def aosVerifyFinishTable (d : F.Desc) (ringW : List (List Bool)) (w : ℕ)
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

/-- Upper bound from `aosVerifyFinishTable` to `aosCheckFinish`. -/
theorem aosEuf_finishTable_le_check {d : F.Desc} {w m : ℕ} [Fact (F.order d).Prime]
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

/-- Closeness of real AOS signing oracle steps to ideal signing steps. -/
theorem aosEufStep_real_closeTo_ideal {n : ℕ} {d : F.Desc} {w m Q : ℕ}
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

/-- Ideal AOS EUF-CMA signing oracle kernel tracking bad collisions. -/
noncomputable def aosEufIdealKernel (d : F.Desc) (w : ℕ)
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


end AOSSimulation

end AOSForking

end Cslib.Crypto.Protocols.AOSRingSig
