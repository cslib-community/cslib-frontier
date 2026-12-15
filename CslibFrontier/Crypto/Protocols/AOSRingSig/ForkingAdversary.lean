/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.AOSRingSig.ForkingRunner
import CslibFrontier.Foundations.Control.Monad.StateT
public import CslibFrontier.Computability.Probabilistic.BoundedUniform
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.PPT

/-!
# Two-Pass Word-Level Forking Adversary and Pre-Fork Bridge Lemmas

This module defines the uniform two-pass discrete-log forking adversary (`ringForkAdversary`,
`ringForkProgram`) and the pre-forking online equivalence lemmas consumed by
`AOSRingSig.Forking`.

## Main definitions

* `Cslib.Crypto.Protocols.AOSRingSig.sampleRingSimRaw`,
  `Cslib.Crypto.Protocols.AOSRingSig.embedDLWord`,
  `Cslib.Crypto.Protocols.AOSRingSig.ringForkKeySetup`,
  `Cslib.Crypto.Protocols.AOSRingSig.ringForkBanksSample`: setup and randomness samplers.
* `Cslib.Crypto.Protocols.AOSRingSig.ringForkPass1`,
  `Cslib.Crypto.Protocols.AOSRingSig.ringForkAdversary`,
  `Cslib.Crypto.Protocols.AOSRingSig.ringForkProgram`: two-pass forking reduction wrapper.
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

section RingForkAdversary

open PrimeOrderGroupFamily Turing.MultiTapeTM Cslib.Probability Cslib.Crypto.Protocols.ROMSignature

section FVar
variable (F : PrimeOrderGroupFamily)

/-- Canonical encoding of a prime-order group descriptor paired with an encoded public-key ring. -/
abbrev encGroupRing : F.Desc × List (List Bool) ↪ List Bool :=
  encProd F.encDesc (encList encBits)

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

/-- Query-count bound on `ringForkProgram` executions. -/
theorem isQueryBounded_ringForkProgram {k : ℕ} {Control : Type}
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

/-- Characterization of `ProbOracleComp.runWith` on `ringForkProgram`. -/
theorem runWithAnswers_ringForkProgram_eq {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w : ℕ → ℕ) (isAOS : Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (n : ℕ) (d : F.Desc) (ringW : List (List Bool)) (items : List RingSimRaw)
    (coins : List Bool) (aux : ℕ × ℕ)
    (defaultAns : BitString (w n)) (answers : List (BitString (w n))) :
    let inputWord := encGroupRing F (d, ringW)
    let raw := ROMSignature.savedWordReplay machine
      (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
      c e keyC keyD (n, inputWord, coins)
    let rw := OracleComp.runWithAnswers defaultAns
      ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) isAOS items) raw).run
        ringForkInitState) answers
    OracleComp.runWithAnswers defaultAns
        (ringForkProgram F machine c e keyC keyD w isAOS idxFn n
          (d, ringW, items, coins, aux)) answers =
      ((idxFn (d, ringW, w n, aux, rw.1), rw.1), rw.2) := by
  intro inputWord raw rw
  simp only [ringForkProgram, rw, raw, inputWord, OracleComp.runWithAnswers_bind,
    OracleComp.runWithAnswers_pure, List.append_nil]

/-- Replay-based equivalence for `ringEufCmaGame`. -/
theorem ringEufCma_replay_eq {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (signAlg : ℕ → F.Desc → ℕ → List (List Bool) → ℕ → List Bool → List Bool →
      FunctionOracleComp Unit (List Bool))
    (verifyAlg : F.Desc → ℕ → List (List Bool) → List Bool → List Bool →
      FunctionOracleComp Unit Bool)
    {forger : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hreplay : ∀ n pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
        ProbOracleComp.runWith oracle (encProd encBits encBits <$> forger n pk) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
            ProbOracleComp.runWith oracle
              (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
                (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
                (encProd encUnary encBits (n, pk))) s)
    (n : ℕ) (d : F.Desc) (w : ℕ) (ringW skWords : List (List Bool))
    (hlen : (encGroupRing F (d, ringW)).length ≤ keyC * (n + 1) ^ keyD) :
    (let inputWord := encGroupRing F (d, ringW)
     (ProbOracleComp.runWith (ringEufCmaStep F signAlg n d w ringW skWords)
        (forger n inputWord) ([], [])).bind fun ((msg, sigWord), cache', signedMsgs) =>
      (wordCacheRunWith w (verifyAlg d w ringW msg sigWord) cache').bind fun (ok, _) =>
        PMF.pure (ok && !signedMsgs.contains msg)) =
      ((BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
        let inputWord := encGroupRing F (d, ringW)
        let replay := ROMSignature.savedWordReplay machine
          (fun op word => ProbOracleComp.query (op, word))
          c e keyC keyD (n, inputWord, coins)
        (ProbOracleComp.runWith (ringEufCmaStep F signAlg n d w ringW skWords)
            replay ([], [])).bind fun ((msg, sigWord), cache', signedMsgs) =>
          (wordCacheRunWith w (verifyAlg d w ringW msg sigWord) cache').bind fun (ok, _) =>
            PMF.pure (ok && !signedMsgs.contains msg)) := by
  let inputWord := encGroupRing F (d, ringW)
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
  simp only [ROMSignature.savedWordReplay, ROMSignature.savedRawWordReplay, inputWord, hlen,
    ↓reduceIte]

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

/-- Distribution equality between banked and online signing replays. -/
theorem ringFork_banks_equiv_online_finish {k : ℕ} {Control : Type}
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
        c e keyC keyD (n, encGroupRing F (d, ringW), coins)
      let (((rwMsg, rwSig), rwSt), rwLog) := OracleComp.runWithAnswers defaultAns
        ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) isAOS items) raw).run
          ringForkInitState)
        (List.ofFn ans)
      finish (rwSt.table, rwSt.log) rwMsg rwSig true ≤
        (ringForkAuxFactor isAOS ringW.length Q : ENNReal) *
          ((ProbComp.eval (ringForkAuxSample ringW.length Q isAOS)).bind fun aux =>
            PMF.pure (OracleComp.validIndex Q rwLog.length
              (idxFn (d, ringW, w n, aux, ((rwMsg, rwSig), rwSt)))).isSome) true +
          (2 ^ w n : ENNReal)⁻¹) (coins : List Bool) :
    let Q := savedCoinBudget c e keyC keyD n
    let raw := ROMSignature.savedWordReplay machine
      (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
      c e keyC keyD (n, encGroupRing F (d, ringW), coins)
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

/-- Single-pass key-parameterized forking runner. -/
noncomputable def ringForkFromKey {k : ℕ} {Control : Type}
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

/-- Evaluation equation connecting `ringForkAdversary` with `ringForkFromKey`. -/
theorem eval_ringForkFromKey_eq {k : ℕ} {Control : Type}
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
                let inputWord := encGroupRing F (d, ringW)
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

/-- Success-probability bound against the ideal `PrimeOrderGroupFamily.DiscreteLog` game. -/
theorem ringFork_idealDL_le_dl {k : ℕ} {Control : Type}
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

/-- Execution characterization of `ringForkRun` under explicit RO answer arrays. -/
theorem ringFork_runWithAnswers_eval {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w : ℕ → ℕ) (isAOS : Bool) (n : ℕ) (d : F.Desc) (ringW : List (List Bool))
    (items : List RingSimRaw) (coins : List Bool)
    (ans : List (BitString (w n)))
    (out : (List Bool × List Bool) × RingForkState)
    (hout : (OracleComp.runWithAnswers (fun _ : Fin (w n) => false)
      ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) isAOS items)
        (ROMSignature.savedWordReplay machine
          (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
          c e keyC keyD (n, encGroupRing F (d, ringW), coins))).run
        ringForkInitState) ans).1 = out)
    (hlen : ans.length = savedCoinBudget c e keyC keyD n) :
    ProbComp.eval (ringForkRun F machine c e keyC keyD
      (d, ⟨n, encGroupRing F (d, ringW),
        ⟨ringW, w n, isAOS, items, ans.map List.ofFn⟩, coins⟩)) = PMF.pure out := by
  let defaultAns : BitString (w n) := fun _ => false
  let raw := ROMSignature.savedWordReplay machine
    (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
    c e keyC keyD (n, encGroupRing F (d, ringW), coins)
  have hraw : raw.IsQueryBounded (savedCoinBudget c e keyC keyD n) :=
    ROMSignature.isQueryBounded_savedWordReplay machine _
      (fun op word => OracleComp.IsCostBounded.query (op, word)) c e keyC keyD n _ _
  have hp := (runWithAnswers_ringForkStepPure_eq F d ringW (w n) isAOS items ans defaultAns
    hraw ringForkInitState (by simp [ringForkInitState, hlen])).1
  have hcnt0 : ringForkInitState.count = 0 := rfl
  rw [hcnt0, List.drop_zero] at hp
  simp only [ringForkRun, ROMSignature.interpret_sumHandler_savedWordReplay]
  rw [hp]
  exact congrArg PMF.pure (by simpa [defaultAns, raw, encGroupRing] using hout)

/-- Deterministic tape-level evaluation identity for `ringForkFromKey`. -/
theorem ringFork_onTapes_fromKey_eval {k : ℕ} {Control : Type}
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
    let inputWord := encGroupRing F (d, ringW)
    let ans1 := List.ofFn fun i : Fin Q => List.ofFn (h1 i)
    let ans2 := List.ofFn fun i : Fin Q => List.ofFn (h2 i)
    let caller1 : RingForkCallerData := ⟨n, inputWord, ⟨ringW, w n, isAOS, items, ans1⟩, coins⟩
    let ((_, out1), _) := rw1
    let ((_, out2), _) := rw2
    let j1 := (idxFn (d, ringW, w n, aux, out1)).getD 0
    let banks2 : RingForkBanks := { caller1.banks with answers := ans1.take j1 ++ ans2.drop j1 }
    ProbComp.eval (ringForkRun F machine c e keyC keyD (d, caller1)) = PMF.pure out1 ∧
      j1 = j.val ∧
      ProbComp.eval (ringForkRun F machine c e keyC keyD (d, { caller1 with banks := banks2 })) =
        PMF.pure out2 := by
  intro Q inputWord ans1 ans2 caller1
  rcases rw1 with ⟨⟨idx1, out1⟩, tr1⟩
  rcases rw2 with ⟨⟨idx2, out2⟩, tr2⟩
  change let j1 := (idxFn (d, ringW, w n, aux, out1)).getD 0
    let banks2 : RingForkBanks := { caller1.banks with answers := ans1.take j1 ++ ans2.drop j1 }
    ProbComp.eval (ringForkRun F machine c e keyC keyD (d, caller1)) = PMF.pure out1 ∧
      j1 = j.val ∧
      ProbComp.eval (ringForkRun F machine c e keyC keyD (d, { caller1 with banks := banks2 })) =
        PMF.pure out2
  intro j1 banks2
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
          (List.ofFn h1)).1 = out1 := by
        simpa only [runWithAnswers_ringForkProgram_eq] using congrArg (fun x => x.1.2) hr1
      have hr2' : (OracleComp.runWithAnswers (fun _ : Fin (w n) => false) ((OracleComp.interpret
          (ringForkOracleStep F d ringW (w n) isAOS items) (ROMSignature.savedWordReplay machine
            (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
            c e keyC keyD (n, inputWord, coins))).run ringForkInitState)
          (List.ofFn (Forking.splice j h1 h2))).1 = out2 := by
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
          (List.ofFn h1) out1 hr1' (by simp)
      · rw [show banks2 = { caller1.banks with
            answers := (List.ofFn (Forking.splice j h1 h2)).map List.ofFn }
            from by simp [banks2, hsp]]
        exact ringFork_runWithAnswers_eval F machine c e keyC keyD w isAOS n d ringW items coins
          (List.ofFn (Forking.splice j h1 h2)) out2 hr2' (by simp)


end RingForkBridge

end Cslib.Crypto.Protocols.AOSRingSig
