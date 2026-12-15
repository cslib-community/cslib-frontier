/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.AOSRingSig.CDSSecurity
public import CslibFrontier.Crypto.Protocols.AOSRingSig.AOSExtract
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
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


public section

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

section AOSSimulation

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
  | true =>
    simp only [aosEufIdealKernel, aosEufSimTblKernel, ↓reduceIte]
    cases st.1.val.1 word <;> rfl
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
    (fun (d, ringW, width, aux, out) => aosForkIdx F d ringW width aux out)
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
