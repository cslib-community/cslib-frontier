/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BBSPlusSig.Assumption
public import CslibFrontier.Crypto.Computational.Signature
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Computability.Probabilistic.Vector
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Computational.UnitSampling
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# EUF-CMA Security of Word-Level BBS+ Vector Signatures

This module defines the adaptive EUF-CMA game for the word-level BBS+ vector signature algorithms
in `CslibFrontier.Crypto.Computational.BBSPlusSig.Word`, constructs the direct standard-model
polynomial-time reduction `bbsToQSDHAdversary` to `QSDHHard`, and proves asymptotic adaptive
EUF-CMA security (`bbsVectorEufCma_of_qsdhHard`).

## Main definitions

* `Cslib.Crypto.BBSPlusSig.bbsVectorEufCmaGame`: adaptive EUF-CMA security game for word-level
  BBS+ signatures over canonical `r`-message vectors.
* `Cslib.Crypto.BBSPlusSig.bbsToQSDHAdversary`: direct uniform strict-PPT reduction turning any
  adaptive BBS+ forger into a `(q + 1)`-SDH solver via Type-1 / Type-2 guessing.

## Main results

* `Cslib.Crypto.BBSPlusSig.isPPT_bbsToQSDHAdversary`: strict-PPT witness for
  `bbsToQSDHAdversary`.
* `Cslib.Crypto.BBSPlusSig.bbsVectorEufCma_of_qsdhHard`: adaptive EUF-CMA security of word-level
  BBS+ vector signatures under `QSDHHard`.
-/

public section

namespace Cslib.Crypto.BBSPlusSig

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Adaptive EUF-CMA game for word-level BBS+ vector signatures -/

/-- Fixed-group adaptive EUF-CMA experiment for word-level BBS+ vector signatures over `r`-message
vectors in `(ZMod (P.G₀.order d)) ^ r`. -/
@[expose] noncomputable def bbsVectorEufCmaFixed (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r : ℕ) (adversary : Forger) (n : ℕ) : Game :=
  (ProbComp.eval (bbsVectorKeyGen P d r n)).bind fun (pkWord, skWord) =>
    (ProbOracleComp.runWith
      (fun req queried => ProbComp.eval
        (SignatureScheme.signingOracleOn (isMsgVector (P.G₀.order d) r)
          (bbsVectorSign P n d r) skWord req queried))
      (adversary n pkWord) []).map fun ((msgWord, sigWord), queried) =>
      isMsgVector (P.G₀.order d) r msgWord &&
        !queried.contains msgWord &&
        bbsVectorVerify P d r pkWord msgWord sigWord

/-- Asymptotic adaptive EUF-CMA security game for word-level BBS+ vector signatures relative to
group parameter setup `setup : ℕ → PMF P.G₀.Desc`. -/
@[expose] noncomputable def bbsVectorEufCmaGame (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (r : ℕ) (adversary : Forger) (n : ℕ) : Game :=
  (setup n).bind fun d => bbsVectorEufCmaFixed P d r adversary n

/-! ### Bounded list and modular scalar helpers for the reduction -/

/-- Remove the element at index `k` from `xs` (returning `xs` unchanged if `k ≥ xs.length`). -/
@[expose] def omitIdx (k : ℕ) (xs : List ℕ) : List ℕ :=
  xs.take k ++ xs.drop (k + 1)

/-- Remove indices `jStar` and `j` (assuming `j ≠ jStar`) from `xs`. -/
@[expose] def omitTwoIdx (jStar j : ℕ) (xs : List ℕ) : List ℕ :=
  let afterStar := omitIdx jStar xs
  if j < jStar then omitIdx j afterStar else omitIdx (j - 1) afterStar

/-- Modular inner product accumulator `(acc + ∑ i < k, ms[i] * ys[i]) % q`, bounded by `modPos`. -/
@[expose] def addScaledNat (q : ℕ) : ℕ → ℕ → List ℕ → List ℕ → ℕ
  | 0, acc, _, _ => modPos q acc
  | k + 1, acc, ms, ys =>
    addScaledNat q k (modPos q (acc + ms.headD 0 * ys.headD 0)) ms.tail ys.tail

private theorem computableInPolyTime_omitIdx {α : Type} {enc : α ↪ List Bool}
    {k : α → ℕ} {xs : α → List ℕ}
    (hk : ComputableInPolyTime k enc encUnary)
    (hxs : ComputableInPolyTime xs enc encNatList) :
    ComputableInPolyTime (fun x => omitIdx (k x) (xs x)) enc encNatList :=
  ((ComputableInPolyTime.listAppend encNat).comp
    ((ComputableInPolyTime.listTakeWithInput hxs hk).prod
      (ComputableInPolyTime.listDropWithInput hxs
        (ComputableInPolyTime.unary_add.comp (hk.prod (ComputableInPolyTime.const 1)))))).of_enc_eq
    fun _ => rfl

private theorem computableInPolyTime_omitTwoIdx {α : Type} {enc : α ↪ List Bool}
    {jStar j : α → ℕ} {xs : α → List ℕ}
    (hjStar : ComputableInPolyTime jStar enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary)
    (hxs : ComputableInPolyTime xs enc encNatList) :
    ComputableInPolyTime (fun x => omitTwoIdx (jStar x) (j x) (xs x)) enc encNatList := by
  have hafter := computableInPolyTime_omitIdx hjStar hxs
  have hlt : ComputableInPolyTime (fun x => decide (j x < jStar x)) enc encBool :=
    (ComputableInPolyTime.unary_lt.comp (hj.prod hjStar)).of_enc_eq fun _ => rfl
  have hpred : ComputableInPolyTime (fun x => j x - 1) enc encUnary :=
    (ComputableInPolyTime.unary_sub.comp (hj.prod (ComputableInPolyTime.const 1))).of_enc_eq
      fun _ => rfl
  exact (hlt.ite (computableInPolyTime_omitIdx hj hafter)
    (computableInPolyTime_omitIdx hpred hafter)).of_enc_eq fun x => by
      dsimp only [omitTwoIdx]
      by_cases h : j x < jStar x <;> simp [h]

private theorem computableInPolyTime_addScaledNat {α : Type} {enc : α ↪ List Bool}
    {q acc : α → ℕ} {ms ys : α → List ℕ} :
    ∀ k : ℕ,
      ComputableInPolyTime q enc encNat →
      ComputableInPolyTime acc enc encNat →
      ComputableInPolyTime ms enc encNatList →
      ComputableInPolyTime ys enc encNatList →
      ComputableInPolyTime (fun x => addScaledNat (q x) k (acc x) (ms x) (ys x)) enc encNat
  | 0, hq, hacc, _, _ => by
    have hm : ComputableInPolyTime (fun x => modPos (q x) (acc x)) enc encNat :=
      ((hq.beq (ComputableInPolyTime.const 0)).ite (ComputableInPolyTime.const 0)
        (ComputableInPolyTime.binary_mod' hacc hq)).of_enc_eq fun _ => rfl
    simpa only [addScaledNat] using hm
  | k + 1, hq, hacc, hms, hys => by
    have hm := ComputableInPolyTime.listHeadDWithInput hms (ComputableInPolyTime.const 0)
    have hy := ComputableInPolyTime.listHeadDWithInput hys (ComputableInPolyTime.const 0)
    have hsum := ComputableInPolyTime.binary_add' hacc (ComputableInPolyTime.binary_mul' hm hy)
    have hacc' : ComputableInPolyTime
        (fun x => modPos (q x) (acc x + (ms x).headD 0 * (ys x).headD 0)) enc encNat :=
      ((hq.beq (ComputableInPolyTime.const 0)).ite (ComputableInPolyTime.const 0)
        (ComputableInPolyTime.binary_mod' hsum hq)).of_enc_eq fun _ => rfl
    have hms' := (ComputableInPolyTime.listTail encNat).comp hms
    have hys' := (ComputableInPolyTime.listTail encNat).comp hys
    simpa only [addScaledNat, Function.comp_def] using
      computableInPolyTime_addScaledNat k hq hacc' hms' hys'

private theorem addScaledNat_ofFn {q : ℕ} (hq : 0 < q) :
    ∀ (k : ℕ) (acc : ZMod q) (m y : Fin k → ZMod q),
      addScaledNat q k acc.val (List.ofFn fun i => (m i).val)
          (List.ofFn fun i => (y i).val) =
        (acc + ∑ i : Fin k, m i * y i).val
  | 0, acc, _, _ => by
    have hnz : NeZero q := ⟨hq.ne'⟩
    simp only [addScaledNat, modPos_eq hq, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact Nat.mod_eq_of_lt (ZMod.val_lt acc)
  | k + 1, acc, m, y => by
    have hnz : NeZero q := ⟨hq.ne'⟩
    have hm0 : (List.ofFn fun i : Fin (k + 1) => (m i).val).headD 0 = (m 0).val := by
      rw [List.headD_eq_head?, List.ofFn_succ]; rfl
    have hy0 : (List.ofFn fun i : Fin (k + 1) => (y i).val).headD 0 = (y 0).val := by
      rw [List.headD_eq_head?, List.ofFn_succ]; rfl
    have hmT : (List.ofFn fun i : Fin (k + 1) => (m i).val).tail =
        List.ofFn fun i : Fin k => (m i.succ).val := by
      rw [List.ofFn_succ, List.tail_cons]
    have hyT : (List.ofFn fun i : Fin (k + 1) => (y i).val).tail =
        List.ofFn fun i : Fin k => (y i.succ).val := by
      rw [List.ofFn_succ, List.tail_cons]
    have hstep : modPos q (acc.val + (m 0).val * (y 0).val) = (acc + m 0 * y 0).val := by
      rw [modPos_eq hq, ZMod.val_add, ZMod.val_mul, Nat.add_mod_mod]
    simp only [addScaledNat, hm0, hy0, hmT, hyT, hstep]
    rw [addScaledNat_ofFn hq k (acc + m 0 * y 0) (fun i => m i.succ) (fun i => y i.succ),
      Fin.sum_univ_succ, add_assoc]

/-! ### Reduction environment, oracle handler, and `(q + 1)`-SDH solver -/

private structure BBSRedBase (P : PairingGroupFamily) where
  n : ℕ
  d : P.G₀.Desc
  pk₁Word : List Bool
  powerWords : List (List Bool)

private enc_structure encBBSRedBase (P : PairingGroupFamily) : BBSRedBase P where
  n : encUnary,
  d : (P.G₀.encDesc),
  pk₁Word : encBits,
  powerWords : (encList encBits)

private structure BBSRedMasks where
  bg : ℕ
  gg : ℕ
  b₀ : ℕ
  g₀Exp : ℕ

private enc_structure encBBSRedMasks : BBSRedMasks where
  bg : encNat,
  gg : encNat,
  b₀ : encNat,
  g₀Exp : encNat

private structure BBSRedVecs where
  bs : List ℕ
  gs : List ℕ
  es : List ℕ
  jStar : ℕ

private enc_structure encBBSRedVecs : BBSRedVecs where
  bs : encNatList,
  gs : encNatList,
  es : encNatList,
  jStar : encUnary

private structure BBSRedPre where
  b : Bool
  fRoots : List ℕ
  fCoeffs : List ℕ
  pkWord : List Bool

private enc_structure encBBSRedPre : BBSRedPre where
  b : encBool,
  fRoots : encNatList,
  fCoeffs : encNatList,
  pkWord : encBits

private structure BBSRedEnv (P : PairingGroupFamily) where
  base : BBSRedBase P
  masks : BBSRedMasks
  vecs : BBSRedVecs
  pre : BBSRedPre

private enc_structure encBBSRedEnv (P : PairingGroupFamily) : BBSRedEnv P where
  base : (encBBSRedBase P),
  masks : encBBSRedMasks,
  vecs : encBBSRedVecs,
  pre : encBBSRedPre

/-- Build `hWords` from aligned `r`-element prefix lists `bs` and `gs`. -/
@[expose] def mkBBSRedHWords (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (fCoeffs : List ℕ) (powerWords : List (List Bool)) :
    ℕ → List ℕ → List ℕ → List (List Bool)
  | 0, _, _ => []
  | k + 1, bs, gs =>
    let bi := bs.headD 0
    let gi := gs.headD 0
    let hW := evalPolyG₀ P d (polyMulLinearMod (P.G₀.order d) bi gi fCoeffs) powerWords
    hW :: mkBBSRedHWords P d fCoeffs powerWords k bs.tail gs.tail

private theorem computableInPolyTime_mkBBSRedHWords (P : DecodablePairingGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → P.G₀.Desc}
    {fCoeffs : α → List ℕ} {powerWords : α → List (List Bool)} {bs gs : α → List ℕ} :
    ∀ k : ℕ,
      ComputableInPolyTime d enc P.G₀.encDesc →
      ComputableInPolyTime fCoeffs enc encNatList →
      ComputableInPolyTime powerWords enc (encList encBits) →
      ComputableInPolyTime bs enc encNatList →
      ComputableInPolyTime gs enc encNatList →
      ComputableInPolyTime
        (fun x => mkBBSRedHWords P (d x) (fCoeffs x) (powerWords x) k (bs x) (gs x))
        enc (encList encBits)
  | 0, _, _, _, _, _ => by simpa [mkBBSRedHWords] using ComputableInPolyTime.const []
  | k + 1, hd, hf, hp, hbs, hgs => by
    have hq := P.G₀.computableInPolyTime_order.comp hd
    have hbi := ComputableInPolyTime.listHeadDWithInput hbs (ComputableInPolyTime.const 0)
    have hgi := ComputableInPolyTime.listHeadDWithInput hgs (ComputableInPolyTime.const 0)
    have hmul := computableInPolyTime_polyMulLinearMod hq hbi hgi hf
    have hhW := computableInPolyTime_evalPolyG₀ P hd hmul hp
    have htail := computableInPolyTime_mkBBSRedHWords P k hd hf hp
      ((ComputableInPolyTime.listTail encNat).comp hbs)
      ((ComputableInPolyTime.listTail encNat).comp hgs)
    simpa only [mkBBSRedHWords, Function.comp_def] using
      (ComputableInPolyTime.cons encBits).comp (hhW.prod htail)

private def bbsRedPrepareEnv (P : DecodablePairingGroupFamily) (r : ℕ)
    (base : BBSRedBase P.toPairingGroupFamily) (b : Bool) (jStar : ℕ)
    (exps : List ℕ) : BBSRedEnv P.toPairingGroupFamily :=
  let q := P.G₀.order base.d
  let bg := exps.headD 0 % q
  let gg := (exps.drop 1).headD 0 % q
  let b₀ := (exps.drop 2).headD 0 % q
  let g₀Exp := (exps.drop 3).headD 0 % q
  let bs := ((exps.drop 4).take r).map (· % q)
  let gs := ((exps.drop (4 + r)).take r).map (· % q)
  let qMax := base.powerWords.length - 2
  let es := ((exps.drop (4 + 2 * r)).take qMax).map (· % q)
  let fRoots := if b && (jStar < qMax) then omitIdx jStar es else es
  let fCoeffs := polyProdRootsMod q fRoots
  let g₀W := evalPolyG₀ P base.d (polyMulLinearMod q bg gg fCoeffs) base.powerWords
  let h₀W := evalPolyG₀ P base.d (polyMulLinearMod q b₀ g₀Exp fCoeffs) base.powerWords
  let hWs := mkBBSRedHWords P base.d fCoeffs base.powerWords r bs gs
  let pkWord := encPKPayload ((g₀W, h₀W, hWs), base.pk₁Word)
  ⟨base, ⟨bg, gg, b₀, g₀Exp⟩, ⟨bs, gs, es, jStar⟩, ⟨b, fRoots, fCoeffs, pkWord⟩⟩

private noncomputable def bbsRedHandlerPost (P : DecodablePairingGroupFamily) (r : ℕ)
    (env : BBSRedEnv P.toPairingGroupFamily) (j : ℕ) (mNats : List ℕ) (sRaw : ℕ)
    (state : List (ℕ × List ℕ)) : List Bool × List (ℕ × List ℕ) :=
  let d := env.base.d
  let q := P.G₀.order d
  let qMax := env.vecs.es.length
  let sNat := modPos q sRaw
  let B := modPos q (env.masks.bg + sNat * env.masks.b₀ + addScaledNat q r 0 mNats env.vecs.bs)
  let C := modPos q (env.masks.gg + sNat * env.masks.g₀Exp + addScaledNat q r 0 mNats env.vecs.gs)
  if env.pre.b && (j == env.vecs.jStar) && (env.vecs.jStar < qMax) then
    if B == 0 then ([], (0, mNats) :: state)
    else
      let invB := BinaryGcd.modInv B q
      let eNat := modPos q (C * invB)
      let hCoeffs := polyMulLinearMod q 0 B env.pre.fCoeffs
      let aWord := evalPolyG₀ P d hCoeffs env.base.powerWords
      (encSigPayload (aWord, eNat, sNat), (eNat, mNats) :: state)
  else
    let eNat := modPos q (env.vecs.es.getD j 0)
    let rootsJ := if env.pre.b && (env.vecs.jStar < qMax) then
      omitTwoIdx env.vecs.jStar j env.vecs.es else omitIdx j env.vecs.es
    let hCoeffs := polyMulLinearMod q B C (polyProdRootsMod q rootsJ)
    let aWord := evalPolyG₀ P d hCoeffs env.base.powerWords
    (encSigPayload (aWord, eNat, sNat), (eNat, mNats) :: state)

private noncomputable def bbsRedHandler (P : DecodablePairingGroupFamily) (r : ℕ)
    (env : BBSRedEnv P.toPairingGroupFamily) (req : Unit × List Bool)
    (state : List (ℕ × List ℕ)) : ProbComp (List Bool × List (ℕ × List ℕ)) :=
  match natListDecoder.decode req.2 with
  | none => pure ([], state)
  | some mNats =>
    let q := P.G₀.order env.base.d
    if (mNats.length == r) && mNats.all (· < q) then do
      let sRaw ← P.G₀.sampleExp env.base.n env.base.d
      return bbsRedHandlerPost P r env state.length mNats sRaw state
    else
      pure ([], state)

private noncomputable def bbsRedPost (P : DecodablePairingGroupFamily) (r : ℕ)
    (env : BBSRedEnv P.toPairingGroupFamily) (out : List Bool × List Bool) :
    List Bool × List Bool :=
  let d := env.base.d
  let q := P.G₀.order d
  if bbsVectorVerify P d r env.pre.pkWord out.1 out.2 then
    match natListDecoder.decode out.1, sigPayloadDecoder.decode out.2 with
    | some mStarNats, some (aStarWord, eStarNat, sStarNat) =>
      let negE := modPos q (q - modPos q eStarNat)
      if P.G₁.smul (d, negE, P.G₁.encode d (P.G₁.generator d)) == env.base.pk₁Word then
        (encNat (modPos q (eStarNat + 1)), P.G₀.encode d (P.G₀.generator d))
      else
        let BStar := modPos q
          (env.masks.bg + sStarNat * env.masks.b₀ + addScaledNat q r 0 mStarNats env.vecs.bs)
        let CStar := modPos q
          (env.masks.gg + sStarNat * env.masks.g₀Exp + addScaledNat q r 0 mStarNats env.vecs.gs)
        let hCoeffs := polyMulLinearMod q BStar CStar env.pre.fCoeffs
        let divRes := polyDivLinearMod q eStarNat hCoeffs
        if divRes.2 == 0 then ([], [])
        else
          let qG₀ := evalPolyG₀ P d divRes.1 env.base.powerWords
          let diff := P.G₀.add (d, aStarWord, P.G₀.smul (d, q - 1, qG₀))
          let invR := BinaryGcd.modInv divRes.2 q
          (encNat (modPos q eStarNat), P.G₀.smul (d, invR, diff))
    | _, _ => ([], [])
  else
    ([], [])

/-- Direct standard-model uniform strict-PPT reduction turning any adaptive word-level BBS+
forger into a `(q + 1)`-SDH solver. -/
noncomputable def bbsToQSDHAdversary (P : DecodablePairingGroupFamily) (r : ℕ)
    (adversary : Forger) : QSDHAdversary P.toPairingGroupFamily :=
  fun n (d, pk₁Word, powerWords) => do
    let qMax := powerWords.length - 2
    let b ← ProbComp.uniform Bool
    let jStar ← ProbComp.sampleDyadicIndex qMax
    let exps ← OracleComp.replicate (qMax + 2 * r + 4) (P.G₀.sampleExp n d)
    let env := bbsRedPrepareEnv P r ⟨n, d, pk₁Word, powerWords⟩ b jStar exps
    let (forged, _) ←
      (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (bbsRedHandler P r env))
        (adversary env.base.n env.pre.pkWord)).run []
    return bbsRedPost P r env forged

/-! ### Uniform strict-PPT certificate for the reduction -/

private def bbsRedBuildPK (P : DecodablePairingGroupFamily) (r : ℕ) (d : P.G₀.Desc)
    (pk₁Word : List Bool) (powerWords : List (List Bool)) (masks : BBSRedMasks)
    (bs gs fCoeffs : List ℕ) : List Bool :=
  let q := P.G₀.order d
  let g₀W := evalPolyG₀ P d (polyMulLinearMod q masks.bg masks.gg fCoeffs) powerWords
  let h₀W := evalPolyG₀ P d (polyMulLinearMod q masks.b₀ masks.g₀Exp fCoeffs) powerWords
  let hWs := mkBBSRedHWords P d fCoeffs powerWords r bs gs
  encPKPayload ((g₀W, h₀W, hWs), pk₁Word)

private theorem computableInPolyTime_bbsRedBuildPK (P : DecodablePairingGroupFamily) (r : ℕ)
    {α : Type} {enc : α ↪ List Bool} {d : α → P.G₀.Desc} {pk₁Word : α → List Bool}
    {powerWords : α → List (List Bool)} {masks : α → BBSRedMasks}
    {bs gs fCoeffs : α → List ℕ}
    (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hp1 : ComputableInPolyTime pk₁Word enc encBits)
    (hpw : ComputableInPolyTime powerWords enc (encList encBits))
    (hmasks : ComputableInPolyTime masks enc encBBSRedMasks)
    (hbs : ComputableInPolyTime bs enc encNatList)
    (hgs : ComputableInPolyTime gs enc encNatList)
    (hfC : ComputableInPolyTime fCoeffs enc encNatList) :
    ComputableInPolyTime
      (fun x => bbsRedBuildPK P r (d x) (pk₁Word x) (powerWords x) (masks x)
        (bs x) (gs x) (fCoeffs x))
      enc encBits := by
  have hq := P.G₀.computableInPolyTime_order.comp hd
  have hbg : ComputableInPolyTime (fun x => (masks x).bg) enc encNat :=
    (by fun_prop : ComputableInPolyTime (fun m : BBSRedMasks => m.bg) encBBSRedMasks encNat).comp
      hmasks
  have hgg : ComputableInPolyTime (fun x => (masks x).gg) enc encNat :=
    (by fun_prop : ComputableInPolyTime (fun m : BBSRedMasks => m.gg) encBBSRedMasks encNat).comp
      hmasks
  have hb₀ : ComputableInPolyTime (fun x => (masks x).b₀) enc encNat :=
    (by fun_prop : ComputableInPolyTime (fun m : BBSRedMasks => m.b₀) encBBSRedMasks encNat).comp
      hmasks
  have hg₀ : ComputableInPolyTime (fun x => (masks x).g₀Exp) enc encNat :=
    (by fun_prop : ComputableInPolyTime (fun m : BBSRedMasks => m.g₀Exp)
      encBBSRedMasks encNat).comp hmasks
  have hg₀W := computableInPolyTime_evalPolyG₀ P hd
    (computableInPolyTime_polyMulLinearMod hq hbg hgg hfC) hpw
  have hh₀W := computableInPolyTime_evalPolyG₀ P hd
    (computableInPolyTime_polyMulLinearMod hq hb₀ hg₀ hfC) hpw
  have hhWs := computableInPolyTime_mkBBSRedHWords P r hd hfC hpw hbs hgs
  exact ((hg₀W.prod (hh₀W.prod hhWs)).encoding_comp.prod hp1).encoding_comp

private theorem computableInPolyTime_bbsRedPrepareEnv (P : DecodablePairingGroupFamily) (r : ℕ) :
    ComputableInPolyTime
      (fun p : ((BBSRedBase P.toPairingGroupFamily × Bool) × ℕ) × List ℕ =>
        bbsRedPrepareEnv P r p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd (encBBSRedBase P.toPairingGroupFamily) encBool) encUnary)
        encNatList)
      (encBBSRedEnv P.toPairingGroupFamily) := by
  let InTy := ((BBSRedBase P.toPairingGroupFamily × Bool) × ℕ) × List ℕ
  let EIn := encProd (encProd (encProd (encBBSRedBase P.toPairingGroupFamily) encBool)
    encUnary) encNatList
  have hid := ComputableInPolyTime.id' (encIn := EIn)
  have hbase := hid.fst'.fst'.fst'
  have hb := hid.fst'.fst'.snd'
  have hj := hid.fst'.snd'
  have hexps := hid.snd'
  have hd : ComputableInPolyTime (fun p : InTy => p.1.1.1.d) EIn P.G₀.encDesc :=
    (by fun_prop : ComputableInPolyTime (fun b : BBSRedBase P.toPairingGroupFamily => b.d)
      (encBBSRedBase P.toPairingGroupFamily) P.G₀.encDesc).comp hbase
  have hp1 : ComputableInPolyTime (fun p : InTy => p.1.1.1.pk₁Word) EIn encBits :=
    (by fun_prop : ComputableInPolyTime (fun b : BBSRedBase P.toPairingGroupFamily => b.pk₁Word)
      (encBBSRedBase P.toPairingGroupFamily) encBits).comp hbase
  have hpw : ComputableInPolyTime (fun p : InTy => p.1.1.1.powerWords) EIn (encList encBits) :=
    (by fun_prop : ComputableInPolyTime (fun b : BBSRedBase P.toPairingGroupFamily =>
      b.powerWords) (encBBSRedBase P.toPairingGroupFamily) (encList encBits)).comp hbase
  have hq := P.G₀.computableInPolyTime_order.comp hd
  have modAt (k : ℕ) : ComputableInPolyTime
      (fun p : InTy => (p.2.drop k).headD 0 % P.G₀.order p.1.1.1.d) EIn encNat :=
    ComputableInPolyTime.binary_mod' (ComputableInPolyTime.listHeadDWithInput
      (ComputableInPolyTime.listDropWithInput hexps (ComputableInPolyTime.const k))
      (ComputableInPolyTime.const 0)) hq
  have modList (start count : InTy → ℕ)
      (hstart : ComputableInPolyTime start EIn encUnary)
      (hcount : ComputableInPolyTime count EIn encUnary) :
      ComputableInPolyTime
        (fun p => ((p.2.drop (start p)).take (count p)).map (· % P.G₀.order p.1.1.1.d))
        EIn encNatList := by
    have hslice := ComputableInPolyTime.listTakeWithInput
      (ComputableInPolyTime.listDropWithInput hexps hstart) hcount
    have hmap := ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.snd encNat encNat) (ComputableInPolyTime.fst encNat encNat)
    exact (ComputableInPolyTime.mapWith hmap hq hslice).of_enc_eq fun _ => rfl
  have hbs := modList (fun _ => 4) (fun _ => r) (ComputableInPolyTime.const 4)
    (ComputableInPolyTime.const r)
  have hgs := modList (fun _ => 4 + r) (fun _ => r) (ComputableInPolyTime.const (4 + r))
    (ComputableInPolyTime.const r)
  have hqMax : ComputableInPolyTime (fun p : InTy => p.1.1.1.powerWords.length - 2) EIn encUnary :=
    (ComputableInPolyTime.unary_sub.comp (((ComputableInPolyTime.length encBits).comp hpw).prod
      (ComputableInPolyTime.const 2))).of_enc_eq fun _ => rfl
  have hes := modList (fun _ => 4 + 2 * r) (fun p => p.1.1.1.powerWords.length - 2)
    (ComputableInPolyTime.const (4 + 2 * r)) hqMax
  have hcond : ComputableInPolyTime
      (fun p : InTy => p.1.1.2 && decide (p.1.2 < p.1.1.1.powerWords.length - 2)) EIn encBool :=
    hb.bool_and' ((ComputableInPolyTime.unary_lt.comp (hj.prod hqMax)).of_enc_eq fun _ => rfl)
  have hfRoots := hcond.ite (computableInPolyTime_omitIdx hj hes) hes
  have hfCoeffs := computableInPolyTime_polyProdRootsMod hq hfRoots
  have hmasks := encBBSRedMasks_mk_polyTime (modAt 0) (modAt 1) (modAt 2) (modAt 3)
  have hpk := computableInPolyTime_bbsRedBuildPK P r hd hp1 hpw hmasks hbs hgs hfCoeffs
  have hvecs := encBBSRedVecs_mk_polyTime hbs hgs hes hj
  have hpre := encBBSRedPre_mk_polyTime hb hfRoots hfCoeffs hpk
  exact (encBBSRedEnv_mk_polyTime P.toPairingGroupFamily hbase hmasks hvecs hpre).of_enc_eq
    fun p => by
      simp only [bbsRedPrepareEnv, bbsRedBuildPK, List.drop_zero]
      rfl

private abbrev encBBSState : List (ℕ × List ℕ) ↪ List Bool :=
  encList (encProd encNat encNatList)

private theorem computableInPolyTime_bbsLinearEval {α : Type} {enc : α ↪ List Bool} (r : ℕ)
    {q b0 b1 s : α → ℕ} {ms bs : α → List ℕ}
    (hq : ComputableInPolyTime q enc encNat) (hb0 : ComputableInPolyTime b0 enc encNat)
    (hb1 : ComputableInPolyTime b1 enc encNat) (hs : ComputableInPolyTime s enc encNat)
    (hms : ComputableInPolyTime ms enc encNatList)
    (hbs : ComputableInPolyTime bs enc encNatList) :
    ComputableInPolyTime
      (fun x => modPos (q x) (b0 x + s x * b1 x + addScaledNat (q x) r 0 (ms x) (bs x)))
      enc encNat :=
  computableInPolyTime_modPos hq (ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_add' hb0 (ComputableInPolyTime.binary_mul' hs hb1))
    (computableInPolyTime_addScaledNat r hq (ComputableInPolyTime.const 0) hms hbs))

private theorem computableInPolyTime_bbsRedHandlerBrTrue (P : DecodablePairingGroupFamily)
    {α : Type} {enc : α ↪ List Bool}
    {d : α → P.G₀.Desc} {pw : α → List (List Bool)} {fC mNats : α → List ℕ}
    {B C sNat : α → ℕ} {st : α → List (ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hpw : ComputableInPolyTime pw enc (encList encBits))
    (hfC : ComputableInPolyTime fC enc encNatList)
    (hmNats : ComputableInPolyTime mNats enc encNatList)
    (hB : ComputableInPolyTime B enc encNat) (hC : ComputableInPolyTime C enc encNat)
    (hsNat : ComputableInPolyTime sNat enc encNat)
    (hst : ComputableInPolyTime st enc encBBSState) :
    ComputableInPolyTime
      (fun x =>
        if B x == 0 then ([], (0, mNats x) :: st x)
        else
          let q := P.G₀.order (d x)
          let invB := BinaryGcd.modInv (B x) q
          let eNat := modPos q (C x * invB)
          let hCoeffs := polyMulLinearMod q 0 (B x) (fC x)
          let aWord := evalPolyG₀ P (d x) hCoeffs (pw x)
          (encSigPayload (aWord, eNat, sNat x), (eNat, mNats x) :: st x))
      enc (encProd encBits encBBSState) := by
  have hq := P.G₀.computableInPolyTime_order.comp hd
  have hinvB := ComputableInPolyTime.binary_modInv' hB hq
  have he := computableInPolyTime_modPos hq (ComputableInPolyTime.binary_mul' hC hinvB)
  have h0N : ComputableInPolyTime (fun _ : α => (0 : ℕ)) enc encNat :=
    @ComputableInPolyTime.const α ℕ enc encNat 0
  have ha := computableInPolyTime_evalPolyG₀ P hd
    (computableInPolyTime_polyMulLinearMod hq h0N hB hfC) hpw
  have hnil : ComputableInPolyTime (fun _ : α => ([] : List Bool)) enc encBits :=
    @ComputableInPolyTime.const α (List Bool) enc encBits []
  have hzero := hnil.prod
    ((ComputableInPolyTime.cons (encProd encNat encNatList)).comp ((h0N.prod hmNats).prod hst))
  have hnz := (ha.prod (he.prod hsNat)).encoding_comp.prod
    ((ComputableInPolyTime.cons (encProd encNat encNatList)).comp ((he.prod hmNats).prod hst))
  exact ((hB.beq h0N).ite hzero hnz).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_bbsRedHandlerPost (P : DecodablePairingGroupFamily) (r : ℕ) :
    ComputableInPolyTime
      (fun q : ((BBSRedEnv P.toPairingGroupFamily × (Unit × List Bool) × List (ℕ × List ℕ)) ×
          ℕ) =>
        bbsRedHandlerPost P r q.1.1 q.1.2.2.length
          ((natListDecoder.decode q.1.2.1.2).getD []) q.2 q.1.2.2)
      (encProd (encHandlerCall (encBBSRedEnv P.toPairingGroupFamily) encUnit encBBSState) encNat)
      (encProd encBits encBBSState) := by
  let EEnv := encBBSRedEnv P.toPairingGroupFamily
  let EC := encHandlerCall EEnv encUnit encBBSState
  let EP := encProd EC encNat
  have hid := ComputableInPolyTime.id' (encIn := EP)
  have henv := hid.fst'.fst'
  have hreq := hid.fst'.snd'.fst'.snd'
  have hst := hid.fst'.snd'.snd'
  have hmNats := (natListDecoder.computable.comp hreq).optionGetDWithInput
    (ComputableInPolyTime.const ([] : List ℕ))
  have hj := (ComputableInPolyTime.length (encProd encNat encNatList)).comp hst
  have hd := (by fun_prop : ComputableInPolyTime (fun e : BBSRedEnv P.toPairingGroupFamily =>
    e.base.d) EEnv P.G₀.encDesc).comp henv
  have hpw := (by fun_prop : ComputableInPolyTime (fun e : BBSRedEnv P.toPairingGroupFamily =>
    e.base.powerWords) EEnv (encList encBits)).comp henv
  have hq := P.G₀.computableInPolyTime_order.comp hd
  have hbg := (by fun_prop : ComputableInPolyTime (fun e : BBSRedEnv P.toPairingGroupFamily =>
    e.masks.bg) EEnv encNat).comp henv
  have hgg := (by fun_prop : ComputableInPolyTime (fun e : BBSRedEnv P.toPairingGroupFamily =>
    e.masks.gg) EEnv encNat).comp henv
  have hb₀ := (by fun_prop : ComputableInPolyTime (fun e : BBSRedEnv P.toPairingGroupFamily =>
    e.masks.b₀) EEnv encNat).comp henv
  have hg₀ := (by fun_prop : ComputableInPolyTime (fun e : BBSRedEnv P.toPairingGroupFamily =>
    e.masks.g₀Exp) EEnv encNat).comp henv
  have hbs := (by fun_prop : ComputableInPolyTime (fun e : BBSRedEnv P.toPairingGroupFamily =>
    e.vecs.bs) EEnv encNatList).comp henv
  have hgs := (by fun_prop : ComputableInPolyTime (fun e : BBSRedEnv P.toPairingGroupFamily =>
    e.vecs.gs) EEnv encNatList).comp henv
  have hes := (by fun_prop : ComputableInPolyTime (fun e : BBSRedEnv P.toPairingGroupFamily =>
    e.vecs.es) EEnv encNatList).comp henv
  have hjStar := (by fun_prop : ComputableInPolyTime (fun e : BBSRedEnv P.toPairingGroupFamily =>
    e.vecs.jStar) EEnv encUnary).comp henv
  have hIsB := (by fun_prop : ComputableInPolyTime (fun e : BBSRedEnv P.toPairingGroupFamily =>
    e.pre.b) EEnv encBool).comp henv
  have hfC := (by fun_prop : ComputableInPolyTime (fun e : BBSRedEnv P.toPairingGroupFamily =>
    e.pre.fCoeffs) EEnv encNatList).comp henv
  have hsNat := computableInPolyTime_modPos hq hid.snd'
  have hB := computableInPolyTime_bbsLinearEval r hq hbg hb₀ hsNat hmNats hbs
  have hC := computableInPolyTime_bbsLinearEval r hq hgg hg₀ hsNat hmNats hgs
  have hqMax := (ComputableInPolyTime.length encNat).comp hes
  have hltJ := (ComputableInPolyTime.unary_lt.comp (hjStar.prod hqMax)).of_enc_eq fun _ => rfl
  have hbrCond := (hIsB.bool_and' ((hj.beq hjStar).of_enc_eq fun _ => rfl)).bool_and' hltJ
  have hbrTrue := computableInPolyTime_bbsRedHandlerBrTrue P hd hpw hfC hmNats hB hC hsNat hst
  have heOther := computableInPolyTime_modPos hq (ComputableInPolyTime.listGetDWithInput hes hj 0)
  have hrootsJ := (hIsB.bool_and' hltJ).ite
    (computableInPolyTime_omitTwoIdx hjStar hj hes) (computableInPolyTime_omitIdx hj hes)
  have haOther := computableInPolyTime_evalPolyG₀ P hd
    (computableInPolyTime_polyMulLinearMod hq hB hC
      (computableInPolyTime_polyProdRootsMod hq hrootsJ)) hpw
  have hbrFalse := ((haOther.prod (heOther.prod hsNat)).encoding_comp.prod
    ((ComputableInPolyTime.cons (encProd encNat encNatList)).comp ((heOther.prod hmNats).prod hst)))
  exact (hbrCond.ite hbrTrue hbrFalse).of_enc_eq fun _ => rfl

private theorem isPPTOn_bbsRedHandler (P : DecodablePairingGroupFamily) (r : ℕ) :
    IsPPTOn (encHandlerCall (encBBSRedEnv P.toPairingGroupFamily) encUnit encBBSState)
      (encProd encBits encBBSState)
      (fun ⟨env, req, st⟩ => bbsRedHandler P r env req st) := by
  let EEnv := encBBSRedEnv P.toPairingGroupFamily
  let EC := encHandlerCall EEnv encUnit encBBSState
  have hid := ComputableInPolyTime.id' (encIn := EC)
  have henv := hid.fst'
  have hreq := hid.snd'.fst'.snd'
  have hmNats := (natListDecoder.computable.comp hreq).optionGetDWithInput
    (ComputableInPolyTime.const ([] : List ℕ))
  have hd := (by fun_prop : ComputableInPolyTime (fun e : BBSRedEnv P.toPairingGroupFamily =>
    e.base.d) EEnv P.G₀.encDesc).comp henv
  have hn := (by fun_prop : ComputableInPolyTime (fun e : BBSRedEnv P.toPairingGroupFamily =>
    e.base.n) EEnv encUnary).comp henv
  have hq := P.G₀.computableInPolyTime_order.comp hd
  have hlen := (ComputableInPolyTime.length_list' hmNats).beq (ComputableInPolyTime.const r)
  have htestM : ComputableInPolyTime
      (fun p : (BBSRedEnv P.toPairingGroupFamily × (Unit × List Bool) × List (ℕ × List ℕ)) × ℕ =>
        decide (p.2 < P.G₀.order p.1.1.base.d))
      (encProd EC encNat) encBool :=
    ComputableInPolyTime.binary_lt' (ComputableInPolyTime.snd EC encNat)
      (hq.comp (ComputableInPolyTime.fst EC encNat))
  have hmall := ComputableInPolyTime.allWith htestM ComputableInPolyTime.id' hmNats
  have hcond : ComputableInPolyTime (fun p => match natListDecoder.decode p.2.1.2 with
      | none => false
      | some mNats => (mNats.length == r) && mNats.all (· < P.G₀.order p.1.base.d)) EC encBool :=
    ((natListDecoder.computable.comp hreq).optionIsSome.bool_and'
      (hlen.bool_and' hmall)).of_enc_eq
      fun p => by dsimp only [Function.comp_def]; cases natListDecoder.decode p.2.1.2 <;> simp
  have hs := P.G₀.isPPTOn_sampleExp hn hd
  have hbranch := hs.map_with (f := fun p sRaw =>
    bbsRedHandlerPost P r p.1 p.2.2.length ((natListDecoder.decode p.2.1.2).getD []) sRaw p.2.2)
    (computableInPolyTime_bbsRedHandlerPost P r)
  have hnoop : IsPPTOn EC (encProd encBits encBBSState) (fun p => pure ([], p.2.2)) :=
    ((@ComputableInPolyTime.const _ (List Bool) EC encBits []).prod hid.snd'.snd').isPPTOn
  refine (IsPPTOn.cond hcond hbranch hnoop).congr fun p => ?_
  dsimp only [bbsRedHandler]
  cases hm : natListDecoder.decode p.2.1.2 with
  | none => rfl
  | some mNats =>
    by_cases hc : ((mNats.length == r) && mNats.all (· < P.G₀.order p.1.base.d)) = true <;>
      simp [hc, bind_pure_comp]

private def bbsRedHandlerBound (P : PairingGroupFamily) (c₀ d₀ : ℕ)
    (env : BBSRedEnv P) (req : List Bool) : ℕ :=
  2 * (c₀ * ((P.G₀.encDesc env.base.d).length + 1) ^ d₀) +
    4 * (encNat (P.G₀.order env.base.d)).length + 2 * req.length + 24

private theorem computableInPolyTime_bbsRedHandlerBound (P : PairingGroupFamily) (c₀ d₀ : ℕ) :
    ComputableInPolyTime
      (fun p : BBSRedEnv P × List Bool => bbsRedHandlerBound P c₀ d₀ p.1 p.2)
      (encProd (encBBSRedEnv P) encBits) encUnary := by
  let E := encProd (encBBSRedEnv P) encBits
  have hd : ComputableInPolyTime (fun p : BBSRedEnv P × List Bool => p.1.base.d) E P.G₀.encDesc :=
    by fun_prop
  have hdLen : ComputableInPolyTime
      (fun p : BBSRedEnv P × List Bool => (P.G₀.encDesc p.1.base.d).length) E encUnary :=
    (ComputableInPolyTime.encoding_length P.G₀.encDesc).comp hd
  have hqLen : ComputableInPolyTime
      (fun p : BBSRedEnv P × List Bool => (encNat (P.G₀.order p.1.base.d)).length) E encUnary :=
    (ComputableInPolyTime.encoding_length encNat).comp (P.G₀.computableInPolyTime_order.comp hd)
  have hrLen : ComputableInPolyTime (fun p : BBSRedEnv P × List Bool => p.2.length) E encUnary :=
    (ComputableInPolyTime.encoding_length encBits).comp (ComputableInPolyTime.snd _ _)
  unfold bbsRedHandlerBound
  fun_prop

private theorem length_encSigPayload_le {aWord : List Bool} {e s b0 bq : ℕ}
    (ha : aWord.length ≤ b0) (he : (encNat e).length ≤ bq) (hs : (encNat s).length ≤ bq) :
    (encSigPayload (aWord, e, s)).length ≤ 2 * b0 + 4 * bq + 6 := by
  unfold encSigPayload
  enc_len

private theorem bbsRedHandler_preserve_step (P : DecodablePairingGroupFamily) {c₀ d₀ : ℕ}
    (hbound₀ : ∀ d : P.G₀.Desc, ∀ u : P.G₀.Carrier d,
      (P.G₀.encode d u).length ≤ c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀)
    (r : ℕ) (env : BBSRedEnv P.toPairingGroupFamily) (req : Unit × List Bool)
    (st : List (ℕ × List ℕ)) (res : List Bool × List (ℕ × List ℕ))
    (hres : res ∈ (ProbComp.eval (bbsRedHandler P r env req st)).support) :
    res.1.length ≤ bbsRedHandlerBound P.toPairingGroupFamily c₀ d₀ env req.2 ∧
      (encBBSState res.2).length ≤
        (encBBSState st).length + bbsRedHandlerBound P.toPairingGroupFamily c₀ d₀ env req.2 := by
  dsimp only [bbsRedHandler] at hres
  have htriv : ([] : List Bool).length ≤
      bbsRedHandlerBound P.toPairingGroupFamily c₀ d₀ env req.2 ∧
      (encBBSState st).length ≤
        (encBBSState st).length + bbsRedHandlerBound P.toPairingGroupFamily c₀ d₀ env req.2 :=
    ⟨Nat.zero_le _, Nat.le_add_right _ _⟩
  cases hm : natListDecoder.decode req.2 with
  | none =>
    simp only [hm, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
    rcases hres with rfl
    exact htriv
  | some mNats =>
    rw [hm] at hres
    by_cases hc : ((mNats.length == r) && mNats.all (· < P.G₀.order env.base.d)) = true
    · simp only [hc, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
      obtain ⟨sRaw, -, rfl⟩ := hres
      have hreqEq : encNatList mNats = req.2 :=
        (natListDecoder.decode_eq_some_iff req.2 mNats).mp hm
      have hmodLen : ∀ a, (encNat (modPos (P.G₀.order env.base.d) a)).length ≤
          (encNat (P.G₀.order env.base.d)).length :=
        fun a => length_encNat_mono (modPos_le _ a)
      have haLen : ∀ coeffs, (evalPolyG₀ P env.base.d coeffs env.base.powerWords).length ≤
          c₀ * ((P.G₀.encDesc env.base.d).length + 1) ^ d₀ := fun coeffs => by
        obtain ⟨u, hu⟩ := evalPolyG₀_exists_encode P env.base.d coeffs env.base.powerWords
        rw [hu]; exact hbound₀ env.base.d u
      have hstAdd : ∀ eNat, eNat ≤ P.G₀.order env.base.d →
          (encBBSState ((eNat, mNats) :: st)).length ≤
            (encBBSState st).length + 4 * (encNat (P.G₀.order env.base.d)).length +
              2 * req.2.length + 6 := fun eNat he => by
        have heL := length_encNat_mono he
        have hmL : (encNatList mNats).length = req.2.length := congrArg List.length hreqEq
        simp only [encBBSState] at *
        enc_len
      dsimp only [bbsRedHandlerPost]
      by_cases hb :
          (env.pre.b && (st.length == env.vecs.jStar) &&
            decide (env.vecs.jStar < env.vecs.es.length)) = true
      · simp only [hb, ↓reduceIte]
        by_cases h0 : (modPos (P.G₀.order env.base.d)
            (env.masks.bg + modPos (P.G₀.order env.base.d) sRaw * env.masks.b₀ +
              addScaledNat (P.G₀.order env.base.d) r 0 mNats env.vecs.bs) == 0) = true
        · simp only [h0, ↓reduceIte]
          exact ⟨Nat.zero_le _, le_trans (hstAdd 0 (Nat.zero_le _))
            (by dsimp [bbsRedHandlerBound]; omega)⟩
        · simp only [h0, Bool.false_eq_true, ↓reduceIte]
          refine ⟨le_trans (length_encSigPayload_le (haLen _) (hmodLen _) (hmodLen _))
              (by dsimp [bbsRedHandlerBound]; omega),
            le_trans (hstAdd _ (modPos_le _ _)) (by dsimp [bbsRedHandlerBound]; omega)⟩
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        refine ⟨le_trans (length_encSigPayload_le (haLen _) (hmodLen _) (hmodLen _))
            (by dsimp [bbsRedHandlerBound]; omega),
          le_trans (hstAdd _ (modPos_le _ _)) (by dsimp [bbsRedHandlerBound]; omega)⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
        PMF.mem_support_pure_iff] at hres
      rcases hres with rfl
      exact htriv

private theorem isPPT_bbsRunBody (P : DecodablePairingGroupFamily) {c₀ d₀ : ℕ}
    (hbound₀ : ∀ d : P.G₀.Desc, ∀ u : P.G₀.Carrier d,
      (P.G₀.encode d u).length ≤ c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀)
    (r : ℕ) (adversary : Forger) (hadv : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPTOn (encBBSRedEnv P.toPairingGroupFamily)
      (encProd (encProd encBits encBits) encBBSState)
      (fun env : BBSRedEnv P.toPairingGroupFamily =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (bbsRedHandler P r env))
          (adversary env.base.n env.pre.pkWord)).run []) := by
  have hn : ComputableInPolyTime (fun e : BBSRedEnv P.toPairingGroupFamily => e.base.n)
      (encBBSRedEnv P.toPairingGroupFamily) encUnary := by fun_prop
  have hpk : ComputableInPolyTime (fun e : BBSRedEnv P.toPairingGroupFamily => e.pre.pkWord)
      (encBBSRedEnv P.toPairingGroupFamily) encBits := by fun_prop
  exact hadv.run_interpret_preprocess (hn.prod hpk) (isPPTOn_bbsRedHandler P r)
    (ComputableInPolyTime.const ([] : List (ℕ × List ℕ)))
    (fun _ _ => True) (fun _ => trivial)
    (computableInPolyTime_bbsRedHandlerBound P.toPairingGroupFamily c₀ d₀)
    (fun env req st _ res hres =>
      ⟨trivial, bbsRedHandler_preserve_step P hbound₀ r env req st res hres⟩)

private theorem computableInPolyTime_bbsRedPostBranch (P : DecodablePairingGroupFamily) (r : ℕ)
    {α : Type} {enc : α ↪ List Bool}
    {d : α → P.G₀.Desc} {pw : α → List (List Bool)} {pk₁Word : α → List Bool}
    {masks : α → BBSRedMasks} {bs gs fC mStar : α → List ℕ}
    {aStar : α → List Bool} {eStar sStar : α → ℕ}
    (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hpw : ComputableInPolyTime pw enc (encList encBits))
    (hp1 : ComputableInPolyTime pk₁Word enc encBits)
    (hmasks : ComputableInPolyTime masks enc encBBSRedMasks)
    (hbs : ComputableInPolyTime bs enc encNatList)
    (hgs : ComputableInPolyTime gs enc encNatList)
    (hfC : ComputableInPolyTime fC enc encNatList)
    (hmStar : ComputableInPolyTime mStar enc encNatList)
    (haStar : ComputableInPolyTime aStar enc encBits)
    (heStar : ComputableInPolyTime eStar enc encNat)
    (hsStar : ComputableInPolyTime sStar enc encNat) :
    ComputableInPolyTime
      (fun x =>
        let q := P.G₀.order (d x)
        let negE := modPos q (q - modPos q (eStar x))
        if P.G₁.smul (d x, negE, P.G₁.encode (d x) (P.G₁.generator (d x))) == pk₁Word x then
          (encNat (modPos q (eStar x + 1)), P.G₀.encode (d x) (P.G₀.generator (d x)))
        else
          let BStar := modPos q ((masks x).bg + sStar x * (masks x).b₀ +
            addScaledNat q r 0 (mStar x) (bs x))
          let CStar := modPos q ((masks x).gg + sStar x * (masks x).g₀Exp +
            addScaledNat q r 0 (mStar x) (gs x))
          let divRes := polyDivLinearMod q (eStar x) (polyMulLinearMod q BStar CStar (fC x))
          if divRes.2 == 0 then ([], [])
          else
            let qG₀ := evalPolyG₀ P (d x) divRes.1 (pw x)
            let diff := P.G₀.add (d x, aStar x, P.G₀.smul (d x, q - 1, qG₀))
            (encNat (modPos q (eStar x)), P.G₀.smul (d x, BinaryGcd.modInv divRes.2 q, diff)))
      enc (encProd encBits encBits) := by
  have hq := P.G₀.computableInPolyTime_order.comp hd
  have hbg : ComputableInPolyTime (fun x => (masks x).bg) enc encNat := by fun_prop
  have hgg : ComputableInPolyTime (fun x => (masks x).gg) enc encNat := by fun_prop
  have hb₀ : ComputableInPolyTime (fun x => (masks x).b₀) enc encNat := by fun_prop
  have hg₀ : ComputableInPolyTime (fun x => (masks x).g₀Exp) enc encNat := by fun_prop
  have hnegE := computableInPolyTime_modPos hq
    (ComputableInPolyTime.binary_sub' hq (computableInPolyTime_modPos hq heStar))
  have hg₁ := P.G₁.computableInPolyTime_encode_generator hd
  have hchk := (P.G₁.toFamily.computableInPolyTime_smul.comp
    (hd.prod (hnegE.prod hg₁))).of_enc_eq (fun _ => rfl) |>.beq hp1
  have hT := ((computableInPolyTime_modPos hq
    (ComputableInPolyTime.binary_add' heStar (ComputableInPolyTime.const 1))).encoding_comp).prod
    (P.G₀.computableInPolyTime_encode_generator hd)
  have hB := computableInPolyTime_bbsLinearEval r hq hbg hb₀ hsStar hmStar hbs
  have hC := computableInPolyTime_bbsLinearEval r hq hgg hg₀ hsStar hmStar hgs
  have hdiv := computableInPolyTime_polyDivLinearMod hq heStar
    (computableInPolyTime_polyMulLinearMod hq hB hC hfC)
  have hrem := (ComputableInPolyTime.snd encNatList encNat).comp hdiv
  have hqG₀ := computableInPolyTime_evalPolyG₀ P hd
    ((ComputableInPolyTime.fst encNatList encNat).comp hdiv) hpw
  have hq1 := ComputableInPolyTime.binary_sub' hq (ComputableInPolyTime.const 1)
  have hnegQ := (P.G₀.computableInPolyTime_smul.comp (hd.prod (hq1.prod hqG₀))).of_enc_eq
    fun _ => rfl
  have hdiff := (P.G₀.computableInPolyTime_add.comp (hd.prod (haStar.prod hnegQ))).of_enc_eq
    fun _ => rfl
  have houtA := (P.G₀.computableInPolyTime_smul.comp
    (hd.prod ((ComputableInPolyTime.binary_modInv' hrem hq).prod hdiff))).of_enc_eq fun _ => rfl
  have hF := (hrem.beq (ComputableInPolyTime.const 0)).ite
    (ComputableInPolyTime.const (([] : List Bool), ([] : List Bool)))
    (((computableInPolyTime_modPos hq heStar).encoding_comp).prod houtA)
  exact (hchk.ite hT hF).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_bbsRedPost (P : DecodablePairingGroupFamily) (r : ℕ) :
    ComputableInPolyTime
      (fun p : BBSRedEnv P.toPairingGroupFamily × ((List Bool × List Bool) × List (ℕ × List ℕ)) =>
        bbsRedPost P r p.1 p.2.1)
      (encProd (encBBSRedEnv P.toPairingGroupFamily)
        (encProd (encProd encBits encBits) encBBSState))
      (encProd encBits encBits) := by
  let EEnv := encBBSRedEnv P.toPairingGroupFamily
  let E := encProd EEnv (encProd (encProd encBits encBits) encBBSState)
  have hid := ComputableInPolyTime.id' (encIn := E)
  have henv := hid.fst'
  have hmW := hid.snd'.fst'.fst'
  have hsW := hid.snd'.fst'.snd'
  have hd := (by fun_prop : ComputableInPolyTime (fun e : BBSRedEnv P.toPairingGroupFamily =>
    e.base.d) EEnv P.G₀.encDesc).comp henv
  have hpw := (by fun_prop : ComputableInPolyTime (fun e : BBSRedEnv P.toPairingGroupFamily =>
    e.base.powerWords) EEnv (encList encBits)).comp henv
  have hp1 := (by fun_prop : ComputableInPolyTime (fun e : BBSRedEnv P.toPairingGroupFamily =>
    e.base.pk₁Word) EEnv encBits).comp henv
  have hmasks := (by fun_prop : ComputableInPolyTime (fun e : BBSRedEnv P.toPairingGroupFamily =>
    e.masks) EEnv encBBSRedMasks).comp henv
  have hbs := (by fun_prop : ComputableInPolyTime (fun e : BBSRedEnv P.toPairingGroupFamily =>
    e.vecs.bs) EEnv encNatList).comp henv
  have hgs := (by fun_prop : ComputableInPolyTime (fun e : BBSRedEnv P.toPairingGroupFamily =>
    e.vecs.gs) EEnv encNatList).comp henv
  have hfC := (by fun_prop : ComputableInPolyTime (fun e : BBSRedEnv P.toPairingGroupFamily =>
    e.pre.fCoeffs) EEnv encNatList).comp henv
  have hpk := (by fun_prop : ComputableInPolyTime (fun e : BBSRedEnv P.toPairingGroupFamily =>
    e.pre.pkWord) EEnv encBits).comp henv
  have hver := (computableInPolyTime_bbsVectorVerify P r).comp
    (hd.prod (hpk.prod (hmW.prod hsW)))
  have hmDec := natListDecoder.computable.comp hmW
  have hsDec := sigPayloadDecoder.computable.comp hsW
  have hdecOk := hver.bool_and' (hmDec.optionIsSome.bool_and' hsDec.optionIsSome)
  have hmStar := hmDec.optionGetDWithInput (ComputableInPolyTime.const ([] : List ℕ))
  have hsPair := hsDec.optionGetDWithInput (ComputableInPolyTime.const (([] : List Bool), 0, 0))
  have haStar := (ComputableInPolyTime.fst encBits (encProd encNat encNat)).comp hsPair
  have heStar := ((ComputableInPolyTime.fst encNat encNat).comp
    (ComputableInPolyTime.snd encBits (encProd encNat encNat))).comp hsPair
  have hsStar := ((ComputableInPolyTime.snd encNat encNat).comp
    (ComputableInPolyTime.snd encBits (encProd encNat encNat))).comp hsPair
  have hbr := computableInPolyTime_bbsRedPostBranch P r hd hpw hp1 hmasks hbs hgs hfC hmStar
    haStar heStar hsStar
  refine (hdecOk.ite hbr
    (ComputableInPolyTime.const (([] : List Bool), ([] : List Bool)))).of_enc_eq fun p => ?_
  dsimp only [bbsRedPost]
  by_cases hv : bbsVectorVerify P p.1.base.d r p.1.pre.pkWord p.2.1.1 p.2.1.2 = true
  · cases hm : natListDecoder.decode p.2.1.1 <;> cases hs : sigPayloadDecoder.decode p.2.1.2 <;>
      simp [hv, hm, hs]
  · simp [hv]

private theorem isPPTOn_bbsRedRunAndPost (P : DecodablePairingGroupFamily) {c₀ d₀ : ℕ}
    (hbound₀ : ∀ d : P.G₀.Desc, ∀ u : P.G₀.Carrier d,
      (P.G₀.encode d u).length ≤ c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀)
    (r : ℕ) (adversary : Forger) (hadv : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPTOn (encBBSRedEnv P.toPairingGroupFamily) (encProd encBits encBits)
      (fun env : BBSRedEnv P.toPairingGroupFamily => do
        let (forged, _) ←
          (OracleComp.interpret
            (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
              (bbsRedHandler P r env))
            (adversary env.base.n env.pre.pkWord)).run []
        return bbsRedPost P r env forged) := by
  have hmap := (isPPT_bbsRunBody P hbound₀ r adversary hadv).map_with
    (f := fun env res => bbsRedPost P r env res.1) (computableInPolyTime_bbsRedPost P r)
  refine hmap.congr fun env => ?_
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, ← PMF.bind_pure_comp]
  rfl

private theorem isPPTOn_bbsSampleExps (P : DecodablePairingGroupFamily) (r : ℕ) :
    IsPPTOn
      (encProd (encProd (encQSDHInput P.toPairingGroupFamily) encBool) encUnary)
      (encList encNat)
      (fun p : ((ℕ × P.G₀.Desc × List Bool × List (List Bool)) × Bool) × ℕ =>
        OracleComp.replicate (p.1.1.2.2.2.length - 2 + 2 * r + 4)
          (P.G₀.sampleExp p.1.1.1 p.1.1.2.1)) := by
  let E2 := encProd (encProd (encQSDHInput P.toPairingGroupFamily) encBool) encUnary
  have hid2 := ComputableInPolyTime.id' (encIn := E2)
  have hpw := hid2.fst'.fst'.snd'.snd'.snd'
  have hqMax2 := (ComputableInPolyTime.unary_sub.comp
    (((ComputableInPolyTime.length encBits).comp hpw).prod
      (ComputableInPolyTime.const 2))).of_enc_eq fun _ => rfl
  have hcnt : ComputableInPolyTime
      (fun p : ((ℕ × P.G₀.Desc × List Bool × List (List Bool)) × Bool) × ℕ =>
        p.1.1.2.2.2.length - 2 + 2 * r + 4) E2 encUnary :=
    (ComputableInPolyTime.unary_add.comp
      (hqMax2.prod (ComputableInPolyTime.const (2 * r + 4)))).of_enc_eq fun p =>
      congrArg encUnary (Nat.add_assoc (p.1.1.2.2.2.length - 2) (2 * r) 4)
  exact (P.G₀.isPPTOn_sampleExp hid2.fst'.fst'.fst' hid2.fst'.fst'.snd'.fst').replicate hcnt

private theorem computableInPolyTime_bbsPrepWrap (P : DecodablePairingGroupFamily) (r : ℕ) :
    ComputableInPolyTime
      (fun p : (((ℕ × P.G₀.Desc × List Bool × List (List Bool)) × Bool) × ℕ) × List ℕ =>
        bbsRedPrepareEnv P r ⟨p.1.1.1.1, p.1.1.1.2.1, p.1.1.1.2.2.1, p.1.1.1.2.2.2⟩
          p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd (encQSDHInput P.toPairingGroupFamily) encBool) encUnary)
        (encList encNat))
      (encBBSRedEnv P.toPairingGroupFamily) := by
  let E3 := encProd (encProd (encProd (encQSDHInput P.toPairingGroupFamily) encBool) encUnary)
    (encList encNat)
  have hid3 := ComputableInPolyTime.id' (encIn := E3)
  have hbase := encBBSRedBase_mk_polyTime P.toPairingGroupFamily
    hid3.fst'.fst'.fst'.fst' hid3.fst'.fst'.fst'.snd'.fst'
    hid3.fst'.fst'.fst'.snd'.snd'.fst' hid3.fst'.fst'.fst'.snd'.snd'.snd'
  exact (computableInPolyTime_bbsRedPrepareEnv P r).comp
    (((hbase.prod hid3.fst'.fst'.snd').prod hid3.fst'.snd').prod hid3.snd')

private noncomputable def bbsRedRunFromExps (P : DecodablePairingGroupFamily) (r : ℕ)
    (adversary : Forger)
    (p : ((ℕ × P.G₀.Desc × List Bool × List (List Bool)) × Bool) × ℕ)
    (exps : List ℕ) : ProbComp (List Bool × List Bool) :=
  let env := bbsRedPrepareEnv P r ⟨p.1.1.1, p.1.1.2.1, p.1.1.2.2.1, p.1.1.2.2.2⟩ p.1.2 p.2 exps
  do
    let (forged, _) ←
      (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (bbsRedHandler P r env))
        (adversary env.base.n env.pre.pkWord)).run []
    return bbsRedPost P r env forged

private noncomputable def bbsRedRunFromJStar (P : DecodablePairingGroupFamily) (r : ℕ)
    (adversary : Forger)
    (p : (ℕ × P.G₀.Desc × List Bool × List (List Bool)) × Bool) (jStar : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let exps ← OracleComp.replicate (p.1.2.2.2.length - 2 + 2 * r + 4)
    (P.G₀.sampleExp p.1.1 p.1.2.1)
  bbsRedRunFromExps P r adversary (p, jStar) exps

private noncomputable def bbsRedRunFromBool (P : DecodablePairingGroupFamily) (r : ℕ)
    (adversary : Forger) (inp : ℕ × P.G₀.Desc × List Bool × List (List Bool)) (b : Bool) :
    ProbComp (List Bool × List Bool) := do
  let jStar ← ProbComp.sampleDyadicIndex (inp.2.2.2.length - 2)
  bbsRedRunFromJStar P r adversary (inp, b) jStar

private theorem isPPTOn_bbsRedRunFromExps (P : DecodablePairingGroupFamily) {c₀ d₀ : ℕ}
    (hbound₀ : ∀ d : P.G₀.Desc, ∀ u : P.G₀.Carrier d,
      (P.G₀.encode d u).length ≤ c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀)
    (r : ℕ) (adversary : Forger) (hadv : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPTOn
      (encProd (encProd (encProd (encQSDHInput P.toPairingGroupFamily) encBool) encUnary)
        (encList encNat))
      (encProd encBits encBits)
      (fun q => bbsRedRunFromExps P r adversary q.1 q.2) :=
  (isPPTOn_bbsRedRunAndPost P hbound₀ r adversary hadv).preprocess
    (computableInPolyTime_bbsPrepWrap P r)

private theorem isPPTOn_bbsRedRunFromJStar (P : DecodablePairingGroupFamily) {c₀ d₀ : ℕ}
    (hbound₀ : ∀ d : P.G₀.Desc, ∀ u : P.G₀.Carrier d,
      (P.G₀.encode d u).length ≤ c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀)
    (r : ℕ) (adversary : Forger) (hadv : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPTOn
      (encProd (encProd (encQSDHInput P.toPairingGroupFamily) encBool) encUnary)
      (encProd encBits encBits)
      (fun q => bbsRedRunFromJStar P r adversary q.1 q.2) :=
  (isPPTOn_bbsSampleExps P r).bind_with (isPPTOn_bbsRedRunFromExps P hbound₀ r adversary hadv)

/-- `bbsToQSDHAdversary` is uniformly strict PPT whenever the input word forger is uniform
oracle PPT. -/
theorem isPPT_bbsToQSDHAdversary (P : DecodablePairingGroupFamily) (r : ℕ) (adversary : Forger)
    (hadv : IsOraclePPT (encProd encBits encBits) adversary) :
    QSDHAdversary.IsPPT P.toPairingGroupFamily (bbsToQSDHAdversary P r adversary) := by
  obtain ⟨c₀, d₀, hbound₀⟩ := P.G₀.exists_length_encode_le
  let E0 := encQSDHInput P.toPairingGroupFamily
  have hb : IsPPTOn E0 encBool (fun _ => ProbComp.uniform Bool) := isPPTOn_uniform_bool E0
  let E1 := encProd E0 encBool
  have hqMax1 : ComputableInPolyTime
      (fun p : (ℕ × P.G₀.Desc × List Bool × List (List Bool)) × Bool =>
        p.1.2.2.2.length - 2) E1 encUnary :=
    (ComputableInPolyTime.unary_sub.comp
      (((ComputableInPolyTime.length encBits).comp
        (ComputableInPolyTime.id' (encIn := E1)).fst'.snd'.snd'.snd').prod
        (ComputableInPolyTime.const 2))).of_enc_eq fun _ => rfl
  have hj := isPPTOn_sampleDyadicIndex hqMax1
  have hfromB : IsPPTOn E1 (encProd encBits encBits)
      (fun q => bbsRedRunFromBool P r adversary q.1 q.2) :=
    hj.bind_with (isPPTOn_bbsRedRunFromJStar P hbound₀ r adversary hadv)
  refine (hb.bind_with hfromB).congr fun inp => ?_
  rcases inp with ⟨n, d, pk₁Word, powerWords⟩
  rfl

/-! ### Length bounds and algebraic extraction lemmas -/

private def bbsPKLenBound (P : PairingGroupFamily) (c₀ c₁ d₀ d₁ r : ℕ) (d : P.G₀.Desc) : ℕ :=
  let B₀ := c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀
  let B₁ := c₁ * ((P.G₀.encDesc d).length + 1) ^ d₁
  2 * (2 * B₀ + 2 * (2 * B₀ + r * (2 * B₀ + 1) + 2) + 2) + B₁ + 2

private theorem computableInPolyTime_bbsPKLenBound (P : PairingGroupFamily) (c₀ c₁ d₀ d₁ r : ℕ) :
    ComputableInPolyTime (fun d : P.G₀.Desc => bbsPKLenBound P c₀ c₁ d₀ d₁ r d)
      P.G₀.encDesc encUnary := by
  have hdLen : ComputableInPolyTime (fun d : P.G₀.Desc => (P.G₀.encDesc d).length)
      P.G₀.encDesc encUnary :=
    ComputableInPolyTime.encoding_length P.G₀.encDesc
  have hB₀ : ComputableInPolyTime
      (fun d : P.G₀.Desc => c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀) P.G₀.encDesc encUnary := by
    fun_prop
  have hB₁ : ComputableInPolyTime
      (fun d : P.G₀.Desc => c₁ * ((P.G₀.encDesc d).length + 1) ^ d₁) P.G₀.encDesc encUnary := by
    fun_prop
  let B₀ : P.G₀.Desc → ℕ := fun d => c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀
  let B₁ : P.G₀.Desc → ℕ := fun d => c₁ * ((P.G₀.encDesc d).length + 1) ^ d₁
  have hinner : ComputableInPolyTime (fun d => 2 * B₀ d + r * (2 * B₀ d + 1) + 2)
      P.G₀.encDesc encUnary := by
    have h2 : ComputableInPolyTime (fun d => 2 * B₀ d) P.G₀.encDesc encUnary :=
      ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hB₀)
    have hr : ComputableInPolyTime (fun d => r * (2 * B₀ d + 1)) P.G₀.encDesc encUnary :=
      ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const r).prod
        (ComputableInPolyTime.unary_add.comp (h2.prod (ComputableInPolyTime.const 1))))
    exact ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_add.comp (h2.prod hr)).prod (ComputableInPolyTime.const 2))
  have hmid : ComputableInPolyTime
      (fun d => 2 * B₀ d + 2 * (2 * B₀ d + r * (2 * B₀ d + 1) + 2) + 2)
      P.G₀.encDesc encUnary := by
    have h2 : ComputableInPolyTime (fun d => 2 * B₀ d) P.G₀.encDesc encUnary :=
      ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hB₀)
    have hm : ComputableInPolyTime (fun d => 2 * (2 * B₀ d + r * (2 * B₀ d + 1) + 2))
        P.G₀.encDesc encUnary :=
      ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hinner)
    exact ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_add.comp (h2.prod hm)).prod (ComputableInPolyTime.const 2))
  have htop : ComputableInPolyTime
      (fun d => 2 * (2 * B₀ d + 2 * (2 * B₀ d + r * (2 * B₀ d + 1) + 2) + 2) + B₁ d + 2)
      P.G₀.encDesc encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_mul.comp
          ((ComputableInPolyTime.const 2).prod hmid)).prod hB₁)).prod
        (ComputableInPolyTime.const 2))
  exact htop.of_enc_eq fun _ => rfl

private theorem bbsPKWord_length_le (P : PairingGroupFamily) {c₀ c₁ d₀ d₁ : ℕ}
    (hbound₀ : ∀ d : P.G₀.Desc, ∀ u : P.G₀.Carrier d,
      (P.G₀.encode d u).length ≤ c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀)
    (hbound₁ : ∀ d : P.G₀.Desc, ∀ u : P.G₁.Carrier d,
      (P.G₁.encode d u).length ≤ c₁ * ((P.G₀.encDesc d).length + 1) ^ d₁)
    (d : P.G₀.Desc) (r : ℕ) (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d)
    (pk₁ : P.G₁.Carrier d) :
    (encPKPayload ((P.G₀.encode d g₀, P.G₀.encode d h₀,
        List.ofFn fun i => P.G₀.encode d (h i)), P.G₁.encode d pk₁)).length ≤
      bbsPKLenBound P c₀ c₁ d₀ d₁ r d := by
  let B₀ := c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀
  have hg₀ := hbound₀ d g₀
  have hh₀ := hbound₀ d h₀
  have hpk := hbound₁ d pk₁
  have hh := length_encList_le encBits (List.ofFn fun i : Fin r => P.G₀.encode d (h i)) (b := B₀)
    fun w hw => by
      rcases List.mem_ofFn.mp hw with ⟨i, rfl⟩
      exact hbound₀ d (h i)
  simp only [List.length_ofFn] at hh
  unfold encPKPayload encGroupTriple bbsPKLenBound
  dsimp only [B₀] at hh
  enc_len

private theorem addScaledNat_zmod_cast {q : ℕ} (hq : 0 < q) :
    ∀ (k acc : ℕ) (ms ys : List ℕ),
      ((addScaledNat q k acc ms ys : ℕ) : ZMod q) =
        (acc : ZMod q) + ∑ i : Fin k, (ms.getD i.val 0 : ZMod q) * (ys.getD i.val 0 : ZMod q)
  | 0, acc, _, _ => by simp [addScaledNat, modPos_eq hq, ZMod.natCast_mod]
  | k + 1, acc, ms, ys => by
    rw [addScaledNat, addScaledNat_zmod_cast hq k _ ms.tail ys.tail,
      Fin.sum_univ_succ, modPos_eq hq, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
    have hhd : ∀ xs : List ℕ, xs.headD 0 = xs.getD 0 0 := fun xs => by cases xs <;> simp
    have htail : ∀ (xs : List ℕ) (i : Fin k), xs.tail.getD i.val 0 = xs.getD i.succ.val 0 :=
      fun xs i => by cases xs <;> simp [List.getD]
    simp only [hhd, htail, Fin.val_zero]
    ring

private theorem omitIdx_length :
    ∀ (k : ℕ) (xs : List ℕ), k < xs.length → (omitIdx k xs).length = xs.length - 1
  | _, [], h => by simp at h
  | 0, _ :: xs, _ => by simp [omitIdx]
  | k + 1, a :: xs, h => by
    simp only [omitIdx, List.take_succ_cons, List.drop_succ_cons, List.cons_append,
      List.length_cons] at h ⊢
    have := omitIdx_length k xs (by omega)
    simp only [omitIdx] at this
    omega

private theorem omitIdx_getD_lt :
    ∀ (j k : ℕ) (xs : List ℕ), j < k → (omitIdx k xs).getD j 0 = xs.getD j 0
  | _, _, [], _ => by simp [omitIdx]
  | 0, k + 1, a :: xs, _ => by simp [omitIdx]
  | j + 1, k + 1, a :: xs, h => by
    simpa [omitIdx, List.getD] using omitIdx_getD_lt j k xs (by omega)

private theorem omitIdx_getD_ge :
    ∀ (j k : ℕ) (xs : List ℕ), k ≤ j → (omitIdx k xs).getD j 0 = xs.getD (j + 1) 0
  | j, 0, [], _ => by simp [omitIdx, List.getD]
  | j, 0, a :: xs, _ => by simp [omitIdx, List.getD]
  | 0, k + 1, _, h => by omega
  | j + 1, k + 1, [], _ => by simp [omitIdx, List.getD]
  | j + 1, k + 1, a :: xs, h => by
    simpa [omitIdx, List.getD] using omitIdx_getD_ge j k xs (by omega)

private theorem omitIdx_prod_roots {q : ℕ} (x : ZMod q) :
    ∀ (k : ℕ) (xs : List ℕ), k < xs.length →
      (x + (xs.getD k 0 : ZMod q)) * ((omitIdx k xs).map fun (t : ℕ) => x + (t : ZMod q)).prod =
        (xs.map fun (t : ℕ) => x + (t : ZMod q)).prod
  | _, [], h => by simp at h
  | 0, a :: xs, _ => by simp [omitIdx, List.getD]
  | k + 1, a :: xs, h => by
    have ih := omitIdx_prod_roots x k xs (by simpa using h)
    have hget : (a :: xs).getD (k + 1) 0 = xs.getD k 0 := by simp [List.getD]
    have hstep : omitIdx (k + 1) (a :: xs) = a :: omitIdx k xs := rfl
    rw [hget, hstep]
    change (x + (xs.getD k 0 : ZMod q)) *
        ((x + (a : ZMod q)) * ((omitIdx k xs).map fun (t : ℕ) => x + (t : ZMod q)).prod) =
      (x + (a : ZMod q)) * (xs.map fun (t : ℕ) => x + (t : ZMod q)).prod
    rw [← mul_assoc, mul_comm (x + (xs.getD k 0 : ZMod q)) (x + (a : ZMod q)), mul_assoc, ih]

private theorem omitTwoIdx_prod_roots {q : ℕ} (x : ZMod q) {jStar j : ℕ} {xs : List ℕ}
    (hjStar : jStar < xs.length) (hj : j < xs.length) (hne : j ≠ jStar) :
    (x + (xs.getD j 0 : ZMod q)) *
        ((omitTwoIdx jStar j xs).map fun (t : ℕ) => x + (t : ZMod q)).prod =
      ((omitIdx jStar xs).map fun (t : ℕ) => x + (t : ZMod q)).prod := by
  have hlen := omitIdx_length jStar xs hjStar
  dsimp only [omitTwoIdx]
  by_cases hlt : j < jStar
  · simp only [hlt, ↓reduceIte]
    rw [← omitIdx_getD_lt j jStar xs hlt]
    exact omitIdx_prod_roots x j (omitIdx jStar xs) (by omega)
  · have hge : jStar ≤ j - 1 := by omega
    simp only [hlt, ↓reduceIte]
    have hg := omitIdx_getD_ge (j - 1) jStar xs hge
    rw [show j - 1 + 1 = j by omega] at hg
    rw [← hg]
    exact omitIdx_prod_roots x (j - 1) (omitIdx jStar xs) (by omega)

private theorem evalPolyG₀_polyMulLinearMod (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    {qMax : ℕ} (x : ZMod (P.G₀.order d)) (a b : ℕ) (roots : List ℕ)
    (hlen : roots.length ≤ qMax) (powerWords : List (List Bool))
    (hpows : powerWords = List.ofFn fun i : Fin (qMax + 2) =>
      P.G₀.encode d ((x ^ i.val) • P.G₀.generator d)) :
    let q := P.G₀.order d
    evalPolyG₀ P d (polyMulLinearMod q a b (polyProdRootsMod q roots)) powerWords =
      P.G₀.encode d
        (((roots.map fun (t : ℕ) => x + (t : ZMod q)).prod * ((a : ZMod q) * x + (b : ZMod q))) •
          P.G₀.generator d) := by
  have hq : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
  have hlenM :
      (polyMulLinearMod (P.G₀.order d) a b (polyProdRootsMod (P.G₀.order d) roots)).length ≤
        powerWords.length := by
    rw [polyMulLinearMod_length, polyProdRootsMod_length, hpows, List.length_ofFn]
    omega
  dsimp only
  rw [evalPolyG₀_eq P d x _ powerWords hlenM (fun j hj => by
      subst hpows; rw [List.getElem_ofFn]),
    evalNatList_polyMulLinearMod hq, evalNatList_polyProdRootsMod hq]
  congr 2
  ring

private theorem mkBBSRedHWords_eq_ofFn (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    {qMax : ℕ} (x : ZMod (P.G₀.order d)) (roots : List ℕ) (hlen : roots.length ≤ qMax)
    (powerWords : List (List Bool))
    (hpows : powerWords = List.ofFn fun i : Fin (qMax + 2) =>
      P.G₀.encode d ((x ^ i.val) • P.G₀.generator d)) :
    ∀ (k : ℕ) (bs gs : List ℕ),
      let q := P.G₀.order d
      let fVal := (roots.map fun (t : ℕ) => x + (t : ZMod q)).prod
      mkBBSRedHWords P d (polyProdRootsMod q roots) powerWords k bs gs =
        List.ofFn fun i : Fin k =>
          P.G₀.encode d ((fVal * ((bs.getD i.val 0 : ZMod q) * x + (gs.getD i.val 0 : ZMod q))) •
            P.G₀.generator d)
  | 0, _, _ => by simp [mkBBSRedHWords]
  | k + 1, bs, gs => by
    simp only [mkBBSRedHWords, List.ofFn_succ, List.cons.injEq]
    refine ⟨?_, ?_⟩
    · have hhd : ∀ xs : List ℕ, xs.headD 0 = xs.getD 0 0 := fun xs => by cases xs <;> simp
      simp only [hhd]
      exact evalPolyG₀_polyMulLinearMod P d x (bs.getD 0 0) (gs.getD 0 0) roots hlen
        powerWords hpows
    · rw [mkBBSRedHWords_eq_ofFn P d x roots hlen powerWords hpows k bs.tail gs.tail]
      refine congrArg List.ofFn (funext fun i => ?_)
      have htail : ∀ xs : List ℕ, xs.tail.getD i.val 0 = xs.getD i.succ.val 0 := fun xs => by
        cases xs <;> simp [List.getD]
      rw [htail bs, htail gs]

private noncomputable def bbsRedParamsOf (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (x fVal bg gg b₀ g₀Exp : ZMod (P.G₀.order d)) (bs gs : Fin r → ZMod (P.G₀.order d)) :
    Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r :=
  toBBSParams P d r ((fVal * (bg * x + gg)) • P.G₀.generator d)
    ((fVal * (b₀ * x + g₀Exp)) • P.G₀.generator d)
    fun i => (fVal * (bs i * x + gs i)) • P.G₀.generator d

private theorem msgCommit_bbsRedParamsOf (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (x fVal bg gg b₀ g₀Exp : ZMod (P.G₀.order d)) (bs gs : Fin r → ZMod (P.G₀.order d))
    (s : ZMod (P.G₀.order d)) (m : Fin r → ZMod (P.G₀.order d)) :
    msgCommit (bbsRedParamsOf P d r x fVal bg gg b₀ g₀Exp bs gs) s m =
      (fVal * ((bg + s * b₀ + ∑ i : Fin r, m i * bs i) * x +
        (gg + s * g₀Exp + ∑ i : Fin r, m i * gs i))) • P.G₀.generator d := by
  dsimp only [msgCommit, bbsRedParamsOf, toBBSParams]
  simp only [smul_smul, ← Finset.sum_smul, ← add_smul]
  congr 1
  have hs : (∑ i : Fin r, m i * (fVal * (bs i * x + gs i))) =
      ∑ i : Fin r, (fVal * x * (m i * bs i) + fVal * (m i * gs i)) := by
    congr 1 with i
    ring
  rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

private theorem omitIdx_length_le (k : ℕ) (xs : List ℕ) : (omitIdx k xs).length ≤ xs.length := by
  unfold omitIdx
  rw [List.length_append, List.length_take, List.length_drop]
  omega

private theorem bbsRedPrepareEnv_fRoots_len (P : DecodablePairingGroupFamily) (r : ℕ)
    (base : BBSRedBase P.toPairingGroupFamily) (b : Bool) (jStar : ℕ) (exps : List ℕ) :
    (bbsRedPrepareEnv P r base b jStar exps).pre.fRoots.length ≤ base.powerWords.length - 2 := by
  dsimp only [bbsRedPrepareEnv]
  have hesLen : (((exps.drop (4 + 2 * r)).take (base.powerWords.length - 2)).map
      (· % P.G₀.order base.d)).length ≤ base.powerWords.length - 2 := by
    simp only [List.length_map, List.length_take]
    exact Nat.min_le_left _ _
  split_ifs
  · exact (omitIdx_length_le _ _).trans hesLen
  · exact hesLen

private theorem bbsRedPrepareEnv_pkWord (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d))
    (b : Bool) (jStar : ℕ) (exps : List ℕ) :
    let pk₁Word := P.G₁.encode d (x • P.G₁.generator d)
    let powerWords := List.ofFn fun i : Fin (qMax + 2) =>
      P.G₀.encode d ((x ^ i.val) • P.G₀.generator d)
    let env := bbsRedPrepareEnv P r ⟨n, d, pk₁Word, powerWords⟩ b jStar exps
    let fVal := (env.pre.fRoots.map fun (t : ℕ) => x + (t : ZMod (P.G₀.order d))).prod
    let params := bbsRedParamsOf P.toPairingGroupFamily d r x fVal
      env.masks.bg env.masks.gg env.masks.b₀ env.masks.g₀Exp
      (fun i => (env.vecs.bs.getD i.val 0 : ZMod (P.G₀.order d)))
      (fun i => (env.vecs.gs.getD i.val 0 : ZMod (P.G₀.order d)))
    env.pre.pkWord = encPKPayload ((P.G₀.encode d params.g₀, P.G₀.encode d params.h₀,
      List.ofFn fun i => P.G₀.encode d (params.h i)), pk₁Word) := by
  intro pk₁Word powerWords env fVal params
  have hlen : env.pre.fRoots.length ≤ qMax := by
    have h0 := bbsRedPrepareEnv_fRoots_len P r ⟨n, d, pk₁Word, powerWords⟩ b jStar exps
    simpa only [powerWords, List.length_ofFn, Nat.add_sub_cancel] using h0
  have hg₀ := evalPolyG₀_polyMulLinearMod P d x env.masks.bg env.masks.gg env.pre.fRoots
    hlen powerWords rfl
  have hh₀ := evalPolyG₀_polyMulLinearMod P d x env.masks.b₀ env.masks.g₀Exp env.pre.fRoots
    hlen powerWords rfl
  have hhW := mkBBSRedHWords_eq_ofFn P d x env.pre.fRoots hlen powerWords rfl
    r env.vecs.bs env.vecs.gs
  dsimp only [env, bbsRedPrepareEnv] at hg₀ hh₀ hhW ⊢
  rw [hg₀, hh₀, hhW]
  rfl

private theorem bbsVectorVerify_unpack (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d) (pk₁ : P.G₁.Carrier d)
    (msgWord sigWord : List Bool)
    (hver : bbsVectorVerify P d r
      (encPKPayload ((P.G₀.encode d g₀, P.G₀.encode d h₀,
        List.ofFn fun i => P.G₀.encode d (h i)), P.G₁.encode d pk₁))
      msgWord sigWord = true) :
    ∃ (m : Fin r → ZMod (P.G₀.order d)) (a : P.G₀.Carrier d) (e s : ZMod (P.G₀.order d)),
      msgWord = encodeMsgVector m ∧
        sigWord = encSigPayload (P.G₀.encode d a, e.val, s.val) ∧
        Verify (toBBSParams P.toPairingGroupFamily d r g₀ h₀ h) pk₁ m ⟨a, e, s⟩ := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let q := P.G₀.order d
  have hver0 := hver
  dsimp only [bbsVectorVerify] at hver0
  rw [pkPayloadDecoder.decode_enc] at hver0
  cases hm : natListDecoder.decode msgWord with
  | none => simp [hm] at hver0
  | some mNats =>
    cases hsig : sigPayloadDecoder.decode sigWord with
    | none => simp [hm, hsig] at hver0
    | some sigVal =>
      rcases sigVal with ⟨aWord, eNat, sNat⟩
      simp only [hm, hsig] at hver0
      split_ifs at hver0 with hok
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hok
      have hmLen : mNats.length = r := hok.1.1.1.1.2
      have hmLt : ∀ v ∈ mNats, v < q := hok.1.1.1.2
      have haElem : P.isElem₀ (d, aWord) = true := hok.1.1.2
      have heLt : eNat < q := hok.1.2
      have hsLt : sNat < q := hok.2
      cases hdec : P.decode₀ d aWord with
      | none => simp [DecodablePairingGroupFamily.isElem₀,
          DecodablePrimeOrderGroupFamily.isElem, DecodablePairingGroupFamily.toDecodableG₀,
          hdec] at haElem
      | some a =>
        have haW : aWord = P.G₀.encode d a := P.encode_eq_of_decode₀_eq_some hdec
        let m : Fin r → ZMod q := fun i => (mNats.getD i.val 0 : ZMod q)
        have hmList : mNats = List.ofFn fun i : Fin r => (m i).val :=
          List.ext_getElem (by simp [hmLen]) fun i hi1 _ => by
            have hiLt := hmLt mNats[i] (List.getElem_mem hi1)
            simp [m, ZMod.val_natCast, Nat.mod_eq_of_lt hiLt, List.getD_eq_getElem?_getD, hi1]
        have hmEnc : msgWord = encodeMsgVector m := by
          have hdecM := ((natListDecoder.decode_eq_some_iff msgWord mNats).mp hm).symm
          rw [hdecM, hmList]
          rfl
        let e : ZMod q := (eNat : ZMod q)
        let s : ZMod q := (sNat : ZMod q)
        have heVal : e.val = eNat := by simp [e, ZMod.val_natCast, Nat.mod_eq_of_lt heLt]
        have hsVal : s.val = sNat := by simp [s, ZMod.val_natCast, Nat.mod_eq_of_lt hsLt]
        have hsigEnc : sigWord = encSigPayload (P.G₀.encode d a, e.val, s.val) := by
          rw [← haW, heVal, hsVal]
          exact ((sigPayloadDecoder.decode_eq_some_iff sigWord _).mp hsig).symm
        rw [hmEnc, hsigEnc] at hver
        exact ⟨m, a, e, s, hmEnc, hsigEnc,
          (bbsVectorVerify_encode_iff P d r g₀ h₀ h pk₁ m ⟨a, e, s⟩).mp hver⟩

private theorem bbsRedPost_negE_chk (P : PairingGroupFamily) (d : P.G₀.Desc)
    (x eStar : ZMod (P.G₀.order d)) :
    let q := P.G₀.order d
    let negE := modPos q (q - modPos q eStar.val)
    (P.G₁.smul (d, negE, P.G₁.encode d (P.G₁.generator d)) ==
        P.G₁.encode d (x • P.G₁.generator d)) = decide (x + eStar = 0) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hqPos : 0 < P.G₀.order d := hprime.elim.pos
  have hnegE : ((modPos (P.G₀.order d)
      (P.G₀.order d - modPos (P.G₀.order d) eStar.val) : ℕ) : ZMod (P.G₀.order d)) = -eStar := by
    rw [modPos_eq hqPos, modPos_eq hqPos, ZMod.natCast_mod,
      Nat.cast_sub (Nat.mod_lt eStar.val hqPos).le, ZMod.natCast_self, ZMod.natCast_mod,
      ZMod.natCast_zmod_val, zero_sub]
  dsimp only
  rw [P.G₁.smul_encode, hnegE]
  by_cases hxe : x + eStar = 0
  · rw [show -eStar = x by linear_combination -hxe]; simp [hxe]
  · have hne : P.G₁.encode d (-eStar • P.G₁.generator d) ≠
        P.G₁.encode d (x • P.G₁.generator d) := fun h =>
      hxe (by linear_combination -(P.G₁.toFamily.smul_generator_injective d
        (P.G₁.encode_injective d h)))
    rw [beq_false_of_ne hne]; simp [hxe]

private theorem bbsRedPost_qsdhWin_of_rem_ne (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d))
    (b : Bool) (jStar : ℕ) (exps : List ℕ)
    {mStar : Fin r → ZMod (P.G₀.order d)} {aStar : P.G₀.Carrier d}
    {eStar sStar : ZMod (P.G₀.order d)} :
    let q := P.G₀.order d
    let pk₁Word := P.G₁.encode d (x • P.G₁.generator d)
    let powerWords := List.ofFn fun i : Fin (qMax + 2) =>
      P.G₀.encode d ((x ^ i.val) • P.G₀.generator d)
    let env := bbsRedPrepareEnv P r ⟨n, d, pk₁Word, powerWords⟩ b jStar exps
    let mNats := List.ofFn fun i : Fin r => (mStar i).val
    let BNat := modPos q (env.masks.bg + sStar.val * env.masks.b₀ +
      addScaledNat q r 0 mNats env.vecs.bs)
    let CNat := modPos q (env.masks.gg + sStar.val * env.masks.g₀Exp +
      addScaledNat q r 0 mNats env.vecs.gs)
    let divRes := polyDivLinearMod q eStar.val (polyMulLinearMod q BNat CNat env.pre.fCoeffs)
    let fVal := (env.pre.fRoots.map fun (t : ℕ) => x + (t : ZMod q)).prod
    let params := bbsRedParamsOf P.toPairingGroupFamily d r x fVal
      env.masks.bg env.masks.gg env.masks.b₀ env.masks.g₀Exp
      (fun i => (env.vecs.bs.getD i.val 0 : ZMod q))
      (fun i => (env.vecs.gs.getD i.val 0 : ZMod q))
    Verify params (x • P.G₁.generator d) mStar ⟨aStar, eStar, sStar⟩ →
    x + eStar ≠ 0 →
    (BNat : ZMod q) = env.masks.bg + sStar * env.masks.b₀ +
      ∑ i : Fin r, mStar i * (env.vecs.bs.getD i.val 0 : ZMod q) →
    (CNat : ZMod q) = env.masks.gg + sStar * env.masks.g₀Exp +
      ∑ i : Fin r, mStar i * (env.vecs.gs.getD i.val 0 : ZMod q) →
    divRes.2 ≠ 0 →
    qsdhWin P.toPairingGroupFamily d x
      (encNat (modPos q eStar.val), P.G₀.smul (d, BinaryGcd.modInv divRes.2 q,
        P.G₀.add (d, P.G₀.encode d aStar,
          P.G₀.smul (d, q - 1, evalPolyG₀ P d divRes.1 powerWords)))) = true := by
  intro q pk₁Word powerWords env mNats BNat CNat divRes fVal params hver hxe hB hC hremNat
  have hprime : Fact q.Prime := ⟨P.G₀.prime_order d⟩
  have hqPos : 0 < q := hprime.elim.pos
  have hlenQ : divRes.1.length ≤ powerWords.length := by
    have h0 := bbsRedPrepareEnv_fRoots_len P r ⟨n, d, pk₁Word, powerWords⟩ b jStar exps
    have h1 : env.pre.fRoots.length ≤ qMax := by
      simpa only [powerWords, List.length_ofFn, Nat.add_sub_cancel] using h0
    have hfc : env.pre.fCoeffs = polyProdRootsMod q env.pre.fRoots := rfl
    rw [show divRes = polyDivLinearMod q eStar.val (polyMulLinearMod q BNat CNat env.pre.fCoeffs)
      from rfl, polyDivLinearMod_length, polyMulLinearMod_length, hfc, polyProdRootsMod_length,
      show powerWords.length = qMax + 2 from List.length_ofFn]
    omega
  have hqG₀ : evalPolyG₀ P d divRes.1 powerWords =
      P.G₀.encode d (evalNatList divRes.1 x • P.G₀.generator d) :=
    evalPolyG₀_eq P d x divRes.1 powerWords hlenQ fun j hj => by
      dsimp only [powerWords]; rw [List.getElem_ofFn]
  have hdivId : evalNatList divRes.1 x * (x + eStar) + (divRes.2 : ZMod q) =
      fVal * ((BNat : ZMod q) * x + (CNat : ZMod q)) := by
    have hd := evalNatList_polyDivLinearMod hqPos eStar.val
      (polyMulLinearMod q BNat CNat env.pre.fCoeffs) x
    rw [ZMod.natCast_zmod_val] at hd
    rw [show divRes = _ from rfl, ← hd, evalNatList_polyMulLinearMod hqPos,
      show evalNatList env.pre.fCoeffs x = fVal from evalNatList_polyProdRootsMod hqPos _ x,
      mul_comm]
  have hdiff : P.G₀.add (d, P.G₀.encode d aStar,
      P.G₀.smul (d, q - 1, evalPolyG₀ P d divRes.1 powerWords)) =
      P.G₀.encode d (((x + eStar)⁻¹ * (divRes.2 : ZMod q)) • P.G₀.generator d) := by
    have haEq : aStar = (x + eStar)⁻¹ • (msgCommit params sStar mStar) := by
      have heq := eq_signVal_of_verify params (toBBSParams_nondegenerate P.toPairingGroupFamily d)
        x mStar ⟨aStar, eStar, sStar⟩ hxe hver
      simpa [signVal] using congrArg Sig.A heq
    have hcomm := msgCommit_bbsRedParamsOf P.toPairingGroupFamily d r x fVal
      env.masks.bg env.masks.gg env.masks.b₀ env.masks.g₀Exp
      (fun i => (env.vecs.bs.getD i.val 0 : ZMod q))
      (fun i => (env.vecs.gs.getD i.val 0 : ZMod q)) sStar mStar
    have hqm1 : ((q - 1 : ℕ) : ZMod q) = -1 := by
      rw [Nat.cast_sub hprime.elim.one_lt.le, ZMod.natCast_self, Nat.cast_one, zero_sub]
    rw [hqG₀, P.G₀.smul_encode, P.G₀.add_encode, haEq, hcomm, smul_smul, hqm1, smul_smul,
      ← add_smul]
    congr 1
    rw [← hB, ← hC, ← hdivId, mul_add, mul_left_comm _ (evalNatList divRes.1 x),
      inv_mul_cancel₀ hxe, mul_one, neg_one_mul, add_right_comm, add_neg_cancel, zero_add]
  have hcop : Nat.Coprime divRes.2 q :=
    (hprime.elim.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hremNat)
        (polyDivLinearMod_snd_lt hqPos eStar.val _))).symm
  have hinvR : ((BinaryGcd.modInv divRes.2 q : ℕ) : ZMod q) * (divRes.2 : ZMod q) = 1 := by
    have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (BinaryGcd.mul_modInv_modEq_one hqPos hcop)
    push_cast at hm; rw [mul_comm]; exact hm
  have houtA : P.G₀.smul (d, BinaryGcd.modInv divRes.2 q,
      P.G₀.add (d, P.G₀.encode d aStar,
        P.G₀.smul (d, q - 1, evalPolyG₀ P d divRes.1 powerWords))) =
      P.G₀.encode d ((x + eStar)⁻¹ • P.G₀.generator d) := by
    rw [hdiff, P.G₀.smul_encode, smul_smul]; congr 2
    calc ((BinaryGcd.modInv divRes.2 q : ℕ) : ZMod q) * ((x + eStar)⁻¹ * (divRes.2 : ZMod q))
        = (((BinaryGcd.modInv divRes.2 q : ℕ) : ZMod q) * (divRes.2 : ZMod q)) * (x + eStar)⁻¹ :=
          by ring
      _ = (x + eStar)⁻¹ := by rw [hinvR, one_mul]
  rw [houtA, qsdhWin, modPos_eq hqPos, ← ZMod.val_natCast, ZMod.natCast_zmod_val,
    scalarModDecoder_encNat]
  simp only [decide_eq_true_eq]
  refine ⟨hxe, (x + eStar)⁻¹ • P.G₀.generator d, rfl, ?_⟩
  rw [smul_smul, mul_inv_cancel₀ hxe, one_smul]

private theorem bbsRedPost_qsdhWin_of_verify (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d))
    (b : Bool) (jStar : ℕ) (exps : List ℕ)
    {mStar : Fin r → ZMod (P.G₀.order d)} {aStar : P.G₀.Carrier d}
    {eStar sStar : ZMod (P.G₀.order d)} :
    let q := P.G₀.order d
    let pk₁Word := P.G₁.encode d (x • P.G₁.generator d)
    let powerWords := List.ofFn fun i : Fin (qMax + 2) =>
      P.G₀.encode d ((x ^ i.val) • P.G₀.generator d)
    let env := bbsRedPrepareEnv P r ⟨n, d, pk₁Word, powerWords⟩ b jStar exps
    let fVal := (env.pre.fRoots.map fun (t : ℕ) => x + (t : ZMod q)).prod
    let params := bbsRedParamsOf P.toPairingGroupFamily d r x fVal
      env.masks.bg env.masks.gg env.masks.b₀ env.masks.g₀Exp
      (fun i => (env.vecs.bs.getD i.val 0 : ZMod q))
      (fun i => (env.vecs.gs.getD i.val 0 : ZMod q))
    let BStar : ZMod q := env.masks.bg + sStar * env.masks.b₀ +
      ∑ i : Fin r, mStar i * (env.vecs.bs.getD i.val 0 : ZMod q)
    let CStar : ZMod q := env.masks.gg + sStar * env.masks.g₀Exp +
      ∑ i : Fin r, mStar i * (env.vecs.gs.getD i.val 0 : ZMod q)
    let msgWord := encodeMsgVector mStar
    let sigWord := encSigPayload (P.G₀.encode d aStar, eStar.val, sStar.val)
    Verify params (x • P.G₁.generator d) mStar ⟨aStar, eStar, sStar⟩ →
    (x + eStar = 0 ∨ (BStar * (-eStar) + CStar) *
      (env.pre.fRoots.map fun (t : ℕ) => (t : ZMod q) - eStar).prod ≠ 0) →
    qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env (msgWord, sigWord)) = true := by
  intro q pk₁Word powerWords env fVal params BStar CStar msgWord sigWord hver hok
  have hprime : Fact q.Prime := ⟨P.G₀.prime_order d⟩
  have hqPos : 0 < q := hprime.elim.pos
  have hpkW := bbsRedPrepareEnv_pkWord P r n d (qMax := qMax) x b jStar exps
  have hverW : bbsVectorVerify P d r env.pre.pkWord msgWord sigWord = true := by
    rw [hpkW]
    exact (bbsVectorVerify_encode_iff P d r params.g₀ params.h₀ params.h
      (x • P.G₁.generator d) mStar ⟨aStar, eStar, sStar⟩).mpr hver
  have hbaseD : env.base.d = d := rfl
  have hbaseP1 : env.base.pk₁Word = pk₁Word := rfl
  have hbasePW : env.base.powerWords = powerWords := rfl
  dsimp only [bbsRedPost]
  rw [hbaseD, hbaseP1, hbasePW]
  simp only [hverW, ↓reduceIte]
  dsimp only [msgWord, encodeMsgVector, sigWord]
  rw [natListDecoder.decode_enc, sigPayloadDecoder.decode_enc]
  dsimp only
  rw [bbsRedPost_negE_chk P.toPairingGroupFamily d x eStar]
  by_cases hxe : x + eStar = 0
  · rw [decide_eq_true hxe]
    simp only [↓reduceIte, qsdhWin]
    have hq0 : 0 < P.G₀.order d := hprime.elim.pos
    rw [modPos_eq hq0]
    have hword : encNat ((eStar.val + 1) % P.G₀.order d) =
        encNat (eStar + 1 : ZMod (P.G₀.order d)).val := by
      simp [ZMod.val_add, ZMod.val_one]
    rw [hword, scalarModDecoder_encNat]
    simp only [decide_eq_true_eq]
    refine ⟨by rw [show x + (eStar + 1) = 1 by linear_combination hxe]; exact one_ne_zero,
      P.G₀.generator d, rfl,
      by rw [show x + (eStar + 1) = 1 by linear_combination hxe, one_smul]⟩
  · have hremNZ : (BStar * (-eStar) + CStar) *
        (env.pre.fRoots.map fun (t : ℕ) => (t : ZMod q) - eStar).prod ≠ 0 := by
      rcases hok with h0 | hrem
      · exact absurd h0 hxe
      · exact hrem
    let mNats := List.ofFn fun i : Fin r => (mStar i).val
    let BNat := modPos q (env.masks.bg + sStar.val * env.masks.b₀ +
      addScaledNat q r 0 mNats env.vecs.bs)
    let CNat := modPos q (env.masks.gg + sStar.val * env.masks.g₀Exp +
      addScaledNat q r 0 mNats env.vecs.gs)
    have hgetM : ∀ i : Fin r, (mNats.getD i.val 0 : ZMod q) = mStar i := fun i => by
      simp [mNats, List.getD_eq_getElem?_getD]
    have hB : (BNat : ZMod q) = BStar := by
      simp only [BNat, modPos_eq hqPos, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
        ZMod.natCast_zmod_val, addScaledNat_zmod_cast hqPos, hgetM, Nat.cast_zero, zero_add]
      rfl
    have hC : (CNat : ZMod q) = CStar := by
      simp only [CNat, modPos_eq hqPos, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
        ZMod.natCast_zmod_val, addScaledNat_zmod_cast hqPos, hgetM, Nat.cast_zero, zero_add]
      rfl
    let hCoeffs := polyMulLinearMod q BNat CNat env.pre.fCoeffs
    let divRes := polyDivLinearMod q eStar.val hCoeffs
    have hremCast : (divRes.2 : ZMod q) = (BStar * (-eStar) + CStar) *
        (env.pre.fRoots.map fun (t : ℕ) => (t : ZMod q) - eStar).prod := by
      have hf : evalNatList env.pre.fCoeffs (-eStar) =
          (env.pre.fRoots.map fun (t : ℕ) => (t : ZMod q) - eStar).prod := by
        dsimp only [env, bbsRedPrepareEnv]
        rw [evalNatList_polyProdRootsMod hqPos]
        congr 1
        exact List.map_congr_left fun t _ => (sub_eq_neg_add (t : ZMod q) eStar).symm
      rw [← evalNatList_neg_eq_rem hqPos eStar.val hCoeffs, evalNatList_polyMulLinearMod hqPos,
        hB, hC, ZMod.natCast_zmod_val, hf, mul_comm]
    have hremNat : divRes.2 ≠ 0 := fun h0 => by
      rw [h0, Nat.cast_zero] at hremCast; exact hremNZ hremCast.symm
    have hdivF : ((polyDivLinearMod (P.G₀.order d) eStar.val
        (polyMulLinearMod (P.G₀.order d) BNat CNat env.pre.fCoeffs)).2 == 0) = false :=
      beq_false_of_ne hremNat
    rw [decide_eq_false hxe]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hdivF]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact bbsRedPost_qsdhWin_of_rem_ne P r n d x b jStar exps hver hxe hB hC hremNat

/-! ### Statistical oracle hops and tape equivalence -/

private theorem closeTo_runWith_of_isQueryBounded {Operation α State : Type}
    (h₁ h₂ : Operation × List Bool → StateT State PMF (List Bool))
    {ε : ℝ≥0∞} (hstep : ∀ q s, CloseTo (h₁ q s) (h₂ q s) ε)
    {Q : ℕ} {prog : WordOracleComp Operation α} (hQ : prog.IsQueryBounded Q) (s : State) :
    CloseTo (ProbOracleComp.runWith h₁ prog s) (ProbOracleComp.runWith h₂ prog s)
      ((Q : ℝ≥0∞) * ε) := by
  induction hQ generalizing s with
  | pure a Q =>
    simp only [ProbOracleComp.runWith_pure]
    exact (CloseTo.refl _).mono bot_le
  | liftBind q cont Q _ ih =>
    rcases q with k | extQ
    · simp only [Sum.elim_inl, add_zero, ProbOracleComp.runWith_eq_run_interpret,
        interp_norm, pmf_norm]
      exact CloseTo.bind_right _ fun r _ => by
        simpa only [← ProbOracleComp.runWith_eq_run_interpret] using ih r s
    · simp only [Sum.elim_inr, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm]
      rw [add_comm ((Q : ℝ≥0∞) * ε) ε]
      exact CloseTo.bind (hstep extQ s) fun res _ => by
        simpa only [← ProbOracleComp.runWith_eq_run_interpret] using ih res.1 res.2


private theorem closeTo_eval_replicateFin_sampleExp (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ) :
    CloseTo (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d)))
      ((ProbComp.eval (OracleComp.replicateFin r (P.G₀.sampleExp n d))).map
        fun v i => (v i : ZMod (P.G₀.order d)))
      (((r : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have hunif : Probability.PMF.piFin (fun _ : Fin r => PMF.uniformOfFintype (ZMod (P.G₀.order d))) =
      PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d)) := by
    simpa only [ProbComp.eval_uniform] using
      (ProbComp.eval_pi_eq_piFin
        (fun _ : Fin r => ProbComp.uniform (ZMod (P.G₀.order d)))).symm.trans
        ProbComp.eval_pi_uniform
  have hmap : ((ProbComp.eval (OracleComp.replicateFin r (P.G₀.sampleExp n d))).map
      fun v i => (v i : ZMod (P.G₀.order d))) =
      Probability.PMF.piFin fun _ : Fin r =>
        (ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod (P.G₀.order d)) := by
    rw [OracleComp.replicateFin_eq_pi,
      ← ProbComp.eval_pi_map (fun _ : Fin r => P.G₀.sampleExp n d)
        (fun _ (u : ℕ) => (u : ZMod (P.G₀.order d))),
      ProbComp.eval_pi_eq_piFin]
    exact congrArg Probability.PMF.piFin (funext fun i => ProbComp.eval_map _ _)
  rw [← hunif, hmap]
  have hcomp : ∀ _ : Fin r,
      CloseTo (PMF.uniformOfFintype (ZMod (P.G₀.order d)))
        ((ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod (P.G₀.order d)))
        ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := fun _ => by
    simpa only [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
      ENNReal.coe_ofNat] using P.G₀.closeTo_uniform_sampleExp n d
  simpa only [Fintype.card_fin, nsmul_eq_mul, ← ENNReal.coe_natCast, ← ENNReal.coe_mul,
    mul_one_div] using CloseTo.piFin hcomp

private noncomputable def bbsUniformWordOracle (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ)
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (x : ZMod (P.G₀.order d)) (req : Unit × List Bool) :
    StateT (List (ZMod (P.G₀.order d) × List Bool)) PMF (List Bool) := fun queried =>
  let q := P.G₀.order d
  match decodeMsgVector q r req.2 with
  | none => PMF.pure ([], queried)
  | some m =>
    (PMF.uniformOfFintype (ZMod q)).bind fun e =>
      (ProbComp.eval (P.G₀.sampleExp n d)).map fun sRaw : ℕ =>
        if x + e = 0 then ([], (e, req.2) :: queried)
        else
          let s : ZMod q := (sRaw : ZMod q)
          (encSigPayload (P.G₀.encode d (signVal params x m e s).A, e.val, s.val),
            (e, req.2) :: queried)

private noncomputable def bbsUniformWordGame (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r : ℕ) (adversary : Forger) (n : ℕ) : Game :=
  let q := P.G₀.order d
  (PMF.uniformOfFintype (Fin (r + 3) → ZMod q)).bind fun v =>
    let g₀ := v 0 • P.G₀.generator d
    let h₀ := v 1 • P.G₀.generator d
    let x := v 2
    let h : Fin r → P.G₀.Carrier d := fun i => v ⟨i.val + 3, by omega⟩ • P.G₀.generator d
    let params := toBBSParams P.toPairingGroupFamily d r g₀ h₀ h
    let pkWord := encPKPayload ((P.G₀.encode d g₀, P.G₀.encode d h₀,
      List.ofFn fun i => P.G₀.encode d (h i)), P.G₁.encode d (x • P.G₁.generator d))
    (ProbOracleComp.runWith (bbsUniformWordOracle P n d r params x)
      (adversary n pkWord) []).map fun ((msgWord, sigWord), queried) =>
      isMsgVector q r msgWord &&
        !((queried.map Prod.snd).contains msgWord) &&
        bbsVectorVerify P d r pkWord msgWord sigWord

private theorem closeTo_bind_eq_except {α β : Type} [Fintype α] [Nonempty α]
    (p₀ : α) (f g : α → PMF β) (hagree : ∀ a : α, a ≠ p₀ → f a = g a) :
    CloseTo ((PMF.uniformOfFintype α).bind f) ((PMF.uniformOfFintype α).bind g)
      ((1 / (Fintype.card α : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  classical
  have hc := CloseTo.bind_right_tsum (PMF.uniformOfFintype α)
    (f := f) (g := g) (err := fun a => if a = p₀ then 1 else 0) fun a _ => by
      by_cases ha : a = p₀
      · simp only [ha, ↓reduceIte]
        intro E
        have hle1 : (f p₀).toOuterMeasure E ≤ 1 := by
          rw [PMF.toOuterMeasure_apply]
          calc ∑' x, E.indicator (f p₀) x ≤ ∑' x, (f p₀) x :=
                tsum_le_tsum fun x => Set.indicator_apply_le fun _ => le_rfl
            _ = 1 := PMF.tsum_coe _
        exact hle1.trans le_add_self
      · simp only [ha, ↓reduceIte, hagree a ha]
        exact CloseTo.refl _
  refine hc.mono (le_of_eq ?_)
  rw [tsum_fintype, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p₀)]
  have hzero : ∑ a ∈ Finset.univ.erase p₀,
      (PMF.uniformOfFintype α) a * (if a = p₀ then (1 : ℝ≥0∞) else 0) = 0 :=
    Finset.sum_eq_zero fun a ha => by simp [Finset.ne_of_mem_erase ha]
  simp [PMF.uniformOfFintype_apply, Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

private theorem bind_uniform_decide_eq_le {α β : Type} [Fintype α] [Nonempty α]
    (p₀ : α) (f : α → PMF β) (pred : α → β → Bool) (hbad : ∀ a b, pred a b = true → a = p₀) :
    ((PMF.uniformOfFintype α).bind fun a => (f a).map (pred a)) true ≤
      ((1 / (Fintype.card α : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  classical
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype]
  have hzero : ∑ a ∈ Finset.univ.erase p₀,
      (Fintype.card α : ℝ≥0∞)⁻¹ * ((f a).map (pred a)) true = 0 :=
    Finset.sum_eq_zero fun a ha => by
      have hz : ((f a).map (pred a)) true = 0 := by
        rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
        rintro ⟨b, _, hb⟩
        exact Finset.ne_of_mem_erase ha (hbad a b hb)
      simp [hz]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p₀), hzero, add_zero]
  simpa [one_div, ENNReal.coe_div, Nat.cast_ne_zero.mpr Fintype.card_ne_zero] using
    mul_le_mul_right (PMF.coe_le_one ((f p₀).map (pred p₀)) true) (Fintype.card α : ℝ≥0∞)⁻¹

private theorem bbsVectorSign_word_cast_eq (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r : ℕ) (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d)
    (x : ZMod (P.G₀.order d)) (m : Fin r → ZMod (P.G₀.order d)) (eRaw sRaw : ℕ) :
    let q := P.G₀.order d
    let params := toBBSParams P.toPairingGroupFamily d r g₀ h₀ h
    let eNat := (nonzeroModOrOne q (x.val + eRaw) + (q - x.val % q)) % q
    let sNat := sRaw % q
    let e : ZMod q := (if (eRaw : ZMod q) + x = 0 then 1 else (eRaw : ZMod q) + x) - x
    encSigPayload (P.G₀.smul (d, BinaryGcd.modInv ((x.val + eNat) % q) q,
      addScaledList₀ P.toPairingGroupFamily d (r + 1) (P.G₀.encode d g₀)
        (sNat :: List.ofFn fun i => (m i).val)
        (P.G₀.encode d h₀ :: List.ofFn fun i => P.G₀.encode d (h i))), eNat, sNat) =
      encSigPayload (P.G₀.encode d (signVal params x m e (sRaw : ZMod q)).A,
        e.val, ((sRaw : ZMod q)).val) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q params eNat sNat e
  have hqPos : 0 < q := hprime.elim.pos
  have hnz : ((nonzeroModOrOne q (x.val + eRaw) : ℕ) : ZMod q) =
      if (eRaw : ZMod q) + x = 0 then 1 else (eRaw : ZMod q) + x := by
    unfold nonzeroModOrOne
    have hsum : (((x.val + eRaw) : ℕ) : ZMod q) = (eRaw : ZMod q) + x := by
      push_cast; rw [ZMod.natCast_zmod_val, add_comm]
    have hmod0 : ((x.val + eRaw) % q == 0) = true ↔ (eRaw : ZMod q) + x = 0 := by
      rw [beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff, hsum]
    by_cases h0 : (eRaw : ZMod q) + x = 0
    · have h0' : ((x.val + eRaw) % q == 0) = true := hmod0.mpr h0
      simp [h0, h0']
    · have h0' : ¬ ((x.val + eRaw) % q == 0) = true := fun h1 => h0 (hmod0.mp h1)
      simp [h0, h0', ZMod.natCast_mod, hsum]
  have heCast : (eNat : ZMod q) = e := by
    dsimp only [eNat, e]
    rw [ZMod.natCast_mod, Nat.cast_add, hnz, Nat.cast_sub (Nat.mod_lt _ hqPos).le,
      ZMod.natCast_self, ZMod.natCast_mod, ZMod.natCast_zmod_val]
    ring
  have heVal : eNat = e.val := by
    rw [← heCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ hqPos)]
  have hxeNE : x + e ≠ 0 := by
    dsimp only [e]; split_ifs with hz
    · simp
    · simpa [add_sub_cancel, add_comm] using hz
  have hxMod : ((x.val + eNat) % q : ℕ) ≠ 0 := fun h0 => by
    apply hxeNE
    have h1 := (ZMod.natCast_eq_zero_iff (x.val + eNat) q).mpr (Nat.dvd_of_mod_eq_zero h0)
    push_cast at h1; rwa [ZMod.natCast_zmod_val, heCast] at h1
  have hcop : Nat.Coprime ((x.val + eNat) % q) q :=
    (hprime.elim.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hxMod) (Nat.mod_lt _ hqPos))).symm
  have hinv : ((BinaryGcd.modInv ((x.val + eNat) % q) q : ℕ) : ZMod q) = (x + e)⁻¹ := by
    have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (BinaryGcd.mul_modInv_modEq_one hqPos hcop)
    push_cast at hm
    rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val, heCast] at hm
    exact eq_inv_of_mul_eq_one_right hm
  have hsVal : sNat = ((sRaw : ZMod q)).val := by simp [sNat, ZMod.val_natCast]
  have hcomm := addScaledList₀_msgCommit P.toPairingGroupFamily d r g₀ h₀ h (sRaw : ZMod q) m
  rw [← hsVal] at hcomm
  rw [hcomm, P.G₀.smul_encode, hinv, heVal, hsVal]
  rfl

private theorem bbsVectorSign_eval_eq (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ) (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d)
    (x : ZMod (P.G₀.order d)) (m : Fin r → ZMod (P.G₀.order d)) :
    let q := P.G₀.order d
    let params := toBBSParams P.toPairingGroupFamily d r g₀ h₀ h
    let skWord := encSKPayload ((P.G₀.encode d g₀, P.G₀.encode d h₀,
      List.ofFn fun i => P.G₀.encode d (h i)), x.val)
    ProbComp.eval (bbsVectorSign P n d r skWord (encodeMsgVector m)) =
      ((ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod q)).bind fun z =>
        (ProbComp.eval (P.G₀.sampleExp n d)).map fun sRaw : ℕ =>
          let e := (if z + x = 0 then 1 else z + x) - x
          encSigPayload (P.G₀.encode d (signVal params x m e (sRaw : ZMod q)).A,
            e.val, ((sRaw : ZMod q)).val) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have : NeZero (P.G₀.order d) := ⟨hprime.elim.ne_zero⟩
  intro q params skWord
  have hallM : (List.ofFn fun i : Fin r => (m i).val).all (· < P.G₀.order d) = true := by
    simp only [List.all_eq_true, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
      decide_eq_true_eq]
    intro i
    exact ZMod.val_lt (m i)
  have hmDec : natListDecoder.decode (encodeMsgVector m) =
      some (List.ofFn fun i : Fin r => (m i).val) := natListDecoder.decode_enc _
  dsimp only [bbsVectorSign]
  rw [skPayloadDecoder.decode_enc, hmDec]
  dsimp only
  have hcond : (P.isElem₀ (d, P.G₀.encode d g₀) && P.isElem₀ (d, P.G₀.encode d h₀) &&
      ((List.ofFn fun i => P.G₀.encode d (h i)).length == r) &&
      (List.ofFn fun i => P.G₀.encode d (h i)).all (fun w => P.isElem₀ (d, w)) &&
      ((List.ofFn fun i : Fin r => (m i).val).length == r) &&
      (List.ofFn fun i : Fin r => (m i).val).all (· < P.G₀.order d)) = true := by
    simp [DecodablePairingGroupFamily.isElem₀, DecodablePrimeOrderGroupFamily.isElem,
      DecodablePairingGroupFamily.toDecodableG₀, P.decode₀_encode, hallM]
  rw [hcond]
  simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map]
  refine congrArg (PMF.bind (ProbComp.eval (P.G₀.sampleExp n d))) (funext fun eRaw => ?_)
  refine congrArg (PMF.bind (ProbComp.eval (P.G₀.sampleExp n d))) (funext fun sRaw => ?_)
  exact congrArg PMF.pure (bbsVectorSign_word_cast_eq P d r g₀ h₀ h x m eRaw sRaw)

private theorem bbsUniformWordOracle_closeTo_signing (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ) (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d)
    (x : ZMod (P.G₀.order d)) (req : Unit × List Bool)
    (st : List (ZMod (P.G₀.order d) × List Bool)) :
    let q := P.G₀.order d
    let params := toBBSParams P.toPairingGroupFamily d r g₀ h₀ h
    let skWord := encSKPayload ((P.G₀.encode d g₀, P.G₀.encode d h₀,
      List.ofFn fun i => P.G₀.encode d (h i)), x.val)
    CloseTo ((bbsUniformWordOracle P n d r params x req st).map (Prod.map id (List.map Prod.snd)))
      (ProbComp.eval (SignatureScheme.signingOracleOn (isMsgVector q r)
        (bbsVectorSign P n d r) skWord req (st.map Prod.snd)))
      ((1 / 2 ^ n + 1 / (q : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q params skWord
  dsimp only [bbsUniformWordOracle, SignatureScheme.signingOracleOn]
  rw [isMsgVector_eq_isSome_decodeMsgVector]
  cases hm : decodeMsgVector q r req.2 with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
      PMF.pure_map]
    exact (CloseTo.refl _).mono bot_le
  | some m =>
    have hmMsg : req.2 = encodeMsgVector m := encodeMsgVector_eq_of_decode_eq_some hm
    have hrhs : ProbComp.eval (do
          let sig ← bbsVectorSign P n d r skWord req.2
          return (sig, req.2 :: st.map Prod.snd)) =
        ((ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod q)).bind fun z =>
          (ProbComp.eval (P.G₀.sampleExp n d)).map fun sRaw : ℕ =>
            let e := (if z + x = 0 then 1 else z + x) - x
            (encSigPayload (P.G₀.encode d (signVal params x m e (sRaw : ZMod q)).A,
              e.val, ((sRaw : ZMod q)).val), req.2 :: st.map Prod.snd) := by
      rw [ProbComp.eval_bind, show bbsVectorSign P n d r skWord req.2 =
        bbsVectorSign P n d r skWord (encodeMsgVector m) from congrArg _ hmMsg,
        bbsVectorSign_eval_eq, PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun z => ?_)
      simp only [ProbComp.eval_pure, PMF.bind_map]
      rfl
    have hmapL : ((PMF.uniformOfFintype (ZMod q)).bind fun e =>
          (ProbComp.eval (P.G₀.sampleExp n d)).map fun sRaw : ℕ =>
            if x + e = 0 then ([], (e, req.2) :: st)
            else (encSigPayload (P.G₀.encode d (signVal params x m e (sRaw : ZMod q)).A,
              e.val, ((sRaw : ZMod q)).val), (e, req.2) :: st)).map
          (Prod.map id (List.map Prod.snd)) =
        (PMF.uniformOfFintype (ZMod q)).bind fun e =>
          (ProbComp.eval (P.G₀.sampleExp n d)).map fun sRaw : ℕ =>
            if x + e = 0 then ([], req.2 :: st.map Prod.snd)
            else (encSigPayload (P.G₀.encode d (signVal params x m e (sRaw : ZMod q)).A,
              e.val, ((sRaw : ZMod q)).val), req.2 :: st.map Prod.snd) := by
      rw [PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun e => ?_)
      rw [PMF.map_comp]
      refine congrArg (fun fn : ℕ → List Bool × List (List Bool) =>
        PMF.map fn (ProbComp.eval (P.G₀.sampleExp n d))) (funext fun sRaw => ?_)
      by_cases h0 : x + e = 0 <;> simp [h0]
    simp only [Option.isSome_some, ↓reduceIte]
    rw [hmapL, hrhs, ENNReal.coe_add, add_comm]
    have hhop1 := closeTo_bind_eq_except (-x)
        (fun e => (ProbComp.eval (P.G₀.sampleExp n d)).map fun sRaw : ℕ =>
          if x + e = 0 then ([], req.2 :: st.map Prod.snd)
          else (encSigPayload (P.G₀.encode d (signVal params x m e (sRaw : ZMod q)).A,
            e.val, ((sRaw : ZMod q)).val), req.2 :: st.map Prod.snd))
        (fun z => (ProbComp.eval (P.G₀.sampleExp n d)).map fun sRaw : ℕ =>
          let e := (if z + x = 0 then 1 else z + x) - x
          (encSigPayload (P.G₀.encode d (signVal params x m e (sRaw : ZMod q)).A,
            e.val, ((sRaw : ZMod q)).val), req.2 :: st.map Prod.snd))
        fun e hne => by
          have h0 : x + e ≠ 0 := fun h => hne (add_eq_zero_iff_eq_neg'.mp h)
          have h1 : e + x ≠ 0 := by rwa [add_comm]
          simp [h0, h1]
    rw [ZMod.card, ENNReal.coe_div (Nat.cast_ne_zero.mpr hprime.elim.ne_zero), ENNReal.coe_one,
      ENNReal.coe_natCast] at hhop1
    have hhop2 := (P.G₀.closeTo_uniform_sampleExp n d).bind_left
      (fun z : ZMod q => (ProbComp.eval (P.G₀.sampleExp n d)).map fun sRaw : ℕ =>
        let e := (if z + x = 0 then 1 else z + x) - x
        (encSigPayload (P.G₀.encode d (signVal params x m e (sRaw : ZMod q)).A,
          e.val, ((sRaw : ZMod q)).val), req.2 :: st.map Prod.snd))
    exact (hhop1.trans hhop2).mono (le_of_eq (by simp [add_comm, q]))

private noncomputable def bbsUniformMsgsOracle (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ)
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (x : ZMod (P.G₀.order d)) (req : Unit × List Bool) :
    StateT (List (List Bool)) PMF (List Bool) := fun queried =>
  let q := P.G₀.order d
  match decodeMsgVector q r req.2 with
  | none => PMF.pure ([], queried)
  | some m =>
    (PMF.uniformOfFintype (ZMod q)).bind fun e =>
      (ProbComp.eval (P.G₀.sampleExp n d)).map fun sRaw : ℕ =>
        if x + e = 0 then ([], req.2 :: queried)
        else
          let s : ZMod q := (sRaw : ZMod q)
          (encSigPayload (P.G₀.encode d (signVal params x m e s).A, e.val, s.val),
            req.2 :: queried)

private theorem runWith_bbsUniform_map_snd (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ)
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (x : ZMod (P.G₀.order d)) {α : Type} (prog : WordOracleComp Unit α)
    (st : List (ZMod (P.G₀.order d) × List Bool)) :
    (ProbOracleComp.runWith (bbsUniformWordOracle P n d r params x) prog st).map
        (fun (a, s') => (a, s'.map Prod.snd)) =
      ProbOracleComp.runWith (bbsUniformMsgsOracle P n d r params x) prog (st.map Prod.snd) := by
  refine ProbOracleComp.runWith_map_state _ _ (List.map Prod.snd) (fun req st' => ?_) prog st
  dsimp only [bbsUniformWordOracle, bbsUniformMsgsOracle]
  cases hm : decodeMsgVector (P.G₀.order d) r req.2 with
  | none => simp
  | some m =>
    rw [PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun e => ?_)
    rw [PMF.map_comp]
    refine congrArg (fun fn : ℕ → List Bool × List (List Bool) =>
      PMF.map fn (ProbComp.eval (P.G₀.sampleExp n d))) (funext fun sRaw => ?_)
    by_cases h0 : x + e = 0 <;> simp [h0]

private theorem bbsKeyGenFinish_vec_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (zs : Fin (r + 3) → ℕ) :
    let q := P.G₀.order d
    let g₀ := (zs 0 : ZMod q) • P.G₀.generator d
    let h₀ := (zs 1 : ZMod q) • P.G₀.generator d
    let x := (zs 2 : ZMod q)
    let h : Fin r → P.G₀.Carrier d :=
      fun i => (zs ⟨i.val + 3, by omega⟩ : ZMod q) • P.G₀.generator d
    let triple := (P.G₀.encode d g₀, P.G₀.encode d h₀, List.ofFn fun i => P.G₀.encode d (h i))
    bbsKeyGenFinish P d (List.ofFn zs) =
      (encPKPayload (triple, P.G₁.encode d (x • P.G₁.generator d)),
        encSKPayload (triple, x.val)) := by
  intro q g₀ h₀ x h triple
  have hhd0 : (List.ofFn zs).headD 0 = zs 0 := by rw [List.ofFn_succ]; rfl
  have hhd1 : (List.ofFn zs).tail.headD 0 = zs 1 := by
    rw [List.ofFn_succ, List.tail_cons, List.ofFn_succ]; rfl
  have hhd2 : (List.ofFn zs).tail.tail.headD 0 = zs 2 := by
    rw [List.ofFn_succ, List.tail_cons, List.ofFn_succ, List.tail_cons, List.ofFn_succ]; rfl
  have htl3 : (List.ofFn zs).tail.tail.tail =
      List.ofFn fun i : Fin r => zs ⟨i.val + 3, by omega⟩ := by
    rw [List.ofFn_succ, List.tail_cons, List.ofFn_succ, List.tail_cons, List.ofFn_succ,
      List.tail_cons]
    rfl
  have hmk : mkG₀WordsFromList P d (List.ofFn fun i : Fin r => zs ⟨i.val + 3, by omega⟩) =
      List.ofFn fun i => P.G₀.encode d (h i) := by
    simp [mkG₀WordsFromList, List.map_ofFn, Function.comp_def, P.G₀.smul_encode, h]
  have hxMod : zs 2 % q = x.val := by simp [x, ZMod.val_natCast]
  dsimp only [bbsKeyGenFinish]
  rw [hhd0, hhd1, hhd2, htl3, hmk, hxMod, P.G₀.smul_encode, P.G₀.smul_encode, P.G₁.smul_encode]

private noncomputable def bbsIdealKeyGame (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r : ℕ) (adversary : Forger) (n : ℕ) : Game :=
  let q := P.G₀.order d
  (PMF.uniformOfFintype (Fin (r + 3) → ZMod q)).bind fun v =>
    let g₀ := v 0 • P.G₀.generator d
    let h₀ := v 1 • P.G₀.generator d
    let x := v 2
    let h : Fin r → P.G₀.Carrier d := fun i => v ⟨i.val + 3, by omega⟩ • P.G₀.generator d
    let pkWord := encPKPayload ((P.G₀.encode d g₀, P.G₀.encode d h₀,
      List.ofFn fun i => P.G₀.encode d (h i)), P.G₁.encode d (x • P.G₁.generator d))
    let skWord := encSKPayload ((P.G₀.encode d g₀, P.G₀.encode d h₀,
      List.ofFn fun i => P.G₀.encode d (h i)), x.val)
    (ProbOracleComp.runWith (fun req queried => ProbComp.eval
      (SignatureScheme.signingOracleOn (isMsgVector q r) (bbsVectorSign P n d r)
        skWord req queried)) (adversary n pkWord) []).map fun ((msgWord, sigWord), queried) =>
      isMsgVector q r msgWord && !queried.contains msgWord &&
        bbsVectorVerify P d r pkWord msgWord sigWord

private theorem bbsUniformWordGame_closeTo_idealKeyGame (P : DecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) (r Q : ℕ) (adversary : Forger)
    (hQ : ∀ (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d) (x : ZMod (P.G₀.order d)),
      (adversary n (encPKPayload ((P.G₀.encode d g₀, P.G₀.encode d h₀,
        List.ofFn fun i => P.G₀.encode d (h i)),
        P.G₁.encode d (x • P.G₁.generator d)))).IsQueryBounded Q) :
    CloseTo (bbsUniformWordGame P d r adversary n) (bbsIdealKeyGame P d r adversary n)
      (((Q : ℝ≥0) * (1 / 2 ^ n + 1 / (P.G₀.order d : ℝ≥0)) : ℝ≥0) : ℝ≥0∞) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let q := P.G₀.order d
  refine CloseTo.bind_right _ fun v _ => ?_
  let g₀ := v 0 • P.G₀.generator d
  let h₀ := v 1 • P.G₀.generator d
  let x := v 2
  let h : Fin r → P.G₀.Carrier d := fun i => v ⟨i.val + 3, by omega⟩ • P.G₀.generator d
  let params := toBBSParams P.toPairingGroupFamily d r g₀ h₀ h
  let pkWord := encPKPayload ((P.G₀.encode d g₀, P.G₀.encode d h₀,
    List.ofFn fun i => P.G₀.encode d (h i)), P.G₁.encode d (x • P.G₁.generator d))
  have hrun := congrArg (PMF.map fun res : (List Bool × List Bool) × List (List Bool) =>
      isMsgVector q r res.1.1 && !res.2.contains res.1.1 &&
        bbsVectorVerify P d r pkWord res.1.1 res.1.2)
    (runWith_bbsUniform_map_snd P n d r params x (adversary n pkWord) [])
  rw [PMF.map_comp] at hrun
  have hcomp : ((ProbOracleComp.runWith (bbsUniformWordOracle P n d r params x)
      (adversary n pkWord) []).map fun ((msgWord, sigWord), queried) =>
        isMsgVector q r msgWord && !((queried.map Prod.snd).contains msgWord) &&
          bbsVectorVerify P d r pkWord msgWord sigWord) =
      (ProbOracleComp.runWith (bbsUniformMsgsOracle P n d r params x)
        (adversary n pkWord) []).map fun ((msgWord, sigWord), queried) =>
        isMsgVector q r msgWord && !queried.contains msgWord &&
          bbsVectorVerify P d r pkWord msgWord sigWord := by
    rw [List.map_nil] at hrun
    exact hrun
  rw [hcomp]
  have hstep : ∀ req st, CloseTo (bbsUniformMsgsOracle P n d r params x req st)
      (ProbComp.eval (SignatureScheme.signingOracleOn (isMsgVector q r) (bbsVectorSign P n d r)
        (encSKPayload ((P.G₀.encode d g₀, P.G₀.encode d h₀,
          List.ofFn fun i => P.G₀.encode d (h i)), x.val)) req st))
      ((1 / 2 ^ n + 1 / (q : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := fun req st => by
    have h0 := bbsUniformWordOracle_closeTo_signing P n d r g₀ h₀ h x req (st.map fun w => (0, w))
    have hs' : ((bbsUniformWordOracle P n d r params x req (st.map fun w => (0, w))).map
        (Prod.map id (List.map Prod.snd))) = bbsUniformMsgsOracle P n d r params x req st := by
      dsimp only [bbsUniformWordOracle, bbsUniformMsgsOracle]
      cases decodeMsgVector q r req.2 with
      | none => simp
      | some m =>
        rw [PMF.map_bind]
        refine congrArg (PMF.bind _) (funext fun e => ?_)
        rw [PMF.map_comp]
        refine congrArg (fun fn : ℕ → List Bool × List (List Bool) =>
          PMF.map fn (ProbComp.eval (P.G₀.sampleExp n d))) (funext fun sRaw => ?_)
        by_cases h0' : x + e = 0 <;> simp [h0', List.map_map, Function.comp_def]
    have hst : List.map Prod.snd (st.map fun w : List Bool => ((0 : ZMod q), w)) = st := by
      simp [List.map_map, Function.comp_def]
    dsimp only [params, q] at hs' h0 hst ⊢
    rw [hs', hst] at h0
    exact h0
  refine (CloseTo.map (closeTo_runWith_of_isQueryBounded (bbsUniformMsgsOracle P n d r params x)
    _ hstep (hQ g₀ h₀ h x) []) _).mono (le_of_eq ?_)
  simp [ENNReal.coe_mul, q]

private theorem bbsVectorEufCmaFixed_closeTo_uniform (P : DecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) (r Q : ℕ) (adversary : Forger)
    (hQ : ∀ (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d) (x : ZMod (P.G₀.order d)),
      (adversary n (encPKPayload ((P.G₀.encode d g₀, P.G₀.encode d h₀,
        List.ofFn fun i => P.G₀.encode d (h i)),
        P.G₁.encode d (x • P.G₁.generator d)))).IsQueryBounded Q) :
    CloseTo (bbsUniformWordGame P d r adversary n) (bbsVectorEufCmaFixed P d r adversary n)
      ((((r + 3 : ℕ) : ℝ≥0) / 2 ^ n +
        (Q : ℝ≥0) * (1 / 2 ^ n + 1 / (P.G₀.order d : ℝ≥0)) : ℝ≥0) : ℝ≥0∞) := by
  let q := P.G₀.order d
  have hhop1 := bbsUniformWordGame_closeTo_idealKeyGame P n d r Q adversary hQ
  let cont : (Fin (r + 3) → ZMod q) → Game := fun v =>
    let g₀ := v 0 • P.G₀.generator d
    let h₀ := v 1 • P.G₀.generator d
    let x := v 2
    let h : Fin r → P.G₀.Carrier d := fun i => v ⟨i.val + 3, by omega⟩ • P.G₀.generator d
    let pkWord := encPKPayload ((P.G₀.encode d g₀, P.G₀.encode d h₀,
      List.ofFn fun i => P.G₀.encode d (h i)), P.G₁.encode d (x • P.G₁.generator d))
    let skWord := encSKPayload ((P.G₀.encode d g₀, P.G₀.encode d h₀,
      List.ofFn fun i => P.G₀.encode d (h i)), x.val)
    (ProbOracleComp.runWith (fun req queried => ProbComp.eval
      (SignatureScheme.signingOracleOn (isMsgVector q r) (bbsVectorSign P n d r)
        skWord req queried)) (adversary n pkWord) []).map fun ((msgWord, sigWord), queried) =>
      isMsgVector q r msgWord && !queried.contains msgWord &&
        bbsVectorVerify P d r pkWord msgWord sigWord
  have hkg : CloseTo ((PMF.uniformOfFintype (Fin (r + 3) → ZMod q)).bind cont)
      ((PMF.map (fun v i => (v i : ZMod q))
        (ProbComp.eval (OracleComp.replicateFin (r + 3) (P.G₀.sampleExp n d)))).bind cont)
      ((((r + 3 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    simpa only [add_zero] using
      (closeTo_eval_replicateFin_sampleExp P n d (r + 3)).bind (fun v _ => CloseTo.refl (cont v))
  have hrhs : ((PMF.map (fun v i => (v i : ZMod q))
        (ProbComp.eval (OracleComp.replicateFin (r + 3) (P.G₀.sampleExp n d)))).bind cont) =
      bbsVectorEufCmaFixed P d r adversary n := by
    simp only [bbsVectorEufCmaFixed, bbsVectorKeyGen, ProbComp.eval_map, PMF.bind_map]
    congr 1 with zs
    simp only [Function.comp_def, bbsKeyGenFinish_vec_eq, cont]
    rfl
  rw [hrhs] at hkg
  exact (hhop1.trans hkg).mono (le_of_eq (by
    simp [ENNReal.coe_add, add_comm]))

private noncomputable def bbsTapeListOracle (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ)
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (x : ZMod (P.G₀.order d)) (req : Unit × List Bool) :
    StateT (List (ZMod (P.G₀.order d) × List Bool) × List (ZMod (P.G₀.order d))) PMF
      (List Bool) := fun (queried, rest) =>
  let q := P.G₀.order d
  match decodeMsgVector q r req.2 with
  | none => PMF.pure ([], (queried, rest))
  | some m =>
    let e := rest.headD 0
    (ProbComp.eval (P.G₀.sampleExp n d)).map fun sRaw : ℕ =>
      if x + e = 0 then ([], ((e, req.2) :: queried, rest.tail))
      else
        let s : ZMod q := (sRaw : ZMod q)
        (encSigPayload (P.G₀.encode d (signVal params x m e s).A, e.val, s.val),
          ((e, req.2) :: queried, rest.tail))

private noncomputable def bbsTapeWordOracle (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ)
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (x : ZMod (P.G₀.order d)) {Q : ℕ} (es : Fin Q → ZMod (P.G₀.order d))
    (req : Unit × List Bool) :
    StateT (List (ZMod (P.G₀.order d) × List Bool)) PMF (List Bool) := fun queried =>
  let q := P.G₀.order d
  match decodeMsgVector q r req.2 with
  | none => PMF.pure ([], queried)
  | some m =>
    let e := if h : queried.length < Q then es ⟨queried.length, h⟩ else 0
    (ProbComp.eval (P.G₀.sampleExp n d)).map fun sRaw : ℕ =>
      if x + e = 0 then ([], (e, req.2) :: queried)
      else
        let s : ZMod q := (sRaw : ZMod q)
        (encSigPayload (P.G₀.encode d (signVal params x m e s).A, e.val, s.val),
          (e, req.2) :: queried)

private theorem runWith_bbsTapeList_take (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ)
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (x : ZMod (P.G₀.order d)) {α : Type} :
    ∀ {k : ℕ} {prog : WordOracleComp Unit α}, prog.IsQueryBounded k →
      ∀ (queried : List (ZMod (P.G₀.order d) × List Bool))
        (rest : List (ZMod (P.G₀.order d))), k ≤ rest.length →
      (ProbOracleComp.runWith (bbsTapeListOracle P n d r params x) prog (queried, rest)).map
          (fun (a, s') => (a, s'.1)) =
        (ProbOracleComp.runWith (bbsTapeListOracle P n d r params x) prog
            (queried, rest.take k)).map
          (fun (a, s') => (a, s'.1))
  | k, prog, hQ, queried, rest, hk => by
    induction hQ generalizing queried rest with
    | pure a k => simp
    | liftBind q cont k hq ih =>
      rcases q with m | extQ
      · rw [show k + Sum.elim (fun _ => 0) (fun _ => 1) (Sum.inl m) = k from rfl]
        simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm, PMF.map_bind]
        exact congrArg (PMF.bind _) (funext fun v => by
          simpa only [← ProbOracleComp.runWith_eq_run_interpret] using ih v queried rest hk)
      · rw [show k + Sum.elim (fun _ => 0) (fun _ => 1) (Sum.inr extQ) = k + 1 from rfl] at hk ⊢
        simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm, PMF.map_bind]
        dsimp only [StateT.run, OracleComp.sumHandler_inr, bbsTapeListOracle]
        cases hm : decodeMsgVector (P.G₀.order d) r extQ.2 with
        | none =>
          simp only [PMF.pure_bind]
          have h1 : PMF.map (fun x => (x.1, x.2.1))
              (OracleComp.interpret
                (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
                  (bbsTapeListOracle P n d r params x))
                (cont []) (queried, rest)) =
              PMF.map (fun x => (x.1, x.2.1))
              (OracleComp.interpret
                (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
                  (bbsTapeListOracle P n d r params x))
                (cont []) (queried, rest.take k)) := by
            simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using
              ih [] queried rest (by omega)
          have h2 : PMF.map (fun x => (x.1, x.2.1))
              (OracleComp.interpret
                (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
                  (bbsTapeListOracle P n d r params x))
                (cont []) (queried, rest.take (k + 1))) =
              PMF.map (fun x => (x.1, x.2.1))
              (OracleComp.interpret
                (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
                  (bbsTapeListOracle P n d r params x))
                (cont []) (queried, (rest.take (k + 1)).take k)) := by
            simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using
              ih [] queried (rest.take (k + 1)) (by simp [List.length_take]; omega)
          rw [List.take_take, Nat.min_eq_left (Nat.le_succ k)] at h2
          exact h1.trans h2.symm
        | some msg =>
          cases rest with
          | nil => simp at hk
          | cons a tl =>
            simp only [List.headD_cons, List.take_succ_cons, List.tail_cons, PMF.bind_map]
            refine congrArg (PMF.bind (ProbComp.eval (P.G₀.sampleExp n d))) (funext fun sRaw => ?_)
            dsimp only [Function.comp_def]
            by_cases h0 : x + a = 0 <;>
              simp only [h0, ↓reduceIte] <;>
              simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using
                ih _ _ tl (by simp at hk; omega)

private theorem bbsTapeList_drop_last_uniform (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ)
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (x : ZMod (P.G₀.order d)) {α : Type} {k : ℕ} (prog : WordOracleComp Unit α)
    (hQ : prog.IsQueryBounded k) (queried : List (ZMod (P.G₀.order d) × List Bool)) :
    (PMF.uniformOfFintype (Fin (k + 1) → ZMod (P.G₀.order d))).bind (fun es =>
        (ProbOracleComp.runWith (bbsTapeListOracle P n d r params x) prog
          (queried, List.ofFn es)).map (fun (a, s') => (a, s'.1))) =
      (PMF.uniformOfFintype (Fin k → ZMod (P.G₀.order d))).bind (fun es =>
        (ProbOracleComp.runWith (bbsTapeListOracle P n d r params x) prog
          (queried, List.ofFn es)).map (fun (a, s') => (a, s'.1))) := by
  have hcast : (PMF.uniformOfFintype (Fin (k + 1) → ZMod (P.G₀.order d))).map
      (fun es : Fin (k + 1) → ZMod (P.G₀.order d) => fun i : Fin k => es i.castSucc) =
      PMF.uniformOfFintype (Fin k → ZMod (P.G₀.order d)) := by
    let e := Fin.snocEquiv (fun _ : Fin (k + 1) => ZMod (P.G₀.order d))
    rw [show (fun es : Fin (k + 1) → ZMod (P.G₀.order d) =>
        fun i : Fin k => es i.castSucc) = Prod.snd ∘ e.symm from by
      funext es i; rfl]
    rw [← PMF.map_comp, PMF.uniformOfFintype_map_equiv e.symm,
      PMF.uniformOfFintype_prod_map_snd]
  have hsub : ∀ es : Fin (k + 1) → ZMod (P.G₀.order d),
      (List.ofFn es).take k = List.ofFn fun i : Fin k => es i.castSucc := fun es => by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.getElem_take, List.getElem_ofFn]
    rfl
  calc (PMF.uniformOfFintype (Fin (k + 1) → ZMod (P.G₀.order d))).bind (fun es =>
        (ProbOracleComp.runWith (bbsTapeListOracle P n d r params x) prog
          (queried, List.ofFn es)).map (fun (a, s') => (a, s'.1)))
      = (PMF.uniformOfFintype (Fin (k + 1) → ZMod (P.G₀.order d))).bind ((fun es =>
        (ProbOracleComp.runWith (bbsTapeListOracle P n d r params x) prog
          (queried, List.ofFn es)).map (fun (a, s') => (a, s'.1))) ∘
            (fun es i => es i.castSucc)) :=
        congrArg (PMF.bind _) (funext fun es => by
          rw [runWith_bbsTapeList_take P n d r params x hQ queried (List.ofFn es) (by simp),
            hsub]; rfl)
    _ = ((PMF.uniformOfFintype (Fin (k + 1) → ZMod (P.G₀.order d))).map
          (fun es i => es i.castSucc)).bind (fun es =>
        (ProbOracleComp.runWith (bbsTapeListOracle P n d r params x) prog
          (queried, List.ofFn es)).map (fun (a, s') => (a, s'.1))) := (PMF.bind_map _ _ _).symm
    _ = _ := by rw [hcast]

private theorem runWith_bbsTapeList_eq_uniform (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ)
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (x : ZMod (P.G₀.order d)) {α : Type} :
    ∀ {k : ℕ} {prog : WordOracleComp Unit α}, prog.IsQueryBounded k →
      ∀ (queried : List (ZMod (P.G₀.order d) × List Bool)),
      (PMF.uniformOfFintype (Fin k → ZMod (P.G₀.order d))).bind (fun es =>
        (ProbOracleComp.runWith (bbsTapeListOracle P n d r params x) prog
          (queried, List.ofFn es)).map (fun (a, s') => (a, s'.1))) =
      ProbOracleComp.runWith (bbsUniformWordOracle P n d r params x) prog queried
  | k, prog, hQ, queried => by
    induction hQ generalizing queried with
    | pure a k => simp
    | liftBind q cont k hq ih =>
      rcases q with m | extQ
      · rw [show k + Sum.elim (fun _ => 0) (fun _ => 1) (Sum.inl m) = k from rfl]
        simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm, PMF.map_bind]
        rw [PMF.bind_comm]
        exact congrArg (PMF.bind _) (funext fun v => by
          simpa only [← ProbOracleComp.runWith_eq_run_interpret] using ih v queried)
      · rw [show k + Sum.elim (fun _ => 0) (fun _ => 1) (Sum.inr extQ) = k + 1 from rfl]
        simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm, PMF.map_bind]
        dsimp only [StateT.run, OracleComp.sumHandler_inr, bbsTapeListOracle,
          bbsUniformWordOracle]
        cases hm : decodeMsgVector (P.G₀.order d) r extQ.2 with
        | none =>
          simp only [PMF.pure_bind]
          have hd := bbsTapeList_drop_last_uniform P n d r params x (cont []) (hq []) queried
          simp only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] at hd
          rw [hd]
          simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using ih [] queried
        | some msg =>
          let e := Fin.consEquiv (fun _ : Fin (k + 1) => ZMod (P.G₀.order d))
          have hcons : (PMF.uniformOfFintype (Fin (k + 1) → ZMod (P.G₀.order d))) =
              (PMF.uniformOfFintype (ZMod (P.G₀.order d) × (Fin k → ZMod (P.G₀.order d)))).map
                e := (PMF.uniformOfFintype_map_equiv e).symm
          rw [hcons, PMF.bind_map, ← PMF.uniformOfFintype_prod, PMF.bind_bind, PMF.bind_bind]
          refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (P.G₀.order d))))
            (funext fun e₀ => ?_)
          rw [PMF.bind_map]
          have hofn : ∀ x₁ : Fin k → ZMod (P.G₀.order d),
              List.ofFn (e (e₀, x₁)) = e₀ :: List.ofFn x₁ := fun x₁ => by
            simp [e, List.ofFn_succ]
          simp_rw [Function.comp_def, hofn, List.headD_cons, List.tail_cons, PMF.bind_map]
          rw [PMF.bind_comm]
          refine congrArg (PMF.bind (ProbComp.eval (P.G₀.sampleExp n d))) (funext fun sRaw => ?_)
          dsimp only [Function.comp_def]
          by_cases h0 : x + e₀ = 0 <;>
            simp only [h0, ↓reduceIte] <;>
            simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using ih _ _

private theorem runWith_bbsTapeList_eq_tapeWord (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ)
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (x : ZMod (P.G₀.order d)) {Q : ℕ} (es : Fin Q → ZMod (P.G₀.order d))
    {α : Type} (prog : WordOracleComp Unit α) (queried : List (ZMod (P.G₀.order d) × List Bool)) :
    (ProbOracleComp.runWith (bbsTapeListOracle P n d r params x) prog
        (queried, (List.ofFn es).drop queried.length)).map (fun (a, s') => (a, s'.1)) =
      ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es) prog queried := by
  refine ProbOracleComp.runWith_map_state_of_invariant _ _ Prod.fst
    (fun (q, rest) => rest = (List.ofFn es).drop q.length) ?_ ?_ prog _ rfl
  · rintro req ⟨q, rest⟩ hrest a ⟨q', rest'⟩ hmem
    dsimp only [bbsTapeListOracle] at hmem
    cases hm : decodeMsgVector (P.G₀.order d) r req.2 with
    | none =>
      simp only [hm, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl, rfl⟩
      exact hrest
    | some msg =>
      simp only [hm, PMF.mem_support_map_iff] at hmem
      rcases hmem with ⟨sRaw, _, hs⟩
      by_cases h0 : x + rest.headD 0 = 0 <;> simp only [h0, ↓reduceIte, Prod.mk.injEq] at hs
      · rcases hs with ⟨_, rfl, rfl⟩; subst hrest; simp [List.tail_drop]
      · rcases hs with ⟨_, rfl, rfl⟩; subst hrest; simp [List.tail_drop]
  · rintro req ⟨q, rest⟩ hrest
    dsimp only [bbsTapeListOracle, bbsTapeWordOracle]
    cases hm : decodeMsgVector (P.G₀.order d) r req.2 with
    | none => simp
    | some msg =>
      subst hrest
      have hhd : ((List.ofFn es).drop q.length).headD 0 =
          if h : q.length < Q then es ⟨q.length, h⟩ else 0 := by
        by_cases hlt : q.length < Q
        · simp only [hlt, ↓reduceDIte]
          cases hdrop : (List.ofFn es).drop q.length with
          | nil => exact absurd (congrArg List.length hdrop) (by simp; omega)
          | cons a tl =>
            have ha := congrArg (·[0]?) hdrop
            simpa [List.getElem?_drop, hlt] using ha.symm
        · rw [List.drop_eq_nil_of_le (by simp; omega)]; simp [hlt]
      rw [hhd, List.tail_drop, PMF.map_comp]
      refine congrArg (fun fn : ℕ → List Bool × List (ZMod (P.G₀.order d) × List Bool) =>
        PMF.map fn (ProbComp.eval (P.G₀.sampleExp n d))) (funext fun sRaw => ?_)
      by_cases h0 : x + (if h : q.length < Q then es ⟨q.length, h⟩ else 0) = 0 <;> simp [h0]

private theorem runWith_bbsTapeWord_eq_uniform (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ)
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (x : ZMod (P.G₀.order d)) {Q : ℕ} {α : Type} (prog : WordOracleComp Unit α)
    (hQ : prog.IsQueryBounded Q) :
    (PMF.uniformOfFintype (Fin Q → ZMod (P.G₀.order d))).bind
        (fun es => ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es) prog []) =
      ProbOracleComp.runWith (bbsUniformWordOracle P n d r params x) prog [] := by
  have heq : ∀ es : Fin Q → ZMod (P.G₀.order d),
      ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es) prog [] =
        (ProbOracleComp.runWith (bbsTapeListOracle P n d r params x) prog
          ([], List.ofFn es)).map (fun (a, s') => (a, s'.1)) := fun es => by
    simpa using (runWith_bbsTapeList_eq_tapeWord P n d r params x es prog []).symm
  simp_rw [heq]
  exact runWith_bbsTapeList_eq_uniform P n d r params x hQ []

private def bbsIsType1E (q : ℕ) (x : ZMod q) (sigWord : List Bool)
    (queriedEs : List (ZMod q)) : Bool :=
  match sigPayloadDecoder.decode sigWord with
  | none => false
  | some (_, eNat, _) =>
    let e : ZMod q := (eNat : ZMod q)
    decide (x + e = 0 ∨ e ∉ queriedEs)

private theorem bbsUniformWordGame_succ_le_type1_add_type2 (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r : ℕ) (adversary : Forger) (n : ℕ) :
    let q := P.G₀.order d
    let evalType (isType1 : Bool) : Game :=
      (PMF.uniformOfFintype (Fin (r + 3) → ZMod q)).bind fun v =>
        let g₀ := v 0 • P.G₀.generator d
        let h₀ := v 1 • P.G₀.generator d
        let x := v 2
        let h : Fin r → P.G₀.Carrier d := fun i => v ⟨i.val + 3, by omega⟩ • P.G₀.generator d
        let params := toBBSParams P.toPairingGroupFamily d r g₀ h₀ h
        let pkWord := encPKPayload ((P.G₀.encode d g₀, P.G₀.encode d h₀,
          List.ofFn fun i => P.G₀.encode d (h i)), P.G₁.encode d (x • P.G₁.generator d))
        (ProbOracleComp.runWith (bbsUniformWordOracle P n d r params x)
          (adversary n pkWord) []).map fun ((msgWord, sigWord), queried) =>
          isMsgVector q r msgWord && !((queried.map Prod.snd).contains msgWord) &&
            bbsVectorVerify P d r pkWord msgWord sigWord &&
            (bbsIsType1E q x sigWord (queried.map Prod.fst) == isType1)
    Game.succProbability (bbsUniformWordGame P d r adversary n) ≤
      Game.succProbability (evalType true) + Game.succProbability (evalType false) := by
  intro q evalType
  have hpoint : ∀ v : Fin (r + 3) → ZMod q,
      let g₀ := v 0 • P.G₀.generator d
      let h₀ := v 1 • P.G₀.generator d
      let x := v 2
      let h : Fin r → P.G₀.Carrier d := fun i => v ⟨i.val + 3, by omega⟩ • P.G₀.generator d
      let params := toBBSParams P.toPairingGroupFamily d r g₀ h₀ h
      let pkWord := encPKPayload ((P.G₀.encode d g₀, P.G₀.encode d h₀,
        List.ofFn fun i => P.G₀.encode d (h i)), P.G₁.encode d (x • P.G₁.generator d))
      let p := ProbOracleComp.runWith (bbsUniformWordOracle P n d r params x)
        (adversary n pkWord) []
      (p.map fun ((msgWord, sigWord), queried) =>
        isMsgVector q r msgWord && !((queried.map Prod.snd).contains msgWord) &&
          bbsVectorVerify P d r pkWord msgWord sigWord) true ≤
      (p.map fun ((msgWord, sigWord), queried) =>
        isMsgVector q r msgWord && !((queried.map Prod.snd).contains msgWord) &&
          bbsVectorVerify P d r pkWord msgWord sigWord &&
          (bbsIsType1E q x sigWord (queried.map Prod.fst) == true)) true +
      (p.map fun ((msgWord, sigWord), queried) =>
        isMsgVector q r msgWord && !((queried.map Prod.snd).contains msgWord) &&
          bbsVectorVerify P d r pkWord msgWord sigWord &&
          (bbsIsType1E q x sigWord (queried.map Prod.fst) == false)) true := by
    intro v g₀ h₀ x h params pkWord p
    simp only [PMF.map_apply, ← tsum_add]
    refine tsum_le_tsum fun ⟨⟨mW, sW⟩, st⟩ => ?_
    cases bbsIsType1E q x sW (st.map Prod.fst) <;>
      cases (isMsgVector q r mW && !((st.map Prod.snd).contains mW) &&
        bbsVectorVerify P d r pkWord mW sW) <;> simp
  have hsum : (bbsUniformWordGame P d r adversary n) true ≤
      (evalType true) true + (evalType false) true := by
    simp only [bbsUniformWordGame, evalType, PMF.bind_apply,
      PMF.uniformOfFintype_apply, tsum_fintype, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← mul_add]
    exact mul_le_mul_right (hpoint v) _
  rw [← Game.coe_succProbability_ennreal, ← Game.coe_succProbability_ennreal,
    ← Game.coe_succProbability_ennreal, ← ENNReal.coe_add] at hsum
  exact ENNReal.coe_le_coe.mp hsum

/-! ### Reduction-side decomposition and Type-1 (`b = false`) bound -/

private theorem eval_run_interpret_bbsRedHandler (P : DecodablePairingGroupFamily) (r : ℕ)
    (env : BBSRedEnv P.toPairingGroupFamily) {α : Type} (prog : WordOracleComp Unit α)
    (s : List (ℕ × List ℕ)) :
    ProbComp.eval ((OracleComp.interpret (OracleComp.sumHandler
        (fun k => StateT.lift (ProbComp.unifFin k)) (bbsRedHandler P r env)) prog).run s) =
      ProbOracleComp.runWith (fun req st => ProbComp.eval (bbsRedHandler P r env req st))
        prog s := by
  induction prog using OracleComp.induction generalizing s with
  | pure a => simp
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    cases q with
    | inl k =>
      simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind,
        OracleComp.interpret_query, StateT.run_bind, StateT.run_lift, ProbComp.eval_bind,
        ProbComp.eval_pure]
      dsimp only [Bind.bind, Pure.pure]
      simp only [PMF.bind_bind, PMF.pure_bind]
      have hunif : ProbComp.eval (ProbComp.unifFin k) = ProbComp.unifOracle k := by
        simp [ProbComp.eval, ProbComp.unifFin, ProbComp.unifOracle]
      rw [hunif]
      refine congrArg (PMF.bind (ProbComp.unifOracle k)) (funext fun i => ?_)
      simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using ih i s
    | inr extQ =>
      simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind,
        OracleComp.interpret_query, StateT.run_bind, ProbComp.eval_bind]
      dsimp only [StateT.run, OracleComp.sumHandler_inr]
      refine congrArg (PMF.bind (ProbComp.eval (bbsRedHandler P r env extQ s)))
        (funext fun p => ?_)
      simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using ih p.1 p.2

private noncomputable def bbsRedEnvOfVecs (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) (qMax : ℕ) (x : ZMod (P.G₀.order d))
    (b : Bool) (jStar : ℕ) (bg gg b₀ g₀Exp : ZMod (P.G₀.order d))
    (bs gs : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d)) : BBSRedEnv P.toPairingGroupFamily :=
  let pk₁Word := P.G₁.encode d (x • P.G₁.generator d)
  let powerWords := List.ofFn fun i : Fin (qMax + 2) =>
    P.G₀.encode d ((x ^ i.val) • P.G₀.generator d)
  let exps := [bg.val, gg.val, b₀.val, g₀Exp.val] ++
    (List.ofFn fun i : Fin r => (bs i).val) ++
    (List.ofFn fun i : Fin r => (gs i).val) ++
    (List.ofFn fun i : Fin qMax => (es i).val)
  bbsRedPrepareEnv P r ⟨n, d, pk₁Word, powerWords⟩ b jStar exps

private theorem list_drop_headD_of_ofFn {q : ℕ} {m : ℕ} (zs : Fin m → ℕ)
    (idx : ℕ) (hidx : idx < m) :
    ((List.ofFn zs).drop idx).headD 0 % q = ((zs ⟨idx, hidx⟩ : ZMod q)).val := by
  cases h : (List.ofFn zs).drop idx with
  | nil => exact absurd (congrArg List.length h) (by simp; omega)
  | cons a tl =>
    have ha := congrArg (·[0]?) h
    simp only [List.getElem?_drop, add_zero, List.getElem?_ofFn, hidx, ↓reduceDIte,
      List.getElem?_cons_zero, Option.some.injEq] at ha
    simp [← ha, ZMod.val_natCast]

private theorem list_drop_take_map_of_ofFn {q : ℕ} {m : ℕ} (zs : Fin m → ℕ)
    (offset len : ℕ) (hle : offset + len ≤ m) :
    (((List.ofFn zs).drop offset).take len).map (· % q) =
      List.ofFn fun i : Fin len => ((zs ⟨offset + i.val, by omega⟩ : ZMod q)).val := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]; omega
  · intro i hi1 hi2
    simp only [List.length_map, List.length_take, List.length_drop, List.length_ofFn] at hi1 hi2
    rw [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_ofFn,
      List.getElem_ofFn, ZMod.val_natCast]

private theorem list_drop_take_of_three_ofFn (a b c d : ℕ) {m1 m2 m3 : ℕ}
    (xs1 : Fin m1 → ℕ) (xs2 : Fin m2 → ℕ) (xs3 : Fin m3 → ℕ) :
    let exps := [a, b, c, d] ++ List.ofFn xs1 ++ List.ofFn xs2 ++ List.ofFn xs3
    exps.headD 0 = a ∧ (exps.drop 1).headD 0 = b ∧ (exps.drop 2).headD 0 = c ∧
      (exps.drop 3).headD 0 = d ∧
      ((exps.drop 4).take m1 = List.ofFn xs1) ∧
      ((exps.drop (4 + m1)).take m2 = List.ofFn xs2) ∧
      ((exps.drop (4 + (m1 + m2))).take m3 = List.ofFn xs3) := by
  intro exps
  have hdr4 : exps.drop 4 = List.ofFn xs1 ++ (List.ofFn xs2 ++ List.ofFn xs3) := by
    simp [exps, List.append_assoc]
  have hdrM1 : exps.drop (4 + m1) = List.ofFn xs2 ++ List.ofFn xs3 := by
    rw [← List.drop_drop, hdr4, List.drop_append, List.drop_of_length_le (by simp),
      List.length_ofFn, Nat.sub_self, List.drop_zero, List.nil_append]
  have hdrM2 : exps.drop (4 + (m1 + m2)) = List.ofFn xs3 := by
    rw [← Nat.add_assoc, ← List.drop_drop, hdrM1, List.drop_append,
      List.drop_of_length_le (by simp), List.length_ofFn, Nat.sub_self, List.drop_zero,
      List.nil_append]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · rw [hdr4, List.take_left' (by simp)]
  · rw [hdrM1, List.take_left' (by simp)]
  · rw [hdrM2, List.take_of_length_le (by simp)]

private theorem bbsRedPrepareEnv_congr (P : DecodablePairingGroupFamily) (r : ℕ)
    (base : BBSRedBase P.toPairingGroupFamily) (b : Bool) (jStar : ℕ) (e₁ e₂ : List ℕ)
    (hbg : e₁.headD 0 % P.G₀.order base.d = e₂.headD 0 % P.G₀.order base.d)
    (hgg : (e₁.drop 1).headD 0 % P.G₀.order base.d = (e₂.drop 1).headD 0 % P.G₀.order base.d)
    (hb₀ : (e₁.drop 2).headD 0 % P.G₀.order base.d = (e₂.drop 2).headD 0 % P.G₀.order base.d)
    (hg₀ : (e₁.drop 3).headD 0 % P.G₀.order base.d = (e₂.drop 3).headD 0 % P.G₀.order base.d)
    (hbs : ((e₁.drop 4).take r).map (· % P.G₀.order base.d) =
      ((e₂.drop 4).take r).map (· % P.G₀.order base.d))
    (hgs : ((e₁.drop (4 + r)).take r).map (· % P.G₀.order base.d) =
      ((e₂.drop (4 + r)).take r).map (· % P.G₀.order base.d))
    (hes : ((e₁.drop (4 + 2 * r)).take (base.powerWords.length - 2)).map (· % P.G₀.order base.d) =
      ((e₂.drop (4 + 2 * r)).take (base.powerWords.length - 2)).map (· % P.G₀.order base.d)) :
    bbsRedPrepareEnv P r base b jStar e₁ = bbsRedPrepareEnv P r base b jStar e₂ := by
  dsimp only [bbsRedPrepareEnv]
  rw [hbg, hgg, hb₀, hg₀, hbs, hgs, hes]

private theorem bbsRedPrepareEnv_ofFn_eq (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) (qMax : ℕ) (x : ZMod (P.G₀.order d)) (b : Bool) (jStar : ℕ)
    (zs : Fin (qMax + 2 * r + 4) → ℕ) :
    let pk₁Word := P.G₁.encode d (x • P.G₁.generator d)
    let powerWords := List.ofFn fun i : Fin (qMax + 2) =>
      P.G₀.encode d ((x ^ i.val) • P.G₀.generator d)
    let v : Fin (qMax + 2 * r + 4) → ZMod (P.G₀.order d) := fun i => (zs i : ZMod (P.G₀.order d))
    bbsRedPrepareEnv P r ⟨n, d, pk₁Word, powerWords⟩ b jStar (List.ofFn zs) =
      bbsRedEnvOfVecs P r n d qMax x b jStar (v 0) (v 1) (v 2) (v 3)
        (fun i => v ⟨4 + i.val, by omega⟩) (fun i => v ⟨4 + r + i.val, by omega⟩)
        (fun i => v ⟨4 + 2 * r + i.val, by omega⟩) := by
  have hq : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
  have : NeZero (P.G₀.order d) := ⟨hq.ne'⟩
  intro pk₁Word powerWords v
  have h2 := list_drop_take_of_three_ofFn (v 0).val (v 1).val (v 2).val (v 3).val
    (fun i : Fin r => (v ⟨4 + i.val, by omega⟩).val)
    (fun i : Fin r => (v ⟨4 + r + i.val, by omega⟩).val)
    (fun i : Fin qMax => (v ⟨4 + 2 * r + i.val, by omega⟩).val)
  rcases h2 with ⟨h2_0, h2_1, h2_2, h2_3, h2_bs, h2_gs, h2_es⟩
  have h2_es' :
      (((([(v 0).val, (v 1).val, (v 2).val, (v 3).val] ++
        (List.ofFn fun i : Fin r => (v ⟨4 + i.val, by omega⟩).val)) ++
        (List.ofFn fun i : Fin r => (v ⟨4 + r + i.val, by omega⟩).val)) ++
        (List.ofFn fun i : Fin qMax => (v ⟨4 + 2 * r + i.val, by omega⟩).val)).drop
          (4 + 2 * r)).take qMax =
        List.ofFn fun i : Fin qMax => (v ⟨4 + 2 * r + i.val, by omega⟩).val := by
    simpa only [show 4 + 2 * r = 4 + (r + r) by omega] using h2_es
  refine bbsRedPrepareEnv_congr P r ⟨n, d, pk₁Word, powerWords⟩ b jStar _ _ ?_ ?_ ?_ ?_
    ?_ ?_ ?_
  · simp [v, ZMod.val_natCast]
  · rw [list_drop_headD_of_ofFn (q := P.G₀.order d) zs 1 (by omega), h2_1,
      Nat.mod_eq_of_lt (ZMod.val_lt _)]; rfl
  · rw [list_drop_headD_of_ofFn (q := P.G₀.order d) zs 2 (by omega), h2_2,
      Nat.mod_eq_of_lt (ZMod.val_lt _)]; rfl
  · rw [list_drop_headD_of_ofFn (q := P.G₀.order d) zs 3 (by omega), h2_3,
      Nat.mod_eq_of_lt (ZMod.val_lt _)]; rfl
  · rw [list_drop_take_map_of_ofFn (q := P.G₀.order d) zs 4 r (by omega), h2_bs, List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [Function.comp_def, v, ZMod.val_natCast, Nat.mod_mod]
  · rw [list_drop_take_map_of_ofFn (q := P.G₀.order d) zs (4 + r) r (by omega), h2_gs,
      List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [Function.comp_def, v, ZMod.val_natCast, Nat.mod_mod]
  · have hlen : powerWords.length - 2 = qMax := by simp [powerWords]
    rw [hlen, list_drop_take_map_of_ofFn (q := P.G₀.order d) zs (4 + 2 * r) qMax (by omega),
      h2_es', List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [Function.comp_def, v, ZMod.val_natCast, Nat.mod_mod]

private def bbsRedVecsEquiv (q qMax r : ℕ) :
    (ZMod q × ZMod q × ZMod q × ZMod q ×
      (Fin r → ZMod q) × (Fin r → ZMod q) × (Fin qMax → ZMod q)) ≃
      (Fin (qMax + 2 * r + 4) → ZMod q) where
  toFun p k :=
    if h0 : k.val = 0 then p.1
    else if h1 : k.val = 1 then p.2.1
    else if h2 : k.val = 2 then p.2.2.1
    else if h3 : k.val = 3 then p.2.2.2.1
    else if h4 : k.val < 4 + r then p.2.2.2.2.1 ⟨k.val - 4, by omega⟩
    else if h5 : k.val < 4 + 2 * r then p.2.2.2.2.2.1 ⟨k.val - (4 + r), by omega⟩
    else p.2.2.2.2.2.2 ⟨k.val - (4 + 2 * r), by omega⟩
  invFun v :=
    (v 0, v 1, v 2, v 3,
      fun i => v ⟨4 + i.val, by omega⟩,
      fun i => v ⟨4 + r + i.val, by omega⟩,
      fun i => v ⟨4 + 2 * r + i.val, by omega⟩)
  left_inv p := by
    rcases p with ⟨bg, gg, b₀, g₀Exp, bs, gs, es⟩
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
      (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_)))))) <;>
    · dsimp only
      split_ifs with h0 h1 h2 h3 h4 h5 <;>
        first
        | (exfalso; omega)
        | exact congrArg _ (Fin.ext (by dsimp; omega))
  right_inv v := by
    ext k
    rcases k with ⟨k, hk⟩
    have hfin : ∀ (a : ℕ) (ha : a < qMax + 2 * r + 4), a = k → v ⟨a, ha⟩ = v ⟨k, hk⟩ :=
      fun a ha h => congrArg v (Fin.ext h)
    dsimp only
    split_ifs with h0 h1 h2 h3 h4 h5
    · exact congrArg v (Fin.ext (by dsimp [Fin.val_ofNat]; exact h0.symm))
    · exact congrArg v
        (Fin.ext (by dsimp [Fin.val_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; exact h1.symm))
    · exact congrArg v
        (Fin.ext (by dsimp [Fin.val_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; exact h2.symm))
    · exact congrArg v
        (Fin.ext (by dsimp [Fin.val_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; exact h3.symm))
    · exact hfin (4 + (k - 4)) (by omega) (by omega)
    · exact hfin (4 + r + (k - (4 + r))) (by omega) (by omega)
    · exact hfin (4 + 2 * r + (k - (4 + 2 * r))) (by omega) (by omega)

private noncomputable def bbsQsdhIdealVecGame (P : DecodablePairingGroupFamily)
    (r n : ℕ) (d : P.G₀.Desc) (qMax : ℕ) (adversary : Forger) : Game :=
  let q := P.G₀.order d
  (PMF.uniformOfFintype (ZMod q)).bind fun x =>
    (PMF.uniformOfFintype Bool).bind fun b =>
      (PMF.uniformOfFintype (Fin (dyadicSize qMax))).bind fun jStar =>
        (PMF.uniformOfFintype (ZMod q × ZMod q × ZMod q × ZMod q ×
          (Fin r → ZMod q) × (Fin r → ZMod q) × (Fin qMax → ZMod q))).bind
          fun (bg, gg, b₀, g₀Exp, bs, gs, es) =>
            let env := bbsRedEnvOfVecs P r n d qMax x b jStar.val bg gg b₀ g₀Exp bs gs es
            ((ProbOracleComp.runWith
                (fun req st => ProbComp.eval (bbsRedHandler P r env req st))
                (adversary n env.pre.pkWord) []).map Prod.fst).map
              (fun forged => qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env forged))

private theorem bbsQsdhExp_closeTo_vecGame (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) (qMax : ℕ) (adversary : Forger) :
    CloseTo (bbsQsdhIdealVecGame P r n d qMax adversary)
      (qsdhExperiment P.toPairingGroupFamily d qMax (bbsToQSDHAdversary P r adversary) n)
      ((((qMax + 2 * r + 4 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  let q := P.G₀.order d
  let runTuple (x : ZMod q) (b : Bool) (jStar : Fin (dyadicSize qMax))
      (p : ZMod q × ZMod q × ZMod q × ZMod q ×
        (Fin r → ZMod q) × (Fin r → ZMod q) × (Fin qMax → ZMod q)) : Game :=
    let env := bbsRedEnvOfVecs P r n d qMax x b jStar.val p.1 p.2.1 p.2.2.1 p.2.2.2.1
      p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2
    ((ProbOracleComp.runWith (fun req st => ProbComp.eval (bbsRedHandler P r env req st))
      (adversary n env.pre.pkWord) []).map Prod.fst).map
      (fun forged => qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env forged))
  let runVec (x : ZMod q) (b : Bool) (jStar : Fin (dyadicSize qMax))
      (v : Fin (qMax + 2 * r + 4) → ZMod q) : Game :=
    runTuple x b jStar ((bbsRedVecsEquiv q qMax r).symm v)
  have hlhs : bbsQsdhIdealVecGame P r n d qMax adversary =
      (PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype Bool).bind fun b =>
          (PMF.uniformOfFintype (Fin (dyadicSize qMax))).bind fun jStar =>
            (PMF.uniformOfFintype (Fin (qMax + 2 * r + 4) → ZMod q)).bind
              (runVec x b jStar) := by
    refine congrArg (PMF.bind _) (funext fun x => congrArg (PMF.bind _) (funext fun b =>
      congrArg (PMF.bind _) (funext fun jStar => ?_)))
    rw [← PMF.uniformOfFintype_map_equiv (bbsRedVecsEquiv q qMax r), PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun p => ?_)
    dsimp only [Function.comp_def, runVec, runTuple]
    rw [Equiv.symm_apply_apply]
  have hrhs : qsdhExperiment P.toPairingGroupFamily d qMax (bbsToQSDHAdversary P r adversary) n =
      (PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype Bool).bind fun b =>
          (PMF.uniformOfFintype (Fin (dyadicSize qMax))).bind fun jStar =>
            ((ProbComp.eval (OracleComp.replicateFin (qMax + 2 * r + 4)
                (P.G₀.sampleExp n d))).map fun v i => (v i : ZMod q)).bind
              (runVec x b jStar) := by
    refine congrArg (PMF.bind _) (funext fun x => ?_)
    dsimp only [qsdhExperiment, bbsToQSDHAdversary]
    simp only [List.length_ofFn, Nat.add_sub_cancel, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_sampleDyadicIndex, ← OracleComp.map_ofFn_replicateFin,
      ProbComp.eval_map, ProbComp.eval_pure, PMF.map_bind, PMF.bind_map, Function.comp_def,
      eval_run_interpret_bbsRedHandler, bbsRedPrepareEnv_ofFn_eq]
    have hbasen : ∀ x b j bg gg b₀ g₀ bs gs es,
        (bbsRedEnvOfVecs P r n d qMax x b j bg gg b₀ g₀ bs gs es).base.n = n :=
      fun _ _ _ _ _ _ _ _ _ _ => rfl
    refine congrArg (PMF.bind _) (funext fun b => congrArg (PMF.bind _) (funext fun jStar =>
      congrArg (PMF.bind _) (funext fun zs => ?_)))
    dsimp only [runVec, runTuple, bbsRedVecsEquiv]
    rw [hbasen]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    rfl
  rw [hlhs, hrhs]
  refine CloseTo.bind_right _ fun x _ => CloseTo.bind_right _ fun b _ =>
    CloseTo.bind_right _ fun jStar _ => ?_
  simpa only [add_zero] using
    (closeTo_eval_replicateFin_sampleExp P n d (qMax + 2 * r + 4)).bind
      (fun v _ => CloseTo.refl (runVec x b jStar v))

private theorem succProbability_qsdhIdealVecGame_eq_half (P : DecodablePairingGroupFamily)
    (r n : ℕ) (d : P.G₀.Desc) (qMax : ℕ) (adversary : Forger) :
    let q := P.G₀.order d
    let branch (b : Bool) : Game :=
      (PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype (Fin (dyadicSize qMax))).bind fun jStar =>
          (PMF.uniformOfFintype (ZMod q × ZMod q × ZMod q × ZMod q ×
            (Fin r → ZMod q) × (Fin r → ZMod q) × (Fin qMax → ZMod q))).bind
            fun (bg, gg, b₀, g₀Exp, bs, gs, es) =>
              let env := bbsRedEnvOfVecs P r n d qMax x b jStar.val bg gg b₀ g₀Exp bs gs es
              ((ProbOracleComp.runWith
                  (fun req st => ProbComp.eval (bbsRedHandler P r env req st))
                  (adversary n env.pre.pkWord) []).map Prod.fst).map
                (fun forged => qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env forged))
    (Game.succProbability (bbsQsdhIdealVecGame P r n d qMax adversary) : ℝ) =
      ((1 : ℝ) / 2) * (Game.succProbability (branch false) : ℝ) +
        ((1 : ℝ) / 2) * (Game.succProbability (branch true) : ℝ) := by
  intro q branch
  have hs : (bbsQsdhIdealVecGame P r n d qMax adversary) true =
      ((1 / 2 : ℝ≥0∞) * (branch false) true) + ((1 / 2 : ℝ≥0∞) * (branch true) true) := by
    dsimp only [bbsQsdhIdealVecGame, branch]
    simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype, Fintype.card_bool,
      Nat.cast_ofNat, one_div]
    rw [Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _]
    rw [Finset.sum_comm, Fintype.sum_bool, add_comm]
    have hpull : ∀ (F : ZMod q → ℝ≥0∞),
        (∑ x : ZMod q, (↑(Fintype.card (ZMod q)) : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * F x)) =
          (2 : ℝ≥0∞)⁻¹ * (∑ x : ZMod q, (↑(Fintype.card (ZMod q)) : ℝ≥0∞)⁻¹ * F x) := fun F => by
      simp_rw [mul_left_comm (↑(Fintype.card (ZMod q)) : ℝ≥0∞)⁻¹ (2 : ℝ≥0∞)⁻¹]
      exact (Finset.mul_sum _ _ _).symm
    rw [hpull, hpull]
  rw [← Game.coe_succProbability_ennreal, ← Game.coe_succProbability_ennreal,
    ← Game.coe_succProbability_ennreal] at hs
  have hreal := congrArg ENNReal.toReal hs
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top)
      (ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_mul] at hreal
  simpa [one_div] using hreal

private theorem decodeMsgVector_eq_some_iff_natList {q r : ℕ} [Fact q.Prime] (w : List Bool)
    (mNats : List ℕ) :
    natListDecoder.decode w = some mNats ∧ mNats.length = r ∧ mNats.all (· < q) = true ↔
      ∃ m : Fin r → ZMod q, decodeMsgVector q r w = some m ∧
        mNats = (List.ofFn fun i => (m i).val) ∧ w = encodeMsgVector m := by
  constructor
  · rintro ⟨hdec, hlen, hall⟩
    have hall' : ∀ v ∈ mNats, v < q := fun v hv =>
      decide_eq_true_eq.mp (List.all_eq_true.mp hall v hv)
    let m : Fin r → ZMod q := fun i => (mNats.getD i.val 0 : ZMod q)
    have hmList : mNats = List.ofFn fun i : Fin r => (m i).val :=
      List.ext_getElem (by simp [hlen]) fun i hi1 _ => by
        have hiLt := hall' mNats[i] (List.getElem_mem hi1)
        simp [m, ZMod.val_natCast, Nat.mod_eq_of_lt hiLt, List.getD_eq_getElem?_getD, hi1]
    have hw : w = encodeMsgVector m := by
      rw [← (natListDecoder.decode_eq_some_iff w mNats).mp hdec, hmList]; rfl
    exact ⟨m, by rw [hw]; exact decodeMsgVector_encode m, hmList, hw⟩
  · rintro ⟨m, _, rfl, rfl⟩
    refine ⟨natListDecoder.decode_enc _, List.length_ofFn, ?_⟩
    simp only [List.all_eq_true, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
      decide_eq_true_eq]
    exact fun i => ZMod.val_lt (m i)

private noncomputable def bbsStateProj (q : ℕ) (st : List (ℕ × List ℕ)) :
    List (ZMod q × List Bool) :=
  st.map fun p => ((p.1 : ZMod q), encNatList p.2)

private theorem runWith_bbsTapeWord_tapeInv (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ)
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (x : ZMod (P.G₀.order d)) {Q : ℕ} (es : Fin Q → ZMod (P.G₀.order d))
    {α : Type} :
    ∀ {k : ℕ} {prog : WordOracleComp Unit α}, prog.IsQueryBounded k →
      ∀ (st : List (ZMod (P.G₀.order d) × List Bool)), st.length + k ≤ Q →
        (st.map Prod.fst).reverse = (List.ofFn fun i : Fin Q => es i).take st.length →
        ∀ {out : α} {st' : List (ZMod (P.G₀.order d) × List Bool)},
          (out, st') ∈ (ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es)
            prog st).support →
          st'.length ≤ Q ∧
            (st'.map Prod.fst).reverse = (List.ofFn fun i : Fin Q => es i).take st'.length
  | _, _, hQ, st, hk, hinv, out, st', hmem => by
    induction hQ generalizing st with
    | pure a k =>
      simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      exact ⟨by omega, hinv⟩
    | liftBind q cont k hq ih =>
      rcases q with m | extQ
      · simp only [Sum.elim_inl, add_zero] at hk
        simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm,
          PMF.mem_support_bind_iff] at hmem
        rcases hmem with ⟨v, -, hv⟩
        exact ih v st hk hinv
          (by simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using hv)
      · simp only [Sum.elim_inr] at hk
        simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm,
          PMF.mem_support_bind_iff] at hmem
        rcases hmem with ⟨⟨a, st₁⟩, ha, hcont⟩
        dsimp only [StateT.run, OracleComp.sumHandler_inr, bbsTapeWordOracle] at ha
        cases hm : decodeMsgVector (P.G₀.order d) r extQ.2 with
        | none =>
          simp only [hm, PMF.mem_support_pure_iff, Prod.mk.injEq] at ha
          rcases ha with ⟨rfl, hst⟩
          rw [hst] at hcont
          exact ih [] st (by omega) hinv
            (by simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using hcont)
        | some msg =>
          simp only [hm, PMF.mem_support_map_iff] at ha
          rcases ha with ⟨sRaw, _, hs⟩
          have hlt : st.length < Q := by omega
          have hst1 : st₁ = (es ⟨st.length, hlt⟩, extQ.2) :: st := by
            simp only [hlt, ↓reduceDIte] at hs
            split_ifs at hs
            · exact (Prod.mk.inj hs).2.symm
            · exact (Prod.mk.inj hs).2.symm
          have hinv1 : (st₁.map Prod.fst).reverse =
              (List.ofFn fun i : Fin Q => es i).take st₁.length := by
            rw [hst1, List.map_cons, Prod.fst, List.reverse_cons, List.length_cons, hinv,
              List.take_succ_eq_append_getElem (by simp [hlt])]
            simp
          exact ih a st₁ (by simp [hst1] at hk ⊢; omega) hinv1
            (by simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using hcont)

private theorem bbsTapeWord_queriedEs_iff {q Q : ℕ} (es : Fin Q → ZMod q)
    (st : List (ZMod q × List Bool))
    (hinv : (st.map Prod.fst).reverse = (List.ofFn fun i : Fin Q => es i).take st.length)
    (eStar : ZMod q) :
    eStar ∈ st.map Prod.fst ↔ ∃ k : Fin Q, k.val < st.length ∧ es k = eStar := by
  have hmemRev : eStar ∈ st.map Prod.fst ↔ eStar ∈ (st.map Prod.fst).reverse := by
    rw [List.mem_reverse]
  rw [hmemRev, hinv]
  constructor
  · intro hm
    rcases List.mem_iff_getElem.mp hm with ⟨i, hi, hei⟩
    simp only [List.length_take, List.length_ofFn, lt_min_iff] at hi
    refine ⟨⟨i, hi.2⟩, hi.1, ?_⟩
    simpa [List.getElem_take, List.getElem_ofFn] using hei
  · rintro ⟨k, hk, rfl⟩
    have : es k = ((List.ofFn fun i : Fin Q => es i).take st.length)[k.val]'(by
        simp [List.length_take, List.length_ofFn, hk, k.isLt]) := by
      simp [List.getElem_take]
    rw [this]
    exact List.getElem_mem _

private theorem runWith_bbsTapeWord_length_nondec (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ)
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (x : ZMod (P.G₀.order d)) {Q : ℕ} (es : Fin Q → ZMod (P.G₀.order d))
    {α : Type} (prog : WordOracleComp Unit α) :
    ∀ (st : List (ZMod (P.G₀.order d) × List Bool)) {out : α}
      {st' : List (ZMod (P.G₀.order d) × List Bool)},
      (out, st') ∈ (ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es)
        prog st).support →
      st.length ≤ st'.length := by
  induction prog using OracleComp.induction with
  | pure a =>
    intro st out st' h
    simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h
    rw [h.2]
  | query_bind q cont ih =>
    intro st out st' h
    rw [PFunctor.FreeM.bind_eq_bind] at h
    cases q with
    | inl m =>
      simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm,
        PMF.mem_support_bind_iff] at h
      rcases h with ⟨v, -, hv⟩
      exact ih v st (by simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using hv)
    | inr extQ =>
      simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm,
        PMF.mem_support_bind_iff] at h
      rcases h with ⟨⟨a, s₁⟩, ha, hcont⟩
      dsimp only [StateT.run, OracleComp.sumHandler_inr, bbsTapeWordOracle] at ha
      have hstep : st.length ≤ s₁.length := by
        cases hm : decodeMsgVector (P.G₀.order d) r extQ.2 with
        | none => simp only [hm, PMF.mem_support_pure_iff, Prod.mk.injEq] at ha; rw [ha.2]
        | some msg =>
          simp only [hm, PMF.mem_support_map_iff] at ha
          rcases ha with ⟨sRaw, -, hs⟩
          by_cases h0 : x + (if hlt : st.length < Q then es ⟨st.length, hlt⟩ else 0) = 0 <;>
            simp only [h0, ↓reduceIte, Prod.mk.injEq] at hs <;> rw [← hs.2] <;> simp
      exact hstep.trans (ih a s₁ (by
        simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using hcont))

private theorem runWith_bbsTapeWord_update_unused (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ)
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (x : ZMod (P.G₀.order d)) {Q : ℕ} (es : Fin Q → ZMod (P.G₀.order d))
    (k₀ : Fin Q) (v : ZMod (P.G₀.order d)) {α : Type} (prog : WordOracleComp Unit α) :
    ∀ (st : List (ZMod (P.G₀.order d) × List Bool)) (out : α)
      (st' : List (ZMod (P.G₀.order d) × List Bool)), st'.length ≤ k₀.val →
      (ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x
          (Function.update es k₀ v)) prog st) (out, st') =
        (ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es) prog st) (out, st') := by
  induction prog using OracleComp.induction with
  | pure a => intro st out st' _; simp [ProbOracleComp.runWith_pure]
  | query_bind q cont ih =>
    intro st out st' hlen
    rw [PFunctor.FreeM.bind_eq_bind]
    cases q with
    | inl m =>
      simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm, PMF.bind_apply]
      refine tsum_congr fun w => congrArg _ ?_
      simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using
        ih w st out st' hlen
    | inr extQ =>
      simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm]
      dsimp only [StateT.run, OracleComp.sumHandler_inr, bbsTapeWordOracle]
      cases hm : decodeMsgVector (P.G₀.order d) r extQ.2 with
      | none =>
        simp only [PMF.pure_bind]
        simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using
          ih [] st out st' hlen
      | some msg =>
        by_cases hlt : st.length < Q
        · by_cases hltK : st.length < k₀.val
          · have hne : (⟨st.length, hlt⟩ : Fin Q) ≠ k₀ := fun h => by
              rw [← h] at hltK; exact Nat.lt_irrefl _ hltK
            simp only [hlt, ↓reduceDIte, Function.update_of_ne hne, PMF.bind_map, PMF.bind_apply]
            refine tsum_congr fun sRaw => congrArg (_ * ·) ?_
            simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run,
              Function.comp_def] using ih _ _ out st' hlen
          · have hzero : ∀ (es' : Fin Q → ZMod (P.G₀.order d))
                (a : List Bool) (e : ZMod (P.G₀.order d)),
                (OracleComp.interpret (OracleComp.sumHandler
                  (fun n => StateT.lift (ProbComp.unifOracle n))
                  (bbsTapeWordOracle P n d r params x es')) (cont a)
                  ((e, extQ.2) :: st)) (out, st') = 0 := by
              by_contra hne
              push Not at hne
              rcases hne with ⟨es', a, e, hne⟩
              have hsupp := (PMF.mem_support_iff _ (out, st')).mpr hne
              have hlen2 := runWith_bbsTapeWord_length_nondec P n d r params x es' (cont a)
                ((e, extQ.2) :: st) (by
                  simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using hsupp)
              simp only [List.length_cons] at hlen2
              omega
            simp only [PMF.bind_map, PMF.bind_apply, Function.comp_def]
            trans (0 : ℝ≥0∞)
            · convert tsum_zero with sRaw
              split_ifs <;> simp [hzero (Function.update es k₀ v)]
            · symm
              convert tsum_zero with sRaw
              split_ifs <;> simp [hzero es]
        · simp only [hlt, ↓reduceDIte, PMF.bind_map, PMF.bind_apply]
          refine tsum_congr fun sRaw => congrArg (_ * ·) ?_
          simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run, Function.comp_def] using
            ih _ _ out st' hlen

private theorem modPos_addScaledNat_ofFn {q : ℕ} (hq : 0 < q) {r : ℕ}
    (b b₀ : ZMod q) (s : ZMod q) (m bs : Fin r → ZMod q) :
    modPos q (b.val + s.val * b₀.val + addScaledNat q r 0
      (List.ofFn fun i => (m i).val) (List.ofFn fun i => (bs i).val)) =
      (b + s * b₀ + ∑ i : Fin r, m i * bs i).val := by
  have hnz : NeZero q := ⟨hq.ne'⟩
  have h0 : (0 : ℕ) = (0 : ZMod q).val := ZMod.val_zero.symm
  rw [h0, addScaledNat_ofFn hq r 0 m bs, zero_add, modPos_eq hq, ZMod.val_add, ZMod.val_add,
    ZMod.val_mul, Nat.add_mod_mod, Nat.mod_add_mod]

private def bbsRedMaskBijection {q : ℕ} [Fact q.Prime] (fVal b x : ZMod q) (hf : fVal ≠ 0) :
    ZMod q ≃ ZMod q where
  toFun g := fVal * (b * x + g)
  invFun w := fVal⁻¹ * w - b * x
  left_inv g := by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hf, one_mul, add_sub_cancel_left]
  right_inv w := by dsimp only; rw [add_sub_cancel, ← mul_assoc, mul_inv_cancel₀ hf, one_mul]


private theorem bbsRedEnvOfVecs_fields (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d))
    (b : Bool) (jStar : ℕ) (bg gg b₀ g₀Exp : ZMod (P.G₀.order d))
    (bs gs : Fin r → ZMod (P.G₀.order d)) (es : Fin qMax → ZMod (P.G₀.order d)) :
    let env := bbsRedEnvOfVecs P r n d qMax x b jStar bg gg b₀ g₀Exp bs gs es
    env.masks.bg = bg.val ∧ env.masks.gg = gg.val ∧
      env.masks.b₀ = b₀.val ∧ env.masks.g₀Exp = g₀Exp.val ∧
      env.vecs.bs = (List.ofFn fun i => (bs i).val) ∧
      env.vecs.gs = (List.ofFn fun i => (gs i).val) ∧
      env.vecs.es = (List.ofFn fun i => (es i).val) := by
  have hq : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
  have : NeZero (P.G₀.order d) := ⟨hq.ne'⟩
  have ht := list_drop_take_of_three_ofFn bg.val gg.val b₀.val g₀Exp.val
    (fun i : Fin r => (bs i).val) (fun i : Fin r => (gs i).val)
    (fun i : Fin qMax => (es i).val)
  rcases ht with ⟨h0, h1, h2, h3, hbs, hgs, hes⟩
  have hpw : (List.ofFn fun i : Fin (qMax + 2) =>
      P.G₀.encode d ((x ^ i.val) • P.G₀.generator d)).length - 2 = qMax := by simp
  dsimp only [bbsRedEnvOfVecs, bbsRedPrepareEnv]
  rw [h0, h1, h2, h3, hbs, hpw, show 4 + 2 * r = 4 + (r + r) by omega, hgs, hes]
  simp [List.map_ofFn, Function.comp_def, Nat.mod_eq_of_lt (ZMod.val_lt _)]

private theorem bbsRedEnv_false_params (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d)) (jStar : ℕ)
    (bg b₀ w₀ w₁ : ZMod (P.G₀.order d))
    (bs wi : Fin r → ZMod (P.G₀.order d)) (es : Fin qMax → ZMod (P.G₀.order d))
    (hGood : ∀ j : Fin qMax, x + es j ≠ 0) :
    let q := P.G₀.order d
    let fVal : ZMod q := Finset.univ.prod fun j : Fin qMax => x + es j
    let hf : fVal ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hGood j
    let φ (b : ZMod q) := (bbsRedMaskBijection fVal b x hf).symm
    let env := bbsRedEnvOfVecs P r n d qMax x false jStar bg (φ bg w₀) b₀ (φ b₀ w₁) bs
      (fun i => φ (bs i) (wi i)) es
    let params := toBBSParams P.toPairingGroupFamily d r (w₀ • P.G₀.generator d)
      (w₁ • P.G₀.generator d) (fun i => wi i • P.G₀.generator d)
    (env.pre.fRoots.map fun (t : ℕ) => x + (t : ZMod q)).prod = fVal ∧
    bbsRedParamsOf P.toPairingGroupFamily d r x fVal env.masks.bg env.masks.gg
        env.masks.b₀ env.masks.g₀Exp
        (fun i => (env.vecs.bs.getD i.val 0 : ZMod q))
        (fun i => (env.vecs.gs.getD i.val 0 : ZMod q)) = params ∧
    env.pre.pkWord = encPKPayload ((P.G₀.encode d params.g₀, P.G₀.encode d params.h₀,
      List.ofFn fun i => P.G₀.encode d (params.h i)),
      P.G₁.encode d (x • P.G₁.generator d)) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q fVal hf φ env params
  obtain ⟨hbg, hgg, hb₀, hg₀, hbsL, hgsL, hesL⟩ :=
    bbsRedEnvOfVecs_fields P r n d x false jStar bg (φ bg w₀) b₀ (φ b₀ w₁) bs
      (fun i => φ (bs i) (wi i)) es
  have hfR_eq : env.pre.fRoots = env.vecs.es := rfl
  have hfRoots : (env.pre.fRoots.map fun (t : ℕ) => x + (t : ZMod q)).prod = fVal := by
    rw [hfR_eq, hesL, List.map_ofFn, List.prod_ofFn]
    simp [fVal]
  have hparams : bbsRedParamsOf P.toPairingGroupFamily d r x fVal env.masks.bg env.masks.gg
      env.masks.b₀ env.masks.g₀Exp
      (fun i => (env.vecs.bs.getD i.val 0 : ZMod q))
      (fun i => (env.vecs.gs.getD i.val 0 : ZMod q)) = params := by
    have hbs : ∀ i : Fin r, (env.vecs.bs.getD i.val 0 : ZMod q) = bs i := fun i => by
      rw [hbsL]; simp [List.getD_eq_getElem?_getD]
    have hgs : ∀ i : Fin r, (env.vecs.gs.getD i.val 0 : ZMod q) = φ (bs i) (wi i) := fun i => by
      rw [hgsL]; simp [List.getD_eq_getElem?_getD]
    dsimp only [bbsRedParamsOf, params, toBBSParams]
    rw [hbg, hgg, hb₀, hg₀]
    simp only [ZMod.natCast_zmod_val, hbs, hgs, φ]
    simp [bbsRedMaskBijection, ← mul_assoc, mul_inv_cancel₀ hf]
  refine ⟨hfRoots, hparams, ?_⟩
  have hpk := bbsRedPrepareEnv_pkWord P r n d (qMax := qMax) x false jStar
    ([bg.val, (φ bg w₀).val, b₀.val, (φ b₀ w₁).val] ++
      (List.ofFn fun i : Fin r => (bs i).val) ++
      (List.ofFn fun i : Fin r => (φ (bs i) (wi i)).val) ++
      (List.ofFn fun i : Fin qMax => (es i).val))
  have henv : bbsRedPrepareEnv P r ⟨n, d, P.G₁.encode d (x • P.G₁.generator d),
      List.ofFn fun i : Fin (qMax + 2) => P.G₀.encode d ((x ^ i.val) • P.G₀.generator d)⟩
      false jStar
      ([bg.val, (φ bg w₀).val, b₀.val, (φ b₀ w₁).val] ++
        (List.ofFn fun i : Fin r => (bs i).val) ++
        (List.ofFn fun i : Fin r => (φ (bs i) (wi i)).val) ++
        (List.ofFn fun i : Fin qMax => (es i).val)) = env := rfl
  dsimp only at hpk
  rw [henv] at hpk
  rw [hpk, hfRoots, hparams]

private theorem bbsRedEnv_false_step (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d)) (jStar : ℕ)
    (bg b₀ w₀ w₁ : ZMod (P.G₀.order d))
    (bs wi : Fin r → ZMod (P.G₀.order d)) (es : Fin qMax → ZMod (P.G₀.order d))
    (hGood : ∀ j : Fin qMax, x + es j ≠ 0) :
    let q := P.G₀.order d
    let fVal : ZMod q := Finset.univ.prod fun j : Fin qMax => x + es j
    let hf : fVal ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hGood j
    let φ (b : ZMod q) := (bbsRedMaskBijection fVal b x hf).symm
    let env := bbsRedEnvOfVecs P r n d qMax x false jStar bg (φ bg w₀) b₀ (φ b₀ w₁) bs
      (fun i => φ (bs i) (wi i)) es
    let params := toBBSParams P.toPairingGroupFamily d r (w₀ • P.G₀.generator d)
      (w₁ • P.G₀.generator d) (fun i => wi i • P.G₀.generator d)
    ∀ (req : Unit × List Bool) (st : List (ℕ × List ℕ)), st.length < qMax →
      ((ProbComp.eval (bbsRedHandler P r env req st)).map
          (fun (a, s') => (a, bbsStateProj q s'))) =
        bbsTapeWordOracle P n d r params x es req (bbsStateProj q st) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hq : 0 < P.G₀.order d := hprime.elim.pos
  have : NeZero (P.G₀.order d) := ⟨hq.ne'⟩
  intro q fVal hf φ env params req st hlen
  obtain ⟨hfRoots, hparams, _⟩ := bbsRedEnv_false_params P r n d x jStar bg b₀ w₀ w₁ bs wi es hGood
  obtain ⟨hbg, hgg, hb₀, hg₀, hbsL, hgsL, hesL⟩ :=
    bbsRedEnvOfVecs_fields P r n d x false jStar bg (φ bg w₀) b₀ (φ b₀ w₁) bs
      (fun i => φ (bs i) (wi i)) es
  have hbd : env.base.d = d := rfl
  cases hm : decodeMsgVector q r req.2 with
  | none =>
    dsimp only [bbsRedHandler, bbsTapeWordOracle]
    rw [hm, hbd]
    cases hnat : natListDecoder.decode req.2 with
    | none => simp only [ProbComp.eval_pure, PMF.map, PMF.pure_bind]; rfl
    | some mNats =>
      have hbad : ¬(mNats.length = r ∧ mNats.all (· < q) = true) := fun h => by
        rcases (decodeMsgVector_eq_some_iff_natList req.2 mNats).mp ⟨hnat, h⟩ with ⟨m, hm', _⟩
        simp [hm] at hm'
      have hif : ((mNats.length == r) && mNats.all (· < q)) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        by_cases hl : mNats.length = r
        · right; rw [← Bool.not_eq_true]; exact fun ha => hbad ⟨hl, ha⟩
        · left; exact hl
      dsimp only
      rw [hif]
      simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.map, PMF.pure_bind]
      rfl
  | some m =>
    have hw : req.2 = encodeMsgVector m := encodeMsgVector_eq_of_decode_eq_some hm
    rcases (decodeMsgVector_eq_some_iff_natList req.2 _).mpr ⟨m, hm, rfl, hw⟩ with
      ⟨hnat, hmlen, hmall⟩
    have hbn : env.base.n = n := rfl
    have hmall' : (List.ofFn fun i : Fin r => (m i).val).all (· < P.G₀.order d) = true := hmall
    dsimp only [bbsRedHandler, bbsTapeWordOracle]
    rw [hnat, hm, hbd, hbn]
    simp only [hmlen, beq_self_eq_true, hmall', Bool.and_self, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure]
    have hstlen : (bbsStateProj q st).length < qMax := by simpa [bbsStateProj] using hlen
    have hlenProj : (bbsStateProj q st).length = st.length := by simp [bbsStateProj]
    have heNZ : x + es ⟨st.length, hlen⟩ ≠ 0 := hGood ⟨st.length, hlen⟩
    simp only [hstlen, ↓reduceDIte]
    have hne0 : x + es ⟨(bbsStateProj q st).length, hstlen⟩ ≠ 0 := by
      simpa only [hlenProj] using heNZ
    simp only [hne0, ↓reduceIte]
    rw [PMF.map_bind]
    simp only [PMF.map, PMF.pure_bind, Function.comp_def]
    refine congrArg (PMF.bind (ProbComp.eval (P.G₀.sampleExp n d)))
      (funext fun sRaw => congrArg PMF.pure ?_)
    have hbfalse : env.pre.b = false := rfl
    dsimp only [bbsRedHandlerPost]
    rw [hbfalse, hbd]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hesGet : env.vecs.es.getD st.length 0 = (es ⟨st.length, hlen⟩).val := by
      rw [hesL]; simp [List.getD_eq_getElem?_getD, hlen]
    have heNat : modPos q (env.vecs.es.getD st.length 0) = (es ⟨st.length, hlen⟩).val := by
      rw [hesGet, modPos_eq hq, Nat.mod_eq_of_lt (ZMod.val_lt _)]
    have hsNat : modPos q sRaw = ((sRaw : ZMod q)).val := by
      rw [modPos_eq hq, ZMod.val_natCast]
    have hproj : bbsStateProj q (((es ⟨st.length, hlen⟩).val,
        List.ofFn fun i : Fin r => (m i).val) :: st) =
        (es ⟨(bbsStateProj q st).length, hstlen⟩, encodeMsgVector m) :: bbsStateProj q st := by
      simp only [bbsStateProj, List.map_cons, List.length_map, ZMod.natCast_zmod_val]
      rfl
    simp_rw [hlenProj]
    rw [heNat, hsNat, Prod.mk.injEq]
    refine ⟨congrArg (fun aw => encSigPayload (aw, (es ⟨st.length, hlen⟩).val,
      ((sRaw : ZMod q)).val)) ?_, ?_⟩
    · have hlenOm : (omitIdx st.length env.vecs.es).length ≤ qMax :=
        (omitIdx_length_le st.length env.vecs.es).trans (by rw [hesL, List.length_ofFn])
      have hpw : env.base.powerWords = List.ofFn fun i : Fin (qMax + 2) =>
          P.G₀.encode d ((x ^ i.val) • P.G₀.generator d) := rfl
      rw [evalPolyG₀_polyMulLinearMod P d x _ _ (omitIdx st.length env.vecs.es) hlenOm
        env.base.powerWords hpw]
      have hom : ((omitIdx st.length env.vecs.es).map fun (t : ℕ) => x + (t : ZMod q)).prod =
          (x + es ⟨st.length, hlen⟩)⁻¹ * fVal := by
        have hlenEs : st.length < env.vecs.es.length := by rw [hesL, List.length_ofFn]; exact hlen
        have hprod := omitIdx_prod_roots x st.length env.vecs.es hlenEs
        have heqRoot : (env.vecs.es.map fun (t : ℕ) => x + (t : ZMod q)).prod = fVal := hfRoots
        rw [hesGet, ZMod.natCast_zmod_val, heqRoot] at hprod
        exact (eq_inv_mul_iff_mul_eq₀ heNZ).mpr hprod
      have hB : ((modPos q (env.masks.bg + (sRaw : ZMod q).val * env.masks.b₀ +
          addScaledNat q r 0 (List.ofFn fun i => (m i).val) env.vecs.bs) : ℕ) : ZMod q) =
          bg + (sRaw : ZMod q) * b₀ + ∑ i : Fin r, m i * bs i := by
        rw [hbg, hb₀, hbsL, modPos_addScaledNat_ofFn hq bg b₀ (sRaw : ZMod q) m bs,
          ZMod.natCast_zmod_val]
      have hC : ((modPos q (env.masks.gg + (sRaw : ZMod q).val * env.masks.g₀Exp +
          addScaledNat q r 0 (List.ofFn fun i => (m i).val) env.vecs.gs) : ℕ) : ZMod q) =
          φ bg w₀ + (sRaw : ZMod q) * φ b₀ w₁ + ∑ i : Fin r, m i * φ (bs i) (wi i) := by
        rw [hgg, hg₀, hgsL, modPos_addScaledNat_ofFn hq (φ bg w₀) (φ b₀ w₁) (sRaw : ZMod q) m
          (fun i => φ (bs i) (wi i)), ZMod.natCast_zmod_val]
      have hmc := msgCommit_bbsRedParamsOf P.toPairingGroupFamily d r x fVal bg (φ bg w₀)
        b₀ (φ b₀ w₁) bs (fun i => φ (bs i) (wi i)) (sRaw : ZMod q) m
      have hpar2 : bbsRedParamsOf P.toPairingGroupFamily d r x fVal bg (φ bg w₀) b₀ (φ b₀ w₁) bs
          (fun i => φ (bs i) (wi i)) = params := by
        dsimp only [bbsRedParamsOf, params, toBBSParams]
        simp [φ, bbsRedMaskBijection, ← mul_assoc, mul_inv_cancel₀ hf]
      rw [hpar2] at hmc
      change P.G₀.encode d ((((omitIdx st.length env.vecs.es).map
        fun (t : ℕ) => x + (t : ZMod q)).prod * ((_ : ZMod q) * x + (_ : ZMod q))) •
        P.G₀.generator d) = _
      rw [hom, hB, hC, mul_assoc, ← smul_smul, ← hmc]
      rfl
    · simp only [hlenProj] at hproj ⊢
      rw [hw]
      exact hproj

private theorem bbsRedHandler_length_step (P : DecodablePairingGroupFamily) (r : ℕ)
    (env : BBSRedEnv P.toPairingGroupFamily) (req : Unit × List Bool)
    (st : List (ℕ × List ℕ)) {a : List Bool} {s' : List (ℕ × List ℕ)}
    (hmem : (a, s') ∈ (ProbComp.eval (bbsRedHandler P r env req st)).support) :
    s'.length ≤ st.length + 1 := by
  dsimp only [bbsRedHandler] at hmem
  cases hnat : natListDecoder.decode req.2 with
  | none => simp only [hnat, ProbComp.eval_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hmem; rw [hmem.2]; omega
  | some mNats =>
    rw [hnat] at hmem
    by_cases hchk : (mNats.length == r && mNats.all (· < P.G₀.order env.base.d)) = true
    · simp only [hchk, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem
      rcases hmem with ⟨sRaw, _, hs⟩
      dsimp only [bbsRedHandlerPost] at hs
      split_ifs at hs <;> (have h2 := congrArg Prod.snd hs; dsimp only at h2; rw [h2]; simp)
    · have hchkF : (mNats.length == r && mNats.all (· < P.G₀.order env.base.d)) = false :=
        Bool.eq_false_iff.mpr hchk
      simp only [hchkF, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      rw [hmem.2]; omega

private theorem bbsRedEnv_false_runWith (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d)) (jStar : ℕ)
    (bg b₀ w₀ w₁ : ZMod (P.G₀.order d))
    (bs wi : Fin r → ZMod (P.G₀.order d)) (es : Fin qMax → ZMod (P.G₀.order d))
    (hGood : ∀ j : Fin qMax, x + es j ≠ 0) {α : Type} :
    let q := P.G₀.order d
    let fVal : ZMod q := Finset.univ.prod fun j : Fin qMax => x + es j
    let hf : fVal ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hGood j
    let φ (b : ZMod q) := (bbsRedMaskBijection fVal b x hf).symm
    let env := bbsRedEnvOfVecs P r n d qMax x false jStar bg (φ bg w₀) b₀ (φ b₀ w₁) bs
      (fun i => φ (bs i) (wi i)) es
    let params := toBBSParams P.toPairingGroupFamily d r (w₀ • P.G₀.generator d)
      (w₁ • P.G₀.generator d) (fun i => wi i • P.G₀.generator d)
    ∀ {k : ℕ} {prog : WordOracleComp Unit α}, prog.IsQueryBounded k →
      ∀ (st : List (ℕ × List ℕ)), st.length + k ≤ qMax →
        (ProbOracleComp.runWith (fun req s => ProbComp.eval (bbsRedHandler P r env req s))
            prog st).map (fun (a, s') => (a, bbsStateProj q s')) =
          ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es) prog
            (bbsStateProj q st)
  | k, prog, hQ, st, hk => by
    induction hQ generalizing st with
    | pure a k => simp [ProbOracleComp.runWith_pure]
    | liftBind q cont k hq ih =>
      rcases q with m | extQ
      · simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm, PMF.map_bind]
        refine congrArg (PMF.bind _) (funext fun v => ?_)
        simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using ih v st hk
      · simp only [Sum.elim_inr] at hk
        have hlt : st.length < qMax := by omega
        let fVal : ZMod (P.G₀.order d) := Finset.univ.prod fun j : Fin qMax => x + es j
        have hf : fVal ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hGood j
        let φ (b : ZMod (P.G₀.order d)) := (bbsRedMaskBijection fVal b x hf).symm
        let env := bbsRedEnvOfVecs P r n d qMax x false jStar bg (φ bg w₀) b₀ (φ b₀ w₁) bs
          (fun i => φ (bs i) (wi i)) es
        have hstep := bbsRedEnv_false_step P r n d x jStar bg b₀ w₀ w₁ bs wi es hGood extQ st hlt
        simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm, PMF.map_bind]
        dsimp only [StateT.run, OracleComp.sumHandler_inr]
        rw [← hstep, PMF.bind_map]
        ext y
        simp only [PMF.bind_apply]
        refine tsum_congr fun ⟨a, s₁⟩ => ?_
        by_cases hzero : (ProbComp.eval (bbsRedHandler P r env extQ st)) (a, s₁) = 0
        · dsimp only [env, φ, fVal] at hzero
          simp [hzero]
        · have hmem : (a, s₁) ∈ (ProbComp.eval (bbsRedHandler P r env extQ st)).support := by
            simp [PMF.mem_support_iff, hzero]
          have hlen1 := bbsRedHandler_length_step P r env extQ st hmem
          have hih := congrArg (fun p => p y) (ih a s₁ (by omega))
          simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run, PMF.map_apply,
            Function.comp_def] using congrArg (_ * ·) hih

private theorem uniform_decide_eq_le {α : Type} [Fintype α] [Nonempty α]
    (p₀ : α) (pred : α → Bool) (hbad : ∀ a, pred a = true → a = p₀) :
    ((PMF.uniformOfFintype α).map pred) true ≤
      ((1 / (Fintype.card α : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  simpa only [PMF.map, PMF.pure_bind, Function.comp_def] using
    bind_uniform_decide_eq_le p₀ (fun _ => PMF.pure ()) (fun a _ => pred a)
      fun a _ ha => hbad a ha

private def swapCoordEquiv {α : Type} {Q : ℕ} (k₀ : Fin Q) :
    ((Fin Q → α) × α) ≃ ((Fin Q → α) × α) where
  toFun p := (Function.update p.1 k₀ p.2, p.1 k₀)
  invFun p := (Function.update p.1 k₀ p.2, p.1 k₀)
  left_inv p := Prod.ext (by ext j; by_cases hj : j = k₀ <;> simp [hj]) (by simp)
  right_inv p := Prod.ext (by ext j; by_cases hj : j = k₀ <;> simp [hj]) (by simp)

private theorem uniformOfFintype_pi_update {α : Type} [Fintype α] [Nonempty α]
    {Q : ℕ} (k₀ : Fin Q) :
    (PMF.uniformOfFintype (Fin Q → α)).bind (fun es =>
        (PMF.uniformOfFintype α).map (fun v => Function.update es k₀ v)) =
      PMF.uniformOfFintype (Fin Q → α) := by
  classical
  have hprod : ((PMF.uniformOfFintype ((Fin Q → α) × α)).map (swapCoordEquiv k₀)).map Prod.fst =
      PMF.uniformOfFintype (Fin Q → α) := by
    rw [PMF.uniformOfFintype_map_equiv (swapCoordEquiv k₀), PMF.uniformOfFintype_prod_map_fst]
  conv_rhs => rw [← hprod, PMF.map_comp, ← PMF.uniformOfFintype_prod]
  simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, swapCoordEquiv]
  rfl

private def bbsKeyTupleEquiv (q r : ℕ) :
    (ZMod q × ZMod q × ZMod q × (Fin r → ZMod q)) ≃ (Fin (r + 3) → ZMod q) where
  toFun p k :=
    if h0 : k.val = 0 then p.1
    else if h1 : k.val = 1 then p.2.1
    else if h2 : k.val = 2 then p.2.2.1
    else p.2.2.2 ⟨k.val - 3, by omega⟩
  invFun v := (v 0, v 1, v 2, fun i => v ⟨i.val + 3, by omega⟩)
  left_inv p := by
    rcases p with ⟨w₀, w₁, x, wi⟩
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => ?_)))
    dsimp only
    rw [dite_eq_right (fun h => by omega), dite_eq_right (fun h => by omega),
      dite_eq_right (fun h => by omega)]
    exact congrArg wi (Fin.ext (by dsimp; omega))
  right_inv v := by
    ext k; rcases k with ⟨k, hk⟩
    have hfin : ∀ (a : ℕ) (ha : a < r + 3), a = k → v ⟨a, ha⟩ = v ⟨k, hk⟩ :=
      fun a ha h => congrArg v (Fin.ext h)
    dsimp only
    split_ifs with h0 h1 h2
    · exact congrArg v (Fin.ext (by dsimp [Fin.val_ofNat]; exact h0.symm))
    · exact congrArg v
        (Fin.ext (by dsimp [Fin.val_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; exact h1.symm))
    · exact congrArg v
        (Fin.ext (by dsimp [Fin.val_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; exact h2.symm))
    · exact hfin (k - 3 + 3) (by omega) (by omega)

private theorem succProbability_type1_unused_k_le (P : DecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) (r qMax : ℕ)
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (x : ZMod (P.G₀.order d)) (prog : WordOracleComp Unit (List Bool × List Bool))
    (k₀ : Fin qMax) :
    let q := P.G₀.order d
    ((PMF.uniformOfFintype (Fin qMax → ZMod q)).bind fun es =>
      (ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es) prog []).map
        fun ((_, sigWord), queried) =>
          (sigPayloadDecoder.decode sigWord).elim false fun (_, eNat, _) =>
            decide (queried.length ≤ k₀.val ∧ (eNat : ZMod q) = es k₀)) true ≤
      (q : ℝ≥0∞)⁻¹ := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q
  conv_lhs =>
    rw [← uniformOfFintype_pi_update (α := ZMod q) k₀]
  simp only [PMF.bind_bind, PMF.bind_map, PMF.bind_apply, PMF.uniformOfFintype_apply,
    Fintype.card_fun, ZMod.card, Nat.cast_pow, tsum_fintype, Function.comp_def]
  have hpt : ∀ (es : Fin qMax → ZMod q),
      ∑ v : ZMod q, (q : ℝ≥0∞)⁻¹ *
        ((ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x (Function.update es k₀ v))
            prog []).map fun ((_, sigWord), queried) =>
          (sigPayloadDecoder.decode sigWord).elim false fun (_, eNat, _) =>
            decide (queried.length ≤ k₀.val ∧ (eNat : ZMod q) = Function.update es k₀ v k₀)) true ≤
        (q : ℝ≥0∞)⁻¹ := fun es => by
    have hrewrite : ∀ v : ZMod q,
        ((ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x (Function.update es k₀ v))
            prog []).map fun ((_, sigWord), queried) =>
          (sigPayloadDecoder.decode sigWord).elim false fun (_, eNat, _) =>
            decide (queried.length ≤ k₀.val ∧ (eNat : ZMod q) = Function.update es k₀ v k₀)) true =
          ∑' p : (List Bool × List Bool) × List (ZMod q × List Bool),
            if (p.2.length ≤ k₀.val ∧
                (sigPayloadDecoder.decode p.1.2).elim false
                  (fun (_, eNat, _) => decide ((eNat : ZMod q) = v)) = true) then
              (ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es) prog []) p
            else 0 := fun v => by
      simp only [PMF.map_apply]
      refine tsum_congr fun ⟨⟨mW, sW⟩, st⟩ => ?_
      cases sigPayloadDecoder.decode sW with
      | none => simp
      | some dec =>
        rcases dec with ⟨_, eNat, _⟩
        by_cases hl : st.length ≤ k₀.val
        · rw [runWith_bbsTapeWord_update_unused P n d r params x es k₀ v prog [] (mW, sW) st hl]
          by_cases he : (eNat : ZMod q) = v <;> simp [hl, he]
        · simp [hl]
    simp_rw [hrewrite, ← ENNReal.tsum_mul_left]
    calc ∑ v : ZMod q, ∑' p : (List Bool × List Bool) × List (ZMod q × List Bool),
          (q : ℝ≥0∞)⁻¹ *
            (if (p.2.length ≤ k₀.val ∧
                (sigPayloadDecoder.decode p.1.2).elim false
                  (fun (_, eNat, _) => decide ((eNat : ZMod q) = v)) = true) then
              (ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es) prog []) p
            else 0)
        = ∑' v : ZMod q, ∑' p : (List Bool × List Bool) × List (ZMod q × List Bool),
            (q : ℝ≥0∞)⁻¹ *
              (if (p.2.length ≤ k₀.val ∧
                  (sigPayloadDecoder.decode p.1.2).elim false
                    (fun (_, eNat, _) => decide ((eNat : ZMod q) = v)) = true) then
                (ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es) prog []) p
              else 0) := (tsum_fintype _).symm
      _ = ∑' p : (List Bool × List Bool) × List (ZMod q × List Bool),
            ∑' v : ZMod q, (q : ℝ≥0∞)⁻¹ *
              (if (p.2.length ≤ k₀.val ∧
                  (sigPayloadDecoder.decode p.1.2).elim false
                    (fun (_, eNat, _) => decide ((eNat : ZMod q) = v)) = true) then
                (ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es) prog []) p
              else 0) := tsum_comm
      _ ≤ ∑' p : (List Bool × List Bool) × List (ZMod q × List Bool),
            (q : ℝ≥0∞)⁻¹ *
              (ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es) prog []) p := by
          refine tsum_le_tsum fun p => ?_
          rw [tsum_fintype]
          cases hd : sigPayloadDecoder.decode p.1.2 with
          | none => simp
          | some dec =>
            rcases dec with ⟨_, eNat, _⟩
            by_cases hl : p.2.length ≤ k₀.val
            · simp only [Option.elim_some, hl, true_and, decide_eq_true_eq, mul_ite, mul_zero]
              rw [Finset.sum_ite_eq]
              simp
            · simp [hl]
      _ = (q : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  calc ∑ es : Fin qMax → ZMod q, (↑q ^ Fintype.card (Fin qMax) : ℝ≥0∞)⁻¹ * _
      ≤ ∑ _es : Fin qMax → ZMod q, (↑q ^ Fintype.card (Fin qMax) : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹ :=
        Finset.sum_le_sum fun es _ => by gcongr; exact hpt es
    _ = (q : ℝ≥0∞)⁻¹ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
          nsmul_eq_mul, ← mul_assoc, Nat.cast_pow]
        rw [ENNReal.mul_inv_cancel (pow_ne_zero _ (Nat.cast_ne_zero.mpr hprime.elim.ne_zero))
          (ENNReal.pow_ne_top (ENNReal.natCast_ne_top q)), one_mul]

private theorem succProbability_type1_unused_pt {q qMax : ℕ} (es : Fin qMax → ZMod q)
    (sigWord : List Bool) (queried : List (ZMod q × List Bool)) :
    (if ((sigPayloadDecoder.decode sigWord).elim false fun (_, eNat, _) =>
        decide (∃ k₀ : Fin qMax,
          queried.length ≤ k₀.val ∧ (eNat : ZMod q) = es k₀)) = true then
        (1 : ℝ≥0∞) else 0) ≤
      ∑ k₀ : Fin qMax,
        if ((sigPayloadDecoder.decode sigWord).elim false fun (_, eNat, _) =>
          decide (queried.length ≤ k₀.val ∧ (eNat : ZMod q) = es k₀)) = true then
          (1 : ℝ≥0∞) else 0 := by
  cases sigPayloadDecoder.decode sigWord with
  | none => simp
  | some dec =>
    rcases dec with ⟨_, eNat, _⟩
    simp only [Option.elim_some, decide_eq_true_eq]
    by_cases h : ∃ k₀ : Fin qMax, queried.length ≤ k₀.val ∧ (eNat : ZMod q) = es k₀
    · rcases h with ⟨k₀, hk0, he0⟩
      rw [ite_eq_left_iff.mpr (fun h' => False.elim (h' ⟨k₀, hk0, he0⟩))]
      exact (Finset.single_le_sum (fun _ _ => by simp) (Finset.mem_univ k₀)).trans'
        (by simp [hk0, he0])
    · simp [h]

private theorem succProbability_type1_unused_le (P : DecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) (r qMax : ℕ)
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (x : ZMod (P.G₀.order d)) (prog : WordOracleComp Unit (List Bool × List Bool)) :
    let q := P.G₀.order d
    ((PMF.uniformOfFintype (Fin qMax → ZMod q)).bind fun es =>
      (ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es) prog []).map
        fun ((_, sigWord), queried) =>
          (sigPayloadDecoder.decode sigWord).elim false fun (_, eNat, _) =>
            decide (∃ k₀ : Fin qMax, queried.length ≤ k₀.val ∧ (eNat : ZMod q) = es k₀)) true ≤
      (qMax : ℝ≥0∞) * (P.G₀.order d : ℝ≥0∞)⁻¹ := by
  intro q
  calc ((PMF.uniformOfFintype (Fin qMax → ZMod q)).bind fun es =>
        (ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es) prog []).map
          fun ((_, sigWord), queried) =>
            (sigPayloadDecoder.decode sigWord).elim false fun (_, eNat, _) =>
              decide (∃ k₀ : Fin qMax,
                queried.length ≤ k₀.val ∧ (eNat : ZMod q) = es k₀)) true
      ≤ ∑ k₀ : Fin qMax, ((PMF.uniformOfFintype (Fin qMax → ZMod q)).bind fun es =>
          (ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es) prog []).map
            fun ((_, sigWord), queried) =>
              (sigPayloadDecoder.decode sigWord).elim false fun (_, eNat, _) =>
                decide (queried.length ≤ k₀.val ∧ (eNat : ZMod q) = es k₀)) true := by
        simp only [PMF.bind_apply, PMF.map_apply, tsum_fintype]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun es _ => ?_
        rw [← Finset.mul_sum]
        gcongr
        have hle : (∑' p : (List Bool × List Bool) × List (ZMod q × List Bool),
              if true = ((sigPayloadDecoder.decode p.1.2).elim false fun (_, eNat, _) =>
                  decide (∃ k₀ : Fin qMax, p.2.length ≤ k₀.val ∧ (eNat : ZMod q) = es k₀)) then
                (ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es) prog []) p
              else 0) ≤
            ∑' p : (List Bool × List Bool) × List (ZMod q × List Bool),
              ∑ i : Fin qMax, if true = ((sigPayloadDecoder.decode p.1.2).elim false fun
                  (_, eNat, _) => decide (p.2.length ≤ i.val ∧ (eNat : ZMod q) = es i)) then
                (ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es) prog []) p
              else 0 := by
          refine tsum_le_tsum fun ⟨⟨mW, sW⟩, st⟩ => ?_
          have h1 : (if ((sigPayloadDecoder.decode sW).elim false fun (_, eNat, _) =>
                decide (∃ k₀ : Fin qMax, st.length ≤ k₀.val ∧ (eNat : ZMod q) = es k₀)) = true
                then (1 : ℝ≥0∞) else 0) *
              (ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es) prog [])
                ((mW, sW), st) ≤
              (∑ i : Fin qMax, if ((sigPayloadDecoder.decode sW).elim false fun (_, eNat, _) =>
                decide (st.length ≤ i.val ∧ (eNat : ZMod q) = es i)) = true then
                (1 : ℝ≥0∞) else 0) *
              (ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es) prog [])
                ((mW, sW), st) := by
            gcongr; exact succProbability_type1_unused_pt es sW st
          simpa only [ite_mul, one_mul, zero_mul, Finset.sum_mul, eq_comm] using h1
        have heq : (∑' p : (List Bool × List Bool) × List (ZMod q × List Bool),
              ∑ i : Fin qMax, if true = ((sigPayloadDecoder.decode p.1.2).elim false fun
                  (_, eNat, _) => decide (p.2.length ≤ i.val ∧ (eNat : ZMod q) = es i)) then
                (ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es) prog []) p
              else 0) =
            ∑ i : Fin qMax, ∑' p : (List Bool × List Bool) × List (ZMod q × List Bool),
              if true = ((sigPayloadDecoder.decode p.1.2).elim false fun
                  (_, eNat, _) => decide (p.2.length ≤ i.val ∧ (eNat : ZMod q) = es i)) then
                (ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es) prog []) p
              else 0 := by
          have hsub : ∀ p : (List Bool × List Bool) × List (ZMod q × List Bool),
              (∑ i : Fin qMax, if true = ((sigPayloadDecoder.decode p.1.2).elim false fun
                  (_, eNat, _) => decide (p.2.length ≤ i.val ∧ (eNat : ZMod q) = es i)) then
                (ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es) prog []) p
              else 0) =
              ∑' i : Fin qMax, if true = ((sigPayloadDecoder.decode p.1.2).elim false fun
                  (_, eNat, _) => decide (p.2.length ≤ i.val ∧ (eNat : ZMod q) = es i)) then
                (ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es) prog []) p
              else 0 := fun p => (tsum_fintype _).symm
          rw [tsum_congr hsub, tsum_comm]
          exact tsum_fintype _
        convert hle.trans_eq heq
    _ ≤ ∑ _k₀ : Fin qMax, (P.G₀.order d : ℝ≥0∞)⁻¹ :=
        Finset.sum_le_sum fun k₀ _ =>
          succProbability_type1_unused_k_le P n d r qMax params x prog k₀
    _ = (qMax : ℝ≥0∞) * (P.G₀.order d : ℝ≥0∞)⁻¹ := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem succProbability_type1_badGood_le {q : ℕ} [Fact q.Prime] (qMax : ℕ)
    (x : ZMod q) :
    ((PMF.uniformOfFintype (Fin qMax → ZMod q)).map fun es =>
      decide (∃ j : Fin qMax, x + es j = 0)) true ≤
      (qMax : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ := by
  have hpt : ∀ es : Fin qMax → ZMod q,
      (if decide (∃ j : Fin qMax, x + es j = 0) = true then (1 : ℝ≥0∞) else 0) ≤
        ∑ j : Fin qMax, if decide (x + es j = 0) = true then (1 : ℝ≥0∞) else 0 := fun es => by
    by_cases h : ∃ j : Fin qMax, x + es j = 0
    · rcases h with ⟨j, hj⟩
      rw [ite_eq_left_iff.mpr (fun h' => False.elim (h' (decide_eq_true ⟨j, hj⟩)))]
      refine (Finset.single_le_sum (fun _ _ => by simp) (Finset.mem_univ j)).trans' ?_
      rw [ite_eq_left_iff.mpr (fun h' => False.elim (h' (decide_eq_true hj)))]
    · simp [h]
  calc ((PMF.uniformOfFintype (Fin qMax → ZMod q)).map fun es =>
        decide (∃ j : Fin qMax, x + es j = 0)) true
      ≤ ∑ j : Fin qMax, ((PMF.uniformOfFintype (Fin qMax → ZMod q)).map fun es =>
          decide (x + es j = 0)) true := by
        simp only [PMF.map_apply, tsum_fintype]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun es _ => ?_
        have h2 : (if decide (∃ j : Fin qMax, x + es j = 0) = true then (1 : ℝ≥0∞) else 0) *
              (PMF.uniformOfFintype (Fin qMax → ZMod q)) es ≤
            (∑ j : Fin qMax, if decide (x + es j = 0) = true then (1 : ℝ≥0∞) else 0) *
              (PMF.uniformOfFintype (Fin qMax → ZMod q)) es := by
          gcongr; exact hpt es
        convert (by simpa only [ite_mul, one_mul, zero_mul, Finset.sum_mul, eq_comm] using h2)
    _ ≤ ∑ _j : Fin qMax, (q : ℝ≥0∞)⁻¹ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← uniformOfFintype_pi_update (α := ZMod q) j, PMF.map_bind]
        simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_fun, ZMod.card,
          Nat.cast_pow, tsum_fintype, PMF.map_comp, Function.comp_def, Function.update_self]
        have hb : ((PMF.uniformOfFintype (ZMod q)).map fun v => decide (x + v = 0)) true ≤
            (q : ℝ≥0∞)⁻¹ := by
          have hb0 := uniform_decide_eq_le (-x) (fun v => decide (x + v = 0)) fun v hv => by
            linear_combination decide_eq_true_eq.mp hv
          simpa [ENNReal.coe_div, ZMod.card,
            Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime q).ne_zero] using hb0
        calc ∑ _es : Fin qMax → ZMod q, (↑q ^ Fintype.card (Fin qMax) : ℝ≥0∞)⁻¹ *
              ((PMF.uniformOfFintype (ZMod q)).map fun v => decide (x + v = 0)) true
            ≤ ∑ _es : Fin qMax → ZMod q, (↑q ^ Fintype.card (Fin qMax) : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹ :=
              Finset.sum_le_sum fun _ _ => by gcongr
          _ = (q : ℝ≥0∞)⁻¹ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
                nsmul_eq_mul, ← mul_assoc, Nat.cast_pow]
              rw [ENNReal.mul_inv_cancel
                (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime q).ne_zero))
                (ENNReal.pow_ne_top (ENNReal.natCast_ne_top q)), one_mul]
    _ = (qMax : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem bbsRed_false_badBg_eq {q r : ℕ} [Fact q.Prime]
    (fVal x : ZMod q) (hf : fVal ≠ 0) (bg b₀ w₀ w₁ eStar sStar : ZMod q)
    (bs wi mStar : Fin r → ZMod q) :
    let φ (b : ZMod q) := (bbsRedMaskBijection fVal b x hf).symm
    let BStar := bg + sStar * b₀ + ∑ i : Fin r, mStar i * bs i
    let CStar := φ bg w₀ + sStar * φ b₀ w₁ + ∑ i : Fin r, mStar i * φ (bs i) (wi i)
    BStar * (-eStar) + CStar =
      bg * (-(x + eStar)) +
        (fVal⁻¹ * (w₀ + sStar * w₁ + ∑ i : Fin r, mStar i * wi i) -
          (sStar * b₀ + ∑ i : Fin r, mStar i * bs i) * (x + eStar)) := by
  intro φ BStar CStar
  have hsum : (∑ i : Fin r, mStar i * φ (bs i) (wi i)) =
      fVal⁻¹ * (∑ i : Fin r, mStar i * wi i) - (∑ i : Fin r, mStar i * bs i) * x := by
    have hpt : ∀ i : Fin r, mStar i * φ (bs i) (wi i) =
        fVal⁻¹ * (mStar i * wi i) - (mStar i * bs i) * x := fun i => by
      simp only [φ, bbsRedMaskBijection, Equiv.coe_fn_symm_mk]
      ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  dsimp only [BStar, CStar]
  rw [hsum]
  simp only [φ, bbsRedMaskBijection, Equiv.coe_fn_symm_mk]
  ring

private theorem bbsRedEnv_false_badBg_notMem {q qMax : ℕ} [Fact q.Prime]
    {sigWord : List Bool} {aWord : List Bool} {eStar : ZMod q} {sNat : ℕ}
    (hsigDec : sigPayloadDecoder.decode sigWord = some (aWord, eStar.val, sNat))
    {es : Fin qMax → ZMod q} {queried : List (ZMod q × List Bool)}
    (hinvQ : (queried.map Prod.fst).reverse =
      (List.ofFn fun i : Fin qMax => es i).take queried.length)
    (hnotMem : eStar ∉ queried.map Prod.fst)
    (hused : ¬((sigPayloadDecoder.decode sigWord).elim false fun (_, eNat, _) =>
      decide (∃ k₀ : Fin qMax, queried.length ≤ k₀.val ∧ (eNat : ZMod q) = es k₀)) = true) :
    ((List.ofFn fun i : Fin qMax => (es i).val).map fun (t : ℕ) => (t : ZMod q) - eStar).prod ≠
      0 := by
  intro hp0
  rw [List.prod_eq_zero_iff] at hp0
  simp only [List.mem_map, List.mem_ofFn] at hp0
  rcases hp0 with ⟨t, ⟨k₀, rfl⟩, htEq⟩
  have hesK : es k₀ = eStar := sub_eq_zero.mp (by simpa [ZMod.natCast_zmod_val] using htEq)
  have hleK : queried.length ≤ k₀.val := by
    by_contra hltK
    exact hnotMem ((bbsTapeWord_queriedEs_iff es queried hinvQ eStar).mpr ⟨k₀, by omega, hesK⟩)
  apply hused
  rw [hsigDec]
  simp only [Option.elim_some, ZMod.natCast_zmod_val, decide_eq_true_eq]
  exact ⟨k₀, hleK, hesK.symm⟩

private theorem bbsRedEnv_false_badBg_exists (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d)) (jStar : ℕ)
    (b₀ w₀ w₁ : ZMod (P.G₀.order d))
    (bs wi : Fin r → ZMod (P.G₀.order d)) (es : Fin qMax → ZMod (P.G₀.order d))
    (hGood : ∀ j : Fin qMax, x + es j ≠ 0)
    {msgWord sigWord : List Bool} {queried : List (ZMod (P.G₀.order d) × List Bool)}
    (hinvQ : (queried.map Prod.fst).reverse =
      (List.ofFn fun i : Fin qMax => es i).take queried.length)
    (htype1 : (let q := P.G₀.order d
      let params := toBBSParams P.toPairingGroupFamily d r (w₀ • P.G₀.generator d)
        (w₁ • P.G₀.generator d) (fun i => wi i • P.G₀.generator d)
      let pkWord := encPKPayload ((P.G₀.encode d params.g₀, P.G₀.encode d params.h₀,
        List.ofFn fun i => P.G₀.encode d (params.h i)),
        P.G₁.encode d (x • P.G₁.generator d))
      isMsgVector q r msgWord && !((queried.map Prod.snd).contains msgWord) &&
        bbsVectorVerify P d r pkWord msgWord sigWord &&
        (bbsIsType1E q x sigWord (queried.map Prod.fst) == true)) = true)
    (hused : ¬((sigPayloadDecoder.decode sigWord).elim false fun (_, eNat, _) =>
      decide (∃ k₀ : Fin qMax,
        queried.length ≤ k₀.val ∧ (eNat : ZMod (P.G₀.order d)) = es k₀)) = true) :
    let q := P.G₀.order d
    let fVal : ZMod q := Finset.univ.prod fun j : Fin qMax => x + es j
    let hf : fVal ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hGood j
    let φ (b : ZMod q) := (bbsRedMaskBijection fVal b x hf).symm
    ∃ bg₀ : ZMod q, ∀ bg : ZMod q,
      let env := bbsRedEnvOfVecs P r n d qMax x false jStar bg (φ bg w₀) b₀ (φ b₀ w₁) bs
        (fun i => φ (bs i) (wi i)) es
      qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env (msgWord, sigWord)) = true ∨
        bg = bg₀ := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q fVal hf φ
  simp only [Bool.and_eq_true, beq_iff_eq] at htype1
  rcases htype1 with ⟨⟨⟨_, _⟩, hver⟩, hT1⟩
  obtain ⟨mStar, aStar, eStar, sStar, rfl, rfl, hverP⟩ :=
    bbsVectorVerify_unpack P d r (w₀ • P.G₀.generator d) (w₁ • P.G₀.generator d)
      (fun i => wi i • P.G₀.generator d) (x • P.G₁.generator d) msgWord sigWord hver
  have hsigDec : sigPayloadDecoder.decode
      (encSigPayload (P.G₀.encode d aStar, eStar.val, sStar.val)) =
      some (P.G₀.encode d aStar, eStar.val, sStar.val) := sigPayloadDecoder.decode_enc _
  let c₀ := fVal⁻¹ * (w₀ + sStar * w₁ + ∑ i : Fin r, mStar i * wi i) -
    (sStar * b₀ + ∑ i : Fin r, mStar i * bs i) * (x + eStar)
  refine ⟨if x + eStar = 0 then 0 else (x + eStar)⁻¹ * c₀, fun bg => ?_⟩
  let env := bbsRedEnvOfVecs P r n d qMax x false jStar bg (φ bg w₀) b₀ (φ b₀ w₁) bs
    (fun i => φ (bs i) (wi i)) es
  obtain ⟨hfRoots, hparams, _⟩ := bbsRedEnv_false_params P r n d x jStar bg b₀ w₀ w₁ bs wi es hGood
  obtain ⟨hbg, hgg, hb₀, hg₀, hbsL, hgsL, hesL⟩ :=
    bbsRedEnvOfVecs_fields P r n d x false jStar bg (φ bg w₀) b₀ (φ b₀ w₁) bs
      (fun i => φ (bs i) (wi i)) es
  have hverRed : Verify (bbsRedParamsOf P.toPairingGroupFamily d r x
      (env.pre.fRoots.map fun (t : ℕ) => x + (t : ZMod q)).prod env.masks.bg env.masks.gg
      env.masks.b₀ env.masks.g₀Exp (fun i => (env.vecs.bs.getD i.val 0 : ZMod q))
      (fun i => (env.vecs.gs.getD i.val 0 : ZMod q))) (x • P.G₁.generator d) mStar
      { A := aStar, e := eStar, s := sStar } := by rw [hfRoots, hparams]; exact hverP
  by_cases hxe : x + eStar = 0
  · exact Or.inl (bbsRedPost_qsdhWin_of_verify P r n d (qMax := qMax) x false jStar _
      (mStar := mStar) (aStar := aStar) (eStar := eStar) (sStar := sStar) hverRed (Or.inl hxe))
  · have hnotMem : eStar ∉ queried.map Prod.fst := by
      dsimp only [bbsIsType1E] at hT1; rw [hsigDec] at hT1
      simp only [ZMod.natCast_zmod_val, decide_eq_true_eq] at hT1; exact hT1.resolve_left hxe
    have hprodNZ : (env.pre.fRoots.map fun (t : ℕ) => (t : ZMod q) - eStar).prod ≠ 0 := by
      have hfR : env.pre.fRoots = env.vecs.es := rfl
      rw [hfR, hesL]
      exact bbsRedEnv_false_badBg_notMem hsigDec hinvQ hnotMem hused
    let BStar := bg + sStar * b₀ + ∑ i : Fin r, mStar i * bs i
    let CStar := φ bg w₀ + sStar * φ b₀ w₁ + ∑ i : Fin r, mStar i * φ (bs i) (wi i)
    by_cases hlin : BStar * (-eStar) + CStar = 0
    · right
      have hlin' := bbsRed_false_badBg_eq fVal x hf bg b₀ w₀ w₁ eStar sStar bs wi mStar
      change BStar * (-eStar) + CStar = bg * (-(x + eStar)) + c₀ at hlin'
      rw [hlin] at hlin'
      have hmul : bg * (x + eStar) = c₀ := by linear_combination hlin'
      rw [ite_eq_right_iff.mpr (fun h' => absurd h' hxe)]
      calc bg = bg * (x + eStar) * (x + eStar)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hxe, mul_one]
        _ = (x + eStar)⁻¹ * c₀ := by rw [hmul, mul_comm]
    · have hB' : (env.masks.bg : ZMod q) + sStar * (env.masks.b₀ : ZMod q) +
          ∑ i : Fin r, mStar i * (env.vecs.bs.getD i.val 0 : ZMod q) = BStar := by
        rw [hbg, hb₀, hbsL]; simp [BStar, List.getD_eq_getElem?_getD]
      have hC' : (env.masks.gg : ZMod q) + sStar * (env.masks.g₀Exp : ZMod q) +
          ∑ i : Fin r, mStar i * (env.vecs.gs.getD i.val 0 : ZMod q) = CStar := by
        rw [hgg, hg₀, hgsL]; simp [CStar, List.getD_eq_getElem?_getD]
      have hNZ : (((env.masks.bg : ZMod q) + sStar * (env.masks.b₀ : ZMod q) +
            ∑ i : Fin r, mStar i * (env.vecs.bs.getD i.val 0 : ZMod q)) * (-eStar) +
          ((env.masks.gg : ZMod q) + sStar * (env.masks.g₀Exp : ZMod q) +
            ∑ i : Fin r, mStar i * (env.vecs.gs.getD i.val 0 : ZMod q))) *
          (env.pre.fRoots.map fun (t : ℕ) => (t : ZMod q) - eStar).prod ≠ 0 := by
        rw [hB', hC']; exact mul_ne_zero hlin hprodNZ
      exact Or.inl (bbsRedPost_qsdhWin_of_verify P r n d (qMax := qMax) x false jStar _
        (mStar := mStar) (aStar := aStar) (eStar := eStar) (sStar := sStar) hverRed (Or.inr hNZ))

private noncomputable def bbsUniformWordGameType (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r : ℕ) (adversary : Forger) (n : ℕ) (isType1 : Bool) : Game :=
  let q := P.G₀.order d
  (PMF.uniformOfFintype (Fin (r + 3) → ZMod q)).bind fun v =>
    let g₀ := v 0 • P.G₀.generator d
    let h₀ := v 1 • P.G₀.generator d
    let x := v 2
    let h : Fin r → P.G₀.Carrier d := fun i => v ⟨i.val + 3, by omega⟩ • P.G₀.generator d
    let params := toBBSParams P.toPairingGroupFamily d r g₀ h₀ h
    let pkWord := encPKPayload ((P.G₀.encode d g₀, P.G₀.encode d h₀,
      List.ofFn fun i => P.G₀.encode d (h i)), P.G₁.encode d (x • P.G₁.generator d))
    (ProbOracleComp.runWith (bbsUniformWordOracle P n d r params x)
      (adversary n pkWord) []).map fun ((msgWord, sigWord), queried) =>
      isMsgVector q r msgWord && !((queried.map Prod.snd).contains msgWord) &&
        bbsVectorVerify P d r pkWord msgWord sigWord &&
        (bbsIsType1E q x sigWord (queried.map Prod.fst) == isType1)

private noncomputable def bbsQsdhIdealVecBranch (P : DecodablePairingGroupFamily)
    (r n : ℕ) (d : P.G₀.Desc) (qMax : ℕ) (adversary : Forger) (b : Bool) : Game :=
  let q := P.G₀.order d
  (PMF.uniformOfFintype (ZMod q)).bind fun x =>
    (PMF.uniformOfFintype (Fin (dyadicSize qMax))).bind fun jStar =>
      (PMF.uniformOfFintype (ZMod q × ZMod q × ZMod q × ZMod q ×
        (Fin r → ZMod q) × (Fin r → ZMod q) × (Fin qMax → ZMod q))).bind
        fun (bg, gg, b₀, g₀Exp, bs, gs, es) =>
          let env := bbsRedEnvOfVecs P r n d qMax x b jStar.val bg gg b₀ g₀Exp bs gs es
          ((ProbOracleComp.runWith
              (fun req st => ProbComp.eval (bbsRedHandler P r env req st))
              (adversary n env.pre.pkWord) []).map Prod.fst).map
            (fun forged => qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env forged))

private def bbsRedFalseFiberEquiv (q r : ℕ) [Fact q.Prime] (fVal x : ZMod q) (hf : fVal ≠ 0) :
    (ZMod q × ZMod q × ZMod q × ZMod q × (Fin r → ZMod q) × (Fin r → ZMod q)) ≃
      (ZMod q × ZMod q × ZMod q × ZMod q × (Fin r → ZMod q) × (Fin r → ZMod q)) where
  toFun p :=
    let φ (b : ZMod q) := (bbsRedMaskBijection fVal b x hf).symm
    (p.1, φ p.1 p.2.1, p.2.2.1, φ p.2.2.1 p.2.2.2.1, p.2.2.2.2.1,
      fun i => φ (p.2.2.2.2.1 i) (p.2.2.2.2.2 i))
  invFun p :=
    let ψ (b : ZMod q) := bbsRedMaskBijection fVal b x hf
    (p.1, ψ p.1 p.2.1, p.2.2.1, ψ p.2.2.1 p.2.2.2.1, p.2.2.2.2.1,
      fun i => ψ (p.2.2.2.2.1 i) (p.2.2.2.2.2 i))
  left_inv p := by
    rcases p with ⟨bg, w₀, b₀, w₁, bs, wi⟩
    refine Prod.ext rfl (Prod.ext (Equiv.apply_symm_apply _ _)
      (Prod.ext rfl (Prod.ext (Equiv.apply_symm_apply _ _)
        (Prod.ext rfl (funext fun i => Equiv.apply_symm_apply _ _)))))
  right_inv p := by
    rcases p with ⟨bg, gg, b₀, g₀, bs, gs⟩
    refine Prod.ext rfl (Prod.ext (Equiv.symm_apply_apply _ _)
      (Prod.ext rfl (Prod.ext (Equiv.symm_apply_apply _ _)
        (Prod.ext rfl (funext fun i => Equiv.symm_apply_apply _ _)))))

private noncomputable def bbsRedKeyParams (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) {r : ℕ} (w₀ w₁ : ZMod (P.G₀.order d))
    (wi : Fin r → ZMod (P.G₀.order d)) :
    Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r :=
  toBBSParams P.toPairingGroupFamily d r (w₀ • P.G₀.generator d)
    (w₁ • P.G₀.generator d) (fun i => wi i • P.G₀.generator d)

private noncomputable def bbsRedKeyPK (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) {r : ℕ} (w₀ w₁ x : ZMod (P.G₀.order d))
    (wi : Fin r → ZMod (P.G₀.order d)) : List Bool :=
  let params := bbsRedKeyParams P d w₀ w₁ wi
  encPKPayload ((P.G₀.encode d params.g₀, P.G₀.encode d params.h₀,
    List.ofFn fun i => P.G₀.encode d (params.h i)),
    P.G₁.encode d (x • P.G₁.generator d))

private theorem bbsRed_false_type1_pt_le (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : ∀ (w₀ w₁ x : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d)),
      (adversary n (bbsRedKeyPK P d w₀ w₁ x wi)).IsQueryBounded qMax)
    (jStar : ℕ) (x b₀ w₀ w₁ : ZMod (P.G₀.order d))
    (bs wi : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d))
    (hGood : ∀ j : Fin qMax, x + es j ≠ 0)
    (msgWord sigWord : List Bool) (queried : List (ZMod (P.G₀.order d) × List Bool))
    (hsupp : (ProbOracleComp.runWith (bbsTapeWordOracle P n d r (bbsRedKeyParams P d w₀ w₁ wi)
        x es) (adversary n (bbsRedKeyPK P d w₀ w₁ x wi)) [])
        ((msgWord, sigWord), queried) ≠ 0) :
    let q := P.G₀.order d
    let params := bbsRedKeyParams P d w₀ w₁ wi
    let pkWord := bbsRedKeyPK P d w₀ w₁ x wi
    let fVal : ZMod q := Finset.univ.prod fun j : Fin qMax => x + es j
    let hf : fVal ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hGood j
    let φ (b : ZMod q) := (bbsRedMaskBijection fVal b x hf).symm
    let p := ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es)
      (adversary n pkWord) []
    (if true = (isMsgVector q r msgWord && !((queried.map Prod.snd).contains msgWord) &&
        bbsVectorVerify P d r pkWord msgWord sigWord &&
        (bbsIsType1E q x sigWord (queried.map Prod.fst) == true)) then
        p ((msgWord, sigWord), queried) else 0) ≤
      (∑ bg : ZMod q, (q : ℝ≥0∞)⁻¹ *
        if true = qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r
            (bbsRedEnvOfVecs P r n d qMax x false jStar bg (φ bg w₀) b₀ (φ b₀ w₁) bs
              (fun i => φ (bs i) (wi i)) es) (msgWord, sigWord)) then
          p ((msgWord, sigWord), queried) else 0) +
      (if true = (sigPayloadDecoder.decode sigWord).elim false (fun (_, eNat, _) =>
          decide (∃ k₀ : Fin qMax, queried.length ≤ k₀.val ∧ (eNat : ZMod q) = es k₀)) then
          p ((msgWord, sigWord), queried) else 0) +
      (q : ℝ≥0∞)⁻¹ * p ((msgWord, sigWord), queried) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q params pkWord fVal hf φ p
  have hsumInv : (∑ _bg : ZMod q, (q : ℝ≥0∞)⁻¹) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hprime.elim.ne_zero)
      (ENNReal.natCast_ne_top q)
  by_cases hT1 : (isMsgVector q r msgWord && !((queried.map Prod.snd).contains msgWord) &&
      bbsVectorVerify P d r pkWord msgWord sigWord &&
      (bbsIsType1E q x sigWord (queried.map Prod.fst) == true)) = true
  · by_cases hused : ((sigPayloadDecoder.decode sigWord).elim false fun (_, eNat, _) =>
        decide (∃ k₀ : Fin qMax, queried.length ≤ k₀.val ∧ (eNat : ZMod q) = es k₀)) = true
    · rw [ite_eq_left_iff.mpr (fun h => absurd hT1.symm h),
        ite_eq_left_iff.mpr (fun h => absurd hused.symm h)]
      exact le_add_self.trans le_self_add
    · have hinv := runWith_bbsTapeWord_tapeInv P n d r params x es
        (hQ w₀ w₁ x wi) [] (by simp) rfl
        ((PMF.mem_support_iff p ((msgWord, sigWord), queried)).mpr hsupp)
      obtain ⟨bg₀, hbg₀⟩ := bbsRedEnv_false_badBg_exists P r n d x jStar b₀ w₀ w₁ bs wi es
        hGood hinv.2 hT1 hused
      have hbgSum : ∀ bg : ZMod q, (q : ℝ≥0∞)⁻¹ * p ((msgWord, sigWord), queried) ≤
          (q : ℝ≥0∞)⁻¹ * (if true = qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r
              (bbsRedEnvOfVecs P r n d qMax x false jStar bg (φ bg w₀) b₀ (φ b₀ w₁) bs
                (fun i => φ (bs i) (wi i)) es) (msgWord, sigWord)) then
              p ((msgWord, sigWord), queried) else 0) +
            (if bg = bg₀ then (q : ℝ≥0∞)⁻¹ * p ((msgWord, sigWord), queried) else 0) :=
          fun bg => by
        rcases hbg₀ bg with hwin | rfl
        · rw [ite_eq_left_iff.mpr (fun h => absurd hwin.symm h)]; exact le_self_add
        · simp only [↓reduceIte]; exact le_add_self
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun bg _ => hbgSum bg
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ bg₀] at hsum
      simp only [Finset.mem_univ, ↓reduceIte] at hsum
      rw [← Finset.sum_mul, hsumInv, one_mul] at hsum
      rw [ite_eq_left_iff.mpr (fun h => absurd hT1.symm h),
        ite_eq_right_iff.mpr (fun h => absurd h.symm hused), add_zero]
      exact hsum
  · rw [ite_eq_right_iff.mpr (fun h => absurd h.symm hT1)]
    exact bot_le

private theorem bbsRed_false_type1_fiber_le (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : ∀ (w₀ w₁ x : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d)),
      (adversary n (bbsRedKeyPK P d w₀ w₁ x wi)).IsQueryBounded qMax)
    (jStar : ℕ) (x b₀ w₀ w₁ : ZMod (P.G₀.order d))
    (bs wi : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d))
    (hGood : ∀ j : Fin qMax, x + es j ≠ 0) :
    let q := P.G₀.order d
    let params := bbsRedKeyParams P d w₀ w₁ wi
    let pkWord := bbsRedKeyPK P d w₀ w₁ x wi
    let fVal : ZMod q := Finset.univ.prod fun j : Fin qMax => x + es j
    let hf : fVal ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hGood j
    let φ (b : ZMod q) := (bbsRedMaskBijection fVal b x hf).symm
    let p := ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es)
      (adversary n pkWord) []
    (p.map fun ((msgWord, sigWord), queried) =>
        isMsgVector q r msgWord && !((queried.map Prod.snd).contains msgWord) &&
          bbsVectorVerify P d r pkWord msgWord sigWord &&
          (bbsIsType1E q x sigWord (queried.map Prod.fst) == true)) true ≤
      (∑ bg : ZMod q, (q : ℝ≥0∞)⁻¹ *
        (p.map fun ((msgWord, sigWord), _) =>
          qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r
            (bbsRedEnvOfVecs P r n d qMax x false jStar bg (φ bg w₀) b₀ (φ b₀ w₁) bs
              (fun i => φ (bs i) (wi i)) es) (msgWord, sigWord))) true) +
      (p.map fun ((_, sigWord), queried) =>
        (sigPayloadDecoder.decode sigWord).elim false fun (_, eNat, _) =>
          decide (∃ k₀ : Fin qMax, queried.length ≤ k₀.val ∧ (eNat : ZMod q) = es k₀)) true +
      (q : ℝ≥0∞)⁻¹ := by
  intro q params pkWord fVal hf φ p
  have hsumSwap : ∀ F : ZMod q → ((List Bool × List Bool) × List (ZMod q × List Bool)) → ℝ≥0∞,
      (∑' a, ∑ bg : ZMod q, (q : ℝ≥0∞)⁻¹ * F bg a) =
      ∑ bg : ZMod q, (q : ℝ≥0∞)⁻¹ * ∑' a, F bg a := fun F => by
    have h1 : ∀ a, (∑ bg : ZMod q, (q : ℝ≥0∞)⁻¹ * F bg a) =
        ∑' bg : ZMod q, (q : ℝ≥0∞)⁻¹ * F bg a := fun _ => (tsum_fintype _).symm
    rw [tsum_congr h1, tsum_comm, tsum_fintype]
    exact Finset.sum_congr rfl fun bg _ => ENNReal.tsum_mul_left
  simp only [PMF.map_apply]
  have hptSum : ∀ a : (List Bool × List Bool) × List (ZMod q × List Bool),
      (if true = (isMsgVector q r a.1.1 && !((a.2.map Prod.snd).contains a.1.1) &&
          bbsVectorVerify P d r pkWord a.1.1 a.1.2 &&
          (bbsIsType1E q x a.1.2 (a.2.map Prod.fst) == true)) then p a else 0) ≤
      (∑ bg : ZMod q, (q : ℝ≥0∞)⁻¹ *
          if true = qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r
              (bbsRedEnvOfVecs P r n d qMax x false jStar bg (φ bg w₀) b₀ (φ b₀ w₁) bs
                (fun i => φ (bs i) (wi i)) es) a.1) then p a else 0) +
        (if true = (sigPayloadDecoder.decode a.1.2).elim false (fun (_, eNat, _) =>
            decide (∃ k₀ : Fin qMax, a.2.length ≤ k₀.val ∧ (eNat : ZMod q) = es k₀)) then
          p a else 0) +
        (q : ℝ≥0∞)⁻¹ * p a := by
    rintro ⟨⟨mW, sW⟩, st⟩
    dsimp only
    by_cases hp0 : p ((mW, sW), st) = 0
    · simp [hp0]
    · exact bbsRed_false_type1_pt_le P d r n qMax adversary hQ jStar x b₀ w₀ w₁ bs wi es
        hGood mW sW st hp0
  have hdec : ∀ (b : Bool) (inst : Decidable (true = b)) (v : ℝ≥0∞),
      @ite ℝ≥0∞ (true = b) inst v 0 =
        @ite ℝ≥0∞ (true = b) (instDecidableEqBool true b) v 0 :=
    fun _ _ _ => congrArg (fun d => @ite ℝ≥0∞ _ d _ 0) (Subsingleton.elim _ _)
  simp_rw [hdec]
  refine (tsum_le_tsum hptSum).trans_eq ?_
  rw [tsum_add, tsum_add, hsumSwap, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

private def bbsRedTupleEsSwapEquiv (q r qMax : ℕ) :
    (Fin qMax → ZMod q) ×
      (ZMod q × ZMod q × ZMod q × ZMod q × (Fin r → ZMod q) × (Fin r → ZMod q)) ≃
      (ZMod q × ZMod q × ZMod q × ZMod q × (Fin r → ZMod q) × (Fin r → ZMod q) ×
        (Fin qMax → ZMod q)) where
  toFun p := (p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2, p.1)
  invFun p := (p.2.2.2.2.2.2, (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem bbsRed_false_branch_fiber_eq (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : ∀ (w₀ w₁ x : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d)),
      (adversary n (bbsRedKeyPK P d w₀ w₁ x wi)).IsQueryBounded qMax)
    (x : ZMod (P.G₀.order d)) (jStar : Fin (dyadicSize qMax))
    (es : Fin qMax → ZMod (P.G₀.order d))
    (hGood : ∀ j : Fin qMax, x + es j ≠ 0) :
    let q := P.G₀.order d
    let fVal : ZMod q := Finset.univ.prod fun j : Fin qMax => x + es j
    let hf : fVal ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hGood j
    let φ (b : ZMod q) := (bbsRedMaskBijection fVal b x hf).symm
    ((PMF.uniformOfFintype (ZMod q × ZMod q × ZMod q × ZMod q ×
        (Fin r → ZMod q) × (Fin r → ZMod q))).bind fun (bg, gg, b₀, g₀Exp, bs, gs) =>
      let env := bbsRedEnvOfVecs P r n d qMax x false jStar.val bg gg b₀ g₀Exp bs gs es
      ((ProbOracleComp.runWith
          (fun req st => ProbComp.eval (bbsRedHandler P r env req st))
          (adversary n env.pre.pkWord) []).map Prod.fst).map
        fun forged => qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env forged)) =
    (PMF.uniformOfFintype (ZMod q × ZMod q × ZMod q × ZMod q ×
        (Fin r → ZMod q) × (Fin r → ZMod q))).bind fun (bg, w₀, b₀, w₁, bs, wi) =>
      let params := bbsRedKeyParams P d w₀ w₁ wi
      let pkWord := bbsRedKeyPK P d w₀ w₁ x wi
      let env := bbsRedEnvOfVecs P r n d qMax x false jStar.val bg (φ bg w₀) b₀
        (φ b₀ w₁) bs (fun i => φ (bs i) (wi i)) es
      (ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es)
          (adversary n pkWord) []).map fun ((mW, sW), _) =>
        qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env (mW, sW)) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q fVal hf φ
  conv_lhs => rw [← PMF.uniformOfFintype_map_equiv (bbsRedFalseFiberEquiv q r fVal x hf),
    PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun ⟨bg, w₀, b₀, w₁, bs, wi⟩ => ?_)
  obtain ⟨_, _, hpk⟩ := bbsRedEnv_false_params P r n d x jStar.val bg b₀ w₀ w₁ bs wi es hGood
  have hrw := bbsRedEnv_false_runWith P r n d x jStar.val bg b₀ w₀ w₁ bs wi es hGood
    (hQ w₀ w₁ x wi) [] (by simp)
  simp only [Function.comp_def, bbsRedFalseFiberEquiv, Equiv.coe_fn_mk, bbsRedKeyParams,
    bbsRedKeyPK, bbsStateProj, List.map_nil] at hpk hrw ⊢
  rw [hpk, PMF.map_comp, ← hrw, PMF.map_comp]
  rfl

private theorem bbsRed_false_branch_good_ge (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : ∀ (w₀ w₁ x : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d)),
      (adversary n (bbsRedKeyPK P d w₀ w₁ x wi)).IsQueryBounded qMax) :
    let q := P.G₀.order d
    (((PMF.uniformOfFintype (ZMod q)).bind fun x =>
      (PMF.uniformOfFintype (Fin (dyadicSize qMax))).bind fun jStar =>
        (PMF.uniformOfFintype (Fin qMax → ZMod q)).bind fun es =>
          if hGood : ∀ j : Fin qMax, x + es j ≠ 0 then
            let fVal : ZMod q := Finset.univ.prod fun j : Fin qMax => x + es j
            let hf : fVal ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hGood j
            let φ (b : ZMod q) := (bbsRedMaskBijection fVal b x hf).symm
            (PMF.uniformOfFintype (ZMod q × ZMod q × ZMod q × ZMod q ×
                (Fin r → ZMod q) × (Fin r → ZMod q))).bind fun (bg, w₀, b₀, w₁, bs, wi) =>
              let params := bbsRedKeyParams P d w₀ w₁ wi
              let pkWord := bbsRedKeyPK P d w₀ w₁ x wi
              let env := bbsRedEnvOfVecs P r n d qMax x false jStar.val bg (φ bg w₀) b₀
                (φ b₀ w₁) bs (fun i => φ (bs i) (wi i)) es
              (ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es)
                  (adversary n pkWord) []).map fun ((mW, sW), _) =>
                qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env (mW, sW))
          else PMF.pure false) true) ≤
      (bbsQsdhIdealVecBranch P r n d qMax adversary false) true := by
  intro q
  have hrew : (bbsQsdhIdealVecBranch P r n d qMax adversary false) =
      (PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype (Fin (dyadicSize qMax))).bind fun jStar =>
          (PMF.uniformOfFintype (Fin qMax → ZMod q)).bind fun es =>
            (PMF.uniformOfFintype (ZMod q × ZMod q × ZMod q × ZMod q ×
                (Fin r → ZMod q) × (Fin r → ZMod q))).bind fun (bg, gg, b₀, g₀Exp, bs, gs) =>
              let env := bbsRedEnvOfVecs P r n d qMax x false jStar.val bg gg b₀ g₀Exp bs gs es
              ((ProbOracleComp.runWith (fun req st => ProbComp.eval (bbsRedHandler P r env req st))
                  (adversary n env.pre.pkWord) []).map Prod.fst).map
                fun forged => qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env forged) := by
    refine congrArg (PMF.bind _) (funext fun x => congrArg (PMF.bind _) (funext fun jStar => ?_))
    rw [← PMF.uniformOfFintype_map_equiv (bbsRedTupleEsSwapEquiv q r qMax),
      ← PMF.uniformOfFintype_prod, PMF.bind_map, PMF.bind_bind]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, bbsRedTupleEsSwapEquiv]
    rfl
  rw [hrew]
  have hmono : ∀ {α : Type} (p : PMF α) {f g : α → PMF Bool},
      (∀ a, (f a) true ≤ (g a) true) → (p.bind f) true ≤ (p.bind g) true := by
    intro α p f g h
    simp only [PMF.bind_apply]
    exact tsum_le_tsum fun a => mul_le_mul_of_nonneg_left (h a) zero_le
  refine hmono _ fun x => hmono _ fun jStar => hmono _ fun es => ?_
  by_cases hGood : ∀ j : Fin qMax, x + es j ≠ 0
  · rw [dite_eq_left_of_eq_true (eq_true hGood),
      bbsRed_false_branch_fiber_eq P d r n qMax adversary hQ x jStar es hGood]
  · rw [dite_eq_right_of_eq_false (eq_false hGood)]
    simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte]
    exact bot_le

private theorem uniform_drop_bind {α β : Type} [Fintype α] [Nonempty α] (f : PMF β) :
    (PMF.uniformOfFintype α).bind (fun _ => f) = f := by
  ext b
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _), one_mul]

private def bbsRedSplit6Equiv (q r : ℕ) :
    ((ZMod q × ZMod q × (Fin r → ZMod q)) × (ZMod q × (Fin r → ZMod q)) × ZMod q) ≃
      (ZMod q × ZMod q × ZMod q × ZMod q × (Fin r → ZMod q) × (Fin r → ZMod q)) where
  toFun p := (p.2.2, p.1.1, p.2.1.1, p.1.2.1, p.2.1.2, p.1.2.2)
  invFun p := ((p.2.1, p.2.2.2.1, p.2.2.2.2.2), (p.2.2.1, p.2.2.2.2.1), p.1)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem bbsKeyTupleEquiv_apply {q r : ℕ} (w₀ w₁ x : ZMod q) (wi : Fin r → ZMod q) :
    bbsKeyTupleEquiv q r (w₀, w₁, x, wi) 0 = w₀ ∧
      bbsKeyTupleEquiv q r (w₀, w₁, x, wi) 1 = w₁ ∧
      bbsKeyTupleEquiv q r (w₀, w₁, x, wi) 2 = x ∧
      (∀ (i : Fin r) (hi : i.val + 3 < r + 3),
        bbsKeyTupleEquiv q r (w₀, w₁, x, wi) ⟨i.val + 3, hi⟩ = wi i) := by
  refine ⟨?_, ?_, ?_, fun i hi => ?_⟩
  · simp [bbsKeyTupleEquiv]
  · dsimp only [bbsKeyTupleEquiv, Equiv.coe_fn_mk]
    rw [dite_eq_right_of_eq_false
        (eq_false (by dsimp [Fin.val_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega)),
      dite_eq_left_of_eq_true
        (eq_true (by dsimp [Fin.val_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]))]
  · dsimp only [bbsKeyTupleEquiv, Equiv.coe_fn_mk]
    rw [dite_eq_right_of_eq_false
        (eq_false (by dsimp [Fin.val_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega)),
      dite_eq_right_of_eq_false
        (eq_false (by dsimp [Fin.val_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega)),
      dite_eq_left_of_eq_true
        (eq_true (by dsimp [Fin.val_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]))]
  · dsimp only [bbsKeyTupleEquiv, Equiv.coe_fn_mk]
    rw [dite_eq_right_of_eq_false (eq_false (by omega)),
      dite_eq_right_of_eq_false (eq_false (by omega)),
      dite_eq_right_of_eq_false (eq_false (by omega))]
    exact congrArg wi (Fin.ext (by dsimp; omega))

private theorem bbsRed_false_evalType_eq (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : ∀ (w₀ w₁ x : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d)),
      (adversary n (bbsRedKeyPK P d w₀ w₁ x wi)).IsQueryBounded qMax) :
    let q := P.G₀.order d
    (bbsUniformWordGameType P d r adversary n true) true =
      ((PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype (Fin (dyadicSize qMax))).bind fun _jStar =>
          (PMF.uniformOfFintype (Fin qMax → ZMod q)).bind fun es =>
            (PMF.uniformOfFintype (ZMod q × ZMod q × (Fin r → ZMod q))).bind fun (w₀, w₁, wi) =>
              (PMF.uniformOfFintype (ZMod q × (Fin r → ZMod q))).bind fun (_b₀, _bs) =>
                let params := bbsRedKeyParams P d w₀ w₁ wi
                let pkWord := bbsRedKeyPK P d w₀ w₁ x wi
                (ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es)
                    (adversary n pkWord) []).map fun ((msgWord, sigWord), queried) =>
                  isMsgVector q r msgWord && !((queried.map Prod.snd).contains msgWord) &&
                    bbsVectorVerify P d r pkWord msgWord sigWord &&
                    (bbsIsType1E q x sigWord (queried.map Prod.fst) == true)) true := by
  intro q
  let eKey : (ZMod q × (ZMod q × ZMod q × (Fin r → ZMod q))) ≃ (Fin (r + 3) → ZMod q) :=
    Equiv.trans (Equiv.mk (fun p => (p.2.1, p.2.2.1, p.1, p.2.2.2))
      (fun p => (p.2.2.1, p.1, p.2.1, p.2.2.2)) (fun _ => rfl) (fun _ => rfl))
      (bbsKeyTupleEquiv q r)
  have hlhs : (bbsUniformWordGameType P d r adversary n true) =
      (PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype (Fin qMax → ZMod q)).bind fun es =>
          (PMF.uniformOfFintype (ZMod q × ZMod q × (Fin r → ZMod q))).bind fun (w₀, w₁, wi) =>
            let params := bbsRedKeyParams P d w₀ w₁ wi
            let pkWord := bbsRedKeyPK P d w₀ w₁ x wi
            (ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es)
                (adversary n pkWord) []).map fun ((msgWord, sigWord), queried) =>
              isMsgVector q r msgWord && !((queried.map Prod.snd).contains msgWord) &&
                bbsVectorVerify P d r pkWord msgWord sigWord &&
                (bbsIsType1E q x sigWord (queried.map Prod.fst) == true) := by
    dsimp only [bbsUniformWordGameType]
    rw [← PMF.uniformOfFintype_map_equiv eKey, ← PMF.uniformOfFintype_prod, PMF.bind_map,
      PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun x => ?_)
    rw [PMF.bind_map]
    dsimp only [Function.comp_def, eKey]
    simp only [Equiv.trans_apply, Equiv.coe_fn_mk]
    refine (congrArg (PMF.bind _) (funext fun ⟨w₀, w₁, wi⟩ => ?_)).trans (PMF.bind_comm _ _ _)
    have hk := bbsKeyTupleEquiv_apply w₀ w₁ x wi
    simp only [hk]
    rw [← runWith_bbsTapeWord_eq_uniform P n d r _ x _
      (by simpa [bbsRedKeyParams, bbsRedKeyPK, toBBSParams] using hQ w₀ w₁ x wi), PMF.map_bind]
    rfl
  rw [hlhs]
  symm
  refine congrArg (fun g => g true) (congrArg (PMF.bind _) (funext fun x => ?_))
  rw [uniform_drop_bind]
  refine congrArg (PMF.bind _) (funext fun es => congrArg (PMF.bind _) (funext fun _ => ?_))
  exact uniform_drop_bind _

private theorem uniform_sum_mul_const {α : Type} [Fintype α] [Nonempty α] (c : ℝ≥0∞) :
    (∑ _ : α, (↑(Fintype.card α) : ℝ≥0∞)⁻¹ * c) = c := by
  rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), one_mul]

private theorem uniform_sum_mul_le {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ≥0∞)
    (c : ℝ≥0∞) (hf : ∀ a, f a ≤ c) :
    (∑ a : α, (↑(Fintype.card α) : ℝ≥0∞)⁻¹ * f a) ≤ c := by
  calc (∑ a : α, (↑(Fintype.card α) : ℝ≥0∞)⁻¹ * f a)
      ≤ ∑ _a : α, (↑(Fintype.card α) : ℝ≥0∞)⁻¹ * c :=
        Finset.sum_le_sum fun a _ => by gcongr; exact hf a
    _ = c := uniform_sum_mul_const c

private theorem bbsRed_false_unused_avg_le (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger) :
    let q := P.G₀.order d
    ((PMF.uniformOfFintype (ZMod q)).bind fun x =>
      (PMF.uniformOfFintype (Fin (dyadicSize qMax))).bind fun _jStar =>
        (PMF.uniformOfFintype (Fin qMax → ZMod q)).bind fun es =>
          (PMF.uniformOfFintype (ZMod q × ZMod q × (Fin r → ZMod q))).bind fun (w₀, w₁, wi) =>
            (PMF.uniformOfFintype (ZMod q × (Fin r → ZMod q))).bind fun (_b₀, _bs) =>
              let params := bbsRedKeyParams P d w₀ w₁ wi
              let pkWord := bbsRedKeyPK P d w₀ w₁ x wi
              (ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es)
                  (adversary n pkWord) []).map fun ((_, sigWord), queried) =>
                (sigPayloadDecoder.decode sigWord).elim false fun (_, eNat, _) =>
                  decide (∃ k₀ : Fin qMax, queried.length ≤ k₀.val ∧ (eNat : ZMod q) = es k₀))
      true ≤ (qMax : ℝ≥0∞) * (P.G₀.order d : ℝ≥0∞)⁻¹ := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q
  have hdrop : ∀ x,
      ((PMF.uniformOfFintype (Fin (dyadicSize qMax))).bind fun _jStar =>
        (PMF.uniformOfFintype (Fin qMax → ZMod q)).bind fun es =>
          (PMF.uniformOfFintype (ZMod q × ZMod q × (Fin r → ZMod q))).bind fun (w₀, w₁, wi) =>
            (PMF.uniformOfFintype (ZMod q × (Fin r → ZMod q))).bind fun (_b₀, _bs) =>
              let params := bbsRedKeyParams P d w₀ w₁ wi
              let pkWord := bbsRedKeyPK P d w₀ w₁ x wi
              (ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es)
                  (adversary n pkWord) []).map fun ((_, sigWord), queried) =>
                (sigPayloadDecoder.decode sigWord).elim false fun (_, eNat, _) =>
                  decide (∃ k₀ : Fin qMax, queried.length ≤ k₀.val ∧ (eNat : ZMod q) = es k₀)) =
      (PMF.uniformOfFintype (ZMod q × ZMod q × (Fin r → ZMod q))).bind fun (w₀, w₁, wi) =>
        (PMF.uniformOfFintype (Fin qMax → ZMod q)).bind fun es =>
          let params := bbsRedKeyParams P d w₀ w₁ wi
          let pkWord := bbsRedKeyPK P d w₀ w₁ x wi
          (ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es)
              (adversary n pkWord) []).map fun ((_, sigWord), queried) =>
            (sigPayloadDecoder.decode sigWord).elim false fun (_, eNat, _) =>
              decide (∃ k₀ : Fin qMax, queried.length ≤ k₀.val ∧ (eNat : ZMod q) = es k₀) := by
    intro x
    rw [uniform_drop_bind]
    simp_rw [uniform_drop_bind]
    exact PMF.bind_comm _ _ _
  simp_rw [hdrop, PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype]
  exact uniform_sum_mul_le _ _ fun x => uniform_sum_mul_le _ _ fun (w₀, w₁, wi) => by
    simpa only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype] using
      succProbability_type1_unused_le P n d r qMax _ x (adversary n _)

private theorem bbsRed_false_badGood_avg_le (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (qMax : ℕ) :
    let q := P.G₀.order d
    ∑ x : ZMod q, (↑(Fintype.card (ZMod q)) : ℝ≥0∞)⁻¹ *
      ∑ _jStar : Fin (dyadicSize qMax), (↑(Fintype.card (Fin (dyadicSize qMax))) : ℝ≥0∞)⁻¹ *
        ∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
          (if ∀ j : Fin qMax, x + es j ≠ 0 then 0 else (1 : ℝ≥0∞)) ≤
      (qMax : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q
  have hpt : ∀ x : ZMod q,
      ∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
        (if ∀ j : Fin qMax, x + es j ≠ 0 then 0 else (1 : ℝ≥0∞)) ≤
        (qMax : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ := fun x => by
    refine le_trans ?_ (succProbability_type1_badGood_le qMax x)
    simp only [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
    refine Finset.sum_le_sum fun es _ => ?_
    by_cases h : ∀ j : Fin qMax, x + es j ≠ 0
    · simp [h]
    · have h' : ∃ j : Fin qMax, x + es j = 0 := by_contra fun hn => h fun j hj => hn ⟨j, hj⟩
      simp [h, h']
  exact uniform_sum_mul_le _ _ fun x => uniform_sum_mul_le _ _ fun _ => hpt x

private theorem bbsRed_false_avg_inner_le (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : ∀ (w₀ w₁ x : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d)),
      (adversary n (bbsRedKeyPK P d w₀ w₁ x wi)).IsQueryBounded qMax)
    (x : ZMod (P.G₀.order d)) (jStar : Fin (dyadicSize qMax))
    (es : Fin qMax → ZMod (P.G₀.order d)) :
    let q := P.G₀.order d
    let T₃ := ZMod q × ZMod q × (Fin r → ZMod q)
    let T₂ := ZMod q × (Fin r → ZMod q)
    (∑ w : T₃, (↑(Fintype.card T₃) : ℝ≥0∞)⁻¹ *
      ∑ _b : T₂, (↑(Fintype.card T₂) : ℝ≥0∞)⁻¹ *
        ((ProbOracleComp.runWith (bbsTapeWordOracle P n d r
            (bbsRedKeyParams P d w.1 w.2.1 w.2.2) x es)
            (adversary n (bbsRedKeyPK P d w.1 w.2.1 x w.2.2)) []).map
          fun ((mW, sW), st) =>
            isMsgVector q r mW && !((st.map Prod.snd).contains mW) &&
              bbsVectorVerify P d r (bbsRedKeyPK P d w.1 w.2.1 x w.2.2) mW sW &&
              (bbsIsType1E q x sW (st.map Prod.fst) == true)) true) ≤
      (∑ w : T₃, (↑(Fintype.card T₃) : ℝ≥0∞)⁻¹ *
        ∑ b : T₂, (↑(Fintype.card T₂) : ℝ≥0∞)⁻¹ *
          if hGood : ∀ j : Fin qMax, x + es j ≠ 0 then
            let fVal : ZMod q := Finset.univ.prod fun j : Fin qMax => x + es j
            let φ (z : ZMod q) := (bbsRedMaskBijection fVal z x
              (Finset.prod_ne_zero_iff.mpr fun j _ => hGood j)).symm
            ∑ bg : ZMod q, (q : ℝ≥0∞)⁻¹ *
              ((ProbOracleComp.runWith (bbsTapeWordOracle P n d r
                  (bbsRedKeyParams P d w.1 w.2.1 w.2.2) x es)
                  (adversary n (bbsRedKeyPK P d w.1 w.2.1 x w.2.2)) []).map
                fun ((mW, sW), _) =>
                  qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r
                    (bbsRedEnvOfVecs P r n d qMax x false jStar.val bg (φ bg w.1) b.1
                      (φ b.1 w.2.1) b.2 (fun i => φ (b.2 i) (w.2.2 i)) es) (mW, sW))) true
          else 0) +
      (∑ w : T₃, (↑(Fintype.card T₃) : ℝ≥0∞)⁻¹ *
        ∑ _b : T₂, (↑(Fintype.card T₂) : ℝ≥0∞)⁻¹ *
          ((ProbOracleComp.runWith (bbsTapeWordOracle P n d r
              (bbsRedKeyParams P d w.1 w.2.1 w.2.2) x es)
              (adversary n (bbsRedKeyPK P d w.1 w.2.1 x w.2.2)) []).map
            fun ((_, sW), st) =>
              (sigPayloadDecoder.decode sW).elim false fun (_, eNat, _) =>
                decide (∃ k₀ : Fin qMax, st.length ≤ k₀.val ∧ (eNat : ZMod q) = es k₀)) true) +
      (q : ℝ≥0∞)⁻¹ + (if ∀ j : Fin qMax, x + es j ≠ 0 then 0 else (1 : ℝ≥0∞)) := by
  intro q T₃ T₂
  have hpt : ∀ (w : T₃) (b : T₂),
      ((ProbOracleComp.runWith (bbsTapeWordOracle P n d r
          (bbsRedKeyParams P d w.1 w.2.1 w.2.2) x es)
          (adversary n (bbsRedKeyPK P d w.1 w.2.1 x w.2.2)) []).map
        fun ((mW, sW), st) =>
          isMsgVector q r mW && !((st.map Prod.snd).contains mW) &&
            bbsVectorVerify P d r (bbsRedKeyPK P d w.1 w.2.1 x w.2.2) mW sW &&
            (bbsIsType1E q x sW (st.map Prod.fst) == true)) true ≤
      (if hGood : ∀ j : Fin qMax, x + es j ≠ 0 then
          let fVal : ZMod q := Finset.univ.prod fun j : Fin qMax => x + es j
          let φ (z : ZMod q) := (bbsRedMaskBijection fVal z x
            (Finset.prod_ne_zero_iff.mpr fun j _ => hGood j)).symm
          ∑ bg : ZMod q, (q : ℝ≥0∞)⁻¹ *
            ((ProbOracleComp.runWith (bbsTapeWordOracle P n d r
                (bbsRedKeyParams P d w.1 w.2.1 w.2.2) x es)
                (adversary n (bbsRedKeyPK P d w.1 w.2.1 x w.2.2)) []).map
              fun ((mW, sW), _) =>
                qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r
                  (bbsRedEnvOfVecs P r n d qMax x false jStar.val bg (φ bg w.1) b.1
                    (φ b.1 w.2.1) b.2 (fun i => φ (b.2 i) (w.2.2 i)) es) (mW, sW))) true
        else 0) +
      ((ProbOracleComp.runWith (bbsTapeWordOracle P n d r
          (bbsRedKeyParams P d w.1 w.2.1 w.2.2) x es)
          (adversary n (bbsRedKeyPK P d w.1 w.2.1 x w.2.2)) []).map
        fun ((_, sW), st) =>
          (sigPayloadDecoder.decode sW).elim false fun (_, eNat, _) =>
            decide (∃ k₀ : Fin qMax, st.length ≤ k₀.val ∧ (eNat : ZMod q) = es k₀)) true +
      (q : ℝ≥0∞)⁻¹ + (if ∀ j : Fin qMax, x + es j ≠ 0 then 0 else (1 : ℝ≥0∞)) := by
    intro w b
    by_cases hGood : ∀ j : Fin qMax, x + es j ≠ 0
    · have hite : (if ∀ j : Fin qMax, x + es j ≠ 0 then (0 : ℝ≥0∞) else 1) = 0 := by simp [hGood]
      rw [dite_eq_left_of_eq_true (eq_true hGood), hite, add_zero]
      exact bbsRed_false_type1_fiber_le P d r n qMax adversary hQ jStar.val x b.1 w.1 w.2.1
        b.2 w.2.2 es hGood
    · have hite : (if ∀ j : Fin qMax, x + es j ≠ 0 then (0 : ℝ≥0∞) else 1) = 1 := by simp [hGood]
      rw [dite_eq_right_of_eq_false (eq_false hGood), hite, zero_add]
      exact (PMF.coe_le_one _ true).trans le_add_self
  refine le_trans (Finset.sum_le_sum (s := Finset.univ) fun (w : T₃) _ =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun (b : T₂) _ =>
      mul_le_mul_of_nonneg_left (hpt w b) zero_le) zero_le) ?_
  simp only [mul_add, Finset.sum_add_distrib]
  have hcTerm : ∀ c : ℝ≥0∞,
      (∑ _w : T₃, (↑(Fintype.card T₃) : ℝ≥0∞)⁻¹ *
        ∑ _b : T₂, (↑(Fintype.card T₂) : ℝ≥0∞)⁻¹ * c) = c := fun c => by
    simp only [uniform_sum_mul_const]
  rw [hcTerm ((q : ℝ≥0∞)⁻¹), hcTerm (if ∀ j : Fin qMax, x + es j ≠ 0 then 0 else (1 : ℝ≥0∞))]

private theorem bbsRed_false_avg_type1_le (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : ∀ (w₀ w₁ x : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d)),
      (adversary n (bbsRedKeyPK P d w₀ w₁ x wi)).IsQueryBounded qMax) :
    let q := P.G₀.order d
    (bbsUniformWordGameType P d r adversary n true) true ≤
      (bbsQsdhIdealVecBranch P r n d qMax adversary false) true +
        ((2 * qMax + 1 : ℕ) : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q
  let T₃ := ZMod q × ZMod q × (Fin r → ZMod q)
  let T₂ := ZMod q × (Fin r → ZMod q)
  have hbrBound : (∑ x : ZMod q, (↑(Fintype.card (ZMod q)) : ℝ≥0∞)⁻¹ *
      ∑ jStar : Fin (dyadicSize qMax), (↑(Fintype.card (Fin (dyadicSize qMax))) : ℝ≥0∞)⁻¹ *
        ∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
          ∑ w : T₃, (↑(Fintype.card T₃) : ℝ≥0∞)⁻¹ *
            ∑ b : T₂, (↑(Fintype.card T₂) : ℝ≥0∞)⁻¹ *
              if hGood : ∀ j : Fin qMax, x + es j ≠ 0 then
                let fVal : ZMod q := Finset.univ.prod fun j : Fin qMax => x + es j
                let φ (z : ZMod q) := (bbsRedMaskBijection fVal z x
                  (Finset.prod_ne_zero_iff.mpr fun j _ => hGood j)).symm
                ∑ bg : ZMod q, (q : ℝ≥0∞)⁻¹ *
                  ((ProbOracleComp.runWith (bbsTapeWordOracle P n d r
                      (bbsRedKeyParams P d w.1 w.2.1 w.2.2) x es)
                      (adversary n (bbsRedKeyPK P d w.1 w.2.1 x w.2.2)) []).map
                    fun ((mW, sW), _) =>
                      qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r
                        (bbsRedEnvOfVecs P r n d qMax x false jStar.val bg (φ bg w.1) b.1
                          (φ b.1 w.2.1) b.2 (fun i => φ (b.2 i) (w.2.2 i)) es) (mW, sW))) true
              else 0) ≤
      (bbsQsdhIdealVecBranch P r n d qMax adversary false) true := by
    refine le_trans ?_ (bbsRed_false_branch_good_ge P d r n qMax adversary hQ)
    simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype]
    gcongr with x _ jStar _ es _
    by_cases hGood : ∀ j : Fin qMax, x + es j ≠ 0
    · simp_rw [dite_eq_left_of_eq_true (eq_true hGood)]
      rw [← PMF.uniformOfFintype_map_equiv (bbsRedSplit6Equiv q r), PMF.bind_map]
      have hsplit : (PMF.uniformOfFintype (T₃ × T₂ × ZMod q)) =
          (PMF.uniformOfFintype T₃).bind fun w =>
            (PMF.uniformOfFintype T₂).bind fun b =>
              (PMF.uniformOfFintype (ZMod q)).map fun bg => (w, b, bg) := by
        ext ⟨w, b, bg⟩
        simp only [PMF.uniformOfFintype_apply, PMF.bind_apply, PMF.map_apply, tsum_fintype]
        have hnz : ∀ {α : Type} [Fintype α] [Nonempty α],
            (↑(Fintype.card α) : ℝ≥0∞) ≠ 0 ∧ (↑(Fintype.card α) : ℝ≥0∞) ≠ ⊤ := fun {_} =>
          ⟨Nat.cast_ne_zero.mpr Fintype.card_ne_zero, ENNReal.natCast_ne_top _⟩
        rw [Finset.sum_eq_single w (fun a _ h => by simp [h.symm])
            (fun h => absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single b (fun a _ h => by simp [h.symm])
            (fun h => absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single bg (fun a _ h => by simp [h.symm])
            (fun h => absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte, Fintype.card_prod, Nat.cast_mul]
        rw [ENNReal.mul_inv (Or.inl hnz.1) (Or.inl hnz.2),
          ENNReal.mul_inv (Or.inl hnz.1) (Or.inl hnz.2)]
      rw [hsplit, PMF.bind_bind]
      simp_rw [PMF.bind_bind, PMF.bind_map]
      simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype, ZMod.card,
        Function.comp_def, bbsRedSplit6Equiv, Equiv.coe_fn_mk]
      exact le_of_eq rfl
    · simp_rw [dite_eq_right_of_eq_false (eq_false hGood)]
      simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, mul_zero, Finset.sum_const_zero,
        le_rfl]
  have hunBound := bbsRed_false_unused_avg_le P d r n qMax adversary
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype] at hunBound
  have hbgBound := bbsRed_false_badGood_avg_le P d qMax
  have hev := bbsRed_false_evalType_eq P d r n qMax adversary hQ
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype] at hev
  have hcoeff : (qMax : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ + (q : ℝ≥0∞)⁻¹ + (qMax : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ =
      ((2 * qMax + 1 : ℕ) : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring
  calc (bbsUniformWordGameType P d r adversary n true) true
      = ∑ x : ZMod q, (↑(Fintype.card (ZMod q)) : ℝ≥0∞)⁻¹ *
          ∑ _jStar : Fin (dyadicSize qMax),
            (↑(Fintype.card (Fin (dyadicSize qMax))) : ℝ≥0∞)⁻¹ *
            ∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
              ∑ w : T₃, (↑(Fintype.card T₃) : ℝ≥0∞)⁻¹ *
                ∑ _b : T₂, (↑(Fintype.card T₂) : ℝ≥0∞)⁻¹ *
                  ((ProbOracleComp.runWith (bbsTapeWordOracle P n d r
                      (bbsRedKeyParams P d w.1 w.2.1 w.2.2) x es)
                      (adversary n (bbsRedKeyPK P d w.1 w.2.1 x w.2.2)) []).map
                    fun ((mW, sW), st) =>
                      isMsgVector q r mW && !((st.map Prod.snd).contains mW) &&
                        bbsVectorVerify P d r (bbsRedKeyPK P d w.1 w.2.1 x w.2.2) mW sW &&
                        (bbsIsType1E q x sW (st.map Prod.fst) == true)) true := hev
    _ ≤ ∑ x : ZMod q, (↑(Fintype.card (ZMod q)) : ℝ≥0∞)⁻¹ *
          ∑ jStar : Fin (dyadicSize qMax),
            (↑(Fintype.card (Fin (dyadicSize qMax))) : ℝ≥0∞)⁻¹ *
            ∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
              (_ + _ + (q : ℝ≥0∞)⁻¹ +
                (if ∀ j : Fin qMax, x + es j ≠ 0 then 0 else (1 : ℝ≥0∞))) := by
        gcongr with x _ jStar _ es _
        exact bbsRed_false_avg_inner_le P d r n qMax adversary hQ x jStar es
    _ = _ + _ + (q : ℝ≥0∞)⁻¹ + _ := by
        simp only [mul_add, Finset.sum_add_distrib]
        have hqTerm :
            (∑ _x : ZMod q, (↑(Fintype.card (ZMod q)) : ℝ≥0∞)⁻¹ *
              ∑ _jStar : Fin (dyadicSize qMax),
                (↑(Fintype.card (Fin (dyadicSize qMax))) : ℝ≥0∞)⁻¹ *
                ∑ _es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
                  (q : ℝ≥0∞)⁻¹) = (q : ℝ≥0∞)⁻¹ := by
          simp only [uniform_sum_mul_const]
        rw [hqTerm]
    _ ≤ (bbsQsdhIdealVecBranch P r n d qMax adversary false) true +
          (qMax : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ + (q : ℝ≥0∞)⁻¹ + (qMax : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ :=
        add_le_add (add_le_add (add_le_add hbrBound hunBound) le_rfl) hbgBound
    _ = (bbsQsdhIdealVecBranch P r n d qMax adversary false) true +
          ((2 * qMax + 1 : ℕ) : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ := by
        simp only [add_assoc] at hcoeff ⊢
        rw [hcoeff]

private theorem succProbability_type1_le_branchFalse (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : ∀ (w₀ w₁ x : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d)),
      (adversary n (bbsRedKeyPK P d w₀ w₁ x wi)).IsQueryBounded qMax) :
    let q := P.G₀.order d
    (Game.succProbability (bbsUniformWordGameType P d r adversary n true) : ℝ) ≤
      (Game.succProbability (bbsQsdhIdealVecBranch P r n d qMax adversary false) : ℝ) +
        ((2 * qMax + 1 : ℕ) : ℝ) / q := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q
  have hne : (bbsQsdhIdealVecBranch P r n d qMax adversary false) true +
      ((2 * qMax + 1 : ℕ) : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨(lt_of_le_of_lt (PMF.coe_le_one _ true) ENNReal.one_lt_top).ne,
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hprime.elim.ne_zero))⟩
  have hleReal := ENNReal.toReal_mono hne (bbsRed_false_avg_type1_le P d r n qMax adversary hQ)
  rw [← Game.coe_succProbability_ennreal, ← Game.coe_succProbability_ennreal,
    ENNReal.toReal_add ENNReal.coe_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hprime.elim.ne_zero))),
    ENNReal.coe_toReal, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast] at hleReal
  simpa [div_eq_mul_inv] using hleReal

/-! ### Reduction-side Type-2 (`b = true`) bound and fixed-parameter security -/

private theorem list_prod_map_omitIdx {q : ℕ} (f : ℕ → ZMod q) :
    ∀ (k : ℕ) (xs : List ℕ), k < xs.length →
      ((omitIdx k xs).map f).prod = ∏ j : Fin xs.length, if j.val = k then 1 else f xs[j.val]
  | _, [], h => by simp at h
  | 0, a :: xs, _ => by
    have hof : (List.ofFn fun j : Fin xs.length => f xs[j.val]) = xs.map f :=
      List.ext_getElem (by simp) fun i hi1 hi2 => by simp
    have hp : (xs.map f).prod = ∏ j : Fin xs.length, f xs[j.val] := by
      rw [← hof, List.prod_ofFn]
    simp only [omitIdx, List.take_zero, List.drop_succ_cons, List.drop_zero, List.nil_append,
      List.length_cons, Fin.prod_univ_succ, Fin.val_zero, ↓reduceIte, one_mul, Fin.val_succ,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, List.getElem_cons_succ]
    exact hp
  | k + 1, a :: xs, h => by
    have ih := list_prod_map_omitIdx f k xs (by simpa using h)
    have hstep : omitIdx (k + 1) (a :: xs) = a :: omitIdx k xs := rfl
    rw [hstep, List.map_cons, List.prod_cons, ih]
    simp only [List.length_cons, Fin.prod_univ_succ, Fin.val_zero, Fin.val_succ, add_left_inj]
    rfl

private theorem list_prod_omitIdx_ofFn_zmod {q Q : ℕ} [NeZero q] (j₀ : Fin Q) (f : ZMod q → ZMod q)
    (es : Fin Q → ZMod q) :
    ((omitIdx j₀.val (List.ofFn fun i : Fin Q => (es i).val)).map
        fun t : ℕ => f (t : ZMod q)).prod =
      ∏ k : Fin Q, if k = j₀ then 1 else f (es k) := by
  have hlt : j₀.val < (List.ofFn fun i : Fin Q => (es i).val).length := by simp [j₀.isLt]
  rw [list_prod_map_omitIdx (fun t : ℕ => f (t : ZMod q)) j₀.val _ hlt]
  refine Fintype.prod_equiv (finCongr (by simp)) _ _ fun i => ?_
  simp only [finCongr_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Fin.ext h1) h2
  · exact absurd (congrArg Fin.val h2) h1
  · rw [List.getElem_ofFn, ZMod.natCast_zmod_val]; rfl

private theorem bbsTapeWord_runWith_gt_update (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ)
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (x : ZMod (P.G₀.order d)) {Q : ℕ} (es : Fin Q → ZMod (P.G₀.order d))
    (k₀ : Fin Q) (v : ZMod (P.G₀.order d)) {α : Type} (prog : WordOracleComp Unit α) :
    ∀ (st : List (ZMod (P.G₀.order d) × List Bool)), k₀.val < st.length →
      ProbOracleComp.runWith
          (bbsTapeWordOracle P n d r params x (Function.update es k₀ v)) prog st =
        ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es) prog st := by
  induction prog using OracleComp.induction with
  | pure a => intro st _; rfl
  | query_bind q cont ih =>
    intro st hlt
    rw [PFunctor.FreeM.bind_eq_bind]
    cases q with
    | inl m =>
      simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm]
      exact congrArg (PMF.bind _) (funext fun w => by
        simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using ih w st hlt)
    | inr extQ =>
      simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm]
      dsimp only [StateT.run, OracleComp.sumHandler_inr, bbsTapeWordOracle]
      cases hm : decodeMsgVector (P.G₀.order d) r extQ.2 with
      | none =>
        simp only [PMF.pure_bind]
        simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using ih [] st hlt
      | some msg =>
        by_cases hlen : st.length < Q
        · have hne : (⟨st.length, hlen⟩ : Fin Q) ≠ k₀ := fun h => by
            rw [← h] at hlt; exact Nat.lt_irrefl _ hlt
          simp only [hlen, ↓reduceDIte, Function.update_of_ne hne, PMF.bind_map]
          refine congrArg (PMF.bind _) (funext fun sRaw => ?_)
          dsimp only [Function.comp_def]
          split_ifs <;>
            simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using
              ih _ _ (by simp; omega)
        · simp only [hlen, ↓reduceDIte, PMF.bind_map]
          refine congrArg (PMF.bind _) (funext fun sRaw => ?_)
          dsimp only [Function.comp_def]
          split_ifs <;>
            simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using
              ih _ _ (by simp; omega)

private theorem runWith_bbsTapeWord_mem_snd (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ)
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (x : ZMod (P.G₀.order d)) {Q : ℕ} (es : Fin Q → ZMod (P.G₀.order d))
    {α : Type} (prog : WordOracleComp Unit α) (w : List Bool) :
    ∀ (st : List (ZMod (P.G₀.order d) × List Bool)) {out : α}
      {st' : List (ZMod (P.G₀.order d) × List Bool)},
      w ∈ st.map Prod.snd →
      (out, st') ∈ (ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es)
        prog st).support →
      w ∈ st'.map Prod.snd := by
  induction prog using OracleComp.induction with
  | pure a =>
    intro st out st' hw hmem
    simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    rwa [hmem.2]
  | query_bind q cont ih =>
    intro st out st' hw hmem
    rw [PFunctor.FreeM.bind_eq_bind] at hmem
    cases q with
    | inl m =>
      simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm,
        PMF.mem_support_bind_iff] at hmem
      rcases hmem with ⟨v, -, hv⟩
      exact ih v st hw
        (by simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using hv)
    | inr extQ =>
      simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm,
        PMF.mem_support_bind_iff] at hmem
      rcases hmem with ⟨⟨a, s₁⟩, ha, hcont⟩
      dsimp only [StateT.run, OracleComp.sumHandler_inr, bbsTapeWordOracle] at ha
      have hw₁ : w ∈ s₁.map Prod.snd := by
        cases hm : decodeMsgVector (P.G₀.order d) r extQ.2 with
        | none =>
          simp only [hm, PMF.mem_support_pure_iff, Prod.mk.injEq] at ha
          rwa [ha.2]
        | some msg =>
          simp only [hm, PMF.mem_support_map_iff] at ha
          rcases ha with ⟨sRaw, -, hs⟩
          split_ifs at hs <;>
            · rw [← (Prod.mk.inj hs).2, List.map_cons]
              exact List.mem_cons_of_mem _ hw
      exact ih a s₁ hw₁
        (by simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using hcont)

private theorem bbsRedEnv_true_params (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax)
    (bg b₀ w₀ w₁ : ZMod (P.G₀.order d))
    (bs wi : Fin r → ZMod (P.G₀.order d)) (es : Fin qMax → ZMod (P.G₀.order d))
    (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0) :
    let q := P.G₀.order d
    let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
    let hf : fVal ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => by
      split_ifs with h
      · exact one_ne_zero
      · exact hGood k h
    let φ (b : ZMod q) := (bbsRedMaskBijection fVal b x hf).symm
    let env := bbsRedEnvOfVecs P r n d qMax x true j₀.val bg (φ bg w₀) b₀ (φ b₀ w₁) bs
      (fun i => φ (bs i) (wi i)) es
    let params := bbsRedKeyParams P d w₀ w₁ wi
    (env.pre.fRoots.map fun (t : ℕ) => x + (t : ZMod q)).prod = fVal ∧
    bbsRedParamsOf P.toPairingGroupFamily d r x fVal env.masks.bg env.masks.gg
        env.masks.b₀ env.masks.g₀Exp
        (fun i => (env.vecs.bs.getD i.val 0 : ZMod q))
        (fun i => (env.vecs.gs.getD i.val 0 : ZMod q)) = params ∧
    env.pre.pkWord = bbsRedKeyPK P d w₀ w₁ x wi := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q fVal hf φ env params
  obtain ⟨hbg, hgg, hb₀, hg₀, hbsL, hgsL, hesL⟩ :=
    bbsRedEnvOfVecs_fields P r n d x true j₀.val bg (φ bg w₀) b₀ (φ b₀ w₁) bs
      (fun i => φ (bs i) (wi i)) es
  have hfR_eq : env.pre.fRoots = omitIdx j₀.val env.vecs.es := by
    dsimp only [env, bbsRedEnvOfVecs, bbsRedPrepareEnv]
    simp [j₀.isLt]
  have hfRoots : (env.pre.fRoots.map fun (t : ℕ) => x + (t : ZMod q)).prod = fVal := by
    rw [hfR_eq, hesL]
    exact list_prod_omitIdx_ofFn_zmod j₀ (fun z => x + z) es
  have hparams : bbsRedParamsOf P.toPairingGroupFamily d r x fVal env.masks.bg env.masks.gg
      env.masks.b₀ env.masks.g₀Exp
      (fun i => (env.vecs.bs.getD i.val 0 : ZMod q))
      (fun i => (env.vecs.gs.getD i.val 0 : ZMod q)) = params := by
    have hbs : ∀ i : Fin r, (env.vecs.bs.getD i.val 0 : ZMod q) = bs i := fun i => by
      rw [hbsL]; simp [List.getD_eq_getElem?_getD]
    have hgs : ∀ i : Fin r, (env.vecs.gs.getD i.val 0 : ZMod q) = φ (bs i) (wi i) := fun i => by
      rw [hgsL]; simp [List.getD_eq_getElem?_getD]
    dsimp only [bbsRedParamsOf, params, bbsRedKeyParams, toBBSParams]
    rw [hbg, hgg, hb₀, hg₀]
    simp only [ZMod.natCast_zmod_val, hbs, hgs, φ]
    simp [bbsRedMaskBijection, ← mul_assoc, mul_inv_cancel₀ hf]
  refine ⟨hfRoots, hparams, ?_⟩
  have hpk := bbsRedPrepareEnv_pkWord P r n d (qMax := qMax) x true j₀.val
    ([bg.val, (φ bg w₀).val, b₀.val, (φ b₀ w₁).val] ++
      (List.ofFn fun i : Fin r => (bs i).val) ++
      (List.ofFn fun i : Fin r => (φ (bs i) (wi i)).val) ++
      (List.ofFn fun i : Fin qMax => (es i).val))
  have henv : bbsRedPrepareEnv P r ⟨n, d, P.G₁.encode d (x • P.G₁.generator d),
      List.ofFn fun i : Fin (qMax + 2) => P.G₀.encode d ((x ^ i.val) • P.G₀.generator d)⟩
      true j₀.val
      ([bg.val, (φ bg w₀).val, b₀.val, (φ b₀ w₁).val] ++
        (List.ofFn fun i : Fin r => (bs i).val) ++
        (List.ofFn fun i : Fin r => (φ (bs i) (wi i)).val) ++
        (List.ofFn fun i : Fin qMax => (es i).val)) = env := rfl
  dsimp only at hpk
  rw [henv] at hpk
  rw [hpk, hfRoots, hparams]
  rfl

private theorem bbsRedEnv_true_step_ne_some (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax)
    (bg b₀ w₀ w₁ : ZMod (P.G₀.order d))
    (bs wi : Fin r → ZMod (P.G₀.order d)) (es : Fin qMax → ZMod (P.G₀.order d))
    (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0)
    (m : Fin r → ZMod (P.G₀.order d)) (sRaw : ℕ)
    (st : List (ℕ × List ℕ)) (hlen : st.length < qMax) (hneJ : st.length ≠ j₀.val) :
    let q := P.G₀.order d
    let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
    let hf : fVal ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => by
      split_ifs with h
      · exact one_ne_zero
      · exact hGood k h
    let φ (b : ZMod q) := (bbsRedMaskBijection fVal b x hf).symm
    let env := bbsRedEnvOfVecs P r n d qMax x true j₀.val bg (φ bg w₀) b₀ (φ b₀ w₁) bs
      (fun i => φ (bs i) (wi i)) es
    let params := bbsRedKeyParams P d w₀ w₁ wi
    let mNats := List.ofFn fun i : Fin r => (m i).val
    let res := bbsRedHandlerPost P r env st.length mNats sRaw st
    let e := es ⟨st.length, hlen⟩
    let s : ZMod q := (sRaw : ZMod q)
    res.1 = encSigPayload (P.G₀.encode d (signVal params x m e s).A, e.val, s.val) ∧
      bbsStateProj q res.2 = (e, encodeMsgVector m) :: bbsStateProj q st := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hq : 0 < P.G₀.order d := hprime.elim.pos
  have : NeZero (P.G₀.order d) := ⟨hq.ne'⟩
  intro q fVal hf φ env params mNats res e s
  obtain ⟨hfRoots, hparams, _⟩ := bbsRedEnv_true_params P r n d x j₀ bg b₀ w₀ w₁ bs wi es hGood
  obtain ⟨hbg, hgg, hb₀, hg₀, hbsL, hgsL, hesL⟩ :=
    bbsRedEnvOfVecs_fields P r n d x true j₀.val bg (φ bg w₀) b₀ (φ b₀ w₁) bs
      (fun i => φ (bs i) (wi i)) es
  have hbtrue : env.pre.b = true := rfl
  have hjEq : env.vecs.jStar = j₀.val := rfl
  have hqM : env.vecs.es.length = qMax := by rw [hesL, List.length_ofFn]
  have hcondF : (env.pre.b && (st.length == env.vecs.jStar) &&
      (env.vecs.jStar < env.vecs.es.length)) = false := by simp [hbtrue, hjEq, hneJ]
  have hcondT : (env.pre.b && (env.vecs.jStar < env.vecs.es.length)) = true := by
    simp [hbtrue, hjEq, hqM, j₀.isLt]
  have hesGet : env.vecs.es.getD st.length 0 = e.val := by
    rw [hesL]; simp [e, List.getD_eq_getElem?_getD, hlen]
  have heNat : modPos q (env.vecs.es.getD st.length 0) = e.val := by
    rw [hesGet, modPos_eq hq, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  have hsNat : modPos q sRaw = s.val := by rw [modPos_eq hq, ZMod.val_natCast]
  have hproj : bbsStateProj q ((e.val, mNats) :: st) =
      (e, encodeMsgVector m) :: bbsStateProj q st := by
    simp only [bbsStateProj, List.map_cons, ZMod.natCast_zmod_val]; rfl
  have hlenOm : (omitTwoIdx env.vecs.jStar st.length env.vecs.es).length ≤ qMax := by
    dsimp only [omitTwoIdx]
    split_ifs <;> exact (omitIdx_length_le _ _).trans
      ((omitIdx_length_le _ _).trans (by rw [hesL, List.length_ofFn]))
  have hpw : env.base.powerWords = List.ofFn fun i : Fin (qMax + 2) =>
      P.G₀.encode d ((x ^ i.val) • P.G₀.generator d) := rfl
  have heNZ : x + e ≠ 0 := hGood ⟨st.length, hlen⟩ (fun h => hneJ (congrArg Fin.val h))
  have hom : ((omitTwoIdx env.vecs.jStar st.length env.vecs.es).map
      fun (t : ℕ) => x + (t : ZMod q)).prod = (x + e)⁻¹ * fVal := by
    have hprod := omitTwoIdx_prod_roots x (jStar := env.vecs.jStar) (j := st.length)
      (xs := env.vecs.es) (by rw [hjEq, hqM]; exact j₀.isLt) (by rw [hqM]; exact hlen) hneJ
    have hfR' : env.pre.fRoots = omitIdx env.vecs.jStar env.vecs.es := by
      dsimp only [env, bbsRedEnvOfVecs, bbsRedPrepareEnv]; simp [j₀.isLt]
    rw [← hfR', hfRoots, hesGet, ZMod.natCast_zmod_val] at hprod
    exact (eq_inv_mul_iff_mul_eq₀ heNZ).mpr hprod
  have hB : ((modPos q (env.masks.bg + s.val * env.masks.b₀ +
      addScaledNat q r 0 mNats env.vecs.bs) : ℕ) : ZMod q) =
      bg + s * b₀ + ∑ i : Fin r, m i * bs i := by
    rw [hbg, hb₀, hbsL, modPos_addScaledNat_ofFn hq bg b₀ s m bs, ZMod.natCast_zmod_val]
  have hC : ((modPos q (env.masks.gg + s.val * env.masks.g₀Exp +
      addScaledNat q r 0 mNats env.vecs.gs) : ℕ) : ZMod q) =
      φ bg w₀ + s * φ b₀ w₁ + ∑ i : Fin r, m i * φ (bs i) (wi i) := by
    rw [hgg, hg₀, hgsL, modPos_addScaledNat_ofFn hq (φ bg w₀) (φ b₀ w₁) s m
      (fun i => φ (bs i) (wi i)), ZMod.natCast_zmod_val]
  have hmc := msgCommit_bbsRedParamsOf P.toPairingGroupFamily d r x fVal bg (φ bg w₀)
    b₀ (φ b₀ w₁) bs (fun i => φ (bs i) (wi i)) s m
  have hpar2 : bbsRedParamsOf P.toPairingGroupFamily d r x fVal bg (φ bg w₀) b₀ (φ b₀ w₁) bs
      (fun i => φ (bs i) (wi i)) = params := by
    dsimp only [bbsRedParamsOf, params, bbsRedKeyParams, toBBSParams]
    simp [φ, bbsRedMaskBijection, ← mul_assoc, mul_inv_cancel₀ hf]
  rw [hpar2] at hmc
  dsimp only [res, bbsRedHandlerPost]
  rw [show env.base.d = d from rfl, hcondF, hcondT, heNat, hsNat]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨congrArg (fun aw => encSigPayload (aw, e.val, s.val)) ?_, hproj⟩
  rw [evalPolyG₀_polyMulLinearMod P d x _ _ (omitTwoIdx env.vecs.jStar st.length env.vecs.es)
    hlenOm env.base.powerWords hpw]
  change P.G₀.encode d ((((omitTwoIdx env.vecs.jStar st.length env.vecs.es).map
    fun (t : ℕ) => x + (t : ZMod q)).prod * ((_ : ZMod q) * x + (_ : ZMod q))) •
    P.G₀.generator d) = _
  rw [hom, hB, hC, mul_assoc, ← smul_smul, ← hmc]; rfl

private theorem bbsRedEnv_true_step_ne (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax)
    (bg b₀ w₀ w₁ : ZMod (P.G₀.order d))
    (bs wi : Fin r → ZMod (P.G₀.order d)) (es : Fin qMax → ZMod (P.G₀.order d))
    (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0) :
    let q := P.G₀.order d
    let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
    let hf : fVal ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => by
      split_ifs with h
      · exact one_ne_zero
      · exact hGood k h
    let φ (b : ZMod q) := (bbsRedMaskBijection fVal b x hf).symm
    let env := bbsRedEnvOfVecs P r n d qMax x true j₀.val bg (φ bg w₀) b₀ (φ b₀ w₁) bs
      (fun i => φ (bs i) (wi i)) es
    let params := bbsRedKeyParams P d w₀ w₁ wi
    ∀ (req : Unit × List Bool) (st : List (ℕ × List ℕ)),
      st.length < qMax → st.length ≠ j₀.val →
      ((ProbComp.eval (bbsRedHandler P r env req st)).map
          (fun (a, s') => (a, bbsStateProj q s'))) =
        bbsTapeWordOracle P n d r params x es req (bbsStateProj q st) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q fVal hf φ env params req st hlen hneJ
  have hbd : env.base.d = d := rfl
  cases hm : decodeMsgVector q r req.2 with
  | none =>
    dsimp only [bbsRedHandler, bbsTapeWordOracle]; rw [hm, hbd]
    cases hnat : natListDecoder.decode req.2 with
    | none => simp only [ProbComp.eval_pure, PMF.map, PMF.pure_bind]; rfl
    | some mNats =>
      have hbad : ¬(mNats.length = r ∧ mNats.all (· < q) = true) := fun h => by
        rcases (decodeMsgVector_eq_some_iff_natList req.2 mNats).mp ⟨hnat, h⟩ with ⟨m, hm', _⟩
        simp [hm] at hm'
      have hif : ((mNats.length == r) && mNats.all (· < q)) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        by_cases hl : mNats.length = r
        · right; rw [← Bool.not_eq_true]; exact fun ha => hbad ⟨hl, ha⟩
        · left; exact hl
      dsimp only; rw [hif]
      simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.map, PMF.pure_bind]; rfl
  | some m =>
    have hw : req.2 = encodeMsgVector m := encodeMsgVector_eq_of_decode_eq_some hm
    rcases (decodeMsgVector_eq_some_iff_natList req.2 _).mpr ⟨m, hm, rfl, hw⟩ with
      ⟨hnat, hmlen, hmall⟩
    have hstlen : (bbsStateProj q st).length < qMax := by simpa [bbsStateProj] using hlen
    have hlenProj : (bbsStateProj q st).length = st.length := by simp [bbsStateProj]
    have heNZ : x + es ⟨st.length, hlen⟩ ≠ 0 :=
      hGood ⟨st.length, hlen⟩ (fun heq => hneJ (congrArg Fin.val heq))
    dsimp only [bbsRedHandler, bbsTapeWordOracle]; rw [hnat, hm, hbd, show env.base.n = n from rfl]
    dsimp only
    have hmlen' : (List.ofFn fun i : Fin r => (m i).val).length = r := List.length_ofFn
    have hmall' : ((List.ofFn fun i : Fin r => (m i).val).all
        fun x => decide (x < P.G₀.order d)) = true := hmall
    rw [hmlen', beq_self_eq_true, Bool.true_and, hmall']
    simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map, PMF.bind_bind, PMF.pure_bind]
    rw [dite_eq_left_of_eq_true (eq_true hstlen)]
    split_ifs with h0
    · exact absurd (by simpa [hlenProj] using h0) heNZ
    · refine congrArg (PMF.bind (ProbComp.eval (P.G₀.sampleExp n d)))
        (funext fun sRaw => congrArg PMF.pure ?_)
      obtain ⟨h1, h2⟩ := bbsRedEnv_true_step_ne_some P r n d x j₀ bg b₀ w₀ w₁ bs wi es hGood m
        sRaw st hlen hneJ
      simp_rw [hlenProj, hw] at h1 h2 ⊢; exact Prod.ext h1 h2

private theorem bbsRedHandler_length_nondec (P : DecodablePairingGroupFamily) (r : ℕ)
    (env : BBSRedEnv P.toPairingGroupFamily) (req : Unit × List Bool)
    (st : List (ℕ × List ℕ)) {a : List Bool} {s' : List (ℕ × List ℕ)}
    (hmem : (a, s') ∈ (ProbComp.eval (bbsRedHandler P r env req st)).support) :
    st.length ≤ s'.length := by
  dsimp only [bbsRedHandler] at hmem
  cases hnat : natListDecoder.decode req.2 with
  | none =>
    simp only [hnat, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    rw [hmem.2]
  | some mNats =>
    rw [hnat] at hmem
    by_cases hchk : (mNats.length == r && mNats.all (· < P.G₀.order env.base.d)) = true
    · simp only [hchk, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem
      rcases hmem with ⟨sRaw, _, hs⟩
      dsimp only [bbsRedHandlerPost] at hs
      split_ifs at hs <;> (have h2 := congrArg Prod.snd hs; dsimp only at h2; rw [h2]; simp)
    · have hchkF : (mNats.length == r && mNats.all (· < P.G₀.order env.base.d)) = false :=
        Bool.eq_false_iff.mpr hchk
      simp only [hchkF, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      rw [hmem.2]

private theorem bbsRedEnv_true_gt_runWith (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax)
    (bg b₀ w₀ w₁ : ZMod (P.G₀.order d))
    (bs wi : Fin r → ZMod (P.G₀.order d)) (es : Fin qMax → ZMod (P.G₀.order d))
    (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0) {α : Type} :
    let q := P.G₀.order d
    let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
    let hf : fVal ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => by
      split_ifs with h
      · exact one_ne_zero
      · exact hGood k h
    let φ (b : ZMod q) := (bbsRedMaskBijection fVal b x hf).symm
    let env := bbsRedEnvOfVecs P r n d qMax x true j₀.val bg (φ bg w₀) b₀ (φ b₀ w₁) bs
      (fun i => φ (bs i) (wi i)) es
    let params := bbsRedKeyParams P d w₀ w₁ wi
    ∀ {k : ℕ} {prog : WordOracleComp Unit α}, prog.IsQueryBounded k →
      ∀ (st : List (ℕ × List ℕ)), j₀.val < st.length → st.length + k ≤ qMax →
        (ProbOracleComp.runWith (fun req s => ProbComp.eval (bbsRedHandler P r env req s))
            prog st).map (fun (a, s') => (a, bbsStateProj q s')) =
          ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es) prog
            (bbsStateProj q st)
  | k, prog, hQ, st, hgt, hk => by
    induction hQ generalizing st with
    | pure a k => simp [ProbOracleComp.runWith_pure]
    | liftBind q cont k hq ih =>
      rcases q with m | extQ
      · simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm, PMF.map_bind]
        refine congrArg (PMF.bind _) (funext fun v => ?_)
        simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using ih v st hgt hk
      · simp only [Sum.elim_inr] at hk
        have hlt : st.length < qMax := by omega
        have hne : st.length ≠ j₀.val := by omega
        let fVal : ZMod (P.G₀.order d) := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
        have hf : fVal ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => by
          split_ifs with h
          · exact one_ne_zero
          · exact hGood k h
        let φ (b : ZMod (P.G₀.order d)) := (bbsRedMaskBijection fVal b x hf).symm
        let env := bbsRedEnvOfVecs P r n d qMax x true j₀.val bg (φ bg w₀) b₀ (φ b₀ w₁) bs
          (fun i => φ (bs i) (wi i)) es
        have hstep := bbsRedEnv_true_step_ne P r n d x j₀ bg b₀ w₀ w₁ bs wi es hGood
          extQ st hlt hne
        simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm, PMF.map_bind]
        dsimp only [StateT.run, OracleComp.sumHandler_inr]
        rw [← hstep, PMF.bind_map]
        ext y
        simp only [PMF.bind_apply]
        refine tsum_congr fun ⟨a, s₁⟩ => ?_
        by_cases hzero : (ProbComp.eval (bbsRedHandler P r env extQ st)) (a, s₁) = 0
        · dsimp only [env, φ, fVal] at hzero; simp [hzero]
        · have hmem : (a, s₁) ∈ (ProbComp.eval (bbsRedHandler P r env extQ st)).support := by
            simp [PMF.mem_support_iff, hzero]
          have hlen1 := bbsRedHandler_length_step P r env extQ st hmem
          have hlen2 := bbsRedHandler_length_nondec P r env extQ st hmem
          have hih := congrArg (fun p => p y) (ih a s₁ (by omega) (by omega))
          simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run, PMF.map_apply,
            Function.comp_def] using congrArg (_ * ·) hih

private theorem bbsRed_true_msgCommit_eq (P : DecodablePairingGroupFamily) (r : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax)
    (bg b₀ w₀ w₁ : ZMod (P.G₀.order d)) (bs wi : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d)) (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0)
    (m : Fin r → ZMod (P.G₀.order d)) (s : ZMod (P.G₀.order d)) :
    let q := P.G₀.order d
    let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
    let hf : fVal ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => by
      split_ifs with h
      · exact one_ne_zero
      · exact hGood k h
    let φ (b : ZMod q) := (bbsRedMaskBijection fVal b x hf).symm
    let params := bbsRedParamsOf P.toPairingGroupFamily d r x fVal bg (φ bg w₀) b₀ (φ b₀ w₁) bs
      (fun i => φ (bs i) (wi i))
    msgCommit params s m = (w₀ + s * w₁ + ∑ i : Fin r, m i * wi i) • P.G₀.generator d := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q fVal hf φ params
  rw [msgCommit_bbsRedParamsOf]; congr 1
  have hlin : ∀ z y : ZMod q, φ z y = fVal⁻¹ * y - z * x := fun _ _ => rfl
  simp only [hlin, mul_sub, Finset.sum_sub_distrib]
  have hsum1 : (∑ i : Fin r, m i * (fVal⁻¹ * wi i)) = fVal⁻¹ * ∑ i : Fin r, m i * wi i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have hsum2 : (∑ i : Fin r, m i * (bs i * x)) = (∑ i : Fin r, m i * bs i) * x := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum1, hsum2]
  have hring : fVal * ((bg + s * b₀ + ∑ i : Fin r, m i * bs i) * x +
      (fVal⁻¹ * w₀ - bg * x + (s * (fVal⁻¹ * w₁) - s * (b₀ * x)) +
        (fVal⁻¹ * ∑ i : Fin r, m i * wi i - (∑ i : Fin r, m i * bs i) * x))) =
      (fVal * fVal⁻¹) * (w₀ + s * w₁ + ∑ i : Fin r, m i * wi i) := by ring
  calc fVal * ((bg + s * b₀ + ∑ i : Fin r, m i * bs i) * x +
        (fVal⁻¹ * w₀ - bg * x + (s * (fVal⁻¹ * w₁) - s * (b₀ * x)) +
          (fVal⁻¹ * ∑ i : Fin r, m i * wi i - (∑ i : Fin r, m i * bs i) * x)))
      = (fVal * fVal⁻¹) * (w₀ + s * w₁ + ∑ i : Fin r, m i * wi i) := hring
    _ = w₀ + s * w₁ + ∑ i : Fin r, m i * wi i := by rw [mul_inv_cancel₀ hf, one_mul]

private theorem bbsRed_true_step_e_eq (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax)
    (b₀ w₀ w₁ : ZMod (P.G₀.order d))
    (bs wi : Fin r → ZMod (P.G₀.order d)) (es : Fin qMax → ZMod (P.G₀.order d))
    (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0)
    (m : Fin r → ZMod (P.G₀.order d)) (sRaw : ℕ) (e₀ : ZMod (P.G₀.order d))
    (hxe₀ : x + e₀ ≠ 0)
    (hW : w₀ + (sRaw : ZMod (P.G₀.order d)) * w₁ + ∑ i : Fin r, m i * wi i ≠ 0) :
    let q := P.G₀.order d
    let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
    let hf : fVal ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => by
      split_ifs with h
      · exact one_ne_zero
      · exact hGood k h
    let φ (b : ZMod q) := (bbsRedMaskBijection fVal b x hf).symm
    let W := w₀ + (sRaw : ZMod q) * w₁ + ∑ i : Fin r, m i * wi i
    let B₀ := fVal⁻¹ * W * (x + e₀)⁻¹
    let bg := B₀ - ((sRaw : ZMod q) * b₀ + ∑ i : Fin r, m i * bs i)
    let env := bbsRedEnvOfVecs P r n d qMax x true j₀.val bg (φ bg w₀) b₀ (φ b₀ w₁) bs
      (fun i => φ (bs i) (wi i)) es
    let mNats := List.ofFn fun i : Fin r => (m i).val
    let BNat := modPos q (env.masks.bg + modPos q sRaw * env.masks.b₀ +
      addScaledNat q r 0 mNats env.vecs.bs)
    let CNat := modPos q (env.masks.gg + modPos q sRaw * env.masks.g₀Exp +
      addScaledNat q r 0 mNats env.vecs.gs)
    BNat = B₀.val ∧ B₀.val ≠ 0 ∧ modPos q (CNat * BinaryGcd.modInv B₀.val q) = e₀.val := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hq : 0 < P.G₀.order d := hprime.elim.pos
  have : NeZero (P.G₀.order d) := ⟨hq.ne'⟩
  intro q fVal hf φ W B₀ bg env mNats BNat CNat
  obtain ⟨hbg, hgg, hb₀, hg₀, hbsL, hgsL, _⟩ :=
    bbsRedEnvOfVecs_fields P r n d x true j₀.val bg (φ bg w₀) b₀ (φ b₀ w₁) bs
      (fun i => φ (bs i) (wi i)) es
  have hsNat : modPos q sRaw = ((sRaw : ZMod q)).val := by rw [modPos_eq hq, ZMod.val_natCast]
  have hB₀_ne : B₀ ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero hf) hW) (inv_ne_zero hxe₀)
  have hBcast : (BNat : ZMod q) = B₀ := by
    dsimp only [BNat]
    rw [hsNat, hbg, hb₀, hbsL, modPos_addScaledNat_ofFn hq bg b₀ (sRaw : ZMod q) m bs,
      ZMod.natCast_zmod_val]
    dsimp only [bg]; ring
  have hBnat_eq : BNat = B₀.val := by
    have hlt : BNat < q := by dsimp only [BNat]; rw [modPos_eq hq]; exact Nat.mod_lt _ hq
    rw [← Nat.mod_eq_of_lt hlt, ← ZMod.val_natCast, hBcast]
  have hBnat_ne : B₀.val ≠ 0 := fun h => hB₀_ne ((ZMod.val_eq_zero B₀).mp h)
  have hcop : Nat.Coprime B₀.val q :=
    (hprime.elim.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hBnat_ne) (ZMod.val_lt B₀))).symm
  have hinvB : ((BinaryGcd.modInv B₀.val q : ℕ) : ZMod q) = B₀⁻¹ := by
    have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (BinaryGcd.mul_modInv_modEq_one hq hcop)
    push_cast at hm
    exact eq_inv_of_mul_eq_one_right (by simpa [ZMod.natCast_zmod_val] using hm)
  have hCcast : (CNat : ZMod q) = fVal⁻¹ * W - B₀ * x := by
    dsimp only [CNat]
    rw [hsNat, hgg, hg₀, hgsL, modPos_addScaledNat_ofFn hq (φ bg w₀) (φ b₀ w₁) (sRaw : ZMod q) m
      (fun i => φ (bs i) (wi i)), ZMod.natCast_zmod_val]
    have hlin : ∀ z y : ZMod q, φ z y = fVal⁻¹ * y - z * x := fun _ _ => rfl
    simp only [hlin, mul_sub, Finset.sum_sub_distrib]
    have hsum1 : (∑ i : Fin r, m i * (fVal⁻¹ * wi i)) = fVal⁻¹ * ∑ i : Fin r, m i * wi i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have hsum2 : (∑ i : Fin r, m i * (bs i * x)) = (∑ i : Fin r, m i * bs i) * x := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsum1, hsum2]; dsimp only [bg, W]; ring
  have heCast : ((modPos q (CNat * BinaryGcd.modInv B₀.val q) : ℕ) : ZMod q) = e₀ := by
    rw [modPos_eq hq, ZMod.natCast_mod, Nat.cast_mul, hCcast, hinvB, sub_mul,
      mul_right_comm B₀ x B₀⁻¹, mul_inv_cancel₀ hB₀_ne, one_mul]
    have hBinv : B₀⁻¹ = fVal * W⁻¹ * (x + e₀) := by
      dsimp only [B₀]; rw [mul_inv_rev, mul_inv_rev, inv_inv, inv_inv]; ring
    rw [hBinv]
    calc (fVal⁻¹ * W) * (fVal * W⁻¹ * (x + e₀)) - x
        = (fVal⁻¹ * fVal) * (W * W⁻¹) * (x + e₀) - x := by ring
      _ = 1 * 1 * (x + e₀) - x := by rw [inv_mul_cancel₀ hf, mul_inv_cancel₀ hW]
      _ = e₀ := by ring
  have heNat_eq : modPos q (CNat * BinaryGcd.modInv B₀.val q) = e₀.val := by
    have hlt : modPos q (CNat * BinaryGcd.modInv B₀.val q) < q := by
      rw [modPos_eq hq]; exact Nat.mod_lt _ hq
    rw [← Nat.mod_eq_of_lt hlt, ← ZMod.val_natCast, heCast]
  exact ⟨hBnat_eq, hBnat_ne, heNat_eq⟩

private theorem bbsRedEnv_true_step_eq (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax)
    (b₀ w₀ w₁ : ZMod (P.G₀.order d))
    (bs wi : Fin r → ZMod (P.G₀.order d)) (es : Fin qMax → ZMod (P.G₀.order d))
    (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0)
    (m : Fin r → ZMod (P.G₀.order d)) (sRaw : ℕ) (e₀ : ZMod (P.G₀.order d))
    (hxe₀ : x + e₀ ≠ 0)
    (hW : w₀ + (sRaw : ZMod (P.G₀.order d)) * w₁ + ∑ i : Fin r, m i * wi i ≠ 0) :
    let q := P.G₀.order d
    let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
    let hf : fVal ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => by
      split_ifs with h
      · exact one_ne_zero
      · exact hGood k h
    let φ (b : ZMod q) := (bbsRedMaskBijection fVal b x hf).symm
    let W := w₀ + (sRaw : ZMod q) * w₁ + ∑ i : Fin r, m i * wi i
    let B₀ := fVal⁻¹ * W * (x + e₀)⁻¹
    let bg := B₀ - ((sRaw : ZMod q) * b₀ + ∑ i : Fin r, m i * bs i)
    let env := bbsRedEnvOfVecs P r n d qMax x true j₀.val bg (φ bg w₀) b₀ (φ b₀ w₁) bs
      (fun i => φ (bs i) (wi i)) es
    let params := bbsRedKeyParams P d w₀ w₁ wi
    ∀ (st : List (ℕ × List ℕ)), st.length = j₀.val →
      let mNats := List.ofFn fun i : Fin r => (m i).val
      let res := bbsRedHandlerPost P r env st.length mNats sRaw st
      let s : ZMod q := (sRaw : ZMod q)
      res.1 = encSigPayload (P.G₀.encode d (signVal params x m e₀ s).A, e₀.val, s.val) ∧
        bbsStateProj q res.2 = (e₀, encodeMsgVector m) :: bbsStateProj q st ∧
        res.2.length = st.length + 1 := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hq : 0 < P.G₀.order d := hprime.elim.pos
  intro q fVal hf φ W B₀ bg env params st hlen mNats res s
  obtain ⟨hfRoots, hparams, _⟩ := bbsRedEnv_true_params P r n d x j₀ bg b₀ w₀ w₁ bs wi es hGood
  obtain ⟨hbg, hgg, hb₀, hg₀, hbsL, hgsL, hesL⟩ :=
    bbsRedEnvOfVecs_fields P r n d x true j₀.val bg (φ bg w₀) b₀ (φ b₀ w₁) bs
      (fun i => φ (bs i) (wi i)) es
  obtain ⟨hBnat_eq, hBnat_ne, heNat_eq⟩ :=
    bbsRed_true_step_e_eq P r n d x j₀ b₀ w₀ w₁ bs wi es hGood m sRaw e₀ hxe₀ hW
  have hbs : ∀ i : Fin r, (env.vecs.bs.getD i.val 0 : ZMod q) = bs i := fun i => by
    rw [hbsL, List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp [i.isLt]
  have hgs : ∀ i : Fin r, (env.vecs.gs.getD i.val 0 : ZMod q) = φ (bs i) (wi i) := fun i => by
    rw [hgsL, List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp [i.isLt]
  have hpar2 : bbsRedParamsOf P.toPairingGroupFamily d r x fVal bg (φ bg w₀) b₀ (φ b₀ w₁) bs
      (fun i => φ (bs i) (wi i)) = params := by
    have h : bbsRedParamsOf P.toPairingGroupFamily d r x fVal env.masks.bg env.masks.gg env.masks.b₀
        env.masks.g₀Exp (fun i => (env.vecs.bs.getD i.val 0 : ZMod q))
        (fun i => (env.vecs.gs.getD i.val 0 : ZMod q)) = params := hparams
    have hbs' : (fun i : Fin r => (env.vecs.bs.getD i.val 0 : ZMod q)) = bs := funext hbs
    have hgs' : (fun i : Fin r => (env.vecs.gs.getD i.val 0 : ZMod q)) =
        fun i => φ (bs i) (wi i) := funext hgs
    rw [hbg, hgg, hb₀, hg₀, hbs', hgs'] at h
    simp only [ZMod.natCast_zmod_val] at h; exact h
  have hfR_eq : env.pre.fRoots = omitIdx j₀.val env.vecs.es := by
    dsimp only [env, bbsRedEnvOfVecs, bbsRedPrepareEnv]; simp [j₀.isLt]
  have hlenF : env.pre.fRoots.length ≤ qMax := by
    rw [hfR_eq]; exact (omitIdx_length_le _ _).trans (by rw [hesL, List.length_ofFn])
  have hpw : env.base.powerWords = List.ofFn fun i : Fin (qMax + 2) =>
      P.G₀.encode d ((x ^ i.val) • P.G₀.generator d) := rfl
  have haEq : evalPolyG₀ P d (polyMulLinearMod q 0 B₀.val env.pre.fCoeffs)
      env.base.powerWords = P.G₀.encode d (signVal params x m e₀ s).A := by
    rw [show env.pre.fCoeffs = polyProdRootsMod q env.pre.fRoots from rfl,
      evalPolyG₀_polyMulLinearMod P d x 0 B₀.val env.pre.fRoots hlenF env.base.powerWords hpw,
      hfRoots]
    have hmsgC : msgCommit params s m = W • P.G₀.generator d := by
      rw [← hpar2]; exact bbsRed_true_msgCommit_eq P r d x j₀ bg b₀ w₀ w₁ bs wi es hGood m s
    dsimp only [signVal]; rw [hmsgC, smul_smul]; congr 2
    simp only [Nat.cast_zero, zero_mul, zero_add, ZMod.natCast_zmod_val]
    calc fVal * B₀ = (fVal * fVal⁻¹) * (W * (x + e₀)⁻¹) := by dsimp only [B₀]; ring
      _ = (x + e₀)⁻¹ * W := by rw [mul_inv_cancel₀ hf, one_mul, mul_comm]
  have hcond : (env.pre.b && (st.length == env.vecs.jStar) &&
      (env.vecs.jStar < env.vecs.es.length)) = true := by
    simp [show env.pre.b = true from rfl, show env.vecs.jStar = j₀.val from rfl,
      hlen, show env.vecs.es.length = qMax by rw [hesL, List.length_ofFn], j₀.isLt]
  have hsNat : modPos q sRaw = s.val := by rw [modPos_eq hq, ZMod.val_natCast]
  have hb0false : (B₀.val == 0) = false := beq_false_of_ne hBnat_ne
  dsimp only [res, bbsRedHandlerPost]
  rw [show env.base.d = d from rfl, hcond, hBnat_eq, heNat_eq, hsNat, hb0false]
  simp only [↓reduceIte, Bool.false_eq_true]
  exact ⟨congrArg (fun a => encSigPayload (a, e₀.val, s.val)) haEq,
    by simp only [bbsStateProj, List.map_cons, ZMod.natCast_zmod_val]; rfl, rfl⟩

private theorem bbsRed_true_W_zero_le (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) {r : ℕ} (w₀ w₁ : ZMod (P.G₀.order d))
    (wi m : Fin r → ZMod (P.G₀.order d)) (hw₁ : w₁ ≠ 0) :
    let q := P.G₀.order d
    ((ProbComp.eval (P.G₀.sampleExp n d)).map fun sRaw : ℕ =>
      decide (w₀ + (sRaw : ZMod q) * w₁ + ∑ i : Fin r, m i * wi i = 0)) true ≤
      (q : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q
  let badS : ZMod q := -(w₀ + ∑ i : Fin r, m i * wi i) * w₁⁻¹
  have heq : ∀ s : ZMod q,
      (w₀ + s * w₁ + ∑ i : Fin r, m i * wi i = 0) ↔ s = badS := fun s => by
    constructor
    · intro h
      have hs : s * w₁ = -(w₀ + ∑ i : Fin r, m i * wi i) := by
        calc s * w₁ = (w₀ + s * w₁ + ∑ i : Fin r, m i * wi i) - (w₀ + ∑ i : Fin r, m i * wi i) :=
              by ring
          _ = -(w₀ + ∑ i : Fin r, m i * wi i) := by rw [h, zero_sub]
      calc s = (s * w₁) * w₁⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hw₁, mul_one]
        _ = badS := by rw [hs]
    · intro h; rw [h]; dsimp only [badS]
      rw [mul_assoc, inv_mul_cancel₀ hw₁, mul_one]; ring
  have hclose : CloseTo (PMF.uniformOfFintype (ZMod q))
      ((ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod q))
      ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    simpa only [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
      ENNReal.coe_ofNat] using P.G₀.closeTo_uniform_sampleExp n d
  have hdiff := (hclose.symm.map (fun s : ZMod q => decide (s = badS))) {true}
  simp only [PMF.toOuterMeasure_apply_singleton, PMF.map_comp, Function.comp_def] at hdiff
  have hunif : ((PMF.uniformOfFintype (ZMod q)).map fun s : ZMod q => decide (s = badS)) true =
      (q : ℝ≥0∞)⁻¹ := by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single badS]
    · simp [PMF.uniformOfFintype_apply, ZMod.card]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hunif] at hdiff
  have hcast : (fun sRaw : ℕ => decide (w₀ + (sRaw : ZMod q) * w₁ + ∑ i : Fin r, m i * wi i = 0)) =
      (fun sRaw : ℕ => decide ((sRaw : ZMod q) = badS)) :=
    funext fun sRaw => decide_eq_decide.mpr (heq (sRaw : ZMod q))
  rwa [hcast]

private theorem bbsRed_true_rem_identity {q r : ℕ} [Fact q.Prime] (fVal : ZMod q)
    (hf : fVal ≠ 0)
    (x e₀ b₀ w₀ w₁ s sStar B₀ : ZMod q) (wi m mStar bs : Fin r → ZMod q)
    (i₀ : Fin r) (v : ZMod q) :
    let bs' := Function.update bs i₀ v
    let bg := B₀ - (s * b₀ + ∑ i : Fin r, m i * bs' i)
    let WStar := w₀ + sStar * w₁ + ∑ i : Fin r, mStar i * wi i
    let B_rest := B₀ + (sStar - s) * b₀ + ∑ i : Fin r, if i = i₀ then 0 else (mStar i - m i) * bs i
    fVal * ((bg + sStar * b₀ + ∑ i : Fin r, mStar i * bs' i) * (-e₀) +
        ((fVal⁻¹ * w₀ - bg * x) + sStar * (fVal⁻¹ * w₁ - b₀ * x) +
          ∑ i : Fin r, mStar i * (fVal⁻¹ * wi i - bs' i * x))) =
      WStar - fVal * (x + e₀) * (B_rest + (mStar i₀ - m i₀) * v) := by
  intro bs' bg WStar B_rest
  have hBsplit : bg + sStar * b₀ + ∑ i : Fin r, mStar i * bs' i =
      B_rest + (mStar i₀ - m i₀) * v := by
    have hsum : ∑ i : Fin r, (mStar i - m i) * bs' i =
        (mStar i₀ - m i₀) * v + ∑ i : Fin r, if i = i₀ then 0 else (mStar i - m i) * bs i := by
      have hite : (∑ i : Fin r, if i = i₀ then 0 else (mStar i - m i) * bs i) =
          ∑ i ∈ Finset.univ.erase i₀, (mStar i - m i) * bs i := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        simp only [↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
      rw [hite, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      simp only [bs', Function.update_self]
      congr 1; exact Finset.sum_congr rfl fun i hi => by
        simp [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    have h1 : bg + sStar * b₀ + ∑ i : Fin r, mStar i * bs' i =
        B₀ + (sStar - s) * b₀ + ∑ i : Fin r, (mStar i - m i) * bs' i := by
      dsimp only [bg]; simp only [sub_mul, Finset.sum_sub_distrib]; ring
    rw [h1, hsum]; dsimp only [B_rest]; ring
  have hC_sum : fVal * ∑ i : Fin r, mStar i * (fVal⁻¹ * wi i - bs' i * x) =
      (∑ i : Fin r, mStar i * wi i) - fVal * (∑ i : Fin r, mStar i * bs' i) * x := by
    rw [Finset.mul_sum]
    have hpt : ∀ i : Fin r, fVal * (mStar i * (fVal⁻¹ * wi i - bs' i * x)) =
        mStar i * wi i - fVal * (mStar i * bs' i) * x := fun i => by
      calc fVal * (mStar i * (fVal⁻¹ * wi i - bs' i * x))
          = (fVal * fVal⁻¹) * (mStar i * wi i) - fVal * (mStar i * bs' i) * x := by ring
        _ = mStar i * wi i - fVal * (mStar i * bs' i) * x := by rw [mul_inv_cancel₀ hf, one_mul]
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have hC_id : fVal * ((fVal⁻¹ * w₀ - bg * x) + sStar * (fVal⁻¹ * w₁ - b₀ * x) +
      ∑ i : Fin r, mStar i * (fVal⁻¹ * wi i - bs' i * x)) =
      WStar - fVal * (bg + sStar * b₀ + ∑ i : Fin r, mStar i * bs' i) * x := by
    rw [mul_add, mul_add, hC_sum]
    calc fVal * (fVal⁻¹ * w₀ - bg * x) + fVal * (sStar * (fVal⁻¹ * w₁ - b₀ * x)) +
          ((∑ i : Fin r, mStar i * wi i) - fVal * (∑ i : Fin r, mStar i * bs' i) * x)
        = (fVal * fVal⁻¹) * w₀ + sStar * ((fVal * fVal⁻¹) * w₁) + (∑ i : Fin r, mStar i * wi i) -
            fVal * (bg + sStar * b₀ + ∑ i : Fin r, mStar i * bs' i) * x := by ring
      _ = WStar - fVal * (bg + sStar * b₀ + ∑ i : Fin r, mStar i * bs' i) * x := by
          rw [mul_inv_cancel₀ hf]; simp only [one_mul]; rfl
  rw [mul_add, hC_id, hBsplit]; ring

private theorem bbsRed_true_post_bad_rem_pt (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax)
    (b₀ w₀ w₁ : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d))
    (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0)
    (e₀ : ZMod (P.G₀.order d)) (hxe₀ : x + e₀ ≠ 0)
    (hesNe : ∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀)
    (m mStar : Fin r → ZMod (P.G₀.order d)) (aStar : P.G₀.Carrier d) (s sStar : ZMod (P.G₀.order d))
    (B₀ : ZMod (P.G₀.order d)) (i₀ : Fin r) (hi₀ : mStar i₀ ≠ m i₀)
    (bs : Fin r → ZMod (P.G₀.order d)) :
    let q := P.G₀.order d
    let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
    let hf : fVal ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => by
      split_ifs with h
      · exact one_ne_zero
      · exact hGood k h
    let φ (b : ZMod q) := (bbsRedMaskBijection fVal b x hf).symm
    let params := bbsRedKeyParams P d w₀ w₁ wi
    Verify params (x • P.G₁.generator d) mStar ⟨aStar, e₀, sStar⟩ →
    ∃ vBad : ZMod q, ∀ v : ZMod q, v ≠ vBad →
      let bs' := Function.update bs i₀ v
      let bg := B₀ - (s * b₀ + ∑ i : Fin r, m i * bs' i)
      let env := bbsRedEnvOfVecs P r n d qMax x true j₀.val bg (φ bg w₀) b₀ (φ b₀ w₁) bs'
        (fun i => φ (bs' i) (wi i)) es
      qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env
        (encodeMsgVector mStar, encSigPayload (P.G₀.encode d aStar, e₀.val, sStar.val))) =
        true := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have : NeZero (P.G₀.order d) := ⟨hprime.elim.ne_zero⟩
  intro q fVal hf φ params hver
  let WStar : ZMod q := w₀ + sStar * w₁ + ∑ i : Fin r, mStar i * wi i
  let dm : ZMod q := mStar i₀ - m i₀
  have hdm : dm ≠ 0 := sub_ne_zero.mpr hi₀
  let B_rest : ZMod q := B₀ + (sStar - s) * b₀ +
    ∑ i : Fin r, if i = i₀ then 0 else (mStar i - m i) * bs i
  refine ⟨dm⁻¹ * ((fVal * (x + e₀))⁻¹ * WStar - B_rest), fun v hv => ?_⟩
  intro bs' bg env
  obtain ⟨hfRoots, hparams, _⟩ :=
    bbsRedEnv_true_params P r n d x j₀ bg b₀ w₀ w₁ bs' wi es hGood
  obtain ⟨hbg, hgg, hb₀, hg₀, hbsL, hgsL, hesL⟩ :=
    bbsRedEnvOfVecs_fields P r n d x true j₀.val bg (φ bg w₀) b₀ (φ b₀ w₁) bs'
      (fun i => φ (bs' i) (wi i)) es
  have hfR_eq : env.pre.fRoots = omitIdx j₀.val env.vecs.es := by
    dsimp only [env, bbsRedEnvOfVecs, bbsRedPrepareEnv]; simp [j₀.isLt]
  have hfRootsE : ((omitIdx j₀.val env.vecs.es).map fun t : ℕ => (t : ZMod q) - e₀).prod ≠ 0 := by
    rw [hesL, list_prod_omitIdx_ofFn_zmod j₀ (fun z => z - e₀) es]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => by
      split_ifs with h
      · exact one_ne_zero
      · exact sub_ne_zero.mpr (hesNe k h)
  have hrem0 : fVal * ((env.masks.bg + sStar * env.masks.b₀ +
      ∑ i : Fin r, mStar i * (env.vecs.bs.getD i.val 0 : ZMod q)) * (-e₀) +
      (env.masks.gg + sStar * env.masks.g₀Exp +
      ∑ i : Fin r, mStar i * (env.vecs.gs.getD i.val 0 : ZMod q))) ≠ 0 := by
    have hbs : ∀ i : Fin r, (env.vecs.bs.getD i.val 0 : ZMod q) = bs' i := fun i => by
      rw [hbsL]; simp [List.getD_eq_getElem?_getD]
    have hgs : ∀ i : Fin r, (env.vecs.gs.getD i.val 0 : ZMod q) = φ (bs' i) (wi i) := fun i => by
      rw [hgsL, List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp [i.isLt]
    rw [hbg, hgg, hb₀, hg₀]; simp only [ZMod.natCast_zmod_val, hbs, hgs]
    change fVal * ((bg + sStar * b₀ + ∑ i : Fin r, mStar i * bs' i) * (-e₀) +
      ((fVal⁻¹ * w₀ - bg * x) + sStar * (fVal⁻¹ * w₁ - b₀ * x) +
        ∑ i : Fin r, mStar i * (fVal⁻¹ * wi i - bs' i * x))) ≠ 0
    rw [bbsRed_true_rem_identity fVal hf x e₀ b₀ w₀ w₁ s sStar B₀ wi m mStar bs i₀ v]
    intro hz; apply hv
    have hfx : fVal * (x + e₀) ≠ 0 := mul_ne_zero hf hxe₀
    have h1 : B_rest + dm * v = (fVal * (x + e₀))⁻¹ * WStar := by
      calc B_rest + dm * v = (fVal * (x + e₀))⁻¹ * (fVal * (x + e₀) * (B_rest + dm * v)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hfx, one_mul]
        _ = (fVal * (x + e₀))⁻¹ * WStar := by
            rw [show fVal * (x + e₀) * (B_rest + dm * v) = WStar from
              (sub_eq_zero.mp hz).symm]
    calc v = dm⁻¹ * (dm * v) := by rw [← mul_assoc, inv_mul_cancel₀ hdm, one_mul]
      _ = dm⁻¹ * ((fVal * (x + e₀))⁻¹ * WStar - B_rest) := by rw [eq_sub_of_add_eq' h1]
  have hok : ((env.masks.bg + sStar * env.masks.b₀ +
      ∑ i : Fin r, mStar i * (env.vecs.bs.getD i.val 0 : ZMod q)) * (-e₀) +
      (env.masks.gg + sStar * env.masks.g₀Exp +
      ∑ i : Fin r, mStar i * (env.vecs.gs.getD i.val 0 : ZMod q))) *
      (env.pre.fRoots.map fun (t : ℕ) => (t : ZMod q) - e₀).prod ≠ 0 :=
    mul_ne_zero (fun h => hrem0 (by rw [h, mul_zero])) (by rwa [hfR_eq])
  let exps : List ℕ :=
    [bg.val, (φ bg w₀).val, b₀.val, (φ b₀ w₁).val] ++
      (List.ofFn fun i : Fin r => (bs' i).val) ++
      (List.ofFn fun i : Fin r => (φ (bs' i) (wi i)).val) ++
      (List.ofFn fun i : Fin qMax => (es i).val)
  change qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r
    (bbsRedPrepareEnv P r ⟨n, d, P.G₁.encode d (x • P.G₁.generator d),
      List.ofFn fun i : Fin (qMax + 2) => P.G₀.encode d ((x ^ i.val) • P.G₀.generator d)⟩
      true j₀.val exps)
    (encodeMsgVector mStar, encSigPayload (P.G₀.encode d aStar, e₀.val, sStar.val))) = true
  exact bbsRedPost_qsdhWin_of_verify P r n d x true j₀.val exps
    (by change Verify (bbsRedParamsOf P.toPairingGroupFamily d r x
          ((env.pre.fRoots.map fun (t : ℕ) => x + (t : ZMod q)).prod) env.masks.bg env.masks.gg
          env.masks.b₀ env.masks.g₀Exp (fun i => (env.vecs.bs.getD i.val 0 : ZMod q))
          (fun i => (env.vecs.gs.getD i.val 0 : ZMod q))) _ _ _
        rw [hfRoots, hparams]; exact hver)
    (Or.inr hok)

private theorem uniform_pi_update_map_apply {α : Type} [Fintype α] [Nonempty α]
    {r : ℕ} (i₀ : Fin r) (f : (Fin r → α) → Bool) :
    (∑ x : Fin r → α, (↑(Fintype.card (Fin r → α)) : ℝ≥0∞)⁻¹ *
      ∑ v : α, (↑(Fintype.card α) : ℝ≥0∞)⁻¹ * if true = f (Function.update x i₀ v) then 1 else 0) =
    ∑ x : Fin r → α, (↑(Fintype.card (Fin r → α)) : ℝ≥0∞)⁻¹ *
      if true = f x then 1 else 0 := by
  have hu := congrArg (fun p : PMF (Fin r → α) => (p.map f) true)
    (uniformOfFintype_pi_update (α := α) i₀)
  rw [PMF.map_bind] at hu
  simp_rw [PMF.map_comp] at hu
  have hL : ((PMF.uniformOfFintype (Fin r → α)).bind fun x =>
      ((PMF.uniformOfFintype α).map (f ∘ Function.update x i₀))) true =
      ∑ x : Fin r → α, (↑(Fintype.card (Fin r → α)) : ℝ≥0∞)⁻¹ *
        ∑ v : α, (↑(Fintype.card α) : ℝ≥0∞)⁻¹ *
          if true = f (Function.update x i₀ v) then 1 else 0 := by
    simp only [PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype,
      Function.comp_def, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  have hR : ((PMF.uniformOfFintype (Fin r → α)).map f) true =
      ∑ x : Fin r → α, (↑(Fintype.card (Fin r → α)) : ℝ≥0∞)⁻¹ *
        if true = f x then 1 else 0 := by
    simp only [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype, mul_ite, mul_one,
      mul_zero]
  rw [hL, hR] at hu
  exact hu

private theorem bbsRed_true_post_bad_rem_le (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax)
    (w₀ w₁ : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d))
    (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0)
    (e₀ : ZMod (P.G₀.order d)) (hxe₀ : x + e₀ ≠ 0)
    (hesNe : ∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀)
    (m : Fin r → ZMod (P.G₀.order d)) (s B₀ : ZMod (P.G₀.order d))
    (mW sW : List Bool) (st' : List (ZMod (P.G₀.order d) × List Bool))
    (hmW : isMsgVector (P.G₀.order d) r mW = true)
    (hnmem : !((st'.map Prod.snd).contains mW) = true)
    (hmemM : encodeMsgVector m ∈ st'.map Prod.snd)
    (hverW : bbsVectorVerify P d r (bbsRedKeyPK P d w₀ w₁ x wi) mW sW = true)
    (heS : (sigPayloadDecoder.decode sW).elim false
      (fun (_, eNat, _) => decide ((eNat : ZMod (P.G₀.order d)) = e₀)) = true) :
    let q := P.G₀.order d
    let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
    let hf : fVal ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => by
      split_ifs with h
      · exact one_ne_zero
      · exact hGood k h
    let φ (b : ZMod q) := (bbsRedMaskBijection fVal b x hf).symm
    (1 : ℝ≥0∞) ≤
      (∑ b₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
        ∑ bs : Fin r → ZMod q, (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ *
          if true = qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r
              (bbsRedEnvOfVecs P r n d qMax x true j₀.val
                (B₀ - (s * b₀ + ∑ i : Fin r, m i * bs i))
                (φ (B₀ - (s * b₀ + ∑ i : Fin r, m i * bs i)) w₀) b₀ (φ b₀ w₁) bs
                (fun i => φ (bs i) (wi i)) es) (mW, sW)) then 1 else 0) +
        (q : ℝ≥0∞)⁻¹ := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q fVal hf φ
  obtain ⟨mStar, aStar, eStar, sStar, rfl, rfl, hver⟩ :=
    bbsVectorVerify_unpack P d r (w₀ • P.G₀.generator d) (w₁ • P.G₀.generator d)
      (fun i => wi i • P.G₀.generator d) (x • P.G₁.generator d) mW sW hverW
  have heEq : eStar = e₀ := by
    rw [sigPayloadDecoder.decode_enc] at heS
    simpa [ZMod.natCast_zmod_val] using heS
  subst heEq
  have hmne : mStar ≠ m := fun h => by
    exact absurd hmemM (by simpa [h] using hnmem)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin r, mStar i₀ ≠ m i₀ := by
    by_contra h; push Not at h; exact hmne (funext h)
  have hqPos : (0 : ℝ≥0∞) < q := Nat.cast_pos.mpr hprime.elim.pos
  have hsumInv : (∑ _v : ZMod q, (q : ℝ≥0∞)⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hprime.elim.ne_zero)
        (ENNReal.natCast_ne_top _)]
  let g : ZMod q → (Fin r → ZMod q) → Bool := fun b₀ bs =>
    qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r
      (bbsRedEnvOfVecs P r n d qMax x true j₀.val
        (B₀ - (s * b₀ + ∑ i : Fin r, m i * bs i))
        (φ (B₀ - (s * b₀ + ∑ i : Fin r, m i * bs i)) w₀) b₀ (φ b₀ w₁) bs
        (fun i => φ (bs i) (wi i)) es)
      (encodeMsgVector mStar, encSigPayload (P.G₀.encode d aStar, eStar.val, sStar.val)))
  have hinner : ∀ (b₀ : ZMod q) (bs : Fin r → ZMod q),
      (1 : ℝ≥0∞) ≤ (∑ v : ZMod q, (q : ℝ≥0∞)⁻¹ *
        if true = g b₀ (Function.update bs i₀ v) then 1 else 0) + (q : ℝ≥0∞)⁻¹ := fun b₀ bs => by
    obtain ⟨vBad, hvBad⟩ := bbsRed_true_post_bad_rem_pt P r n d x j₀ b₀ w₀ w₁ wi es hGood
      eStar hxe₀ hesNe m mStar aStar s sStar B₀ i₀ hi₀ bs hver
    have hpt : ∀ v : ZMod q, (q : ℝ≥0∞)⁻¹ ≤ (q : ℝ≥0∞)⁻¹ *
        (if true = g b₀ (Function.update bs i₀ v) then 1 else 0) +
        (if v = vBad then (q : ℝ≥0∞)⁻¹ else 0) := fun v => by
      by_cases hv : v = vBad
      · simp [hv]
      · have hwin := hvBad v hv
        rw [ite_eq_left_iff.mpr fun h => absurd hwin.symm h, mul_one]; exact le_self_add
    have hs := Finset.sum_le_sum (s := Finset.univ) fun v _ => hpt v
    rw [hsumInv, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ vBad] at hs
    simpa only [Finset.mem_univ, ↓reduceIte] using hs
  have hpi : ∀ b₀ : ZMod q,
      (∑ bs : Fin r → ZMod q, (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ *
        ∑ v : ZMod q, (q : ℝ≥0∞)⁻¹ * if true = g b₀ (Function.update bs i₀ v) then 1 else 0) =
      ∑ bs : Fin r → ZMod q, (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ *
        if true = g b₀ bs then 1 else 0 := fun b₀ => by
    simpa only [ZMod.card] using uniform_pi_update_map_apply i₀ (g b₀)
  have h1 : ∀ b₀ : ZMod q, (1 : ℝ≥0∞) ≤
      (∑ bs : Fin r → ZMod q, (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ *
        if true = g b₀ bs then 1 else 0) + (q : ℝ≥0∞)⁻¹ := fun b₀ => by
    rw [← hpi b₀]
    calc (1 : ℝ≥0∞) = ∑ bs : Fin r → ZMod q, (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ * 1 :=
          (uniform_sum_mul_const 1).symm
      _ ≤ ∑ bs : Fin r → ZMod q, (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ *
            ((∑ v : ZMod q, (q : ℝ≥0∞)⁻¹ *
              if true = g b₀ (Function.update bs i₀ v) then 1 else 0) + (q : ℝ≥0∞)⁻¹) :=
          Finset.sum_le_sum fun bs _ => mul_le_mul_of_nonneg_left (hinner b₀ bs) zero_le
      _ = _ + (q : ℝ≥0∞)⁻¹ := by
          simp only [mul_add, Finset.sum_add_distrib, uniform_sum_mul_const]
  have h2 : (∑ b₀ : ZMod q, (q : ℝ≥0∞)⁻¹ * 1) ≤
      ∑ b₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
        ((∑ bs : Fin r → ZMod q, (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ *
          if true = g b₀ bs then 1 else 0) + (q : ℝ≥0∞)⁻¹) :=
    Finset.sum_le_sum fun b₀ _ => mul_le_mul_of_nonneg_left (h1 b₀) zero_le
  dsimp only [g] at h2
  simp only [mul_one, mul_add, Finset.sum_add_distrib] at h2
  rw [hsumInv, ← Finset.sum_mul, hsumInv, one_mul] at h2
  exact h2

private theorem bbsRed_true_goodE_inj {q : ℕ} [Fact q.Prime] (fVal W x shift : ZMod q)
    (hf : fVal ≠ 0) (hW : W ≠ 0) :
    Set.InjOn (fun e₀ : ZMod q => fVal⁻¹ * W * (x + e₀)⁻¹ - shift)
      {e₀ : ZMod q | x + e₀ ≠ 0} := by
  intro e₁ _ e₂ _ heq
  have h1 : fVal⁻¹ * W * (x + e₁)⁻¹ = fVal⁻¹ * W * (x + e₂)⁻¹ := sub_left_inj.mp heq
  have h2 : (x + e₁)⁻¹ = (x + e₂)⁻¹ :=
    mul_left_cancel₀ (mul_ne_zero (inv_ne_zero hf) hW) h1
  exact add_left_cancel (inv_injective h2)

private theorem eval_bbsRedHandler_none (P : DecodablePairingGroupFamily) (r : ℕ)
    (env : BBSRedEnv P.toPairingGroupFamily) (req : Unit × List Bool)
    (st : List (ℕ × List ℕ))
    (hm : decodeMsgVector (P.G₀.order env.base.d) r req.2 = none) :
    ProbComp.eval (bbsRedHandler P r env req st) = PMF.pure ([], st) := by
  have hprime : Fact (P.G₀.order env.base.d).Prime := ⟨P.G₀.prime_order env.base.d⟩
  let q := P.G₀.order env.base.d
  dsimp only [bbsRedHandler]
  cases hnat : natListDecoder.decode req.2 with
  | none => simp only [ProbComp.eval_pure]
  | some mNats =>
    have hbad : ¬(mNats.length = r ∧ mNats.all (· < q) = true) := fun h => by
      rcases (decodeMsgVector_eq_some_iff_natList req.2 mNats).mp ⟨hnat, h⟩ with ⟨m, hm', _⟩
      change decodeMsgVector q r req.2 = none at hm
      rw [hm] at hm'; cases hm'
    have hif : ((mNats.length == r) && mNats.all (· < q)) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_cases hl : mNats.length = r
      · right; rw [← Bool.not_eq_true]; exact fun ha => hbad ⟨hl, ha⟩
      · left; exact hl
    dsimp only; rw [hif]
    simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]

private theorem eval_bbsRedHandler_some (P : DecodablePairingGroupFamily) (r : ℕ)
    (env : BBSRedEnv P.toPairingGroupFamily) (req : Unit × List Bool)
    (st : List (ℕ × List ℕ)) (m : Fin r → ZMod (P.G₀.order env.base.d))
    (hm : decodeMsgVector (P.G₀.order env.base.d) r req.2 = some m) :
    ProbComp.eval (bbsRedHandler P r env req st) =
      (ProbComp.eval (P.G₀.sampleExp env.base.n env.base.d)).map fun sRaw : ℕ =>
        bbsRedHandlerPost P r env st.length (List.ofFn fun i : Fin r => (m i).val) sRaw st := by
  have hprime : Fact (P.G₀.order env.base.d).Prime := ⟨P.G₀.prime_order env.base.d⟩
  have hw := encodeMsgVector_eq_of_decode_eq_some hm
  rcases (decodeMsgVector_eq_some_iff_natList req.2 _).mpr ⟨m, hm, rfl, hw⟩ with
    ⟨hnat, _, hmall⟩
  dsimp only [bbsRedHandler]; rw [hnat]; dsimp only
  have hmlen : (List.ofFn fun i : Fin r => (m i).val).length = r := List.length_ofFn
  rw [hmlen, beq_self_eq_true, Bool.true_and, hmall]
  simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]; rfl

private theorem bbsRedEnv_true_step_ne_eval (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax)
    (bg b₀ w₀ w₁ : ZMod (P.G₀.order d)) (bs wi : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d)) (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0)
    (req : Unit × List Bool) (m : Fin r → ZMod (P.G₀.order d))
    (hm : decodeMsgVector (P.G₀.order d) r req.2 = some m)
    (st : List (ℕ × List ℕ)) (hlen : st.length < qMax) (hneJ : st.length ≠ j₀.val) :
    let q := P.G₀.order d
    let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
    let hf : fVal ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => by
      split_ifs with h
      · exact one_ne_zero
      · exact hGood k h
    let φ (b : ZMod q) := (bbsRedMaskBijection fVal b x hf).symm
    let env := bbsRedEnvOfVecs P r n d qMax x true j₀.val bg (φ bg w₀) b₀ (φ b₀ w₁) bs
      (fun i => φ (bs i) (wi i)) es
    let params := bbsRedKeyParams P d w₀ w₁ wi
    let e := es ⟨st.length, hlen⟩
    let mNats := List.ofFn fun i : Fin r => (m i).val
    ProbComp.eval (bbsRedHandler P r env req st) =
      (ProbComp.eval (P.G₀.sampleExp n d)).map fun sRaw : ℕ =>
        (encSigPayload (P.G₀.encode d (signVal params x m e (sRaw : ZMod q)).A,
            e.val, ((sRaw : ZMod q)).val),
          (e.val, mNats) :: st) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hq : 0 < P.G₀.order d := hprime.elim.pos
  intro q fVal hf φ env params e mNats
  rw [eval_bbsRedHandler_some P r env req st m hm]
  refine congrArg (fun f => (ProbComp.eval (P.G₀.sampleExp n d)).map f) (funext fun sRaw => ?_)
  obtain ⟨h1, _⟩ := bbsRedEnv_true_step_ne_some P r n d x j₀ bg b₀ w₀ w₁ bs wi es hGood m sRaw
    st hlen hneJ
  have hesL := (bbsRedEnvOfVecs_fields P r n d x true j₀.val bg (φ bg w₀) b₀ (φ b₀ w₁) bs
    (fun i => φ (bs i) (wi i)) es).2.2.2.2.2.2
  have hesGet : env.vecs.es.getD st.length 0 = e.val := by
    rw [hesL]; simp [e, List.getD_eq_getElem?_getD, hlen]
  have heNat : modPos q (env.vecs.es.getD st.length 0) = e.val := by
    rw [hesGet, modPos_eq hq, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  have hcondF : (env.pre.b && (st.length == env.vecs.jStar) &&
      (env.vecs.jStar < env.vecs.es.length)) = false := by
    simp [show env.pre.b = true from rfl, show env.vecs.jStar = j₀.val from rfl, hneJ]
  have hcondT : (env.pre.b && (env.vecs.jStar < env.vecs.es.length)) = true := by
    rw [hesL, List.length_ofFn]
    simp [show env.pre.b = true from rfl, show env.vecs.jStar = j₀.val from rfl, j₀.isLt]
  refine Prod.ext h1 ?_
  have heNat' : modPos (P.G₀.order env.base.d) (env.vecs.es.getD st.length 0) = e.val := heNat
  dsimp only [bbsRedHandlerPost]
  rw [hcondF, hcondT, heNat']; rfl

private noncomputable def bbsType2WinE (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    {r qMax : ℕ} (x w₀ w₁ : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d)) (j₀ : Fin qMax) (e₀ : ZMod (P.G₀.order d))
    (res : (List Bool × List Bool) × List (ZMod (P.G₀.order d) × List Bool)) : Bool :=
  let q := P.G₀.order d
  let pkWord := bbsRedKeyPK P d w₀ w₁ x wi
  let ((mW, sW), st') := res
  isMsgVector q r mW && !((st'.map Prod.snd).contains mW) &&
    bbsVectorVerify P d r pkWord mW sW && !(bbsIsType1E q x sW (st'.map Prod.fst)) &&
    (sigPayloadDecoder.decode sW).elim false (fun (_, eNat, _) => decide ((eNat : ZMod q) = e₀)) &&
    decide (∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀)

private theorem ennreal_sum_tsum {α β : Type} (s : Finset α) (f : α → β → ℝ≥0∞) :
    (∑ a ∈ s, ∑' b, f a b) = ∑' b, ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, ih, tsum_add]

private theorem pmf_map_eq_tsum_ite {α : Type} (μ : PMF α) (f : α → Bool) :
    (μ.map f) true = ∑' y, μ y * if true = f y then 1 else 0 := by
  simp only [PMF.map_apply, mul_ite, mul_one, mul_zero]
  exact tsum_congr fun _ => congrArg (fun d => @ite ℝ≥0∞ _ d _ 0) (Subsingleton.elim _ _)

private theorem ennreal_sum2_tsum_swap {α β γ : Type} [Fintype α] [Fintype β]
    (μ : PMF γ) (w₁ : α → ℝ≥0∞) (w₂ : β → ℝ≥0∞) (f : α → β → γ → Bool) :
    (∑ a : α, w₁ a * ∑ b : β, w₂ b * (μ.map (f a b)) true) =
      ∑' y : γ, μ y * ∑ a : α, w₁ a * ∑ b : β, w₂ b * if true = f a b y then 1 else 0 := by
  have h1 : ∀ a : α, w₁ a * ∑ b : β, w₂ b * (μ.map (f a b)) true =
      ∑' y : γ, μ y * (w₁ a * ∑ b : β, w₂ b * if true = f a b y then 1 else 0) := fun a => by
    have hb : ∀ b : β, w₂ b * (μ.map (f a b)) true =
        ∑' y : γ, μ y * (w₂ b * if true = f a b y then 1 else 0) := fun b => by
      rw [pmf_map_eq_tsum_ite, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun y => by rw [mul_left_comm]
    simp_rw [hb, ennreal_sum_tsum, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun y => by rw [← Finset.mul_sum, mul_left_comm]
  simp_rw [h1, ennreal_sum_tsum]
  exact tsum_congr fun y => (Finset.mul_sum _ _ _).symm

private theorem ennreal_tsum_le_sum2_map {α β γ : Type} [Fintype α] [Fintype β]
    (μ : PMF γ) (g : γ → Bool) (w₁ : α → ℝ≥0∞) (w₂ : β → ℝ≥0∞) (c : ℝ≥0∞)
    (f : α → β → γ → Bool)
    (hpt : ∀ y : γ, μ y * (if true = g y then 1 else 0) ≤
      μ y * ((∑ a : α, w₁ a * ∑ b : β, w₂ b * if true = f a b y then 1 else 0) + c)) :
    (μ.map g) true ≤ (∑ a : α, w₁ a * ∑ b : β, w₂ b * (μ.map (f a b)) true) + c := by
  have hts := tsum_le_tsum hpt
  rw [← pmf_map_eq_tsum_ite μ g] at hts
  refine hts.trans_eq ?_
  simp_rw [mul_add]
  rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
    ← ennreal_sum2_tsum_swap μ w₁ w₂ f]

private theorem bbsRed_true_type2_at_j_sum (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r n qMax : ℕ) (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax)
    (w₀ w₁ : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d)) (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0)
    (m : Fin r → ZMod (P.G₀.order d)) (sRaw : ℕ) (e₀ : ZMod (P.G₀.order d)) (hxe₀ : x + e₀ ≠ 0)
    (hesNe : ∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀) (B₀ : ZMod (P.G₀.order d))
    (sig : List Bool) (stNext : List (ZMod (P.G₀.order d) × List Bool))
    (hmemInit : encodeMsgVector m ∈ stNext.map Prod.snd)
    (cont : List Bool → WordOracleComp Unit (List Bool × List Bool)) :
    let q := P.G₀.order d
    let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
    let hf : fVal ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => by
      split_ifs with h
      · exact one_ne_zero
      · exact hGood k h
    let φ (b : ZMod q) := (bbsRedMaskBijection fVal b x hf).symm
    let params := bbsRedKeyParams P d w₀ w₁ wi
    let μ := ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es) (cont sig) stNext
    (μ.map (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true ≤
      (∑ b₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
        ∑ bs : Fin r → ZMod q, (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ *
          (μ.map fun ((mW, sW), _) => qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r
            (bbsRedEnvOfVecs P r n d qMax x true j₀.val
              (B₀ - ((sRaw : ZMod q) * b₀ + ∑ i : Fin r, m i * bs i))
              (φ (B₀ - ((sRaw : ZMod q) * b₀ + ∑ i : Fin r, m i * bs i)) w₀) b₀ (φ b₀ w₁) bs
              (fun i => φ (bs i) (wi i)) es) (mW, sW))) true) +
        (q : ℝ≥0∞)⁻¹ := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q fVal hf φ params μ
  refine ennreal_tsum_le_sum2_map μ (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)
    (fun _ => (q : ℝ≥0∞)⁻¹) (fun _ => (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹)
    (q : ℝ≥0∞)⁻¹ (fun b₀ bs ((mW, sW), _) => qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r
      (bbsRedEnvOfVecs P r n d qMax x true j₀.val
        (B₀ - ((sRaw : ZMod q) * b₀ + ∑ i : Fin r, m i * bs i))
        (φ (B₀ - ((sRaw : ZMod q) * b₀ + ∑ i : Fin r, m i * bs i)) w₀) b₀ (φ b₀ w₁) bs
        (fun i => φ (bs i) (wi i)) es) (mW, sW))) fun ((mW, sW), st') => ?_
  by_cases h0 : μ ((mW, sW), st') = 0
  · simp [h0]
  · by_cases hw : bbsType2WinE P d x w₀ w₁ wi es j₀ e₀ ((mW, sW), st') = true
    · have hmemM : encodeMsgVector m ∈ st'.map Prod.snd :=
        runWith_bbsTapeWord_mem_snd P n d r params x es (cont sig) (encodeMsgVector m) stNext
          hmemInit ((PMF.mem_support_iff μ _).mpr h0)
      have hw0 := hw
      dsimp only [bbsType2WinE] at hw
      simp only [Bool.and_eq_true] at hw
      have hbad := bbsRed_true_post_bad_rem_le P r n d x j₀ w₀ w₁ wi es hGood e₀ hxe₀ hesNe
        m (sRaw : ZMod q) B₀ mW sW st' hw.1.1.1.1.1 hw.1.1.1.1.2
        hmemM hw.1.1.1.2 hw.1.2
      rw [ite_eq_left_iff.mpr (fun h => absurd hw0.symm h), mul_one]
      calc μ ((mW, sW), st') = μ ((mW, sW), st') * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hbad zero_le
    · rw [ite_eq_right_iff.mpr (fun h => absurd h.symm hw), mul_zero]; exact zero_le

private theorem ennreal_tsum_mul_sum1 {ι α : Type} [Fintype α]
    (p : ι → ℝ≥0∞) (w : α → ℝ≥0∞) (f : ι → α → ℝ≥0∞) :
    (∑' i : ι, p i * ∑ a : α, w a * f i a) = ∑ a : α, w a * ∑' i : ι, p i * f i a := by
  have h : ∀ i : ι, p i * ∑ a : α, w a * f i a = ∑ a : α, w a * (p i * f i a) := fun i => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _
  simp_rw [h, ← ennreal_sum_tsum (s := Finset.univ)]
  exact Finset.sum_congr rfl fun a _ => ENNReal.tsum_mul_left

private theorem ennreal_tsum_mul_sum3 {ι α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (p : ι → ℝ≥0∞) (w₁ : α → ℝ≥0∞) (w₂ : β → ℝ≥0∞) (w₃ : γ → ℝ≥0∞)
    (f : ι → α → β → γ → ℝ≥0∞) :
    (∑' i : ι, p i * ∑ a : α, w₁ a * ∑ b : β, w₂ b * ∑ c : γ, w₃ c * f i a b c) =
      ∑ a : α, w₁ a * ∑ b : β, w₂ b * ∑ c : γ, w₃ c * ∑' i : ι, p i * f i a b c := by
  rw [ennreal_tsum_mul_sum1 p w₁]
  refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
  rw [ennreal_tsum_mul_sum1 p w₂]
  refine Finset.sum_congr rfl fun b _ => congrArg _ ?_
  exact ennreal_tsum_mul_sum1 p w₃ (fun i c => f i a b c)

private theorem pmf_map_proj_fst_eq {α₁ α₂ β γ δ : Type} {p : PMF ((α₁ × α₂) × β)}
    {q : PMF ((α₁ × α₂) × γ)} {proj : β → γ} (h : p.map (fun x => (x.1, proj x.2)) = q)
    (f : α₁ × α₂ → δ) :
    (q.map fun ((a, b), _) => f (a, b)) = p.map fun ((a, b), _) => f (a, b) := by
  rw [← h, PMF.map_comp]
  exact congrArg (PMF.map · p) (funext fun ⟨⟨_, _⟩, _⟩ => rfl)

private theorem bbsRed_true_type2_at_j_pt (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r n qMax : ℕ) (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax)
    (w₀ w₁ : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d)) (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0)
    (m : Fin r → ZMod (P.G₀.order d)) (sRaw : ℕ)
    (hW : w₀ + (sRaw : ZMod (P.G₀.order d)) * w₁ + ∑ i : Fin r, m i * wi i ≠ 0)
    (cont : List Bool → WordOracleComp Unit (List Bool × List Bool)) {k : ℕ}
    (hcont : ∀ a, (cont a).IsQueryBounded k) (st : List (ℕ × List ℕ)) (hlen : st.length = j₀.val)
    (hk : st.length + 1 + k ≤ qMax) (e₀ : ZMod (P.G₀.order d)) (hxe₀ : x + e₀ ≠ 0)
    (hesNe : ∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀) :
    let q := P.G₀.order d
    let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
    let hf : fVal ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => by
      split_ifs with h
      · exact one_ne_zero
      · exact hGood k h
    let φ (b : ZMod q) := (bbsRedMaskBijection fVal b x hf).symm
    let params := bbsRedKeyParams P d w₀ w₁ wi
    let W := w₀ + (sRaw : ZMod q) * w₁ + ∑ i : Fin r, m i * wi i
    let B₀ := fVal⁻¹ * W * (x + e₀)⁻¹
    let sig := encSigPayload (P.G₀.encode d (signVal params x m e₀ (sRaw : ZMod q)).A,
      e₀.val, (sRaw : ZMod q).val)
    let stNext := (e₀, encodeMsgVector m) :: bbsStateProj q st
    ((ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x (Function.update es j₀ e₀))
      (cont sig) stNext).map (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true ≤
      (∑ b₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
        ∑ bs : Fin r → ZMod q, (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ *
          let bg := B₀ - ((sRaw : ZMod q) * b₀ + ∑ i : Fin r, m i * bs i)
          let env := bbsRedEnvOfVecs P r n d qMax x true j₀.val bg (φ bg w₀) b₀ (φ b₀ w₁) bs
            (fun i => φ (bs i) (wi i)) es
          let res := bbsRedHandlerPost P r env st.length (List.ofFn fun i : Fin r => (m i).val)
            sRaw st
          ((ProbOracleComp.runWith
            (fun req s => ProbComp.eval (bbsRedHandler P r env req s))
            (cont res.1) res.2).map fun ((mW, sW), _) =>
              qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env (mW, sW))) true) +
        (q : ℝ≥0∞)⁻¹ := by
  intro q fVal hf φ params W B₀ sig stNext
  have hμ_eq : ProbOracleComp.runWith
      (bbsTapeWordOracle P n d r params x (Function.update es j₀ e₀)) (cont sig) stNext =
      ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es) (cont sig) stNext :=
    bbsTapeWord_runWith_gt_update P n d r params x es j₀ e₀ (cont sig) stNext
      (by simp [stNext, bbsStateProj, hlen])
  rw [hμ_eq]
  have hsum := bbsRed_true_type2_at_j_sum P d r n qMax x j₀ w₀ w₁ wi es hGood m sRaw e₀ hxe₀
    hesNe B₀ sig stNext (by simp [stNext]) cont
  refine hsum.trans_eq (congrArg (· + (q : ℝ≥0∞)⁻¹) ?_)
  refine Finset.sum_congr rfl fun b₀ _ => congrArg _ (Finset.sum_congr rfl fun bs _ => ?_)
  congr 1
  let bg := B₀ - ((sRaw : ZMod q) * b₀ + ∑ i : Fin r, m i * bs i)
  let env := bbsRedEnvOfVecs P r n d qMax x true j₀.val bg (φ bg w₀) b₀ (φ b₀ w₁) bs
    (fun i => φ (bs i) (wi i)) es
  let res := bbsRedHandlerPost P r env st.length (List.ofFn fun i : Fin r => (m i).val) sRaw st
  obtain ⟨hsig, hst, hlen2⟩ := bbsRedEnv_true_step_eq P r n d x j₀ b₀ w₀ w₁ bs wi es hGood m sRaw
    e₀ hxe₀ hW st hlen
  have hrw := bbsRedEnv_true_gt_runWith P r n d x j₀ bg b₀ w₀ w₁ bs wi es hGood
    (hcont res.1) res.2 (hlen2 ▸ by omega) (hlen2 ▸ hk)
  dsimp only at hsig hst hrw
  have hrw2 : (ProbOracleComp.runWith
      (fun req s => ProbComp.eval (bbsRedHandler P r env req s)) (cont res.1) res.2).map
      (fun x => (x.1, bbsStateProj q x.2)) =
      ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es) (cont sig) stNext := by
    rw [hsig, hst] at hrw; rw [hsig]; exact hrw
  exact congrArg (· true) (pmf_map_proj_fst_eq hrw2
    (fun p => qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env p)))

private theorem bbsRed_true_inj_sum_le {q : ℕ} [Fact q.Prime] (fVal W x : ZMod q)
    (hf : fVal ≠ 0) (hW : W ≠ 0) (goodE : Finset (ZMod q))
    (hgood : ∀ e₀ ∈ goodE, x + e₀ ≠ 0) (shift : ZMod q) (F : ZMod q → ℝ≥0∞) :
    (∑ e₀ ∈ goodE, (q : ℝ≥0∞)⁻¹ * F (fVal⁻¹ * W * (x + e₀)⁻¹ - shift)) ≤
      ∑ bg : ZMod q, (q : ℝ≥0∞)⁻¹ * F bg := by
  let fn : ZMod q → ZMod q := fun e₀ => fVal⁻¹ * W * (x + e₀)⁻¹ - shift
  have hinj : Set.InjOn fn (goodE : Set (ZMod q)) := fun e₁ h₁ e₂ h₂ heq =>
    bbsRed_true_goodE_inj fVal W x shift hf hW (hgood e₁ h₁) (hgood e₂ h₂) heq
  calc (∑ e₀ ∈ goodE, (q : ℝ≥0∞)⁻¹ * F (fn e₀))
      = ∑ bg ∈ goodE.image fn, (q : ℝ≥0∞)⁻¹ * F bg :=
        (Finset.sum_image (f := fun bg => (q : ℝ≥0∞)⁻¹ * F bg) fun e₁ h₁ e₂ h₂ heq =>
          hinj h₁ h₂ heq).symm
    _ ≤ ∑ bg : ZMod q, (q : ℝ≥0∞)⁻¹ * F bg := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem bbsRed_true_type2_at_j_sRaw_le (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r n qMax : ℕ) (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax)
    (w₀ w₁ : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d)) (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0)
    (m : Fin r → ZMod (P.G₀.order d)) (sRaw : ℕ)
    (hW : w₀ + (sRaw : ZMod (P.G₀.order d)) * w₁ + ∑ i : Fin r, m i * wi i ≠ 0)
    (cont : List Bool → WordOracleComp Unit (List Bool × List Bool)) {k : ℕ}
    (hcont : ∀ a, (cont a).IsQueryBounded k) (st : List (ℕ × List ℕ)) (hlen : st.length = j₀.val)
    (hk : st.length + 1 + k ≤ qMax) :
    let q := P.G₀.order d
    let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
    let hf : fVal ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => by
      split_ifs with h
      · exact one_ne_zero
      · exact hGood k h
    let φ (b : ZMod q) := (bbsRedMaskBijection fVal b x hf).symm
    let params := bbsRedKeyParams P d w₀ w₁ wi
    (∑ e₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
      if x + e₀ ≠ 0 ∧ ∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀ then
        let sig := encSigPayload (P.G₀.encode d (signVal params x m e₀ (sRaw : ZMod q)).A,
          e₀.val, (sRaw : ZMod q).val)
        let stNext := (e₀, encodeMsgVector m) :: bbsStateProj q st
        ((ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x (Function.update es j₀ e₀))
          (cont sig) stNext).map (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true
      else 0) ≤
      (∑ b₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
        ∑ bs : Fin r → ZMod q, (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ *
          ∑ bg : ZMod q, (q : ℝ≥0∞)⁻¹ *
            let env := bbsRedEnvOfVecs P r n d qMax x true j₀.val bg (φ bg w₀) b₀ (φ b₀ w₁) bs
              (fun i => φ (bs i) (wi i)) es
            let res := bbsRedHandlerPost P r env st.length (List.ofFn fun i : Fin r => (m i).val)
              sRaw st
            ((ProbOracleComp.runWith
              (fun req s => ProbComp.eval (bbsRedHandler P r env req s))
              (cont res.1) res.2).map fun ((mW, sW), _) =>
                qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env (mW, sW))) true) +
        (q : ℝ≥0∞)⁻¹ := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q fVal hf φ params
  let W := w₀ + (sRaw : ZMod q) * w₁ + ∑ i : Fin r, m i * wi i
  let goodE : Finset (ZMod q) :=
    Finset.univ.filter fun e₀ : ZMod q => x + e₀ ≠ 0 ∧ ∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀
  let termR (b₀ : ZMod q) (bs : Fin r → ZMod q) (bg : ZMod q) : ℝ≥0∞ :=
    let env := bbsRedEnvOfVecs P r n d qMax x true j₀.val bg (φ bg w₀) b₀ (φ b₀ w₁) bs
      (fun i => φ (bs i) (wi i)) es
    let res := bbsRedHandlerPost P r env st.length (List.ofFn fun i : Fin r => (m i).val)
      sRaw st
    ((ProbOracleComp.runWith
      (fun req s => ProbComp.eval (bbsRedHandler P r env req s))
      (cont res.1) res.2).map fun ((mW, sW), _) =>
        qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env (mW, sW))) true
  have hLHS_filt : (∑ e₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
      if x + e₀ ≠ 0 ∧ ∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀ then
        ((ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x (Function.update es j₀ e₀))
          (cont (encSigPayload (P.G₀.encode d (signVal params x m e₀ (sRaw : ZMod q)).A,
            e₀.val, (sRaw : ZMod q).val)))
          ((e₀, encodeMsgVector m) :: bbsStateProj q st)).map
          (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true else 0) =
      ∑ e₀ ∈ goodE, (q : ℝ≥0∞)⁻¹ *
        ((ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x (Function.update es j₀ e₀))
          (cont (encSigPayload (P.G₀.encode d (signVal params x m e₀ (sRaw : ZMod q)).A,
            e₀.val, (sRaw : ZMod q).val)))
          ((e₀, encodeMsgVector m) :: bbsStateProj q st)).map
          (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true := by
    dsimp only [goodE]; rw [Finset.sum_filter]; simp only [mul_ite, mul_zero]
  have hpt : ∀ e₀ ∈ goodE, (q : ℝ≥0∞)⁻¹ *
      ((ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x (Function.update es j₀ e₀))
        (cont (encSigPayload (P.G₀.encode d (signVal params x m e₀ (sRaw : ZMod q)).A,
          e₀.val, (sRaw : ZMod q).val)))
        ((e₀, encodeMsgVector m) :: bbsStateProj q st)).map
        (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true ≤
      (∑ b₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
        ∑ bs : Fin r → ZMod q, (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ *
          ((q : ℝ≥0∞)⁻¹ *
            termR b₀ bs (fVal⁻¹ * W * (x + e₀)⁻¹ -
              ((sRaw : ZMod q) * b₀ + ∑ i : Fin r, m i * bs i)))) +
        (q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹ := fun e₀ he => by
    have hmem := (Finset.mem_filter.mp he).2
    have hle := bbsRed_true_type2_at_j_pt P d r n qMax x j₀ w₀ w₁ wi es hGood m sRaw hW cont
      hcont st hlen hk e₀ hmem.1 hmem.2
    have hmul := mul_le_mul_of_nonneg_left hle (zero_le : (0 : ℝ≥0∞) ≤ (q : ℝ≥0∞)⁻¹)
    rw [mul_add, Finset.mul_sum] at hmul
    refine hmul.trans_eq (congrArg (· + (q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹) ?_)
    refine Finset.sum_congr rfl fun b₀ _ => congrArg ((q : ℝ≥0∞)⁻¹ * ·) ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun bs _ => ?_
    rw [mul_left_comm (q : ℝ≥0∞)⁻¹]
  have hsumInv : (∑ _e₀ : ZMod q, (q : ℝ≥0∞)⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hprime.elim.ne_zero)
      (ENNReal.natCast_ne_top _)
  have hsum := Finset.sum_le_sum hpt
  rw [← hLHS_filt] at hsum
  refine hsum.trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := goodE)]
  refine add_le_add ?_ ?_
  · refine Finset.sum_le_sum fun b₀ _ => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [Finset.sum_comm (s := goodE)]
    refine Finset.sum_le_sum fun bs _ => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    exact bbsRed_true_inj_sum_le fVal W x hf hW goodE
      (fun e₀ he => (Finset.mem_filter.mp he).2.1) _ (termR b₀ bs)
  · calc (∑ _e₀ ∈ goodE, (q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹)
        ≤ ∑ _e₀ : ZMod q, (q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹ :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = (q : ℝ≥0∞)⁻¹ := by rw [← Finset.sum_mul, hsumInv, one_mul]

private theorem bbsRed_true_step_at_j_tape_le (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r n qMax : ℕ) (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax)
    (w₀ w₁ : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d)) (extQ : Unit × List Bool)
    (m : Fin r → ZMod (P.G₀.order d)) (hm : decodeMsgVector (P.G₀.order d) r extQ.2 = some m)
    (cont : List Bool → WordOracleComp Unit (List Bool × List Bool))
    (st : List (ℕ × List ℕ)) (hlen : st.length = j₀.val) (e₀ : ZMod (P.G₀.order d)) :
    let q := P.G₀.order d
    let params := bbsRedKeyParams P d w₀ w₁ wi
    (((bbsTapeWordOracle P n d r params x (Function.update es j₀ e₀) extQ
        (bbsStateProj q st)).bind fun (a, s₁) =>
      ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x (Function.update es j₀ e₀))
        (cont a) s₁).map (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true ≤
      ∑' sRaw : ℕ, (ProbComp.eval (P.G₀.sampleExp n d)) sRaw *
        if x + e₀ ≠ 0 ∧ ∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀ then
          let sig := encSigPayload (P.G₀.encode d (signVal params x m e₀ (sRaw : ZMod q)).A,
            e₀.val, (sRaw : ZMod q).val)
          let stNext := (e₀, encodeMsgVector m) :: bbsStateProj q st
          ((ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x (Function.update es j₀ e₀))
            (cont sig) stNext).map (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true
        else 0 := by
  intro q params
  have hw := encodeMsgVector_eq_of_decode_eq_some hm
  have hstlen : (bbsStateProj q st).length < qMax := by simp [bbsStateProj, hlen, j₀.isLt]
  have hidx : (⟨(bbsStateProj q st).length, hstlen⟩ : Fin qMax) = j₀ :=
    Fin.ext (by simp [bbsStateProj, hlen])
  dsimp only [bbsTapeWordOracle]; rw [hm]
  simp only [hstlen, ↓reduceDIte, hidx, Function.update_self, PMF.bind_map, Function.comp_def,
    PMF.map_bind, PMF.bind_apply]
  refine tsum_le_tsum fun sRaw => mul_le_mul_of_nonneg_left ?_ zero_le
  by_cases hgood : x + e₀ ≠ 0 ∧ ∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀
  · rw [ite_eq_left_iff.mpr (fun h => absurd hgood h),
      ite_eq_right_iff.mpr (fun h => absurd h hgood.1), hw]
  · simp only [hgood, ↓reduceIte, nonpos_iff_eq_zero]
    by_cases h0 : x + e₀ = 0
    · simp only [h0, ↓reduceIte, PMF.map_apply, tsum_eq_zero_iff]
      intro ⟨⟨mW, sW⟩, st'⟩; split_ifs with hwin <;> try simp
      have hfalse : bbsType2WinE P d x w₀ w₁ wi es j₀ e₀ ((mW, sW), st') = false := by
        dsimp only [bbsType2WinE, bbsIsType1E]
        cases hd : sigPayloadDecoder.decode sW with
        | none => simp
        | some p =>
          by_cases he : (p.2.1 : ZMod q) = e₀
          · simp [he, h0]
          · simp [he]
      exact absurd hwin.symm (by rw [hfalse]; exact Bool.false_ne_true)
    · have hne : ¬∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀ := fun h => hgood ⟨h0, h⟩
      have hf0 : ∀ y, bbsType2WinE P d x w₀ w₁ wi es j₀ e₀ y = false := fun _ => by
        dsimp only [bbsType2WinE]; simp [hne]
      split_ifs <;> simp [PMF.map_apply, hf0]

private theorem bbsRed_true_type2_step_at_j_sRaw_pt (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax)
    (w₀ w₁ : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d)) (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0)
    (m : Fin r → ZMod (P.G₀.order d))
    (cont : List Bool → WordOracleComp Unit (List Bool × List Bool)) {k : ℕ}
    (hcont : ∀ a, (cont a).IsQueryBounded k) (st : List (ℕ × List ℕ)) (hlen : st.length = j₀.val)
    (hk : st.length + 1 + k ≤ qMax) (sRaw : ℕ) :
    let q := P.G₀.order d
    let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
    let hf : fVal ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => by
      split_ifs with h
      · exact one_ne_zero
      · exact hGood k h
    let φ (b : ZMod q) := (bbsRedMaskBijection fVal b x hf).symm
    let params := bbsRedKeyParams P d w₀ w₁ wi
    (∑ e₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
      if x + e₀ ≠ 0 ∧ ∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀ then
        let sig := encSigPayload (P.G₀.encode d (signVal params x m e₀ (sRaw : ZMod q)).A,
          e₀.val, (sRaw : ZMod q).val)
        let stNext := (e₀, encodeMsgVector m) :: bbsStateProj q st
        ((ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x (Function.update es j₀ e₀))
          (cont sig) stNext).map (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true
      else 0) ≤
      (∑ b₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
        ∑ bs : Fin r → ZMod q, (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ *
          ∑ bg : ZMod q, (q : ℝ≥0∞)⁻¹ *
            let env := bbsRedEnvOfVecs P r n d qMax x true j₀.val bg (φ bg w₀) b₀ (φ b₀ w₁) bs
              (fun i => φ (bs i) (wi i)) es
            let res := bbsRedHandlerPost P r env st.length (List.ofFn fun i : Fin r => (m i).val)
              sRaw st
            ((ProbOracleComp.runWith
              (fun req s => ProbComp.eval (bbsRedHandler P r env req s))
              (cont res.1) res.2).map fun ((mW, sW), _) =>
                qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env (mW, sW))) true) +
        (q : ℝ≥0∞)⁻¹ +
        if w₀ + (sRaw : ZMod q) * w₁ + ∑ i : Fin r, m i * wi i = 0 then (1 : ℝ≥0∞) else 0 := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q fVal hf φ params
  have hsumInv : (∑ _e₀ : ZMod q, (q : ℝ≥0∞)⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hprime.elim.ne_zero)
      (ENNReal.natCast_ne_top _)
  by_cases hW : w₀ + (sRaw : ZMod q) * w₁ + ∑ i : Fin r, m i * wi i = 0
  · rw [ite_eq_left_iff.mpr (fun h => absurd hW h)]
    have hle1 : (∑ e₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
        if x + e₀ ≠ 0 ∧ ∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀ then
          let sig := encSigPayload (P.G₀.encode d (signVal params x m e₀ (sRaw : ZMod q)).A,
            e₀.val, (sRaw : ZMod q).val)
          let stNext := (e₀, encodeMsgVector m) :: bbsStateProj q st
          ((ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x (Function.update es j₀ e₀))
            (cont sig) stNext).map (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true
        else 0) ≤ 1 := by
      calc (∑ e₀ : ZMod q, (q : ℝ≥0∞)⁻¹ * _)
          ≤ ∑ _e₀ : ZMod q, (q : ℝ≥0∞)⁻¹ * 1 := by
            refine Finset.sum_le_sum fun e₀ _ => mul_le_mul_of_nonneg_left ?_ zero_le
            split_ifs
            · exact PMF.coe_le_one _ true
            · exact zero_le
        _ = 1 := by simp only [mul_one, hsumInv]
    exact hle1.trans le_add_self
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hW), add_zero]
    exact bbsRed_true_type2_at_j_sRaw_le P d r n qMax x j₀ w₀ w₁ wi es hGood m sRaw hW
      cont hcont st hlen hk

private theorem bbsRed_true_type2_step_at_j (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r n qMax : ℕ) (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax)
    (w₀ w₁ : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d)) (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0)
    (hw₁ : w₁ ≠ 0) (extQ : Unit × List Bool) (m : Fin r → ZMod (P.G₀.order d))
    (hm : decodeMsgVector (P.G₀.order d) r extQ.2 = some m)
    (cont : List Bool → WordOracleComp Unit (List Bool × List Bool)) {k : ℕ}
    (hcont : ∀ a, (cont a).IsQueryBounded k) (st : List (ℕ × List ℕ)) (hlen : st.length = j₀.val)
    (hk : st.length + 1 + k ≤ qMax) :
    let q := P.G₀.order d
    let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
    let hf : fVal ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => by
      split_ifs with h
      · exact one_ne_zero
      · exact hGood k h
    let φ (b : ZMod q) := (bbsRedMaskBijection fVal b x hf).symm
    let params := bbsRedKeyParams P d w₀ w₁ wi
    (∑ e₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
      (((bbsTapeWordOracle P n d r params x (Function.update es j₀ e₀) extQ
          (bbsStateProj q st)).bind fun (a, s₁) =>
        ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x (Function.update es j₀ e₀))
          (cont a) s₁).map (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true) ≤
      (∑ b₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
        ∑ bs : Fin r → ZMod q, (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ *
          ∑ bg : ZMod q, (q : ℝ≥0∞)⁻¹ *
            let env := bbsRedEnvOfVecs P r n d qMax x true j₀.val bg (φ bg w₀) b₀ (φ b₀ w₁) bs
              (fun i => φ (bs i) (wi i)) es
            (((ProbComp.eval (bbsRedHandler P r env extQ st)).bind fun (a, s₁) =>
              ProbOracleComp.runWith
                (fun req s => ProbComp.eval (bbsRedHandler P r env req s))
                (cont a) s₁).map fun ((mW, sW), _) =>
                  qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env (mW, sW))) true) +
        (2 * (q : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  intro q fVal hf φ params
  let gTape (e₀ : ZMod q) (sRaw : ℕ) : ℝ≥0∞ :=
    if x + e₀ ≠ 0 ∧ ∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀ then
      let sig := encSigPayload (P.G₀.encode d (signVal params x m e₀ (sRaw : ZMod q)).A,
        e₀.val, (sRaw : ZMod q).val)
      let stNext := (e₀, encodeMsgVector m) :: bbsStateProj q st
      ((ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x (Function.update es j₀ e₀))
        (cont sig) stNext).map (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true
    else 0
  have hW_bound : (∑' sRaw : ℕ, (ProbComp.eval (P.G₀.sampleExp n d)) sRaw *
      if w₀ + (sRaw : ZMod q) * w₁ + ∑ i : Fin r, m i * wi i = 0 then (1 : ℝ≥0∞) else 0) ≤
      (q : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    have hb := bbsRed_true_W_zero_le P n d w₀ w₁ wi m hw₁
    dsimp only at hb
    rw [pmf_map_eq_tsum_ite] at hb
    refine (tsum_le_tsum fun sRaw => mul_le_mul_of_nonneg_left ?_ zero_le).trans hb
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (decide_eq_true h1).symm h2
    · exact zero_le
    · exact zero_le
  let termR (sRaw : ℕ) (b₀ : ZMod q) (bs : Fin r → ZMod q) (bg : ZMod q) : ℝ≥0∞ :=
    let env := bbsRedEnvOfVecs P r n d qMax x true j₀.val bg (φ bg w₀) b₀ (φ b₀ w₁) bs
      (fun i => φ (bs i) (wi i)) es
    let res := bbsRedHandlerPost P r env st.length (List.ofFn fun i : Fin r => (m i).val)
      sRaw st
    ((ProbOracleComp.runWith
      (fun req s => ProbComp.eval (bbsRedHandler P r env req s))
      (cont res.1) res.2).map fun ((mW, sW), _) =>
        qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env (mW, sW))) true
  calc (∑ e₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
          (((bbsTapeWordOracle P n d r params x (Function.update es j₀ e₀) extQ
              (bbsStateProj q st)).bind fun (a, s₁) =>
            ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x (Function.update es j₀ e₀))
              (cont a) s₁).map (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true)
      ≤ ∑ e₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
          ∑' sRaw : ℕ, (ProbComp.eval (P.G₀.sampleExp n d)) sRaw * gTape e₀ sRaw :=
        Finset.sum_le_sum fun e₀ _ => mul_le_mul_of_nonneg_left
          (bbsRed_true_step_at_j_tape_le P d r n qMax x j₀ w₀ w₁ wi es extQ m hm cont st hlen
            e₀) zero_le
    _ = ∑' sRaw : ℕ, (ProbComp.eval (P.G₀.sampleExp n d)) sRaw *
          ∑ e₀ : ZMod q, (q : ℝ≥0∞)⁻¹ * gTape e₀ sRaw := by
        simp only [← ENNReal.tsum_mul_left, ennreal_sum_tsum]
        exact tsum_congr fun sRaw => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun e₀ _ => mul_left_comm _ _ _
    _ ≤ ∑' sRaw : ℕ, (ProbComp.eval (P.G₀.sampleExp n d)) sRaw *
          ((∑ b₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
            ∑ bs : Fin r → ZMod q, (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ *
              ∑ bg : ZMod q, (q : ℝ≥0∞)⁻¹ * termR sRaw b₀ bs bg) +
            (q : ℝ≥0∞)⁻¹ +
            if w₀ + (sRaw : ZMod q) * w₁ + ∑ i : Fin r, m i * wi i = 0 then 1 else 0) :=
        tsum_le_tsum fun sRaw => mul_le_mul_of_nonneg_left
          (bbsRed_true_type2_step_at_j_sRaw_pt P d r n qMax x j₀ w₀ w₁ wi es hGood m cont
            hcont st hlen hk sRaw) zero_le
    _ ≤ (∑ b₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
          ∑ bs : Fin r → ZMod q, (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ *
            ∑ bg : ZMod q, (q : ℝ≥0∞)⁻¹ *
              ∑' sRaw : ℕ, (ProbComp.eval (P.G₀.sampleExp n d)) sRaw * termR sRaw b₀ bs bg) +
          (2 * (q : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
        simp_rw [mul_add]
        rw [tsum_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        rw [ennreal_tsum_mul_sum3 (ProbComp.eval (P.G₀.sampleExp n d))
          (fun _ : ZMod q => (q : ℝ≥0∞)⁻¹)
          (fun _ : Fin r → ZMod q => (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹)
          (fun _ : ZMod q => (q : ℝ≥0∞)⁻¹) termR]
        calc _ + (q : ℝ≥0∞)⁻¹ + _
            ≤ _ + (q : ℝ≥0∞)⁻¹ + ((q : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) :=
              add_le_add le_rfl hW_bound
          _ = _ + (2 * (q : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
              rw [add_assoc _ (q : ℝ≥0∞)⁻¹, ← add_assoc (q : ℝ≥0∞)⁻¹ (q : ℝ≥0∞)⁻¹, ← two_mul]
    _ = _ := by
        congr 1
        refine Finset.sum_congr rfl fun b₀ _ => congrArg _ (Finset.sum_congr rfl fun bs _ =>
          congrArg _ (Finset.sum_congr rfl fun bg _ => congrArg _ ?_))
        dsimp only [termR]
        rw [eval_bbsRedHandler_some P r _ extQ st m hm, PMF.bind_map, PMF.map_bind,
          PMF.bind_apply]; rfl

private theorem prod_ite_one_ne_zero {q Q : ℕ} [Fact q.Prime] (j₀ : Fin Q) (x : ZMod q)
    (es : Fin Q → ZMod q) (hGood : ∀ k : Fin Q, k ≠ j₀ → x + es k ≠ 0) :
    (∏ k : Fin Q, if k = j₀ then (1 : ZMod q) else x + es k) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun k _ => by
    by_cases h : k = j₀
    · simp [h]
    · simp [h, hGood k h]

private theorem bbsRed_true_type2_step_none (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r n qMax : ℕ) (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax)
    (w₀ w₁ : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d)) (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0)
    (extQ : Unit × List Bool) (hm : decodeMsgVector (P.G₀.order d) r extQ.2 = none)
    (cont : List Bool → WordOracleComp Unit (List Bool × List Bool))
    (st : List (ℕ × List ℕ))
    (ih : (∑ e₀ : ZMod (P.G₀.order d), (P.G₀.order d : ℝ≥0∞)⁻¹ *
        ((ProbOracleComp.runWith (bbsTapeWordOracle P n d r (bbsRedKeyParams P d w₀ w₁ wi) x
          (Function.update es j₀ e₀)) (cont []) (bbsStateProj (P.G₀.order d) st)).map
          (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true) ≤
      (∑ b₀ : ZMod (P.G₀.order d), (P.G₀.order d : ℝ≥0∞)⁻¹ *
        ∑ bs : Fin r → ZMod (P.G₀.order d),
          (↑(Fintype.card (Fin r → ZMod (P.G₀.order d))) : ℝ≥0∞)⁻¹ *
          ∑ bg : ZMod (P.G₀.order d), (P.G₀.order d : ℝ≥0∞)⁻¹ *
            let fVal : ZMod (P.G₀.order d) := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
            let hf : fVal ≠ 0 := prod_ite_one_ne_zero j₀ x es hGood
            let φ (b : ZMod (P.G₀.order d)) := (bbsRedMaskBijection fVal b x hf).symm
            let env := bbsRedEnvOfVecs P r n d qMax x true j₀.val bg (φ bg w₀) b₀ (φ b₀ w₁) bs
              (fun i => φ (bs i) (wi i)) es
            ((ProbOracleComp.runWith
              (fun req s => ProbComp.eval (bbsRedHandler P r env req s)) (cont []) st).map
              fun ((mW, sW), _) =>
                qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env (mW, sW))) true) +
        (2 * (P.G₀.order d : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞))) :
    let q := P.G₀.order d
    let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
    let hf : fVal ≠ 0 := prod_ite_one_ne_zero j₀ x es hGood
    let φ (b : ZMod q) := (bbsRedMaskBijection fVal b x hf).symm
    let params := bbsRedKeyParams P d w₀ w₁ wi
    (∑ e₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
      (((bbsTapeWordOracle P n d r params x (Function.update es j₀ e₀) extQ
          (bbsStateProj q st)).bind fun (a, s₁) =>
        ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x (Function.update es j₀ e₀))
          (cont a) s₁).map (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true) ≤
      (∑ b₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
        ∑ bs : Fin r → ZMod q, (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ *
          ∑ bg : ZMod q, (q : ℝ≥0∞)⁻¹ *
            let env := bbsRedEnvOfVecs P r n d qMax x true j₀.val bg (φ bg w₀) b₀ (φ b₀ w₁) bs
              (fun i => φ (bs i) (wi i)) es
            (((ProbComp.eval (bbsRedHandler P r env extQ st)).bind fun (a, s₁) =>
              ProbOracleComp.runWith
                (fun req s => ProbComp.eval (bbsRedHandler P r env req s))
                (cont a) s₁).map fun ((mW, sW), _) =>
                  qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env (mW, sW))) true) +
        (2 * (q : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  intro q fVal hf φ params
  have hL : ∀ e₀ : ZMod q,
      (((bbsTapeWordOracle P n d r params x (Function.update es j₀ e₀) extQ
          (bbsStateProj q st)).bind fun (a, s₁) =>
        ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x (Function.update es j₀ e₀))
          (cont a) s₁).map (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true =
      ((ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x (Function.update es j₀ e₀))
        (cont []) (bbsStateProj q st)).map (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true :=
    fun e₀ => by dsimp only [bbsTapeWordOracle]; rw [hm, PMF.pure_bind]
  have hR : ∀ b₀ bs bg,
      let env := bbsRedEnvOfVecs P r n d qMax x true j₀.val bg (φ bg w₀) b₀ (φ b₀ w₁) bs
        (fun i => φ (bs i) (wi i)) es
      (((ProbComp.eval (bbsRedHandler P r env extQ st)).bind fun (a, s₁) =>
        ProbOracleComp.runWith
          (fun req s => ProbComp.eval (bbsRedHandler P r env req s))
          (cont a) s₁).map fun ((mW, sW), _) =>
            qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env (mW, sW))) true =
      ((ProbOracleComp.runWith
        (fun req s => ProbComp.eval (bbsRedHandler P r env req s)) (cont []) st).map
        fun ((mW, sW), _) =>
          qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env (mW, sW))) true :=
    fun b₀ bs bg => by
      dsimp only
      rw [eval_bbsRedHandler_none P r _ extQ st hm, PMF.pure_bind]
  simp_rw [hL, hR]; exact ih

private theorem bbsRed_true_type2_step_lt (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r n qMax : ℕ) (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax)
    (w₀ w₁ : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d)) (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0)
    (extQ : Unit × List Bool) (m : Fin r → ZMod (P.G₀.order d))
    (hm : decodeMsgVector (P.G₀.order d) r extQ.2 = some m)
    (cont : List Bool → WordOracleComp Unit (List Bool × List Bool))
    (st : List (ℕ × List ℕ)) (hlt : st.length < j₀.val)
    (ih : ∀ sRaw : ℕ,
      let q := P.G₀.order d
      let hlen : st.length < qMax := hlt.trans j₀.isLt
      let e := es ⟨st.length, hlen⟩
      let sig := encSigPayload (P.G₀.encode d (signVal (bbsRedKeyParams P d w₀ w₁ wi) x m e
        (sRaw : ZMod q)).A, e.val, (sRaw : ZMod q).val)
      let st1 := (e.val, List.ofFn fun i : Fin r => (m i).val) :: st
      (∑ e₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
        ((ProbOracleComp.runWith (bbsTapeWordOracle P n d r (bbsRedKeyParams P d w₀ w₁ wi) x
          (Function.update es j₀ e₀)) (cont sig) (bbsStateProj q st1)).map
          (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true) ≤
      (∑ b₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
        ∑ bs : Fin r → ZMod q, (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ *
          ∑ bg : ZMod q, (q : ℝ≥0∞)⁻¹ *
            let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
            let hf : fVal ≠ 0 := prod_ite_one_ne_zero j₀ x es hGood
            let φ (b : ZMod q) := (bbsRedMaskBijection fVal b x hf).symm
            let env := bbsRedEnvOfVecs P r n d qMax x true j₀.val bg (φ bg w₀) b₀ (φ b₀ w₁) bs
              (fun i => φ (bs i) (wi i)) es
            ((ProbOracleComp.runWith
              (fun req s => ProbComp.eval (bbsRedHandler P r env req s)) (cont sig) st1).map
              fun ((mW, sW), _) =>
                qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env (mW, sW))) true) +
        (2 * (q : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞))) :
    let q := P.G₀.order d
    let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
    let hf : fVal ≠ 0 := prod_ite_one_ne_zero j₀ x es hGood
    let φ (b : ZMod q) := (bbsRedMaskBijection fVal b x hf).symm
    let params := bbsRedKeyParams P d w₀ w₁ wi
    (∑ e₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
      (((bbsTapeWordOracle P n d r params x (Function.update es j₀ e₀) extQ
          (bbsStateProj q st)).bind fun (a, s₁) =>
        ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x (Function.update es j₀ e₀))
          (cont a) s₁).map (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true) ≤
      (∑ b₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
        ∑ bs : Fin r → ZMod q, (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ *
          ∑ bg : ZMod q, (q : ℝ≥0∞)⁻¹ *
            let env := bbsRedEnvOfVecs P r n d qMax x true j₀.val bg (φ bg w₀) b₀ (φ b₀ w₁) bs
              (fun i => φ (bs i) (wi i)) es
            (((ProbComp.eval (bbsRedHandler P r env extQ st)).bind fun (a, s₁) =>
              ProbOracleComp.runWith
                (fun req s => ProbComp.eval (bbsRedHandler P r env req s))
                (cont a) s₁).map fun ((mW, sW), _) =>
                  qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env (mW, sW))) true) +
        (2 * (q : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have : NeZero (P.G₀.order d) := ⟨hprime.elim.ne_zero⟩
  intro q fVal hf φ params
  have hlen : st.length < qMax := hlt.trans j₀.isLt
  have hneJ : st.length ≠ j₀.val := Nat.ne_of_lt hlt
  let e := es ⟨st.length, hlen⟩
  let mNats := List.ofFn fun i : Fin r => (m i).val
  let st1 := (e.val, mNats) :: st
  have hst1Proj : (e, encodeMsgVector m) :: bbsStateProj q st = bbsStateProj q st1 := by
    simp only [st1, bbsStateProj, List.map_cons, ZMod.natCast_zmod_val]; rfl
  have hstlen : (bbsStateProj q st).length < qMax := by simp [bbsStateProj, hlen]
  have hneIdx : (⟨(bbsStateProj q st).length, hstlen⟩ : Fin qMax) ≠ j₀ :=
    fun h => hneJ (by simpa [bbsStateProj] using congrArg Fin.val h)
  have heNZ : x + e ≠ 0 := hGood ⟨st.length, hlen⟩ (fun h => hneJ (congrArg Fin.val h))
  have hw := encodeMsgVector_eq_of_decode_eq_some hm
  have hL : ∀ e₀ : ZMod q,
      (((bbsTapeWordOracle P n d r params x (Function.update es j₀ e₀) extQ
          (bbsStateProj q st)).bind fun (a, s₁) =>
        ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x (Function.update es j₀ e₀))
          (cont a) s₁).map (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true =
      ∑' sRaw : ℕ, (ProbComp.eval (P.G₀.sampleExp n d)) sRaw *
        let sig := encSigPayload (P.G₀.encode d (signVal params x m e (sRaw : ZMod q)).A,
          e.val, (sRaw : ZMod q).val)
        ((ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x (Function.update es j₀ e₀))
          (cont sig) (bbsStateProj q st1)).map (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true :=
    fun e₀ => by
      dsimp only [bbsTapeWordOracle]; rw [hm]
      simp only [hstlen, ↓reduceDIte, Function.update_of_ne hneIdx, PMF.bind_map,
        Function.comp_def, PMF.map_bind, PMF.bind_apply]
      have hidxEq : (⟨(bbsStateProj q st).length, hstlen⟩ : Fin qMax) = ⟨st.length, hlen⟩ :=
        Fin.ext (by simp [bbsStateProj])
      rw [hidxEq]
      refine tsum_congr fun sRaw => congrArg (_ * ·) ?_
      split_ifs with hz
      · exact absurd hz heNZ
      · dsimp only [e]; rw [hw, hst1Proj]
  have hR : ∀ b₀ bs bg,
      let env := bbsRedEnvOfVecs P r n d qMax x true j₀.val bg (φ bg w₀) b₀ (φ b₀ w₁) bs
        (fun i => φ (bs i) (wi i)) es
      (((ProbComp.eval (bbsRedHandler P r env extQ st)).bind fun (a, s₁) =>
        ProbOracleComp.runWith
          (fun req s => ProbComp.eval (bbsRedHandler P r env req s))
          (cont a) s₁).map fun ((mW, sW), _) =>
            qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env (mW, sW))) true =
      ∑' sRaw : ℕ, (ProbComp.eval (P.G₀.sampleExp n d)) sRaw *
        let sig := encSigPayload (P.G₀.encode d (signVal params x m e (sRaw : ZMod q)).A,
          e.val, (sRaw : ZMod q).val)
        ((ProbOracleComp.runWith
          (fun req s => ProbComp.eval (bbsRedHandler P r env req s)) (cont sig) st1).map
          fun ((mW, sW), _) =>
            qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env (mW, sW))) true :=
    fun b₀ bs bg => by
      dsimp only
      rw [bbsRedEnv_true_step_ne_eval P r n d x j₀ bg b₀ w₀ w₁ bs wi es hGood extQ m hm
        st hlen hneJ, PMF.bind_map, PMF.map_bind, PMF.bind_apply]
      rfl
  simp_rw [hL, hR]
  rw [← ennreal_tsum_mul_sum1 (ProbComp.eval (P.G₀.sampleExp n d)) (fun _ => (q : ℝ≥0∞)⁻¹)]
  refine (tsum_le_tsum fun sRaw => mul_le_mul_of_nonneg_left (ih sRaw) zero_le).trans_eq ?_
  simp_rw [mul_add]
  rw [tsum_add, tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
    one_mul]
  exact congrArg (· + (2 * (q : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)))
    (ennreal_tsum_mul_sum3 (ProbComp.eval (P.G₀.sampleExp n d))
      (fun _ : ZMod q => (q : ℝ≥0∞)⁻¹)
      (fun _ : Fin r → ZMod q => (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹)
      (fun _ : ZMod q => (q : ℝ≥0∞)⁻¹) _)

private theorem bbsRed_true_type2_j_le (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r n qMax : ℕ) (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax)
    (w₀ w₁ : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d)) (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0)
    (hw₁ : w₁ ≠ 0) :
    let q := P.G₀.order d
    let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
    let hf : fVal ≠ 0 := prod_ite_one_ne_zero j₀ x es hGood
    let φ (b : ZMod q) := (bbsRedMaskBijection fVal b x hf).symm
    let params := bbsRedKeyParams P d w₀ w₁ wi
    ∀ {k : ℕ} {prog : WordOracleComp Unit (List Bool × List Bool)}, prog.IsQueryBounded k →
      ∀ (st : List (ℕ × List ℕ)), st.length ≤ j₀.val → st.length + k ≤ qMax →
        ((bbsStateProj q st).map Prod.fst).reverse =
          (List.ofFn fun i : Fin qMax => es i).take st.length →
        (∑ e₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
          ((ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x (Function.update es j₀ e₀))
            prog (bbsStateProj q st)).map (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true) ≤
          (∑ b₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
            ∑ bs : Fin r → ZMod q, (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ *
              ∑ bg : ZMod q, (q : ℝ≥0∞)⁻¹ *
                let env := bbsRedEnvOfVecs P r n d qMax x true j₀.val bg (φ bg w₀) b₀
                  (φ b₀ w₁) bs (fun i => φ (bs i) (wi i)) es
                ((ProbOracleComp.runWith
                  (fun req s => ProbComp.eval (bbsRedHandler P r env req s))
                  prog st).map fun ((mW, sW), _) =>
                    qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env (mW, sW))) true) +
            (2 * (q : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞))
  | k, prog, hQ, st, hle, hk, hinv => by
    induction hQ generalizing st with
    | pure a k =>
      have h0 : ∀ e₀ : ZMod (P.G₀.order d),
          ((ProbOracleComp.runWith
            (bbsTapeWordOracle P n d r (bbsRedKeyParams P d w₀ w₁ wi) x (Function.update es j₀ e₀))
            (pure a) (bbsStateProj (P.G₀.order d) st)).map
            (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true = 0 := fun e₀ => by
        rw [ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_apply]
        have hf : bbsType2WinE P d x w₀ w₁ wi es j₀ e₀ (a, bbsStateProj (P.G₀.order d) st) =
            false := by
          dsimp only [bbsType2WinE, bbsIsType1E]
          cases hd : sigPayloadDecoder.decode a.2 with
          | none => simp
          | some p =>
            by_cases he : (p.2.1 : ZMod (P.G₀.order d)) = e₀
            · by_cases hall : ∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀
              · have hnmem : e₀ ∉ (bbsStateProj (P.G₀.order d) st).map Prod.fst := fun hm => by
                  rw [bbsTapeWord_queriedEs_iff es (bbsStateProj (P.G₀.order d) st)
                    (by simpa [bbsStateProj] using hinv) e₀] at hm
                  rcases hm with ⟨k₀, hk₀, hke⟩
                  have hk₀ne : k₀ ≠ j₀ := fun h => by
                    rw [h] at hk₀; simp only [bbsStateProj, List.length_map] at hk₀; omega
                  exact hall k₀ hk₀ne hke
                simp [he, hnmem]
              · simp [hall]
            · simp [he]
        simp [hf]
      simp only [h0, mul_zero, Finset.sum_const_zero, zero_le]
    | liftBind q cont k hq ih =>
      rcases q with u | extQ
      · simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm, PMF.map_bind,
          PMF.bind_apply]
        simp_rw [← ProbOracleComp.runWith_eq_run_interpret]
        simp only [Sum.elim_inl, add_zero] at hk
        rw [← ennreal_tsum_mul_sum1 _ (fun _ => (P.G₀.order d : ℝ≥0∞)⁻¹)]
        refine (tsum_le_tsum fun v =>
          mul_le_mul_of_nonneg_left (ih v st hle hk hinv) zero_le).trans_eq ?_
        simp_rw [mul_add]
        rw [tsum_add, tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, PMF.tsum_coe,
          one_mul, one_mul]
        exact congrArg (· + (2 * (P.G₀.order d : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)))
          (ennreal_tsum_mul_sum3 _ _ _ _ _)
      · simp only [Sum.elim_inr] at hk
        simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm]
        cases hm : decodeMsgVector (P.G₀.order d) r extQ.2 with
        | none =>
          simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run, PMF.map_bind] using
            bbsRed_true_type2_step_none P d r n qMax x j₀ w₀ w₁ wi es hGood extQ hm cont
              st (ih [] st hle (by omega) hinv)
        | some msg =>
          rcases Nat.lt_or_eq_of_le hle with hlt | heq
          · refine ?_
            have hinv1 : ((bbsStateProj (P.G₀.order d)
                ((es ⟨st.length, hlt.trans j₀.isLt⟩ |>.val,
                  List.ofFn fun i : Fin r => (msg i).val) :: st)).map Prod.fst).reverse =
                (List.ofFn fun i : Fin qMax => es i).take
                  (((es ⟨st.length, hlt.trans j₀.isLt⟩ |>.val,
                    List.ofFn fun i : Fin r => (msg i).val) :: st).length) := by
              have hinv' := hinv
              dsimp only [bbsStateProj] at hinv' ⊢
              rw [List.map_cons, List.map_cons, List.reverse_cons, List.length_cons,
                ZMod.natCast_zmod_val, hinv', List.take_succ_eq_append_getElem (by simp; omega)]
              simp
            have hstep := bbsRed_true_type2_step_lt P d r n qMax x j₀ w₀ w₁ wi es hGood extQ msg
              hm cont st hlt fun sRaw => ih _ _ hlt (by simp; omega) hinv1
            simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run, PMF.map_bind] using
              hstep
          · simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run, PMF.map_bind] using
              bbsRed_true_type2_step_at_j P d r n qMax x j₀ w₀ w₁ wi es hGood hw₁ extQ msg
                hm cont hq st heq (by omega)

private def bbsEsSwapEquiv (q qMax : ℕ) (j₀ : Fin qMax) :
    (Fin qMax → ZMod q) × ZMod q ≃ (Fin qMax → ZMod q) × ZMod q where
  toFun p := (Function.update p.1 j₀ p.2, p.1 j₀)
  invFun p := (Function.update p.1 j₀ p.2, p.1 j₀)
  left_inv p := Prod.ext (by ext i; by_cases hi : i = j₀ <;> simp [hi]) (by simp)
  right_inv p := Prod.ext (by ext i; by_cases hi : i = j₀ <;> simp [hi]) (by simp)

private theorem bbsRed_true_es_update_avg {q qMax : ℕ} [Fact q.Prime] (j₀ : Fin qMax)
    (f : (Fin qMax → ZMod q) → ℝ≥0∞) :
    (∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ * f es) =
      ∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
        ∑ e₀ : ZMod q, (q : ℝ≥0∞)⁻¹ * f (Function.update es j₀ e₀) := by
  have h1 : (∑ _e : ZMod q, (q : ℝ≥0∞)⁻¹) = 1 := by
    simpa [ZMod.card] using uniform_sum_mul_const (α := ZMod q) 1
  symm
  calc ∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
          ∑ e₀ : ZMod q, (q : ℝ≥0∞)⁻¹ * f (Function.update es j₀ e₀)
      = ∑ p : (Fin qMax → ZMod q) × ZMod q,
          ((↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹) *
            f (bbsEsSwapEquiv q qMax j₀ p).1 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun es _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun e₀ _ => (mul_assoc _ _ _).symm
    _ = ∑ p : (Fin qMax → ZMod q) × ZMod q,
          ((↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹) * f p.1 :=
        Equiv.sum_comp (bbsEsSwapEquiv q qMax j₀)
          (fun p : (Fin qMax → ZMod q) × ZMod q =>
            ((↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹) * f p.1)
    _ = ∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
          ((∑ _e : ZMod q, (q : ℝ≥0∞)⁻¹) * f es) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun es _ => ?_
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum, Finset.sum_mul]
    _ = ∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ * f es := by
        simp_rw [h1, one_mul]

private theorem bbsRed_true_es_eq_prob {q qMax : ℕ} [Fact q.Prime] {j k : Fin qMax}
    (hne : j ≠ k) :
    (∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
      if es j = es k then (1 : ℝ≥0∞) else 0) = (q : ℝ≥0∞)⁻¹ := by
  rw [bbsRed_true_es_update_avg j]
  have hpt : ∀ es : Fin qMax → ZMod q,
      (∑ e₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
        if Function.update es j e₀ j = Function.update es j e₀ k then (1 : ℝ≥0∞) else 0) =
      (q : ℝ≥0∞)⁻¹ := fun es => by
    simp_rw [Function.update_self, Function.update_of_ne hne.symm, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ (es k)]
    simp
  simp_rw [hpt]
  exact uniform_sum_mul_const _

private theorem bbsRed_true_esInj_prob_le {q qMax : ℕ} [Fact q.Prime] :
    (∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
      if ∀ j k : Fin qMax, j ≠ k → es j ≠ es k then (0 : ℝ≥0∞) else 1) ≤
      ((qMax * qMax : ℕ) : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ := by
  let c : ℝ≥0∞ := (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹
  have hpt : ∀ es : Fin qMax → ZMod q,
      (if ∀ j k : Fin qMax, j ≠ k → es j ≠ es k then (0 : ℝ≥0∞) else 1) ≤
      ∑ j : Fin qMax, ∑ k : Fin qMax,
        if j ≠ k ∧ es j = es k then (1 : ℝ≥0∞) else 0 := fun es => by
    split_ifs with h1
    · exact zero_le
    · push Not at h1
      rcases h1 with ⟨j₀, k₀, hne, heq⟩
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j₀))
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ k₀))
      simp [hne, heq]
  calc (∑ es : Fin qMax → ZMod q, c *
          if ∀ j k : Fin qMax, j ≠ k → es j ≠ es k then (0 : ℝ≥0∞) else 1)
      ≤ ∑ es : Fin qMax → ZMod q, c *
          ∑ j : Fin qMax, ∑ k : Fin qMax, if j ≠ k ∧ es j = es k then (1 : ℝ≥0∞) else 0 :=
        Finset.sum_le_sum fun es _ => mul_le_mul_of_nonneg_left (hpt es) zero_le
    _ = ∑ j : Fin qMax, ∑ k : Fin qMax, ∑ es : Fin qMax → ZMod q,
          c * if j ≠ k ∧ es j = es k then (1 : ℝ≥0∞) else 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ∑ _j : Fin qMax, ∑ _k : Fin qMax, (q : ℝ≥0∞)⁻¹ := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
        by_cases hne : j ≠ k
        · simp_rw [ite_and, ite_eq_left hne]
          exact le_of_eq (bbsRed_true_es_eq_prob hne)
        · simp [hne]
    _ = ((qMax * qMax : ℕ) : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ := by
        simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, mul_assoc]

private theorem bbsRed_true_w1Zero_prob_le {q r : ℕ} [Fact q.Prime] :
    (∑ w : ZMod q × ZMod q × (Fin r → ZMod q),
      (↑(Fintype.card (ZMod q × ZMod q × (Fin r → ZMod q))) : ℝ≥0∞)⁻¹ *
        if w.2.1 = 0 then (1 : ℝ≥0∞) else 0) = (q : ℝ≥0∞)⁻¹ := by
  have hne : ∀ (α : Type) [Fintype α] [Nonempty α],
      (↑(Fintype.card α) : ℝ≥0∞) ≠ 0 ∧ (↑(Fintype.card α) : ℝ≥0∞) ≠ ⊤ := fun α =>
    ⟨Nat.cast_ne_zero.mpr Fintype.card_ne_zero, ENNReal.natCast_ne_top _⟩
  have hcard : (↑(Fintype.card (ZMod q × ZMod q × (Fin r → ZMod q))) : ℝ≥0∞)⁻¹ =
      (↑(Fintype.card (ZMod q)) : ℝ≥0∞)⁻¹ *
        ((↑(Fintype.card (ZMod q)) : ℝ≥0∞)⁻¹ *
          (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹) := by
    simp only [Fintype.card_prod, Nat.cast_mul]
    rw [ENNReal.mul_inv (Or.inl (hne (ZMod q)).1) (Or.inl (hne (ZMod q)).2)]
    congr 1
    exact ENNReal.mul_inv (Or.inl (hne (ZMod q)).1) (Or.inl (hne (ZMod q)).2)
  have h2 : ∀ w₁ : ZMod q, (∑ _wi : Fin r → ZMod q,
      (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ * (if w₁ = 0 then (1 : ℝ≥0∞) else 0)) =
      if w₁ = 0 then 1 else 0 := fun _ => uniform_sum_mul_const _
  have h3 : (∑ w₁ : ZMod q, (↑(Fintype.card (ZMod q)) : ℝ≥0∞)⁻¹ *
      (if w₁ = 0 then (1 : ℝ≥0∞) else 0)) = (q : ℝ≥0∞)⁻¹ := by
    rw [ZMod.card]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq' Finset.univ (0 : ZMod q),
      Finset.mem_univ, ↓reduceIte]
  rw [hcard, Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun _ _ => ?_).trans (uniform_sum_mul_const _)
  rw [Fintype.sum_prod_type, ← h3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w₁ _ => ?_
  calc (∑ _wi : Fin r → ZMod q,
          (↑(Fintype.card (ZMod q)) : ℝ≥0∞)⁻¹ *
            ((↑(Fintype.card (ZMod q)) : ℝ≥0∞)⁻¹ *
              (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹) *
            if w₁ = 0 then (1 : ℝ≥0∞) else 0)
      = (↑(Fintype.card (ZMod q)) : ℝ≥0∞)⁻¹ *
          ((↑(Fintype.card (ZMod q)) : ℝ≥0∞)⁻¹ *
            ∑ _wi : Fin r → ZMod q, (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ *
              if w₁ = 0 then (1 : ℝ≥0∞) else 0) := by
        simp only [mul_assoc, Finset.mul_sum]
    _ = (↑(Fintype.card (ZMod q)) : ℝ≥0∞)⁻¹ *
          ((↑(Fintype.card (ZMod q)) : ℝ≥0∞)⁻¹ *
            if w₁ = 0 then (1 : ℝ≥0∞) else 0) := by rw [h2 w₁]

private theorem bbsRed_true_evalType_eq (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : ∀ (w₀ w₁ x : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d)),
      (adversary n (bbsRedKeyPK P d w₀ w₁ x wi)).IsQueryBounded qMax) :
    let q := P.G₀.order d
    (bbsUniformWordGameType P d r adversary n false) true =
      ((PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype (Fin qMax → ZMod q)).bind fun es =>
          (PMF.uniformOfFintype (ZMod q × ZMod q × (Fin r → ZMod q))).bind fun (w₀, w₁, wi) =>
            let params := bbsRedKeyParams P d w₀ w₁ wi
            let pkWord := bbsRedKeyPK P d w₀ w₁ x wi
            (ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es)
                (adversary n pkWord) []).map fun ((msgWord, sigWord), queried) =>
              isMsgVector q r msgWord && !((queried.map Prod.snd).contains msgWord) &&
                bbsVectorVerify P d r pkWord msgWord sigWord &&
                (bbsIsType1E q x sigWord (queried.map Prod.fst) == false)) true := by
  intro q
  let eKey : (ZMod q × (ZMod q × ZMod q × (Fin r → ZMod q))) ≃ (Fin (r + 3) → ZMod q) :=
    Equiv.trans (Equiv.mk (fun p => (p.2.1, p.2.2.1, p.1, p.2.2.2))
      (fun p => (p.2.2.1, p.1, p.2.1, p.2.2.2)) (fun _ => rfl) (fun _ => rfl))
      (bbsKeyTupleEquiv q r)
  have hlhs : (bbsUniformWordGameType P d r adversary n false) =
      (PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype (Fin qMax → ZMod q)).bind fun es =>
          (PMF.uniformOfFintype (ZMod q × ZMod q × (Fin r → ZMod q))).bind fun (w₀, w₁, wi) =>
            let params := bbsRedKeyParams P d w₀ w₁ wi
            let pkWord := bbsRedKeyPK P d w₀ w₁ x wi
            (ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es)
                (adversary n pkWord) []).map fun ((msgWord, sigWord), queried) =>
              isMsgVector q r msgWord && !((queried.map Prod.snd).contains msgWord) &&
                bbsVectorVerify P d r pkWord msgWord sigWord &&
                (bbsIsType1E q x sigWord (queried.map Prod.fst) == false) := by
    dsimp only [bbsUniformWordGameType]
    rw [← PMF.uniformOfFintype_map_equiv eKey, ← PMF.uniformOfFintype_prod, PMF.bind_map,
      PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun x => ?_)
    rw [PMF.bind_map]
    dsimp only [Function.comp_def, eKey]
    simp only [Equiv.trans_apply, Equiv.coe_fn_mk]
    refine (congrArg (PMF.bind _) (funext fun ⟨w₀, w₁, wi⟩ => ?_)).trans (PMF.bind_comm _ _ _)
    have hk := bbsKeyTupleEquiv_apply w₀ w₁ x wi
    simp only [hk]
    rw [← runWith_bbsTapeWord_eq_uniform P n d r _ x _
      (by simpa [bbsRedKeyParams, bbsRedKeyPK, toBBSParams] using hQ w₀ w₁ x wi), PMF.map_bind]
    rfl
  rw [hlhs]

private theorem bbsRed_true_type2_pt_split (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : ∀ (w₀ w₁ x : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d)),
      (adversary n (bbsRedKeyPK P d w₀ w₁ x wi)).IsQueryBounded qMax)
    (x w₀ w₁ : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d))
    (hInj : ∀ j k : Fin qMax, j ≠ k → es j ≠ es k) :
    let q := P.G₀.order d
    let params := bbsRedKeyParams P d w₀ w₁ wi
    let pkWord := bbsRedKeyPK P d w₀ w₁ x wi
    ((ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es)
        (adversary n pkWord) []).map fun ((mW, sW), st) =>
      isMsgVector q r mW && !((st.map Prod.snd).contains mW) &&
        bbsVectorVerify P d r pkWord mW sW &&
        (bbsIsType1E q x sW (st.map Prod.fst) == false)) true ≤
      ∑ j₀ : Fin qMax,
        ((ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es)
            (adversary n pkWord) []).map
          (bbsType2WinE P d x w₀ w₁ wi es j₀ (es j₀))) true := by
  intro q params pkWord
  let p := ProbOracleComp.runWith (bbsTapeWordOracle P n d r params x es) (adversary n pkWord) []
  simp_rw [pmf_map_eq_tsum_ite]
  rw [ennreal_sum_tsum]
  refine tsum_le_tsum fun ((mW, sW), st) => ?_
  by_cases hp : p ((mW, sW), st) = 0
  · dsimp only [p] at hp; simp [hp]
  · have hmem : ((mW, sW), st) ∈ p.support := (PMF.mem_support_iff p ((mW, sW), st)).mpr hp
    have hinv := runWith_bbsTapeWord_tapeInv P n d r params x es (hQ w₀ w₁ x wi) [] (by simp)
      rfl hmem
    by_cases hwin : (isMsgVector q r mW && !((st.map Prod.snd).contains mW) &&
        bbsVectorVerify P d r pkWord mW sW &&
        (bbsIsType1E q x sW (st.map Prod.fst) == false)) = true
    · rw [ite_eq_left_iff.mpr (fun h => absurd hwin.symm h)]
      simp only [Bool.and_eq_true, beq_iff_eq] at hwin
      rcases hwin with ⟨⟨⟨hmv, hfresh⟩, hbv⟩, ht1f⟩
      cases hdec : sigPayloadDecoder.decode sW with
      | none =>
        cases hpk : pkPayloadDecoder.decode pkWord <;> cases hmW : natListDecoder.decode mW <;>
          simp [bbsVectorVerify, hdec, hpk, hmW] at hbv
      | some sigT =>
        rcases sigT with ⟨aW, eNat, sNat⟩
        dsimp only [bbsIsType1E] at ht1f
        rw [hdec] at ht1f
        simp only [decide_eq_false_iff_not, not_or, not_not] at ht1f
        obtain ⟨j₀, _, hesj₀⟩ := (bbsTapeWord_queriedEs_iff es st hinv.2 (eNat : ZMod q)).mp ht1f.2
        have ht1false : bbsIsType1E q x sW (st.map Prod.fst) = false := by
          dsimp only [bbsIsType1E]; rw [hdec]; simp [ht1f]
        have hwinJ : bbsType2WinE P d x w₀ w₁ wi es j₀ (es j₀) ((mW, sW), st) = true := by
          simp only [bbsType2WinE, hdec, Option.elim_some]
          rw [hmv, hfresh, hbv, ht1false, Bool.not_false, hesj₀, decide_eq_true rfl]
          simp only [Bool.true_and, decide_eq_true_eq]
          exact fun k hne => hesj₀ ▸ hInj k j₀ hne
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j₀))
        simp [hwinJ]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h.symm hwin), mul_zero]
      exact zero_le

private def bbsRedTrue6Equiv (q r : ℕ) :
    ((ZMod q × ZMod q × (Fin r → ZMod q)) × ZMod q × (Fin r → ZMod q) × ZMod q) ≃
      (ZMod q × ZMod q × ZMod q × ZMod q × (Fin r → ZMod q) × (Fin r → ZMod q)) where
  toFun p := (p.2.2.2, p.1.1, p.2.1, p.1.2.1, p.2.2.1, p.1.2.2)
  invFun p := ((p.2.1, p.2.2.2.1, p.2.2.2.2.2), p.2.2.1, p.2.2.2.2.1, p.1)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem bbsRed_true_branch_fiber_eq (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax) (es : Fin qMax → ZMod (P.G₀.order d))
    (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0) :
    let q := P.G₀.order d
    let jStar : Fin (dyadicSize qMax) := Fin.castLE (lt_dyadicSize qMax).le j₀
    let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
    let hf : fVal ≠ 0 := prod_ite_one_ne_zero j₀ x es hGood
    let φ (b : ZMod q) := (bbsRedMaskBijection fVal b x hf).symm
    ((PMF.uniformOfFintype (ZMod q × ZMod q × ZMod q × ZMod q ×
        (Fin r → ZMod q) × (Fin r → ZMod q))).bind fun (bg, gg, b₀, g₀Exp, bs, gs) =>
      let env := bbsRedEnvOfVecs P r n d qMax x true jStar.val bg gg b₀ g₀Exp bs gs es
      ((ProbOracleComp.runWith
          (fun req st => ProbComp.eval (bbsRedHandler P r env req st))
          (adversary n env.pre.pkWord) []).map Prod.fst).map
        fun forged => qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env forged)) true =
    ∑ w : ZMod q × ZMod q × (Fin r → ZMod q),
      (↑(Fintype.card (ZMod q × ZMod q × (Fin r → ZMod q))) : ℝ≥0∞)⁻¹ *
        ∑ b₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
          ∑ bs : Fin r → ZMod q, (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ *
            ∑ bg : ZMod q, (q : ℝ≥0∞)⁻¹ *
              let env := bbsRedEnvOfVecs P r n d qMax x true j₀.val bg (φ bg w.1) b₀
                (φ b₀ w.2.1) bs (fun i => φ (bs i) (w.2.2 i)) es
              ((ProbOracleComp.runWith
                (fun req st => ProbComp.eval (bbsRedHandler P r env req st))
                (adversary n (bbsRedKeyPK P d w.1 w.2.1 x w.2.2)) []).map fun ((mW, sW), _) =>
                  qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env (mW, sW))) true := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q jStar fVal hf φ
  let eAll := (bbsRedTrue6Equiv q r).trans (bbsRedFalseFiberEquiv q r fVal x hf)
  let T₃ := ZMod q × ZMod q × (Fin r → ZMod q)
  let F : ZMod q × ZMod q × ZMod q × ZMod q × (Fin r → ZMod q) × (Fin r → ZMod q) → PMF Bool :=
    fun (bg, gg, b₀, g₀Exp, bs, gs) =>
      let env := bbsRedEnvOfVecs P r n d qMax x true jStar.val bg gg b₀ g₀Exp bs gs es
      ((ProbOracleComp.runWith
          (fun req st => ProbComp.eval (bbsRedHandler P r env req st))
          (adversary n env.pre.pkWord) []).map Prod.fst).map
        fun forged => qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env forged)
  have hne : ∀ (α : Type) [Fintype α] [Nonempty α],
      (↑(Fintype.card α) : ℝ≥0∞) ≠ 0 ∧ (↑(Fintype.card α) : ℝ≥0∞) ≠ ⊤ := fun α =>
    ⟨Nat.cast_ne_zero.mpr Fintype.card_ne_zero, ENNReal.natCast_ne_top _⟩
  have hsplit : (PMF.uniformOfFintype (T₃ × ZMod q × (Fin r → ZMod q) × ZMod q)) =
      (PMF.uniformOfFintype T₃).bind fun w =>
        (PMF.uniformOfFintype (ZMod q)).bind fun b₀ =>
          (PMF.uniformOfFintype (Fin r → ZMod q)).bind fun bs =>
            (PMF.uniformOfFintype (ZMod q)).map fun bg => (w, b₀, bs, bg) := by
    ext p
    simp only [PMF.uniformOfFintype_apply, PMF.bind_apply, PMF.map_apply, tsum_fintype]
    rw [Finset.sum_eq_single p.1 (fun a _ h => by simp [Prod.ext_iff, h.symm]) (by simp),
      Finset.sum_eq_single p.2.1 (fun a _ h => by simp [Prod.ext_iff, h.symm]) (by simp),
      Finset.sum_eq_single p.2.2.1 (fun a _ h => by simp [Prod.ext_iff, h.symm]) (by simp),
      Finset.sum_eq_single p.2.2.2 (fun a _ h => by simp [Prod.ext_iff, h.symm]) (by simp)]
    simp only [Prod.mk.eta, ↓reduceIte, Fintype.card_prod, Nat.cast_mul]
    rw [ENNReal.mul_inv (Or.inl (hne T₃).1) (Or.inl (hne T₃).2)]
    congr 1
    rw [ENNReal.mul_inv (Or.inl (hne (ZMod q)).1) (Or.inl (hne (ZMod q)).2)]
    congr 1
    exact ENNReal.mul_inv (Or.inl (hne (Fin r → ZMod q)).1) (Or.inl (hne (Fin r → ZMod q)).2)
  have hmap : ∀ (μ : PMF ((List Bool × List Bool) × List (ℕ × List ℕ)))
      (f : List Bool × List Bool → Bool),
      (μ.map Prod.fst).map f = μ.map fun ((mW, sW), _) => f (mW, sW) := fun μ f => by
    rw [PMF.map_comp]
    exact congrArg (fun g => μ.map g) (funext fun ⟨⟨_, _⟩, _⟩ => rfl)
  change ((PMF.uniformOfFintype _).bind F) true = _
  rw [← PMF.uniformOfFintype_map_equiv eAll, PMF.bind_map, hsplit]
  simp_rw [PMF.bind_bind, PMF.bind_map, PMF.bind_apply, PMF.uniformOfFintype_apply,
    tsum_fintype, ZMod.card]
  refine Finset.sum_congr rfl fun w _ => ?_; congr 1
  refine Finset.sum_congr rfl fun b₀ _ => ?_; congr 1
  refine Finset.sum_congr rfl fun bs _ => ?_; congr 1
  refine Finset.sum_congr rfl fun bg _ => ?_; congr 1
  obtain ⟨_, _, hpk⟩ := bbsRedEnv_true_params P r n d x j₀ bg b₀ w.1 w.2.1 bs w.2.2 es hGood
  dsimp only [F, Function.comp_def, eAll, bbsRedTrue6Equiv, bbsRedFalseFiberEquiv,
    Equiv.trans_apply, Equiv.coe_fn_mk]
  have hjv : jStar.val = j₀.val := rfl
  rw [hjv, hpk, hmap]

private theorem bbsRed_true_avg_type2_swap (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax) :
    let q := P.G₀.order d
    let T₃ := ZMod q × ZMod q × (Fin r → ZMod q)
    (∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
      ∑ w : T₃, (↑(Fintype.card T₃) : ℝ≥0∞)⁻¹ *
        if w.2.1 ≠ 0 ∧ (∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0) then
          ((ProbOracleComp.runWith
            (bbsTapeWordOracle P n d r (bbsRedKeyParams P d w.1 w.2.1 w.2.2) x es)
            (adversary n (bbsRedKeyPK P d w.1 w.2.1 x w.2.2)) []).map
            (bbsType2WinE P d x w.1 w.2.1 w.2.2 es j₀ (es j₀))) true
        else 0) =
    ∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
      ∑ w : T₃, (↑(Fintype.card T₃) : ℝ≥0∞)⁻¹ *
        ∑ e₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
          if w.2.1 ≠ 0 ∧ (∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0) then
            ((ProbOracleComp.runWith
              (bbsTapeWordOracle P n d r (bbsRedKeyParams P d w.1 w.2.1 w.2.2) x
                (Function.update es j₀ e₀))
              (adversary n (bbsRedKeyPK P d w.1 w.2.1 x w.2.2)) []).map
              (bbsType2WinE P d x w.1 w.2.1 w.2.2 es j₀ e₀)) true
          else 0 := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q T₃
  have hwinEq : ∀ (w : T₃) (es : Fin qMax → ZMod q) (e₀ : ZMod q),
      bbsType2WinE P d x w.1 w.2.1 w.2.2 (Function.update es j₀ e₀) j₀ e₀ =
        bbsType2WinE P d x w.1 w.2.1 w.2.2 es j₀ e₀ := fun w es e₀ => by
    ext ⟨⟨mW, sW⟩, st⟩
    simp only [bbsType2WinE]
    congr 1
    exact decide_eq_decide.mpr (forall₂_congr fun k hk => by simp [Function.update_of_ne hk])
  calc (∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
        ∑ w : T₃, (↑(Fintype.card T₃) : ℝ≥0∞)⁻¹ *
          if w.2.1 ≠ 0 ∧ (∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0) then
            ((ProbOracleComp.runWith
              (bbsTapeWordOracle P n d r (bbsRedKeyParams P d w.1 w.2.1 w.2.2) x es)
              (adversary n (bbsRedKeyPK P d w.1 w.2.1 x w.2.2)) []).map
              (bbsType2WinE P d x w.1 w.2.1 w.2.2 es j₀ (es j₀))) true
          else 0)
      = ∑ w : T₃, (↑(Fintype.card T₃) : ℝ≥0∞)⁻¹ *
          ∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
            if w.2.1 ≠ 0 ∧ (∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0) then
              ((ProbOracleComp.runWith
                (bbsTapeWordOracle P n d r (bbsRedKeyParams P d w.1 w.2.1 w.2.2) x es)
                (adversary n (bbsRedKeyPK P d w.1 w.2.1 x w.2.2)) []).map
                (bbsType2WinE P d x w.1 w.2.1 w.2.2 es j₀ (es j₀))) true
            else 0 := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        rw [mul_left_comm]
    _ = ∑ w : T₃, (↑(Fintype.card T₃) : ℝ≥0∞)⁻¹ *
          ∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
            ∑ e₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
              if w.2.1 ≠ 0 ∧ (∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0) then
                ((ProbOracleComp.runWith
                  (bbsTapeWordOracle P n d r (bbsRedKeyParams P d w.1 w.2.1 w.2.2) x
                    (Function.update es j₀ e₀))
                  (adversary n (bbsRedKeyPK P d w.1 w.2.1 x w.2.2)) []).map
                  (bbsType2WinE P d x w.1 w.2.1 w.2.2 es j₀ e₀)) true
              else 0 := by
        refine Finset.sum_congr rfl fun w _ => ?_; congr 1
        rw [bbsRed_true_es_update_avg j₀]
        refine Finset.sum_congr rfl fun es _ => ?_; congr 1
        refine Finset.sum_congr rfl fun e₀ _ => ?_; congr 1
        have hge : (∀ k : Fin qMax, k ≠ j₀ → x + Function.update es j₀ e₀ k ≠ 0) ↔
            (∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0) :=
          forall₂_congr fun k hk => by simp [Function.update_of_ne hk]
        simp only [hge, Function.update_self, hwinEq]
    _ = _ := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => ?_
        rw [mul_left_comm]

private theorem bbsRed_true_avg_type2_j_le (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : ∀ (w₀ w₁ x : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d)),
      (adversary n (bbsRedKeyPK P d w₀ w₁ x wi)).IsQueryBounded qMax)
    (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax) :
    let q := P.G₀.order d
    let jStar : Fin (dyadicSize qMax) := Fin.castLE (lt_dyadicSize qMax).le j₀
    (∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
      ∑ w : ZMod q × ZMod q × (Fin r → ZMod q),
        (↑(Fintype.card (ZMod q × ZMod q × (Fin r → ZMod q))) : ℝ≥0∞)⁻¹ *
          if w.2.1 ≠ 0 ∧ (∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0) then
            ((ProbOracleComp.runWith
              (bbsTapeWordOracle P n d r (bbsRedKeyParams P d w.1 w.2.1 w.2.2) x es)
              (adversary n (bbsRedKeyPK P d w.1 w.2.1 x w.2.2)) []).map
              (bbsType2WinE P d x w.1 w.2.1 w.2.2 es j₀ (es j₀))) true
          else 0) ≤
      (∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
        ((PMF.uniformOfFintype (ZMod q × ZMod q × ZMod q × ZMod q ×
            (Fin r → ZMod q) × (Fin r → ZMod q))).bind fun (bg, gg, b₀, g₀Exp, bs, gs) =>
          let env := bbsRedEnvOfVecs P r n d qMax x true jStar.val bg gg b₀ g₀Exp bs gs es
          ((ProbOracleComp.runWith
              (fun req st => ProbComp.eval (bbsRedHandler P r env req st))
              (adversary n env.pre.pkWord) []).map Prod.fst).map
            fun forged => qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env forged)) true) +
      (2 * (q : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q jStar
  rw [bbsRed_true_avg_type2_swap P d r n qMax adversary x j₀]
  have hinner : ∀ es : Fin qMax → ZMod q,
      (∑ w : ZMod q × ZMod q × (Fin r → ZMod q),
        (↑(Fintype.card (ZMod q × ZMod q × (Fin r → ZMod q))) : ℝ≥0∞)⁻¹ *
          ∑ e₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
            if w.2.1 ≠ 0 ∧ (∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0) then
              ((ProbOracleComp.runWith
                (bbsTapeWordOracle P n d r (bbsRedKeyParams P d w.1 w.2.1 w.2.2) x
                  (Function.update es j₀ e₀))
                (adversary n (bbsRedKeyPK P d w.1 w.2.1 x w.2.2)) []).map
                (bbsType2WinE P d x w.1 w.2.1 w.2.2 es j₀ e₀)) true
            else 0) ≤
        ((PMF.uniformOfFintype (ZMod q × ZMod q × ZMod q × ZMod q ×
            (Fin r → ZMod q) × (Fin r → ZMod q))).bind fun (bg, gg, b₀, g₀Exp, bs, gs) =>
          let env := bbsRedEnvOfVecs P r n d qMax x true jStar.val bg gg b₀ g₀Exp bs gs es
          ((ProbOracleComp.runWith
              (fun req st => ProbComp.eval (bbsRedHandler P r env req st))
              (adversary n env.pre.pkWord) []).map Prod.fst).map
            fun forged => qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env forged)) true +
        (2 * (q : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
    intro es
    by_cases hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0
    · rw [bbsRed_true_branch_fiber_eq P d r n qMax adversary x j₀ es hGood]
      rw [← uniform_sum_mul_const (α := ZMod q × ZMod q × (Fin r → ZMod q))
        (2 * (q : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)),
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun w _ => ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      by_cases hw₁ : w.2.1 ≠ 0
      · simp_rw [ite_eq_left_iff.mpr fun h => absurd (And.intro hw₁ hGood) h]
        have hjle := bbsRed_true_type2_j_le P d r n qMax x j₀ w.1 w.2.1 w.2.2 es hGood hw₁
          (hQ w.1 w.2.1 x w.2.2) [] (by simp) (by simp) (by simp [bbsStateProj])
        dsimp only [bbsStateProj, List.map_nil] at hjle
        exact hjle
      · simp only [hw₁, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        exact zero_le
    · simp only [hGood, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      exact zero_le
  calc _
      ≤ ∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
          (((PMF.uniformOfFintype (ZMod q × ZMod q × ZMod q × ZMod q ×
              (Fin r → ZMod q) × (Fin r → ZMod q))).bind fun (bg, gg, b₀, g₀Exp, bs, gs) =>
            let env := bbsRedEnvOfVecs P r n d qMax x true jStar.val bg gg b₀ g₀Exp bs gs es
            ((ProbOracleComp.runWith
                (fun req st => ProbComp.eval (bbsRedHandler P r env req st))
                (adversary n env.pre.pkWord) []).map Prod.fst).map
              fun forged => qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env forged)) true +
          (2 * (q : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞))) :=
        Finset.sum_le_sum fun es _ => mul_le_mul_of_nonneg_left (hinner es) zero_le
    _ = _ := by
        simp_rw [mul_add, Finset.sum_add_distrib, uniform_sum_mul_const]

private theorem bbsRed_true_avg_type2_inner_le (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : ∀ (w₀ w₁ x : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d)),
      (adversary n (bbsRedKeyPK P d w₀ w₁ x wi)).IsQueryBounded qMax)
    (x : ZMod (P.G₀.order d)) :
    let q := P.G₀.order d
    let T₃ := ZMod q × ZMod q × (Fin r → ZMod q)
    let T₆ := ZMod q × ZMod q × ZMod q × ZMod q × (Fin r → ZMod q) × (Fin r → ZMod q)
    (∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
      ∑ w : T₃, (↑(Fintype.card T₃) : ℝ≥0∞)⁻¹ *
        ∑ j₀ : Fin qMax, if w.2.1 ≠ 0 ∧ (∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0) then
          ((ProbOracleComp.runWith (bbsTapeWordOracle P n d r
              (bbsRedKeyParams P d w.1 w.2.1 w.2.2) x es)
              (adversary n (bbsRedKeyPK P d w.1 w.2.1 x w.2.2)) []).map
            (bbsType2WinE P d x w.1 w.2.1 w.2.2 es j₀ (es j₀))) true else 0) ≤
      (dyadicSize qMax : ℝ≥0∞) *
        (∑ jStar : Fin (dyadicSize qMax),
          (↑(Fintype.card (Fin (dyadicSize qMax))) : ℝ≥0∞)⁻¹ *
            ∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
              ((PMF.uniformOfFintype T₆).bind fun (bg, gg, b₀, g₀Exp, bs, gs) =>
                let env := bbsRedEnvOfVecs P r n d qMax x true jStar.val bg gg b₀ g₀Exp bs gs es
                ((ProbOracleComp.runWith
                    (fun req st => ProbComp.eval (bbsRedHandler P r env req st))
                    (adversary n env.pre.pkWord) []).map Prod.fst).map
                  fun forged =>
                    qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env forged)) true) +
        (qMax : ℝ≥0∞) * (2 * (q : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  intro q T₃ T₆
  let g (w : T₃) (es : Fin qMax → ZMod q) (j₀ : Fin qMax) : ℝ≥0∞ :=
    if w.2.1 ≠ 0 ∧ (∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0) then
      ((ProbOracleComp.runWith (bbsTapeWordOracle P n d r
          (bbsRedKeyParams P d w.1 w.2.1 w.2.2) x es)
          (adversary n (bbsRedKeyPK P d w.1 w.2.1 x w.2.2)) []).map
        (bbsType2WinE P d x w.1 w.2.1 w.2.2 es j₀ (es j₀))) true else 0
  have hcomm : (∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
        ∑ w : T₃, (↑(Fintype.card T₃) : ℝ≥0∞)⁻¹ * ∑ j₀ : Fin qMax, g w es j₀) =
      ∑ j₀ : Fin qMax, ∑ es : Fin qMax → ZMod q,
        (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
          ∑ w : T₃, (↑(Fintype.card T₃) : ℝ≥0∞)⁻¹ * g w es j₀ := by
    simp_rw [Finset.mul_sum]
    calc (∑ es : Fin qMax → ZMod q, ∑ w : T₃, ∑ j₀ : Fin qMax,
            (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
              ((↑(Fintype.card T₃) : ℝ≥0∞)⁻¹ * g w es j₀))
        = ∑ es : Fin qMax → ZMod q, ∑ j₀ : Fin qMax, ∑ w : T₃,
            (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
              ((↑(Fintype.card T₃) : ℝ≥0∞)⁻¹ * g w es j₀) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j₀ : Fin qMax, ∑ es : Fin qMax → ZMod q, ∑ w : T₃,
            (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
              ((↑(Fintype.card T₃) : ℝ≥0∞)⁻¹ * g w es j₀) := Finset.sum_comm
  change (∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
    ∑ w : T₃, (↑(Fintype.card T₃) : ℝ≥0∞)⁻¹ * ∑ j₀ : Fin qMax, g w es j₀) ≤ _
  rw [hcomm]
  have hsum : (∑ j₀ : Fin qMax, ∑ es : Fin qMax → ZMod q,
        (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
          ∑ w : T₃, (↑(Fintype.card T₃) : ℝ≥0∞)⁻¹ * g w es j₀) ≤
      (∑ j₀ : Fin qMax, ∑ es : Fin qMax → ZMod q,
        (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
          ((PMF.uniformOfFintype T₆).bind fun (bg, gg, b₀, g₀Exp, bs, gs) =>
            let env := bbsRedEnvOfVecs P r n d qMax x true
              ((Fin.castLE (lt_dyadicSize qMax).le j₀).val) bg gg b₀ g₀Exp bs gs es
            ((ProbOracleComp.runWith
                (fun req st => ProbComp.eval (bbsRedHandler P r env req st))
                (adversary n env.pre.pkWord) []).map Prod.fst).map
              fun forged => qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env forged)) true) +
        (qMax : ℝ≥0∞) * (2 * (q : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
    refine le_trans (Finset.sum_le_sum fun j₀ _ =>
      bbsRed_true_avg_type2_j_le P d r n qMax adversary hQ x j₀) ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  refine hsum.trans (add_le_add ?_ le_rfl)
  let fB (jStar : Fin (dyadicSize qMax)) : ℝ≥0∞ :=
    ∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
      ((PMF.uniformOfFintype T₆).bind fun (bg, gg, b₀, g₀Exp, bs, gs) =>
        let env := bbsRedEnvOfVecs P r n d qMax x true jStar.val bg gg b₀ g₀Exp bs gs es
        ((ProbOracleComp.runWith
            (fun req st => ProbComp.eval (bbsRedHandler P r env req st))
            (adversary n env.pre.pkWord) []).map Prod.fst).map
          fun forged => qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env forged)) true
  let ι : Fin qMax ↪ Fin (dyadicSize qMax) :=
    ⟨Fin.castLE (lt_dyadicSize qMax).le, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  calc (∑ j₀ : Fin qMax, fB (ι j₀))
      = ∑ jStar ∈ Finset.univ.image ι, fB jStar :=
        (Finset.sum_image fun _ _ _ _ h => ι.injective h).symm
    _ ≤ ∑ jStar : Fin (dyadicSize qMax), fB jStar :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le
    _ = (dyadicSize qMax : ℝ≥0∞) *
          ∑ jStar : Fin (dyadicSize qMax), (dyadicSize qMax : ℝ≥0∞)⁻¹ * fB jStar := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun jStar _ => ?_
        rw [← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (dyadicSize_pos qMax).ne')
          (ENNReal.natCast_ne_top _), one_mul]
    _ = _ := by simp [Fintype.card_fin, fB]

private theorem bbsRed_true_branch_sum_eq (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger) :
    let q := P.G₀.order d
    let T₆ := ZMod q × ZMod q × ZMod q × ZMod q × (Fin r → ZMod q) × (Fin r → ZMod q)
    (bbsQsdhIdealVecBranch P r n d qMax adversary true) true =
      ∑ x : ZMod q, (q : ℝ≥0∞)⁻¹ * ∑ jStar : Fin (dyadicSize qMax),
        (↑(Fintype.card (Fin (dyadicSize qMax))) : ℝ≥0∞)⁻¹ *
          ∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
            ((PMF.uniformOfFintype T₆).bind fun (bg, gg, b₀, g₀Exp, bs, gs) =>
              let env := bbsRedEnvOfVecs P r n d qMax x true jStar.val bg gg b₀ g₀Exp bs gs es
              ((ProbOracleComp.runWith
                  (fun req st => ProbComp.eval (bbsRedHandler P r env req st))
                  (adversary n env.pre.pkWord) []).map Prod.fst).map
                fun forged =>
                  qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env forged)) true := by
  intro q T₆
  dsimp only [bbsQsdhIdealVecBranch]
  rw [PMF.bind_apply]
  simp only [PMF.uniformOfFintype_apply, tsum_fintype, ZMod.card]
  refine Finset.sum_congr rfl fun x _ => ?_; congr 1
  rw [PMF.bind_apply]
  simp only [PMF.uniformOfFintype_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun jStar _ => ?_; congr 1
  rw [← PMF.uniformOfFintype_map_equiv (bbsRedTupleEsSwapEquiv q r qMax),
    ← PMF.uniformOfFintype_prod (Fin qMax → ZMod q), PMF.bind_map, PMF.bind_bind, PMF.bind_apply]
  simp only [PMF.uniformOfFintype_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun es _ => ?_; congr 1
  rw [PMF.bind_map]
  exact congrArg (fun p => (PMF.bind (PMF.uniformOfFintype T₆) p) true)
    (funext fun ⟨_, _, _, _, _, _⟩ => rfl)

private theorem bbsRed_true_pt_win_le (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : ∀ (w₀ w₁ x : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d)),
      (adversary n (bbsRedKeyPK P d w₀ w₁ x wi)).IsQueryBounded qMax)
    (x : ZMod (P.G₀.order d)) (es : Fin qMax → ZMod (P.G₀.order d))
    (w : ZMod (P.G₀.order d) × ZMod (P.G₀.order d) × (Fin r → ZMod (P.G₀.order d))) :
    let q := P.G₀.order d
    ((ProbOracleComp.runWith (bbsTapeWordOracle P n d r
        (bbsRedKeyParams P d w.1 w.2.1 w.2.2) x es)
        (adversary n (bbsRedKeyPK P d w.1 w.2.1 x w.2.2)) []).map fun ((mW, sW), st) =>
      isMsgVector q r mW && !((st.map Prod.snd).contains mW) &&
        bbsVectorVerify P d r (bbsRedKeyPK P d w.1 w.2.1 x w.2.2) mW sW &&
        (bbsIsType1E q x sW (st.map Prod.fst) == false)) true ≤
      (∑ j₀ : Fin qMax, if w.2.1 ≠ 0 ∧ (∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0) then
          ((ProbOracleComp.runWith (bbsTapeWordOracle P n d r
              (bbsRedKeyParams P d w.1 w.2.1 w.2.2) x es)
              (adversary n (bbsRedKeyPK P d w.1 w.2.1 x w.2.2)) []).map
            (bbsType2WinE P d x w.1 w.2.1 w.2.2 es j₀ (es j₀))) true else 0) +
        (if w.2.1 = 0 then (1 : ℝ≥0∞) else 0) +
        (if ∀ j : Fin qMax, x + es j ≠ 0 then (0 : ℝ≥0∞) else 1) +
        (if ∀ j k : Fin qMax, j ≠ k → es j ≠ es k then (0 : ℝ≥0∞) else 1) := by
  intro q
  by_cases hw1 : w.2.1 = 0
  · rw [ite_eq_left hw1]
    exact (PMF.coe_le_one _ true).trans (le_add_self.trans (le_self_add.trans le_self_add))
  · by_cases hbg : ∀ j : Fin qMax, x + es j ≠ 0
    · by_cases hinj : ∀ j k : Fin qMax, j ≠ k → es j ≠ es k
      · refine le_trans (bbsRed_true_type2_pt_split P d r n qMax adversary hQ x w.1 w.2.1
          w.2.2 es hinj) ?_
        have hcond : ∀ j₀ : Fin qMax, w.2.1 ≠ 0 ∧ (∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0) :=
          fun _ => ⟨hw1, fun k _ => hbg k⟩
        rw [ite_eq_right hw1, ite_eq_left hbg, ite_eq_left hinj, add_zero, add_zero, add_zero]
        exact Finset.sum_le_sum fun j₀ _ => by rw [ite_eq_left (hcond j₀)]
      · rw [ite_eq_right hinj]; exact (PMF.coe_le_one _ true).trans le_add_self
    · rw [ite_eq_right hbg]
      exact (PMF.coe_le_one _ true).trans (le_add_self.trans le_self_add)

private theorem bbsRed_true_avg_type2_le (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : ∀ (w₀ w₁ x : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d)),
      (adversary n (bbsRedKeyPK P d w₀ w₁ x wi)).IsQueryBounded qMax) :
    let q := P.G₀.order d
    (bbsUniformWordGameType P d r adversary n false) true ≤
      (dyadicSize qMax : ℝ≥0∞) * (bbsQsdhIdealVecBranch P r n d qMax adversary true) true +
        (((qMax * qMax + 3 * qMax + 1 : ℕ) : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ +
          (qMax : ℝ≥0∞) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q
  let T₃ := ZMod q × ZMod q × (Fin r → ZMod q)
  rw [bbsRed_true_evalType_eq P d r n qMax adversary hQ]
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype]
  let errConst : ℝ≥0∞ := (qMax : ℝ≥0∞) * (2 * (q : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞))
  let badGoodInner (x : ZMod q) : ℝ≥0∞ :=
    ∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
      if ∀ j : Fin qMax, x + es j ≠ 0 then (0 : ℝ≥0∞) else 1
  let esInjInner : ℝ≥0∞ :=
    ∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
      if ∀ j k : Fin qMax, j ≠ k → es j ≠ es k then (0 : ℝ≥0∞) else 1
  let branchInner (x : ZMod q) : ℝ≥0∞ :=
    ∑ jStar : Fin (dyadicSize qMax),
      (↑(Fintype.card (Fin (dyadicSize qMax))) : ℝ≥0∞)⁻¹ *
        ∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
          ((PMF.uniformOfFintype (ZMod q × ZMod q × ZMod q × ZMod q ×
              (Fin r → ZMod q) × (Fin r → ZMod q))).bind fun (bg, gg, b₀, g₀Exp, bs, gs) =>
            let env := bbsRedEnvOfVecs P r n d qMax x true jStar.val bg gg b₀ g₀Exp bs gs es
            ((ProbOracleComp.runWith
                (fun req st => ProbComp.eval (bbsRedHandler P r env req st))
                (adversary n env.pre.pkWord) []).map Prod.fst).map
              fun forged => qsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env forged)) true
  have houter : ∀ x : ZMod q,
      (∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
        ∑ w : T₃, (↑(Fintype.card T₃) : ℝ≥0∞)⁻¹ *
          ((ProbOracleComp.runWith (bbsTapeWordOracle P n d r
              (bbsRedKeyParams P d w.1 w.2.1 w.2.2) x es)
              (adversary n (bbsRedKeyPK P d w.1 w.2.1 x w.2.2)) []).map fun ((mW, sW), st) =>
            isMsgVector q r mW && !((st.map Prod.snd).contains mW) &&
              bbsVectorVerify P d r (bbsRedKeyPK P d w.1 w.2.1 x w.2.2) mW sW &&
              (bbsIsType1E q x sW (st.map Prod.fst) == false)) true) ≤
      (dyadicSize qMax : ℝ≥0∞) * branchInner x + errConst + (q : ℝ≥0∞)⁻¹ +
        badGoodInner x + esInjInner := fun x => by
    refine le_trans (Finset.sum_le_sum fun es _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
        (bbsRed_true_pt_win_le P d r n qMax adversary hQ x es w) zero_le) zero_le) ?_
    simp only [mul_add, Finset.sum_add_distrib, uniform_sum_mul_const]
    exact add_le_add (add_le_add (add_le_add (bbsRed_true_avg_type2_inner_le P d r n qMax
      adversary hQ x) (le_of_eq bbsRed_true_w1Zero_prob_le)) le_rfl) le_rfl
  refine le_trans (Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (houter x) zero_le) ?_
  simp only [mul_add, Finset.sum_add_distrib]
  have hbr : (∑ x : ZMod q, (↑(Fintype.card (ZMod q)) : ℝ≥0∞)⁻¹ *
        ((dyadicSize qMax : ℝ≥0∞) * branchInner x)) =
      (dyadicSize qMax : ℝ≥0∞) * (bbsQsdhIdealVecBranch P r n d qMax adversary true) true := by
    rw [bbsRed_true_branch_sum_eq P d r n qMax adversary, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [ZMod.card, mul_left_comm]
  have hbg : (∑ x : ZMod q, (↑(Fintype.card (ZMod q)) : ℝ≥0∞)⁻¹ * badGoodInner x) ≤
      (qMax : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ := by
    refine uniform_sum_mul_le _ _ fun x => ?_
    refine le_trans ?_ (succProbability_type1_badGood_le qMax x)
    simp only [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
    refine Finset.sum_le_sum fun es _ => ?_
    by_cases h : ∀ j : Fin qMax, x + es j ≠ 0
    · simp [h]
    · have h' : ∃ j : Fin qMax, x + es j = 0 := by_contra fun hn => h fun j hj => hn ⟨j, hj⟩
      simp [h, h']
  have hinjB : (∑ x : ZMod q, (↑(Fintype.card (ZMod q)) : ℝ≥0∞)⁻¹ * esInjInner) ≤
      ((qMax * qMax : ℕ) : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ :=
    uniform_sum_mul_le _ _ fun _ => bbsRed_true_esInj_prob_le
  have hsum1 : ∀ c : ℝ≥0∞, (∑ _x : ZMod q, (↑(Fintype.card (ZMod q)) : ℝ≥0∞)⁻¹ * c) = c :=
    fun c => uniform_sum_mul_const (α := ZMod q) c
  conv_lhs => rw [hbr, hsum1, hsum1]
  dsimp only [errConst]
  have hcoeff : (qMax : ℝ≥0∞) * (2 * (q : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) +
      ((q : ℝ≥0∞)⁻¹ + ((qMax : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ +
        ((qMax * qMax : ℕ) : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹)) =
      ((qMax * qMax + 3 * qMax + 1 : ℕ) : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ +
        (qMax : ℝ≥0∞) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring
  refine le_trans (add_le_add (add_le_add le_rfl hbg) hinjB) ?_
  rw [← hcoeff]
  simp only [add_assoc]
  exact le_rfl

private theorem succProbability_type2_le_branchTrue (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : ∀ (w₀ w₁ x : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d)),
      (adversary n (bbsRedKeyPK P d w₀ w₁ x wi)).IsQueryBounded qMax) :
    let q := P.G₀.order d
    (Game.succProbability (bbsUniformWordGameType P d r adversary n false) : ℝ) ≤
      (dyadicSize qMax : ℝ) *
        (Game.succProbability (bbsQsdhIdealVecBranch P r n d qMax adversary true) : ℝ) +
        ((qMax * qMax + 3 * qMax + 1 : ℕ) : ℝ) / q + (qMax : ℝ) / 2 ^ n := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hprime.elim.ne_zero
  have hinvNe : (q : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hq0
  have hbrNe : (bbsQsdhIdealVecBranch P r n d qMax adversary true) true ≠ ⊤ :=
    (lt_of_le_of_lt (PMF.coe_le_one _ true) ENNReal.one_lt_top).ne
  have hne : (dyadicSize qMax : ℝ≥0∞) * (bbsQsdhIdealVecBranch P r n d qMax adversary true) true +
      (((qMax * qMax + 3 * qMax + 1 : ℕ) : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ +
        (qMax : ℝ≥0∞) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hbrNe,
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hinvNe,
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top⟩⟩
  have hleReal := ENNReal.toReal_mono hne (bbsRed_true_avg_type2_le P d r n qMax adversary hQ)
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hbrNe)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hinvNe,
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top⟩),
    ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hinvNe)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal,
    ← Game.coe_succProbability_ennreal, ← Game.coe_succProbability_ennreal,
    ENNReal.coe_toReal, ENNReal.coe_toReal] at hleReal
  simpa [div_eq_mul_inv, add_assoc, NNReal.coe_div] using hleReal

private theorem succProbability_le_of_closeTo {g₁ g₂ : Game} {ε : ℝ≥0}
    (h : CloseTo g₁ g₂ (ε : ℝ≥0∞)) :
    (Game.succProbability g₁ : ℝ) ≤ (Game.succProbability g₂ : ℝ) + (ε : ℝ) := by
  have hpmf := h {true}
  simp only [PMF.toOuterMeasure_apply_singleton] at hpmf
  have hne : g₂ true ≠ ⊤ := (lt_of_le_of_lt (PMF.coe_le_one _ true) ENNReal.one_lt_top).ne
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne, ENNReal.coe_ne_top⟩) hpmf
  rw [ENNReal.toReal_add hne ENNReal.coe_ne_top, ← Game.coe_succProbability_ennreal,
    ← Game.coe_succProbability_ennreal, ENNReal.coe_toReal, ENNReal.coe_toReal,
    ENNReal.coe_toReal] at hreal
  exact hreal

private theorem bbsVectorEufCmaFixed_coeff_alg (q qMax r n : ℕ) :
    (((r + 3 : ℕ) : ℝ) / 2 ^ n + (qMax : ℝ) * (1 / 2 ^ n + 1 / (q : ℝ))) +
      (((2 * qMax + 1 : ℕ) : ℝ) / q +
        (((qMax * qMax + 3 * qMax + 1 : ℕ) : ℝ) / q + (qMax : ℝ) / 2 ^ n)) +
      ((4 * qMax + 6 : ℕ) : ℝ) * (((qMax + 2 * r + 4 : ℕ) : ℝ) / 2 ^ n) =
      ((qMax * qMax + 6 * qMax + 2 : ℕ) : ℝ) / q +
        ((2 * qMax + r + 3 + (4 * qMax + 6) * (qMax + 2 * r + 4) : ℕ) : ℝ) / 2 ^ n := by
  push_cast; ring

private theorem succProbability_bbsVectorEufCmaFixed_le (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : ∀ (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d) (x : ZMod (P.G₀.order d)),
      (adversary n (encPKPayload ((P.G₀.encode d g₀, P.G₀.encode d h₀,
        List.ofFn fun i => P.G₀.encode d (h i)),
        P.G₁.encode d (x • P.G₁.generator d)))).IsQueryBounded qMax) :
    let q := P.G₀.order d
    (Game.succProbability (bbsVectorEufCmaFixed P d r adversary n) : ℝ) ≤
      ((4 * qMax + 6 : ℕ) : ℝ) *
        (Game.succProbability (qsdhExperiment P.toPairingGroupFamily d qMax
          (bbsToQSDHAdversary P r adversary) n) : ℝ) +
        ((qMax * qMax + 6 * qMax + 2 : ℕ) : ℝ) / q +
        ((2 * qMax + r + 3 + (4 * qMax + 6) * (qMax + 2 * r + 4) : ℕ) : ℝ) / 2 ^ n := by
  intro q
  have hgame1 : (Game.succProbability (bbsVectorEufCmaFixed P d r adversary n) : ℝ) ≤
      (Game.succProbability (bbsUniformWordGame P d r adversary n) : ℝ) +
        (((r + 3 : ℕ) : ℝ) / 2 ^ n + (qMax : ℝ) * (1 / 2 ^ n + 1 / (q : ℝ))) := by
    simpa [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_one] using
      succProbability_le_of_closeTo
        (bbsVectorEufCmaFixed_closeTo_uniform P n d r qMax adversary hQ).symm
  have hsplitR : (Game.succProbability (bbsUniformWordGame P d r adversary n) : ℝ) ≤
      (Game.succProbability (bbsUniformWordGameType P d r adversary n true) : ℝ) +
        (Game.succProbability (bbsUniformWordGameType P d r adversary n false) : ℝ) := by
    exact_mod_cast bbsUniformWordGame_succ_le_type1_add_type2 P d r adversary n
  have ht1 := succProbability_type1_le_branchFalse P d r n qMax adversary
    fun w₀ w₁ x wi => hQ _ _ _ x
  have ht2 := succProbability_type2_le_branchTrue P d r n qMax adversary
    fun w₀ w₁ x wi => hQ _ _ _ x
  have hhalf := succProbability_qsdhIdealVecGame_eq_half P r n d qMax adversary
  change (Game.succProbability (bbsQsdhIdealVecGame P r n d qMax adversary) : ℝ) =
    ((1 : ℝ) / 2) * (Game.succProbability
        (bbsQsdhIdealVecBranch P r n d qMax adversary false) : ℝ) +
      ((1 : ℝ) / 2) * (Game.succProbability
        (bbsQsdhIdealVecBranch P r n d qMax adversary true) : ℝ)
    at hhalf
  have hgame2 : (Game.succProbability (bbsQsdhIdealVecGame P r n d qMax adversary) : ℝ) ≤
      (Game.succProbability (qsdhExperiment P.toPairingGroupFamily d qMax
        (bbsToQSDHAdversary P r adversary) n) : ℝ) + ((qMax + 2 * r + 4 : ℕ) : ℝ) / 2 ^ n := by
    simpa [NNReal.coe_div] using
      succProbability_le_of_closeTo (bbsQsdhExp_closeTo_vecGame P r n d qMax adversary)
  have hdy : (dyadicSize qMax : ℝ) ≤ (2 * (qMax + 1) : ℕ) := by exact_mod_cast dyadicSize_le qMax
  have hbr1 : (Game.succProbability (bbsQsdhIdealVecBranch P r n d qMax adversary false) : ℝ) ≤
      2 * (Game.succProbability (bbsQsdhIdealVecGame P r n d qMax adversary) : ℝ) := by
    have : 0 ≤ (Game.succProbability (bbsQsdhIdealVecBranch P r n d qMax adversary true) : ℝ) :=
      NNReal.coe_nonneg _
    linarith [hhalf]
  have hbr2 : (Game.succProbability (bbsQsdhIdealVecBranch P r n d qMax adversary true) : ℝ) ≤
      2 * (Game.succProbability (bbsQsdhIdealVecGame P r n d qMax adversary) : ℝ) := by
    have : 0 ≤ (Game.succProbability (bbsQsdhIdealVecBranch P r n d qMax adversary false) : ℝ) :=
      NNReal.coe_nonneg _
    linarith [hhalf]
  have hmul : (dyadicSize qMax : ℝ) *
      (Game.succProbability (bbsQsdhIdealVecBranch P r n d qMax adversary true) : ℝ) ≤
      ((4 * qMax + 4 : ℕ) : ℝ) *
        (Game.succProbability (bbsQsdhIdealVecGame P r n d qMax adversary) : ℝ) := by
    calc (dyadicSize qMax : ℝ) * _
        ≤ (2 * (qMax + 1) : ℕ) *
            (2 * (Game.succProbability (bbsQsdhIdealVecGame P r n d qMax adversary) : ℝ)) :=
          mul_le_mul hdy hbr2 (NNReal.coe_nonneg _) (Nat.cast_nonneg _)
      _ = ((4 * qMax + 4 : ℕ) : ℝ) *
            (Game.succProbability (bbsQsdhIdealVecGame P r n d qMax adversary) : ℝ) := by
          push_cast; ring
  have hmul2 := mul_le_mul_of_nonneg_left hgame2 (Nat.cast_nonneg (4 * qMax + 6 : ℕ))
  have halg := bbsVectorEufCmaFixed_coeff_alg q qMax r n
  have hcoef : (2 : ℝ) * (Game.succProbability (bbsQsdhIdealVecGame P r n d qMax adversary) : ℝ) +
      ((4 * qMax + 4 : ℕ) : ℝ) *
        (Game.succProbability (bbsQsdhIdealVecGame P r n d qMax adversary) : ℝ) =
      ((4 * qMax + 6 : ℕ) : ℝ) *
        (Game.succProbability (bbsQsdhIdealVecGame P r n d qMax adversary) : ℝ) := by
    push_cast; ring
  linarith [hgame1, hsplitR, ht1, ht2, hbr1, hmul, hcoef, hmul2, halg]

private theorem isQueryBounded_mono {Operation β : Type}
    {prog : WordOracleComp Operation β} {Q₁ Q₂ : ℕ} (hle : Q₁ ≤ Q₂)
    (hQ : prog.IsQueryBounded Q₁) : prog.IsQueryBounded Q₂ := by
  classical
  exact (ProbOracleComp.isCostBounded_iff_transcript_cost_le).mpr
    fun _ oracle _ _ _ _ hmem => by
      simpa using (hQ.length_transcript_le oracle hmem).trans hle

private theorem succProbability_bind_linear_le {α : Type} (μ : PMF α)
    (G₁ G₂ : α → Game) (c ε : ℝ≥0)
    (h : ∀ a ∈ μ.support, (Game.succProbability (G₁ a) : ℝ) ≤
      (c : ℝ) * (Game.succProbability (G₂ a) : ℝ) + (ε : ℝ)) :
    (Game.succProbability (μ.bind G₁) : ℝ) ≤
      (c : ℝ) * (Game.succProbability (μ.bind G₂) : ℝ) + (ε : ℝ) := by
  have hE : ∀ a, μ a * (G₁ a) true ≤ μ a * ((c : ℝ≥0∞) * (G₂ a) true + (ε : ℝ≥0∞)) := by
    intro a
    by_cases ha : a ∈ μ.support
    · refine mul_le_mul_of_nonneg_left ?_ zero_le
      have hnn : Game.succProbability (G₁ a) ≤ c * Game.succProbability (G₂ a) + ε := by
        exact_mod_cast h a ha
      simpa only [Game.coe_succProbability_ennreal, ENNReal.coe_add, ENNReal.coe_mul] using
        ENNReal.coe_le_coe.mpr hnn
    · simp only [PMF.mem_support_iff, not_not] at ha
      simp [ha]
  have hsum : (μ.bind G₁) true ≤ (c : ℝ≥0∞) * (μ.bind G₂) true + (ε : ℝ≥0∞) := by
    calc (μ.bind G₁) true
        = ∑' a, μ a * (G₁ a) true := PMF.bind_apply μ G₁ true
      _ ≤ ∑' a, (μ a * ((c : ℝ≥0∞) * (G₂ a) true) + μ a * (ε : ℝ≥0∞)) := by
          simpa only [mul_add] using tsum_le_tsum fun a => hE a
      _ = (∑' a, μ a * ((c : ℝ≥0∞) * (G₂ a) true)) + (∑' a, μ a * (ε : ℝ≥0∞)) := tsum_add
      _ = (c : ℝ≥0∞) * (μ.bind G₂) true + (ε : ℝ≥0∞) := by
          congr 1
          · rw [PMF.bind_apply, ← ENNReal.tsum_mul_left]
            exact tsum_congr fun a => by rw [mul_left_comm]
          · rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
  have hcoe : ((Game.succProbability (μ.bind G₁) : ℝ≥0) : ℝ≥0∞) ≤
      ((c * Game.succProbability (μ.bind G₂) + ε : ℝ≥0) : ℝ≥0∞) := by
    simpa only [Game.coe_succProbability_ennreal, ENNReal.coe_add, ENNReal.coe_mul] using hsum
  exact_mod_cast ENNReal.coe_le_coe.mp hcoe

private def bbsPKUpper (c₀ c₁ d₀ d₁ r L : ℕ) : ℕ :=
  let B₀ := c₀ * (L + 1) ^ d₀
  let B₁ := c₁ * (L + 1) ^ d₁
  2 * (2 * B₀ + 2 * (2 * B₀ + r * (2 * B₀ + 1) + 2) + 2) + B₁ + 2

private theorem computableInPolyTime_bbsQBound (P : PairingGroupFamily)
    (c₀ c₁ d₀ d₁ r cq dq : ℕ) :
    ComputableInPolyTime
      (fun p : ℕ × P.G₀.Desc => cq * (p.1 + bbsPKLenBound P c₀ c₁ d₀ d₁ r p.2 + 2) ^ dq)
      (encProd encUnary P.G₀.encDesc) encUnary := by
  let E := encProd encUnary P.G₀.encDesc
  have _hn : ComputableInPolyTime (fun p : ℕ × P.G₀.Desc => p.1) E encUnary :=
    ComputableInPolyTime.fst encUnary P.G₀.encDesc
  have _hpk : ComputableInPolyTime
      (fun p : ℕ × P.G₀.Desc => bbsPKLenBound P c₀ c₁ d₀ d₁ r p.2) E encUnary :=
    (computableInPolyTime_bbsPKLenBound P c₀ c₁ d₀ d₁ r).comp
      (ComputableInPolyTime.snd encUnary P.G₀.encDesc)
  fun_prop

private theorem bbsVectorEufCmaFixed_succ_le_upper (P : DecodablePairingGroupFamily)
    {c₀ c₁ d₀ d₁ : ℕ}
    (hbound₀ : ∀ d : P.G₀.Desc, ∀ u : P.G₀.Carrier d,
      (P.G₀.encode d u).length ≤ c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀)
    (hbound₁ : ∀ d : P.G₀.Desc, ∀ u : P.G₁.Carrier d,
      (P.G₁.encode d u).length ≤ c₁ * ((P.G₀.encDesc d).length + 1) ^ d₁)
    (r cq dq : ℕ) (upper lower : ℕ → ℕ) (hlowerPos : ∀ n, 0 < lower n)
    (adversary : Forger)
    (hqb : ∀ n inp, (adversary n inp).IsQueryBounded (cq * (n + inp.length + 2) ^ dq))
    (n : ℕ) (d : P.G₀.Desc) (hdesc : (P.G₀.encDesc d).length ≤ upper n)
    (hord : lower n ≤ P.G₀.order d) :
    let qBound : ℕ → P.G₀.Desc → ℕ :=
      fun n d => cq * (n + bbsPKLenBound P.toPairingGroupFamily c₀ c₁ d₀ d₁ r d + 2) ^ dq
    let Qn : ℕ := cq * (n + bbsPKUpper c₀ c₁ d₀ d₁ r (upper n) + 2) ^ dq
    (Game.succProbability (bbsVectorEufCmaFixed P d r adversary n) : ℝ) ≤
      ((4 * Qn + 6 : ℕ) : ℝ) *
        (Game.succProbability (qsdhExperiment P.toPairingGroupFamily d (qBound n d)
          (bbsToQSDHAdversary P r adversary) n) : ℝ) +
        ((((Qn * Qn + 6 * Qn + 2 : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / lower n) +
          ((2 * Qn + r + 3 + (4 * Qn + 6) * (Qn + 2 * r + 4) : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ) := by
  intro qBound Qn
  have hQ : ∀ (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d) (x : ZMod (P.G₀.order d)),
      (adversary n (encPKPayload ((P.G₀.encode d g₀, P.G₀.encode d h₀,
        List.ofFn fun i => P.G₀.encode d (h i)),
        P.G₁.encode d (x • P.G₁.generator d)))).IsQueryBounded (qBound n d) := by
    intro g₀ h₀ h x
    have hlen := bbsPKWord_length_le P.toPairingGroupFamily hbound₀ hbound₁ d r g₀ h₀ h
      (x • P.G₁.generator d)
    exact isQueryBounded_mono (Nat.mul_le_mul_left cq (Nat.pow_le_pow_left (by omega) dq))
      (hqb n _)
  have hle := succProbability_bbsVectorEufCmaFixed_le P d r n (qBound n d) adversary hQ
  have hqBound : qBound n d ≤ Qn := by
    dsimp only [qBound, Qn, bbsPKLenBound, bbsPKUpper]
    gcongr
  have hinv : (1 : ℝ) / (P.G₀.order d : ℝ) ≤ (1 : ℝ) / (lower n : ℝ) :=
    one_div_le_one_div_of_le (Nat.cast_pos.mpr (hlowerPos n)) (by exact_mod_cast hord)
  have hqReal : (qBound n d : ℝ) ≤ (Qn : ℝ) := by exact_mod_cast hqBound
  have hq0 : (0 : ℝ) ≤ (qBound n d : ℝ) := Nat.cast_nonneg _
  have hmulQ : ((4 * qBound n d + 6 : ℕ) : ℝ) *
      (Game.succProbability (qsdhExperiment P.toPairingGroupFamily d (qBound n d)
        (bbsToQSDHAdversary P r adversary) n) : ℝ) ≤
      ((4 * Qn + 6 : ℕ) : ℝ) *
        (Game.succProbability (qsdhExperiment P.toPairingGroupFamily d (qBound n d)
          (bbsToQSDHAdversary P r adversary) n) : ℝ) := by
    gcongr
  have hcast : ((((Qn * Qn + 6 * Qn + 2 : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / lower n) +
        ((2 * Qn + r + 3 + (4 * Qn + 6) * (Qn + 2 * r + 4) : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ) =
      ((Qn * Qn + 6 * Qn + 2 : ℕ) : ℝ) * (1 / (lower n : ℝ)) +
        ((2 * Qn + r + 3 + (4 * Qn + 6) * (Qn + 2 * r + 4) : ℕ) : ℝ) / 2 ^ n := by
    push_cast; rfl
  rw [hcast]
  calc (Game.succProbability (bbsVectorEufCmaFixed P d r adversary n) : ℝ)
      ≤ ((4 * qBound n d + 6 : ℕ) : ℝ) *
          (Game.succProbability (qsdhExperiment P.toPairingGroupFamily d (qBound n d)
            (bbsToQSDHAdversary P r adversary) n) : ℝ) +
          ((qBound n d * qBound n d + 6 * qBound n d + 2 : ℕ) : ℝ) / (P.G₀.order d : ℝ) +
          ((2 * qBound n d + r + 3 + (4 * qBound n d + 6) * (qBound n d + 2 * r + 4) : ℕ) : ℝ) /
            2 ^ n := hle
    _ ≤ ((4 * Qn + 6 : ℕ) : ℝ) *
          (Game.succProbability (qsdhExperiment P.toPairingGroupFamily d (qBound n d)
            (bbsToQSDHAdversary P r adversary) n) : ℝ) +
          ((Qn * Qn + 6 * Qn + 2 : ℕ) : ℝ) * (1 / (lower n : ℝ)) +
          ((2 * Qn + r + 3 + (4 * Qn + 6) * (Qn + 2 * r + 4) : ℕ) : ℝ) / 2 ^ n := by
        rw [div_eq_mul_one_div ((qBound n d * qBound n d + 6 * qBound n d + 2 : ℕ) : ℝ)
          (P.G₀.order d : ℝ)]
        push_cast
        gcongr
    _ = _ := by ring

/-- Word-level adaptive EUF-CMA security of vector BBS+ signatures under `QSDHHard`: against any
uniform oracle-PPT word forger `adversary` querying the vector signing oracle over
`(ZMod (P.G₀.order d)) ^ r`, for any setup distribution `setup` with polynomially bounded group
descriptions and inverse-negligible prime orders, the probability of a valid forgery on an
unqueried message vector is negligible. -/
theorem bbsVectorEufCma_of_qsdhHard (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (r : ℕ)
    (hdescBound : ∃ upper : ℕ → ℕ, PolynomiallyBounded upper ∧
      ∀ n, ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ upper n)
    (horder : ∃ lower : ℕ → ℕ, (∀ n, 0 < lower n) ∧
      Negligible (fun n => (1 : ℝ≥0) / lower n) ∧
      ∀ n, ∀ d ∈ (setup n).support, lower n ≤ P.G₀.order d)
    (hHard : QSDHHard P.toPairingGroupFamily setup)
    (adversary : Forger) (hadv : IsOraclePPT (encProd encBits encBits) adversary) :
    Negligible fun n => Game.succProbability (bbsVectorEufCmaGame P setup r adversary n) := by
  obtain ⟨c₀, d₀, hbound₀⟩ := P.G₀.exists_length_encode_le
  obtain ⟨c₁, d₁, hbound₁⟩ := P.G₁.toFamily.exists_length_encode_le
  obtain ⟨cq, dq, hqb⟩ := hadv.query_bounds
  obtain ⟨upper, hupperPoly, hupper⟩ := hdescBound
  obtain ⟨lower, hlowerPos, hlowerNeg, hlower⟩ := horder
  let qBound : ℕ → P.G₀.Desc → ℕ :=
    fun n d => cq * (n + bbsPKLenBound P.toPairingGroupFamily c₀ c₁ d₀ d₁ r d + 2) ^ dq
  let red := bbsToQSDHAdversary P r adversary
  have hredNeg : Negligible fun n =>
      Game.succProbability (qsdhGame P.toPairingGroupFamily setup qBound red n) :=
    hHard qBound (computableInPolyTime_bbsQBound P.toPairingGroupFamily c₀ c₁ d₀ d₁ r cq dq)
      red (isPPT_bbsToQSDHAdversary P r adversary hadv)
  let polyQ : ℕ → ℕ := fun n => cq * (n + bbsPKUpper c₀ c₁ d₀ d₁ r (upper n) + 2) ^ dq
  have hpkPoly : PolynomiallyBounded fun n => bbsPKUpper c₀ c₁ d₀ d₁ r (upper n) := by
    dsimp only [bbsPKUpper]; fun_prop
  have hpolyQ : PolynomiallyBounded polyQ := by fun_prop
  let err : ℕ → ℝ≥0 := fun n =>
    ((polyQ n * polyQ n + 6 * polyQ n + 2 : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / lower n) +
      ((2 * polyQ n + r + 3 + (4 * polyQ n + 6) * (polyQ n + 2 * r + 4) : ℕ) : ℝ≥0) / 2 ^ n
  have herrNeg : Negligible err :=
    (hlowerNeg.polynomiallyBounded_mul (by fun_prop : PolynomiallyBounded
        fun n => polyQ n * polyQ n + 6 * polyQ n + 2)).add
      ((by fun_prop : PolynomiallyBounded fun n =>
          2 * polyQ n + r + 3 + (4 * polyQ n + 6) * (polyQ n + 2 * r + 4)).negligible_div_two_pow)
  have hmulNeg : Negligible fun n => ((4 * polyQ n + 6 : ℕ) : ℝ≥0) *
      Game.succProbability (qsdhGame P.toPairingGroupFamily setup qBound red n) :=
    hredNeg.polynomiallyBounded_mul (by fun_prop : PolynomiallyBounded fun n => 4 * polyQ n + 6)
  refine negligible_of_le (hmulNeg.add herrNeg) fun n => ?_
  have hreal := succProbability_bind_linear_le (setup n)
    (fun d => bbsVectorEufCmaFixed P d r adversary n)
    (fun d => qsdhExperiment P.toPairingGroupFamily d (qBound n d) red n)
    ((4 * polyQ n + 6 : ℕ) : ℝ≥0) (err n) fun d hd =>
    bbsVectorEufCmaFixed_succ_le_upper P hbound₀ hbound₁ r cq dq upper lower hlowerPos adversary
      (fun n inp => (hqb n inp).1) n d (hupper n d hd) (hlower n d hd)
  exact_mod_cast hreal

end Cslib.Crypto.BBSPlusSig
