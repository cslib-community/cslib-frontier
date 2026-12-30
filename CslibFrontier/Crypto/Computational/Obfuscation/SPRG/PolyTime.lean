/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.NormalForm
public import CslibFrontier.Crypto.Computational.Obfuscation.SPRG.Construction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Ring

/-!
# Polynomial-time compiler, evaluator, and seed-assembly certificates for JLS21 `sPRG`

Certifies the deterministic polynomial-time components required to instantiate the frozen
`Cslib.Crypto.Obfuscation.SPRG.SPRGScheme` interface and discharge `SPRGScheme.IsPPT`:

1. **Runtime schedule certificates (`computableInPolyTime_lpnNoiseNum`, `secDim_poly`,
   `sampleLen_poly`, `outLen_poly`, `numBuckets_poly`, `prime_param_poly`):** uniform
   polynomial-time computation of every `(κ, n)` parameter and dyadic LPN noise numerator.
2. **Sparse `(arith-NC⁰, deg 2)` compiler (`genPoly_poly`, `toSPRGScheme`):** certifies
   linear-form expansion (`linFormRawTermsAux`), canonical bucket-slot computation
   (`canonicalSlotNat`), and sparse-term encoding, instantiating
   `JLS21SPRGParams.toSPRGScheme : SPRGScheme`.
3. **Evaluator and deterministic seed-assembly certificates (`eval_poly`, `computeSeedCore_poly`,
   `assembleSeedsWordFromCore_poly`):** certifies sparse-polynomial word evaluation for `Eval'`
   and the deterministic word-level seed encoder consumed by `SdSamp'`.

## Main definitions

* `Cslib.Crypto.Obfuscation.SPRG.JLS21SPRGParams.toSPRGScheme`: full `SPRGScheme` instantiation.
* `Cslib.Crypto.Obfuscation.SPRG.SeedCtx`, `SeedCore`, `computeSeedCore`,
  `assembleSeedsWordFromCore`: word-level deterministic seed-assembly encoder.

## Main results

* `Cslib.Crypto.Obfuscation.SPRG.computableInPolyTime_lpnNoiseNum`: binary `lpnNoiseNum`
  certificate.
* `Cslib.Crypto.Obfuscation.SPRG.JLS21SPRGParams.genPoly_poly`: `HasArithNC0Deg2.genPoly_poly`.
* `Cslib.Crypto.Obfuscation.SPRG.JLS21SPRGParams.eval_poly`: `SPRGScheme.IsPPT.eval_poly`.
* `Cslib.Crypto.Obfuscation.SPRG.computeSeedCore_poly`, `assembleSeedsWordFromCore_poly`:
  polynomial-time certificates for deterministic `SdSamp'` seed assembly.

## References

* [A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded
  Assumptions*][JainLinSahai2021], STOC 2021 (`arXiv:2008.09317v1`), Definitions 3.1-3.3
  (pp. 7-8) and Section 4 (pp. 10-19).
* Directly builds on in-repo `cslib-frontier` modules
  (`https://github.com/cslib-community/cslib-frontier`, Apache-2.0, commit
  `84cdd93364589aee75231ce618c04f24e4182372`):
  `CslibFrontier/Crypto/Computational/LWE/NormalForm.lean` (Samuel Schlesinger, real-roots),
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Int/Binary.lean`
  (Samuel Schlesinger, Karn Seth),
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Nat/BinaryDiv.lean`
  (Samuel Schlesinger, Karn Seth),
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Nat/NthRoot.lean`
  (Christian Reitwiessner), and
  `CslibFrontier/Foundations/Data/List/OfFn.lean` (OpenAI, Karn Seth, Samuel Schlesinger).
-/

public section

namespace Cslib.Crypto.Obfuscation.SPRG

open Cslib Cslib.Crypto Cslib.Crypto.FieldLPN
open Turing.MultiTapeTM
open scoped BigOperators _root_.Matrix

/-! ### 1. Runtime schedule and matrix/vector decoding certificates -/

/-- `lpnNoiseNum δNum δDen ℓ κ` is computable in binary polynomial time from unary `(κ, ℓ)`. -/
theorem computableInPolyTime_lpnNoiseNum {δNum δDen : ℕ} :
    ComputableInPolyTime (fun p : ℕ × ℕ => lpnNoiseNum δNum δDen p.2 p.1)
      (encProd encUnary encUnary) encNat := by
  have hite : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        if p.2 == 0 then 0 else Nat.nthRoot δDen (2 ^ (p.1 * δDen) / p.2 ^ δNum))
      (encProd encUnary encUnary) encNat := by polytime
  refine hite.of_enc_eq fun p => congrArg encNat ?_
  dsimp only [lpnNoiseNum]
  by_cases h0 : p.2 = 0 <;> simp [h0]

private theorem decodeNatList_encFinNatVec {m B : ℕ} (φ : Fin m → Fin B) :
    (Decoder.list Decoder.nat).decode (encFinNatVec m B φ) = finVecToNatList φ := by
  simp only [encFinNatVec, finVecToNatList, Function.Embedding.coeFn_mk,
    (Decoder.list Decoder.nat).decode_enc]

namespace JLS21SPRGParams
variable (P : JLS21SPRGParams)

/-- Uniform polynomial-time computability of `P.secDim` on `encSPRGParam`. -/
theorem secDim_poly :
    ComputableInPolyTime (fun p : SPRGParam => P.secDim p.secParam p.seedParam)
      encSPRGParam encUnary := by
  have hrt := ComputableInPolyTime.unary_nthRoot (halfDeg P.prg.zDegree)
  unfold secDim
  polytime

/-- Uniform polynomial-time computability of `P.sampleLen` on `encSPRGParam`. -/
theorem sampleLen_poly :
    ComputableInPolyTime (fun p : SPRGParam => P.sampleLen p.secParam p.seedParam)
      encSPRGParam encUnary := by
  have hsd := P.secDim_poly
  unfold sampleLen
  polytime

/-- Uniform polynomial-time computability of `P.outLen` on `encSPRGParam`. -/
theorem outLen_poly :
    ComputableInPolyTime (fun p : SPRGParam => P.outLen p.secParam p.seedParam)
      encSPRGParam encUnary := by
  have hrt := ComputableInPolyTime.unary_nthRoot P.stretchDen
  have hsl := P.sampleLen_poly
  unfold outLen
  polytime

private theorem bucketScale_poly :
    ComputableInPolyTime
      (fun p : SPRGParam => max 1 (Nat.nthRoot P.rootExp (P.secDim p.secParam p.seedParam)))
      encSPRGParam encUnary := by
  have hrt := ComputableInPolyTime.unary_nthRoot P.rootExp
  have hsd := P.secDim_poly
  polytime

/-- Uniform polynomial-time computability of `(P.bucketParams κ n).numBuckets`. -/
theorem numBuckets_poly :
    ComputableInPolyTime
      (fun p : SPRGParam => (P.bucketParams p.secParam p.seedParam).numBuckets)
      encSPRGParam encUnary := by
  have hol := P.outLen_poly
  have hbs := P.bucketScale_poly
  unfold bucketParams jlsBucketParams
  polytime

private theorem matDim_poly :
    ComputableInPolyTime
      (fun p : SPRGParam => (P.bucketParams p.secParam p.seedParam).matDim)
      encSPRGParam encUnary := by
  have hbs := P.bucketScale_poly
  unfold bucketParams jlsBucketParams
  polytime

private theorem rankCap_poly :
    ComputableInPolyTime
      (fun p : SPRGParam => (P.bucketParams p.secParam p.seedParam).rankCap)
      encSPRGParam encUnary := by
  unfold bucketParams jlsBucketParams
  polytime

private theorem badCap_poly :
    ComputableInPolyTime
      (fun p : SPRGParam => (P.bucketParams p.secParam p.seedParam).badCap)
      encSPRGParam encUnary := by
  have hol := P.outLen_poly
  have hbs := P.bucketScale_poly
  unfold bucketParams jlsBucketParams
  polytime

/-- Uniform polynomial-time computability of `P.prime p.secParam` on `encSPRGParam`. -/
theorem prime_param_poly :
    ComputableInPolyTime (fun p : SPRGParam => P.prime p.secParam) encSPRGParam encNat := by
  have hp := P.prime_poly
  polytime

end JLS21SPRGParams

/-! ### 2. `linFormRawTermsAux`, `canonicalSlotNat`, `genPoly_poly`, and `toSPRGScheme` -/

private structure LinFormCtx where
  prime : ℕ
  secDim : ℕ
  aRows : List (List ℕ)
  vars : List ℕ

private enc_structure encLinFormCtx : LinFormCtx where
  prime : encNat, secDim : encUnary, aRows : (encList (encList encNat)),
  vars : (encList encUnary)

private theorem linFormRawTermsAux_poly :
    ∀ h : ℕ, ComputableInPolyTime
      (fun x : LinFormCtx => linFormRawTermsAux x.prime x.secDim x.aRows h x.vars)
      encLinFormCtx (encList encRawLinTerm)
  | 0 => by
    unfold linFormRawTermsAux
    polytime
  | h + 1 => by
    have ih := linFormRawTermsAux_poly h
    have htail : ComputableInPolyTime
        (fun x : LinFormCtx => linFormRawTermsAux x.prime x.secDim x.aRows h (x.vars.drop 1))
        encLinFormCtx (encList encRawLinTerm) :=
      ih.comp (by polytime : ComputableInPolyTime
        (fun x : LinFormCtx => LinFormCtx.mk x.prime x.secDim x.aRows (x.vars.drop 1))
        encLinFormCtx encLinFormCtx)
    have hite : ComputableInPolyTime
        (fun x : LinFormCtx =>
          if x.vars.length == 0 then
            (linFormRawTermsAux x.prime x.secDim x.aRows h (x.vars.drop 1)).map fun t =>
              RawLinTerm.mk t.coeff t.pubVars (x.secDim + (x.secDim + 1) * t.privIdx)
          else
            (linFormRawTermsAux x.prime x.secDim x.aRows h (x.vars.drop 1)).flatMap fun t =>
              ((List.range x.secDim).map fun c =>
                let negA :=
                  (x.prime - ((x.aRows.getD (x.vars.getD 0 0) []).getD c 0 % x.prime)) % x.prime
                RawLinTerm.mk ((negA * t.coeff) % x.prime) t.pubVars
                  (c + (x.secDim + 1) * t.privIdx)) ++
              [RawLinTerm.mk t.coeff (x.vars.getD 0 0 :: t.pubVars)
                (x.secDim + (x.secDim + 1) * t.privIdx)])
        encLinFormCtx (encList encRawLinTerm) := by polytime
    refine hite.of_enc_eq fun x => congrArg (encList encRawLinTerm) ?_
    cases hx : x.vars <;> simp [linFormRawTermsAux]

/-- Bucket parameters bundled with the decoded hash-map list `φList`. -/
structure BucketCtx where
  /-- Output length `m`. -/
  outLen : ℕ
  /-- Number of buckets `B`. -/
  numBuckets : ℕ
  /-- Square matrix dimension `s`. -/
  matDim : ℕ
  /-- Per-bucket rank cap `t`. -/
  rankCap : ℕ
  /-- Global bad-output cap `T`. -/
  badCap : ℕ
  /-- Decoded list representation of `φ`. -/
  phiList : List ℕ

/-- Framed encoding of `BucketCtx`. -/
enc_structure encBucketCtx : BucketCtx where
  outLen : encUnary, numBuckets : encUnary, matDim : encUnary, rankCap : encUnary,
  badCap : encUnary, phiList : (encList encNat)

/-- Forget `phiList` to recover `BucketParams`. -/
@[expose] def BucketCtx.toParams (c : BucketCtx) : BucketParams :=
  ⟨c.outLen, c.numBuckets, c.matDim, c.rankCap, c.badCap⟩

private theorem bucketFiberCountNat_poly :
    ComputableInPolyTime
      (fun (c, i) => bucketFiberCountNat c.outLen c.numBuckets c.phiList i)
      (encProd encBucketCtx encUnary) encUnary := by
  unfold bucketFiberCountNat
  polytime

private theorem underCapacityNat_poly :
    ComputableInPolyTime (fun c : BucketCtx => underCapacityNat c.toParams c.phiList)
      encBucketCtx encBool := by
  have hcnt := bucketFiberCountNat_poly
  unfold underCapacityNat BucketCtx.toParams BucketParams.capacity
  polytime

private theorem bucketRankNat_poly :
    ComputableInPolyTime (fun (c, j) => bucketRankNat c.numBuckets c.phiList j)
      (encProd encBucketCtx encUnary) encUnary := by
  unfold bucketRankNat
  polytime

private theorem canonicalSlotNat_poly :
    ComputableInPolyTime (fun (c, j) => canonicalSlotNat c.toParams c.phiList j)
      (encProd encBucketCtx encUnary) (encProd encUnary encUnary) := by
  have huc := underCapacityNat_poly
  have hrk := bucketRankNat_poly
  change ComputableInPolyTime
    (fun (c, j) => if underCapacityNat c.toParams c.phiList then
      let r := bucketRankNat c.numBuckets c.phiList j
      (r / c.matDim, r % c.matDim) else (0, 0))
    (encProd encBucketCtx encUnary) (encProd encUnary encUnary)
  polytime

/-- Decoded index context shared by `genPoly_poly`, `eval_poly`, and `sdSamp_ppt`. -/
structure GenPolyCtx where
  /-- Field modulus `p`. -/
  prime : ℕ
  /-- Sample count `n_prg`. -/
  sampleLen : ℕ
  /-- Secret dimension `ℓ`. -/
  secDim : ℕ
  /-- Bucket parameters and decoded `φ`. -/
  bkt : BucketCtx
  /-- Decoded rows of `A`. -/
  aRows : List (List ℕ)

/-- Framed encoding of `GenPolyCtx`. -/
enc_structure encGenPolyCtx : GenPolyCtx where
  prime : encNat, sampleLen : encUnary, secDim : encUnary, bkt : encBucketCtx,
  aRows : (encList (encList encNat))

private def evalG3TermsCoordWord (G : PRG.NC0PRGFamily) (ctx : GenPolyCtx) (j : ℕ) : List Bool :=
  let h := halfDeg G.zDegree
  let g1Words := (activeMonomials G ctx.sampleLen j).flatMap fun m =>
    let cMod := modDiff ctx.prime m.posCount m.negCount
    let L1 := linFormRawTermsAux ctx.prime ctx.secDim ctx.aRows h (m.vars.take h)
    let L2 := linFormRawTermsAux ctx.prime ctx.secDim ctx.aRows h (m.vars.drop h)
    L1.flatMap fun t1 => L2.map fun t2 =>
      encodeSparseTermWord (((cMod * t1.coeff) % ctx.prime * t2.coeff) % ctx.prime)
        (ctx.sampleLen :: (t1.pubVars ++ t2.pubVars)) [t1.privIdx, t2.privIdx]
  let slot := canonicalSlotNat ctx.bkt.toParams ctx.bkt.phiList j
  let bktIdx := ctx.bkt.phiList.getD j 0 % ctx.bkt.numBuckets
  let tLen := (ctx.secDim + 1) ^ h
  let uLen := ctx.bkt.numBuckets * ctx.bkt.matDim * ctx.bkt.rankCap
  let g2Words := (List.range ctx.bkt.rankCap).map fun a =>
    encodeSparseTermWord (1 % ctx.prime) [ctx.sampleLen]
      [tLen + (bktIdx * ctx.bkt.matDim + slot.1) * ctx.bkt.rankCap + a,
       tLen + uLen + (bktIdx * ctx.bkt.rankCap + a) * ctx.bkt.matDim + slot.2]
  encList encBits (g1Words ++ g2Words)

private theorem evalG3TermsCoordWord_eq (G : PRG.NC0PRGFamily) (ctx : GenPolyCtx)
    (hp : 0 < ctx.prime) (j : ℕ) :
    evalG3TermsCoordWord G ctx j =
      encList (encSparseTerm ctx.prime)
        (evalG3TermsCoord G ctx.prime ctx.sampleLen ctx.secDim ctx.bkt.toParams
          ctx.aRows ctx.bkt.phiList j) := by
  have : NeZero ctx.prime := ⟨hp.ne'⟩
  rw [encList_eq_encList_bits_map]
  refine congrArg (encList encBits) ?_
  simp only [evalG3TermsCoord, List.map_append, List.map_flatMap, List.map_map, Function.comp_def]
  congr 1
  · refine List.flatMap_congr fun m _ => List.flatMap_congr fun t1 _ =>
      List.map_congr_left fun t2 _ => encodeSparseTermWord_eq (Nat.mod_lt _ hp) _ _
  · refine List.map_congr_left fun a _ => ?_
    have h1 := encodeSparseTermWord_eq (Nat.mod_lt 1 hp) [ctx.sampleLen]
      [(ctx.secDim + 1) ^ halfDeg G.zDegree +
        (ctx.bkt.phiList.getD j 0 % ctx.bkt.numBuckets * ctx.bkt.matDim +
          (canonicalSlotNat ctx.bkt.toParams ctx.bkt.phiList j).1) * ctx.bkt.rankCap + a,
       (ctx.secDim + 1) ^ halfDeg G.zDegree +
        ctx.bkt.numBuckets * ctx.bkt.matDim * ctx.bkt.rankCap +
        (ctx.bkt.phiList.getD j 0 % ctx.bkt.numBuckets * ctx.bkt.rankCap + a) *
          ctx.bkt.matDim + (canonicalSlotNat ctx.bkt.toParams ctx.bkt.phiList j).2]
    simpa only [ZMod.natCast_mod, Nat.cast_one, BucketCtx.toParams] using h1

private theorem evalG3TermsWord_poly (G : PRG.NC0PRGFamily) :
    ComputableInPolyTime
      (fun ctx : GenPolyCtx => encList encBits
        ((List.range ctx.bkt.outLen).map (evalG3TermsCoordWord G ctx)))
      encGenPolyCtx encBits := by
  have hact := activeMonomials_poly G
  have hlin : ComputableInPolyTime
      (fun ((p, ℓ), (aRows, vars)) => linFormRawTermsAux p ℓ aRows (halfDeg G.zDegree) vars)
      (encProd (encProd encNat encUnary) (encProd (encList (encList encNat)) (encList encUnary)))
      (encList encRawLinTerm) :=
    (linFormRawTermsAux_poly (halfDeg G.zDegree)).comp (by polytime : ComputableInPolyTime
      (fun ((p, ℓ), (aRows, vars)) => (⟨p, ℓ, aRows, vars⟩ : LinFormCtx))
      (encProd (encProd encNat encUnary) (encProd (encList (encList encNat)) (encList encUnary)))
      encLinFormCtx)
  have hslot := canonicalSlotNat_poly
  have hterm : ComputableInPolyTime (fun ((c, pub), priv) => encodeSparseTermWord c pub priv)
      (encProd (encProd encNat (encList encNat)) (encList encNat)) encBits := by
    unfold encodeSparseTermWord
    polytime
  have hg1 : ComputableInPolyTime
      (fun (ctx, j) => (activeMonomials G ctx.sampleLen j).flatMap fun m =>
        let cMod := modDiff ctx.prime m.posCount m.negCount
        let L1 := linFormRawTermsAux ctx.prime ctx.secDim ctx.aRows (halfDeg G.zDegree)
          (m.vars.take (halfDeg G.zDegree))
        let L2 := linFormRawTermsAux ctx.prime ctx.secDim ctx.aRows (halfDeg G.zDegree)
          (m.vars.drop (halfDeg G.zDegree))
        L1.flatMap fun t1 => L2.map fun t2 =>
          encodeSparseTermWord (((cMod * t1.coeff) % ctx.prime * t2.coeff) % ctx.prime)
            (ctx.sampleLen :: (t1.pubVars ++ t2.pubVars)) [t1.privIdx, t2.privIdx])
      (encProd encGenPolyCtx encUnary) (encList encBits) := by
    unfold modDiff
    polytime
  have hg2 : ComputableInPolyTime
      (fun (ctx, j) =>
        let slot := canonicalSlotNat ctx.bkt.toParams ctx.bkt.phiList j
        let bktIdx := ctx.bkt.phiList.getD j 0 % ctx.bkt.numBuckets
        let tLen := (ctx.secDim + 1) ^ halfDeg G.zDegree
        let uLen := ctx.bkt.numBuckets * ctx.bkt.matDim * ctx.bkt.rankCap
        (List.range ctx.bkt.rankCap).map fun a =>
          encodeSparseTermWord (1 % ctx.prime) [ctx.sampleLen]
            [tLen + (bktIdx * ctx.bkt.matDim + slot.1) * ctx.bkt.rankCap + a,
             tLen + uLen + (bktIdx * ctx.bkt.rankCap + a) * ctx.bkt.matDim + slot.2])
      (encProd encGenPolyCtx encUnary) (encList encBits) := by polytime
  have hcoord : ComputableInPolyTime (fun (ctx, j) => evalG3TermsCoordWord G ctx j)
      (encProd encGenPolyCtx encUnary) encBits := by
    unfold evalG3TermsCoordWord
    polytime
  polytime

namespace JLS21SPRGParams
variable (P : JLS21SPRGParams)

/-- Decode a framed index word `(A, φ)` at runtime parameter `p` into a `GenPolyCtx`. -/
@[expose] def genPolyCtxOfWord (p : SPRGParam) (idxWord : List Bool) : GenPolyCtx :=
  let bp := P.bucketParams p.secParam p.seedParam
  let aRows := PrimeLWE.decodeZModRows (P.prime p.secParam) (undelimit idxWord)
  let phiList := (Decoder.list Decoder.nat).decode (dropDelimited idxWord)
  ⟨P.prime p.secParam, P.sampleLen p.secParam p.seedParam, P.secDim p.secParam p.seedParam,
    ⟨bp.outLen, bp.numBuckets, bp.matDim, bp.rankCap, bp.badCap, phiList⟩, aRows⟩

/-- `P.genPolyCtxOfWord` is computable in polynomial time. -/
theorem genPolyCtxOfWord_poly :
    ComputableInPolyTime (fun x : SPRGParam × List Bool => P.genPolyCtxOfWord x.1 x.2)
      (encProd encSPRGParam encBits) encGenPolyCtx := by
  have hprime := P.prime_param_poly
  have hsamp := P.sampleLen_poly
  have hsec := P.secDim_poly
  have hout := P.outLen_poly
  have hnumB := P.numBuckets_poly
  have hmat := P.matDim_poly
  have hrank := P.rankCap_poly
  have hbad := P.badCap_poly
  have hdecNat := (Decoder.list Decoder.nat).computableInPolyTime
  have hdec := PrimeLWE.computableInPolyTime_decodeZModRows
    (by polytime : ComputableInPolyTime (fun x : SPRGParam × List Bool => P.prime x.1.secParam)
      (encProd encSPRGParam encBits) encNat)
    (by polytime : ComputableInPolyTime (fun x : SPRGParam × List Bool => undelimit x.2)
      (encProd encSPRGParam encBits) encBits)
  unfold genPolyCtxOfWord
  polytime

/-- `P.genPolyCtxOfWord` decodes `P.encIndex` back to `matrixToNatRows` and `finVecToNatList`. -/
theorem genPolyCtxOfWord_eq (p : SPRGParam) (idx : P.Index p.secParam p.seedParam) :
    P.genPolyCtxOfWord p (P.encIndex p.secParam p.seedParam idx) =
      ⟨P.prime p.secParam, P.sampleLen p.secParam p.seedParam, P.secDim p.secParam p.seedParam,
        ⟨(P.bucketParams p.secParam p.seedParam).outLen,
         (P.bucketParams p.secParam p.seedParam).numBuckets,
         (P.bucketParams p.secParam p.seedParam).matDim,
         (P.bucketParams p.secParam p.seedParam).rankCap,
         (P.bucketParams p.secParam p.seedParam).badCap,
         finVecToNatList idx.2⟩,
        matrixToNatRows idx.1⟩ := by
  rcases idx with ⟨A, φ⟩
  have henc : P.encIndex p.secParam p.seedParam (A, φ) =
      delimit (PrimeLWE.encMatrix (P.sampleLen p.secParam p.seedParam)
        (P.secDim p.secParam p.seedParam) (P.prime p.secParam) A) ++
      encFinNatVec (P.outLen p.secParam p.seedParam)
        (P.bucketParams p.secParam p.seedParam).numBuckets φ := rfl
  simp only [genPolyCtxOfWord, henc, undelimit_delimit_append, dropDelimited_delimit_append,
    PrimeLWE.decodeZModRows_encMatrix, decodeNatList_encFinNatVec, matrixToNatRows]

private theorem evalG3TermsCoordWord_map_eq (p : SPRGParam) (idx : P.Index p.secParam p.seedParam) :
    let ctx := P.genPolyCtxOfWord p (P.encIndex p.secParam p.seedParam idx)
    (List.range ctx.bkt.outLen).map (evalG3TermsCoordWord P.prg ctx) =
      (P.genPoly p idx).map (encList (encSparseTerm (P.prime p.secParam))) := by
  have hp : 0 < P.prime p.secParam := (Fact.out : Nat.Prime (P.prime p.secParam)).pos
  dsimp only
  rw [P.genPolyCtxOfWord_eq p idx]
  simp only [genPoly, evalG3Terms, List.map_map, Function.comp_def]
  exact List.map_congr_left fun j _ =>
    evalG3TermsCoordWord_eq P.prg
      ⟨P.prime p.secParam, P.sampleLen p.secParam p.seedParam, P.secDim p.secParam p.seedParam,
        ⟨(P.bucketParams p.secParam p.seedParam).outLen,
         (P.bucketParams p.secParam p.seedParam).numBuckets,
         (P.bucketParams p.secParam p.seedParam).matDim,
         (P.bucketParams p.secParam p.seedParam).rankCap,
         (P.bucketParams p.secParam p.seedParam).badCap,
         finVecToNatList idx.2⟩,
        matrixToNatRows idx.1⟩ hp j

/-- Deterministic polynomial-time certificate for `P.genPoly` (`HasArithNC0Deg2.genPoly_poly`). -/
theorem genPoly_poly :
    ComputableInPolyTime
      (fun x : ParamIndex SPRGParam (fun p => P.Index p.secParam p.seedParam) =>
        (⟨x.param, P.genPoly x.param x.index⟩ :
          SparsePolyList SPRGParam (fun p => P.prime p.secParam)))
      (encParamIndex SPRGParam encSPRGParam
        (fun p => P.Index p.secParam p.seedParam) (fun p => P.encIndex p.secParam p.seedParam))
      (encSparsePolyList SPRGParam encSPRGParam (fun p => P.prime p.secParam)) := by
  let IdxFn := fun p : SPRGParam => P.Index p.secParam p.seedParam
  let encIdxFn := fun p : SPRGParam => P.encIndex p.secParam p.seedParam
  let encIn := encParamIndex SPRGParam encSPRGParam IdxFn encIdxFn
  have hparam : ComputableInPolyTime (fun x : ParamIndex SPRGParam IdxFn => x.param)
      encIn encSPRGParam :=
    encParamIndex_param_polyTime SPRGParam encSPRGParam IdxFn encIdxFn ComputableInPolyTime.id'
  have hidxWord : ComputableInPolyTime (fun x : ParamIndex SPRGParam IdxFn =>
      P.encIndex x.param.secParam x.param.seedParam x.index) encIn encBits :=
    encParamIndex_index_polyTime SPRGParam encSPRGParam IdxFn encIdxFn ComputableInPolyTime.id'
  have hctx := P.genPolyCtxOfWord_poly
  have hwords := evalG3TermsWord_poly P.prg
  have hcomp : ComputableInPolyTime
      (fun x : ParamIndex SPRGParam IdxFn =>
        encProd encSPRGParam encBits (x.param,
          encList encBits ((List.range (P.genPolyCtxOfWord x.param
            (P.encIndex x.param.secParam x.param.seedParam x.index)).bkt.outLen).map
            (evalG3TermsCoordWord P.prg (P.genPolyCtxOfWord x.param
              (P.encIndex x.param.secParam x.param.seedParam x.index))))))
      encIn encBits := by polytime
  refine hcomp.of_enc_eq fun x => ?_
  rw [encSparsePolyList_apply, encSparsePolyListFields, encBits_apply]
  congr 1
  simp only [Prod.mk.injEq, true_and]
  rw [P.evalG3TermsCoordWord_map_eq x.param x.index, ← encList_eq_encList_bits_map]

/-- Full `SPRGScheme` instantiation of the JLS21 Section 4 structured-seed PRG. -/
@[expose] noncomputable def toSPRGScheme : SPRGScheme where
  prime := P.prime
  prime_fact := P.prime_fact
  Index := P.Index
  encIndex := P.encIndex
  pubLen := P.pubLen
  privLen := P.privLen
  outLen := P.outLen
  idSamp := P.idSamp
  sdSamp := P.sdSamp
  eval := P.eval
  arithPoly :=
    { pubDeg := P.prg.zDegree + 1
      genPoly := P.genPoly
      genPoly_poly := P.genPoly_poly
      genPoly_length := fun p I => by
        simp [genPoly, bucketParams, jlsBucketParams]
      terms_valid := fun p I q hq t ht =>
        evalG3Terms_valid P.prg (P.bucketParams p.secParam p.seedParam) _ _ hq ht
      eval_eq_poly := fun _ _ _ _ _ => rfl }
  seedLen_bound := P.seedLen_bound
  stretch := P.stretch

/-! ### 3. Deterministic evaluator (`eval_poly`) and seed-assembly encoder certificates -/

/-- Uniform deterministic polynomial-time certificate for `Eval'` (`SPRGScheme.IsPPT.eval_poly`). -/
theorem eval_poly :
    ComputableInPolyTime
      (fun x : EvalInput SPRGParam
          (fun p => P.pubLen p.secParam p.seedParam) (fun p => P.privLen p.secParam p.seedParam)
          (fun p => P.prime p.secParam) (fun p => P.Index p.secParam p.seedParam) =>
        (⟨x.param, P.eval x.param.secParam x.param.seedParam x.index
          x.seeds.pubSeed x.seeds.privSeed⟩ :
          ParamOutput SPRGParam (fun p => P.outLen p.secParam p.seedParam)
            (fun p => P.prime p.secParam)))
      (encEvalInput SPRGParam encSPRGParam
        (fun p => P.pubLen p.secParam p.seedParam) (fun p => P.privLen p.secParam p.seedParam)
        (fun p => P.prime p.secParam) (fun p => P.Index p.secParam p.seedParam)
        (fun p => P.encIndex p.secParam p.seedParam))
      (encParamOutput SPRGParam encSPRGParam
        (fun p => P.outLen p.secParam p.seedParam) (fun p => P.prime p.secParam)) := by
  let pubF := fun p : SPRGParam => P.pubLen p.secParam p.seedParam
  let privF := fun p : SPRGParam => P.privLen p.secParam p.seedParam
  let primeF := fun p : SPRGParam => P.prime p.secParam
  let IdxF := fun p : SPRGParam => P.Index p.secParam p.seedParam
  let encIdxF := fun p : SPRGParam => P.encIndex p.secParam p.seedParam
  let encIn := encEvalInput SPRGParam encSPRGParam pubF privF primeF IdxF encIdxF
  let idIn := ComputableInPolyTime.id' (encIn := encIn)
  have hparam := encEvalInput_param_polyTime _ _ _ _ _ _ _ idIn
  have hidxWord := encEvalInput_index_polyTime _ _ _ _ _ _ _ idIn
  have hseedsWord := encEvalInput_seeds_polyTime _ _ _ _ _ _ _ idIn
  have hprime := P.prime_param_poly.comp' hparam
  have hpubDec := PrimeLWE.computableInPolyTime_decodeZModVecRows hprime
    (ComputableInPolyTime.undelimit.comp' hseedsWord)
  have hprivDec := PrimeLWE.computableInPolyTime_decodeZModVecRows hprime
    (ComputableInPolyTime.dropDelimited.comp' hseedsWord)
  have hctx := P.genPolyCtxOfWord_poly
  have hwords := evalG3TermsWord_poly P.prg
  let evFn (x : EvalInput SPRGParam pubF privF primeF IdxF) (polyWord : List Bool) : ℕ :=
    let q := primeF x.param
    let sWord := encSeedPair (pubF x.param) (privF x.param) q x.seeds
    evalSparsePolyWord q (PrimeLWE.decodeZModVecRows q (undelimit sWord))
      (PrimeLWE.decodeZModVecRows q (dropDelimited sWord)) polyWord
  have hframes : ComputableInPolyTime
      (fun x : EvalInput SPRGParam pubF privF primeF IdxF =>
        let ctx := P.genPolyCtxOfWord x.param (encIdxF x.param x.index)
        frames (encList encBits
          ((List.range ctx.bkt.outLen).map (evalG3TermsCoordWord P.prg ctx))))
      encIn (encList encBits) := by polytime
  have hstep : ComputableInPolyTime (fun p => evFn p.1 p.2) (encProd encIn encBits) encNat :=
    evalSparsePolyWord_poly.comp' (by polytime : ComputableInPolyTime
      (fun (x, polyWord) =>
        let p := primeF x.param
        let sWord := encSeedPair (pubF x.param) (privF x.param) p x.seeds
        (EvalPolyCtx.mk p (PrimeLWE.decodeZModVecRows p (undelimit sWord))
          (PrimeLWE.decodeZModVecRows p (dropDelimited sWord)), polyWord))
      (encProd encIn encBits) (encProd encEvalPolyCtx encBits))
  refine (hparam.prod (PrimeLWE.computableInPolyTime_encodeNatVec
    (ComputableInPolyTime.mapWithInput (f := evFn) hframes hstep))).encoding_comp.of_enc_eq
      fun x => ?_
  have hp : 0 < P.prime x.param.secParam := (Fact.out : Nat.Prime (P.prime x.param.secParam)).pos
  rw [encParamOutput_apply, encParamOutputFields, encBits_apply]
  congr 1
  simp only [Prod.mk.injEq, true_and, evFn, primeF, pubF, privF, encIdxF, encSeedPair_apply,
    encSeedPairFields, undelimit_encProd, dropDelimited_encProd,
    PrimeLWE.decodeZModVecRows_encZModVec, frames_encList, encBits_apply,
    P.evalG3TermsCoordWord_map_eq x.param x.index, List.map_map, Function.comp_def]
  symm
  refine PrimeLWE.encodeNatVec_eq_encZModVec _ _ (by simp [genPoly, bucketParams, jlsBucketParams])
    (fun _ hy => (List.mem_map.mp hy).elim fun q ⟨_, hq⟩ =>
      hq ▸ (evalSparsePolyWord_spec hp x.seeds.pubSeed x.seeds.privSeed q).1) fun j => ?_
  have hj : j.val < (P.genPoly x.param x.index).length := by
    simp [genPoly, bucketParams, jlsBucketParams]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
    Option.map_some, Option.getD_some]
  change _ = MvPolynomial.eval (Sum.elim x.seeds.pubSeed x.seeds.privSeed)
    (sparsePolyToMvPoly _ _ ((P.genPoly x.param x.index).getD j.val []))
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact (evalSparsePolyWord_spec hp x.seeds.pubSeed x.seeds.privSeed
    ((P.genPoly x.param x.index)[j.val]'hj)).2

end JLS21SPRGParams

/-- Iterated Kronecker tensor-power list `v^{⊗ h}` reduced modulo `p`. -/
@[expose] def tensorListAux (p : ℕ) (v : List ℕ) : ℕ → List ℕ
  | 0 => [1 % p]
  | h + 1 => (tensorListAux p v h).flatMap fun tv => v.map fun x0 => (x0 * tv) % p

/-- Length of `tensorListAux p v h` is `v.length ^ h`. -/
theorem length_tensorListAux (p : ℕ) (v : List ℕ) :
    ∀ h : ℕ, (tensorListAux p v h).length = v.length ^ h
  | 0 => by simp [tensorListAux]
  | h + 1 => by
    simp only [tensorListAux, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul,
      length_tensorListAux p v h, List.length_map, pow_succ]

/-- Every entry of `tensorListAux p v h` is strictly below `p` when `0 < p`. -/
theorem tensorListAux_lt {p : ℕ} (hp : 0 < p) (v : List ℕ) :
    ∀ (h : ℕ), ∀ x ∈ tensorListAux p v h, x < p
  | 0, x, hx => by
    simp only [tensorListAux, List.mem_singleton] at hx
    subst hx
    exact Nat.mod_lt _ hp
  | h + 1, x, hx => by
    simp only [tensorListAux, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨_, _, _, _, rfl⟩ := hx
    exact Nat.mod_lt _ hp

/-- Casting entry `idx` of `tensorListAux p v h` into `ZMod p` recovers `tensorPow h (sBar s)`. -/
theorem tensorListAux_getD_cast {ℓ p : ℕ} (v : List ℕ) (hv : v.length = ℓ + 1)
    (s : Fin ℓ → ZMod p) (hcast : ∀ r : Fin (ℓ + 1), (v.getD r.val 0 : ZMod p) = sBar s r) :
    ∀ (h : ℕ) (idx : Fin ((ℓ + 1) ^ h)),
      ((tensorListAux p v h).getD idx.val 0 : ZMod p) =
        tensorPow h (sBar s) (finFunctionFinEquiv.symm idx)
  | 0, idx => by
    have h0 : idx.val = 0 := by
      have := idx.isLt
      simp only [pow_zero] at this
      omega
    simp [tensorListAux, h0, tensorPow]
  | h + 1, idx => by
    have hqLt : idx.val / (ℓ + 1) < (ℓ + 1) ^ h := by
      rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos ℓ), mul_comm, ← pow_succ']
      exact idx.isLt
    have hrLt : idx.val % (ℓ + 1) < ℓ + 1 := Nat.mod_lt _ (Nat.succ_pos ℓ)
    have hflat : (tensorListAux p v (h + 1)).getD idx.val 0 =
        (v.getD (idx.val % (ℓ + 1)) 0 * (tensorListAux p v h).getD (idx.val / (ℓ + 1)) 0) % p := by
      have hlen : idx.val / (ℓ + 1) < (tensorListAux p v h).length := by
        simpa [length_tensorListAux, hv] using hqLt
      have hvLt : idx.val % (ℓ + 1) < v.length := by omega
      conv_lhs => rw [tensorListAux, List.flatMap_def, ← Nat.div_add_mod' idx.val (ℓ + 1)]
      rw [Cslib.ForMathlib.List.flatten_getD_of_length_eq _ (ℓ + 1)
        (fun b hb => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
          simp [hv])
        (idx.val / (ℓ + 1)) (idx.val % (ℓ + 1)) hrLt]
      simp [List.getD_eq_getElem?_getD, hlen, hvLt]
    rw [hflat, ZMod.natCast_mod, Nat.cast_mul, hcast ⟨idx.val % (ℓ + 1), hrLt⟩,
      tensorListAux_getD_cast v hv s hcast h ⟨idx.val / (ℓ + 1), hqLt⟩]
    have h0 : finFunctionFinEquiv.symm idx 0 = ⟨idx.val % (ℓ + 1), hrLt⟩ :=
      Fin.ext (by simp [finFunctionFinEquiv_symm_apply_val])
    have hsucc (r : Fin h) : finFunctionFinEquiv.symm idx r.succ =
        finFunctionFinEquiv.symm (⟨idx.val / (ℓ + 1), hqLt⟩ : Fin ((ℓ + 1) ^ h)) r :=
      Fin.ext (by simp [finFunctionFinEquiv_symm_apply_val, pow_succ', Nat.div_div_eq_div_mul])
    simp [tensorPow, Fin.prod_univ_succ, h0, hsucc]

private theorem tensorListAux_poly :
    ∀ h : ℕ, ComputableInPolyTime
      (fun (p, v) => tensorListAux p v h) (encProd encNat (encList encNat)) (encList encNat)
  | 0 => by
    unfold tensorListAux
    polytime
  | h + 1 => by
    have ih := tensorListAux_poly h
    unfold tensorListAux
    polytime

/-- Computable `ℕ` mirror of `activeRank` over `φList` and `badList`. -/
@[expose] def activeRankNat (B : ℕ) (φList : List ℕ) (badList : List Bool) (j : ℕ) : ℕ :=
  let bkt := φList.getD j 0 % B
  ((List.range j).filter fun j' => (φList.getD j' 0 % B == bkt) && badList.getD j' false).length

private theorem activeRankNat_eq {m B : ℕ} (φ : Fin m → Fin B) (act : Fin m → Bool)
    (badList : List Bool) (hbad : ∀ j : Fin m, badList.getD j.val false = act j) (j : Fin m) :
    activeRankNat B (finVecToNatList φ) badList j.val = activeRank φ act j := by
  dsimp only [activeRankNat, finVecToNatList, activeRank]
  have hmodj : (List.ofFn fun k => (φ k).val).getD j.val 0 % B = (φ j).val := by
    simp [List.getD_eq_getElem?_getD, j.isLt, Nat.mod_eq_of_lt (φ j).isLt]
  rw [hmodj, ← List.countP_eq_length_filter, List.countP_range_eq_card_filter]
  refine Finset.card_bij (fun a _ => ⟨a.val, a.isLt.trans j.isLt⟩)
    (fun a ha => by
      have haM := a.isLt.trans j.isLt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        List.getD_eq_getElem?_getD, List.getElem?_ofFn, haM, ↓reduceDIte, Option.getD_some,
        Nat.mod_eq_of_lt (φ ⟨a.val, haM⟩).isLt, beq_iff_eq] at ha
      have haAct : act ⟨a.val, haM⟩ = true := by
        simpa [List.getD_eq_getElem?_getD] using (hbad ⟨a.val, haM⟩).symm.trans ha.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt, Fin.ext ha.1, haAct⟩)
    (fun _ _ _ _ eq => Fin.ext (Fin.mk.inj eq))
    (fun j' hj' => by
      obtain ⟨-, hlt, hφ, hact⟩ := Finset.mem_filter.mp hj'
      refine ⟨⟨j'.val, hlt⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq]
      rw [hbad j', hact]
      simp [List.getD_eq_getElem?_getD, j'.isLt, hφ, Nat.mod_eq_of_lt (φ j).isLt])

/-- Computable `ℕ` entry `(i, k, a)` of `factorU` modulo `p`. -/
@[expose] def factorUEntryNat (p : ℕ) (P : BucketParams) (φList : List ℕ) (badList : List Bool)
    (i k a : ℕ) : ℕ :=
  ((List.range P.outLen).filter fun j =>
    (φList.getD j 0 % P.numBuckets == i) &&
    badList.getD j false &&
    (activeRankNat P.numBuckets φList badList j == a) &&
    ((canonicalSlotNat P φList j).1 == k)).length % p

/-- Computable `ℕ` entry `(i, a, l)` of `factorV` modulo `p`. -/
@[expose] def factorVEntryNat (p : ℕ) (P : BucketParams) (φList : List ℕ) (badList : List Bool)
    (corrList : List ℕ) (i a l : ℕ) : ℕ :=
  (List.range P.outLen).foldl (fun acc j =>
    if (φList.getD j 0 % P.numBuckets == i) &&
       badList.getD j false &&
       (activeRankNat P.numBuckets φList badList j == a) &&
       ((canonicalSlotNat P φList j).2 == l) then
      safeMod (acc + corrList.getD j 0) p
    else acc) 0

/-- Casting `factorUEntryNat` into `ZMod p` equals `factorU`. -/
theorem factorUEntryNat_cast {p : ℕ} (P : BucketParams) [NeZero P.matDim]
    (φ : Fin P.outLen → Fin P.numBuckets) (act : Fin P.outLen → Bool) (badList : List Bool)
    (hbad : ∀ j : Fin P.outLen, badList.getD j.val false = act j)
    (i : Fin P.numBuckets) (k : Fin P.matDim) (a : Fin P.rankCap) :
    (factorUEntryNat p P (finVecToNatList φ) badList i.val k.val a.val : ZMod p) =
      factorU (R := ZMod p) P.rankCap φ (canonicalSlot (s := P.matDim) φ) act i k a := by
  dsimp only [factorUEntryNat, factorU, Matrix.of_apply]
  rw [ZMod.natCast_mod, Finset.sum_boole]
  congr 1
  rw [← List.countP_eq_length_filter, List.countP_range_eq_card_filter]
  congr 1
  ext j
  have hφj : (finVecToNatList φ).getD j.val 0 % P.numBuckets = (φ j).val := by
    simp [finVecToNatList, List.getD_eq_getElem?_getD, j.isLt, Nat.mod_eq_of_lt (φ j).isLt]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_bucketFiber, Bool.and_eq_true,
    hφj, hbad j, activeRankNat_eq φ act badList hbad j, canonicalSlotNat_eq P φ j,
    beq_iff_eq, Fin.ext_iff, and_assoc]

/-- `factorVEntryNat` stays `< p` and casts to `factorV`. -/
theorem factorVEntryNat_spec {p : ℕ} (hp : 0 < p) (P : BucketParams) [NeZero P.matDim]
    (φ : Fin P.outLen → Fin P.numBuckets) (act : Fin P.outLen → Bool) (badList : List Bool)
    (hbad : ∀ j : Fin P.outLen, badList.getD j.val false = act j)
    (corr : Fin P.outLen → ZMod p) (corrList : List ℕ)
    (hcorr : ∀ j : Fin P.outLen, (corrList.getD j.val 0 : ZMod p) = corr j)
    (i : Fin P.numBuckets) (a : Fin P.rankCap) (l : Fin P.matDim) :
    factorVEntryNat p P (finVecToNatList φ) badList corrList i.val a.val l.val < p ∧
      (factorVEntryNat p P (finVecToNatList φ) badList corrList i.val a.val l.val : ZMod p) =
        factorV P.rankCap φ (canonicalSlot (s := P.matDim) φ) act corr i a l := by
  have : NeZero p := ⟨hp.ne'⟩
  let pred (j : ℕ) : Bool :=
    ((finVecToNatList φ).getD j 0 % P.numBuckets == i.val) && badList.getD j false &&
      (activeRankNat P.numBuckets (finVecToNatList φ) badList j == a.val) &&
      ((canonicalSlotNat P (finVecToNatList φ) j).2 == l.val)
  have haux (k : ℕ) (hk : k ≤ P.outLen) :
      let res := (List.range k).foldl (fun acc j =>
        if pred j then safeMod (acc + corrList.getD j 0) p else acc) 0
      res < p ∧ (res : ZMod p) = ∑ j : Fin P.outLen with j.val < k,
        if pred j.val then corr j else 0 := by
    induction k with
    | zero => simp [hp]
    | succ k ih =>
      obtain ⟨hlt, hcast⟩ := ih (Nat.le_of_succ_le hk)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hsplit : (Finset.univ.filter fun j : Fin P.outLen => j.val < k + 1) =
          insert ⟨k, hk⟩ (Finset.univ.filter fun j : Fin P.outLen => j.val < k) :=
        Finset.ext fun j => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
      rw [hsplit, Finset.sum_insert (by simp)]
      by_cases hpk : pred k = true
      · simp only [hpk, ↓reduceIte]
        refine ⟨by
          rw [safeMod_eq_mod _ hp]
          exact Nat.mod_lt _ hp, ?_⟩
        rw [safeMod_eq_mod _ hp, ZMod.natCast_mod, Nat.cast_add, hcast, hcorr ⟨k, hk⟩]
        ring
      · simp only [hpk, Bool.false_eq_true, ↓reduceIte, zero_add]
        exact ⟨hlt, hcast⟩
  obtain ⟨hlt, hcast⟩ := haux P.outLen le_rfl
  refine ⟨hlt, ?_⟩
  rw [factorVEntryNat, hcast, factorV, Matrix.of_apply]
  have huniv : (Finset.univ.filter fun j : Fin P.outLen => j.val < P.outLen) = Finset.univ :=
    Finset.ext fun j => by simp
  rw [huniv, bucketFiber, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hφj : (finVecToNatList φ).getD j.val 0 % P.numBuckets = (φ j).val := by
    simp [finVecToNatList, List.getD_eq_getElem?_getD, j.isLt, Nat.mod_eq_of_lt (φ j).isLt]
  simp only [pred, hφj, hbad j, activeRankNat_eq φ act badList hbad j,
    canonicalSlotNat_eq P φ j, Bool.and_eq_true, beq_iff_eq, Fin.ext_iff]
  by_cases hφ : (φ j).val = i.val <;> simp [hφ, and_assoc]

/-- Decoded inputs to deterministic `SdSamp'` seed assembly. -/
structure SeedCtx where
  /-- Runtime `(κ, n)` parameter. -/
  param : SPRGParam
  /-- Prime modulus `p`. -/
  prime : ℕ
  /-- Sample count `n_prg`. -/
  sampleLen : ℕ
  /-- Secret dimension `ℓ`. -/
  secDim : ℕ
  /-- Bucket parameters and decoded `φ`. -/
  bkt : BucketCtx
  /-- Decoded rows of `A`. -/
  aRows : List (List ℕ)
  /-- Sampled PRG seed bits `σ`. -/
  sigmaBits : List Bool
  /-- Sampled LPN secret vector `s`. -/
  sList : List ℕ
  /-- Sampled LPN noise vector `e`. -/
  eList : List ℕ

/-- Framed encoding of `SeedCtx`. -/
enc_structure encSeedCtx : SeedCtx where
  param : encSPRGParam, prime : encNat, sampleLen : encUnary, secDim : encUnary,
  bkt : encBucketCtx, aRows : (encList (encList encNat)),
  sigmaBits : encBits, sList : (encList encNat), eList : (encList encNat)

/-- Intermediate deterministic seed-assembly state (`b`, `bad`, `flag`, `corr`). -/
structure SeedCore where
  /-- Input context. -/
  ctx : SeedCtx
  /-- Public vector `b = A * s + e + σ`. -/
  bList : List ℕ
  /-- Bad-output indicator bits. -/
  badList : List Bool
  /-- Honest bucket flag `bucketFlag`. -/
  flag : Bool
  /-- Sparse correction values `G(σ)_j - P_j(b - A*s)`. -/
  corrList : List ℕ

/-- Framed encoding of `SeedCore`. -/
enc_structure encSeedCore : SeedCore where
  ctx : encSeedCtx, bList : (encList encNat), badList : encBits, flag : encBool,
  corrList : (encList encNat)

/-- Compute `(bList, badList, flag, corrList)` deterministically from `SeedCtx`. -/
@[expose] def computeSeedCore (G : PRG.NC0PRGFamily) (ctx : SeedCtx) : SeedCore :=
  let bList := (List.range ctx.sampleLen).map fun i =>
    let dot := (List.range ctx.secDim).foldl (fun acc c =>
      safeMod (acc + (ctx.aRows.getD i []).getD c 0 * (ctx.sList.getD c 0 % ctx.prime))
        ctx.prime) 0
    (dot + ctx.eList.getD i 0 + (if ctx.sigmaBits.getD i false then 1 else 0)) % ctx.prime
  let badList := (List.range ctx.bkt.outLen).map fun j =>
    (activeMonomials G ctx.sampleLen j).any fun t =>
      t.vars.any fun i => decide (ctx.eList.getD i 0 % ctx.prime ≠ 0)
  let flag :=
    decide (((List.range ctx.bkt.outLen).filter fun j => badList.getD j false).length ≤
      ctx.bkt.badCap) &&
    underCapacityNat ctx.bkt.toParams ctx.bkt.phiList &&
    (List.range ctx.bkt.numBuckets).all fun i =>
      decide (((List.range ctx.bkt.outLen).filter fun j =>
        (ctx.bkt.phiList.getD j 0 % ctx.bkt.numBuckets == i) && badList.getD j false).length ≤
        ctx.bkt.rankCap)
  let xList := (List.range ctx.sampleLen).map fun i =>
    (ctx.eList.getD i 0 + (if ctx.sigmaBits.getD i false then 1 else 0)) % ctx.prime
  let corrList := (List.range ctx.bkt.outLen).map fun j =>
    modDiff ctx.prime (if truncEvalBit G ctx.sampleLen j ctx.sigmaBits then 1 else 0)
      (prgPolyEvalNat G ctx.prime ctx.sampleLen xList j)
  ⟨ctx, bList, badList, flag, corrList⟩

/-- Encode `ParamSeedPair` directly from `SeedCore`. -/
@[expose] def assembleSeedsWordFromCore (G : PRG.NC0PRGFamily) (sc : SeedCore) : List Bool :=
  let c := sc.ctx
  let h := halfDeg G.zDegree
  let pubList := sc.bList ++ [(if sc.flag then 1 else 0) % c.prime]
  let sBarList := (List.range c.secDim).map (fun r => c.sList.getD r 0 % c.prime) ++ [1 % c.prime]
  let tList := tensorListAux c.prime sBarList h
  let uList := if sc.flag then
      (List.range c.bkt.numBuckets).flatMap fun i =>
        (List.range c.bkt.matDim).flatMap fun k =>
          (List.range c.bkt.rankCap).map fun a =>
            factorUEntryNat c.prime c.bkt.toParams c.bkt.phiList sc.badList i k a
    else (List.range (c.bkt.numBuckets * c.bkt.matDim * c.bkt.rankCap)).map fun _ => 0
  let vList := if sc.flag then
      (List.range c.bkt.numBuckets).flatMap fun i =>
        (List.range c.bkt.rankCap).flatMap fun a =>
          (List.range c.bkt.matDim).map fun l =>
            factorVEntryNat c.prime c.bkt.toParams c.bkt.phiList sc.badList sc.corrList i a l
    else (List.range (c.bkt.numBuckets * c.bkt.rankCap * c.bkt.matDim)).map fun _ => 0
  let privList := (tList ++ uList) ++ vList
  encProd encSPRGParam encBits (c.param,
    encProd encBits encBits (PrimeLWE.encodeNatVec pubList, PrimeLWE.encodeNatVec privList))

private theorem bList_poly :
    ComputableInPolyTime
      (fun ctx : SeedCtx =>
        (List.range ctx.sampleLen).map fun i =>
          let dot := (List.range ctx.secDim).foldl (fun acc c =>
            safeMod (acc + (ctx.aRows.getD i []).getD c 0 * (ctx.sList.getD c 0 % ctx.prime))
              ctx.prime) 0
          (dot + ctx.eList.getD i 0 + (if ctx.sigmaBits.getD i false then 1 else 0)) % ctx.prime)
      encSeedCtx (encList encNat) := by
  have hstep : ComputableInPolyTime
      (fun ((((ctx : SeedCtx), (row : List ℕ)), acc), c) =>
        safeMod (acc + row.getD c 0 * (ctx.sList.getD c 0 % ctx.prime)) ctx.prime)
      (encProd (encProd (encProd encSeedCtx (encList encNat)) encNat) encUnary) encNat := by
    polytime
  have hdot : ComputableInPolyTime
      (fun (ctx, i) => (List.range ctx.secDim).foldl (fun acc c =>
        safeMod (acc + (ctx.aRows.getD i []).getD c 0 * (ctx.sList.getD c 0 % ctx.prime))
          ctx.prime) 0) (encProd encSeedCtx encUnary) encNat :=
    ComputableInPolyTime.foldlWith_nat_le
      (par := fun (p : SeedCtx × ℕ) => (p.1, p.1.aRows.getD p.2 []))
      (list := fun (p : SeedCtx × ℕ) => List.range p.1.secDim)
      (init := fun _ => 0) (bound := fun (p : SeedCtx × ℕ) => p.1.prime)
      (step := fun (par : SeedCtx × List ℕ) acc c =>
        safeMod (acc + par.2.getD c 0 * (par.1.sList.getD c 0 % par.1.prime)) par.1.prime)
      (by polytime) (by polytime) (by polytime) (by polytime) hstep
      (fun _ => Nat.zero_le _) (fun _ _ _ _ _ => safeMod_le _ _)
  polytime

/-- `computeSeedCore G` is computable in polynomial time. -/
theorem computeSeedCore_poly (G : PRG.NC0PRGFamily) :
    ComputableInPolyTime (computeSeedCore G) encSeedCtx encSeedCore := by
  have hbList := bList_poly
  have hact := activeMonomials_poly G
  have huc := underCapacityNat_poly
  have htr := truncEvalBit_poly G
  have hprg := prgPolyEvalNat_poly G
  have hbad : ComputableInPolyTime (fun ctx => (computeSeedCore G ctx).badList)
      encSeedCtx encBits := by
    unfold computeSeedCore
    have hinner : ComputableInPolyTime
        (fun ((ctx, j) : SeedCtx × ℕ) => (activeMonomials G ctx.sampleLen j).any fun t =>
          t.vars.any fun i => decide (ctx.eList.getD i 0 % ctx.prime ≠ 0))
        (encProd encSeedCtx encUnary) encBool := by polytime
    polytime
  have hflag : ComputableInPolyTime (fun ctx => (computeSeedCore G ctx).flag)
      encSeedCtx encBool := by
    have hphiMod : ComputableInPolyTime
        (fun ((ctx, j) : SeedCtx × ℕ) => ctx.bkt.phiList.getD j 0 % ctx.bkt.numBuckets)
        (encProd encSeedCtx encUnary) encNat := by polytime
    unfold computeSeedCore
    polytime
  have hcorr : ComputableInPolyTime (fun ctx => (computeSeedCore G ctx).corrList)
      encSeedCtx (encList encNat) := by
    have hbit : ComputableInPolyTime
        (fun ((ctx, j) : SeedCtx × ℕ) =>
          if truncEvalBit G ctx.sampleLen j ctx.sigmaBits then 1 else 0)
        (encProd encSeedCtx encUnary) encNat := by polytime
    have hxList : ComputableInPolyTime
        (fun ctx : SeedCtx => (List.range ctx.sampleLen).map fun i =>
          (ctx.eList.getD i 0 + (if ctx.sigmaBits.getD i false then 1 else 0)) % ctx.prime)
        encSeedCtx (encList encNat) := by polytime
    have hval : ComputableInPolyTime
        (fun ((ctx, j) : SeedCtx × ℕ) =>
          prgPolyEvalNat G ctx.prime ctx.sampleLen
            ((List.range ctx.sampleLen).map fun i =>
              (ctx.eList.getD i 0 + (if ctx.sigmaBits.getD i false then 1 else 0)) % ctx.prime) j)
        (encProd encSeedCtx encUnary) encNat :=
      hprg.comp' (by polytime : ComputableInPolyTime
        (fun ((ctx, j) : SeedCtx × ℕ) => PrgPolyEvalArg.mk ctx.prime ctx.sampleLen
          ((List.range ctx.sampleLen).map fun i =>
            (ctx.eList.getD i 0 + (if ctx.sigmaBits.getD i false then 1 else 0)) % ctx.prime) j)
        (encProd encSeedCtx encUnary) encPrgPolyEvalArg)
    dsimp only [computeSeedCore, modDiff]
    polytime
  exact encSeedCore_mk_polyTime ComputableInPolyTime.id' hbList hbad hflag hcorr

private theorem activeRankNat_poly :
    ComputableInPolyTime (fun ((bkt, bl), j) => activeRankNat bkt.numBuckets bkt.phiList bl j)
      (encProd (encProd encBucketCtx encBits) encUnary) encUnary := by
  unfold activeRankNat
  polytime

private theorem factorVEntryNat_poly :
    ComputableInPolyTime
      (fun (((sc, i), a), l) =>
        factorVEntryNat sc.ctx.prime sc.ctx.bkt.toParams sc.ctx.bkt.phiList
          sc.badList sc.corrList i a l)
      (encProd (encProd (encProd encSeedCore encUnary) encUnary) encUnary) encNat := by
  have hark := activeRankNat_poly
  have hslot := canonicalSlotNat_poly
  let encIAL := encProd (encProd (encProd encSeedCore encUnary) encUnary) encUnary
  have hstep : ComputableInPolyTime
      (fun ((((((sc : SeedCore), i), a), l), acc), j) =>
        if (sc.ctx.bkt.phiList.getD j 0 % sc.ctx.bkt.numBuckets == i) && sc.badList.getD j false &&
           (activeRankNat sc.ctx.bkt.numBuckets sc.ctx.bkt.phiList sc.badList j == a) &&
           ((canonicalSlotNat sc.ctx.bkt.toParams sc.ctx.bkt.phiList j).2 == l) then
          safeMod (acc + sc.corrList.getD j 0) sc.ctx.prime
        else acc) (encProd (encProd encIAL encNat) encUnary) encNat := by polytime
  exact ComputableInPolyTime.foldlWith_nat_le
    (par := fun x : (((SeedCore × ℕ) × ℕ) × ℕ) => x)
    (list := fun (((sc, _), _), _) => List.range sc.ctx.bkt.outLen)
    (init := fun _ => 0) (bound := fun (((sc, _), _), _) => sc.ctx.prime)
    (step := fun (((sc, i), a), l) acc j =>
      if (sc.ctx.bkt.phiList.getD j 0 % sc.ctx.bkt.numBuckets == i) && sc.badList.getD j false &&
         (activeRankNat sc.ctx.bkt.numBuckets sc.ctx.bkt.phiList sc.badList j == a) &&
         ((canonicalSlotNat sc.ctx.bkt.toParams sc.ctx.bkt.phiList j).2 == l) then
        safeMod (acc + sc.corrList.getD j 0) sc.ctx.prime
      else acc)
    (by polytime) (by polytime) (by polytime) (by polytime) hstep
    (fun _ => Nat.zero_le _) (fun _ _ _ _ hacc => by
      dsimp only
      split_ifs
      · exact safeMod_le _ _
      · exact hacc)

/-- `assembleSeedsWordFromCore G` is computable in polynomial time. -/
theorem assembleSeedsWordFromCore_poly (G : PRG.NC0PRGFamily) :
    ComputableInPolyTime (assembleSeedsWordFromCore G) encSeedCore encBits := by
  have hten := tensorListAux_poly (halfDeg G.zDegree)
  have hark := activeRankNat_poly
  have hslot := canonicalSlotNat_poly
  have hvEnt := factorVEntryNat_poly
  have huEnt : ComputableInPolyTime
      (fun (((sc : SeedCore), i), k, a) =>
        factorUEntryNat sc.ctx.prime sc.ctx.bkt.toParams sc.ctx.bkt.phiList sc.badList i k a)
      (encProd (encProd encSeedCore encUnary) (encProd encUnary encUnary)) encNat := by
    change ComputableInPolyTime
      (fun (((sc : SeedCore), i), k, a) =>
        ((List.range sc.ctx.bkt.outLen).filter fun j =>
          (sc.ctx.bkt.phiList.getD j 0 % sc.ctx.bkt.numBuckets == i) && sc.badList.getD j false &&
          (activeRankNat sc.ctx.bkt.numBuckets sc.ctx.bkt.phiList sc.badList j == a) &&
          ((canonicalSlotNat sc.ctx.bkt.toParams sc.ctx.bkt.phiList j).1 == k)).length %
          sc.ctx.prime)
      (encProd (encProd encSeedCore encUnary) (encProd encUnary encUnary)) encNat
    polytime
  let tF (sc : SeedCore) : List ℕ := tensorListAux sc.ctx.prime
    ((List.range sc.ctx.secDim).map (fun r => sc.ctx.sList.getD r 0 % sc.ctx.prime) ++
      [1 % sc.ctx.prime]) (halfDeg G.zDegree)
  let uF (sc : SeedCore) : List ℕ :=
    if sc.flag then
      (List.range sc.ctx.bkt.numBuckets).flatMap fun i =>
        (List.range sc.ctx.bkt.matDim).flatMap fun k =>
          (List.range sc.ctx.bkt.rankCap).map fun a =>
            factorUEntryNat sc.ctx.prime sc.ctx.bkt.toParams sc.ctx.bkt.phiList sc.badList i k a
    else (List.range (sc.ctx.bkt.numBuckets * sc.ctx.bkt.matDim * sc.ctx.bkt.rankCap)).map
      fun _ => 0
  let vF (sc : SeedCore) : List ℕ :=
    if sc.flag then
      (List.range sc.ctx.bkt.numBuckets).flatMap fun i =>
        (List.range sc.ctx.bkt.rankCap).flatMap fun a =>
          (List.range sc.ctx.bkt.matDim).map fun l =>
            factorVEntryNat sc.ctx.prime sc.ctx.bkt.toParams sc.ctx.bkt.phiList
              sc.badList sc.corrList i a l
    else (List.range (sc.ctx.bkt.numBuckets * sc.ctx.bkt.rankCap * sc.ctx.bkt.matDim)).map
      fun _ => 0
  have htList : ComputableInPolyTime tF encSeedCore (encList encNat) := by
    dsimp only [tF]
    polytime
  have huList : ComputableInPolyTime uF encSeedCore (encList encNat) := by
    dsimp only [uF]
    polytime
  have hvList : ComputableInPolyTime vF encSeedCore (encList encNat) := by
    dsimp only [vF]
    polytime
  have hpubEnc := PrimeLWE.computableInPolyTime_encodeNatVec
    (by polytime : ComputableInPolyTime
      (fun sc : SeedCore => sc.bList ++ [(if sc.flag then 1 else 0) % sc.ctx.prime])
      encSeedCore (encList encNat))
  have hprivEnc := PrimeLWE.computableInPolyTime_encodeNatVec
    (by polytime : ComputableInPolyTime (fun sc => (tF sc ++ uF sc) ++ vF sc)
      encSeedCore (encList encNat))
  change ComputableInPolyTime
    (fun sc : SeedCore => encProd encSPRGParam encBits (sc.ctx.param,
      encProd encBits encBits (PrimeLWE.encodeNatVec
        (sc.bList ++ [(if sc.flag then 1 else 0) % sc.ctx.prime]),
        PrimeLWE.encodeNatVec ((tF sc ++ uF sc) ++ vF sc)))) encSeedCore encBits
  polytime

end Cslib.Crypto.Obfuscation.SPRG
