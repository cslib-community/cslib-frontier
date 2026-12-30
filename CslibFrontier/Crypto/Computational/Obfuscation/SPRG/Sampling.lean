/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Computational.Obfuscation.SPRG.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.LWE.SearchToDecision.Efficient
import CslibFrontier.Crypto.Computational.Obfuscation.SPRG.SeedAssembly
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict-PPT samplers, statistical bridges, and Claim 4.4 asymptotics for JLS21 `sPRG`

Completes the uniform efficiency (`SPRGScheme.IsPPT`) and statistical infrastructure underlying the
JLS21 Section 4 `sPRG` security proof ([JainLinSahai2021], `arXiv:2008.09317v1`, Section 4,
pp. 10-19) across all runtime `(κ, n)` schedules:

1. **Uniform strict-PPT `IdSamp'` and `SdSamp'` (`idSamp_ppt`, `sdSamp_ppt`, `isPPT`):** proves
   uniform strict-PPT execution of approximate index and joint seed sampling against the
   `SPRGScheme.IsPPT` contract using `SPRG.SeedAssembly`.
2. **Polynomial encoding widths (`mainWidth`, `sprgOutputWidth`, `encMainWord`):** proves
   polynomially bounded bit lengths for every polynomially bounded seed-length schedule `n`.
3. **Exact-vs-approximate statistical bridges (`closeTo_realDist_realExactDist`,
   `closeTo_idealDist_idealExactDist`, `eventually_seedTVErr_le`):** bounds total variation between
   rejection-free modular / dyadic Bernoulli samplers and exact uniform / `bernoulliFieldNoise`.
4. **Asymptotic JLS21 Claim 4.4 (`eventually_probFlagFalse_le`):** proves `Pr[honestFlag = false]`
   vanishes asymptotically for every polynomially bounded `n` (including constant `n`).

## Main definitions

* `Cslib.Crypto.Obfuscation.SPRG.JLS21SPRGParams.mainWidth`, `sprgOutputWidth`, `encMainWord`,
  `lpnNoise`, `exactSeedLaw`, `approxSeedLaw`, `seedTVErr`, `honestFlag`, `realExactDist`,
  `idealExactDist`, `probFlagFalse`.

## Main results

* `Cslib.Crypto.Obfuscation.SPRG.JLS21SPRGParams.idSamp_ppt`, `sdSamp_ppt`, `isPPT`: full
  `SPRGScheme.IsPPT` efficiency certificate.
* `Cslib.Crypto.Obfuscation.SPRG.JLS21SPRGParams.closeTo_realDist_realExactDist`,
  `closeTo_idealDist_idealExactDist`: Hops 1 and 7 total-variation bridges.
* `Cslib.Crypto.Obfuscation.SPRG.JLS21SPRGParams.eventually_probFlagFalse_le`: Claim 4.4 bound.

## References

* [A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded
  Assumptions*][JainLinSahai2021], STOC 2021 (`arXiv:2008.09317v1`), Section 4 (pp. 10-19).
* Directly builds on in-repo `cslib-frontier` modules
  (`https://github.com/cslib-community/cslib-frontier`, Apache-2.0, commit
  `84cdd93364589aee75231ce618c04f24e4182372`):
  `CslibFrontier/Crypto/Computational/LWE/SearchToDecision/Efficient.lean`
  (Phillipp Schoppmann) and
  `CslibFrontier/Probability/PMF/Bind.lean` (Josha Dekker, Devon Tuma, Kexing Ying,
  Karn Seth, Samuel Schlesinger).
-/

public section

namespace Cslib.Crypto.Obfuscation.SPRG

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto Cslib.Crypto.FieldLPN
open Cslib.Probability Cslib.ProbComp Turing.MultiTapeTM Filter Finset
open scoped BigOperators NNReal ENNReal _root_.Matrix

/-! ### 1. Uniform strict-PPT `IdSamp'`, `SdSamp'`, and `JLS21SPRGParams.isPPT` -/

namespace JLS21SPRGParams
variable (P : JLS21SPRGParams)

private def idSampWord (p : SPRGParam) (flatA flatPhi : List ℕ) : List Bool :=
  let κ := p.secParam
  let n := p.seedParam
  let encA := PrimeLWE.encodeNatRows (PrimeLWE.unflattenRows (P.sampleLen κ n) (P.secDim κ n)
    (flatA.map fun x => x % P.prime κ))
  let encPhi := encList encNat ((List.range (P.outLen κ n)).map fun j =>
    flatPhi.getD j 0 % (P.bucketParams κ n).numBuckets)
  encProd encSPRGParam encBits (p, encProd encBits encBits (encA, encPhi))

private theorem idSampWord_eq (κ n : ℕ) {flatA : List ℕ}
    (hlenA : flatA.length = P.sampleLen κ n * P.secDim κ n) (flatPhi : List ℕ) :
    P.idSampWord ⟨κ, n⟩ flatA flatPhi =
      encParamIndex SPRGParam encSPRGParam
        (fun q => P.Index q.secParam q.seedParam) (fun q => P.encIndex q.secParam q.seedParam)
        ⟨⟨κ, n⟩, ⟨flatToMatrix (P.sampleLen κ n) (P.secDim κ n) (P.prime κ) flatA,
          listToFinVec (P.outLen κ n) (P.bucketParams κ n).numBuckets flatPhi⟩⟩ := by
  dsimp only [idSampWord]
  rw [encParamIndex_apply, encParamIndexFields, encIndex_apply, encIndexFields, encFinNatVec]
  simp only [encProd_apply, encBits_apply]
  refine congrArg (delimit (encSPRGParam ⟨κ, n⟩) ++ ·)
    (congrArg₂ (· ++ ·) (congrArg delimit ?_) ?_)
  · refine PrimeLWE.encodeNatRows_eq_encMatrix _ _ (by simp [PrimeLWE.unflattenRows])
      (fun row hrow => ?_) (fun i c => ?_)
    · simp only [PrimeLWE.unflattenRows, List.mem_map, List.mem_range] at hrow
      obtain ⟨i, hi, rfl⟩ := hrow
      have hle : i * P.secDim κ n + P.secDim κ n ≤ P.sampleLen κ n * P.secDim κ n :=
        (Nat.add_one_mul i _).symm ▸ Nat.mul_le_mul_right _ hi
      refine ⟨by
          simp only [List.length_take, List.length_drop, List.length_map, hlenA]
          omega,
        fun x hx => ?_⟩
      obtain ⟨k, _, rfl⟩ := List.mem_iff_getElem.mp hx
      simpa using Nat.mod_lt _ (Fact.out : Nat.Prime (P.prime κ)).pos
    · have hle : i.val * P.secDim κ n + P.secDim κ n ≤ P.sampleLen κ n * P.secDim κ n :=
        (Nat.add_one_mul i.val _).symm ▸ Nat.mul_le_mul_right _ i.isLt
      have hidx : i.val * P.secDim κ n + c.val < flatA.length := by
        rw [hlenA]
        omega
      simp only [PrimeLWE.unflattenRows, flatToMatrix, Matrix.of_apply, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range i.isLt, Option.map_some, Option.getD_some,
        List.getElem?_take_of_lt c.isLt, List.getElem?_drop, List.getElem?_eq_getElem hidx,
        ZMod.natCast_mod]
  · refine congrArg (encList encNat) (List.ext_getElem (by simp) fun j _ _ => by
      simp [listToFinVec])

private theorem nat_size_poly {α : Type*} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) :
    ComputableInPolyTime (fun x => (f x).size) enc encUnary :=
  (ComputableInPolyTime.length_bits.comp hf.encoding_comp).of_enc_eq fun x =>
    congrArg encUnary (by simp [encNat_apply, Nat.size_eq_bits_len])

private def idSampWordPair : (SPRGParam × List ℕ) → List ℕ → List Bool
  | (p, flatA), flatPhi => P.idSampWord p flatA flatPhi

private theorem idSampWord_poly :
    ComputableInPolyTime (fun pair => P.idSampWordPair pair.1 pair.2)
      (encProd (encProd encSPRGParam (encList encNat)) (encList encNat)) encBits := by
  let encIn := encProd (encProd encSPRGParam (encList encNat)) (encList encNat)
  have hprime := P.prime_param_poly
  have hsamp := P.sampleLen_poly
  have hsdim := P.secDim_poly
  have hout := P.outLen_poly
  have hnumB := P.numBuckets_poly
  have hmodA : ComputableInPolyTime
      (fun ((p, flatA), (_ : List ℕ)) => flatA.map fun x => x % P.prime p.secParam)
      encIn (encList encNat) := by polytime
  have hunflatA : ComputableInPolyTime
      (fun ((p, flatA), (_ : List ℕ)) =>
        PrimeLWE.unflattenRows (P.sampleLen p.secParam p.seedParam)
          (P.secDim p.secParam p.seedParam) (flatA.map fun x => x % P.prime p.secParam))
      encIn (encList (encList encNat)) := by
    unfold PrimeLWE.unflattenRows
    polytime
  have hencA := PrimeLWE.computableInPolyTime_encodeNatRows hunflatA
  have hphiStep : ComputableInPolyTime
      (fun (((p, (_ : List ℕ)), flatPhi), j) =>
        flatPhi.getD j 0 % (P.bucketParams p.secParam p.seedParam).numBuckets)
      (encProd encIn encUnary) encNat :=
    ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.listGetDWithInput (by polytime) (by polytime) 0) (by polytime)
  have hencPhi := (by polytime : ComputableInPolyTime
    (fun ((p, (_ : List ℕ)), flatPhi) => (List.range (P.outLen p.secParam p.seedParam)).map fun j =>
      flatPhi.getD j 0 % (P.bucketParams p.secParam p.seedParam).numBuckets)
    encIn (encList encNat)).encoding_comp
  unfold idSampWordPair idSampWord
  polytime

/-- Uniform strict-PPT certificate for `IdSamp'` (`SPRGScheme.IsPPT.idSamp_ppt`). -/
theorem idSamp_ppt :
    IsPPTOn encSPRGParam
      (encParamIndex SPRGParam encSPRGParam
        (fun p => P.Index p.secParam p.seedParam) (fun p => P.encIndex p.secParam p.seedParam))
      (fun p => (fun idx => (⟨p, idx⟩ : ParamIndex SPRGParam
        (fun q => P.Index q.secParam q.seedParam))) <$> P.idSamp p.secParam p.seedParam) := by
  have hprime := P.prime_param_poly
  have hsamp := P.sampleLen_poly
  have hsdim := P.secDim_poly
  have hout := P.outLen_poly
  have hnumB := P.numBuckets_poly
  have hpSize := nat_size_poly hprime
  have hnumBSize := nat_size_poly (by polytime : ComputableInPolyTime
    (fun p : SPRGParam => (P.bucketParams p.secParam p.seedParam).numBuckets) encSPRGParam encNat)
  have hA : IsPPTOn encSPRGParam (encList encNat)
      (fun p => OracleComp.replicate
        (P.sampleLen p.secParam p.seedParam * P.secDim p.secParam p.seedParam)
        (sampleModNat ((P.prime p.secParam).size + p.secParam) (P.prime p.secParam))) :=
    (isPPTOn_sampleModNat (by polytime) hprime).replicate (by polytime)
  have hPhi : IsPPTOn (encProd encSPRGParam (encList encNat)) (encList encNat)
      (fun q => OracleComp.replicate (P.outLen q.1.secParam q.1.seedParam)
        (sampleModNat ((P.bucketParams q.1.secParam q.1.seedParam).numBuckets.size + q.1.secParam)
          (P.bucketParams q.1.secParam q.1.seedParam).numBuckets)) :=
    (isPPTOn_sampleModNat (by polytime) (by polytime)).replicate (by polytime)
  rw [isPPTOn_iff_encoded]
  refine (hA.bind_with (second := fun p flatA =>
      (fun flatPhi => P.idSampWord p flatA flatPhi) <$>
        OracleComp.replicate (P.outLen p.secParam p.seedParam)
          (sampleModNat ((P.bucketParams p.secParam p.seedParam).numBuckets.size + p.secParam)
            (P.bucketParams p.secParam p.seedParam).numBuckets))
      (hPhi.map_with P.idSampWord_poly)).congr fun ⟨κ, n⟩ => ?_
  rw [ProbComp.eval_map, ProbComp.eval_map]
  simp only [idSamp, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map,
    PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  exact Probability.PMF.bind_congr_on_support _ _ _ fun flatA hflatA =>
    Probability.PMF.bind_congr_on_support _ _ _ fun flatPhi _ => congrArg PMF.pure
      (P.idSampWord_eq κ n ((ProbComp.mem_support_replicate_iff _ _ _).mp hflatA).1 flatPhi)

private noncomputable def sdSComp
    (x : ParamIndex SPRGParam (fun p => P.Index p.secParam p.seedParam)) : ProbComp (List ℕ) :=
  OracleComp.replicate (P.secDim x.param.secParam x.param.seedParam)
    (sampleModNat ((P.prime x.param.secParam).size + x.param.secParam) (P.prime x.param.secParam))

private noncomputable def sdEComp
    (x : ParamIndex SPRGParam (fun p => P.Index p.secParam p.seedParam)) : ProbComp (List ℕ) :=
  OracleComp.replicate (P.sampleLen x.param.secParam x.param.seedParam)
    (sampleBernoulliFieldNoiseNat x.param.secParam (lpnNoiseNum P.δNum P.δDen
      (P.secDim x.param.secParam x.param.seedParam) x.param.secParam)
      ((P.prime x.param.secParam).size + x.param.secParam) (P.prime x.param.secParam))

private def sdPostFn
    (q : (ParamIndex SPRGParam (fun p => P.Index p.secParam p.seedParam) × List Bool) × List ℕ)
    (eList : List ℕ) : List Bool :=
  let g := P.genPolyCtxOfWord q.1.1.param
    (P.encIndex q.1.1.param.secParam q.1.1.param.seedParam q.1.1.index)
  assembleSeedsWordFromCore P.prg (computeSeedCore P.prg
    ⟨q.1.1.param, g.prime, g.sampleLen, g.secDim, g.bkt, g.aRows, q.1.2, q.2, eList⟩)

/-- Uniform strict-PPT certificate for `SdSamp'` (`SPRGScheme.IsPPT.sdSamp_ppt`). -/
theorem sdSamp_ppt :
    IsPPTOn
      (encParamIndex SPRGParam encSPRGParam
        (fun p => P.Index p.secParam p.seedParam) (fun p => P.encIndex p.secParam p.seedParam))
      (encParamSeedPair SPRGParam encSPRGParam
        (fun p => P.pubLen p.secParam p.seedParam) (fun p => P.privLen p.secParam p.seedParam)
        (fun p => P.prime p.secParam))
      (fun x => (fun sd => (⟨x.param, sd⟩ : ParamSeedPair SPRGParam
        (fun q => P.pubLen q.secParam q.seedParam) (fun q => P.privLen q.secParam q.seedParam)
        (fun q => P.prime q.secParam))) <$>
          P.sdSamp x.param.secParam x.param.seedParam x.index) := by
  let IdxF := fun p : SPRGParam => P.Index p.secParam p.seedParam
  let encIn := encParamIndex SPRGParam encSPRGParam IdxF
    (fun p => P.encIndex p.secParam p.seedParam)
  let encISS := encProd (encProd encIn encBits) (encList encNat)
  have hparam := encParamIndex_param_polyTime _ _ _ _ (ComputableInPolyTime.id' (encIn := encIn))
  have hidxWord := encParamIndex_index_polyTime _ _ _ _ (ComputableInPolyTime.id' (encIn := encIn))
  have hprime := P.prime_param_poly
  have hsamp := P.sampleLen_poly
  have hsdim := P.secDim_poly
  have hpSize := nat_size_poly (hprime.comp hparam)
  have hnoise := computableInPolyTime_lpnNoiseNum (δNum := P.δNum) (δDen := P.δDen)
  have hg := P.genPolyCtxOfWord_poly
  have hc := computeSeedCore_poly P.prg
  have ha := assembleSeedsWordFromCore_poly P.prg
  have hs : IsPPTOn (encProd encIn encBits) (encList encNat) (fun q => P.sdSComp q.1) :=
    (isPPTOn_sampleModNat (by polytime) (by polytime)).replicate (by polytime)
  have he : IsPPTOn encISS (encList encNat) (fun q => P.sdEComp q.1.1) :=
    (isPPTOn_sampleBernoulliFieldNoiseNat (by polytime) (by polytime)
      (by polytime) (by polytime)).replicate (by polytime)
  rw [isPPTOn_iff_encoded]
  refine (show IsPPTOn encIn encBits (fun x =>
      BitString.sampleList (P.sampleLen x.param.secParam x.param.seedParam) >>= fun σ =>
        P.sdSComp x >>= fun s => (fun e => P.sdPostFn ((x, σ), s) e) <$> P.sdEComp x) by
    have hpost : ComputableInPolyTime (fun p => P.sdPostFn p.1 p.2)
        (encProd encISS (encList encNat)) encBits := by
      dsimp only [sdPostFn]
      polytime
    realize_ppt).congr fun ⟨⟨κ, n⟩, idx⟩ => ?_
  simp only [sdSamp, sdSComp, sdEComp, sdPostFn, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun σList _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun sList _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun eList _ => congrArg PMF.pure ?_
  exact P.assembleSeedsWord_eq κ n idx σList sList eList

/-- Full uniform strict-PPT certificate `P.toSPRGScheme.IsPPT`. -/
theorem isPPT : P.toSPRGScheme.IsPPT where
  idSamp_ppt := P.idSamp_ppt
  sdSamp_ppt := P.sdSamp_ppt
  eval_poly := P.eval_poly

/-! ### 2. Polynomial encoding widths and schedule growth bounds -/

/-- Upper bound on the encoded bit length of `PrimeLWE.encZModVec k q`. -/
@[expose] def encZModVecMaxLen (k q : ℕ) : ℕ := k * (2 * (q.size + 1) + 1)

/-- Upper bound on the encoded bit length of `encFinNatVec m B`. -/
@[expose] def encFinNatVecMaxLen (m B : ℕ) : ℕ := m * (2 * B.size + 1)

/-- Upper bound on the encoded bit length of `P.encIndex κ n`. -/
@[expose] def indexMaxLen (κ n : ℕ) : ℕ :=
  2 * PrimeLWE.encMatrixMaxLen (P.sampleLen κ n) (P.secDim κ n) (P.prime κ) + 1 +
    encFinNatVecMaxLen (P.outLen κ n) (P.bucketParams κ n).numBuckets

/-- Upper bound on the encoded bit length of `encMainWord P κ n`. -/
@[expose] def mainWidth (κ n : ℕ) : ℕ :=
  2 * P.indexMaxLen κ n + 1 +
    (2 * encZModVecMaxLen (P.sampleLen κ n) (P.prime κ) + 1 + P.outLen κ n)

/-- Upper bound on the encoded bit length of `encIndexSeedOutput` for `P.toSPRGScheme`. -/
@[expose] def sprgOutputWidth (κ n : ℕ) : ℕ :=
  2 * P.indexMaxLen κ n + 1 +
    (2 * encZModVecMaxLen (P.pubLen κ n) (P.prime κ) + 1 +
      encZModVecMaxLen (P.outLen κ n) (P.prime κ))

/-- Framed main-view word `(A, φ, b, y)` before applying the 1-bit `flag` mask. -/
@[expose] def encMainWord (κ n : ℕ)
    (A : Matrix (Fin (P.sampleLen κ n)) (Fin (P.secDim κ n)) (ZMod (P.prime κ)))
    (φ : Fin (P.outLen κ n) → Fin (P.bucketParams κ n).numBuckets)
    (b : Fin (P.sampleLen κ n) → ZMod (P.prime κ))
    (y : BitString (P.outLen κ n)) : List Bool :=
  encProd (P.encIndex κ n) (encProd (PrimeLWE.encZModVec (P.sampleLen κ n) (P.prime κ)) encBits)
    (⟨A, φ⟩, (b, List.ofFn y))

/-- Encoded bit length of `PrimeLWE.encZModVec k q v` is at most `encZModVecMaxLen k q`. -/
theorem length_encZModVec_le {k q : ℕ} [NeZero q] (v : Fin k → ZMod q) :
    (PrimeLWE.encZModVec k q v).length ≤ encZModVecMaxLen k q := by
  dsimp only [PrimeLWE.encZModVec, Function.Embedding.coeFn_mk, encZModVecMaxLen]
  refine length_encList_le_mul (PrimeLWE.encZMod q) (by simp) fun x hx => ?_
  rw [List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  dsimp only [PrimeLWE.encZMod, Function.Embedding.coeFn_mk]
  rw [length_encIntBin, ZMod.cast_eq_val, Int.natAbs_natCast]
  exact Nat.add_le_add_right (Nat.size_le_size (ZMod.val_lt (v i)).le) 1

/-- Encoded bit length of `encFinNatVec m B φ` is at most `encFinNatVecMaxLen m B`. -/
theorem length_encFinNatVec_le {m B : ℕ} (φ : Fin m → Fin B) :
    (encFinNatVec m B φ).length ≤ encFinNatVecMaxLen m B := by
  dsimp only [encFinNatVec, Function.Embedding.coeFn_mk, encFinNatVecMaxLen]
  refine length_encList_le_mul encNat (by simp) fun x hx => ?_
  rw [List.mem_ofFn] at hx
  obtain ⟨j, rfl⟩ := hx
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le_size (φ j).isLt.le

/-- Encoded bit length of `P.encIndex κ n idx` is at most `P.indexMaxLen κ n`. -/
theorem length_encIndex_le (κ n : ℕ) (idx : P.Index κ n) :
    (P.encIndex κ n idx).length ≤ P.indexMaxLen κ n := by
  rcases idx with ⟨A, φ⟩
  rw [encIndex_apply, encIndexFields, encProd_apply]
  simp only [List.length_append, length_delimit, indexMaxLen]
  exact Nat.add_le_add (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 (PrimeLWE.length_encMatrix_le A)) 1) (length_encFinNatVec_le φ)

/-- Encoded bit length of `P.encMainWord κ n A φ b y` is at most `P.mainWidth κ n`. -/
theorem length_encMainWord_le (κ n : ℕ)
    (A : Matrix (Fin (P.sampleLen κ n)) (Fin (P.secDim κ n)) (ZMod (P.prime κ)))
    (φ : Fin (P.outLen κ n) → Fin (P.bucketParams κ n).numBuckets)
    (b : Fin (P.sampleLen κ n) → ZMod (P.prime κ)) (y : BitString (P.outLen κ n)) :
    (P.encMainWord κ n A φ b y).length ≤ P.mainWidth κ n := by
  simp only [encMainWord, encProd_apply, encBits_apply, List.length_append, length_delimit,
    List.length_ofFn, mainWidth]
  exact Nat.add_le_add (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 (P.length_encIndex_le κ n ⟨A, φ⟩)) 1)
    (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (length_encZModVec_le b)) 1) (P.outLen κ n))

/-- Encoded bit length of `encIndexSeedOutput` is at most `P.sprgOutputWidth κ n`. -/
theorem length_encIndexSeedOutput_le (κ n : ℕ)
    (x : IndexSeedOutput (P.Index κ n) (P.pubLen κ n) (P.outLen κ n) (P.prime κ)) :
    (encIndexSeedOutput _ (P.encIndex κ n) (P.pubLen κ n) (P.outLen κ n) (P.prime κ) x).length ≤
      P.sprgOutputWidth κ n := by
  rcases x with ⟨idx, pub, out⟩
  rw [encIndexSeedOutput_apply, encIndexSeedOutputFields]
  simp only [encProd_apply, List.length_append, length_delimit, sprgOutputWidth]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (P.length_encIndex_le κ n idx))
    1) (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (length_encZModVec_le pub)) 1)
      (length_encZModVec_le out))

/-- `(P.prime κ).size` is polynomially bounded in `κ`. -/
theorem primeSize_polyBound : PolynomiallyBounded (fun κ => (P.prime κ).size) := by
  obtain ⟨f, hf, hle⟩ := P.prime_poly.polyBounded_length
  exact PolynomiallyBounded.mono_of_le hf fun κ => by
    simpa [encNat_apply, encUnary_apply, Nat.size_eq_bits_len] using hle κ

/-- `fun κ => P.secDim κ (n κ)` is polynomially bounded for any `PolynomiallyBounded n`. -/
theorem secDim_polyBound {n : ℕ → ℕ} (hn : PolynomiallyBounded n) :
    PolynomiallyBounded (fun κ => P.secDim κ (n κ)) :=
  PolynomiallyBounded.mono_of_le (by fun_prop : PolynomiallyBounded fun κ =>
      n κ + (κ + 2) ^ (7 * P.rootExp)) fun κ =>
    Nat.add_le_add_right ((Nat.le_self_pow P.halfDeg_pos.ne' _).trans
      (Nat.pow_nthRoot_le (Or.inl P.halfDeg_pos.ne'))) _

/-- `fun κ => P.sampleLen κ (n κ)` is polynomially bounded for any `PolynomiallyBounded n`. -/
theorem sampleLen_polyBound {n : ℕ → ℕ} (hn : PolynomiallyBounded n) :
    PolynomiallyBounded (fun κ => P.sampleLen κ (n κ)) := by
  have := P.secDim_polyBound hn
  unfold sampleLen
  fun_prop

/-- `fun κ => P.outLen κ (n κ)` is polynomially bounded for any `PolynomiallyBounded n`. -/
theorem outLen_polyBound {n : ℕ → ℕ} (hn : PolynomiallyBounded n) :
    PolynomiallyBounded (fun κ => P.outLen κ (n κ)) := by
  have := P.sampleLen_polyBound hn
  exact PolynomiallyBounded.mono_of_le
    (by fun_prop : PolynomiallyBounded fun κ => (P.sampleLen κ (n κ)) ^ (P.stretchDen + 1))
    fun κ =>
      (Nat.le_self_pow P.stretchDen_pos.ne' _).trans
        (Nat.pow_nthRoot_le (Or.inl P.stretchDen_pos.ne'))

/-- `fun κ => (P.bucketParams κ (n κ)).numBuckets` is polynomially bounded. -/
theorem numBuckets_polyBound {n : ℕ → ℕ} (hn : PolynomiallyBounded n) :
    PolynomiallyBounded (fun κ => (P.bucketParams κ (n κ)).numBuckets) := by
  have := P.outLen_polyBound hn
  exact PolynomiallyBounded.mono_of_le (by fun_prop) fun κ =>
    Nat.add_le_add_right (Nat.div_le_self _ _) 2

/-- `fun κ => P.mainWidth κ (n κ)` is polynomially bounded for any `PolynomiallyBounded n`. -/
theorem mainWidth_polyBound {n : ℕ → ℕ} (hn : PolynomiallyBounded n) :
    PolynomiallyBounded (fun κ => P.mainWidth κ (n κ)) := by
  have := P.secDim_polyBound hn
  have := P.sampleLen_polyBound hn
  have := P.outLen_polyBound hn
  have := P.primeSize_polyBound
  have := PrimeLWE.polynomiallyBounded_encMatrixMaxLen (P.sampleLen_polyBound hn)
    (P.secDim_polyBound hn) P.primeSize_polyBound
  have := PolynomiallyBounded.mono_of_le (P.numBuckets_polyBound hn) fun κ =>
    Nat.size_le_self (P.bucketParams κ (n κ)).numBuckets
  unfold mainWidth indexMaxLen encFinNatVecMaxLen encZModVecMaxLen
  fun_prop

/-- `fun κ => P.sprgOutputWidth κ (n κ)` is polynomially bounded. -/
theorem sprgOutputWidth_polyBound {n : ℕ → ℕ} (hn : PolynomiallyBounded n) :
    PolynomiallyBounded (fun κ => P.sprgOutputWidth κ (n κ)) := by
  have := P.secDim_polyBound hn
  have := P.sampleLen_polyBound hn
  have := P.outLen_polyBound hn
  have := P.primeSize_polyBound
  have := PrimeLWE.polynomiallyBounded_encMatrixMaxLen (P.sampleLen_polyBound hn)
    (P.secDim_polyBound hn) P.primeSize_polyBound
  have := PolynomiallyBounded.mono_of_le (P.numBuckets_polyBound hn) fun κ =>
    Nat.size_le_self (P.bucketParams κ (n κ)).numBuckets
  unfold sprgOutputWidth indexMaxLen encFinNatVecMaxLen encZModVecMaxLen pubLen
  fun_prop

end JLS21SPRGParams

/-! ### 3. `CloseTo` bridges and exact-vs-approximate sampling -/

/-- Total-variation closeness `CloseTo X Y ε` implies `CircuitIndistinguishableAt` for all sizes. -/
theorem circuitIndistinguishableAt_of_closeTo {w sizeBound : ℕ} {ε : ℝ≥0}
    {X Y : PMF (List Bool)} (hX : ∀ bs ∈ X.support, bs.length ≤ w)
    (hY : ∀ bs ∈ Y.support, bs.length ≤ w) (h : CloseTo X Y ε) :
    CircuitIndistinguishableAt w sizeBound ε X Y := by
  refine ⟨hX, hY, fun D _ => ?_⟩
  rw [← NNReal.coe_le_coe, coe_circuitDistinguishingAdvantage]
  have hmap := h.map fun bs => D.eval interpretation (toFixedBitString w bs) 0
  rw [← ENNReal.ofReal_coe_nnreal] at hmap
  simpa only [PMF.toOuterMeasure_apply_singleton] using hmap.abs_toReal_sub_le ε.coe_nonneg {true}

private theorem closeTo_replicate_of_closeTo {α β : Type} {p : ProbComp α} {f : α → β} {ν : PMF β}
    {ε : ℝ≥0} (h : CloseTo ((ProbComp.eval p).map f) ν ε) (k : ℕ) :
    CloseTo ((ProbComp.eval (OracleComp.replicate k p)).map (List.map f))
      ((Probability.PMF.iid ν k).map List.ofFn) (((k : ℝ≥0) * ε : ℝ≥0)) := by
  induction k with
  | zero => simp [Probability.PMF.iid]
  | succ k ih =>
    have hlhs : (ProbComp.eval (OracleComp.replicate (k + 1) p)).map (List.map f) =
        ((ProbComp.eval p).map f).bind fun b =>
          ((ProbComp.eval (OracleComp.replicate k p)).map (List.map f)).map (List.cons b) := by
      simp only [OracleComp.replicate_succ, ProbComp.eval_bind, ProbComp.eval_map, PMF.map_bind,
        PMF.bind_map, PMF.map_comp, Function.comp_def, List.map_cons]
    have hrhs : (Probability.PMF.iid ν (k + 1)).map List.ofFn =
        ν.bind fun b => ((Probability.PMF.iid ν k).map List.ofFn).map (List.cons b) := by
      simp only [Probability.PMF.iid, PMF.monad_bind_eq_bind, PMF.map_bind, PMF.map_comp,
        Function.comp_def, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    have hsum : ((((k + 1 : ℕ) : ℝ≥0) * ε : ℝ≥0) : ℝ≥0∞) =
        (ε : ℝ≥0∞) + (((k : ℝ≥0) * ε : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_add]
      refine congrArg ENNReal.ofNNReal ?_
      push_cast
      ring
    rw [hlhs, hrhs, hsum]
    exact h.bind fun b _ => ih.map (List.cons b)

private theorem closeTo_replicate_vec {β : Type} [Finite β] {prog : ProbComp ℕ} {f : ℕ → β}
    {d : β} (hf0 : f 0 = d) {ν : PMF β} {ε : ℝ≥0}
    (h : CloseTo ((ProbComp.eval prog).map f) ν ε) (k : ℕ) :
    CloseTo ((ProbComp.eval (OracleComp.replicate k prog)).map fun xs (i : Fin k) =>
        f (xs.getD i.val 0))
      (PMF.pi fun _ : Fin k => ν) (((k : ℝ≥0) * ε : ℝ≥0)) := by
  let _ : Fintype β := Fintype.ofFinite β
  let g (xs : List β) : Fin k → β := fun i => xs.getD i.val d
  have hlhs : ∀ xs : List ℕ, g (xs.map f) = fun i => f (xs.getD i.val 0) := fun xs =>
    funext fun i => by
      simp only [g, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases xs[i.val]? <;> simp [hf0]
  have hrhs : ((Probability.PMF.iid ν k).map List.ofFn).map g = PMF.pi fun _ : Fin k => ν := by
    rw [Probability.PMF.iid_eq_pi, PMF.map_comp]
    exact (congrArg (PMF.map · _) (funext fun v => funext fun i => by
      simp [g, List.getD_eq_getElem?_getD, i.isLt])).trans (PMF.map_id _)
  simpa [PMF.map_comp, Function.comp_def, hlhs, hrhs] using
    (closeTo_replicate_of_closeTo h k).map g

namespace JLS21SPRGParams
variable (P : JLS21SPRGParams)

/-- Sparse Bernoulli LPN noise law `D_{ℓ^{-δ}}(p)` at runtime `(κ, n)`. -/
@[expose] noncomputable def lpnNoise (κ n : ℕ) : PMF (ZMod (P.prime κ)) :=
  bernoulliFieldNoise (P.prime κ) (lpnRate (P.secDim κ n) P.delta)
    (lpnRate_le_one _ P.delta_pos.le)

/-- Raw seed tuple `(A, φ, σ, s, e)` under the exact uniform / `bernoulliFieldNoise` law. -/
@[expose] noncomputable def exactSeedLaw (κ n : ℕ) :
    PMF (P.Index κ n × BitString (P.sampleLen κ n) ×
      (Fin (P.secDim κ n) → ZMod (P.prime κ)) × (Fin (P.sampleLen κ n) → ZMod (P.prime κ))) :=
  (PMF.uniformOfFintype (Matrix (Fin (P.sampleLen κ n)) (Fin (P.secDim κ n))
    (ZMod (P.prime κ)))).bind
    fun A => (PMF.uniformOfFintype (Fin (P.outLen κ n) → Fin (P.bucketParams κ n).numBuckets)).bind
    fun φ => (PMF.uniformOfFintype (BitString (P.sampleLen κ n))).bind fun σ =>
    (PMF.uniformOfFintype (Fin (P.secDim κ n) → ZMod (P.prime κ))).bind fun s =>
    (PMF.pi fun _ : Fin (P.sampleLen κ n) => P.lpnNoise κ n).map fun e => (⟨A, φ⟩, σ, s, e)

/-- Raw seed tuple `(A, φ, σ, s, e)` under the approximate rejection-free samplers. -/
@[expose] noncomputable def approxSeedLaw (κ n : ℕ) :
    PMF (P.Index κ n × BitString (P.sampleLen κ n) ×
      (Fin (P.secDim κ n) → ZMod (P.prime κ)) × (Fin (P.sampleLen κ n) → ZMod (P.prime κ))) :=
  (ProbComp.eval (P.idSamp κ n)).bind fun idx =>
  ((ProbComp.eval (BitString.sampleList (P.sampleLen κ n))).map
    (BitString.ofList (P.sampleLen κ n))).bind fun σ =>
  ((ProbComp.eval (OracleComp.replicate (P.secDim κ n)
    (sampleModNat ((P.prime κ).size + κ) (P.prime κ)))).map
    (listToZModVec (P.secDim κ n) (P.prime κ))).bind fun s =>
  ((ProbComp.eval (OracleComp.replicate (P.sampleLen κ n)
    (sampleBernoulliFieldNoiseNat κ (lpnNoiseNum P.δNum P.δDen (P.secDim κ n) κ)
      ((P.prime κ).size + κ) (P.prime κ)))).map
    (listToZModVec (P.sampleLen κ n) (P.prime κ))).map fun e => (idx, σ, s, e)

/-- Explicit total-variation error schedule between `approxSeedLaw` and `exactSeedLaw`. -/
@[expose] noncomputable def seedTVErr (κ n : ℕ) : ℝ≥0 :=
  ((P.sampleLen κ n * P.secDim κ n + P.outLen κ n + P.secDim κ n + 2 * P.sampleLen κ n : ℕ) : ℝ≥0) /
    (2 : ℝ≥0) ^ κ

private theorem one_div_two_pow_coe (k : ℕ) :
    (1 : ℝ≥0∞) / 2 ^ k = (((1 : ℝ≥0) / (2 : ℝ≥0) ^ k : ℝ≥0) : ℝ≥0∞) := by
  rw [ENNReal.coe_div (pow_ne_zero k two_ne_zero)]
  simp

private theorem closeTo_flatToMatrix_uniform (rows cols q prec : ℕ) [NeZero q] :
    CloseTo
      ((ProbComp.eval (OracleComp.replicate (rows * cols) (sampleModNat (q.size + prec) q))).map
        (flatToMatrix rows cols q))
      (PMF.uniformOfFintype (Matrix (Fin rows) (Fin cols) (ZMod q)))
      ((((rows * cols : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / (2 : ℝ≥0) ^ prec) : ℝ≥0)) := by
  have hbase := (closeTo_uniform_sampleModNat_residue q prec).symm
  rw [one_div_two_pow_coe] at hbase
  let eMat : (Fin (rows * cols) → ZMod q) ≃ Matrix (Fin rows) (Fin cols) (ZMod q) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)
  have hmap := (closeTo_replicate_vec (d := (0 : ZMod q)) Nat.cast_zero hbase (rows * cols)).map
    eMat
  have hunif : (PMF.pi fun _ : Fin (rows * cols) => PMF.uniformOfFintype (ZMod q)).map eMat =
      PMF.uniformOfFintype (Matrix (Fin rows) (Fin cols) (ZMod q)) := by
    rw [PMF.pi_uniformOfFintype]
    relabel_uniform eMat
  rw [hunif, PMF.map_comp] at hmap
  rw [show flatToMatrix rows cols q = (eMat ∘ fun xs (i : Fin (rows * cols)) => (xs.getD i.val 0 :
      ZMod q)) from funext fun xs => Matrix.ext fun i c => by
    change (xs.getD (i.val * cols + c.val) 0 : ZMod q) =
      (xs.getD (c.val + cols * i.val) 0 : ZMod q)
    rw [mul_comm, add_comm]]
  exact hmap

private theorem closeTo_listToFinVec_uniform (m B prec : ℕ) [NeZero B] :
    CloseTo
      ((ProbComp.eval (OracleComp.replicate m (sampleModNat (B.size + prec) B))).map
        (listToFinVec m B))
      (PMF.uniformOfFintype (Fin m → Fin B))
      ((((m : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / (2 : ℝ≥0) ^ prec) : ℝ≥0)) := by
  let toFin : ZMod B ≃ Fin B :=
    { toFun := fun z => ⟨z.val, ZMod.val_lt z⟩, invFun := fun i => (i.val : ZMod B),
      left_inv := ZMod.natCast_zmod_val,
      right_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt) }
  have hb := (closeTo_uniform_sampleModNat_residue B prec).symm.map toFin
  rw [Probability.PMF.uniformOfFintype_map_equiv toFin, PMF.map_comp, one_div_two_pow_coe] at hb
  have hmap := closeTo_replicate_vec (d := (⟨0, NeZero.pos B⟩ : Fin B)) (by simp [toFin]) hb m
  rw [PMF.pi_uniformOfFintype] at hmap
  rw [show listToFinVec m B = fun xs (j : Fin m) => (toFin ∘ Nat.cast) (xs.getD j.val 0) from
    funext fun xs => funext fun j => Fin.ext (by simp [toFin, listToFinVec])]
  exact hmap

private theorem closeTo_idSamp_uniform (κ n : ℕ) :
    CloseTo (ProbComp.eval (P.idSamp κ n))
      ((PMF.uniformOfFintype (Matrix (Fin (P.sampleLen κ n)) (Fin (P.secDim κ n))
        (ZMod (P.prime κ)))).bind fun A =>
        (PMF.uniformOfFintype (Fin (P.outLen κ n) → Fin (P.bucketParams κ n).numBuckets)).map
          fun φ => (⟨A, φ⟩ : P.Index κ n))
      ((((P.sampleLen κ n * P.secDim κ n + P.outLen κ n : ℕ) : ℝ≥0) *
        ((1 : ℝ≥0) / (2 : ℝ≥0) ^ κ) : ℝ≥0)) := by
  have hrew : ProbComp.eval (P.idSamp κ n) =
      ((ProbComp.eval (OracleComp.replicate (P.sampleLen κ n * P.secDim κ n)
        (sampleModNat ((P.prime κ).size + κ) (P.prime κ)))).map
        (flatToMatrix (P.sampleLen κ n) (P.secDim κ n) (P.prime κ))).bind fun A =>
      ((ProbComp.eval (OracleComp.replicate (P.outLen κ n)
        (sampleModNat ((P.bucketParams κ n).numBuckets.size + κ)
          (P.bucketParams κ n).numBuckets))).map
        (listToFinVec (P.outLen κ n) (P.bucketParams κ n).numBuckets)).map
          fun φ => (⟨A, φ⟩ : P.Index κ n) := by
    simp only [idSamp, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  rw [hrew]
  refine ((closeTo_flatToMatrix_uniform (P.sampleLen κ n) (P.secDim κ n) (P.prime κ) κ).bind
    fun A _ => (closeTo_listToFinVec_uniform (P.outLen κ n) (P.bucketParams κ n).numBuckets κ).map
      fun φ => (⟨A, φ⟩ : P.Index κ n)).mono (le_of_eq ?_)
  rw [← ENNReal.coe_add]
  refine congrArg ENNReal.ofNNReal ?_
  push_cast
  ring

/-- Statistical closeness of `approxSeedLaw P κ n` and `exactSeedLaw P κ n`. -/
theorem closeTo_approxSeedLaw_exactSeedLaw (κ n : ℕ) :
    CloseTo (P.approxSeedLaw κ n) (P.exactSeedLaw κ n) (P.seedTVErr κ n) := by
  have hS0 := (closeTo_uniform_sampleModNat_residue (P.prime κ) κ).symm
  rw [one_div_two_pow_coe] at hS0
  have hS := closeTo_replicate_vec (d := (0 : ZMod (P.prime κ))) Nat.cast_zero hS0 (P.secDim κ n)
  rw [PMF.pi_uniformOfFintype] at hS
  have hfl : lpnNoiseNum P.δNum P.δDen (P.secDim κ n) κ =
      ⌊(lpnRate (P.secDim κ n) P.delta : ℝ) * (2 : ℝ) ^ κ⌋₊ :=
    lpnNoiseNum_eq_floor P.hδNum (P.hδNum.trans P.hδLt)
  have he1 := hfl ▸ closeTo_bernoulliFieldNoise_of_real (coinBits := κ) (prec := κ) (p := P.prime κ)
    (r := lpnRate (P.secDim κ n) P.delta) (lpnRate_le_one _ P.delta_pos.le)
  have hE := closeTo_replicate_vec (d := (0 : ZMod (P.prime κ))) Nat.cast_zero he1 (P.sampleLen κ n)
  have hσ : (ProbComp.eval (BitString.sampleList (P.sampleLen κ n))).map
      (BitString.ofList (P.sampleLen κ n)) =
      PMF.uniformOfFintype (BitString (P.sampleLen κ n)) := by
    rw [BitString.eval_sampleList, BitString.uniformList_ofList]
  have hcomb := (P.closeTo_idSamp_uniform κ n).bind fun idx _ =>
    CloseTo.bind_right (PMF.uniformOfFintype (BitString (P.sampleLen κ n))) fun σ _ =>
      hS.bind fun s _ => hE.map fun e => (idx, σ, s, e)
  have hrhs_eq :
      ((PMF.uniformOfFintype (Matrix (Fin (P.sampleLen κ n)) (Fin (P.secDim κ n))
          (ZMod (P.prime κ)))).bind fun A =>
        (PMF.uniformOfFintype (Fin (P.outLen κ n) → Fin (P.bucketParams κ n).numBuckets)).map
          fun φ => (⟨A, φ⟩ : P.Index κ n)).bind (fun idx =>
        (PMF.uniformOfFintype (BitString (P.sampleLen κ n))).bind fun σ =>
          (PMF.uniformOfFintype (Fin (P.secDim κ n) → ZMod (P.prime κ))).bind fun s =>
            (PMF.pi fun _ : Fin (P.sampleLen κ n) => P.lpnNoise κ n).map fun e => (idx, σ, s, e)) =
      P.exactSeedLaw κ n := by
    simp only [exactSeedLaw, pmf_norm]
  rw [approxSeedLaw, hσ, ← hrhs_eq]
  refine hcomb.mono (le_of_eq ?_)
  rw [← ENNReal.coe_add, ← ENNReal.coe_add]
  exact congrArg ENNReal.ofNNReal (by
    simp only [seedTVErr, div_eq_mul_inv, one_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring)

/-- Honest bucket flag `bucketFlag (P.bucketParams κ n) φ (badOutputs ... e)`. -/
@[expose] noncomputable def honestFlag (κ n : ℕ)
    (φ : Fin (P.outLen κ n) → Fin (P.bucketParams κ n).numBuckets)
    (e : Fin (P.sampleLen κ n) → ZMod (P.prime κ)) : Bool :=
  bucketFlag (P.bucketParams κ n) φ
    (badOutputs (fun j : Fin (P.outLen κ n) => depVars P.prg (P.sampleLen κ n) j.val) e)

/-- Exact real `sPRG` word distribution (exact uniform `A, φ, σ, s` and exact LPN noise `e`). -/
@[expose] noncomputable def realExactDist (κ n : ℕ) : PMF (List Bool) :=
  (P.exactSeedLaw κ n).map fun ⟨idx, σ, s, e⟩ =>
    let b := idx.matrix *ᵥ s + e + fun i => boolToZMod (P.prime κ) (σ i)
    let fl := P.honestFlag κ n idx.bucketMap e
    encIndexSeedOutput _ (P.encIndex κ n) (P.pubLen κ n) (P.outLen κ n) (P.prime κ)
      ⟨idx, Fin.snoc b (boolToZMod (P.prime κ) fl), fun j =>
        if fl then boolToZMod (P.prime κ) (truncEval P.prg (P.sampleLen κ n) (P.outLen κ n) σ j)
        else 0⟩

/-- Exact ideal `sPRG` word distribution (with exact `exactSeedLaw` and uniform output bits `r`). -/
@[expose] noncomputable def idealExactDist (κ n : ℕ) : PMF (List Bool) :=
  (P.exactSeedLaw κ n).bind fun ⟨idx, σ, s, e⟩ =>
    let b := idx.matrix *ᵥ s + e + fun i => boolToZMod (P.prime κ) (σ i)
    let fl := P.honestFlag κ n idx.bucketMap e
    (PMF.uniformOfFintype (BitString (P.outLen κ n))).map fun r =>
      encIndexSeedOutput _ (P.encIndex κ n) (P.pubLen κ n) (P.outLen κ n) (P.prime κ)
        ⟨idx, Fin.snoc b (boolToZMod (P.prime κ) fl), fun j => boolToZMod (P.prime κ) (r j)⟩

/-- Hop 1: `realDist κ n` is within `seedTVErr κ n` statistical distance of `realExactDist κ n`. -/
theorem closeTo_realDist_realExactDist (κ n : ℕ) :
    CloseTo (P.toSPRGScheme.realDist κ n) (P.realExactDist κ n) (P.seedTVErr κ n) := by
  have hreal : P.toSPRGScheme.realDist κ n = (P.approxSeedLaw κ n).map fun ⟨idx, σ, s, e⟩ =>
      let b := idx.matrix *ᵥ s + e + fun i => boolToZMod (P.prime κ) (σ i)
      let fl := P.honestFlag κ n idx.bucketMap e
      encIndexSeedOutput _ (P.encIndex κ n) (P.pubLen κ n) (P.outLen κ n) (P.prime κ)
        ⟨idx, Fin.snoc b (boolToZMod (P.prime κ) fl), fun j =>
          if fl then boolToZMod (P.prime κ) (truncEval P.prg (P.sampleLen κ n) (P.outLen κ n) σ j)
          else 0⟩ := by
    simp only [SPRGScheme.realDist, toSPRGScheme, sdSamp, approxSeedLaw,
      ProbComp.eval, OracleComp.evalWith_bind, OracleComp.evalWith_pure,
      PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
    refine congrArg _ (funext fun idx => congrArg _ (funext fun σ =>
      congrArg _ (funext fun s => congrArg _ (funext fun e => congrArg PMF.pure ?_))))
    refine congrArg _ (congrArg (IndexSeedOutput.mk idx _) (funext fun j => ?_))
    exact evalG3_honest_eq P.prg (P.bucketParams κ n) idx.matrix idx.bucketMap _ _ _ j
  rw [hreal]
  exact (P.closeTo_approxSeedLaw_exactSeedLaw κ n).map _

/-- Hop 7: `idealDist κ n` is within `seedTVErr κ n` statistical distance of
`idealExactDist κ n`. -/
theorem closeTo_idealDist_idealExactDist (κ n : ℕ) :
    CloseTo (P.toSPRGScheme.idealDist κ n) (P.idealExactDist κ n) (P.seedTVErr κ n) := by
  have hideal : P.toSPRGScheme.idealDist κ n = (P.approxSeedLaw κ n).bind fun ⟨idx, σ, s, e⟩ =>
      let b := idx.matrix *ᵥ s + e + fun i => boolToZMod (P.prime κ) (σ i)
      let fl := P.honestFlag κ n idx.bucketMap e
      (PMF.uniformOfFintype (BitString (P.outLen κ n))).map fun r =>
        encIndexSeedOutput _ (P.encIndex κ n) (P.pubLen κ n) (P.outLen κ n) (P.prime κ)
          ⟨idx, Fin.snoc b (boolToZMod (P.prime κ) fl), fun j => boolToZMod (P.prime κ) (r j)⟩ := by
    simp only [SPRGScheme.idealDist, toSPRGScheme, sdSamp, approxSeedLaw,
      ProbComp.eval, OracleComp.evalWith_bind, OracleComp.evalWith_pure,
      PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, assembleSeeds, honestFlag]
    rfl
  rw [hideal]
  exact (P.closeTo_approxSeedLaw_exactSeedLaw κ n).bind_left _

/-- `P.seedTVErr κ (n κ)` eventually drops below any positive constant `ε`. -/
theorem eventually_seedTVErr_le {n : ℕ → ℕ} (hn : PolynomiallyBounded n) {ε : ℝ≥0} (hε : 0 < ε) :
    ∀ᶠ κ in atTop, P.seedTVErr κ (n κ) ≤ ε := by
  have hnumPoly : PolynomiallyBounded (fun κ =>
      P.sampleLen κ (n κ) * P.secDim κ (n κ) + P.outLen κ (n κ) + P.secDim κ (n κ) +
        2 * P.sampleLen κ (n κ)) := by
    have h1 := P.sampleLen_polyBound hn
    have h2 := P.secDim_polyBound hn
    have h3 := P.outLen_polyBound hn
    fun_prop
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / (ε : ℝ))
  have hneg := (negligible_geometric (ratio := (2 : ℝ≥0)⁻¹)
    (by norm_num)).eventually_le_inv_polynomial
    (p := fun κ => (K + 1) * (P.sampleLen κ (n κ) * P.secDim κ (n κ) + P.outLen κ (n κ) +
      P.secDim κ (n κ) + 2 * P.sampleLen κ (n κ) + 1))
    (by fun_prop) (fun _ => Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  filter_upwards [hneg] with κ hκ
  rw [← NNReal.coe_le_coe, seedTVErr, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
    NNReal.coe_ofNat]
  simp only [inv_pow, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat] at hκ
  have hεpos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
  have hden : ((K + 1 : ℕ) : ℝ) * (((P.sampleLen κ (n κ) * P.secDim κ (n κ) + P.outLen κ (n κ) +
      P.secDim κ (n κ) + 2 * P.sampleLen κ (n κ) + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ κ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mp (by simpa [one_div] using hκ)
  rw [div_le_iff₀ (by positivity)]
  have h1 : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * (ε : ℝ) := by
    have hK' : 1 / (ε : ℝ) < ((K + 1 : ℕ) : ℝ) := by cast_linarith
    exact ((div_lt_iff₀ hεpos).mp hK').le
  have hnum : ((P.sampleLen κ (n κ) * P.secDim κ (n κ) + P.outLen κ (n κ) + P.secDim κ (n κ) +
      2 * P.sampleLen κ (n κ) : ℕ) : ℝ) ≤
      ((P.sampleLen κ (n κ) * P.secDim κ (n κ) + P.outLen κ (n κ) + P.secDim κ (n κ) +
        2 * P.sampleLen κ (n κ) + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_succ _
  nlinarith

/-! ### 4. Asymptotic JLS21 Claim 4.4 failure bound -/

/-- Exact probability that `honestFlag κ n φ e = false`. -/
@[expose] noncomputable def probFlagFalse (κ n : ℕ) : ℝ≥0 :=
  (((PMF.uniformOfFintype (Fin (P.outLen κ n) → Fin (P.bucketParams κ n).numBuckets)).bind fun φ =>
    (PMF.pi fun _ : Fin (P.sampleLen κ n) => P.lpnNoise κ n).map fun e => P.honestFlag κ n φ e)
      false).toNNReal

private theorem bucket_scale_sq_mul_lpnRate_le_one (κ n : ℕ) :
    let L := max 1 (Nat.nthRoot P.rootExp (P.secDim κ n))
    ((L * L : ℕ) : ℝ) * (lpnRate (P.secDim κ n) P.delta : ℝ) ≤ 1 := by
  have hL1 : 1 ≤ Nat.nthRoot P.rootExp (P.secDim κ n) := by
    refine (Nat.one_le_pow 7 (κ + 2) (by omega)).trans
      ((Nat.le_nthRoot_iff P.rootExp_pos.ne').2 ?_)
    rw [← pow_mul]
    exact P.pow_le_secDim κ n
  set L := max 1 (Nat.nthRoot P.rootExp (P.secDim κ n))
  have hLq : L ^ P.rootExp ≤ P.secDim κ n := by
    rw [show L = Nat.nthRoot P.rootExp (P.secDim κ n) from max_eq_right hL1]
    exact Nat.pow_nthRoot_le (Or.inl P.rootExp_pos.ne')
  have hℓR : (0 : ℝ) < P.secDim κ n :=
    by exact_mod_cast lt_of_lt_of_le (Nat.pow_pos (le_max_left 1 _)) hLq
  have hDenR : (0 : ℝ) < P.δDen := by exact_mod_cast P.hδNum.trans P.hδLt
  have hnat : (L * L) ^ P.δDen ≤ (P.secDim κ n) ^ P.δNum := by
    calc (L * L) ^ P.δDen = L ^ (2 * P.δDen) := by rw [← sq, ← pow_mul]
      _ ≤ L ^ (P.rootExp * P.δNum) := Nat.pow_le_pow_right (le_max_left 1 _) P.hroot_rate
      _ = (L ^ P.rootExp) ^ P.δNum := by rw [pow_mul]
      _ ≤ (P.secDim κ n) ^ P.δNum := Nat.pow_le_pow_left hLq _
  have hle : ((L * L : ℕ) : ℝ) ≤ (P.secDim κ n : ℝ) ^ P.delta :=
    (Real.rpow_le_rpow_iff (by positivity) (by positivity) hDenR).mp (by
      rw [← Real.rpow_mul hℓR.le, delta, div_mul_cancel₀ _ hDenR.ne', Real.rpow_natCast,
        Real.rpow_natCast]
      exact_mod_cast hnat)
  rw [lpnRate, Real.coe_toNNReal _ (by positivity), Real.rpow_neg hℓR.le,
    mul_inv_le_iff₀ (by positivity), one_mul]
  exact hle

/-- Pointwise Claim 4.4 bound `Pr[honestFlag = false] ≤ c / (log₂(κ+2)+1) + 2 * B * exp(-κ)`. -/
theorem probFlagFalse_le_log_add_exp {κ n : ℕ}
    (hlog : 2 * (Nat.log 2 (κ + 2) + 1) ≤ κ) :
    (P.probFlagFalse κ n : ℝ) ≤
      (P.prg.locality : ℝ) / ((Nat.log 2 (κ + 2) + 1 : ℕ) : ℝ) +
        2 * ((P.bucketParams κ n).numBuckets : ℝ) * Real.exp (-(κ : ℝ)) := by
  have hκ : 1 ≤ κ := by omega
  set L := max 1 (Nat.nthRoot P.rootExp (P.secDim κ n))
  have hmain := prob_bucketFlag_false_le (p := P.prime κ) (r := lpnRate (P.secDim κ n) P.delta)
    (lpnRate_le_one _ P.delta_pos.le) (P.bucketParams κ n)
    (fun j => depVars P.prg (P.sampleLen κ n) j.val)
    (fun j => depVars_card_le P.prg (P.sampleLen κ n) j.val)
    (jlsBucketParams_two_mul_badCap_le P.rootExp (P.outLen κ n) (P.secDim κ n) κ hlog)
    (jlsBucketParams_four_mul_outLen_le P.rootExp (P.outLen κ n) (P.secDim κ n) κ hκ)
    (jlsBucketParams_two_mul_rankCap_le P.rootExp (P.outLen κ n) (P.secDim κ n) κ)
  have ht1 : ((P.bucketParams κ n).outLen : ℝ) * (P.prg.locality : ℝ) *
      (lpnRate (P.secDim κ n) P.delta : ℝ) / (((P.bucketParams κ n).badCap : ℝ) + 1) ≤
      (P.prg.locality : ℝ) / ((Nat.log 2 (κ + 2) + 1 : ℕ) : ℝ) := by
    have hdiv : P.outLen κ n * (Nat.log 2 (κ + 2) + 1) ≤ (P.bucketParams κ n).badCap * (L * L) := by
      have hlt := Nat.lt_div_mul_add (a := P.outLen κ n * (Nat.log 2 (κ + 2) + 1)) (b := L * L)
        (Nat.mul_pos (le_max_left 1 _) (le_max_left 1 _))
      dsimp only [bucketParams, jlsBucketParams]
      rw [show max 1 (Nat.nthRoot P.rootExp (P.secDim κ n)) = L from rfl]
      nlinarith
    have hdivR : (P.outLen κ n : ℝ) * ((Nat.log 2 (κ + 2) + 1 : ℕ) : ℝ) ≤
        (((P.bucketParams κ n).badCap : ℝ) + 1) * ((L * L : ℕ) : ℝ) := by
      have hL0 : (0 : ℝ) ≤ (L : ℝ) * (L : ℝ) := by positivity
      cast_nlinarith [hdiv, hL0]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdivR (by positivity : (0 : ℝ) ≤ P.prg.locality))
      (NNReal.coe_nonneg (lpnRate (P.secDim κ n) P.delta))
    have hstep := mul_le_mul_of_nonneg_left (P.bucket_scale_sq_mul_lpnRate_le_one κ n)
      (by positivity : (0 : ℝ) ≤ (P.prg.locality : ℝ) * (((P.bucketParams κ n).badCap : ℝ) + 1))
    dsimp only [bucketParams, jlsBucketParams] at hmul hstep ⊢
    nlinarith
  exact (show (P.bucketParams κ n).rankCap = κ from rfl) ▸ hmain.trans (add_le_add ht1 le_rfl)

/-- **Asymptotic JLS21 Claim 4.4**: for every polynomially bounded schedule `n` and `ε > 0`,
eventually `probFlagFalse P κ (n κ) ≤ ε`. -/
theorem eventually_probFlagFalse_le {n : ℕ → ℕ} (hn : PolynomiallyBounded n) {ε : ℝ≥0}
    (hε : 0 < ε) : ∀ᶠ κ in atTop, P.probFlagFalse κ (n κ) ≤ ε := by
  obtain ⟨cB, dB, hBpoly⟩ := polynomiallyBounded_iff_le.mp (P.numBuckets_polyBound hn)
  have hlog_inf : Tendsto (fun κ : ℕ => ((Nat.log 2 (κ + 2) + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B => ⟨2 ^ (Nat.ceil B + 1), fun κ hκ => by
      have h1 := Nat.le_log_of_pow_le (by omega : 1 < 2) (hκ.trans (by omega : _ ≤ κ + 2))
      exact (Nat.le_ceil B).trans
        (by exact_mod_cast (by omega : Nat.ceil B ≤ Nat.log 2 (κ + 2) + 1))⟩
  have hterm1 : ∀ᶠ κ in atTop,
      (P.prg.locality : ℝ) / ((Nat.log 2 (κ + 2) + 1 : ℕ) : ℝ) ≤ (ε : ℝ) / 2 := by
    filter_upwards [hlog_inf.eventually_ge_atTop (2 * (P.prg.locality : ℝ) / (ε : ℝ) + 1)] with κ hκ
    rw [div_le_iff₀ (by positivity)]
    have hεpos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
    have := mul_le_mul_of_nonneg_left hκ (by positivity : (0 : ℝ) ≤ (ε : ℝ) / 2)
    have hcancel : (ε : ℝ) / 2 * (2 * (P.prg.locality : ℝ) / (ε : ℝ)) = P.prg.locality := by
      field_simp [hεpos.ne']
    nlinarith
  have hterm2 : ∀ᶠ κ in atTop,
      2 * ((P.bucketParams κ (n κ)).numBuckets : ℝ) * Real.exp (-(κ : ℝ)) ≤ (ε : ℝ) / 2 := by
    have htend : Tendsto (fun κ : ℕ => (2 * (cB : ℝ) * Real.exp 1) *
        (((κ + 1 : ℕ) : ℝ) ^ dB * Real.exp (-((κ + 1 : ℕ) : ℝ)))) atTop (nhds 0) := by
      simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero dB).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul
          (2 * (cB : ℝ) * Real.exp 1)
    filter_upwards [(tendsto_order.mp htend).2 ((ε : ℝ) / 2) (by positivity)] with κ hκ
    have hexp : Real.exp (-(κ : ℝ)) = Real.exp 1 * Real.exp (-((κ + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    have hB : ((P.bucketParams κ (n κ)).numBuckets : ℝ) ≤ (cB : ℝ) * ((κ + 1 : ℕ) : ℝ) ^ dB := by
      exact_mod_cast hBpoly κ
    have hexpPos : 0 < Real.exp 1 * Real.exp (-((κ + 1 : ℕ) : ℝ)) := by positivity
    rw [hexp]
    nlinarith
  have h2log : ∀ᶠ κ in atTop, 2 * (Nat.log 2 (κ + 2) + 1) ≤ κ := by
    filter_upwards [eventually_ge_atTop 16] with κ hκ
    have hind : ∀ m : ℕ, 8 ≤ m → 2 * m + 3 < 2 ^ m := fun m hm => by
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ k hk ih =>
        rw [pow_succ]
        omega
    have := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr
      (lt_of_le_of_lt (by omega : κ + 2 ≤ 2 * (κ / 2) + 3) (hind (κ / 2) (by omega)))
    omega
  filter_upwards [h2log, hterm1, hterm2] with κ hlog ht1 ht2
  exact NNReal.coe_le_coe.mp ((P.probFlagFalse_le_log_add_exp hlog).trans (by linarith [ht1, ht2]))

end JLS21SPRGParams

end Cslib.Crypto.Obfuscation.SPRG
