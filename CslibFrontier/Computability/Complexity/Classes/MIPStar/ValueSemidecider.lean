/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.MIPStar.NormalForm
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.RE
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Quantum.POVM.OutcomeVector
import CslibFrontier.Tactic.PolyTime

/-!
# Zero-gap entangled-value semidecider (`ω* > 1/2`) for CL-sampled games

In the `MIP* = RE` compression architecture
([Ji, Natarajan, Vidick, Wright and Yuen, §1.2, §5.3-§5.4, and §12][JNVWY2020],
[arXiv:2001.04383v4](https://arxiv.org/pdf/2001.04383v4)), Lin's value-form compressibility
criterion (as used in `vidick/MIPRE-formalization`) replaces explicit entanglement lower bounds with
a single universal description semideciding `1 / 2 < ω*(G(d, λ))` with zero soundness-completeness
gap on succinct `(d, λ)` inputs.

This module provides `Cslib.Complexity.MIPStar.exists_desc_semidecides_valStar_gt_half` for any
polynomial-time family of `ℓ`-level CL samplers `sampler : ℕ → CLSampler ℓ` at fixed index `n₀` with
binary-computable answer bound `ansBound : ℕ → ℕ`. Unlike the fixed-slack Frobenius test in
`CslibFrontier/Computability/Complexity/Classes/MIPStar/RE.lean`, witnesses certify sub-normalized
Kraus factors `∑_a (C_a / q)ᴴ (C_a / q) ≤ I` via Hermitian `ℓ¹` diagonal dominance
(`Cslib.Quantum.posSemidef_of_diagDom`), giving arbitrarily small slack `ε > 0` as `q → ∞`.

## Main definitions

* `Cslib.Complexity.MIPStar.encSemidecInput`: canonical encoding `encProd Universal.eDesc encNat`.

## Main results

* `Cslib.Complexity.MIPStar.exists_desc_semidecides_valStar_gt_half`: exact zero-gap `IsRE`
  semidecider for `(1 / 2 : ℝ) < (clGameOfDesc sampler n₀ ansBound d lam).quantumValue`.

## References

* [Z. Ji, A. Natarajan, T. Vidick, J. Wright and H. Yuen, *MIP* = RE*
  (arXiv:2001.04383v4)][JNVWY2020], §1.2, §5.3-§5.4, and §12 (`MIP* ⊆ RE` search and the
  `MIP* = RE` compression architecture).
* Value-form compressibility criterion (Lin's value-only variant) and architectural role of a
  zero-gap `ω* > 1/2` semidecider informed by Thomas Vidick,
  `https://github.com/vidick/MIPRE-formalization` (commit
  `5926bdff5db621f44682a101007ef2fe3ae8d970`, Apache-2.0; architectural/math reference only, no
  code copied).
* Direct `CslibFrontier` dependencies authored by Christian Reitwiessner
  (`Foundations/Quantum/POVM/OutcomeVector`, `Halting/RE`, `Complexity/PolyTime/List`), Erik Demaine
  (`Encodings/Decoder/Partial`, `Complexity/PolyTime/List`), Karn Seth
  (`Complexity/PolyTime/Int/Binary`, `Complexity/PolyTime/Lookup`,
  `Complexity/PolyTime/Nat/Binary`), and Renfei Zhou (`Foundations/Data/BitString/Binary`) in
  `https://github.com/cslib-community/cslib-frontier` (Apache-2.0).
-/

public section

namespace Cslib.Complexity.MIPStar

open Cslib.PCP Cslib.PCP.CL Cslib.Quantum Cslib.Probability Cslib.BitString
open Matrix Filter Topology Turing.MultiTapeTM
open scoped Kronecker ComplexOrder

/-- Canonical encoding for base-game value-semidecider inputs `(D_desc, lam)`. -/
abbrev encSemidecInput : Universal.Desc × ℕ ↪ List Bool :=
  encProd Universal.eDesc encNat

/-! ## Witness encoding and `PartialDecoder` -/

private abbrev Gauss := ℤ × ℤ
private abbrev encGauss : Gauss ↪ List Bool := encProd encIntBin encIntBin
private abbrev GaussMat := List (List Gauss)
private abbrev encGaussMat : GaussMat ↪ List Bool := encList (encList encGauss)
private abbrev GaussMeas := List (List GaussMat)
private abbrev encGaussMeas : GaussMeas ↪ List Bool := encList (encList encGaussMat)
private abbrev HalfCertMeta := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)

private abbrev encHalfCertMeta : HalfCertMeta ↪ List Bool :=
  encProd (encProd (encProd encUnary encUnary) (encProd encUnary encUnary))
    (encProd (encProd encUnary encUnary) encNat)

private abbrev HalfCert := HalfCertMeta × (GaussMat × (GaussMeas × GaussMeas))

private abbrev encHalfCert : HalfCert ↪ List Bool :=
  encProd encHalfCertMeta (encProd encGaussMat (encProd encGaussMeas encGaussMeas))

private def partialDecHalfCert : PartialDecoder encHalfCert :=
  let dU := PartialDecoder.ofDecoder Decoder.unary
  let dN := PartialDecoder.ofDecoder Decoder.nat
  let dMeta := PartialDecoder.pair (PartialDecoder.pair (PartialDecoder.pair dU dU)
    (PartialDecoder.pair dU dU)) (PartialDecoder.pair (PartialDecoder.pair dU dU) dN)
  let dI := PartialDecoder.ofDecoder Decoder.intBin
  let dG := PartialDecoder.pair dI dI
  let dMat := PartialDecoder.list (PartialDecoder.list dG)
  let dMeas := PartialDecoder.list (PartialDecoder.list dMat)
  PartialDecoder.pair dMeta (PartialDecoder.pair dMat (PartialDecoder.pair dMeas dMeas))

/-! ## Gaussian-integer arithmetic and Kraus-to-POVM construction -/

private def gToC (z : Gauss) : ℂ := ⟨z.1, z.2⟩
private def gMul (z w : Gauss) : Gauss := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
private def gConj (z : Gauss) : Gauss := (z.1, -z.2)
private def gAbsL1 (z : Gauss) : ℤ := (z.1.natAbs : ℤ) + (z.2.natAbs : ℤ)
private def gSqNorm (z : Gauss) : ℤ := z.1 * z.1 + z.2 * z.2

private theorem gToC_mul (z w : Gauss) : gToC (gMul z w) = gToC z * gToC w := by
  apply Complex.ext <;> simp [gToC, gMul]

private theorem gToC_conj (z : Gauss) : gToC (gConj z) = star (gToC z) := by
  apply Complex.ext <;> simp [gToC, gConj]

private theorem gSqNorm_cast (z : Gauss) : (gSqNorm z : ℝ) = ‖gToC z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, gSqNorm]
  simp [gToC]

private theorem gAbsL1_cast (z : Gauss) : (gAbsL1 z : ℝ) = |(gToC z).re| + |(gToC z).im| := by
  simp [gAbsL1, gToC]

private theorem list_sum_map_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val :=
  (List.sum_map_range_eq_sum_range n f).trans (Fin.sum_univ_eq_sum_range f n).symm

/-! ## Polynomial-time certificate checker -/

private def matAt (M : GaussMat) (i j : ℕ) : Gauss := ((M[i]?).getD [])[j]?.getD (0, 0)

private noncomputable def matToC (d₁ d₂ : ℕ) (M : GaussMat) : Matrix (Fin d₁) (Fin d₂) ℂ :=
  fun i j => gToC (matAt M i j)

private def gramEntry (d nAns q : ℕ) (Mlist : List GaussMat) (i j : ℕ) : Gauss :=
  let sRe := ((List.range nAns).map fun a =>
    ((List.range d).map fun k =>
      (gMul (gConj (matAt (Mlist[a]?.getD []) k i)) (matAt (Mlist[a]?.getD []) k j)).1).sum).sum
  let sIm := ((List.range nAns).map fun a =>
    ((List.range d).map fun k =>
      (gMul (gConj (matAt (Mlist[a]?.getD []) k i)) (matAt (Mlist[a]?.getD []) k j)).2).sum).sum
  ((if i == j then (q : ℤ) * (q : ℤ) else 0) - sRe, -sIm)

private def isDiagDomPOVM (d nAns q : ℕ) (Mlist : List GaussMat) : Bool :=
  (List.range d).all fun i =>
    decide (((List.range d).map fun j =>
      if j == i then 0 else gAbsL1 (gramEntry d nAns q Mlist i j)).sum ≤
        (gramEntry d nAns q Mlist i i).1)

private def ampSq (dA dB : ℕ) (V CA DB : GaussMat) : ℤ :=
  ((List.range dA).map fun k =>
    ((List.range dB).map fun l =>
      let zRe := ((List.range dA).map fun i =>
        ((List.range dB).map fun j =>
          (gMul (gMul (matAt CA k i) (matAt DB l j)) (matAt V i j)).1).sum).sum
      let zIm := ((List.range dA).map fun i =>
        ((List.range dB).map fun j =>
          (gMul (gMul (matAt CA k i) (matAt DB l j)) (matAt V i j)).2).sum).sum
      zRe * zRe + zIm * zIm).sum).sum

private def stateNormSqInt (dA dB : ℕ) (V : GaussMat) : ℤ :=
  ((List.range dA).map fun i =>
    ((List.range dB).map fun j => gSqNorm (matAt V i j)).sum).sum

private def accPairBool (n₀ T T1 bD : ℕ) (dD : Universal.Desc)
    (xy : List Bool × List Bool) (aIdx bIdx : ℕ) : Bool :=
  let oA := sentinelUnframe (lowBits T1 aIdx)
  let oB := sentinelUnframe (lowBits T1 bIdx)
  let ua := oA.getD []
  let ub := oB.getD []
  oA.isSome && oB.isSome && decide (ua.length ≤ T) && decide (ub.length ≤ T) &&
    (Universal.runWord dD (encDeciderInput (n₀, (xy, (ua, ub)))) bD == some [true])

private def rawScoreInt (n₀ T T1 bD nAns dA dB : ℕ) (dD : Universal.Desc)
    (pairs : List (List Bool × List Bool)) (V : GaussMat) (C D : GaussMeas) : ℤ :=
  let qsA := (pairs.map Prod.fst).dedup
  let qsB := (pairs.map Prod.snd).dedup
  (pairs.map fun xy =>
    let xIdx := qsA.idxOf xy.1
    let yIdx := qsB.idxOf xy.2
    ((List.range nAns).map fun aIdx =>
      ((List.range nAns).map fun bIdx =>
        if accPairBool n₀ T T1 bD dD xy aIdx bIdx then
          ampSq dA dB V ((C[xIdx]?.getD [])[aIdx]?.getD []) ((D[yIdx]?.getD [])[bIdx]?.getD [])
        else 0).sum).sum).sum

private def allDiagDomPOVM (d nAns q n : ℕ) (M : GaussMeas) : Bool :=
  (List.range n).all fun idx => isDiagDomPOVM d nAns q (M[idx]?.getD [])

private def seedRunsOf (ℓ n₀ bS nSeeds sU : ℕ) (dS : Universal.Desc) :
    List (Option (List Bool) × Option (List Bool)) :=
  (List.range nSeeds).map fun r =>
    let seed := lowBits sU r
    (Universal.runWord dS (encIndexedCLQuery (n₀, .marginal .alice ℓ seed)) bS,
      Universal.runWord dS (encIndexedCLQuery (n₀, .marginal .bob ℓ seed)) bS)

private def seedPairsOf (ℓ n₀ bS nSeeds sU : ℕ) (dS : Universal.Desc) :
    List (List Bool × List Bool) :=
  (seedRunsOf ℓ n₀ bS nSeeds sU dS).map fun p => (p.1.getD [], p.2.getD [])

private def checkHalfCert {ℓ : ℕ} (sampler : ℕ → CLSampler ℓ) (n₀ : ℕ) (ansBound : ℕ → ℕ)
    (dD : Universal.Desc) (lam : ℕ) (W : HalfCert) : Bool :=
  let dS := (sampler lam).desc
  let dimOpt := Universal.runWord dS (encIndexedCLQuery (n₀, .dimension)) W.1.1.1.1
  let s := ofBits (dimOpt.getD [])
  let sU := min s W.1.1.2.1
  let T := ansBound lam
  let T1 := min (T + 1) W.1.1.2.2
  let seedRuns := seedRunsOf ℓ n₀ W.1.1.1.1 W.1.1.2.1 sU dS
  let pairs := seedPairsOf ℓ n₀ W.1.1.1.1 W.1.1.2.1 sU dS
  let okBasic := decide (0 < W.1.2.1.1) && decide (0 < W.1.2.1.2) && decide (0 < W.1.2.2) &&
    decide (0 < W.1.1.2.1) && decide (0 < W.1.1.2.2) && dimOpt.isSome &&
    (pow2Capped (W.1.1.2.1 + 1) s == W.1.1.2.1) &&
    (pow2Capped (W.1.1.2.2 + 1) (T + 1) == W.1.1.2.2) &&
    seedRuns.all fun p => p.1.isSome && p.2.isSome
  let normSq := stateNormSqInt W.1.2.1.1 W.1.2.1.2 W.2.1
  let raw := rawScoreInt n₀ T T1 W.1.1.1.2 W.1.1.2.2 W.1.2.1.1 W.1.2.1.2 dD pairs
    W.2.1 W.2.2.1 W.2.2.2
  okBasic &&
    allDiagDomPOVM W.1.2.1.1 W.1.1.2.2 W.1.2.2 ((pairs.map Prod.fst).dedup).length W.2.2.1 &&
    allDiagDomPOVM W.1.2.1.2 W.1.1.2.2 W.1.2.2 ((pairs.map Prod.snd).dedup).length W.2.2.2 &&
    decide (0 < normSq) && decide ((W.1.1.2.1 : ℤ) * (W.1.2.2 : ℤ) ^ 4 * normSq < 2 * raw)

@[fun_prop]
private theorem computableInPolyTime_matAt {α : Type} {enc : α ↪ List Bool}
    {M : α → GaussMat} {i j : α → ℕ}
    (hM : ComputableInPolyTime M enc encGaussMat)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => matAt (M a) (i a) (j a)) enc encGauss := by
  polytime [matAt]

@[fun_prop]
private theorem computableInPolyTime_gramEntry {α : Type} {enc : α ↪ List Bool}
    {d nAns q i j : α → ℕ} {Mlist : α → List GaussMat}
    (hd : ComputableInPolyTime d enc encUnary) (hn : ComputableInPolyTime nAns enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hM : ComputableInPolyTime Mlist enc (encList encGaussMat))
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => gramEntry (d a) (nAns a) (q a) (Mlist a) (i a) (j a))
      enc encGauss := by
  unfold gramEntry gMul gConj
  have _ : ComputableInPolyTime (fun a => (q a : ℤ)) enc encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp hq
  polytime

@[fun_prop]
private theorem computableInPolyTime_isDiagDomPOVM {α : Type} {enc : α ↪ List Bool}
    {d nAns q : α → ℕ} {Mlist : α → List GaussMat}
    (hd : ComputableInPolyTime d enc encUnary) (hn : ComputableInPolyTime nAns enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hM : ComputableInPolyTime Mlist enc (encList encGaussMat)) :
    ComputableInPolyTime (fun a => isDiagDomPOVM (d a) (nAns a) (q a) (Mlist a)) enc encBool := by
  unfold isDiagDomPOVM
  refine ComputableInPolyTime.allWith (encP := enc) (encA := encUnary)
    (par := id) (list := fun a => List.range (d a))
    (test := fun p : α × ℕ =>
      decide (((List.range (d p.1)).map fun j =>
        if j == p.2 then 0
        else gAbsL1 (gramEntry (d p.1) (nAns p.1) (q p.1) (Mlist p.1) p.2 j)).sum ≤
          (gramEntry (d p.1) (nAns p.1) (q p.1) (Mlist p.1) p.2 p.2).1))
    ?_ ComputableInPolyTime.id' (by polytime)
  have _ : ComputableInPolyTime gAbsL1 encGauss encIntBin := by
    have _ : ComputableInPolyTime (fun z : ℤ => (z.natAbs : ℤ)) encIntBin encIntBin :=
      ComputableInPolyTime.intBin_natCast.comp ComputableInPolyTime.intBin_natAbs
    polytime [gAbsL1]
  polytime

@[fun_prop]
private theorem computableInPolyTime_allDiagDomPOVM {α : Type} {enc : α ↪ List Bool}
    {d nAns q n : α → ℕ} {M : α → GaussMeas}
    (hd : ComputableInPolyTime d enc encUnary) (hnA : ComputableInPolyTime nAns enc encUnary)
    (hq : ComputableInPolyTime q enc encNat) (hn : ComputableInPolyTime n enc encUnary)
    (hM : ComputableInPolyTime M enc encGaussMeas) :
    ComputableInPolyTime (fun a => allDiagDomPOVM (d a) (nAns a) (q a) (n a) (M a))
      enc encBool := by
  unfold allDiagDomPOVM
  exact ComputableInPolyTime.allWith (encP := enc) (encA := encUnary) (par := id)
    (list := fun a => List.range (n a))
    (test := fun p : α × ℕ => isDiagDomPOVM (d p.1) (nAns p.1) (q p.1) ((M p.1)[p.2]?.getD []))
    (by polytime) ComputableInPolyTime.id' (by polytime)

@[fun_prop]
private theorem computableInPolyTime_ampSq {α : Type} {enc : α ↪ List Bool}
    {dA dB : α → ℕ} {V CA DB : α → GaussMat}
    (hdA : ComputableInPolyTime dA enc encUnary) (hdB : ComputableInPolyTime dB enc encUnary)
    (hV : ComputableInPolyTime V enc encGaussMat)
    (hCA : ComputableInPolyTime CA enc encGaussMat)
    (hDB : ComputableInPolyTime DB enc encGaussMat) :
    ComputableInPolyTime (fun a => ampSq (dA a) (dB a) (V a) (CA a) (DB a)) enc encIntBin := by
  polytime [ampSq, gMul]

@[fun_prop]
private theorem computableInPolyTime_accPairBool {α : Type} {enc : α ↪ List Bool} (n₀ : ℕ)
    {T T1 bD aIdx bIdx : α → ℕ} {dD : α → Universal.Desc} {xy : α → List Bool × List Bool}
    (hT : ComputableInPolyTime T enc encNat) (hT1 : ComputableInPolyTime T1 enc encUnary)
    (hbD : ComputableInPolyTime bD enc encUnary) (hdD : ComputableInPolyTime dD enc Universal.eDesc)
    (hxy : ComputableInPolyTime xy enc (encProd encBits encBits))
    (ha : ComputableInPolyTime aIdx enc encUnary) (hb : ComputableInPolyTime bIdx enc encUnary) :
    ComputableInPolyTime
      (fun a => accPairBool n₀ (T a) (T1 a) (bD a) (dD a) (xy a) (aIdx a) (bIdx a))
      enc encBool := by
  unfold accPairBool
  have _ : ComputableInPolyTime (fun a => lowBits (T1 a) (aIdx a)) enc encBits :=
    ComputableInPolyTime.bitsLow hT1 (ComputableInPolyTime.unary_to_binary.comp ha)
  have _ : ComputableInPolyTime (fun a => lowBits (T1 a) (bIdx a)) enc encBits :=
    ComputableInPolyTime.bitsLow hT1 (ComputableInPolyTime.unary_to_binary.comp hb)
  have _ : ComputableInPolyTime (fun q : List Bool × ℕ => decide (q.1.length ≤ q.2))
      (encProd encBits encNat) encBool := by
    have _ : ComputableInPolyTime (fun q : List Bool × ℕ => q.1.length)
        (encProd encBits encNat) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by polytime)
    polytime
  polytime

@[fun_prop]
private theorem computableInPolyTime_rawScoreInt {α : Type} {enc : α ↪ List Bool} (n₀ : ℕ)
    {T T1 bD nAns dA dB : α → ℕ} {dD : α → Universal.Desc}
    {pairs : α → List (List Bool × List Bool)} {V : α → GaussMat} {C D : α → GaussMeas}
    (hT : ComputableInPolyTime T enc encNat) (hT1 : ComputableInPolyTime T1 enc encUnary)
    (hbD : ComputableInPolyTime bD enc encUnary) (hnA : ComputableInPolyTime nAns enc encUnary)
    (hdA : ComputableInPolyTime dA enc encUnary) (hdB : ComputableInPolyTime dB enc encUnary)
    (hdD : ComputableInPolyTime dD enc Universal.eDesc)
    (hp : ComputableInPolyTime pairs enc (encList (encProd encBits encBits)))
    (hV : ComputableInPolyTime V enc encGaussMat) (hC : ComputableInPolyTime C enc encGaussMeas)
    (hD : ComputableInPolyTime D enc encGaussMeas) :
    ComputableInPolyTime (fun a =>
      rawScoreInt n₀ (T a) (T1 a) (bD a) (nAns a) (dA a) (dB a) (dD a) (pairs a) (V a) (C a) (D a))
      enc encIntBin := by
  polytime [rawScoreInt]

@[fun_prop]
private theorem computableInPolyTime_seedRunsOf {α : Type} {enc : α ↪ List Bool} (ℓ n₀ : ℕ)
    {bS nSeeds sU : α → ℕ} {dS : α → Universal.Desc}
    (hbS : ComputableInPolyTime bS enc encUnary) (hnS : ComputableInPolyTime nSeeds enc encUnary)
    (hsU : ComputableInPolyTime sU enc encUnary)
    (hdS : ComputableInPolyTime dS enc Universal.eDesc) :
    ComputableInPolyTime (fun a => seedRunsOf ℓ n₀ (bS a) (nSeeds a) (sU a) (dS a))
      enc (encList (encProd (encSilentOption encBits) (encSilentOption encBits))) := by
  have _ : ComputableInPolyTime (fun p : α × ℕ => lowBits (sU p.1) p.2)
      (encProd enc encUnary) encBits :=
    ComputableInPolyTime.bitsLow (hsU.comp (by polytime))
      (ComputableInPolyTime.unary_to_binary.comp (by polytime))
  polytime [seedRunsOf]

@[fun_prop]
private theorem computableInPolyTime_seedPairsOf {α : Type} {enc : α ↪ List Bool} (ℓ n₀ : ℕ)
    {bS nSeeds sU : α → ℕ} {dS : α → Universal.Desc}
    (hbS : ComputableInPolyTime bS enc encUnary) (hnS : ComputableInPolyTime nSeeds enc encUnary)
    (hsU : ComputableInPolyTime sU enc encUnary)
    (hdS : ComputableInPolyTime dS enc Universal.eDesc) :
    ComputableInPolyTime (fun a => seedPairsOf ℓ n₀ (bS a) (nSeeds a) (sU a) (dS a))
      enc (encList (encProd encBits encBits)) := by
  polytime [seedPairsOf]

private theorem computableInPolyTime_checkHalfCert {ℓ : ℕ} (sampler : ℕ → CLSampler ℓ)
    (hS : ComputableInPolyTime (fun lam : ℕ => (sampler lam).desc) encNat Universal.eDesc)
    (n₀ : ℕ) (ansBound : ℕ → ℕ) (hB : ComputableInPolyTime ansBound encNat encNat) :
    ComputableInPolyTime (fun p : (Universal.Desc × ℕ) × HalfCert =>
        checkHalfCert sampler n₀ ansBound p.1.1 p.1.2 p.2)
      (encProd encSemidecInput encHalfCert) encBool := by
  let encIn := encProd encSemidecInput encHalfCert
  have _ : ComputableInPolyTime (fun p : (Universal.Desc × ℕ) × HalfCert =>
      (sampler p.1.2).desc) encIn Universal.eDesc := hS.comp (by polytime)
  have _ : ComputableInPolyTime (fun p : (Universal.Desc × ℕ) × HalfCert =>
      ansBound p.1.2) encIn encNat := hB.comp (by polytime)
  have hs : ComputableInPolyTime (fun p : (Universal.Desc × ℕ) × HalfCert =>
      ofBits ((Universal.runWord (sampler p.1.2).desc
        (encIndexedCLQuery (n₀, .dimension)) p.2.1.1.1.1).getD [])) encIn encNat := by polytime
  have _ : ComputableInPolyTime (fun p : (Universal.Desc × ℕ) × HalfCert =>
      min (ofBits ((Universal.runWord (sampler p.1.2).desc
        (encIndexedCLQuery (n₀, .dimension)) p.2.1.1.1.1).getD []))
        p.2.1.1.2.1) encIn encUnary :=
    (ComputableInPolyTime.binary_min_unary' (by polytime) hs).of_enc_eq fun _ =>
      congrArg encUnary (Nat.min_comm _ _)
  have _ : ComputableInPolyTime (fun p : (Universal.Desc × ℕ) × HalfCert =>
      min (ansBound p.1.2 + 1) p.2.1.1.2.2) encIn encUnary :=
    (ComputableInPolyTime.binary_min_unary' (by polytime) (by polytime)).of_enc_eq fun _ =>
      congrArg encUnary (Nat.min_comm _ _)
  have _ := computableInPolyTime_pow2Capped (cap := fun p : (Universal.Desc × ℕ) × HalfCert =>
    p.2.1.1.2.1 + 1) (k := fun p => ofBits ((Universal.runWord (sampler p.1.2).desc
      (encIndexedCLQuery (n₀, .dimension)) p.2.1.1.1.1).getD [])) (by polytime) hs
  have _ := computableInPolyTime_pow2Capped (cap := fun p : (Universal.Desc × ℕ) × HalfCert =>
    p.2.1.1.2.2 + 1) (k := fun p => ansBound p.1.2 + 1) (by polytime) (by polytime)
  have _ : ComputableInPolyTime (fun p : (Universal.Desc × ℕ) × HalfCert =>
      stateNormSqInt p.2.1.2.1.1 p.2.1.2.1.2 p.2.2.1) encIn encIntBin := by
    unfold stateNormSqInt gSqNorm
    polytime
  have _ : ComputableInPolyTime (fun p : (Universal.Desc × ℕ) × HalfCert =>
      (p.2.1.1.2.1 : ℤ)) encIn encIntBin :=
    ComputableInPolyTime.intBin_natCast_unary.comp (by polytime)
  have _ : ComputableInPolyTime (fun p : (Universal.Desc × ℕ) × HalfCert =>
      (p.2.1.2.2 : ℤ)) encIn encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp (by polytime)
  have _ := ComputableInPolyTime.allWith (encP := encIn)
    (encA := encProd (encSilentOption encBits) (encSilentOption encBits))
    (par := id) (list := fun p : (Universal.Desc × ℕ) × HalfCert =>
      seedRunsOf ℓ n₀ p.2.1.1.1.1 p.2.1.1.2.1
        (min (ofBits ((Universal.runWord (sampler p.1.2).desc
          (encIndexedCLQuery (n₀, .dimension)) p.2.1.1.1.1).getD [])) p.2.1.1.2.1)
        (sampler p.1.2).desc)
    (test := fun q => q.2.1.isSome && q.2.2.isSome) (by polytime) ComputableInPolyTime.id'
    (by polytime)
  unfold checkHalfCert
  polytime

/-! ## Soundness of `checkHalfCert` -/

private theorem gramEntry_cast {d nAns q : ℕ} (Mlist : List GaussMat) (i j : Fin d) :
    gToC (gramEntry d nAns q Mlist i j) =
      ((q : ℂ) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℂ) -
        ∑ a : Fin nAns,
          (matToC d d (Mlist[a.val]?.getD []))ᴴ * matToC d d (Mlist[a.val]?.getD [])) i j := by
  have h1 (a : Fin nAns) :
      ((matToC d d (Mlist[a.val]?.getD []))ᴴ * matToC d d (Mlist[a.val]?.getD [])) i j =
        ∑ k : Fin d, gToC (gMul (gConj (matAt (Mlist[a.val]?.getD []) k i))
          (matAt (Mlist[a.val]?.getD []) k j)) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, matToC, gToC_mul, gToC_conj]
  apply Complex.ext
  · simp only [gramEntry, gToC, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.sum_apply, h1, list_sum_map_range, Int.cast_sub, Int.cast_sum, Complex.sub_re,
      Complex.re_sum, smul_eq_mul, sq]
    split_ifs with hij <;> simp_all [Fin.val_ne_of_ne]
  · simp only [gramEntry, gToC, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.sum_apply, h1, list_sum_map_range, Int.cast_neg, Int.cast_sum, Complex.sub_im,
      Complex.im_sum, smul_eq_mul, sq]
    split_ifs <;> simp

private theorem sum_erase_eq_sum_ite {d : ℕ} (i : Fin d) (f : Fin d → ℝ) :
    ∑ j ∈ Finset.univ.erase i, f j = ∑ j : Fin d, if j = i then 0 else f j := by
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, ← Finset.filter_ne']

private theorem povmRem_posSemidef_of_isDiagDom {d nAns q : ℕ} (hq : 0 < q)
    (Mlist : List GaussMat) (hdom : isDiagDomPOVM d nAns q Mlist = true) :
    (1 - ∑ a : Fin nAns,
      (((q : ℂ)⁻¹ • matToC d d (Mlist[a.val]?.getD []))ᴴ *
        ((q : ℂ)⁻¹ • matToC d d (Mlist[a.val]?.getD [])))).PosSemidef := by
  let H : Matrix (Fin d) (Fin d) ℂ :=
    (q : ℂ) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℂ) -
      ∑ a : Fin nAns, (matToC d d (Mlist[a.val]?.getD []))ᴴ * matToC d d (Mlist[a.val]?.getD [])
  have hHerm : H.IsHermitian := by
    refine Matrix.IsHermitian.sub ?_ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
      simp
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun a _ =>
        (Matrix.posSemidef_conjTranspose_mul_self _).isHermitian.eq
  have hHpsd : H.PosSemidef := by
    refine posSemidef_of_diagDom hHerm fun i => ?_
    simp only [isDiagDomPOVM, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hdom
    have hreal : (((List.range d).map fun j =>
        if j == i.val then 0 else gAbsL1 (gramEntry d nAns q Mlist i.val j)).sum : ℝ) ≤
        ((gramEntry d nAns q Mlist i.val i.val).1 : ℝ) := by exact_mod_cast hdom i.val i.isLt
    have hdiag : ((gramEntry d nAns q Mlist i.val i.val).1 : ℝ) = (H i i).re := by
      have := congrArg Complex.re (gramEntry_cast (d := d) (nAns := nAns) (q := q) Mlist i i)
      simpa [H, gToC] using this
    rw [← hdiag, sum_erase_eq_sum_ite]
    refine le_trans ?_ hreal
    rw [list_sum_map_range, Int.cast_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hji : j = i
    · subst hji
      simp
    · have hne : (j.val == i.val) = false := beq_false_of_ne (Fin.val_ne_of_ne hji)
      simp only [hji, ↓reduceIte, hne, Bool.false_eq_true, gAbsL1_cast,
        gramEntry_cast (d := d) (nAns := nAns) (q := q) Mlist i j]
      exact le_rfl
  have hscale : (1 - ∑ a : Fin nAns,
      (((q : ℂ)⁻¹ • matToC d d (Mlist[a.val]?.getD []))ᴴ *
        ((q : ℂ)⁻¹ • matToC d d (Mlist[a.val]?.getD [])))) =
      (((q : ℝ) ^ 2)⁻¹ : ℝ) • H := by
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    ext i j
    simp only [H, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.real_smul, smul_eq_mul, star_mul', star_inv₀,
      Complex.star_def, Complex.conj_natCast, Finset.mul_sum, mul_sub]
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hq0), one_mul]
    congr 1
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hscale]
  exact hHpsd.smul (inv_nonneg.mpr (sq_nonneg _))

private theorem ampSq_cast_eq_norm_sq {dA dB : ℕ} (V CA DB : GaussMat) :
    (ampSq dA dB V CA DB : ℝ) =
      (star (fun p : Fin dA × Fin dB => gToC (matAt V p.1 p.2)) ⬝ᵥ
        ((((matToC dA dA CA)ᴴ * matToC dA dA CA) ⊗ₖ
          ((matToC dB dB DB)ᴴ * matToC dB dB DB)) *ᵥ
          fun p : Fin dA × Fin dB => gToC (matAt V p.1 p.2))).re := by
  let v : Fin dA × Fin dB → ℂ := fun p => gToC (matAt V p.1 p.2)
  let M := matToC dA dA CA ⊗ₖ matToC dB dB DB
  let w : Fin dA × Fin dB → ℂ := M *ᵥ v
  have hw (k : Fin dA) (l : Fin dB) :
      w (k, l) = ∑ i : Fin dA, ∑ j : Fin dB,
        gToC (gMul (gMul (matAt CA k i) (matAt DB l j)) (matAt V i j)) := by
    simp only [w, M, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, v, matToC,
      gToC_mul]
  have hnorm : ∑ k : Fin dA, ∑ l : Fin dB, ‖w (k, l)‖ ^ 2 =
      (star v ⬝ᵥ ((Mᴴ * M) *ᵥ v)).re := by
    have hdot : star w ⬝ᵥ w = star v ⬝ᵥ ((Mᴴ * M) *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (star v) Mᴴ (M *ᵥ v)]
      congr 1
      exact Matrix.star_mulVec M v
    rw [← hdot]
    simp only [dotProduct, Fintype.sum_prod_type, Complex.re_sum, Pi.star_apply, Complex.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hk : ((matToC dA dA CA)ᴴ * matToC dA dA CA) ⊗ₖ ((matToC dB dB DB)ᴴ * matToC dB dB DB) =
      Mᴴ * M := by
    simp only [M, Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul]
  rw [hk, ← hnorm]
  simp only [ampSq, list_sum_map_range, Int.cast_sum, Int.cast_add, Int.cast_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [hw k l, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.re_sum, Complex.im_sum, gToC]

private theorem stateNormSq_cast_eq_norm_sq {dA dB : ℕ} (V : GaussMat) :
    (stateNormSqInt dA dB V : ℝ) =
      ‖WithLp.toLp 2 (fun p : Fin dA × Fin dB => gToC (matAt V p.1 p.2))‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [stateNormSqInt, list_sum_map_range, Int.cast_sum, gSqNorm_cast]

private theorem povmOfKraus_prob_ge {dA dB nAns q : ℕ} (hnA : 0 < nAns) (hq : 0 < q)
    (CA : Fin nAns → GaussMat) (DB : Fin nAns → GaussMat)
    (hremA : (1 - ∑ a : Fin nAns,
      (((q : ℂ)⁻¹ • matToC dA dA (CA a))ᴴ * ((q : ℂ)⁻¹ • matToC dA dA (CA a)))).PosSemidef)
    (hremB : (1 - ∑ b : Fin nAns,
      (((q : ℂ)⁻¹ • matToC dB dB (DB b))ᴴ * ((q : ℂ)⁻¹ • matToC dB dB (DB b)))).PosSemidef)
    (V : GaussMat) (hnorm : 0 < ‖WithLp.toLp 2 (fun p : Fin dA × Fin dB => gToC (matAt V p.1 p.2))‖)
    (a b : Fin nAns) :
    (ampSq dA dB V (CA a) (DB b) : ℝ) ≤
      ((q : ℝ) ^ 4 * ‖WithLp.toLp 2 (fun p : Fin dA × Fin dB => gToC (matAt V p.1 p.2))‖ ^ 2) *
        (((POVM.ofKraus hnA (fun a' => (q : ℂ)⁻¹ • matToC dA dA (CA a')) hremA).kronecker
          (POVM.ofKraus hnA (fun b' => (q : ℂ)⁻¹ • matToC dB dB (DB b')) hremB)).prob
          (((‖WithLp.toLp 2 (fun p : Fin dA × Fin dB => gToC (matAt V p.1 p.2))‖⁻¹ : ℝ) : ℂ) •
            WithLp.toLp 2 (fun p : Fin dA × Fin dB => gToC (matAt V p.1 p.2))) (a, b)) := by
  let vVec : EuclideanSpace ℂ (Fin dA × Fin dB) := WithLp.toLp 2 (fun p => gToC (matAt V p.1 p.2))
  let ψ : EuclideanSpace ℂ (Fin dA × Fin dB) := ((‖vVec‖⁻¹ : ℝ) : ℂ) • vVec
  let A := (q : ℂ)⁻¹ • matToC dA dA (CA a)
  let B := (q : ℂ)⁻¹ • matToC dB dB (DB b)
  let MA := POVM.ofKraus hnA (fun a' => (q : ℂ)⁻¹ • matToC dA dA (CA a')) hremA
  let MB := POVM.ofKraus hnA (fun b' => (q : ℂ)⁻¹ • matToC dB dB (DB b')) hremB
  have hdiff : (MA.effect a ⊗ₖ MB.effect b - (Aᴴ * A) ⊗ₖ (Bᴴ * B)).PosSemidef := by
    have hdecomp : MA.effect a ⊗ₖ MB.effect b - (Aᴴ * A) ⊗ₖ (Bᴴ * B) =
        (MA.effect a - Aᴴ * A) ⊗ₖ MB.effect b + (Aᴴ * A) ⊗ₖ (MB.effect b - Bᴴ * B) := by
      rw [Matrix.sub_kronecker, Matrix.kronecker_sub]
      abel
    rw [hdecomp]
    exact ((POVM.ofKraus_effect_ge hnA _ hremA a).kronecker (MB.posSemidef b)).add
      ((Matrix.posSemidef_conjTranspose_mul_self A).kronecker
        (POVM.ofKraus_effect_ge hnA _ hremB b))
  have hnn :
      0 ≤ (star ψ.ofLp ⬝ᵥ ((MA.effect a ⊗ₖ MB.effect b - (Aᴴ * A) ⊗ₖ (Bᴴ * B)) *ᵥ ψ.ofLp)).re :=
    (Complex.nonneg_iff.mp (hdiff.dotProduct_mulVec_nonneg ψ.ofLp)).1
  have hsub : (star ψ.ofLp ⬝ᵥ (((Aᴴ * A) ⊗ₖ (Bᴴ * B)) *ᵥ ψ.ofLp)).re ≤
      ((MA.kronecker MB).prob ψ (a, b)) := by
    simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hnn
    exact sub_nonneg.mp hnn
  have hsc : (ampSq dA dB V (CA a) (DB b) : ℝ) =
      ((q : ℝ) ^ 4 * ‖vVec‖ ^ 2) * (star ψ.ofLp ⬝ᵥ (((Aᴴ * A) ⊗ₖ (Bᴴ * B)) *ᵥ ψ.ofLp)).re := by
    rw [ampSq_cast_eq_norm_sq]
    have hq_inv : (q : ℂ)⁻¹ = (((q : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast
      rfl
    have hfactor : (star ψ.ofLp ⬝ᵥ (((Aᴴ * A) ⊗ₖ (Bᴴ * B)) *ᵥ ψ.ofLp)).re =
        (((q : ℝ) ^ 4 * ‖vVec‖ ^ 2)⁻¹) *
          (star vVec.ofLp ⬝ᵥ ((((matToC dA dA (CA a))ᴴ * matToC dA dA (CA a)) ⊗ₖ
            ((matToC dB dB (DB b))ᴴ * matToC dB dB (DB b))) *ᵥ vVec.ofLp)).re := by
      simp only [ψ, A, B, WithLp.ofLp_smul, Matrix.conjTranspose_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.mulVec_smul,
        Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, star_smul, hq_inv, Complex.star_def,
        Complex.conj_ofReal, smul_eq_mul, Complex.re_ofReal_mul]
      ring
    have hden : (q : ℝ) ^ 4 * ‖vVec‖ ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 4 (Nat.cast_ne_zero.mpr hq.ne')) (pow_ne_zero 2 hnorm.ne')
    rw [hfactor, ← mul_assoc, mul_inv_cancel₀ hden, one_mul]
  rw [hsc]
  exact mul_le_mul_of_nonneg_left hsub (mul_nonneg (pow_nonneg (Nat.cast_nonneg q) 4) (sq_nonneg _))

private noncomputable def krausPOVM {d nAns q : ℕ} (hnA : 0 < nAns) (hq : 0 < q)
    (M : GaussMeas) (qs : List (List Bool)) (hok : allDiagDomPOVM d nAns q qs.length M = true)
    (x : List Bool) : POVM (Fin nAns) (Fin d) :=
  if hx : x ∈ qs then
    let idx := qs.idxOf x
    POVM.ofKraus hnA (fun a => (q : ℂ)⁻¹ • matToC d d ((M[idx]?.getD [])[a.val]?.getD []))
      (povmRem_posSemidef_of_isDiagDom hq _ (by
        simp only [allDiagDomPOVM, List.all_eq_true, List.mem_range] at hok
        exact hok idx (List.idxOf_lt_length_of_mem hx)))
  else POVM.const ⟨0, hnA⟩

private theorem seedPairsOf_eq_ofFn {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (S : CLSampler ℓ) (n₀ bS : ℕ)
    (hruns : ∀ p ∈ seedRunsOf ℓ n₀ bS (2 ^ S.dim n₀) (S.dim n₀) S.desc,
      p.1.isSome = true ∧ p.2.isSome = true) :
    seedPairsOf ℓ n₀ bS (2 ^ S.dim n₀) (S.dim n₀) S.desc = List.ofFn (clPairFn S n₀) := by
  refine List.ext_getElem (by simp [seedPairsOf, seedRunsOf]) fun i hi _ => ?_
  simp only [seedPairsOf, seedRunsOf, List.length_map, List.length_range] at hi
  have hr := hruns _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  dsimp only at hr
  obtain ⟨wA, hwA⟩ := Option.isSome_iff_exists.mp hr.1
  obtain ⟨wB, hwB⟩ := Option.isSome_iff_exists.mp hr.2
  obtain ⟨tA, htA⟩ :=
    S.runs_marginal n₀ .alice ℓ (lowBits (S.dim n₀) i) hℓ le_rfl (length_lowBits _ _)
  obtain ⟨tB, htB⟩ :=
    S.runs_marginal n₀ .bob ℓ (lowBits (S.dim n₀) i) hℓ le_rfl (length_lowBits _ _)
  have heqA : wA = vecToBits (((S.funOf n₀ .alice).truncate ℓ).eval
      (bitsToVec (S.dim n₀) (lowBits (S.dim n₀) i))) :=
    Option.some.inj ((Universal.runWord_mono (Nat.le_max_left bS tA) hwA).symm.trans
      (Universal.runWord_mono (Nat.le_max_right bS tA) htA))
  have heqB : wB = vecToBits (((S.funOf n₀ .bob).truncate ℓ).eval
      (bitsToVec (S.dim n₀) (lowBits (S.dim n₀) i))) :=
    Option.some.inj ((Universal.runWord_mono (Nat.le_max_left bS tB) hwB).symm.trans
      (Universal.runWord_mono (Nat.le_max_right bS tB) htB))
  simp only [seedPairsOf, seedRunsOf, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    hwA, hwB, Option.getD_some, heqA, heqB, clPairFn, CLFun.truncate_self]

private theorem accPairBool_implies_clFinGame {ℓ : ℕ} (sampler : ℕ → CLSampler ℓ) (n₀ bD : ℕ)
    (ansBound : ℕ → ℕ) (dD : Universal.Desc) (lam : ℕ) (xy : List Bool × List Bool)
    (a b : Fin (2 ^ (ansBound lam + 1)))
    (h : accPairBool n₀ (ansBound lam) (ansBound lam + 1) bD dD xy a.val b.val = true) :
    (clFinGame sampler n₀ ansBound dD lam).accepts xy.1 xy.2 a b := by
  simp only [accPairBool, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hoA, hoB⟩, hlenA⟩, hlenB⟩, hrun⟩ := h
  obtain ⟨ua, hua⟩ := Option.isSome_iff_exists.mp hoA
  obtain ⟨ub, hub⟩ := Option.isSome_iff_exists.mp hoB
  simp only [hua, hub, Option.getD_some] at hlenA hlenB hrun
  simp only [clFinGame, sentinelFramedGame, TwoProverGame.embedAnswers, sentinelUnframeBounded,
    ← lowBits_eq_ofFn_equivFin_symm, hua, hub, hlenA, hlenB, ↓reduceDIte, clGameOfDesc]
  exact ⟨bD, hrun⟩

private noncomputable def certStrategy {dA dB nAns q : ℕ} (hnA : 0 < nAns) (hq : 0 < q)
    (V : GaussMat) (C D : GaussMeas) (qsA qsB : List (List Bool))
    (hvPos : 0 < ‖WithLp.toLp 2 (fun p : Fin dA × Fin dB => gToC (matAt V p.1 p.2))‖)
    (hokA : allDiagDomPOVM dA nAns q qsA.length C = true)
    (hokB : allDiagDomPOVM dB nAns q qsB.length D = true) :
    QuantumStrategy (List Bool) (List Bool) (Fin nAns) (Fin nAns) (Fin dA) (Fin dB) where
  state := ((‖WithLp.toLp 2 (fun p : Fin dA × Fin dB => gToC (matAt V p.1 p.2))‖⁻¹ : ℝ) : ℂ) •
    WithLp.toLp 2 (fun p : Fin dA × Fin dB => gToC (matAt V p.1 p.2))
  norm_state := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvPos),
      inv_mul_cancel₀ hvPos.ne']
  alice := krausPOVM hnA hq C qsA hokA
  bob := krausPOVM hnA hq D qsB hokB

open scoped Classical in
private theorem rawScoreInt_le_strat_sum {ℓ dA dB q : ℕ} (sampler : ℕ → CLSampler ℓ) (n₀ bD : ℕ)
    (ansBound : ℕ → ℕ) (dD : Universal.Desc) (lam : ℕ) (hq : 0 < q) (V : GaussMat)
    (C D : GaussMeas)
    (hvPos : 0 < ‖WithLp.toLp 2 (fun p : Fin dA × Fin dB => gToC (matAt V p.1 p.2))‖)
    (hokA : allDiagDomPOVM dA (2 ^ (ansBound lam + 1)) q
      (((List.ofFn (clPairFn (sampler lam) n₀)).map Prod.fst).dedup).length C = true)
    (hokB : allDiagDomPOVM dB (2 ^ (ansBound lam + 1)) q
      (((List.ofFn (clPairFn (sampler lam) n₀)).map Prod.snd).dedup).length D = true) :
    let S := sampler lam
    let T := ansBound lam
    let pairs := List.ofFn (clPairFn S n₀)
    let strat := certStrategy (Nat.two_pow_pos (T + 1)) hq V C D
      ((pairs.map Prod.fst).dedup) ((pairs.map Prod.snd).dedup) hvPos hokA hokB
    (rawScoreInt n₀ T (T + 1) bD (2 ^ (T + 1)) dA dB dD pairs V C D : ℝ) ≤
      ((q : ℝ) ^ 4 * ‖WithLp.toLp 2 (fun p : Fin dA × Fin dB => gToC (matAt V p.1 p.2))‖ ^ 2) *
        ∑ r : Fin (2 ^ S.dim n₀), ∑ a : Fin (2 ^ (T + 1)), ∑ b : Fin (2 ^ (T + 1)),
          if (clFinGame sampler n₀ ansBound dD lam).accepts
              (clPairFn S n₀ r).1 (clPairFn S n₀ r).2 a b then
            strat.prob (clPairFn S n₀ r).1 (clPairFn S n₀ r).2 a b
          else 0 := by
  intro S T pairs strat
  dsimp only [rawScoreInt]
  rw [List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, list_sum_map_range, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  have hmem : clPairFn S n₀ r ∈ pairs := List.mem_ofFn.mpr ⟨r, rfl⟩
  have hprA : (clPairFn S n₀ r).1 ∈ (pairs.map Prod.fst).dedup :=
    List.mem_dedup.mpr (List.mem_map.mpr ⟨_, hmem, rfl⟩)
  have hprB : (clPairFn S n₀ r).2 ∈ (pairs.map Prod.snd).dedup :=
    List.mem_dedup.mpr (List.mem_map.mpr ⟨_, hmem, rfl⟩)
  by_cases hacc : accPairBool n₀ T (T + 1) bD dD (clPairFn S n₀ r) a.val b.val = true
  · have hG := accPairBool_implies_clFinGame sampler n₀ bD ansBound dD lam _ a b hacc
    simp only [hacc, hG, ↓reduceIte]
    simpa only [QuantumStrategy.prob, strat, certStrategy, krausPOVM, hprA, hprB, ↓reduceDIte] using
      povmOfKraus_prob_ge (Nat.two_pow_pos (T + 1)) hq
        (fun a' =>
          (C[((pairs.map Prod.fst).dedup).idxOf (clPairFn S n₀ r).1]?.getD [])[a'.val]?.getD [])
        (fun b' =>
          (D[((pairs.map Prod.snd).dedup).idxOf (clPairFn S n₀ r).2]?.getD [])[b'.val]?.getD [])
        _ _ V hvPos a b
  · simp only [Bool.eq_false_iff.mpr hacc, Bool.false_eq_true, ↓reduceIte, Int.cast_zero]
    split_ifs
    · exact mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg q) 4) (sq_nonneg _))
        (strat.prob_nonneg _ _ _ _)
    · simp

private theorem soundness_checkHalfCert {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (sampler : ℕ → CLSampler ℓ)
    (n₀ : ℕ) (ansBound : ℕ → ℕ) {dD : Universal.Desc} {lam : ℕ} {W : HalfCert}
    (hW : checkHalfCert sampler n₀ ansBound dD lam W = true) :
    (1 / 2 : ℝ) < (clGameOfDesc sampler n₀ ansBound dD lam).quantumValue := by
  classical
  rcases W with ⟨⟨⟨⟨bS, bD⟩, ⟨nSeeds, nAns⟩⟩, ⟨⟨dA, dB⟩, q⟩⟩, ⟨V, ⟨C, D⟩⟩⟩
  simp only [checkHalfCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at hW
  set S := sampler lam
  set T := ansBound lam
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdA, hdB⟩, hq⟩, hnS⟩, hnA⟩, hdimSome⟩, hpowS⟩, hpowA⟩, hruns⟩, hokA⟩, hokB⟩,
    hnormPos⟩, hscore⟩ := hW
  have hs_eq : ofBits ((Universal.runWord S.desc (encIndexedCLQuery (n₀, .dimension)) bS).getD []) =
      S.dim n₀ := by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hdimSome
    obtain ⟨t', ht'⟩ := S.runs_dimension n₀
    have heq := Option.some.inj ((Universal.runWord_mono (Nat.le_max_left bS t') hw).symm.trans
      (Universal.runWord_mono (Nat.le_max_right bS t') ht'))
    simp only [hw, Option.getD_some, heq, ofBits_encNat]
  have h2s : 2 ^ S.dim n₀ = nSeeds := by
    rw [hs_eq, pow2Capped_eq (Nat.succ_pos _)] at hpowS
    omega
  have h2T : 2 ^ (T + 1) = nAns := by
    rw [pow2Capped_eq (Nat.succ_pos _)] at hpowA
    omega
  have hsU : min (S.dim n₀) nSeeds = S.dim n₀ := Nat.min_eq_left (h2s ▸ Nat.lt_two_pow_self.le)
  have hT1 : min (T + 1) nAns = T + 1 := Nat.min_eq_left (h2T ▸ Nat.lt_two_pow_self.le)
  have hpairs : seedPairsOf ℓ n₀ bS nSeeds (S.dim n₀) S.desc = List.ofFn (clPairFn S n₀) := by
    subst h2s
    exact seedPairsOf_eq_ofFn hℓ S n₀ bS (by simpa only [hs_eq, hsU] using hruns)
  let pairs := List.ofFn (clPairFn S n₀)
  let vVec : EuclideanSpace ℂ (Fin dA × Fin dB) := WithLp.toLp 2 (fun p => gToC (matAt V p.1 p.2))
  have hvPos : 0 < ‖vVec‖ := by
    have hsq : 0 < ‖vVec‖ ^ 2 := stateNormSq_cast_eq_norm_sq V ▸ by exact_mod_cast hnormPos
    nlinarith [norm_nonneg vVec]
  have hokA' : allDiagDomPOVM dA (2 ^ (T + 1)) q ((pairs.map Prod.fst).dedup).length C = true := by
    simpa only [hs_eq, hsU, hpairs, ← h2T] using hokA
  have hokB' : allDiagDomPOVM dB (2 ^ (T + 1)) q ((pairs.map Prod.snd).dedup).length D = true := by
    simpa only [hs_eq, hsU, hpairs, ← h2T] using hokB
  have hraw := rawScoreInt_le_strat_sum sampler n₀ bD ansBound dD lam hq V C D hvPos hokA' hokB'
  let strat := certStrategy (Nat.two_pow_pos (T + 1)) hq V C D
    ((pairs.map Prod.fst).dedup) ((pairs.map Prod.snd).dedup) hvPos hokA' hokB'
  let Gfin := clFinGame sampler n₀ ansBound dD lam
  have hscoreR : ((2 ^ S.dim n₀ : ℕ) : ℝ) * (q : ℝ) ^ 4 * ‖vVec‖ ^ 2 <
      2 * (rawScoreInt n₀ T (T + 1) bD (2 ^ (T + 1)) dA dB dD pairs V C D : ℝ) := by
    have hcast : ((nSeeds : ℝ) * (q : ℝ) ^ 4 * (stateNormSqInt dA dB V : ℝ)) <
        2 * (rawScoreInt n₀ T (min (T + 1) nAns) bD nAns dA dB dD
          (seedPairsOf ℓ n₀ bS nSeeds (min (ofBits ((Universal.runWord S.desc
            (encIndexedCLQuery (n₀, .dimension)) bS).getD [])) nSeeds) S.desc) V C D : ℝ) := by
      exact_mod_cast hscore
    rw [stateNormSq_cast_eq_norm_sq, hs_eq, hsU, hT1, hpairs, ← h2s, ← h2T] at hcast
    exact hcast
  have hwin : (1 / 2 : ℝ) < Gfin.quantumWinProb strat := by
    have _ : NeZero (2 ^ S.dim n₀) := ⟨(Nat.two_pow_pos _).ne'⟩
    rw [Gfin.quantumWinProb_of_map_uniformFin (clPairFn S n₀)
      (clFinGame_questions sampler n₀ ansBound dD lam) strat,
      lt_div_iff₀ (Nat.cast_pos.mpr (Nat.two_pow_pos _))]
    have hq4v : 0 < (q : ℝ) ^ 4 * ‖vVec‖ ^ 2 :=
      mul_pos (pow_pos (Nat.cast_pos.mpr hq) 4) (pow_pos hvPos 2)
    nlinarith
  rw [← clFinGame_quantumValue sampler n₀ ansBound dD lam]
  exact hwin.trans_le (Gfin.quantumWinProb_le_quantumValue strat)

/-! ## Completeness of `checkHalfCert` -/

private noncomputable def roundGauss (q : ℕ) (z : ℂ) : Gauss :=
  (Int.floor (q * z.re), Int.floor (q * z.im))

private theorem tendsto_floor_div (x : ℝ) :
    Tendsto (fun q : ℕ => (q : ℝ)⁻¹ * (Int.floor (q * x) : ℝ)) atTop (𝓝 x) := by
  have hinv : Tendsto (fun q : ℕ => (q : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun q : ℕ => x - (q : ℝ)⁻¹)
    (h := fun _ : ℕ => x) (by simpa using tendsto_const_nhds.sub hinv) tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with q hq
    have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    rw [inv_mul_eq_div, le_div_iff₀ hq']
    nlinarith [Int.sub_one_lt_floor (q * x), mul_inv_cancel₀ hq'.ne']
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with q hq
    rw [inv_mul_eq_div, div_le_iff₀ (Nat.cast_pos.mpr hq)]
    exact (Int.floor_le (q * x)).trans_eq (mul_comm _ _)

private theorem tendsto_roundGauss_div (z : ℂ) :
    Tendsto (fun q : ℕ => ((q : ℂ)⁻¹) * gToC (roundGauss q z)) atTop (𝓝 z) := by
  have hsum := ((Complex.continuous_ofReal.tendsto z.re).comp (tendsto_floor_div z.re)).add
    (((Complex.continuous_ofReal.tendsto z.im).comp (tendsto_floor_div z.im)).mul_const Complex.I)
  rw [Complex.re_add_im z] at hsum
  refine hsum.congr fun q => ?_
  have hqR : ((q : ℂ)⁻¹) = (((q : ℝ)⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hqR]
  apply Complex.ext <;> simp [roundGauss, gToC]

private noncomputable def matToGaussList {d₁ d₂ : ℕ} (q : ℕ) (M : Matrix (Fin d₁) (Fin d₂) ℂ) :
    GaussMat :=
  List.ofFn fun i : Fin d₁ => List.ofFn fun j : Fin d₂ => roundGauss q (M i j)

private theorem matAt_matToGaussList {d₁ d₂ : ℕ} (q : ℕ) (M : Matrix (Fin d₁) (Fin d₂) ℂ)
    (i : Fin d₁) (j : Fin d₂) :
    matAt (matToGaussList q M) i.val j.val = roundGauss q (M i j) := by
  simp [matAt, matToGaussList, i.isLt, j.isLt]

private noncomputable def roundedPOVM {d nAns : ℕ} (ε : ℝ) (q : ℕ) (M : POVM (Fin nAns) (Fin d)) :
    List GaussMat :=
  List.ofFn fun a : Fin nAns => matToGaussList q (((Real.sqrt (1 - ε) : ℝ) : ℂ) • M.sqrtEffect a)

private theorem tendsto_scaled_gramEntry {d nAns : ℕ} (M : POVM (Fin nAns) (Fin d))
    {ε : ℝ} (hε1 : ε < 1) (i j : Fin d) :
    Tendsto (fun q : ℕ => ((q : ℂ)⁻¹) ^ 2 * gToC (gramEntry d nAns q (roundedPOVM ε q M) i j))
      atTop (𝓝 (if i = j then (ε : ℂ) else 0)) := by
  let A (a : Fin nAns) : Matrix (Fin d) (Fin d) ℂ :=
    ((Real.sqrt (1 - ε) : ℝ) : ℂ) • M.sqrtEffect a
  have h1e : 0 ≤ 1 - ε := by linarith
  have hsumA : ((1 : Matrix (Fin d) (Fin d) ℂ) - ∑ a : Fin nAns, (A a)ᴴ * A a) i j =
      if i = j then (ε : ℂ) else 0 := by
    have hterm (a : Fin nAns) : (A a)ᴴ * A a = ((1 - ε : ℝ) : ℂ) • M.effect a := by
      simp only [A, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        POVM.conjTranspose_sqrtEffect, POVM.sqrtEffect_mul_self, smul_smul, Complex.star_def,
        Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt h1e]
    simp_rw [hterm, ← Finset.smul_sum, M.sum_effect]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  rw [← hsumA]
  have hlim_mat (a : Fin nAns) (k l : Fin d) :
      Tendsto (fun q : ℕ => ((q : ℂ)⁻¹) * gToC (matAt ((roundedPOVM ε q M)[a.val]?.getD []) k l))
        atTop (𝓝 (A a k l)) := by
    have heq (q : ℕ) :
        matAt ((roundedPOVM ε q M)[a.val]?.getD []) k l = roundGauss q (A a k l) := by
      simp [roundedPOVM, A, a.isLt, matAt_matToGaussList]
    simp_rw [heq]
    exact tendsto_roundGauss_div (A a k l)
  have hlim_sum :
      Tendsto (fun q : ℕ => (1 : Matrix (Fin d) (Fin d) ℂ) i j -
          ∑ a : Fin nAns, ∑ k : Fin d,
            star (((q : ℂ)⁻¹) * gToC (matAt ((roundedPOVM ε q M)[a.val]?.getD []) k i)) *
              (((q : ℂ)⁻¹) * gToC (matAt ((roundedPOVM ε q M)[a.val]?.getD []) k j)))
        atTop (𝓝 (((1 : Matrix (Fin d) (Fin d) ℂ) - ∑ a : Fin nAns, (A a)ᴴ * A a) i j)) := by
    simpa only [Matrix.sub_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Function.comp_def] using
      tendsto_const_nhds.sub (tendsto_finsetSum Finset.univ fun a _ =>
        tendsto_finsetSum Finset.univ fun k _ =>
          ((continuous_star.tendsto _).comp (hlim_mat a k i)).mul (hlim_mat a k j))
  refine hlim_sum.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with q hq
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [gramEntry_cast (d := d) (nAns := nAns) (q := q) (roundedPOVM ε q M) i j]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, matToC, smul_eq_mul, mul_sub, Finset.mul_sum,
    star_mul', star_inv₀, Complex.star_def, Complex.conj_natCast]
  rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hq0), one_mul]
  congr 1
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring

private theorem eventually_isDiagDomPOVM_rounded {d nAns : ℕ} (M : POVM (Fin nAns) (Fin d))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ q : ℕ in atTop, isDiagDomPOVM d nAns q (roundedPOVM ε q M) = true := by
  have hev_i (i : Fin d) :
      ∀ᶠ q : ℕ in atTop,
        ((List.range d).map fun j =>
          if j == i.val then 0 else gAbsL1 (gramEntry d nAns q (roundedPOVM ε q M) i.val j)).sum ≤
          (gramEntry d nAns q (roundedPOVM ε q M) i.val i.val).1 := by
    have hdiag : Tendsto (fun q : ℕ =>
        (((q : ℂ)⁻¹) ^ 2 * gToC (gramEntry d nAns q (roundedPOVM ε q M) i i)).re) atTop (𝓝 ε) := by
      simpa only [↓reduceIte, Complex.ofReal_re, Function.comp_def] using
        (Complex.continuous_re.tendsto _).comp (tendsto_scaled_gramEntry M hε1 i i)
    have hoff : Tendsto (fun q : ℕ => ∑ j ∈ Finset.univ.erase i,
        (|((((q : ℂ)⁻¹) ^ 2 * gToC (gramEntry d nAns q (roundedPOVM ε q M) i j)).re)| +
          |((((q : ℂ)⁻¹) ^ 2 * gToC (gramEntry d nAns q (roundedPOVM ε q M) i j)).im)|))
        atTop (𝓝 0) := by
      have hzero : (0 : ℝ) = ∑ _j ∈ Finset.univ.erase i, ((0 : ℝ) + 0) := by simp
      rw [hzero]
      refine tendsto_finsetSum _ fun j hj => ?_
      have h0 := tendsto_scaled_gramEntry M hε1 i j
      simp only [(Finset.mem_erase.mp hj).1.symm, ↓reduceIte] at h0
      simpa only [abs_zero, Function.comp_def] using
        ((continuous_abs.tendsto 0).comp ((Complex.continuous_re.tendsto 0).comp h0)).add
          ((continuous_abs.tendsto 0).comp ((Complex.continuous_im.tendsto 0).comp h0))
    have hdiff := hdiag.sub hoff
    rw [sub_zero] at hdiff
    filter_upwards [Filter.eventually_gt_atTop (0 : ℕ), hdiff.eventually (lt_mem_nhds hε0)] with
      q hq hpos
    have hq2 : (0 : ℝ) < (q : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hq) 2
    have hscale (z : Gauss) :
        (((q : ℂ)⁻¹) ^ 2 * gToC z).re = (z.1 : ℝ) / (q : ℝ) ^ 2 ∧
          (((q : ℂ)⁻¹) ^ 2 * gToC z).im = (z.2 : ℝ) / (q : ℝ) ^ 2 := by
      have hqR : ((q : ℂ)⁻¹) ^ 2 = ((((q : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hqR, Complex.re_ofReal_mul, Complex.im_ofReal_mul, gToC]
      exact ⟨by ring, by ring⟩
    refine (Int.cast_le (R := ℝ)).mp ?_
    rw [list_sum_map_range, Int.cast_sum]
    have hsum_eq : (∑ j : Fin d, ((if j.val == i.val then (0 : ℤ)
          else gAbsL1 (gramEntry d nAns q (roundedPOVM ε q M) i.val j.val) : ℤ) : ℝ)) =
        (q : ℝ) ^ 2 * ∑ j ∈ Finset.univ.erase i,
          (|((((q : ℂ)⁻¹) ^ 2 * gToC (gramEntry d nAns q (roundedPOVM ε q M) i j)).re)| +
            |((((q : ℂ)⁻¹) ^ 2 * gToC (gramEntry d nAns q (roundedPOVM ε q M) i j)).im)|) := by
      rw [sum_erase_eq_sum_ite, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j = i
      · subst hji
        simp
      · have hne : (j.val == i.val) = false := beq_false_of_ne (Fin.val_ne_of_ne hji)
        simp only [hji, ↓reduceIte, hne, Bool.false_eq_true, (hscale _).1, (hscale _).2,
          abs_div, abs_of_pos hq2, gAbsL1, Int.cast_add, Int.natCast_natAbs, Int.cast_abs]
        field_simp [hq2.ne']
    rw [hsum_eq, show ((gramEntry d nAns q (roundedPOVM ε q M) i.val i.val).1 : ℝ) =
      (q : ℝ) ^ 2 * (((q : ℂ)⁻¹) ^ 2 * gToC (gramEntry d nAns q (roundedPOVM ε q M) i i)).re by
      rw [(hscale _).1]
      field_simp [hq2.ne']]
    nlinarith
  filter_upwards [(Filter.eventually_all).mpr hev_i] with q hall
  simp only [isDiagDomPOVM, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  exact fun i hi => hall ⟨i, hi⟩

private theorem eventually_allDiagDomPOVM_rounded {d nAns : ℕ}
    (Mfn : List Bool → POVM (Fin nAns) (Fin d)) (qs : List (List Bool)) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ q : ℕ in atTop,
      allDiagDomPOVM d nAns q qs.length (qs.map fun x => roundedPOVM ε q (Mfn x)) = true := by
  have hall : ∀ᶠ q : ℕ in atTop,
      ∀ idx : Fin qs.length, isDiagDomPOVM d nAns q (roundedPOVM ε q (Mfn qs[idx.val])) = true :=
    (Filter.eventually_all).mpr fun idx =>
      eventually_isDiagDomPOVM_rounded (Mfn qs[idx.val]) hε0 hε1
  filter_upwards [hall] with q hq
  simp only [allDiagDomPOVM, List.all_eq_true, List.mem_range]
  intro idx hidx
  simpa only [List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some,
    Option.getD_some] using hq ⟨idx, hidx⟩

private theorem norm_triple_roundGauss_sq {dA dB : ℕ} {q : ℕ} (hq : 0 < q)
    (A : Fin dA → ℂ) (B : Fin dB → ℂ) (V : Fin dA → Fin dB → ℂ) :
    ‖∑ i : Fin dA, ∑ j : Fin dB,
      (((q : ℂ)⁻¹) * gToC (roundGauss q (A i))) * (((q : ℂ)⁻¹) * gToC (roundGauss q (B j))) *
        (((q : ℂ)⁻¹) * gToC (roundGauss q (V i j)))‖ ^ 2 =
      ((q : ℝ) ^ 6)⁻¹ *
    (((∑ i : Fin dA, ∑ j : Fin dB,
        (gMul (gMul (roundGauss q (A i)) (roundGauss q (B j))) (roundGauss q (V i j))).1 : ℤ) ^ 2 +
      (∑ i : Fin dA, ∑ j : Fin dB,
        (gMul (gMul (roundGauss q (A i)) (roundGauss q (B j))) (roundGauss q (V i j))).2 : ℤ) ^ 2 :
        ℤ) : ℝ) := by
  have hfactor (i : Fin dA) (j : Fin dB) :
      (((q : ℂ)⁻¹) * gToC (roundGauss q (A i))) * (((q : ℂ)⁻¹) * gToC (roundGauss q (B j))) *
        (((q : ℂ)⁻¹) * gToC (roundGauss q (V i j))) =
        (((q : ℝ) ^ 3)⁻¹ : ℂ) * gToC (gMul (gMul (roundGauss q (A i))
          (roundGauss q (B j))) (roundGauss q (V i j))) := by
    rw [gToC_mul, gToC_mul]
    push_cast
    ring
  have hsum : (∑ i : Fin dA, ∑ j : Fin dB,
      (((q : ℂ)⁻¹) * gToC (roundGauss q (A i))) * (((q : ℂ)⁻¹) * gToC (roundGauss q (B j))) *
        (((q : ℂ)⁻¹) * gToC (roundGauss q (V i j)))) =
      (((q : ℝ) ^ 3)⁻¹ : ℝ) •
        ⟨((∑ i : Fin dA, ∑ j : Fin dB, (gMul (gMul (roundGauss q (A i))
            (roundGauss q (B j))) (roundGauss q (V i j))).1 : ℤ) : ℝ),
          ((∑ i : Fin dA, ∑ j : Fin dB, (gMul (gMul (roundGauss q (A i))
            (roundGauss q (B j))) (roundGauss q (V i j))).2 : ℤ) : ℝ)⟩ := by
    simp_rw [hfactor, ← Finset.mul_sum, Complex.real_smul]
    push_cast
    congr 1
    apply Complex.ext <;> simp [Complex.re_sum, Complex.im_sum, gToC]
  rw [hsum, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (pow_pos (Nat.cast_pos.mpr hq) 3)),
    mul_pow, inv_pow, ← pow_mul, Complex.sq_norm, Complex.normSq_apply]
  push_cast
  ring

private theorem tendsto_scaled_ampSq {dA dB nAns : ℕ}
    (MA : POVM (Fin nAns) (Fin dA)) (MB : POVM (Fin nAns) (Fin dB))
    (ψ : EuclideanSpace ℂ (Fin dA × Fin dB)) {ε : ℝ} (hε1 : ε < 1) (a b : Fin nAns) :
    let Vmat : Matrix (Fin dA) (Fin dB) ℂ := fun i j => ψ.ofLp (i, j)
    let c : ℂ := ((Real.sqrt (1 - ε) : ℝ) : ℂ)
    Tendsto (fun q : ℕ =>
        ((q : ℝ) ^ 6)⁻¹ * (ampSq dA dB (matToGaussList q Vmat)
          (matToGaussList q (c • MA.sqrtEffect a))
          (matToGaussList q (c • MB.sqrtEffect b)) : ℝ))
      atTop (𝓝 ((1 - ε) ^ 2 * (MA.kronecker MB).prob ψ (a, b))) := by
  intro Vmat c
  let A := c • MA.sqrtEffect a
  let B := c • MB.sqrtEffect b
  have hlim_sum :
      Tendsto (fun q : ℕ => ∑ k : Fin dA, ∑ l : Fin dB,
          ‖∑ i : Fin dA, ∑ j : Fin dB,
            (((q : ℂ)⁻¹) * gToC (roundGauss q (A k i))) *
              (((q : ℂ)⁻¹) * gToC (roundGauss q (B l j))) *
              (((q : ℂ)⁻¹) * gToC (roundGauss q (Vmat i j)))‖ ^ 2)
        atTop (𝓝 (∑ k : Fin dA, ∑ l : Fin dB,
          ‖∑ i : Fin dA, ∑ j : Fin dB, A k i * B l j * Vmat i j‖ ^ 2)) :=
    tendsto_finsetSum Finset.univ fun k _ => tendsto_finsetSum Finset.univ fun l _ =>
      ((continuous_norm.pow 2).tendsto _).comp (tendsto_finsetSum Finset.univ fun i _ =>
        tendsto_finsetSum Finset.univ fun j _ =>
          ((tendsto_roundGauss_div (A k i)).mul (tendsto_roundGauss_div (B l j))).mul
            (tendsto_roundGauss_div (Vmat i j)))
  have htarget : (∑ k : Fin dA, ∑ l : Fin dB,
      ‖∑ i : Fin dA, ∑ j : Fin dB, A k i * B l j * Vmat i j‖ ^ 2) =
      (1 - ε) ^ 2 * (MA.kronecker MB).prob ψ (a, b) := by
    have hnorm_eq : (∑ k : Fin dA, ∑ l : Fin dB,
        ‖∑ i : Fin dA, ∑ j : Fin dB, A k i * B l j * Vmat i j‖ ^ 2) =
        ‖(c * c) • (MA.kronecker MB).outcomeVector ψ (a, b)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => congrArg (‖·‖ ^ 2) ?_
      simp only [POVM.outcomeVector, WithLp.ofLp_smul, POVM.sqrtEffect_kronecker,
        mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, A, B, Vmat, Matrix.smul_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hnorm_eq, norm_smul, mul_pow, POVM.norm_outcomeVector_sq, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_self_sqrt (by linarith)]
  rw [← htarget]
  refine hlim_sum.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with q hq
  simp only [ampSq, list_sum_map_range, Int.cast_sum, matAt_matToGaussList]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simpa only [sq] using norm_triple_roundGauss_sq hq (A k) (B l) Vmat

private theorem exists_budgets_of_clGame {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (sampler : ℕ → CLSampler ℓ)
    (n₀ : ℕ) (ansBound : ℕ → ℕ) (dD : Universal.Desc) (lam : ℕ) :
    let S := sampler lam
    let T := ansBound lam
    ∃ bS bD : ℕ,
      Universal.runWord S.desc (encIndexedCLQuery (n₀, .dimension)) bS = some (encNat (S.dim n₀)) ∧
      (∀ r : Fin (2 ^ S.dim n₀),
        Universal.runWord S.desc
          (encIndexedCLQuery (n₀, .marginal .alice ℓ (lowBits (S.dim n₀) r.val))) bS =
          some (clPairFn S n₀ r).1 ∧
        Universal.runWord S.desc
          (encIndexedCLQuery (n₀, .marginal .bob ℓ (lowBits (S.dim n₀) r.val))) bS =
          some (clPairFn S n₀ r).2) ∧
      ∀ (r : Fin (2 ^ S.dim n₀)) (a b : Fin (2 ^ (T + 1))),
        accPairBool n₀ T (T + 1) bD dD (clPairFn S n₀ r) a.val b.val = true ↔
          (clFinGame sampler n₀ ansBound dD lam).accepts
            (clPairFn S n₀ r).1 (clPairFn S n₀ r).2 a b := by
  classical
  intro S T
  obtain ⟨tDim, htDim⟩ := S.runs_dimension n₀
  have htM (w : Player) (r : Fin (2 ^ S.dim n₀)) : ∃ t, Universal.runWord S.desc
      (encIndexedCLQuery (n₀, .marginal w ℓ (lowBits (S.dim n₀) r.val))) t =
      some (vecToBits ((S.funOf n₀ w).eval (bitsToVec (S.dim n₀) (lowBits (S.dim n₀) r.val)))) := by
    obtain ⟨t, ht⟩ :=
      S.runs_marginal n₀ w ℓ (lowBits (S.dim n₀) r.val) hℓ le_rfl (length_lowBits _ _)
    exact ⟨t, by simpa [CLFun.truncate_self] using ht⟩
  let bS := max tDim (max (Finset.univ.sup fun r => Classical.choose (htM .alice r))
    (Finset.univ.sup fun r => Classical.choose (htM .bob r)))
  let tAcc (z : Fin (2 ^ S.dim n₀) × Fin (2 ^ (T + 1)) × Fin (2 ^ (T + 1))) : ℕ :=
    match sentinelUnframe (lowBits (T + 1) z.2.1.val),
      sentinelUnframe (lowBits (T + 1) z.2.2.val) with
    | some ua, some ub =>
      if h : DeciderAccepts dD n₀ (clPairFn S n₀ z.1).1 (clPairFn S n₀ z.1).2 ua ub then
        Classical.choose h
      else 0
    | _, _ => 0
  let bD := Finset.univ.sup tAcc
  refine ⟨bS, bD, Universal.runWord_mono (le_max_left _ _) htDim, fun r =>
    ⟨Universal.runWord_mono ((Finset.le_sup (Finset.mem_univ r)).trans
        ((le_max_left _ _).trans (le_max_right _ _))) (Classical.choose_spec (htM .alice r)),
      Universal.runWord_mono ((Finset.le_sup (Finset.mem_univ r)).trans
        ((le_max_right _ _).trans (le_max_right _ _))) (Classical.choose_spec (htM .bob r))⟩,
    fun r a b => ⟨accPairBool_implies_clFinGame sampler n₀ bD ansBound dD lam _ a b, fun h => ?_⟩⟩
  simp only [clFinGame, sentinelFramedGame, TwoProverGame.embedAnswers, sentinelUnframeBounded,
    ← lowBits_eq_ofFn_equivFin_symm, clGameOfDesc] at h
  cases huA : sentinelUnframe (lowBits (ansBound lam + 1) a.val) with
  | none =>
    simp [huA] at h
  | some ua =>
    cases huB : sentinelUnframe (lowBits (ansBound lam + 1) b.val) with
    | none =>
      simp only [huA, huB] at h
      split_ifs at h <;> cases h
    | some ub =>
      have hlenA : ua.length ≤ ansBound lam :=
        (sentinelFrame_sentinelUnframe huA (length_lowBits _ _)).1
      have hlenB : ub.length ≤ ansBound lam :=
        (sentinelFrame_sentinelUnframe huB (length_lowBits _ _)).1
      simp only [huA, huB, hlenA, hlenB, ↓reduceDIte] at h
      have hle : tAcc (r, a, b) ≤ bD := Finset.le_sup (f := tAcc) (Finset.mem_univ (r, a, b))
      have ht : Universal.runWord dD (encDeciderInput (n₀, (clPairFn S n₀ r, (ua, ub))))
          (tAcc (r, a, b)) = some [true] := by
        simp only [tAcc, T, huA, huB, h, ↓reduceDIte]
        exact Classical.choose_spec h
      simp only [accPairBool, T, huA, huB, Option.isSome_some, Option.getD_some, hlenA, hlenB,
        decide_true, Bool.true_and, Universal.runWord_mono hle ht, beq_self_eq_true]

private theorem pos_dim_of_norm_state {dA dB : ℕ}
    {ψ : EuclideanSpace ℂ (Fin dA × Fin dB)} (hψ : ‖ψ‖ = 1) : 0 < dA ∧ 0 < dB := by
  have hne : Subsingleton (EuclideanSpace ℂ (Fin dA × Fin dB)) → False := fun _ => by
    have h0 : ψ = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero] at hψ
    norm_num at hψ
  exact ⟨Nat.pos_of_ne_zero fun h => hne (h ▸ inferInstance),
    Nat.pos_of_ne_zero fun h => hne (h ▸ inferInstance)⟩

private theorem exists_eps_mul_gt_half {v : ℝ} (hv : (1 / 2 : ℝ) < v) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ (1 / 2 : ℝ) < (1 - ε) ^ 2 * v := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_lt continuous_const (by fun_prop : Continuous fun ε : ℝ => (1 - ε) ^ 2 * v)) 0
    (by simpa using hv)
  refine ⟨min (δ / 2) (1 / 2), lt_min (half_pos hδ) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  simpa [one_div] using hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hδ) (by norm_num))]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ))

private theorem tendsto_scaled_stateNormSq {dA dB : ℕ}
    (ψ : EuclideanSpace ℂ (Fin dA × Fin dB)) (hψ : ‖ψ‖ = 1) :
    let Vmat : Matrix (Fin dA) (Fin dB) ℂ := fun i j => ψ.ofLp (i, j)
    Tendsto (fun q : ℕ => ((q : ℝ) ^ 2)⁻¹ * (stateNormSqInt dA dB (matToGaussList q Vmat) : ℝ))
      atTop (𝓝 1) := by
  intro Vmat
  have h1 : (1 : ℝ) = ∑ i : Fin dA, ∑ j : Fin dB, ‖Vmat i j‖ ^ 2 := by
    have := congrArg (· ^ 2) hψ
    rw [one_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] at this
    exact this.symm
  rw [h1]
  refine (tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ =>
    ((continuous_norm.pow 2).tendsto _).comp (tendsto_roundGauss_div (Vmat i j))).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with q _
  simp only [stateNormSqInt, list_sum_map_range, Int.cast_sum, Finset.mul_sum,
    matAt_matToGaussList, gSqNorm_cast, Function.comp_def, Pi.pow_apply, norm_mul, norm_inv,
    Complex.norm_natCast, mul_pow, inv_pow]

private noncomputable def mkHalfCert {dA dB nAns : ℕ} (nSeeds bS bD : ℕ)
    (qsA qsB : List (List Bool))
    (strat : QuantumStrategy (List Bool) (List Bool) (Fin nAns) (Fin nAns) (Fin dA) (Fin dB))
    (ε : ℝ) (q : ℕ) : HalfCert :=
  let Vmat : Matrix (Fin dA) (Fin dB) ℂ := fun i j => strat.state.ofLp (i, j)
  ((((bS, bD), (nSeeds, nAns)), ((dA, dB), q)),
    (matToGaussList q Vmat,
      (qsA.map fun x => roundedPOVM ε q (strat.alice x),
        qsB.map fun y => roundedPOVM ε q (strat.bob y))))

open scoped Classical in
private theorem rawScoreInt_mkHalfCert {ℓ dA dB : ℕ} (sampler : ℕ → CLSampler ℓ) (n₀ bD : ℕ)
    (ansBound : ℕ → ℕ) (dD : Universal.Desc) (lam : ℕ)
    (strat : QuantumStrategy (List Bool) (List Bool)
      (Fin (2 ^ (ansBound lam + 1))) (Fin (2 ^ (ansBound lam + 1))) (Fin dA) (Fin dB))
    (hbAcc : ∀ (r : Fin (2 ^ (sampler lam).dim n₀)) (a b : Fin (2 ^ (ansBound lam + 1))),
      accPairBool n₀ (ansBound lam) (ansBound lam + 1) bD dD
        (clPairFn (sampler lam) n₀ r) a.val b.val = true ↔
        (clFinGame sampler n₀ ansBound dD lam).accepts
          (clPairFn (sampler lam) n₀ r).1 (clPairFn (sampler lam) n₀ r).2 a b)
    (ε : ℝ) (q : ℕ) :
    let S := sampler lam
    let T := ansBound lam
    let pairs := List.ofFn (clPairFn S n₀)
    let Vmat : Matrix (Fin dA) (Fin dB) ℂ := fun i j => strat.state.ofLp (i, j)
    let c : ℂ := ((Real.sqrt (1 - ε) : ℝ) : ℂ)
    (rawScoreInt n₀ T (T + 1) bD (2 ^ (T + 1)) dA dB dD pairs (matToGaussList q Vmat)
      ((pairs.map Prod.fst).dedup.map fun x => roundedPOVM ε q (strat.alice x))
      ((pairs.map Prod.snd).dedup.map fun y => roundedPOVM ε q (strat.bob y)) : ℝ) =
      ∑ r : Fin (2 ^ S.dim n₀), ∑ a : Fin (2 ^ (T + 1)), ∑ b : Fin (2 ^ (T + 1)),
        if (clFinGame sampler n₀ ansBound dD lam).accepts
            (clPairFn S n₀ r).1 (clPairFn S n₀ r).2 a b then
          (ampSq dA dB (matToGaussList q Vmat)
            (matToGaussList q (c • (strat.alice (clPairFn S n₀ r).1).sqrtEffect a))
            (matToGaussList q (c • (strat.bob (clPairFn S n₀ r).2).sqrtEffect b)) : ℝ)
        else 0 := by
  intro S T pairs Vmat c
  dsimp only [rawScoreInt]
  rw [List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, list_sum_map_range, Int.cast_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  have hmem : clPairFn S n₀ r ∈ pairs := List.mem_ofFn.mpr ⟨r, rfl⟩
  have hltA : ((pairs.map Prod.fst).dedup).idxOf (clPairFn S n₀ r).1 <
      ((pairs.map Prod.fst).dedup).length :=
    List.idxOf_lt_length_of_mem (List.mem_dedup.mpr (List.mem_map.mpr ⟨_, hmem, rfl⟩))
  have hltB : ((pairs.map Prod.snd).dedup).idxOf (clPairFn S n₀ r).2 <
      ((pairs.map Prod.snd).dedup).length :=
    List.idxOf_lt_length_of_mem (List.mem_dedup.mpr (List.mem_map.mpr ⟨_, hmem, rfl⟩))
  by_cases hacc : (clFinGame sampler n₀ ansBound dD lam).accepts
      (clPairFn S n₀ r).1 (clPairFn S n₀ r).2 a b
  · have hbt : accPairBool n₀ T (T + 1) bD dD (clPairFn S n₀ r) a.val b.val = true :=
      (hbAcc r a b).mpr hacc
    have haLt : a.val < 2 ^ (ansBound lam + 1) := a.isLt
    have hbLt : b.val < 2 ^ (ansBound lam + 1) := b.isLt
    simp only [hbt, hacc, ↓reduceIte, List.getElem?_map,
      List.getElem?_eq_getElem hltA, List.getElem?_eq_getElem hltB, Option.map_some,
      Option.getD_some, List.getElem_idxOf hltA, List.getElem_idxOf hltB, roundedPOVM,
      List.getElem?_ofFn, haLt, hbLt, ↓reduceDIte, Fin.eta, c]
  · have hbf : accPairBool n₀ T (T + 1) bD dD (clPairFn S n₀ r) a.val b.val = false :=
      Bool.eq_false_iff.mpr fun h => hacc ((hbAcc r a b).mp h)
    simp [hbf, hacc]

private theorem exists_strategy_gt_half {ℓ : ℕ} (sampler : ℕ → CLSampler ℓ) (n₀ : ℕ)
    (ansBound : ℕ → ℕ) (dD : Universal.Desc) (lam : ℕ)
    (hgt : (1 / 2 : ℝ) < (clGameOfDesc sampler n₀ ansBound dD lam).quantumValue) :
    ∃ (dA dB : ℕ) (strat : QuantumStrategy (List Bool) (List Bool)
      (Fin (2 ^ (ansBound lam + 1))) (Fin (2 ^ (ansBound lam + 1))) (Fin dA) (Fin dB)),
      (1 / 2 : ℝ) < (clFinGame sampler n₀ ansBound dD lam).quantumWinProb strat := by
  by_contra hno
  push Not at hno
  have hle : (clFinGame sampler n₀ ansBound dD lam).quantumValue ≤ 1 / 2 :=
    (clFinGame sampler n₀ ansBound dD lam).quantumValue_le (by norm_num) fun {ι κ} _ _ _ _ T' => by
      rw [← (clFinGame sampler n₀ ansBound dD lam).quantumWinProb_reindex T'
        (Fintype.equivFin ι) (Fintype.equivFin κ)]
      exact hno _ _ _
  linarith [clFinGame_quantumValue sampler n₀ ansBound dD lam]

private theorem tendsto_scaled_rawScoreInt {ℓ dA dB : ℕ} (sampler : ℕ → CLSampler ℓ) (n₀ bD : ℕ)
    (ansBound : ℕ → ℕ) (dD : Universal.Desc) (lam : ℕ)
    (strat : QuantumStrategy (List Bool) (List Bool)
      (Fin (2 ^ (ansBound lam + 1))) (Fin (2 ^ (ansBound lam + 1))) (Fin dA) (Fin dB))
    (hbAcc : ∀ (r : Fin (2 ^ (sampler lam).dim n₀)) (a b : Fin (2 ^ (ansBound lam + 1))),
      accPairBool n₀ (ansBound lam) (ansBound lam + 1) bD dD
        (clPairFn (sampler lam) n₀ r) a.val b.val = true ↔
        (clFinGame sampler n₀ ansBound dD lam).accepts
          (clPairFn (sampler lam) n₀ r).1 (clPairFn (sampler lam) n₀ r).2 a b)
    {ε : ℝ} (hε1 : ε < 1) :
    let S := sampler lam
    let T := ansBound lam
    let pairs := List.ofFn (clPairFn S n₀)
    Tendsto (fun q : ℕ => ((q : ℝ) ^ 6)⁻¹ *
        (rawScoreInt n₀ T (T + 1) bD (2 ^ (T + 1)) dA dB dD pairs
          (matToGaussList q (fun i j => strat.state.ofLp (i, j)))
          ((pairs.map Prod.fst).dedup.map fun x => roundedPOVM ε q (strat.alice x))
          ((pairs.map Prod.snd).dedup.map fun y => roundedPOVM ε q (strat.bob y)) : ℝ))
      atTop (𝓝 (((2 ^ S.dim n₀ : ℕ) : ℝ) *
        ((1 - ε) ^ 2 * (clFinGame sampler n₀ ansBound dD lam).quantumWinProb strat))) := by
  classical
  intro S T pairs
  let Gfin := clFinGame sampler n₀ ansBound dD lam
  have _ : NeZero (2 ^ S.dim n₀) := ⟨(Nat.two_pow_pos _).ne'⟩
  have hwin_eq : ((2 ^ S.dim n₀ : ℕ) : ℝ) * ((1 - ε) ^ 2 * Gfin.quantumWinProb strat) =
      ∑ r : Fin (2 ^ S.dim n₀), ∑ a : Fin (2 ^ (T + 1)), ∑ b : Fin (2 ^ (T + 1)),
        if Gfin.accepts (clPairFn S n₀ r).1 (clPairFn S n₀ r).2 a b then
          (1 - ε) ^ 2 * strat.prob (clPairFn S n₀ r).1 (clPairFn S n₀ r).2 a b
        else 0 := by
    rw [Gfin.quantumWinProb_of_map_uniformFin (clPairFn S n₀)
      (clFinGame_questions sampler n₀ ansBound dD lam) strat,
      mul_left_comm ((2 ^ S.dim n₀ : ℕ) : ℝ) ((1 - ε) ^ 2),
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.two_pow_pos _).ne')]
    simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => by split_ifs <;> rfl
  rw [hwin_eq]
  have hterm (r : Fin (2 ^ S.dim n₀)) (a b : Fin (2 ^ (T + 1))) :
      Tendsto (fun q : ℕ => if Gfin.accepts (clPairFn S n₀ r).1 (clPairFn S n₀ r).2 a b then
          ((q : ℝ) ^ 6)⁻¹ * (ampSq dA dB
            (matToGaussList q (fun i j => strat.state.ofLp (i, j)))
            (matToGaussList q (((Real.sqrt (1 - ε) : ℝ) : ℂ) •
              (strat.alice (clPairFn S n₀ r).1).sqrtEffect a))
            (matToGaussList q (((Real.sqrt (1 - ε) : ℝ) : ℂ) •
              (strat.bob (clPairFn S n₀ r).2).sqrtEffect b)) : ℝ) else 0)
        atTop (𝓝 (if Gfin.accepts (clPairFn S n₀ r).1 (clPairFn S n₀ r).2 a b then
          (1 - ε) ^ 2 * strat.prob (clPairFn S n₀ r).1 (clPairFn S n₀ r).2 a b else 0)) := by
    by_cases hacc : Gfin.accepts (clPairFn S n₀ r).1 (clPairFn S n₀ r).2 a b
    · simpa only [hacc, ↓reduceIte, QuantumStrategy.prob] using
        tendsto_scaled_ampSq (strat.alice (clPairFn S n₀ r).1)
          (strat.bob (clPairFn S n₀ r).2) strat.state hε1 a b
    · simpa only [hacc, ↓reduceIte] using tendsto_const_nhds
  refine (tendsto_finsetSum Finset.univ fun r _ => tendsto_finsetSum Finset.univ fun a _ =>
    tendsto_finsetSum Finset.univ fun b _ => hterm r a b).congr fun q => ?_
  dsimp only
  rw [rawScoreInt_mkHalfCert sampler n₀ bD ansBound dD lam strat hbAcc ε q]
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => by split_ifs <;> rfl

private theorem completeness_checkHalfCert {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (sampler : ℕ → CLSampler ℓ)
    (n₀ : ℕ) (ansBound : ℕ → ℕ) {dD : Universal.Desc} {lam : ℕ}
    (hgt : (1 / 2 : ℝ) < (clGameOfDesc sampler n₀ ansBound dD lam).quantumValue) :
    ∃ W : HalfCert, checkHalfCert sampler n₀ ansBound dD lam W = true := by
  classical
  set S := sampler lam
  set T := ansBound lam
  set nSeeds := 2 ^ S.dim n₀
  set nAns := 2 ^ (T + 1)
  obtain ⟨dA, dB, strat, hstrat⟩ := exists_strategy_gt_half sampler n₀ ansBound dD lam hgt
  obtain ⟨hdA, hdB⟩ := pos_dim_of_norm_state strat.norm_state
  obtain ⟨bS, bD, hbDim, hbPairs, hbAcc⟩ := exists_budgets_of_clGame hℓ sampler n₀ ansBound dD lam
  obtain ⟨ε, hε0, hε1, hεScore⟩ := exists_eps_mul_gt_half hstrat
  let pairs := List.ofFn (clPairFn S n₀)
  let qsA := (pairs.map Prod.fst).dedup
  let qsB := (pairs.map Prod.snd).dedup
  have hlim_norm := tendsto_scaled_stateNormSq strat.state strat.norm_state
  have hlim_raw := tendsto_scaled_rawScoreInt sampler n₀ bD ansBound dD lam strat hbAcc hε1
  dsimp only at hlim_norm hlim_raw
  have hlim_score := (tendsto_const_nhds (x := (2 : ℝ)).mul hlim_raw).sub
    (tendsto_const_nhds (x := (nSeeds : ℝ)).mul hlim_norm)
  have hpos_lim : 0 < 2 * ((nSeeds : ℝ) * ((1 - ε) ^ 2 *
      (clFinGame sampler n₀ ansBound dD lam).quantumWinProb strat)) - (nSeeds : ℝ) * 1 := by
    nlinarith [Nat.cast_pos (α := ℝ).mpr (Nat.two_pow_pos (S.dim n₀)), hεScore]
  obtain ⟨q, hq, hqA, hqB, hqNorm, hqScore⟩ := ((Filter.eventually_gt_atTop (0 : ℕ)).and
    ((eventually_allDiagDomPOVM_rounded strat.alice qsA hε0 hε1).and
      ((eventually_allDiagDomPOVM_rounded strat.bob qsB hε0 hε1).and
        ((hlim_norm.eventually (lt_mem_nhds zero_lt_one)).and
          (hlim_score.eventually (lt_mem_nhds hpos_lim)))))).exists
  refine ⟨mkHalfCert nSeeds bS bD qsA qsB strat ε q, ?_⟩
  have hruns : ∀ p ∈ seedRunsOf ℓ n₀ bS nSeeds (S.dim n₀) S.desc,
      p.1.isSome = true ∧ p.2.isSome = true := fun p hp => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    dsimp only [S]
    rw [(hbPairs ⟨r, List.mem_range.mp hr⟩).1, (hbPairs ⟨r, List.mem_range.mp hr⟩).2]
    exact ⟨rfl, rfl⟩
  have hbDim' : Universal.runWord S.desc (encIndexedCLQuery (n₀, .dimension)) bS =
      some (encNat (S.dim n₀)) := hbDim
  dsimp only [checkHalfCert, mkHalfCert]
  rw [show (sampler lam).desc = S.desc from rfl, hbDim', Option.getD_some, ofBits_encNat,
    Nat.min_eq_left (Nat.lt_two_pow_self.le : S.dim n₀ ≤ nSeeds),
    Nat.min_eq_left (Nat.lt_two_pow_self.le : ansBound lam + 1 ≤ 2 ^ (ansBound lam + 1)),
    seedPairsOf_eq_ofFn hℓ S n₀ bS hruns, pow2Capped_eq (Nat.succ_pos _),
    pow2Capped_eq (Nat.succ_pos _), Nat.min_eq_left (Nat.le_succ _),
    Nat.min_eq_left (Nat.le_succ _)]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Option.isSome_some, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdA, hdB⟩, hq⟩, Nat.two_pow_pos _⟩, Nat.two_pow_pos _⟩, trivial⟩, rfl⟩,
    trivial⟩, hruns⟩, hqA⟩, hqB⟩, ?_⟩, ?_⟩
  · exact Int.cast_pos (R := ℝ).mp
      (by nlinarith [hqNorm, inv_pos.mpr (pow_pos (Nat.cast_pos (α := ℝ).mpr hq) 2)])
  · refine (Int.cast_lt (R := ℝ)).mp ?_
    push_cast
    have hq0 : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
    have hmul := mul_lt_mul_of_pos_left hqScore (pow_pos (Nat.cast_pos.mpr hq) 6)
    field_simp [hq0] at hmul
    linarith

private theorem computableInPolyTime_halfCertPred {ℓ : ℕ} (sampler : ℕ → CLSampler ℓ)
    (hS : ComputableInPolyTime (fun lam : ℕ => (sampler lam).desc) encNat Universal.eDesc)
    (n₀ : ℕ) (ansBound : ℕ → ℕ) (hB : ComputableInPolyTime ansBound encNat encNat) :
    ComputableInPolyTime
      (fun p : (Universal.Desc × ℕ) × ℕ =>
        (partialDecHalfCert.decode (bitsFromNat p.2)).elim false
          (checkHalfCert sampler n₀ ansBound p.1.1 p.1.2))
      (encProd encSemidecInput encUnary) encBool := by
  let encPT := encProd encSemidecInput encUnary
  have hchk : ComputableInPolyTime (fun q : ((Universal.Desc × ℕ) × ℕ) × HalfCert =>
        checkHalfCert sampler n₀ ansBound q.1.1.1 q.1.1.2 q.2)
      (encProd encPT encHalfCert) encBool := by
    simpa only [Function.comp_def] using
      (computableInPolyTime_checkHalfCert sampler hS n₀ ansBound hB).comp
        (by polytime : ComputableInPolyTime (fun q : ((Universal.Desc × ℕ) × ℕ) × HalfCert =>
          (q.1.1, q.2)) (encProd encPT encHalfCert) (encProd encSemidecInput encHalfCert))
  exact (partialDecHalfCert.computable.comp
    (computableInPolyTime_bitsFromNat.comp (by polytime))).optionElimWithInput
      (ComputableInPolyTime.const false) hchk

/-- **Zero-gap value semidecider (`ω* > 1/2`):** for any polynomial-time family of `ℓ`-level CL
samplers (`1 ≤ ℓ`), fixed index `n₀`, and binary-computable answer bound `ansBound`, there exists
a single universal description `uW` semideciding `(1 / 2 : ℝ) < (clGameOfDesc ...).quantumValue`
on `encSemidecInput`. -/
theorem exists_desc_semidecides_valStar_gt_half {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (sampler : ℕ → CLSampler ℓ)
    (hS : ComputableInPolyTime (fun lam : ℕ => (sampler lam).desc) encNat Universal.eDesc)
    (n₀ : ℕ) (ansBound : ℕ → ℕ) (hB : ComputableInPolyTime ansBound encNat encNat) :
    ∃ uW : Universal.Desc,
      ∀ (d : Universal.Desc) (lam : ℕ),
        (1 / 2 : ℝ) < (clGameOfDesc sampler n₀ ansBound d lam).quantumValue ↔
          ∃ t : ℕ, (Universal.runWord uW (encSemidecInput (d, lam)) t).isSome = true := by
  have hRE : IsRE {x : Universal.Desc × ℕ |
      (1 / 2 : ℝ) < (clGameOfDesc sampler n₀ ansBound x.1 x.2).quantumValue} encSemidecInput := by
    have hEq : {x : Universal.Desc × ℕ |
        (1 / 2 : ℝ) < (clGameOfDesc sampler n₀ ansBound x.1 x.2).quantumValue} =
        {x | ∃ t, (partialDecHalfCert.decode (bitsFromNat t)).elim false
          (checkHalfCert sampler n₀ ansBound x.1 x.2) = true} := by
      ext ⟨d, lam⟩
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hgt
        obtain ⟨W, hW⟩ := completeness_checkHalfCert hℓ sampler n₀ ansBound hgt
        refine ⟨ofBits (encHalfCert W ++ [true]), ?_⟩
        rw [bitsFromNat_ofBits_append_true, partialDecHalfCert.decode_enc, Option.elim_some]
        exact hW
      · rintro ⟨t, ht⟩
        cases hdecW : partialDecHalfCert.decode (bitsFromNat t) with
        | none => simp [hdecW] at ht
        | some W =>
          simp only [hdecW, Option.elim_some] at ht
          exact soundness_checkHalfCert hℓ sampler n₀ ansBound ht
    rw [hEq]
    exact isRE_setOf_exists (computableInPolyTime_halfCertPred sampler hS n₀ ansBound hB)
  obtain ⟨uW, huW⟩ := exists_desc_of_isRE hRE
  exact ⟨uW, fun d lam => huW (d, lam)⟩

/-! ## Non-vacuity witness -/

-- Concrete positive (`val* = 1 > 1/2`, halts) and negative (`val* = 0 ≤ 1/2`, diverges) instances
-- of `exists_desc_semidecides_valStar_gt_half`.
private example :
    ∃ (d uW : Universal.Desc),
      (∃ t, (Universal.runWord uW (encSemidecInput (d, 1)) t).isSome = true) ∧
      ¬ ∃ t, (Universal.runWord uW (encSemidecInput (d, 0)) t).isSome = true := by
  obtain ⟨V, _, _, _, hprop, _, _⟩ := NormalFormVerifier.exists_anchored_witness
  obtain ⟨uW, huW⟩ := exists_desc_semidecides_valStar_gt_half (by decide : 1 ≤ clLevels)
    (fun _ => V.sampler) (ComputableInPolyTime.const _) 0 id ComputableInPolyTime.id'
  have h1 : (clGameOfDesc (fun _ => V.sampler) 0 id V.decider 1).quantumValue = 1 :=
    V.hasPerfectPCC_implies_valStar_eq_one (hprop 0).1
  have h0 : (clGameOfDesc (fun _ => V.sampler) 0 id V.decider 0).quantumValue = 0 :=
    (hprop 0).2.2
  refine ⟨V.decider, uW, (huW V.decider 1).mp (by linarith), ?_⟩
  rw [← huW V.decider 0, h0]
  norm_num

end Cslib.Complexity.MIPStar
