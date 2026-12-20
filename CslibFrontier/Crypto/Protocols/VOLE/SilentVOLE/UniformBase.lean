/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Crypto.Protocols.OT.BaseOT.Sampled
public import CslibFrontier.Crypto.Protocols.VOLE.GilboaBaseVOLE.UniformBase
public import CslibFrontier.Crypto.Protocols.VOLE.SPVOLE.Uniform
public import CslibFrontier.Crypto.Protocols.VOLE.SilentVOLE.Basic
public import CslibFrontier.Foundations.Data.BitString.Enumeration
public import CslibFrontier.Languages.Probabilistic.BoundedUniform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.BoundedUniform
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Shared Uniform Silent-VOLE Base: Ring Dual-LPN, Executable SPVOLE, and Bit Decompositions

Provides the shared uniform strict-PPT base layer consumed by multi-tree SPVOLE hybrids
(`CslibFrontier/Crypto/Protocols/VOLE/SilentVOLE/MultiTree.lean`), Forward Silent-VOLE, and
Reverse-Gilboa Silent-VOLE:

1. **Regular-noise dual LPN over a `BitRingFamily` (`RegularRingCode`,
   `RegularRingCode.IsEfficient`, `RegularRingCode.parityCheckMatrix`, `RegularRingCode.syndrome`,
   `RegularRingCode.mulVecBlocks`, `RegularRingCode.RingDualLPN`,
   `RegularRingCode.ringDualLPN_bridge_advantage`):** ring-valued uniform-block-weight counterpart
   of `RegularCode.DualLPN` over an arbitrary dyadic `BitRingFamily` `R` (drawing independent
   uniform ring weights in `R.Carrier n`, including `0`; at `R = 𝔽₂` this allows zero blocks
   rather than fixing weight `1` per block, so it does not specialize to `RegularCode.DualLPN`)
   ([BoyleCouteauGilboaIshaiKohlScholl2019], Definition 7 and Remark 9, §3.3, p. 16, HAL
   `hal-03373123v1`), with polynomial-time sparse syndrome and dense block-compression operations
   matching `regularSparseVec` and `packBlocks`.
2. **Executable SPVOLE families and Layer-1/OT2 interfaces (`ExecSPVOLEFamily`,
   `WordSPVOLEExecOut`, `ExecSPVOLEFamily.wordSpvoleExec`, `Layer1Out`, `WordLayer1Out`,
   `MultiTreeOTAux`, `ExecSPVOLEFamily.multiTreeOTSample`):** lifts `SPVOLEFamily` to an
   `ExecBaseOTFamily` with certified strict-PPT single-tree execution and shared sampled-input OT2
   slot sampling.
3. **Uniform bit decompositions (`UniformBitDecomp`, `bitVecBitDecomp`):** lifts `RingBitDecomp`
   to polynomial-time word families and instantiates it on `bitVecRingFamilyOf id`.

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.encRingVecInput`, `Cslib.Crypto.Protocols.VOLE.RegularRingCode`,
  `Cslib.Crypto.Protocols.VOLE.RegularRingCode.IsEfficient`,
  `Cslib.Crypto.Protocols.VOLE.RegularRingCode.parityCheckMatrixAt`,
  `Cslib.Crypto.Protocols.VOLE.RegularRingCode.parityCheckMatrix`,
  `Cslib.Crypto.Protocols.VOLE.RegularRingCode.syndrome`,
  `Cslib.Crypto.Protocols.VOLE.RegularRingCode.mulVecBlocks`,
  `Cslib.Crypto.Protocols.VOLE.RegularRingCode.syndromeSample`,
  `Cslib.Crypto.Protocols.VOLE.RegularRingCode.uniformSample`,
  `Cslib.Crypto.Protocols.VOLE.RegularRingCode.ringDualLPNRealGame`,
  `Cslib.Crypto.Protocols.VOLE.RegularRingCode.ringDualLPNIdealGame`,
  `Cslib.Crypto.Protocols.VOLE.RegularRingCode.RingDualLPN`: regular ring code and `RingDualLPN`.
* `Cslib.Crypto.Protocols.VOLE.ExecSPVOLEFamily`,
  `Cslib.Crypto.Protocols.VOLE.ExecSPVOLEFamily.toSPVOLEFamily`,
  `Cslib.Crypto.Protocols.VOLE.ExecSPVOLEFamily.IsEfficient`,
  `Cslib.Crypto.Protocols.VOLE.WordSPVOLEExecOut`,
  `Cslib.Crypto.Protocols.VOLE.ExecSPVOLEFamily.wordSpvoleExec`,
  `Cslib.Crypto.Protocols.VOLE.ExecSPVOLEFamily.wordHonestShare`,
  `Cslib.Crypto.Protocols.VOLE.Layer1Out`, `Cslib.Crypto.Protocols.VOLE.WordLayer1Out`,
  `Cslib.Crypto.Protocols.VOLE.MultiTreeLayer1`,
  `Cslib.Crypto.Protocols.VOLE.MultiTreeLayer1.IsEfficient`,
  `Cslib.Crypto.Protocols.VOLE.MultiTreeOTAux`,
  `Cslib.Crypto.Protocols.VOLE.ExecSPVOLEFamily.multiTreeOTSample`: executable SPVOLE family,
  Layer-1 record and sampler interface, and multi-tree OT2 sampler.
* `Cslib.Crypto.Protocols.VOLE.UniformBitDecomp`,
  `Cslib.Crypto.Protocols.VOLE.UniformBitDecomp.IsEfficient`,
  `Cslib.Crypto.Protocols.VOLE.bitVecBitDecomp`: uniform bit decompositions.

## Main results

* `Cslib.Crypto.Protocols.VOLE.RegularRingCode.syndrome_eq_mulVec_regularSparseVec`,
  `Cslib.Crypto.Protocols.VOLE.RegularRingCode.mulVecBlocks_eq_mulVec_packBlocks`,
  `Cslib.Crypto.Protocols.VOLE.RegularRingCode.syndrome_of_raw_eq`,
  `Cslib.Crypto.Protocols.VOLE.RegularRingCode.poly_syndrome`,
  `Cslib.Crypto.Protocols.VOLE.RegularRingCode.poly_mulVecBlocks`,
  `Cslib.Crypto.Protocols.VOLE.RegularRingCode.ringDualLPN_bridge_advantage`: correctness,
  efficiency, and advantage bridge for `RegularRingCode`.
* `Cslib.Crypto.Protocols.VOLE.ExecSPVOLEFamily.eval_wordSpvoleExec_eq`,
  `Cslib.Crypto.Protocols.VOLE.ExecSPVOLEFamily.isPPTOn_wordSpvoleExec`,
  `Cslib.Crypto.Protocols.VOLE.ExecSPVOLEFamily.wordHonestShare_eq`,
  `Cslib.Crypto.Protocols.VOLE.ExecSPVOLEFamily.poly_wordHonestShare`,
  `Cslib.Crypto.Protocols.VOLE.ExecSPVOLEFamily.isPPTOn_multiTreeOTSample`,
  `Cslib.Crypto.Protocols.VOLE.ExecSPVOLEFamily.eval_multiTreeOTSample_bind`,
  `Cslib.Crypto.Protocols.VOLE.ExecSPVOLEFamily.eval_multiTreePPRF_bind`: execution agreement,
  uniform strict-PPT certificates, and multi-tree sampler evaluation lemmas.
* `Cslib.Crypto.Protocols.VOLE.bitVecBitDecomp_isEfficient`: efficiency certificate for
  `bitVecBitDecomp`.

## References

* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, *Efficient Pseudorandom
  Correlation Generators: Silent OT Extension and More*][BoyleCouteauGilboaIshaiKohlScholl2019],
  CRYPTO 2019, §3.3 (Definition 7 and Remark 9, p. 16 of HAL `hal-03373123v1`).
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.OT Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal Matrix NNReal

private theorem eval_sampleAlphas_eq (t d : ℕ) :
    ProbComp.eval ((List.range t).mapM fun _ => BitString.sampleList d) =
      (ProbComp.eval (ProbComp.uniform (Fin t → BitString d))).map
        fun α => List.ofFn fun i => List.ofFn (α i) := by
  rw [Game.eval_mapM_range_eq_pi_map _ (fun _ : Fin t => ProbComp.uniform (BitString d)) List.ofFn
    (fun _ => by rw [BitString.eval_sampleList, BitString.uniformList, ProbComp.eval_uniform])]
  simp only [ProbComp.eval_pi, ProbComp.eval_uniform, PMF.pi_uniformOfFintype]

/-! ## 1. `RegularRingCode` and Standard `RingDualLPN` Assumption -/

section RegularRingCodeSection

/-- Framed encoding of `(1ⁿ, vec)` for word-level ring vectors (such as regular ring dual-LPN
challenges): `n` (`encUnary`) is length-framed via `encProd`, and `vec` (`encList encBits`) is
trailing. -/
abbrev encRingVecInput : ℕ × List (List Bool) ↪ List Bool :=
  encProd encUnary (encList encBits)

/-- A public linear code over a dyadic finite commutative ring family `R` for regular noise, given
by its columns: `column n j x` encodes the column of block `j` at offset `x` as a list of
`length n` ring-element words. -/
structure RegularRingCode (R : BitRingFamily) where
  /-- Number `t` of regular blocks. -/
  blocks : ℕ → ℕ
  /-- Depth `d` of each block (`2 ^ d` positions indexed by `BitString d`). -/
  blockDepth : ℕ → ℕ
  /-- Output syndrome length `m`. -/
  length : ℕ → ℕ
  /-- Column `(j, x)` encoded as a list of `length n` words in `R.Carrier n`. -/
  column : ℕ → ℕ → List Bool → List (List Bool)

namespace RegularRingCode

variable {R : BitRingFamily}

/-- Uniform deterministic polynomial-time efficiency bundle for a `RegularRingCode`. -/
structure IsEfficient (C : RegularRingCode R) : Prop where
  /-- Ring arithmetic is polynomial-time. -/
  ring : R.IsEfficient
  /-- `blocks` is unary-polytime computable. -/
  blocks : ComputableInPolyTime C.blocks encUnary encUnary
  /-- `blockDepth` is unary-polytime computable. -/
  blockDepth : ComputableInPolyTime C.blockDepth encUnary encUnary
  /-- `length` is unary-polytime computable. -/
  length : ComputableInPolyTime C.length encUnary encUnary
  /-- `column` is polytime computable. -/
  column : ComputableInPolyTime (fun p : ℕ × ℕ × List Bool => C.column p.1 p.2.1 p.2.2)
    (encProd encUnary (encProd encUnary encBits)) (encList encBits)
  /-- Block length `2 ^ C.blockDepth n` is polynomially bounded in `n`. -/
  twoPowD : PolynomiallyBounded fun n => 2 ^ C.blockDepth n

/-- Parity-check matrix of `C` at parameter `n` with explicit block depth `d` (equals
`C.parityCheckMatrix n` when `d = C.blockDepth n`). -/
@[expose] def parityCheckMatrixAt (C : RegularRingCode R) (n d : ℕ) :
    Matrix (Fin (C.length n)) (Fin (C.blocks n * 2 ^ d)) (R.Carrier n) :=
  fun i idx =>
    let p := (blockIndexEquiv (C.blocks n) d).symm idx
    R.decodeElem n ((C.column n p.1.val (List.ofFn p.2)).getD i.val [])

/-- The parity-check matrix `H : Matrix (Fin (C.length n)) (Fin (C.blocks n * 2 ^ C.blockDepth n))
(R.Carrier n)` of `C` at security parameter `n`. -/
abbrev parityCheckMatrix (C : RegularRingCode R) (n : ℕ) :
    Matrix (Fin (C.length n)) (Fin (C.blocks n * 2 ^ C.blockDepth n)) (R.Carrier n) :=
  C.parityCheckMatrixAt n (C.blockDepth n)

/-- Word-level sparse syndrome `H *ᵥ regularSparseVec α uBase`, summing `C.column n j (offsets[j])
* weights[j]` across all `C.blocks n` blocks. -/
@[expose] def syndrome (C : RegularRingCode R) (n : ℕ) (offsets weights : List (List Bool)) :
    List (List Bool) :=
  let cols := (List.range (C.blocks n)).map fun j =>
    C.column n j (BitString.listRow (C.blockDepth n) 0 (offsets.getD j []))
  (List.range (C.length n)).map fun i =>
    R.wordSum n ((List.range (C.blocks n)).map fun j =>
      R.wordMul n
        (BitString.listRow (R.bitLen n) 0 ((cols.getD j []).getD i []))
        (BitString.listRow (R.bitLen n) 0 (weights.getD j [])))

/-- Word-level block compression `H *ᵥ packBlocks M` over `C.blocks n` blocks of `2 ^ C.blockDepth
n` ring-element words in `BitString.enumList` order. -/
@[expose] def mulVecBlocks (C : RegularRingCode R) (n : ℕ) (blocks : List (List (List Bool))) :
    List (List Bool) :=
  let xs := BitString.enumList (C.blockDepth n)
  let cols := (List.range (C.blocks n)).map fun j => xs.map fun x => C.column n j x
  (List.range (C.length n)).map fun i =>
    R.wordSum n ((List.range (C.blocks n)).map fun j =>
      let blk := blocks.getD j []
      let cblk := cols.getD j []
      R.wordSum n ((List.range xs.length).map fun r =>
        R.wordMul n
          (BitString.listRow (R.bitLen n) 0 ((cblk.getD r []).getD i []))
          (BitString.listRow (R.bitLen n) 0 (blk.getD r []))))

/-- `C.syndrome` agrees with `C.parityCheckMatrix n *ᵥ regularSparseVec α uBase`. -/
theorem syndrome_eq_mulVec_regularSparseVec (C : RegularRingCode R) (n : ℕ)
    (α : Fin (C.blocks n) → BitString (C.blockDepth n))
    (uBase : Fin (C.blocks n) → R.Carrier n) :
    C.syndrome n (List.ofFn fun j => List.ofFn (α j)) (R.encodeVec n uBase) =
      R.encodeVec n (C.parityCheckMatrix n *ᵥ regularSparseVec α uBase) := by
  apply List.ext_getElem (by simp [syndrome, BitRingFamily.encodeVec])
  intro i hi _
  simp only [syndrome, List.length_map, List.length_range] at hi
  simp only [syndrome, BitRingFamily.encodeVec, List.getElem_map, List.getElem_range,
    List.getElem_ofFn]
  rw [R.wordSum_map_range_eq n (C.blocks n) _
    (fun j => R.decodeElem n ((C.column n j.val (List.ofFn (α j))).getD i []) * uBase j)
    fun j => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range,
        List.getElem?_ofFn, j.isLt, ↓reduceDIte, Option.map_some, Option.getD_some,
        BitString.listRow_zero, BitString.ofList_ofFn, ← R.encodeElem_decodeElem_eq_listRow,
        R.decodeElem_encodeElem]
      exact R.wordMul_eq n _ _]
  congr 1
  simp only [Matrix.mulVec, dotProduct, parityCheckMatrix, parityCheckMatrixAt, regularSparseVec,
    packBlocks]
  rw [← Equiv.sum_comp (blockIndexEquiv (C.blocks n) (C.blockDepth n)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single (α j)]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `syndrome_eq_mulVec_regularSparseVec` at an explicit depth `d` equal to `C.blockDepth n`. -/
theorem syndrome_eq_mulVec_regularSparseVec_of_eq (C : RegularRingCode R) (n d : ℕ)
    (hd : C.blockDepth n = d) (α : Fin (C.blocks n) → BitString d)
    (uBase : Fin (C.blocks n) → R.Carrier n) :
    C.syndrome n (List.ofFn fun j => List.ofFn (α j)) (R.encodeVec n uBase) =
      R.encodeVec n (C.parityCheckMatrixAt n d *ᵥ regularSparseVec α uBase) := by
  subst hd; exact C.syndrome_eq_mulVec_regularSparseVec n α uBase

/-- `C.mulVecBlocks` agrees with `C.parityCheckMatrix n *ᵥ packBlocks M` on `enumList`-ordered
block encodings. -/
theorem mulVecBlocks_eq_mulVec_packBlocks (C : RegularRingCode R) (n : ℕ)
    (M : Fin (C.blocks n) → BitString (C.blockDepth n) → R.Carrier n) :
    C.mulVecBlocks n (List.ofFn fun j => R.encodeVec n fun r : Fin (2 ^ C.blockDepth n) =>
        M j ((BitString.equivFin (C.blockDepth n)).symm r)) =
      R.encodeVec n (C.parityCheckMatrix n *ᵥ packBlocks M) := by
  apply List.ext_getElem (by simp [mulVecBlocks, BitRingFamily.encodeVec])
  intro i hi _
  simp only [mulVecBlocks, List.length_map, List.length_range] at hi
  simp only [mulVecBlocks, BitRingFamily.encodeVec, List.getElem_map, List.getElem_range,
    List.getElem_ofFn, BitString.length_enumList]
  rw [R.wordSum_map_range_eq n (C.blocks n) _
    (fun j => ∑ r : Fin (2 ^ C.blockDepth n),
      let x := (BitString.equivFin (C.blockDepth n)).symm r
      R.decodeElem n ((C.column n j.val (List.ofFn x)).getD i []) * M j x)
    fun j => R.wordSum_map_range_eq n (2 ^ C.blockDepth n) _ _ fun r => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range,
        List.getElem?_ofFn, j.isLt, r.isLt, ↓reduceDIte, Option.map_some, Option.getD_some,
        BitString.enumList_eq_ofFn, ← R.encodeElem_decodeElem_eq_listRow,
        R.decodeElem_encodeElem]
      exact R.wordMul_eq n _ _]
  congr 1
  simp only [Matrix.mulVec, dotProduct, parityCheckMatrix, parityCheckMatrixAt, packBlocks]
  rw [← Equiv.sum_comp (blockIndexEquiv (C.blocks n) (C.blockDepth n)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp (BitString.equivFin (C.blockDepth n)).symm]
  exact Finset.sum_congr rfl fun r _ => by simp

/-- `mulVecBlocks_eq_mulVec_packBlocks` at an explicit depth `d` equal to `C.blockDepth n`. -/
theorem mulVecBlocks_eq_mulVec_packBlocks_of_eq (C : RegularRingCode R) (n d : ℕ)
    (hd : C.blockDepth n = d) (M : Fin (C.blocks n) → BitString d → R.Carrier n) :
    C.mulVecBlocks n (List.ofFn fun j => R.encodeVec n fun r : Fin (2 ^ d) =>
        M j ((BitString.equivFin d).symm r)) =
      R.encodeVec n (C.parityCheckMatrixAt n d *ᵥ packBlocks M) := by
  subst hd; exact C.mulVecBlocks_eq_mulVec_packBlocks n M

/-- `C.syndrome` on arbitrary raw word lists agrees with `C.parityCheckMatrixAt n d *ᵥ
regularSparseVec` on the decoded offsets and weights. -/
theorem syndrome_of_raw_eq (C : RegularRingCode R) (n d : ℕ) (hd : C.blockDepth n = d)
    (αs weights : List (List Bool)) :
    C.syndrome n αs weights =
      R.encodeVec n (C.parityCheckMatrixAt n d *ᵥ
        regularSparseVec (fun i : Fin (C.blocks n) => BitString.ofList d (αs.getD i.val []))
          (R.decodeVec n (C.blocks n) weights)) := by
  rw [← C.syndrome_eq_mulVec_regularSparseVec_of_eq n d hd]
  simp only [syndrome]
  refine List.map_congr_left fun i _ => congrArg (R.wordSum n) (List.map_congr_left fun j hj => ?_)
  have hjl : j < C.blocks n := List.mem_range.mp hj
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, hjl,
    Option.map_some, Option.getD_some, BitRingFamily.encodeVec, List.getElem?_ofFn, ↓reduceDIte,
    R.encodeElem_decodeElem_eq_listRow, BitRingFamily.decodeVec, hd, BitString.listRow_zero,
    BitString.ofList_ofFn]

private structure SyndromeRowCtx where
  param : ℕ
  cols : List (List (List Bool))
  weights : List (List Bool)
  deriving DecidableEq

private enc_structure encSyndromeRowCtx : SyndromeRowCtx where
  param : encUnary, cols : (encList (encList encBits)), weights : (encList encBits)

private structure MulVecCtx where
  param : ℕ
  xsLen : ℕ
  cols : List (List (List (List Bool)))
  blocks : List (List (List Bool))
  deriving DecidableEq

private enc_structure encMulVecCtx : MulVecCtx where
  param : encUnary, xsLen : encUnary,
  cols : (encList (encList (encList encBits))), blocks : (encList (encList encBits))

/-- `C.syndrome` is polynomial-time computable when `C` is efficient. -/
theorem poly_syndrome {C : RegularRingCode R} (hC : C.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {param : α → ℕ} {offsets weights : α → List (List Bool)}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hoff : ComputableInPolyTime offsets encIn (encList encBits))
    (hw : ComputableInPolyTime weights encIn (encList encBits)) :
    ComputableInPolyTime (fun a => C.syndrome (param a) (offsets a) (weights a))
      encIn (encList encBits) := by
  have _ := hC.ring.bitLen
  have _ := hC.blocks; have _ := hC.blockDepth; have _ := hC.length; have _ := hC.column
  have hcols : ComputableInPolyTime (fun a => (List.range (C.blocks (param a))).map fun j =>
      C.column (param a) j (BitString.listRow (C.blockDepth (param a)) 0
        ((offsets a).getD j []))) encIn (encList (encList encBits)) :=
    ComputableInPolyTime.mapWithInput (by polytime)
      (by polytime : ComputableInPolyTime (fun p : α × ℕ =>
        C.column (param p.1) p.2 (BitString.listRow (C.blockDepth (param p.1)) 0
          ((offsets p.1).getD p.2 []))) (encProd encIn encUnary) (encList encBits))
  let eI := encProd encSyndromeRowCtx encUnary
  let eIJ := encProd eI encUnary
  have hn : ComputableInPolyTime (fun q : (SyndromeRowCtx × ℕ) × ℕ => q.1.1.param) eIJ encUnary :=
    by polytime
  have hc : ComputableInPolyTime (fun q : (SyndromeRowCtx × ℕ) × ℕ =>
      BitString.listRow (R.bitLen q.1.1.param) 0 ((q.1.1.cols.getD q.2 []).getD q.1.2 []))
      eIJ encBits := by polytime
  have hwt : ComputableInPolyTime (fun q : (SyndromeRowCtx × ℕ) × ℕ =>
      BitString.listRow (R.bitLen q.1.1.param) 0 (q.1.1.weights.getD q.2 [])) eIJ encBits := by
    polytime
  have hterm : ComputableInPolyTime (fun q : (SyndromeRowCtx × ℕ) × ℕ =>
      R.wordMul q.1.1.param
        (BitString.listRow (R.bitLen q.1.1.param) 0 ((q.1.1.cols.getD q.2 []).getD q.1.2 []))
        (BitString.listRow (R.bitLen q.1.1.param) 0 (q.1.1.weights.getD q.2 [])))
      (encProd eI encUnary) encBits :=
    hC.ring.wordMul.comp ((hn.prod hc).prod hwt)
  have hrow := BitRingFamily.poly_wordSum hC.ring (encIn := eI)
    (param := fun p => p.1.param) (by polytime)
    (ComputableInPolyTime.mapWithInput (list := fun p => List.range (C.blocks p.1.param))
      (f := fun p j => R.wordMul p.1.param
        (BitString.listRow (R.bitLen p.1.param) 0 ((p.1.cols.getD j []).getD p.2 []))
        (BitString.listRow (R.bitLen p.1.param) 0 (p.1.weights.getD j [])))
      (by polytime) hterm)
  have hmap : ComputableInPolyTime (fun c : SyndromeRowCtx =>
      (List.range (C.length c.param)).map fun i =>
        R.wordSum c.param ((List.range (C.blocks c.param)).map fun j =>
          R.wordMul c.param
            (BitString.listRow (R.bitLen c.param) 0 ((c.cols.getD j []).getD i []))
            (BitString.listRow (R.bitLen c.param) 0 (c.weights.getD j []))))
      encSyndromeRowCtx (encList encBits) :=
    ComputableInPolyTime.mapWithInput
      (by polytime : ComputableInPolyTime (fun c : SyndromeRowCtx => List.range (C.length c.param))
        encSyndromeRowCtx (encList encUnary)) hrow
  exact hmap.comp (encSyndromeRowCtx_mk_polyTime hparam hcols hw)

/-- `C.mulVecBlocks` is polynomial-time computable when `C` is efficient. -/
theorem poly_mulVecBlocks {C : RegularRingCode R} (hC : C.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {param : α → ℕ} {blocks : α → List (List (List Bool))}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hblks : ComputableInPolyTime blocks encIn (encList (encList encBits))) :
    ComputableInPolyTime (fun a => C.mulVecBlocks (param a) (blocks a))
      encIn (encList encBits) := by
  have _ := hC.ring.bitLen
  have _ := hC.ring.wordMul
  have _ := hC.blocks
  have _ := hC.blockDepth
  have _ := hC.length
  have _ := hC.column
  have hp : PolyBounded (fun a => (encIn a).length) param := by
    simpa only [encUnary_apply, List.length_replicate] using hparam.polyBounded_length
  have hxs : ComputableInPolyTime (fun a => BitString.enumList (C.blockDepth (param a)))
      encIn (encList encBits) :=
    ComputableInPolyTime.bitsEnumList_of_polyBounded (by polytime)
      ((PolyBounded.of_polynomiallyBounded_comp hC.twoPowD hp).mono fun _ => le_rfl)
  have hcols : ComputableInPolyTime (fun a => (List.range (C.blocks (param a))).map fun j =>
      (BitString.enumList (C.blockDepth (param a))).map fun x => C.column (param a) j x)
      encIn (encList (encList (encList encBits))) :=
    ComputableInPolyTime.mapWithInput (by polytime)
      (ComputableInPolyTime.mapWithInput (by polytime) (by polytime))
  let eI := encProd encMulVecCtx encUnary
  let eIJ := encProd eI encUnary
  let term (q : (MulVecCtx × ℕ) × ℕ) (r : ℕ) :=
    R.wordMul q.1.1.param
      (BitString.listRow (R.bitLen q.1.1.param) 0
        (((q.1.1.cols.getD q.2 []).getD r []).getD q.1.2 []))
      (BitString.listRow (R.bitLen q.1.1.param) 0 ((q.1.1.blocks.getD q.2 []).getD r []))
  have hterm : ComputableInPolyTime (fun p => term p.1 p.2) (encProd eIJ encUnary) encBits := by
    refine hC.ring.wordMul.comp (.prod (.prod ?_ ?_) ?_) <;> polytime
  let blk (p : MulVecCtx × ℕ) (j : ℕ) :=
    R.wordSum p.1.param ((List.range p.1.xsLen).map (term (p, j)))
  have hblk : ComputableInPolyTime (fun q => blk q.1 q.2) eIJ encBits :=
    BitRingFamily.poly_wordSum hC.ring (by polytime)
      (ComputableInPolyTime.mapWithInput (list := fun q => List.range q.1.1.xsLen)
        (by polytime) hterm)
  let row (c : MulVecCtx) (i : ℕ) :=
    R.wordSum c.param ((List.range (C.blocks c.param)).map (blk (c, i)))
  have hrow : ComputableInPolyTime (fun p => row p.1 p.2) eI encBits :=
    BitRingFamily.poly_wordSum hC.ring (by polytime)
      (ComputableInPolyTime.mapWithInput (list := fun p => List.range (C.blocks p.1.param))
        (by polytime) hblk)
  have hmap := ComputableInPolyTime.mapWithInput
    (list := fun c : MulVecCtx => List.range (C.length c.param)) (by polytime) hrow
  exact hmap.comp (encMulVecCtx_mk_polyTime hparam (by polytime) hcols hblks)

/-- Sample a regular-noise ring dual-LPN syndrome in word form. -/
@[expose] noncomputable def syndromeSample (C : RegularRingCode R) (n : ℕ) :
    ProbComp (List (List Bool)) := do
  let offsets ← (List.range (C.blocks n)).mapM fun _ => BitString.sampleList (C.blockDepth n)
  let weights ← (List.range (C.blocks n)).mapM fun _ => BitString.sampleList (R.bitLen n)
  return C.syndrome n offsets weights

/-- Sample a uniform length-`C.length n` ring vector in word form. -/
@[expose] noncomputable def uniformSample (C : RegularRingCode R) (n : ℕ) :
    ProbComp (List (List Bool)) :=
  (List.range (C.length n)).mapM fun _ => BitString.sampleList (R.bitLen n)

/-- Real distinguishing game for regular-noise dual LPN over a `BitRingFamily`. -/
@[expose] noncomputable def ringDualLPNRealGame (C : RegularRingCode R)
    (D : ℕ → List (List Bool) → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval (C.syndromeSample n >>= D n)

/-- Ideal distinguishing game for regular-noise dual LPN over a `BitRingFamily`. -/
@[expose] noncomputable def ringDualLPNIdealGame (C : RegularRingCode R)
    (D : ℕ → List (List Bool) → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval (C.uniformSample n >>= D n)

/-- **Dual LPN with regular noise over a finite ring** ([BoyleCouteauGilboaIshaiKohlScholl2019],
Definition 7 (`(D, C, R)-dual-LPN`), §3.3, p. 16, and Remark 9, §3.3, p. 16, in the full version
`hal-03373123v1`): the syndrome `H *ᵥ e` of a regular `C.blocks n`-block noise vector with block
length `2 ^ C.blockDepth n` and independent uniform ring weights in `R.Carrier n` is
computationally indistinguishable from a uniform length-`C.length n` ring vector against uniform
strict-PPT distinguishers reading `encRingVecInput`.

Deviations from [BoyleCouteauGilboaIshaiKohlScholl2019] Definition 7 and Remark 9: the code is a
fixed public family given by `C.column` in place of a sampled parity-check matrix `H ← C⊥` passed
to the distinguisher; the noise is regular over the dyadic `BitRingFamily` `R` with power-of-two
block length `2 ^ C.blockDepth n` and independent uniform ring weights in `R.Carrier n` (allowing
zero weights, matching `ProbComp.uniform (Fin t → R.Carrier n)`); no rank guard is imposed
(Remark 8: deficient rank falsifies the assumption rather than making it vacuous); and
adversaries are uniform strict-PPT machines without advice. Ring-valued uniform-block-weight
counterpart of `RegularCode.DualLPN` over an arbitrary dyadic `BitRingFamily` `R` (drawing
independent uniform ring weights in `R.Carrier n`, including `0`; at `R = 𝔽₂`, this allows zero
blocks rather than fixing weight `1` per block, so it does not specialize to
`RegularCode.DualLPN`). -/
@[expose] def RingDualLPN (C : RegularRingCode R) : Prop :=
  Game.Indistinguishable C.ringDualLPNRealGame C.ringDualLPNIdealGame
    (fun D => IsPPTOn encRingVecInput encBool fun p => D p.1 p.2)

/-- Exact bridge equating concrete `ringDualLPNReal`/`ringDualLPNIdeal` advantage on
`C.parityCheckMatrix n` with
`Game.advantage (C.ringDualLPNRealGame D n) (C.ringDualLPNIdealGame D n)`. -/
theorem ringDualLPN_bridge_advantage (C : RegularRingCode R)
    (D : ℕ → List (List Bool) → ProbComp Bool) (n : ℕ) :
    Game.advantage
        (ringDualLPNReal (C.parityCheckMatrix n)
          (ProbComp.uniform (Fin (C.blocks n) → R.Carrier n))
          (fun u => D n (R.encodeVec n u)))
        (ringDualLPNIdeal (C.length n) (fun u => D n (R.encodeVec n u))) =
      Game.advantage (C.ringDualLPNRealGame D n) (C.ringDualLPNIdealGame D n) := by
  have hreal :
      ringDualLPNReal (C.parityCheckMatrix n) (ProbComp.uniform (Fin (C.blocks n) → R.Carrier n))
          (fun u => D n (R.encodeVec n u)) =
        C.ringDualLPNRealGame D n := by
    simp only [ringDualLPNReal, ringDualLPNRealGame, syndromeSample, pmf_norm,
      eval_sampleAlphas_eq, R.eval_sampleVec_eq_uniform, PMF.bind_map, Function.comp_def,
      C.syndrome_eq_mulVec_regularSparseVec]
  have hideal :
      ringDualLPNIdeal (C.length n) (fun u => D n (R.encodeVec n u)) =
        C.ringDualLPNIdealGame D n := by
    simp only [ringDualLPNIdeal, ringDualLPNIdealGame, uniformSample, ProbComp.eval_bind,
      R.eval_sampleVec_eq_uniform, PMF.bind_map, Function.comp_def]
  rw [hreal, hideal]

/-- Depth-equality bridge for concrete `ringDualLPNReal`/`ringDualLPNIdeal` advantage on
`C.parityCheckMatrixAt n d`. -/
theorem ringDualLPN_bridge_advantage_of_eq (C : RegularRingCode R)
    (D : ℕ → List (List Bool) → ProbComp Bool) (n d : ℕ) (hd : C.blockDepth n = d) :
    Game.advantage
        (ringDualLPNReal (C.parityCheckMatrixAt n d)
          (ProbComp.uniform (Fin (C.blocks n) → R.Carrier n))
          (fun u => D n (R.encodeVec n u)))
        (ringDualLPNIdeal (C.length n) (fun u => D n (R.encodeVec n u))) =
      Game.advantage (C.ringDualLPNRealGame D n) (C.ringDualLPNIdealGame D n) := by
  subst hd; exact C.ringDualLPN_bridge_advantage D n

end RegularRingCode

end RegularRingCodeSection

/-! ## 2. Executable SPVOLE Family, Single-Tree Execution, and Multi-Tree Sampler -/

section ExecSPVOLE

/-- Uniform asymptotic interactive SPVOLE family equipped with an executable Base-OT family
(`ExecBaseOTFamily`) so multi-layer reductions can execute real SPVOLE trees in strict PPT. -/
structure ExecSPVOLEFamily where
  /-- Growing dyadic commutative ring family. -/
  R : BitRingFamily
  /-- Exact bit-width alignment `R.bitLen n = n` with `n`-bit GGM leaves. -/
  hbitLen : ∀ n, R.bitLen n = n
  /-- Word-level length-doubling generator. -/
  generator : List Bool → List Bool
  /-- Output length schedule of `generator`. -/
  genLen : ℕ → ℕ
  /-- `generator` outputs exact length `genLen s.length`. -/
  hgenLen : ∀ s, (generator s).length = genLen s.length
  /-- `generator` produces at least `2 * n` output bits on `n`-bit seeds. -/
  hdouble : ∀ n, 2 * n ≤ genLen n
  /-- Growing-batch executable Base-OT family over `BitString n`. -/
  otFam : ExecBaseOTFamily (fun n => BitString n) id (fun _ => Equiv.refl _)

/-- GGM tree depth schedule `F.otFam.d`. -/
abbrev ExecSPVOLEFamily.d (F : ExecSPVOLEFamily) : ℕ → ℕ := F.otFam.d

/-- Project an `ExecSPVOLEFamily` to its underlying `SPVOLEFamily`. -/
abbrev ExecSPVOLEFamily.toSPVOLEFamily (F : ExecSPVOLEFamily) : SPVOLEFamily where
  R := F.R
  hbitLen := F.hbitLen
  generator := F.generator
  genLen := F.genLen
  hgenLen := F.hgenLen
  hdouble := F.hdouble
  otFam := F.otFam.toBaseOTFamily

/-- Uniform strict-PPT efficiency bundle for an `ExecSPVOLEFamily`. -/
structure ExecSPVOLEFamily.IsEfficient (F : ExecSPVOLEFamily) : Prop where
  /-- Underlying `SPVOLEFamily` is efficient. -/
  toSPVOLE : F.toSPVOLEFamily.IsEfficient
  /-- Underlying `ExecBaseOTFamily.wordExec` is uniform strict-PPT. -/
  wordExec : IsPPTOn encWordBaseOTExecInput encWordBaseOTExecResult fun p =>
    F.otFam.wordExec p.1 p.2.1 p.2.2

/-- Word-encoded execution output of a single interactive SPVOLE tree. -/
@[ext] structure WordSPVOLEExecOut where
  /-- Receiver's output tag vector `w`. -/
  w : List (List Bool)
  /-- Corrupted VOLE-Receiver view. -/
  receiverView : WordSPVOLEReceiverView
  /-- Sender's output mask vector `v`. -/
  v : List (List Bool)
  /-- Corrupted VOLE-Sender view. -/
  senderView : WordSPVOLESenderView
  deriving DecidableEq

/-- Framed encoding of `WordSPVOLEExecOut` in field order `w, receiverView, v, senderView`. -/
enc_structure encWordSPVOLEExecOut : WordSPVOLEExecOut where
  w : (encList encBits), receiverView : encWordSPVOLEReceiverView,
  v : (encList encBits), senderView : encWordSPVOLESenderView

/-- Framed encoding of `(1ⁿ, wBase, α, uBase, vBase)` for `wordSpvoleExec`. -/
abbrev encSPVOLEExecInput : ℕ × List Bool × List Bool × List Bool × List Bool ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd encBits (encProd encBits encBits)))

/-- Typed Layer-1 output passed into the `t`-tree SPVOLE compression layer. -/
@[ext] structure Layer1Out (F Aux : Type) (t : ℕ) where
  /-- Auxiliary Layer-1 state or view preserved across Layer-2 hybrids. -/
  aux : Aux
  /-- Global VOLE key `Δ`. -/
  delta : F
  /-- Base-VOLE sender vector `uBase`. -/
  uBase : Fin t → F
  /-- Base-VOLE sender mask vector `vBase`. -/
  vBase : Fin t → F
  /-- Base-VOLE receiver tag vector `wBase`. -/
  wBase : Fin t → F

/-- Word-encoded Layer-1 output passed into word-level multi-tree SPVOLE hybrids. -/
@[ext] structure WordLayer1Out where
  /-- Encoded auxiliary Layer-1 state or view. -/
  aux : List Bool
  /-- Encoded global VOLE key `Δ`. -/
  delta : List Bool
  /-- Encoded base-VOLE sender vector `uBase`. -/
  uBase : List (List Bool)
  /-- Encoded base-VOLE sender mask vector `vBase`. -/
  vBase : List (List Bool)
  /-- Encoded base-VOLE receiver tag vector `wBase`. -/
  wBase : List (List Bool)
  deriving DecidableEq

/-- Framed encoding and total polynomial-time decoder for `WordLayer1Out`. -/
dec_structure encWordLayer1Out decWordLayer1Out : WordLayer1Out where
  aux : Decoder.bits, delta : Decoder.bits, uBase : (Decoder.list Decoder.bits),
  vBase : (Decoder.list Decoder.bits), wBase : (Decoder.list Decoder.bits)

/-- Encode a typed `Layer1Out` into `WordLayer1Out` using `encAux`. -/
@[expose] def encodeLayer1Out (R : BitRingFamily) (n : ℕ) {Aux : Type} {t : ℕ}
    (encAux : Aux → List Bool) (l1 : Layer1Out (R.Carrier n) Aux t) : WordLayer1Out :=
  ⟨encAux l1.aux, R.encodeElem n l1.delta, R.encodeVec n l1.uBase, R.encodeVec n l1.vBase,
    R.encodeVec n l1.wBase⟩

/-- Auxiliary state packed inside `WordSampledOTInput.aux` for multi-tree Layer-2 OT2 hybrids. -/
@[ext] structure MultiTreeOTAux where
  /-- Hybrid tree index `j`. -/
  slot : ℕ
  /-- Word-encoded Layer-1 output. -/
  layer1 : WordLayer1Out
  /-- All `t` punctured-index words. -/
  alphas : List (List Bool)
  /-- Root seed `s` for slot `j`. -/
  rootSeed : List Bool
  deriving DecidableEq

/-- Framed encoding and total polynomial-time decoder for `MultiTreeOTAux`. -/
dec_structure encMultiTreeOTAux decMultiTreeOTAux : MultiTreeOTAux where
  slot : Decoder.unary, layer1 : decWordLayer1Out,
  alphas : (Decoder.list Decoder.bits), rootSeed : Decoder.bits

/-- Framed encoding of `(1ⁿ, aux, corr, spvoleViews)` for multi-tree corrupted-sender
distinguishers. -/
abbrev encMultiTreeSenderInput :
    ℕ × List Bool × WordVOLECorr × List WordSPVOLESenderView ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd encWordVOLECorr (encList encWordSPVOLESenderView)))

/-- Framed encoding of `(1ⁿ, aux, corr, spvoleViews)` for multi-tree corrupted-receiver
distinguishers. -/
abbrev encMultiTreeRecvInput :
    ℕ × List Bool × WordVOLECorr × List WordSPVOLEReceiverView ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd encWordVOLECorr (encList encWordSPVOLEReceiverView)))

namespace ExecSPVOLEFamily

/-- Encode a typed `SPVOLEExecOut` into `WordSPVOLEExecOut`. -/
@[expose] def encodeExecOut (F : ExecSPVOLEFamily) (n : ℕ)
    (out : SPVOLEExecOut n (F.d n) (F.R.Carrier n) (List Bool) (List Bool)) : WordSPVOLEExecOut :=
  ⟨F.toSPVOLEFamily.encodeFieldVec n out.w, F.toSPVOLEFamily.encodeReceiverView n out.receiverView,
    F.toSPVOLEFamily.encodeFieldVec n out.v, F.toSPVOLEFamily.encodeSenderView n out.senderView⟩

/-- Word-level interactive SPVOLE execution matching `spvoleExec`. -/
noncomputable def wordSpvoleExec (F : ExecSPVOLEFamily) (n : ℕ)
    (wBase α uBase vBase : List Bool) : ProbComp WordSPVOLEExecOut := do
  let S := F.toSPVOLEFamily
  let s ← BitString.sampleList n
  let αC := BitString.listRow (F.d n) 0 α
  let otRes ← F.otFam.wordExec n (S.wordLevelSums n s) (αC.map Bool.not)
  let w := S.wordTreeLeaves n s
  let wBaseC := BitString.listRow (F.R.bitLen n) 0 wBase
  let uBaseC := BitString.listRow (F.R.bitLen n) 0 uBase
  let vBaseC := BitString.listRow (F.R.bitLen n) 0 vBase
  let msgSum := F.R.wordSub n wBaseC (F.R.wordSum n w)
  let chC := S.otFam.wordCanonMsgs n otRes.chosen
  let v := S.wordSenderOut n vBaseC αC chC msgSum
  return ⟨w, ⟨s, wBaseC, otRes.trS⟩, v, ⟨αC, uBaseC, vBaseC, chC, otRes.trR, msgSum, v⟩⟩

/-- Distributional agreement of `F.wordSpvoleExec` with `spvoleExec`. -/
theorem eval_wordSpvoleExec_eq (F : ExecSPVOLEFamily) (n : ℕ)
    (wBase α uBase vBase : List Bool) :
    ProbComp.eval (F.wordSpvoleExec n wBase α uBase vBase) =
      (ProbComp.eval (spvoleExec (F.toSPVOLEFamily.fixedGen n) (F.toSPVOLEFamily.leafEquiv n)
        (F.otFam.ot n) (F.R.decodeElem n wBase) (BitString.ofList (F.d n) α)
        (F.R.decodeElem n uBase) (F.R.decodeElem n vBase))).map (F.encodeExecOut n) := by
  let S := F.toSPVOLEFamily
  unfold wordSpvoleExec spvoleExec
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
    BitString.uniformList, ProbComp.eval_uniform]
  rw [PMF.bind_map, PMF.map_bind (p := PMF.uniformOfFintype (BitString n))]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  dsimp only [Function.comp_def]
  have hα : BitString.listRow (F.d n) 0 α = List.ofFn (BitString.ofList (F.d n) α) :=
    BitString.listRow_zero (F.d n) α
  have hnot : (List.ofFn (BitString.ofList (F.d n) α)).map Bool.not =
      List.ofFn (fun l => !(BitString.ofList (F.d n) α l)) := by rw [List.map_ofFn]; rfl
  rw [hα, hnot, S.wordLevelSums_eq n s, BaseOTFamily.encodePairs]
  simp only [Equiv.refl_apply]
  have hOT := F.otFam.eval_wordExec_eq n (spvoleLevelSums (S.fixedGen n) (F.d n) s)
    (fun l => !(BitString.ofList (F.d n) α l))
  simp only [Equiv.refl_apply] at hOT
  rw [hOT, PMF.bind_map, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun otRes => ?_)
  dsimp only [Function.comp_def]
  have hch : F.otFam.wordCanonMsgs n (List.ofFn fun i => List.ofFn (otRes.chosen i)) =
      List.ofFn fun i => List.ofFn (otRes.chosen i) := by
    rw [F.otFam.toBaseOTFamily.wordCanonMsgs_eq]
    have hdec : F.otFam.toBaseOTFamily.decodeMsgs n
        (List.ofFn fun i => List.ofFn (otRes.chosen i)) = otRes.chosen := by
      simpa only [Equiv.refl_apply] using F.otFam.toBaseOTFamily.decodeMsgs_ofFn n otRes.chosen
    simp [hdec]
  simp only [PMF.pure_map, encodeExecOut, SPVOLEFamily.encodeReceiverView,
    SPVOLEFamily.encodeSenderView, ← F.R.encodeElem_decodeElem_eq_listRow,
    F.toSPVOLEFamily.wordTreeLeaves_eq n s, F.toSPVOLEFamily.wordSum_encodeFieldVec n,
    F.R.wordSub_eq, hch, F.toSPVOLEFamily.wordSenderOut_eq]

/-- Uniform strict-PPT certificate for `F.wordSpvoleExec`. -/
theorem isPPTOn_wordSpvoleExec {F : ExecSPVOLEFamily} (hF : F.IsEfficient) :
    IsPPTOn encSPVOLEExecInput encWordSPVOLEExecOut fun p =>
      F.wordSpvoleExec p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  let S := F.toSPVOLEFamily
  have _ := hF.toSPVOLE.ot.d; have _ := hF.toSPVOLE.ring.bitLen
  have _ := hF.toSPVOLE.ring.wordAdd; have _ := hF.toSPVOLE.ring.wordNeg
  let e1 := encProd encSPVOLEExecInput encBits
  let e2 := encProd e1 encWordBaseOTExecResult
  have hs : IsPPTOn encSPVOLEExecInput encBits fun p => BitString.sampleList p.1 := by realize_ppt
  have hls := SPVOLEFamily.poly_wordLevelSums hF.toSPVOLE (encIn := e1) (param := fun p => p.1.1)
    (seed := fun p => p.2) (by polytime) (by polytime)
  have hot : IsPPTOn e1 encWordBaseOTExecResult fun p =>
      F.otFam.wordExec p.1.1 (S.wordLevelSums p.1.1 p.2)
        ((BitString.listRow (F.d p.1.1) 0 p.1.2.2.1).map Bool.not) :=
    hF.wordExec.preprocess
      ((by polytime : ComputableInPolyTime (fun p : (ℕ × List Bool × List Bool × List Bool ×
          List Bool) × List Bool => p.1.1) e1 encUnary).prod (hls.prod (by polytime)))
  have hn : ComputableInPolyTime (fun q : ((ℕ × List Bool × List Bool × List Bool × List Bool) ×
      List Bool) × WordBaseOTExecResult => q.1.1.1) e2 encUnary := by polytime
  have hw := SPVOLEFamily.poly_wordTreeLeaves hF.toSPVOLE hn
    (seed := fun q => q.1.2) (by polytime)
  have hsum := BitRingFamily.poly_wordSum hF.toSPVOLE.ring hn hw
  have hwB : ComputableInPolyTime (fun q : ((ℕ × List Bool × List Bool × List Bool × List Bool) ×
      List Bool) × WordBaseOTExecResult => BitString.listRow (F.R.bitLen q.1.1.1) 0 q.1.1.2.1)
      e2 encBits := by polytime
  have hmsg : ComputableInPolyTime (fun q : ((ℕ × List Bool × List Bool × List Bool × List Bool) ×
      List Bool) × WordBaseOTExecResult =>
      F.R.wordSub q.1.1.1 (BitString.listRow (F.R.bitLen q.1.1.1) 0 q.1.1.2.1)
        (F.R.wordSum q.1.1.1 (S.wordTreeLeaves q.1.1.1 q.1.2))) e2 encBits :=
    hF.toSPVOLE.ring.wordAdd.comp
      ((hn.prod hwB).prod (hF.toSPVOLE.ring.wordNeg.comp (hn.prod hsum)))
  have hs2 : ComputableInPolyTime (fun q : ((ℕ × List Bool × List Bool × List Bool × List Bool) ×
      List Bool) × WordBaseOTExecResult => q.1.2) e2 encBits := by polytime
  have huB : ComputableInPolyTime (fun q : ((ℕ × List Bool × List Bool × List Bool × List Bool) ×
      List Bool) × WordBaseOTExecResult =>
      BitString.listRow (F.R.bitLen q.1.1.1) 0 q.1.1.2.2.2.1) e2 encBits := by polytime
  have hvB : ComputableInPolyTime (fun q : ((ℕ × List Bool × List Bool × List Bool × List Bool) ×
      List Bool) × WordBaseOTExecResult =>
      BitString.listRow (F.R.bitLen q.1.1.1) 0 q.1.1.2.2.2.2) e2 encBits := by polytime
  have hα : ComputableInPolyTime (fun q : ((ℕ × List Bool × List Bool × List Bool × List Bool) ×
      List Bool) × WordBaseOTExecResult =>
      BitString.listRow (F.d q.1.1.1) 0 q.1.1.2.2.1) e2 encBits := by polytime
  have htrS : ComputableInPolyTime (fun q : ((ℕ × List Bool × List Bool × List Bool × List Bool) ×
      List Bool) × WordBaseOTExecResult => q.2.trS) e2 encBits := by polytime
  have htrR : ComputableInPolyTime (fun q : ((ℕ × List Bool × List Bool × List Bool × List Bool) ×
      List Bool) × WordBaseOTExecResult => q.2.trR) e2 encBits := by polytime
  have hch := BaseOTFamily.poly_wordCanonMsgs hF.toSPVOLE.ot hn
    (ws := fun q => q.2.chosen) (by polytime)
  have hv := SPVOLEFamily.poly_wordSenderOut hF.toSPVOLE hn hvB hα hch hmsg
  have hmk := encWordSPVOLEExecOut_mk_polyTime hw
    (encWordSPVOLEReceiverView_mk_polyTime hs2 hwB htrS) hv
    (encWordSPVOLESenderView_mk_polyTime hα huB hvB hch htrR hmsg hv)
  exact hs.bind_pair (hot.map_pair hmk)

/-- Shared PPT sampled-input OT2 sampler across `C.blocks n` SPVOLE trees. -/
@[expose] noncomputable def multiTreeOTSample (F : ExecSPVOLEFamily) (C : RegularRingCode F.R)
    (wordLayer1 : ℕ → ProbComp WordLayer1Out) (n : ℕ) : ProbComp WordSampledOTInput := do
  let j? ← ProbComp.sampleUniformInterval (C.blocks n) n
  match j? with
  | none => return ⟨(encSilentOption encMultiTreeOTAux) none, [], []⟩
  | some j =>
    if j < C.blocks n then
      let S := F.toSPVOLEFamily
      let l1 ← wordLayer1 n
      let αs ← (List.range (C.blocks n)).mapM fun _ => BitString.sampleList (F.d n)
      let s ← BitString.sampleList n
      let αj := BitString.listRow (F.d n) 0 (αs.getD j [])
      return ⟨(encSilentOption encMultiTreeOTAux) (some ⟨j, l1, αs, s⟩),
        S.wordLevelSums n s, αj.map Bool.not⟩
    else return ⟨(encSilentOption encMultiTreeOTAux) none, [], []⟩

/-- Uniform strict-PPT certificate for `F.multiTreeOTSample`. -/
theorem isPPTOn_multiTreeOTSample {F : ExecSPVOLEFamily} {C : RegularRingCode F.R}
    (hF : F.IsEfficient) (hC : C.IsEfficient) {wordLayer1 : ℕ → ProbComp WordLayer1Out}
    (hL1 : IsPPTOn encUnary encWordLayer1Out wordLayer1) :
    IsPPTOn encUnary encWordSampledOTInput (F.multiTreeOTSample C wordLayer1) := by
  let S := F.toSPVOLEFamily
  have _ := hC.blocks; have _ := hF.toSPVOLE.ot.d
  let eJ := encProd encUnary encUnary
  let eL1 := encProd eJ encWordLayer1Out
  let eA := encProd eL1 (encList encBits)
  let eS := encProd eA encBits
  have hαs : IsPPTOn eL1 (encList encBits) fun p =>
      (List.range (C.blocks p.1.1)).mapM fun _ => BitString.sampleList (F.d p.1.1) :=
    (by realize_ppt : IsPPTOn (encProd eL1 encUnary) encBits fun p =>
      BitString.sampleList (F.d p.1.1.1)).mapMWith (by polytime)
  have hs : IsPPTOn eA encBits fun p => BitString.sampleList p.1.1.1 := by realize_ppt
  have hls := SPVOLEFamily.poly_wordLevelSums hF.toSPVOLE (encIn := eS)
    (param := fun p => p.1.1.1.1) (seed := fun p => p.2) (by polytime) (by polytime)
  have hmk : ComputableInPolyTime (fun p : (((ℕ × ℕ) × WordLayer1Out) × List (List Bool)) ×
      List Bool => WordSampledOTInput.mk
        ((encSilentOption encMultiTreeOTAux) (some ⟨p.1.1.1.2, p.1.1.2, p.1.2, p.2⟩))
        (S.wordLevelSums p.1.1.1.1 p.2)
        ((BitString.listRow (F.d p.1.1.1.1) 0 (p.1.2.getD p.1.1.1.2 [])).map Bool.not))
      eS encWordSampledOTInput :=
    encWordSampledOTInput_mk_polyTime (by polytime) hls (by polytime)
  have _ := (hL1.preprocess (.fst _ _)).bind_pair (hαs.bind_pair (hs.map_pair hmk))
  realize_ppt [multiTreeOTSample]

/-- Word-level honest SPVOLE share adjustment (`uBase * Δ + vec` when `isAdd`, else
`vec - uBase * Δ`, applied at coordinate `α`). -/
@[expose] def wordHonestShare (S : SPVOLEFamily) (isAdd : Bool) (n : ℕ)
    (Δ α uBase : List Bool) (vec : List (List Bool)) : List (List Bool) :=
  let αC := BitString.listRow (S.d n) 0 α
  let uΔ := S.R.wordMul n (BitString.listRow (S.R.bitLen n) 0 uBase)
    (BitString.listRow (S.R.bitLen n) 0 Δ)
  (BitString.enumList (S.d n)).zipIdx.map fun (x, r) =>
    let vr := BitString.listRow (S.R.bitLen n) 0 (vec.getD r [])
    if x == αC then if isAdd then S.R.wordAdd n uΔ vr else S.R.wordSub n vr uΔ else vr

/-- Agreement of `wordHonestShare` with the mathematical honest SPVOLE share adjustment. -/
theorem wordHonestShare_eq (S : SPVOLEFamily) (isAdd : Bool) (n : ℕ)
    (Δ uBase : S.R.Carrier n) (α : BitString (S.d n)) (vec : BitString (S.d n) → S.R.Carrier n) :
    wordHonestShare S isAdd n (S.R.encodeElem n Δ) (List.ofFn α) (S.R.encodeElem n uBase)
        (S.encodeFieldVec n vec) =
      S.encodeFieldVec n fun x =>
        if isAdd then (if x = α then uBase else 0) * Δ + vec x
        else vec x - (if x = α then uBase else 0) * Δ := by
  apply List.ext_getElem (by simp [wordHonestShare, SPVOLEFamily.encodeFieldVec,
    BitRingFamily.encodeVec])
  intro r hr _
  simp only [wordHonestShare, List.length_map, List.length_zipIdx, BitString.length_enumList] at hr
  simp only [wordHonestShare, SPVOLEFamily.encodeFieldVec, BitRingFamily.encodeVec,
    BitString.enumList_eq_ofFn, List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn, zero_add,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, hr, ↓reduceDIte, Option.getD_some,
    BitString.listRow_zero, BitString.ofList_ofFn, ← S.R.encodeElem_decodeElem_eq_listRow,
    S.R.decodeElem_encodeElem]
  set x := (BitString.equivFin (S.d n)).symm ⟨r, hr⟩
  by_cases hx : x = α
  · subst hx; cases isAdd <;> simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
    · exact (congrArg (S.R.wordSub n _) (S.R.wordMul_eq n uBase Δ)).trans (S.R.wordSub_eq n _ _)
    · exact (congrArg (S.R.wordAdd n · _) (S.R.wordMul_eq n uBase Δ)).trans (S.R.wordAdd_eq n _ _)
  · have hne : (List.ofFn x == List.ofFn α) = false := by simp [List.ofFn_injective.eq_iff, hx]
    cases isAdd <;> simp [hx, hne]

/-- Polynomial-time computability of `wordHonestShare` for an efficient `SPVOLEFamily`. -/
theorem poly_wordHonestShare {S : SPVOLEFamily} (hS : S.IsEfficient) (isAdd : Bool)
    {α : Type} {encIn : α ↪ List Bool} {param : α → ℕ} {Δ pt uB : α → List Bool}
    {vec : α → List (List Bool)}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hΔ : ComputableInPolyTime Δ encIn encBits) (hpt : ComputableInPolyTime pt encIn encBits)
    (huB : ComputableInPolyTime uB encIn encBits)
    (hvec : ComputableInPolyTime vec encIn (encList encBits)) :
    ComputableInPolyTime (fun a => wordHonestShare S isAdd (param a) (Δ a) (pt a) (uB a) (vec a))
      encIn (encList encBits) := by
  have _ := hS.ot.d; have _ := hS.ring.bitLen
  have hp : PolyBounded (fun a => (encIn a).length) param := by
    simpa only [encUnary_apply, List.length_replicate] using hparam.polyBounded_length
  have henum : ComputableInPolyTime (fun a => BitString.enumList (S.d (param a)))
      encIn (encList encBits) :=
    ComputableInPolyTime.bitsEnumList_of_polyBounded (by polytime)
      ((PolyBounded.of_polynomiallyBounded_comp hS.twoPowD hp).mono fun _ => le_rfl)
  let eP := encProd encIn (encProd encBits encUnary)
  have hnp := hparam.comp (ComputableInPolyTime.fst encIn (encProd encBits encUnary))
  have huW : ComputableInPolyTime (fun p : α × List Bool × ℕ =>
      BitString.listRow (S.R.bitLen (param p.1)) 0 (uB p.1)) eP encBits := by polytime
  have hΔW : ComputableInPolyTime (fun p : α × List Bool × ℕ =>
      BitString.listRow (S.R.bitLen (param p.1)) 0 (Δ p.1)) eP encBits := by polytime
  have huΔ := hS.ring.wordMul.comp ((hnp.prod huW).prod hΔW)
  have hvr : ComputableInPolyTime (fun p : α × List Bool × ℕ =>
      BitString.listRow (S.R.bitLen (param p.1)) 0 ((vec p.1).getD p.2.2 [])) eP encBits := by
    polytime
  have hcomb : ComputableInPolyTime (fun p : α × List Bool × ℕ =>
      let n := param p.1
      let uΔ := S.R.wordMul n (BitString.listRow (S.R.bitLen n) 0 (uB p.1))
        (BitString.listRow (S.R.bitLen n) 0 (Δ p.1))
      let vr := BitString.listRow (S.R.bitLen n) 0 ((vec p.1).getD p.2.2 [])
      if isAdd then S.R.wordAdd n uΔ vr else S.R.wordSub n vr uΔ) eP encBits := by
    cases isAdd
    · exact hS.ring.wordAdd.comp ((hnp.prod hvr).prod (hS.ring.wordNeg.comp (hnp.prod huΔ)))
    · exact hS.ring.wordAdd.comp ((hnp.prod huΔ).prod hvr)
  have hstep : ComputableInPolyTime (fun p : α × List Bool × ℕ =>
      let n := param p.1; let αC := BitString.listRow (S.d n) 0 (pt p.1)
      let uΔ := S.R.wordMul n (BitString.listRow (S.R.bitLen n) 0 (uB p.1))
        (BitString.listRow (S.R.bitLen n) 0 (Δ p.1))
      let vr := BitString.listRow (S.R.bitLen n) 0 ((vec p.1).getD p.2.2 [])
      if p.2.1 == αC then if isAdd then S.R.wordAdd n uΔ vr else S.R.wordSub n vr uΔ else vr)
      eP encBits := by have _ := hcomb; polytime
  exact ComputableInPolyTime.mapWithInput
    (by have _ := henum; polytime : ComputableInPolyTime
      (fun a => (BitString.enumList (S.d (param a))).zipIdx) encIn
      (encList (encProd encBits encUnary))) hstep

/-- Evaluation law for binding a continuation `k` after `F.multiTreeOTSample`. -/
theorem eval_multiTreeOTSample_bind (F : ExecSPVOLEFamily) (C : RegularRingCode F.R)
    {Aux : ℕ → Type} (encAux : ∀ n, Aux n → List Bool)
    (layer1 : ∀ n, ProbComp (Layer1Out (F.R.Carrier n) (Aux n) (C.blocks n)))
    (wordLayer1 : ℕ → ProbComp WordLayer1Out)
    (hL1_eq : ∀ n, ProbComp.eval (wordLayer1 n) =
      (ProbComp.eval (layer1 n)).map (encodeLayer1Out F.R n (encAux n)))
    (n : ℕ) (k : WordSampledOTInput → Game)
    (hnone : k ⟨(encSilentOption encMultiTreeOTAux) none, [], []⟩ = PMF.pure false) :
    (ProbComp.eval (F.multiTreeOTSample C wordLayer1 n)).bind k =
      (ProbComp.eval (ProbComp.sampleUniformInterval (C.blocks n) n)).bind fun j? =>
        j?.elim (PMF.pure false) fun j =>
          if j < C.blocks n then
            (ProbComp.eval (layer1 n)).bind fun l1 =>
              (PMF.uniformOfFintype (Fin (C.blocks n) → BitString (F.d n))).bind fun α =>
                (PMF.uniformOfFintype (BitString n)).bind fun s =>
                  k ⟨(encSilentOption encMultiTreeOTAux) (some ⟨j, encodeLayer1Out F.R n (encAux n)
                      l1, List.ofFn fun i => List.ofFn (α i), List.ofFn s⟩),
                    F.toSPVOLEFamily.wordLevelSums n (List.ofFn s),
                    (BitString.listRow (F.d n) 0
                      ((List.ofFn fun i => List.ofFn (α i)).getD j [])).map Bool.not⟩
          else PMF.pure false := by
  simp only [multiTreeOTSample, ProbComp.eval_bind, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun j? hj? => ?_
  cases j? with
  | none =>
    simp only [Option.elim_none, ProbComp.eval_pure, PMF.pure_bind]
    exact hnone
  | some j =>
    have hj := ProbComp.lt_of_mem_support_sampleUniformInterval hj?
    simp only [hj, ↓reduceIte, Option.elim_some, hL1_eq n, eval_sampleAlphas_eq,
      BitString.eval_sampleList, BitString.uniformList, ProbComp.eval_uniform, pmf_norm,
      Function.comp_def]

/-- Decoding identities for the offset, choice-bit, and level-sum payloads produced by
`F.multiTreeOTSample`. -/
theorem eval_multiTreeOTSample_decode (F : ExecSPVOLEFamily) (C : RegularRingCode F.R)
    (n j : ℕ) (hj : j < C.blocks n)
    (α : Fin (C.blocks n) → BitString (F.d n)) (s : BitString n) :
    let αW := List.ofFn fun i => List.ofFn (α i)
    (fun i : Fin (C.blocks n) => BitString.ofList (F.d n) (αW.getD i.val [])) = α ∧
    BitString.ofList (F.d n) ((BitString.listRow (F.d n) 0 (αW.getD j [])).map Bool.not) =
      (fun l => !(α ⟨j, hj⟩ l)) ∧
    F.otFam.toBaseOTFamily.decodePairs n (F.toSPVOLEFamily.wordLevelSums n (List.ofFn s)) =
      spvoleLevelSums (F.toSPVOLEFamily.fixedGen n) (F.d n) s :=
  ⟨funext fun i => by simp [List.getD_eq_getElem?_getD, i.isLt, BitString.ofList_ofFn],
    funext fun l => by simp [BitString.ofList, List.getD_eq_getElem?_getD, hj,
      BitString.listRow_zero],
    by rw [F.toSPVOLEFamily.wordLevelSums_eq n s]
       exact F.otFam.toBaseOTFamily.decodePairs_encodePairs n _⟩

/-- Evaluation law pulling the uniform slot index `j?`, Layer-1 sample `l1`, and full puncture
vector `α` outside a selective PPRF challenge distribution `pprfDist`. -/
theorem eval_multiTreePPRF_bind (F : ExecSPVOLEFamily) (C : RegularRingCode F.R)
    {Aux : ℕ → Type} (encAux : ∀ n, Aux n → List Bool)
    (layer1 : ∀ n, ProbComp (Layer1Out (F.R.Carrier n) (Aux n) (C.blocks n)))
    (wordLayer1 : ℕ → ProbComp WordLayer1Out)
    (hL1_eq : ∀ n, ProbComp.eval (wordLayer1 n) =
      (ProbComp.eval (layer1 n)).map (encodeLayer1Out F.R n (encAux n)))
    (n : ℕ) (pprfDist : BitString (F.d n) → PMF (PuncturedKey n (F.d n) × BitString n))
    (k : (j : Fin (C.blocks n)) → WordLayer1Out → (Fin (C.blocks n) → BitString (F.d n)) →
      PuncturedKey n (F.d n) × BitString n → Game) :
    ((PMF.uniformOfFintype (BitString (F.d n))).bind fun αStar =>
      (pprfDist αStar).bind fun p =>
        (ProbComp.eval (ProbComp.sampleUniformInterval (C.blocks n) n)).bind fun j? =>
          j?.elim (PMF.pure false) fun j =>
            if hj : j < C.blocks n then
              (ProbComp.eval (wordLayer1 n)).bind fun l1W =>
                (ProbComp.eval ((List.range (C.blocks n)).mapM fun _ =>
                  BitString.sampleList (F.d n))).bind fun αs =>
                    k ⟨j, hj⟩ l1W (Function.update (fun i : Fin (C.blocks n) =>
                      BitString.ofList (F.d n) (αs.getD i.val [])) ⟨j, hj⟩ αStar) p
            else PMF.pure false) =
      (ProbComp.eval (ProbComp.sampleUniformInterval (C.blocks n) n)).bind fun j? =>
        j?.elim (PMF.pure false) fun j =>
          if hj : j < C.blocks n then
            (ProbComp.eval (layer1 n)).bind fun l1 =>
              (PMF.uniformOfFintype (Fin (C.blocks n) → BitString (F.d n))).bind fun α =>
                (pprfDist (α ⟨j, hj⟩)).bind fun p =>
                  k ⟨j, hj⟩ (encodeLayer1Out F.R n (encAux n) l1) α p
          else PMF.pure false := by
  conv_lhs => enter [2, αStar]; rw [PMF.bind_comm]
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun j? hj? => ?_
  cases j? with
  | none => simp [PMF.bind_const]
  | some j =>
    have hj := ProbComp.lt_of_mem_support_sampleUniformInterval hj?
    simp only [hj, ↓reduceDIte, Option.elim_some, hL1_eq n, eval_sampleAlphas_eq,
      ProbComp.eval_uniform, PMF.bind_map, Function.comp_def]
    have hupd : ∀ (αStar : BitString (F.d n)) (α0 : Fin (C.blocks n) → BitString (F.d n)),
        Function.update (fun i : Fin (C.blocks n) => BitString.ofList (F.d n)
          ((List.ofFn fun r => List.ofFn (α0 r)).getD i.val [])) ⟨j, hj⟩ αStar =
        Function.update α0 ⟨j, hj⟩ αStar := fun _ _ => congrArg (Function.update · _ _) <|
      funext fun i => by simp [List.getD_eq_getElem?_getD, i.isLt, BitString.ofList_ofFn]
    simp_rw [hupd]
    pmf_swap with l1
    conv_lhs => enter [2, αStar]; rw [PMF.bind_comm]
    conv_rhs => rw [PMF.bind_uniformOfFintype_update ⟨j, hj⟩]
    simp only [Function.update_self]

end ExecSPVOLEFamily

/-- Valid Layer-1 base-VOLE sampler interface paired with its word-level realization for shared
multi-tree SPVOLE Layer-2 hybrid discharge. -/
structure MultiTreeLayer1 (F : ExecSPVOLEFamily) (C : RegularRingCode F.R) where
  /-- Auxiliary Layer-1 output/transcript type at security parameter `n`. -/
  Aux : ℕ → Type
  /-- Encoding of `Aux n` into bit words. -/
  encAux : ∀ n, Aux n → List Bool
  /-- Mathematical Layer-1 sampler producing `(aux, Δ, uBase, vBase, wBase)`. -/
  sample : ∀ n, ProbComp (Layer1Out (F.R.Carrier n) (Aux n) (C.blocks n))
  /-- Word-level realization of `sample`. -/
  wordSample : ℕ → ProbComp WordLayer1Out
  /-- Exact distributional agreement between `wordSample` and `encodeLayer1Out ∘ sample`. -/
  eval_wordSample_eq : ∀ n, ProbComp.eval (wordSample n) =
    (ProbComp.eval (sample n)).map (encodeLayer1Out F.R n (encAux n))
  /-- Support validity of Layer-1 base correlations (`wBase i = uBase i * delta + vBase i`). -/
  valid : ∀ n l1, l1 ∈ (ProbComp.eval (sample n)).support →
    ∀ i, l1.wBase i = l1.uBase i * l1.delta + l1.vBase i

/-- Uniform strict-PPT efficiency predicate for a `MultiTreeLayer1` sampler. -/
structure MultiTreeLayer1.IsEfficient {F : ExecSPVOLEFamily} {C : RegularRingCode F.R}
    (L1 : MultiTreeLayer1 F C) : Prop where
  /-- `wordSample` is uniform strict-PPT on unary `n`. -/
  wordSample : IsPPTOn encUnary encWordLayer1Out L1.wordSample

end ExecSPVOLE

/-! ## 3. Uniform Bit Decompositions and `bitVecRingFamilyOf id` -/

section UniformBitDecompSection

/-- Uniform growing family of additive bit decompositions `RingBitDecomp (R.Carrier n) (d n)`
paired with word-level basis and decomposition functions. -/
structure UniformBitDecomp (R : BitRingFamily) where
  /-- Decomposition width `d n`. -/
  d : ℕ → ℕ
  /-- Per-parameter additive bit decomposition `RingBitDecomp (R.Carrier n) (d n)`. -/
  bd : ∀ n, RingBitDecomp (R.Carrier n) (d n)
  /-- Word-level basis list matching `(bd n).pow2`. -/
  wordPow2 : ℕ → List (List Bool)
  /-- Word-level bit decomposition matching `(bd n).bits`. -/
  wordBits : ℕ → List Bool → List Bool
  /-- Agreement of `wordPow2` with `(bd n).pow2`. -/
  wordPow2_eq : ∀ n, wordPow2 n = R.encodeVec n (bd n).pow2
  /-- Agreement of `wordBits` with `(bd n).bits` on canonical ring words. -/
  wordBits_eq : ∀ n (x : R.Carrier n),
    wordBits n (R.encodeElem n x) = List.ofFn ((bd n).bits x)

/-- Polynomial-time computability bundle for a `UniformBitDecomp`. -/
structure UniformBitDecomp.IsEfficient {R : BitRingFamily} (U : UniformBitDecomp R) : Prop where
  /-- `d` is unary-polytime computable. -/
  d : ComputableInPolyTime U.d encUnary encUnary
  /-- `wordPow2` is polytime computable. -/
  wordPow2 : ComputableInPolyTime U.wordPow2 encUnary (encList encBits)
  /-- `wordBits` is polytime computable. -/
  wordBits : ComputableInPolyTime (fun p : ℕ × List Bool => U.wordBits p.1 p.2)
    (encProd encUnary encBits) encBits

/-- Canonical coordinate `𝔽₂`-basis bit decomposition on `bitVecRingFamilyOf id` (`d n = n`,
basis `fun i => Pi.single i (1 : ZMod 2)`). -/
@[expose] def bitVecBitDecomp : UniformBitDecomp (bitVecRingFamilyOf id) where
  d n := n
  bd n :=
    { pow2 := fun i => Pi.single i (1 : ZMod 2)
      bits := fun x => (bitVecRingFamilyOf id).equiv n x
      sum_bits := fun (x : Fin n → ZMod 2) => funext fun (j : Fin n) => by
        change (∑ i : Fin n,
          (if BitString.bitEquiv (x i) then Pi.single i (1 : ZMod 2)
            else (0 : Fin n → ZMod 2))) j = x j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · have hx : x j = BitString.bitEquiv.symm (BitString.bitEquiv (x j)) :=
            (BitString.bitEquiv.symm_apply_apply (x j)).symm
          cases h : BitString.bitEquiv (x j) <;> (rw [h] at hx; simp [hx])
        · intro i _ hij
          split_ifs <;> simp [Pi.single_eq_of_ne (Ne.symm hij)]
        · intro h; exact absurd (Finset.mem_univ _) h }
  wordPow2 n := BitString.listSingles n
  wordBits n w := BitString.listRow n 0 w
  wordPow2_eq n := (bitVecRingFamilyOf_encodeVec_single id n).symm
  wordBits_eq n x := by
    simp only [BitRingFamily.encodeElem, bitVecRingFamilyOf, BitString.listRow_zero,
      BitString.ofList_ofFn]
    rfl

/-- `bitVecBitDecomp` has polynomial-time width, basis, and bit-extraction functions. -/
theorem bitVecBitDecomp_isEfficient : bitVecBitDecomp.IsEfficient where
  d := by unfold bitVecBitDecomp; polytime
  wordPow2 := by unfold bitVecBitDecomp; polytime
  wordBits := by unfold bitVecBitDecomp; polytime

end UniformBitDecompSection

end Cslib.Crypto.Protocols.VOLE
