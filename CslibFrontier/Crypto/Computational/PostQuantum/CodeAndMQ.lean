/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.PostQuantum.SyndromeDecoding
public import CslibFrontier.Crypto.Computational.PostQuantum.RankSyndromeDecoding
public import CslibFrontier.Crypto.Computational.PostQuantum.MQ
public import CslibFrontier.Crypto.Computational.PostQuantum.MinRank
public import CslibFrontier.Crypto.Primitives.HQC.Syndrome
public import CslibFrontier.Crypto.Protocols.MAYO.WhippedMap
public import CslibFrontier.Crypto.Protocols.McEliece.FiniteOW
public import CslibFrontier.Crypto.Protocols.UOV.BlockKey
public import CslibFrontier.Crypto.Protocols.UOV.Games
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import CslibFrontier.Tactic.SuppCases

/-!
# Unified Code-Based and Multivariate Post-Quantum Spine

This module unifies the four canonical post-quantum search and decision problem spines:

1. `Cslib.Crypto.PostQuantum.SyndromeDecoding`: Hamming-metric Syndrome Decoding (SD);
2. `Cslib.Crypto.PostQuantum.RankSyndromeDecoding`: matrix-rank Rank Syndrome Decoding (RSD);
3. `Cslib.Crypto.PostQuantum.MQ`: Multivariate Quadratic (MQ) search and key-distinguishing;
4. `Cslib.Crypto.PostQuantum.MinRank`: homogeneous and inhomogeneous MinRank.

In addition to exposing the four problem spines, this module establishes exact algebraic and
game-level bridges across them and to the existing `McEliece`, `HQC`, `UOV`, and `MAYO` scheme
formalizations without duplicating or modifying any scheme module:

* **SD → RSD (`m = 1` embedding):** `rsdOfSDInstance` embeds every `SDInstance F r n` as a
  single-row `RSDInstance F r 1 n` with identical syndrome (`rsdSyndrome_rsdOfSDInstance`).
* **McEliece / Niederreiter → SD:** `sdOfMcElieceFiniteCode` and `sdOfMcElieceMasked` bridge
  `Cslib.Crypto.Protocols.McEliece.FiniteCode` and masked Niederreiter public keys directly into
  `SDInstance (ZMod 2) r n`, preserving syndromes, weights, and bounded-distance syndrome decoders.
* **HQC → systematic SD:** `hqcSystematicMatrix` builds `[I_n | circulant h]` over `ZMod 2` and
  proves exact algebraic equivalence `Cslib.Code.syndrome (hqcSystematicMatrix h) (x, y) =
  toZModSpace n (HQC.syndrome h x y)` together with exact Hamming weight additivity
  `hammingWeight (x, y) = weight x + weight y`, lifting every sample in `HQC.realSyndromeLaw`
  into a valid weight-`2w` binary `SDInstance`.
* **UOV & MAYO → MQ:** `mqOfUOVIdeal`, `mqOfUOVBlock`, and `mqOfMAYO` bridge UOV ideal/block keys
  and MAYO's `whippedMap` into `MQInstance`, producing explicit nonzero oil-vector witnesses that
  drive `mqOilVanishingDistinguisher` to exact advantage `1 - |F|^{-m} ≥ 1/2`.
* **MQ (oil subspace) → MinRank (rectangular polar-matrix bridge):** for any quadratic map
  `P : MultivariateQuadraticMap F (Fin n) (Fin m)` vanishing on an oil subspace `O` of dimension
  `o`, the rectangular polar-evaluation matrix `polarEvalMatrix P v` (`(polarEvalMatrix P v) *ᵥ x =
  P.polarBilin x v`) is linear in `v` and vanishes on `O` whenever `v ∈ O`, forcing
  `(polarEvalMatrix P v).rank ≤ n - o` (`rank_polarEvalMatrix_le_of_vanishesOn`). Specializing to
  `UOV.IdealKeyMaterial`, `UOV.BlockKeyMaterial`, and `MAYO.whippedMap` yields concrete bounded-rank
  `MinRank` solutions in every characteristic (including characteristic two).

## Main definitions

* `Cslib.Crypto.PostQuantum.rsdOfSDInstance`: single-row embedding of SD into RSD.
* `Cslib.Crypto.PostQuantum.sdOfMcElieceFiniteCode`,
  `Cslib.Crypto.PostQuantum.sdOfMcElieceMasked`: McEliece/Niederreiter-to-SD bridges.
* `Cslib.Crypto.PostQuantum.hqcSystematicMatrix`, `Cslib.Crypto.PostQuantum.sdOfHQC`: HQC
  systematic parity-check matrix `[I_n | circulant h]` over `ZMod 2` and SD bridge.
* `Cslib.Crypto.PostQuantum.mqOfUOVIdeal`, `Cslib.Crypto.PostQuantum.uovIdealOilVector`,
  `Cslib.Crypto.PostQuantum.mqOfUOVBlock`, `Cslib.Crypto.PostQuantum.uovBlockOilVector`: UOV-to-MQ
  bridges and explicit nonzero oil witnesses.
* `Cslib.Crypto.PostQuantum.mayoInputEquiv`, `Cslib.Crypto.PostQuantum.mayoWhippedMQ`,
  `Cslib.Crypto.PostQuantum.mqOfMAYO`, `Cslib.Crypto.PostQuantum.mayoOilVector`: MAYO-to-MQ bridge
  and explicit product-oil witness.
* `Cslib.Crypto.PostQuantum.polarEvalMatrix`, `Cslib.Crypto.PostQuantum.polarEvalMatrixBasis`,
  `Cslib.Crypto.PostQuantum.minRankOfMQPolar`: rectangular polar-form MinRank instance of an MQ
  map.

## Main results

* `rsdSyndrome_rsdOfSDInstance`, `isSolution_rsdOfSDInstance_of_sd`: SD-to-RSD bridge.
* `isSolution_sdOfMcElieceFiniteCode`, `mcEliece_synDecode_solves_sd`,
  `niederreiterDecrypt_solves_sdOfMcElieceMasked`, `sd_syndrome_matches_mcElieceEncrypt`:
  McEliece/Niederreiter-to-SD bridge theorems.
* `hqcSystematicMatrix_mulVec_append`, `hammingWeight_append_toZModSpace`,
  `isExactSolution_sdOfHQC`, `exists_sdExactSolution_of_mem_support_realSyndromeLaw`: HQC-to-SD
  exact algebraic and weight bridge theorems.
* `advantage_mqOilVanishingDistinguisher_uovIdeal`,
  `advantage_mqOilVanishingDistinguisher_uovBlock`, `mayoWhippedMQ_vanishesOn`,
  `advantage_mqOilVanishingDistinguisher_mayo`: UOV and MAYO oil-vanishing MQ distinguishing
  witnesses.
* `polarEvalMatrix_mulVec`, `linearComb_polarEvalMatrixBasis`,
  `rank_polarEvalMatrix_le_of_vanishesOn`, `isSolution_minRankOfMQPolar_of_mem`,
  `isSolution_minRankOfMQPolar_uovIdeal`, `isSolution_minRankOfMQPolar_uovBlock`,
  `isSolution_minRankOfMQPolar_mayo`: characteristic-independent structural bridges from
  oil-subspace MQ maps (including UOV and MAYO) to bounded-rank MinRank solutions.

## References

* E. R. Berlekamp, R. J. McEliece, and H. C. A. van Tilborg ([BerlekampMcElieceVanTilborg1978]).
* P. Gaborit and G. Zémor ([GaboritZemor2016]).
* J. Patarin ([Patarin1996]).
* J. F. Buss, G. S. Frandsen, and J. O. Shallit ([BussFrandsenShallit1999]).
* HQC v5.1 ([HQC2026]), UOV v3.0 ([UOV2026]), and MAYO Round 3
  ([BeullensCamposCeliHessKannwischer2026]).
-/

public section

namespace Cslib.Crypto.PostQuantum

open _root_.Matrix Cslib.Probability
open Cslib.Crypto.PostQuantum.SyndromeDecoding
open Cslib.Crypto.PostQuantum.RankSyndromeDecoding
open Cslib.Crypto.PostQuantum.MQ
open Cslib.Crypto.PostQuantum.MinRank
open scoped NNReal

/-! ### 1. SyndromeDecoding → RankSyndromeDecoding (`m = 1` embedding) -/

/-- Embed a Syndrome Decoding instance `inst : SDInstance F r n` as a single-row (`1 × n`) Rank
Syndrome Decoding instance `RSDInstance F r 1 n`. -/
@[expose] def rsdOfSDInstance {F : Type*} {r n : ℕ} (inst : SDInstance F r n) :
    RSDInstance F r 1 n where
  checkMaps i := Matrix.of fun _ j => inst.parityCheck i j
  syndrome := inst.syndrome
  rankBound := inst.weight

/-- The single-row RSD syndrome of `rsdOfSDInstance inst` equals the SD syndrome
`Cslib.Code.syndrome inst.parityCheck e`. -/
@[simp]
theorem rsdSyndrome_rsdOfSDInstance {F : Type*} [CommRing F] {r n : ℕ}
    (inst : SDInstance F r n) (e : Fin n → F) :
    rsdSyndrome (rsdOfSDInstance inst).checkMaps (Matrix.of fun _ : Fin 1 => e) =
      Cslib.Code.syndrome inst.parityCheck e := by
  ext i
  simp [rsdOfSDInstance, rsdSyndrome, Cslib.Code.syndrome_eq, Matrix.mulVec, dotProduct]

/-- Every SD solution `e` of `inst` yields a valid single-row RSD solution `Matrix.of fun _ => e`
of `rsdOfSDInstance inst`. -/
theorem isSolution_rsdOfSDInstance_of_sd {F : Type*} [Field F] [DecidableEq F] {r n : ℕ}
    {inst : SDInstance F r n} {e : Fin n → F} (hsol : inst.IsSolution e) :
    (rsdOfSDInstance inst).IsSolution (Matrix.of fun _ : Fin 1 => e) := by
  refine ⟨?_, by rw [rsdSyndrome_rsdOfSDInstance, hsol.2]; rfl⟩
  by_cases he0 : e = 0
  · subst he0
    have hm0 : (Matrix.of fun _ : Fin 1 => (0 : Fin n → F)) = 0 := by ext _ _; rfl
    rw [hm0, rankWeight_zero]
    exact Nat.zero_le _
  · have hw1 : 1 ≤ inst.weight := by
      have hpos : 0 < hammingWeight e := Nat.pos_of_ne_zero (mt hammingWeight_eq_zero.mp he0)
      have hle : hammingWeight e ≤ inst.weight := hsol.1
      omega
    have hr1 : rankWeight (Matrix.of fun _ : Fin 1 => e) ≤ 1 :=
      (rankWeight_le_min _).trans (min_le_left 1 n)
    exact hr1.trans hw1

/-! ### 2. McEliece / Niederreiter → SyndromeDecoding bridge -/

section McElieceBridge

open Cslib.Crypto.Protocols.McEliece

/-- View a McEliece/Niederreiter `FiniteCode k r n` parity-check matrix `code.H` and target
syndrome `s` as a binary `SDInstance (ZMod 2) r n` with error radius `code.t`. -/
@[expose] def sdOfMcElieceFiniteCode {k r n : ℕ} (code : FiniteCode k r n)
    (s : Fin r → ZMod 2) : SDInstance (ZMod 2) r n where
  parityCheck := code.H
  syndrome := s
  weight := code.t

/-- View a masked Niederreiter public key `niederreiterPubKey M code.H P` and ciphertext syndrome
`s` as a binary `SDInstance (ZMod 2) r n` with error radius `code.t`. -/
@[expose] def sdOfMcElieceMasked {k r n : ℕ} (code : FiniteCode k r n)
    (M : Matrix (Fin r) (Fin r) (ZMod 2)) (P : Equiv.Perm (Fin n)) (s : Fin r → ZMod 2) :
    SDInstance (ZMod 2) r n where
  parityCheck := niederreiterPubKey M code.H P
  syndrome := s
  weight := code.t

/-- Any error `e` of Hamming weight `≤ code.t` is a valid SD solution for
`sdOfMcElieceFiniteCode code (Cslib.Code.syndrome code.H e)`. -/
theorem isSolution_sdOfMcElieceFiniteCode {k r n : ℕ} (code : FiniteCode k r n)
    {e : Fin n → ZMod 2} (he : hammingWeight e ≤ code.t) :
    (sdOfMcElieceFiniteCode code (Cslib.Code.syndrome code.H e)).IsSolution e :=
  ⟨he, rfl⟩

/-- `code.synDecode` decodes the SD instance produced by any error `e` of weight `≤ code.t`. -/
theorem mcEliece_synDecode_solves_sd {k r n : ℕ} (code : FiniteCode k r n)
    {e : Fin n → ZMod 2} (he : hammingWeight e ≤ code.t) :
    code.synDecode (sdOfMcElieceFiniteCode code (Cslib.Code.syndrome code.H e)).syndrome =
      some e :=
  code.hsyn e he

/-- For any unit-determinant scrambler `M` and permutation `P`, Niederreiter decryption recovers
every weight-`≤ code.t` witness of the masked `SDInstance`. -/
theorem niederreiterDecrypt_solves_sdOfMcElieceMasked {k r n : ℕ} (code : FiniteCode k r n)
    {M : Matrix (Fin r) (Fin r) (ZMod 2)} (hM : IsUnit M.det) (P : Equiv.Perm (Fin n))
    {e : Fin n → ZMod 2} (he : hammingWeight e ≤ code.t) :
    let H' := niederreiterPubKey M code.H P
    let inst := sdOfMcElieceMasked code M P (Cslib.Code.syndrome H' e)
    inst.IsSolution e ∧ niederreiterDecrypt M P code.synDecode inst.syndrome = some e := by
  refine ⟨⟨he, rfl⟩, ?_⟩
  exact niederreiterDecrypt_isSyndromeDecoder hM code.hsyn e he

/-- Evaluating the masked Niederreiter `SDInstance` parity-check matrix on any McEliece ciphertext
`mcElieceEncrypt (mcEliecePubKey S code.G P) m e` yields the exact Niederreiter error syndrome. -/
theorem sd_syndrome_matches_mcElieceEncrypt {k r n : ℕ} (code : FiniteCode k r n)
    (S : Matrix (Fin k) (Fin k) (ZMod 2)) (M : Matrix (Fin r) (Fin r) (ZMod 2))
    (P : Equiv.Perm (Fin n)) (m : Fin k → ZMod 2) (e : Fin n → ZMod 2) (s : Fin r → ZMod 2) :
    (sdOfMcElieceMasked code M P s).evalSyndrome
      (mcElieceEncrypt (mcEliecePubKey S code.G P) m e) =
      Cslib.Code.syndrome (niederreiterPubKey M code.H P) e := by
  have horth := mcEliecePubKey_mul_niederreiterPubKey_transpose S M code.G code.H P code.orth
  exact syndrome_mcElieceEncrypt horth m e

end McElieceBridge

/-! ### 3. HQC → systematic binary SyndromeDecoding bridge -/

section HQCBridge

open Cslib.BitString Cslib.Crypto.HQC

/-- The systematic `[I_n | circulant h]` parity-check matrix over `ZMod 2` associated with an HQC
public circulant generator `h : BitString n`. -/
@[expose] def hqcSystematicMatrix {n : ℕ} (h : BitString n) :
    Matrix (Fin n) (Fin (n + n)) (ZMod 2) :=
  Matrix.of fun i j =>
    match finSumFinEquiv.symm j with
    | Sum.inl k => if i = k then 1 else 0
    | Sum.inr k => bitEquiv.symm (Matrix.circulant h i k)

/-- Build the systematic binary `SDInstance (ZMod 2) n (n + n)` from an HQC public circulant `h`,
syndrome `s`, and combined error weight bound `w`. -/
@[expose] def sdOfHQC {n : ℕ} (h : BitString n) (s : BitString n) (w : ℕ) :
    SDInstance (ZMod 2) n (n + n) where
  parityCheck := hqcSystematicMatrix h
  syndrome := toZModSpace (Fin n) s
  weight := w

/-- Exact algebraic equivalence between `Cslib.Crypto.HQC.syndrome h x y` (`x + circulant h *ᵥ y`)
and systematic binary syndrome multiplication `[I_n | circulant h] *ᵥ (x, y)` over `ZMod 2`. -/
theorem hqcSystematicMatrix_mulVec_append {n : ℕ} (h x y : BitString n) :
    Cslib.Code.syndrome (hqcSystematicMatrix h)
      (Fin.append (toZModSpace (Fin n) x) (toZModSpace (Fin n) y)) =
      toZModSpace (Fin n) (HQC.syndrome h x y) := by
  ext i
  rw [Cslib.Code.syndrome_eq, Matrix.mulVec, dotProduct, ← finSumFinEquiv.sum_comp,
    Fintype.sum_sum_type]
  have hleft : ∑ k : Fin n,
      hqcSystematicMatrix h i (finSumFinEquiv (Sum.inl k)) *
        Fin.append (toZModSpace (Fin n) x) (toZModSpace (Fin n) y)
          (finSumFinEquiv (Sum.inl k)) =
      toZModSpace (Fin n) x i := by
    simp only [hqcSystematicMatrix, Matrix.of_apply, Equiv.symm_apply_apply]
    simp only [finSumFinEquiv_apply_left, Fin.append_left]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hright : ∑ k : Fin n,
      hqcSystematicMatrix h i (finSumFinEquiv (Sum.inr k)) *
        Fin.append (toZModSpace (Fin n) x) (toZModSpace (Fin n) y)
          (finSumFinEquiv (Sum.inr k)) =
      bitEquiv.symm ((Matrix.circulant h *ᵥ y) i) := by
    simp only [hqcSystematicMatrix, Matrix.of_apply, Equiv.symm_apply_apply]
    simp only [finSumFinEquiv_apply_right, Fin.append_right, toZModSpace_apply, Matrix.mulVec,
      dotProduct, map_sum, map_mul]
  rw [hleft, hright, HQC.syndrome, toZModSpace_apply, toZModSpace_apply, Pi.add_apply, map_add]

/-- Converting a `BitString n` to `Fin n → ZMod 2` via `toZModSpace` preserves Hamming weight. -/
@[simp, scoped grind =]
theorem hammingWeight_toZModSpace_eq_weight {n : ℕ} (x : BitString n) :
    hammingWeight (toZModSpace (Fin n) x) = BitString.weight x := by
  simp only [hammingWeight, hammingNorm, BitString.weight, toZModSpace_apply]
  congr 1
  ext i
  cases hx : x i <;> simp [hx]

/-- Exact Hamming weight decomposition of the concatenated HQC secret `(x, y)` over `ZMod 2`:
`hammingWeight (append x y) = weight x + weight y`. -/
@[scoped grind =]
theorem hammingWeight_append_toZModSpace {n : ℕ} (x y : BitString n) :
    hammingWeight (Fin.append (toZModSpace (Fin n) x) (toZModSpace (Fin n) y)) =
      BitString.weight x + BitString.weight y := by
  rw [hammingWeight_append, hammingWeight_toZModSpace_eq_weight,
    hammingWeight_toZModSpace_eq_weight]

/-- Any pair `(x, y)` of Hamming weights `w` yields an exact weight-`(w + w)` SD solution for
`sdOfHQC h (HQC.syndrome h x y) (w + w)`. -/
theorem isExactSolution_sdOfHQC {n w : ℕ} (h x y : BitString n)
    (hx : BitString.weight x = w) (hy : BitString.weight y = w) :
    (sdOfHQC h (HQC.syndrome h x y) (w + w)).IsExactSolution
      (Fin.append (toZModSpace (Fin n) x) (toZModSpace (Fin n) y)) :=
  ⟨by rw [hammingWeight_append_toZModSpace, hx, hy]; rfl,
    hqcSystematicMatrix_mulVec_append h x y⟩

/-- Every sample in the support of `HQC.realSyndromeLaw n w hw b` yields a systematic binary
`SDInstance` admitting an exact weight-`(w + w)` solution. -/
theorem exists_sdExactSolution_of_mem_support_realSyndromeLaw {n w : ℕ} [NeZero n]
    (hw : w ≤ n) (b : Bool) {sample : HQC.SyndromeSample n}
    (hs : sample ∈ (HQC.realSyndromeLaw n w hw b).support) :
    ∃ e : Fin (n + n) → ZMod 2,
      (sdOfHQC sample.publicBlock sample.value (w + w)).IsExactSolution e := by
  supp_cases hs [HQC.realSyndromeLaw] with ⟨h, _, x, hx, y, hy, rfl⟩
  have hwx : BitString.weight x = w :=
    mem_weightLayer.mp ((PMF.mem_support_uniformOfFinset_iff _ x).mp hx)
  have hwy : BitString.weight y = w :=
    mem_weightLayer.mp ((PMF.mem_support_uniformOfFinset_iff _ y).mp hy)
  exact ⟨Fin.append (toZModSpace (Fin n) x) (toZModSpace (Fin n) y),
    isExactSolution_sdOfHQC h x y hwx hwy⟩

end HQCBridge

/-! ### 4. UOV and MAYO → MQ bridges and oil-vanishing witnesses -/

section UOVAndMAYOToMQ

open Cslib.Crypto.UOV Cslib.Crypto.MAYO

/-- Package a UOV `IdealKeyMaterial` public map and target as an `MQInstance F (v + o) o`. -/
@[expose] def mqOfUOVIdeal {F : Type} [Field F] {v o : ℕ}
    (key : IdealKeyMaterial F v o) (target : Fin o → F) : MQInstance F (v + o) o where
  map := key.publicMap
  target := target

/-- Explicit nonzero oil vector `key.inputEquiv⁻¹ (e_v)` in the hidden oil subspace of a UOV
`IdealKeyMaterial` when `0 < o`. -/
@[expose] def uovIdealOilVector {F : Type} [Field F] {v o : ℕ}
    (key : IdealKeyMaterial F v o) (ho : 0 < o) : Fin (v + o) → F :=
  key.inputEquiv.symm (Pi.single ⟨v, by omega⟩ 1)

/-- `uovIdealOilVector key ho` is nonzero. -/
theorem uovIdealOilVector_ne_zero {F : Type} [Field F] {v o : ℕ}
    (key : IdealKeyMaterial F v o) (ho : 0 < o) :
    uovIdealOilVector key ho ≠ 0 := by
  intro h0
  have h1 := congrArg key.inputEquiv h0
  simp [uovIdealOilVector] at h1

/-- `uovIdealOilVector key ho` lies in the hidden oil subspace
`(oilSubspace F v o).comap key.inputEquiv.toLinearMap`. -/
theorem uovIdealOilVector_mem {F : Type} [Field F] {v o : ℕ}
    (key : IdealKeyMaterial F v o) (ho : 0 < o) :
    uovIdealOilVector key ho ∈ (oilSubspace F v o).comap key.inputEquiv.toLinearMap := by
  intro i hi
  change key.inputEquiv (key.inputEquiv.symm (Pi.single ⟨v, by omega⟩ (1 : F))) i = 0
  rw [LinearEquiv.apply_symm_apply]
  have hne : i ≠ ⟨v, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  simp [hne]

/-- `key.publicMap` vanishes at `uovIdealOilVector key ho`. -/
theorem uovIdeal_publicMap_apply_oilVector_eq_zero {F : Type} [Field F] {v o : ℕ}
    (key : IdealKeyMaterial F v o) (ho : 0 < o) :
    (mqOfUOVIdeal key 0).map (uovIdealOilVector key ho) = 0 :=
  key.publicMap_vanishesOn (uovIdealOilVector key ho) (uovIdealOilVector_mem key ho)

/-- **UOV-to-MQ oil-vanishing witness:** knowing `uovIdealOilVector key ho` separates
`pure key.publicMap` from `sampleUniformMQ F (v + o) o` with exact advantage `1 - |F|^{-o}`
(`≥ 1 / 2` for `2 ≤ |F|`). -/
theorem advantage_mqOilVanishingDistinguisher_uovIdeal {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {v o : ℕ} (key : IdealKeyMaterial F v o) (ho : 0 < o) :
    Game.advantage
      (mqDistinguishRealGame (pure key.publicMap)
        (mqOilVanishingDistinguisher (uovIdealOilVector key ho)))
      (mqDistinguishUniformGame F (v + o) o
        (mqOilVanishingDistinguisher (uovIdealOilVector key ho))) =
      1 - (Fintype.card F : ℝ≥0)⁻¹ ^ o := by
  refine advantage_mqOilVanishingDistinguisher F (pure key.publicMap)
    (uovIdealOilVector_ne_zero key ho) fun P hP => ?_
  have hEq : P = key.publicMap := by simpa [ProbComp.eval_pure] using hP
  rw [hEq]
  exact uovIdeal_publicMap_apply_oilVector_eq_zero key ho

/-- Package a Round-3 UOV `BlockKeyMaterial` public map and target as an
`MQInstance F (v + m) m`. -/
@[expose] def mqOfUOVBlock {F : Type*} [CommRing F] {v m : ℕ}
    (key : BlockKeyMaterial F v m) (target : Fin m → F) : MQInstance F (v + m) m where
  map := key.publicMap
  target := target

/-- Explicit nonzero oil vector `oilEmbed key.oilMatrix e_0` in `blockOilSubspace key.oilMatrix`
when `0 < m`. -/
@[expose] def uovBlockOilVector {F : Type*} [CommRing F] {v m : ℕ}
    (key : BlockKeyMaterial F v m) (hm : 0 < m) : Fin (v + m) → F :=
  oilEmbed key.oilMatrix (Pi.single ⟨0, hm⟩ 1)

/-- `uovBlockOilVector key hm` is nonzero over any nontrivial commutative ring. -/
theorem uovBlockOilVector_ne_zero {F : Type*} [CommRing F] [Nontrivial F] {v m : ℕ}
    (key : BlockKeyMaterial F v m) (hm : 0 < m) :
    uovBlockOilVector key hm ≠ 0 := by
  intro h0
  have hinj := oilEmbed_injective key.oilMatrix (h0.trans (map_zero (oilEmbed key.oilMatrix)).symm)
  exact one_ne_zero (α := F) (by simpa using congrFun hinj ⟨0, hm⟩)

/-- `key.publicMap` vanishes at `uovBlockOilVector key hm`. -/
theorem uovBlock_publicMap_apply_oilVector_eq_zero {F : Type*} [CommRing F] {v m : ℕ}
    (key : BlockKeyMaterial F v m) (hm : 0 < m) :
    (mqOfUOVBlock key 0).map (uovBlockOilVector key hm) = 0 :=
  key.publicMap_vanishesOn (uovBlockOilVector key hm)
    (oilEmbed_mem_blockOilSubspace key.oilMatrix _)

/-- **Round-3 UOV block-key oil-vanishing witness:** knowing `uovBlockOilVector key hm` separates
`pure key.publicMap` from `sampleUniformMQ F (v + m) m` with exact advantage `1 - |F|^{-m}`. -/
theorem advantage_mqOilVanishingDistinguisher_uovBlock {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {v m : ℕ} (key : BlockKeyMaterial F v m) (hm : 0 < m) :
    Game.advantage
      (mqDistinguishRealGame (pure key.publicMap)
        (mqOilVanishingDistinguisher (uovBlockOilVector key hm)))
      (mqDistinguishUniformGame F (v + m) m
        (mqOilVanishingDistinguisher (uovBlockOilVector key hm))) =
      1 - (Fintype.card F : ℝ≥0)⁻¹ ^ m := by
  refine advantage_mqOilVanishingDistinguisher F (pure key.publicMap)
    (uovBlockOilVector_ne_zero key hm) fun P hP => ?_
  have hEq : P = key.publicMap := by simpa [ProbComp.eval_pure] using hP
  rw [hEq]
  exact uovBlock_publicMap_apply_oilVector_eq_zero key hm

/-- Linear equivalence flattening MAYO's `k`-tuple input space `Fin k → Fin n → F` onto
`Fin (k * n) → F` via `finProdFinEquiv`. -/
@[expose] def mayoInputEquiv (F : Type*) [CommRing F] (k n : ℕ) :
    (Fin (k * n) → F) ≃ₗ[F] (Fin k → Fin n → F) where
  toFun x i j := x (finProdFinEquiv (i, j))
  invFun y idx :=
    let p := finProdFinEquiv.symm idx
    y p.1 p.2
  left_inv x := funext fun idx => congrArg x (finProdFinEquiv.apply_symm_apply idx)
  right_inv y := funext fun i => funext fun j => by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- View MAYO's `whippedMap P E` directly as a `Cslib.MultivariateQuadraticMap F (Fin (k * n))
(Fin m')`. -/
@[expose] def mayoWhippedMQ {F : Type*} [CommRing F] {k n m m' : ℕ}
    (P : Cslib.MultivariateQuadraticMap F (Fin n) (Fin m))
    (E : Fin k → Fin k → ((Fin m → F) →ₗ[F] (Fin m' → F))) :
    Cslib.MultivariateQuadraticMap F (Fin (k * n)) (Fin m') :=
  (whippedMap P E).comp (mayoInputEquiv F k n).toLinearMap

/-- Package MAYO's flattened whipped quadratic map and target as an `MQInstance F (k * n) m'`. -/
@[expose] def mqOfMAYO {F : Type*} [CommRing F] {k n m m' : ℕ}
    (P : Cslib.MultivariateQuadraticMap F (Fin n) (Fin m))
    (E : Fin k → Fin k → ((Fin m → F) →ₗ[F] (Fin m' → F)))
    (target : Fin m' → F) : MQInstance F (k * n) m' where
  map := mayoWhippedMQ P E
  target := target

/-- Whenever `P` vanishes on an oil subspace `O`, MAYO's `mayoWhippedMQ P E` vanishes on the
flattened product oil subspace `(oilProductSpace O k).comap (mayoInputEquiv F k n).toLinearMap`. -/
theorem mayoWhippedMQ_vanishesOn {F : Type*} [CommRing F] {k n m m' : ℕ}
    {P : Cslib.MultivariateQuadraticMap F (Fin n) (Fin m)}
    (E : Fin k → Fin k → ((Fin m → F) →ₗ[F] (Fin m' → F)))
    {O : Submodule F (Fin n → F)} (hP : Cslib.MultivariateQuadraticMap.VanishesOn P O) :
    Cslib.MultivariateQuadraticMap.VanishesOn (mayoWhippedMQ P E)
      ((oilProductSpace O k).comap (mayoInputEquiv F k n).toLinearMap) :=
  (vanishesOn_whippedMap (E := E) hP).comp_comap (mayoInputEquiv F k n).toLinearMap

/-- Diagonal product-oil vector repeating `oVec` across all `k` MAYO input blocks. -/
@[expose] def mayoOilVector (F : Type*) [CommRing F] (k n : ℕ) (oVec : Fin n → F) :
    Fin (k * n) → F :=
  (mayoInputEquiv F k n).symm (fun _ => oVec)

/-- `mayoOilVector F k n oVec` is nonzero whenever `0 < k` and `oVec ≠ 0`. -/
theorem mayoOilVector_ne_zero {F : Type*} [CommRing F] {k n : ℕ} (hk : 0 < k)
    {oVec : Fin n → F} (ho : oVec ≠ 0) :
    mayoOilVector F k n oVec ≠ 0 := by
  intro h0
  have h1 : (fun _ : Fin k => oVec) = 0 := by
    have := congrArg (mayoInputEquiv F k n) h0
    simpa [mayoOilVector] using this
  exact ho (congrFun h1 ⟨0, hk⟩)

/-- `mayoOilVector F k n oVec` lies in the flattened product oil subspace whenever `oVec ∈ O`. -/
theorem mayoOilVector_mem {F : Type*} [CommRing F] {k n : ℕ} {O : Submodule F (Fin n → F)}
    {oVec : Fin n → F} (ho : oVec ∈ O) :
    mayoOilVector F k n oVec ∈
      (oilProductSpace O k).comap (mayoInputEquiv F k n).toLinearMap := by
  change mayoInputEquiv F k n ((mayoInputEquiv F k n).symm fun _ => oVec) ∈ oilProductSpace O k
  rw [LinearEquiv.apply_symm_apply, mem_oilProductSpace]
  exact fun _ => ho

/-- **MAYO-to-MQ product-oil witness:** for any `oVec ∈ O` (`oVec ≠ 0`, `0 < k`),
`mayoOilVector F k n oVec` separates `pure (mayoWhippedMQ P E)` from `sampleUniformMQ F (k * n) m'`
with exact advantage `1 - |F|^{-m'}`. -/
theorem advantage_mqOilVanishingDistinguisher_mayo {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {k n m m' : ℕ}
    {P : Cslib.MultivariateQuadraticMap F (Fin n) (Fin m)}
    (E : Fin k → Fin k → ((Fin m → F) →ₗ[F] (Fin m' → F)))
    {O : Submodule F (Fin n → F)} (hP : Cslib.MultivariateQuadraticMap.VanishesOn P O)
    (hk : 0 < k) {oVec : Fin n → F} (ho_mem : oVec ∈ O) (ho_ne : oVec ≠ 0) :
    Game.advantage
      (mqDistinguishRealGame (pure (mayoWhippedMQ P E))
        (mqOilVanishingDistinguisher (mayoOilVector F k n oVec)))
      (mqDistinguishUniformGame F (k * n) m'
        (mqOilVanishingDistinguisher (mayoOilVector F k n oVec))) =
      1 - (Fintype.card F : ℝ≥0)⁻¹ ^ m' := by
  refine advantage_mqOilVanishingDistinguisher F (pure (mayoWhippedMQ P E))
    (mayoOilVector_ne_zero hk ho_ne) fun Q hQ => ?_
  have hEq : Q = mayoWhippedMQ P E := by simpa [ProbComp.eval_pure] using hQ
  rw [hEq]
  exact mayoWhippedMQ_vanishesOn E hP _ (mayoOilVector_mem ho_mem)

end UOVAndMAYOToMQ

/-! ### 5. Rectangular Polar-Matrix MQ → MinRank Structural Bridge (UOV and MAYO) -/

section PolarMinRankBridge

open Cslib.Crypto.UOV Cslib.Crypto.MAYO

/-- Rectangular `m × n` polar-evaluation matrix `P'(·, v)` of a multivariate quadratic map
`P : F^n → F^m` at vector `v : Fin n → F`: entry `(k, j)` is `P.polarBilin (e_j) v k`. -/
@[expose] def polarEvalMatrix {F : Type*} [CommRing F] {n m : ℕ}
    (P : Cslib.MultivariateQuadraticMap F (Fin n) (Fin m)) (v : Fin n → F) :
    Matrix (Fin m) (Fin n) F :=
  Matrix.of fun k j => P.polarBilin (Pi.single j 1) v k

/-- Basis tuple of `n` rectangular `m × n` polar matrices `i ↦ P'(·, e_i)` whose linear
combinations equal `polarEvalMatrix P v`. -/
@[expose] def polarEvalMatrixBasis {F : Type*} [CommRing F] {n m : ℕ}
    (P : Cslib.MultivariateQuadraticMap F (Fin n) (Fin m)) :
    Fin n → Matrix (Fin m) (Fin n) F :=
  fun i => polarEvalMatrix P (Pi.single i 1)

/-- Matrix-vector multiplication by `polarEvalMatrix P v` evaluates the bilinear polar form
`P.polarBilin x v` (valid in every characteristic). -/
@[simp, scoped grind =]
theorem polarEvalMatrix_mulVec {F : Type*} [CommRing F] {n m : ℕ}
    (P : Cslib.MultivariateQuadraticMap F (Fin n) (Fin m)) (v x : Fin n → F) :
    polarEvalMatrix P v *ᵥ x = P.polarBilin x v := by
  have hx : x = ∑ j : Fin n, x j • Pi.single j 1 := by
    simpa using (Pi.basisFun F (Fin n)).sum_equivFun x |>.symm
  ext k
  conv_rhs => rw [hx, map_sum]
  simp only [polarEvalMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, LinearMap.sum_apply,
    Finset.sum_apply, map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- `linearComb (polarEvalMatrixBasis P) v` equals `polarEvalMatrix P v`. -/
@[simp, scoped grind =]
theorem linearComb_polarEvalMatrixBasis {F : Type*} [CommRing F] {n m : ℕ}
    (P : Cslib.MultivariateQuadraticMap F (Fin n) (Fin m)) (v : Fin n → F) :
    linearComb (polarEvalMatrixBasis P) v = polarEvalMatrix P v := by
  have hv : v = ∑ i : Fin n, v i • Pi.single i 1 := by
    simpa using (Pi.basisFun F (Fin n)).sum_equivFun v |>.symm
  ext k j
  conv_rhs => rw [polarEvalMatrix, Matrix.of_apply, hv, map_sum]
  simp only [linearComb, polarEvalMatrixBasis, polarEvalMatrix, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.of_apply, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]

/-- The homogeneous MinRank instance formed from the `n` rectangular polar basis matrices of `P`
with rank bound `t`. -/
@[expose] def minRankOfMQPolar {F : Type*} [CommRing F] {n m : ℕ}
    (P : Cslib.MultivariateQuadraticMap F (Fin n) (Fin m)) (t : ℕ) :
    MinRankInstance F n m n :=
  MinRankInstance.homogeneous (polarEvalMatrixBasis P) t

/-- Whenever `P` vanishes on an oil subspace `O` and `v ∈ O`, every vector in `O` lies in the
kernel of `(polarEvalMatrix P v).mulVecLin`. -/
theorem le_ker_polarEvalMatrix_of_vanishesOn {F : Type*} [CommRing F] {n m : ℕ}
    {P : Cslib.MultivariateQuadraticMap F (Fin n) (Fin m)} {O : Submodule F (Fin n → F)}
    (hP : Cslib.MultivariateQuadraticMap.VanishesOn P O) {v : Fin n → F} (hv : v ∈ O) :
    O ≤ LinearMap.ker (polarEvalMatrix P v).mulVecLin := by
  intro x hx
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, polarEvalMatrix_mulVec]
  exact hP.polarBilin_eq_zero hx hv

/-- **Rectangular polar-matrix rank bound (any characteristic):** whenever `P : F^n → F^m`
vanishes on an oil subspace `O` and `v ∈ O`, the polar-evaluation matrix `polarEvalMatrix P v` has
rank at most `n - Module.finrank F O`. -/
theorem rank_polarEvalMatrix_le_of_vanishesOn {F : Type*} [Field F] {n m : ℕ}
    {P : Cslib.MultivariateQuadraticMap F (Fin n) (Fin m)} {O : Submodule F (Fin n → F)}
    (hP : Cslib.MultivariateQuadraticMap.VanishesOn P O) {v : Fin n → F} (hv : v ∈ O) :
    (polarEvalMatrix P v).rank ≤ n - Module.finrank F O := by
  have hle : Module.finrank F O ≤
      Module.finrank F (LinearMap.ker (polarEvalMatrix P v).mulVecLin) :=
    Submodule.finrank_mono (le_ker_polarEvalMatrix_of_vanishesOn hP hv)
  have hrn := Matrix.rank_add_finrank_ker_mulVecLin (polarEvalMatrix P v)
  rw [Fintype.card_fin] at hrn
  omega

/-- **Structural MQ-to-MinRank bridge:** every nonzero oil vector `v ∈ O` solves the homogeneous
MinRank instance `minRankOfMQPolar P (n - Module.finrank F O)`. -/
theorem isSolution_minRankOfMQPolar_of_mem {F : Type*} [Field F] {n m : ℕ}
    {P : Cslib.MultivariateQuadraticMap F (Fin n) (Fin m)} {O : Submodule F (Fin n → F)}
    (hP : Cslib.MultivariateQuadraticMap.VanishesOn P O) {v : Fin n → F}
    (hv_mem : v ∈ O) (hv_ne : v ≠ 0) :
    (minRankOfMQPolar P (n - Module.finrank F O)).IsSolution v := by
  rw [minRankOfMQPolar, MinRankInstance.isSolution_homogeneous_iff,
    linearComb_polarEvalMatrixBasis]
  exact ⟨hv_ne, rank_polarEvalMatrix_le_of_vanishesOn hP hv_mem⟩

/-- The coordinate oil subspace `UOV.oilSubspace F v o` has exact dimension `o`. -/
theorem finrank_uovOilSubspace (F : Type) [Field F] (v o : ℕ) :
    Module.finrank F (oilSubspace F v o) = o := by
  let e : oilSubspace F v o ≃ₗ[F] (Fin o → F) :=
    { toFun := fun x j => x.val ⟨v + j.val, by omega⟩
      invFun := fun y =>
        ⟨fun i => if h : i.val < v then 0 else y ⟨i.val - v, by omega⟩,
         fun i hi => by simp [hi]⟩
      left_inv := fun x => Subtype.ext <| funext fun i => by
        dsimp only
        split_ifs with h
        · exact (x.property i h).symm
        · exact congrArg x.val (Fin.ext (by dsimp; omega))
      right_inv := fun y => funext fun j => by
        dsimp only
        have hnot : ¬ (v + j.val < v) := by omega
        simp only [hnot, ↓reduceDIte]
        exact congrArg y (Fin.ext (by dsimp; omega))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- The hidden oil subspace `(oilSubspace F v o).comap key.inputEquiv.toLinearMap` of a UOV
`IdealKeyMaterial` has exact dimension `o`. -/
theorem finrank_uovIdealOilSubspace {F : Type} [Field F] {v o : ℕ}
    (key : IdealKeyMaterial F v o) :
    Module.finrank F ((oilSubspace F v o).comap key.inputEquiv.toLinearMap) = o := by
  let e : ((oilSubspace F v o).comap key.inputEquiv.toLinearMap) ≃ₗ[F] oilSubspace F v o :=
    { toFun := fun x => ⟨key.inputEquiv x.val, x.property⟩
      invFun := fun y => ⟨key.inputEquiv.symm y.val, by
        change key.inputEquiv (key.inputEquiv.symm y.val) ∈ oilSubspace F v o
        simp [y.property]⟩
      left_inv := fun x => Subtype.ext (key.inputEquiv.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (key.inputEquiv.apply_symm_apply y.val)
      map_add' := fun _ _ => Subtype.ext (map_add key.inputEquiv _ _)
      map_smul' := fun c _ => Subtype.ext (map_smul key.inputEquiv c _) }
  rw [e.finrank_eq, finrank_uovOilSubspace]

/-- **UOV ideal-key → MinRank bridge:** every polar-evaluation matrix `P'(·, x)` at a hidden oil
vector `x` has rank at most `v`, and when `0 < o`, `uovIdealOilVector key ho` solves
`minRankOfMQPolar key.publicMap v`. -/
theorem isSolution_minRankOfMQPolar_uovIdeal {F : Type} [Field F] {v o : ℕ}
    (key : IdealKeyMaterial F v o) (ho : 0 < o) :
    (minRankOfMQPolar key.publicMap v).IsSolution (uovIdealOilVector key ho) := by
  have hdim : (v + o) - Module.finrank F ((oilSubspace F v o).comap key.inputEquiv.toLinearMap) =
      v := by
    rw [finrank_uovIdealOilSubspace]
    omega
  have hsol := isSolution_minRankOfMQPolar_of_mem key.publicMap_vanishesOn
    (uovIdealOilVector_mem key ho) (uovIdealOilVector_ne_zero key ho)
  rw [hdim] at hsol
  exact hsol

/-- The Round-3 UOV block oil subspace `blockOilSubspace key.oilMatrix` has exact dimension `m`. -/
theorem finrank_uovBlockOilSubspace {F : Type*} [Field F] {v m : ℕ}
    (O : Matrix (Fin v) (Fin m) F) :
    Module.finrank F (blockOilSubspace O) = m := by
  have hsub : blockOilSubspace O = LinearMap.range (oilEmbed O) := by
    ext z
    simp [mem_blockOilSubspace]
  rw [hsub]
  let e : (Fin m → F) ≃ₗ[F] LinearMap.range (oilEmbed O) :=
    LinearEquiv.ofInjective (oilEmbed O) (oilEmbed_injective O)
  rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- **Round-3 UOV block-key → MinRank bridge:** when `0 < m`, `uovBlockOilVector key hm` solves
`minRankOfMQPolar key.publicMap v` (rank bound `≤ v`). -/
theorem isSolution_minRankOfMQPolar_uovBlock {F : Type*} [Field F] {v m : ℕ}
    (key : BlockKeyMaterial F v m) (hm : 0 < m) :
    (minRankOfMQPolar key.publicMap v).IsSolution (uovBlockOilVector key hm) := by
  have hdim : (v + m) - Module.finrank F (blockOilSubspace key.oilMatrix) = v := by
    rw [finrank_uovBlockOilSubspace]
    omega
  have hsol := isSolution_minRankOfMQPolar_of_mem key.publicMap_vanishesOn
    (oilEmbed_mem_blockOilSubspace key.oilMatrix _) (uovBlockOilVector_ne_zero key hm)
  rw [hdim] at hsol
  exact hsol

/-- The flattened MAYO product oil subspace has exact dimension `k * Module.finrank F O`. -/
theorem finrank_mayoOilProductSpace {F : Type*} [Field F] {k n : ℕ}
    (O : Submodule F (Fin n → F)) :
    Module.finrank F ((oilProductSpace O k).comap (mayoInputEquiv F k n).toLinearMap) =
      k * Module.finrank F O := by
  let e1 : ((oilProductSpace O k).comap (mayoInputEquiv F k n).toLinearMap) ≃ₗ[F]
      oilProductSpace O k :=
    { toFun := fun x => ⟨mayoInputEquiv F k n x.val, x.property⟩
      invFun := fun y => ⟨(mayoInputEquiv F k n).symm y.val, by
        change mayoInputEquiv F k n ((mayoInputEquiv F k n).symm y.val) ∈ oilProductSpace O k
        simp [y.property]⟩
      left_inv := fun x => Subtype.ext ((mayoInputEquiv F k n).symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext ((mayoInputEquiv F k n).apply_symm_apply y.val)
      map_add' := fun _ _ => Subtype.ext (map_add (mayoInputEquiv F k n) _ _)
      map_smul' := fun c _ => Subtype.ext (map_smul (mayoInputEquiv F k n) c _) }
  let e2 : oilProductSpace O k ≃ₗ[F] (Fin k → O) :=
    { toFun := fun y i => ⟨y.val i, (mem_oilProductSpace.mp y.property) i⟩
      invFun := fun z => ⟨fun i => (z i).val, mem_oilProductSpace.mpr fun i => (z i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [(e1.trans e2).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- **MAYO whipped-map → MinRank bridge:** whenever `P` vanishes on an oil subspace `O` and
`oVec ∈ O` is nonzero (`0 < k`), `mayoOilVector F k n oVec` solves
`minRankOfMQPolar (mayoWhippedMQ P E) (k * n - k * Module.finrank F O)`. -/
theorem isSolution_minRankOfMQPolar_mayo {F : Type*} [Field F] {k n m m' : ℕ}
    {P : Cslib.MultivariateQuadraticMap F (Fin n) (Fin m)}
    (E : Fin k → Fin k → ((Fin m → F) →ₗ[F] (Fin m' → F)))
    {O : Submodule F (Fin n → F)} (hP : Cslib.MultivariateQuadraticMap.VanishesOn P O)
    (hk : 0 < k) {oVec : Fin n → F} (ho_mem : oVec ∈ O) (ho_ne : oVec ≠ 0) :
    (minRankOfMQPolar (mayoWhippedMQ P E) (k * n - k * Module.finrank F O)).IsSolution
      (mayoOilVector F k n oVec) := by
  rw [← finrank_mayoOilProductSpace (k := k) O]
  exact isSolution_minRankOfMQPolar_of_mem (mayoWhippedMQ_vanishesOn E hP)
    (mayoOilVector_mem ho_mem) (mayoOilVector_ne_zero hk ho_ne)

end PolarMinRankBridge

end Cslib.Crypto.PostQuantum
