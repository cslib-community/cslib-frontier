/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample
public import CslibFrontier.DataStructure.Memory.TripleFrame
public import CslibFrontier.Probability.KWiseIndependent.DoubleTabulation
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.Loop
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import CslibFrontier.Tactic.Realize

/-!
# Bitstream-Backed Double-Tabulation Evaluator on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024], Sections 5.1 and 5.4,
`arXiv:2310.20536v1`). Connects the arbitrary-offset bitstream view (`BitstreamSample`) to
Thorup's double-tabulation hash `doubleTabHash` ([Thorup2013]):

1. **Bit-level seed extraction (`doubleTabBitsEquiv`, `extractDoubleTabSeed`)**: identifies a
   contiguous `c * d * 2 ^ b * b + d * 2 ^ b * M`-bit slice of a `Bitstream` with a seed pair
   `DoubleTabTopSeed c d b × DoubleTabBotSeed d b M`, proving exact agreement with `extractBits`
   (`extractDoubleTabSeed_eq_doubleTabBitsEquiv`) and word-range framing
   (`extractDoubleTabSeed_congr`).
2. **Zero-scratch Word-RAM evaluator (`evalDoubleTabGenProg`)**: evaluates `doubleTabHash` directly
   from `(streamBase, seedBitOff)` via `Bitstream.readBitsAtGenProg` using zero scratch memory words
   and at most `(2 * c + 2) * d` memory reads, certified with a read-only `Memory.FramedTriple`
   (`evalDoubleTabGenProg_framedTriple`) and a parameter-free (`¬ReadsWidth`) `Realizes .exact`
   certificate (`realizes_evalDoubleTabGen`) across all boundary cases (`c = 0`, `d = 0`, `b = 0`,
   `M = 0`, and full word-width `M = w`).

Both the bitstream-backed seed equivalence and the arbitrary-offset `Memory.Prog` evaluator are
original formalization infrastructure over `Bitstream`, `BitstreamSample`, and `DoubleTabulation`.

## Main definitions

* `doubleTabBitsEquiv`, `extractDoubleTabSeed`: bit-level bijection and bitstream seed extractor for
  `DoubleTabTopSeed c d b × DoubleTabBotSeed d b M`.
* `DoubleTabEvalParams`, `encDoubleTabEvalParams`, `EvalDoubleTabPre`, `evalDoubleTabGenProg`:
  minimal 7-word parameter record, safety domain, and parameter-free `Memory.Prog` evaluator.

## Main results

* `extractDoubleTabSeed_eq_doubleTabBitsEquiv`, `extractDoubleTabSeed_congr`: exact agreement with
  `doubleTabBitsEquiv ∘ extractBits` and word-range congruence.
* `evalDoubleTabGenProg_framedTriple`: read-only `Memory.FramedTriple` specification with cost
  `≤ (2 * dp.c + 2) * dp.d` and exact `doubleTabHash` refinement.
* `realizes_evalDoubleTabGen`: uniform parameter-free `Realizes .exact` certificate with zero
  residual local work.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
* [M. Thorup, *Simple Tabulation, Fast Expanders, Double Tabulation,
  and High Independence*][Thorup2013]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DoubleTabEvalProg

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample
open Cslib.Probability
open scoped BigOperators

/-! ## Section 1: Bitstream seed equivalence and extraction -/

private theorem topRow_lt {c d i j : ℕ} (hi : i < c) (hj : j < d) :
    j * c + i < c * d := by
  simpa only [Nat.mul_comm] using Nat.mul_add_lt_mul_of_lt_of_lt hj hi

private theorem topEntry_lt {c d b i j ch : ℕ} (hi : i < c) (hj : j < d) (hch : ch < 2 ^ b) :
    (j * c + i) * 2 ^ b + ch < c * d * 2 ^ b := by
  simpa only [Nat.mul_comm (2 ^ b)] using Nat.mul_add_lt_mul_of_lt_of_lt (topRow_lt hi hj) hch

private theorem botEntry_lt {d b j y : ℕ} (hj : j < d) (hy : y < 2 ^ b) :
    j * 2 ^ b + y < d * 2 ^ b := by
  simpa only [Nat.mul_comm (2 ^ b)] using Nat.mul_add_lt_mul_of_lt_of_lt hj hy

private theorem topBitPos_lt {off c d b M idx : ℕ}
    (hd : 0 < d) (hM : 0 < M) (hidx : idx < c * d * 2 ^ b) :
    off + idx * b < off + c * d * 2 ^ b * b + d * 2 ^ b * M := by
  have hle : idx * b ≤ c * d * 2 ^ b * b := Nat.mul_le_mul_right b hidx.le
  have hpos : 0 < d * 2 ^ b * M := Nat.mul_pos (Nat.mul_pos hd (Nat.two_pow_pos b)) hM
  omega

private theorem botBitPos_lt {off topBits d b M idx : ℕ}
    (hM : 0 < M) (hidx : idx < d * 2 ^ b) :
    off + topBits + idx * M < off + topBits + d * 2 ^ b * M :=
  Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hidx hM) _

private def dtTopIdxEquiv (c d b : ℕ) :
    (Fin c × Fin d × Fin (2 ^ b)) ≃ Fin (c * d * 2 ^ b) :=
  ((Equiv.prodAssoc (Fin c) (Fin d) (Fin (2 ^ b))).symm.trans
    (Equiv.prodCongr ((Equiv.prodComm (Fin c) (Fin d)).trans finProdFinEquiv)
      (Equiv.refl (Fin (2 ^ b))))).trans
    (finProdFinEquiv.trans (finCongr (by ring)))

private theorem val_dtTopIdxEquiv (c d b : ℕ) (i : Fin c) (j : Fin d) (ch : Fin (2 ^ b)) :
    (dtTopIdxEquiv c d b (i, j, ch)).val = (j.val * c + i.val) * 2 ^ b + ch.val := by
  simp only [dtTopIdxEquiv, Equiv.trans_apply, Equiv.prodAssoc_symm_apply,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    Equiv.refl_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]
  ring

private def chunkBitsEquiv (n k : ℕ) : (Fin (n * k) → Fin 2) ≃ (Fin n → Fin (2 ^ k)) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl (Fin 2))).trans
    ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => finFunctionFinEquiv))

private theorem chunkBitsEquiv_extractBits {streamBase bitOff n k w : ℕ} (hkw : k ≤ w)
    (mem : ℕ → ℕ) (idx : Fin n) :
    (chunkBitsEquiv n k (extractBits streamBase bitOff (n * k) w mem) idx).val =
      readBitsAt streamBase (bitOff + idx.val * k) k w mem := by
  simp only [chunkBitsEquiv, Equiv.trans_apply, Equiv.piCongrRight_apply, Equiv.curry_apply]
  rw [← finFunctionFinEquiv_extractBits hkw]
  refine congrArg (fun f => (finFunctionFinEquiv f).val) (funext fun r => Fin.ext ?_)
  dsimp only [Function.curry, Function.comp_apply, Equiv.arrowCongr, Equiv.coe_fn_mk,
    Equiv.refl_apply, Equiv.symm_symm, extractBits]
  rw [finProdFinEquiv_apply_val]
  congr 1
  ring

/-- Canonical bijection identifying `c * d * 2 ^ b * b + d * 2 ^ b * M` raw bits with a
double-tabulation seed pair `DoubleTabTopSeed c d b × DoubleTabBotSeed d b M`. -/
def doubleTabBitsEquiv (c d b M : ℕ) :
    (Fin (c * d * 2 ^ b * b + d * 2 ^ b * M) → Fin 2) ≃
      DoubleTabTopSeed c d b × DoubleTabBotSeed d b M :=
  let topEq : (Fin (c * d * 2 ^ b * b) → Fin 2) ≃ DoubleTabTopSeed c d b :=
    (chunkBitsEquiv (c * d * 2 ^ b) b).trans
      ((Equiv.arrowCongr (dtTopIdxEquiv c d b).symm (Equiv.refl _)).trans
        ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => Equiv.curry _ _ _)))
  let botEq : (Fin (d * 2 ^ b * M) → Fin 2) ≃ DoubleTabBotSeed d b M :=
    (chunkBitsEquiv (d * 2 ^ b) M).trans
      ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _))
  (Fin.appendEquiv (c * d * 2 ^ b * b) (d * 2 ^ b * M)).symm.trans (Equiv.prodCongr topEq botEq)

/-- Extract a double-tabulation seed pair `(T₁, T₂)` from bitstream slice
`[seedBitOff, seedBitOff + c * d * 2 ^ b * b + d * 2 ^ b * M)` at `streamBase`. -/
@[expose] def extractDoubleTabSeed (streamBase seedBitOff c d b M w : ℕ) (mem : ℕ → ℕ) :
    DoubleTabTopSeed c d b × DoubleTabBotSeed d b M :=
  (fun i j ch =>
    ⟨readBitsAt streamBase (seedBitOff + ((j.val * c + i.val) * 2 ^ b + ch.val) * b) b w mem,
      readBitsAt_lt _ _ b _ _⟩,
   fun j y =>
    ⟨readBitsAt streamBase
      (seedBitOff + c * d * 2 ^ b * b + (j.val * 2 ^ b + y.val) * M) M w mem,
      readBitsAt_lt _ _ M _ _⟩)

/-- `extractDoubleTabSeed` equals `doubleTabBitsEquiv` applied to the underlying raw bit slice
`extractBits`, whenever `b ≤ w` and `M ≤ w`. -/
theorem extractDoubleTabSeed_eq_doubleTabBitsEquiv {streamBase seedBitOff c d b M w : ℕ}
    (hb : b ≤ w) (hM : M ≤ w) (mem : ℕ → ℕ) :
    extractDoubleTabSeed streamBase seedBitOff c d b M w mem =
      doubleTabBitsEquiv c d b M
        (extractBits streamBase seedBitOff (c * d * 2 ^ b * b + d * 2 ^ b * M) w mem) := by
  dsimp only [extractDoubleTabSeed, doubleTabBitsEquiv, Equiv.trans_apply]
  rw [appendEquiv_symm_extractBits, Equiv.prodCongr_apply, Prod.map_apply]
  refine Prod.ext (funext fun i => funext fun j => funext fun ch => Fin.ext ?_)
    (funext fun j => funext fun y => Fin.ext ?_)
  · simp only [Equiv.trans_apply, Equiv.piCongrRight_apply, Equiv.curry_apply, Pi.map_apply,
      Function.curry_apply, Equiv.arrowCongr_apply, Equiv.symm_symm, Function.comp_apply,
      Equiv.refl_apply]
    simpa only [val_dtTopIdxEquiv] using
      (chunkBitsEquiv_extractBits hb mem (dtTopIdxEquiv c d b (i, j, ch))).symm
  · have hidx : (finProdFinEquiv (j, y)).val = j.val * 2 ^ b + y.val := by
      rw [finProdFinEquiv_apply_val]
      ring
    simp only [Equiv.trans_apply, Equiv.curry_apply, Function.curry_apply,
      Equiv.arrowCongr_apply, Equiv.symm_symm, Function.comp_apply, Equiv.refl_apply]
    simpa only [hidx] using (chunkBitsEquiv_extractBits hM mem (finProdFinEquiv (j, y))).symm

/-- `extractDoubleTabSeed` depends only on words in
`[streamBase, streamBase + packedWords totalBits 1 w)`. -/
theorem extractDoubleTabSeed_congr {streamBase seedBitOff c d b M w totalBits : ℕ}
    {mem mem' : ℕ → ℕ} (hw : 0 < w)
    (hbd : seedBitOff + c * d * 2 ^ b * b + d * 2 ^ b * M ≤ totalBits)
    (heq : ∀ a, streamBase ≤ a → a < streamBase + packedWords totalBits 1 w → mem' a = mem a) :
    extractDoubleTabSeed streamBase seedBitOff c d b M w mem' =
      extractDoubleTabSeed streamBase seedBitOff c d b M w mem := by
  refine Prod.ext (funext fun i => funext fun j => funext fun ch => Fin.ext ?_)
    (funext fun j => funext fun y => Fin.ext ?_)
  · rcases Nat.eq_zero_or_pos b with rfl | hb_pos
    · simp [extractDoubleTabSeed, readBitsAt, readBitSlice]
    · have hidx := topEntry_lt i.isLt j.isLt ch.isLt
      have hpos : seedBitOff + ((j.val * c + i.val) * 2 ^ b + ch.val) * b < totalBits :=
        (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hidx hb_pos) _).trans_le (by omega)
      exact readBitsAt_congr hw hpos heq
  · rcases Nat.eq_zero_or_pos M with rfl | hM_pos
    · simp [extractDoubleTabSeed, readBitsAt, readBitSlice]
    · have hpos := (botBitPos_lt (off := seedBitOff) (topBits := c * d * 2 ^ b * b) hM_pos
        (botEntry_lt j.isLt y.isLt)).trans_le hbd
      exact readBitsAt_congr hw hpos heq

/-! ## Section 2: Bitstream-backed `doubleTabHash` evaluator -/

/-- Minimal 7-word runtime parameter record for bitstream-backed `doubleTabHash` evaluation. -/
structure DoubleTabEvalParams where
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Base word address of the seed bitstream. -/
  streamBase : ℕ
  /-- Starting bit offset of `T₁` in `streamBase`. -/
  seedBitOff : ℕ
  /-- Input character count `c`. -/
  c : ℕ
  /-- Intermediate tuple length `d`. -/
  d : ℕ
  /-- Character bit-width `b`. -/
  b : ℕ
  /-- Output bit-width `M`. -/
  outBits : ℕ
  deriving DecidableEq

/-- Faithful 7-word register encoding of `DoubleTabEvalParams`. -/
word_enc_structure encDoubleTabEvalParams : DoubleTabEvalParams where
  w : wordWords, streamBase : wordWords, seedBitOff : wordWords,
  c : wordWords, d : wordWords, b : wordWords, outBits : wordWords

instance : WordEncoding DoubleTabEvalParams := ⟨7, encDoubleTabEvalParams⟩

/-- Safety domain for `evalDoubleTabGenProg`. Requires bitstream frontier containment because
`evalDoubleTabGenProg` delegates arbitrary-offset reads to `Bitstream.readBitsAtGenProg`
(`BitAccessPre`). -/
@[expose] def EvalDoubleTabPre (w : ℕ) : DoubleTabEvalParams × ℕ → Memory.State → Prop
  | (dp, _zVal), s =>
    ∃ totalBits,
      dp.w = w ∧ dp.b < w ∧ dp.outBits ≤ w ∧
      Fits w (dp.c * dp.d * 2 ^ dp.b) ∧
      Fits w (dp.d * 2 ^ dp.b) ∧
      Fits w (dp.seedBitOff + dp.c * dp.d * 2 ^ dp.b * dp.b + dp.d * 2 ^ dp.b * dp.outBits) ∧
      dp.seedBitOff + dp.c * dp.d * 2 ^ dp.b * dp.b + dp.d * 2 ^ dp.b * dp.outBits ≤ totalBits ∧
      dp.streamBase + packedWords totalBits 1 w ≤ s.frontier

private abbrev DtInnerEnv := (DoubleTabEvalParams × ℕ) × (ℕ × ℕ)

private abbrev DtOuterEnv := (DoubleTabEvalParams × ℕ) × ((ℕ × ℕ) × ℕ)

private def dtInnerStepProg : DtInnerEnv × ((ℕ × ℕ) × ℕ) → Memory.Prog ((ℕ × ℕ) × ℕ)
  | (((dp, j), (twoPowB, maskB)), ((i, curZ), accY)) => do
    let ch ← pure (curZ &&& maskB)
    let entryIdx ← pure ((j * dp.c + i) * twoPowB + ch)
    let bitPos ← pure (dp.seedBitOff + entryIdx * dp.b)
    let t1 ← readBitsAtGenProg ⟨dp.streamBase, bitPos, dp.b, dp.w⟩
    pure ((i + 1, curZ >>> dp.b), accY ^^^ t1)

private def DtInnerPre (w : ℕ) : DtInnerEnv × ((ℕ × ℕ) × ℕ) → Memory.State → Prop
  | (((dp, j), (twoPowB, maskB)), ((i, _curZ), accY)), s =>
    EvalDoubleTabPre w (dp, 0) s ∧
    0 < dp.outBits ∧ twoPowB = 2 ^ dp.b ∧ maskB = 2 ^ dp.b - 1 ∧
    j < dp.d ∧ i < dp.c ∧ accY < 2 ^ dp.b

private theorem realizes_dtInnerStep :
    Realizes .exact dtInnerStepProg
      (WordEncoding.encode (α := DtInnerEnv × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      DtInnerPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  all_goals (
    rcases d with ⟨⟨⟨dp, j⟩, ⟨twoPowB, maskB⟩⟩, ⟨⟨i, curZ⟩, accY⟩⟩
    obtain ⟨⟨totalBits, hw_eq, hb_lt, hM_le, hfit_top, hfit_bot, hfit_end, hbd, hfr⟩,
      hM_pos, htp_eq, hmb_eq, hj, hi, hacc⟩ := h
    subst hw_eq htp_eq hmb_eq
    have hw_pos : 0 < dp.w := by omega
    have hch_lt : curZ &&& (2 ^ dp.b - 1) < 2 ^ dp.b := Nat.and_two_pow_sub_one_lt curZ dp.b
    have hrow : j * dp.c + i < dp.c * dp.d := topRow_lt hi hj
    have hentry : (j * dp.c + i) * 2 ^ dp.b + (curZ &&& (2 ^ dp.b - 1)) < dp.c * dp.d * 2 ^ dp.b :=
      topEntry_lt hi hj hch_lt
    have hbp_end := topBitPos_lt (off := dp.seedBitOff) (Nat.lt_of_le_of_lt (Nat.zero_le _) hj)
      hM_pos hentry
    have hpowb : Fits dp.w (2 ^ dp.b) := Nat.pow_lt_pow_right Nat.one_lt_two hb_lt
    dsimp only [BitAccessPre] at *)
  all_goals first
    | exact hfit_top.of_le (Nat.le_trans hrow.le (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))
    | exact hfit_top.of_le hentry.le
    | exact hfit_end.of_le (by omega)
    | exact ⟨totalBits, rfl, hw_pos, hb_lt.le, hbp_end.trans_le hbd, hfr⟩
    | exact hfit_top.of_le (Nat.le_trans (Nat.succ_le_of_lt hi)
        (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hj))
          (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))))
    | (simp only [clientResult_readBitsAtGenProg]
       exact hpowb.of_le (Nat.xor_lt_two_pow hacc (readBitsAt_lt _ _ _ _ _)).le)

private def dtInnerLoopProg : (DtInnerEnv × ((ℕ × ℕ) × ℕ)) × ℕ → Memory.Prog ((ℕ × ℕ) × ℕ)
  | ((env, st₀), fuel) => iterate dtInnerStepProg env fuel st₀

private theorem realizes_dtInnerLoop :
    Realizes .exact dtInnerLoopProg
      (WordEncoding.encode (α := (DtInnerEnv × ((ℕ × ℕ) × ℕ)) × ℕ))
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (fun w ((env, st₀), fuel) s =>
        iterationSafe dtInnerStepProg DtInnerPre w env fuel st₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ (WordEncoding.encode (α := DtInnerEnv))
    (WordEncoding.encode (α := (ℕ × ℕ) × ℕ)) realizes_dtInnerStep fun _ _ => by
      simp only [dtInnerStepProg, pure_bind, memoryCost_bind', memoryCost_readBitsAtGenProg,
        memoryCost_pure]
      omega

private def finXorPrefix {k n : ℕ} (f : Fin n → Fin (2 ^ k)) (m : ℕ) (hm : m ≤ n) : Fin (2 ^ k) :=
  BitString.equivFin k (∑ i : Fin m, (BitString.equivFin k).symm (f (Fin.castLE hm i)))

private theorem val_finXorPrefix_zero {k n : ℕ} (f : Fin n → Fin (2 ^ k)) :
    (finXorPrefix f 0 (Nat.zero_le n)).val = 0 := by
  dsimp only [finXorPrefix]
  rw [Finset.univ_eq_empty, Finset.sum_empty]
  exact BitString.val_equivFin_false k

private theorem val_finXorPrefix_succ {k n : ℕ} (f : Fin n → Fin (2 ^ k)) {m : ℕ}
    (hm : m + 1 ≤ n) :
    (finXorPrefix f (m + 1) hm).val =
      (finXorPrefix f m (Nat.le_of_succ_le hm)).val ^^^ (f ⟨m, hm⟩).val := by
  dsimp only [finXorPrefix]
  rw [Fin.sum_univ_castSucc, BitString.val_equivFin_add, Equiv.apply_symm_apply]
  rfl

private theorem dtInnerLoop_core {w totalBits U : ℕ} {dp : DoubleTabEvalParams}
    {j : Fin dp.d} {z : Fin U} {s₀ : Memory.State}
    {safe : ℕ → DtInnerEnv × ((ℕ × ℕ) × ℕ) → Memory.State → Prop}
    (hw_eq : dp.w = w) (hw : 0 < w) (hM_pos : 0 < dp.outBits)
    (hbd : dp.seedBitOff + dp.c * dp.d * 2 ^ dp.b * dp.b +
      dp.d * 2 ^ dp.b * dp.outBits ≤ totalBits)
    (hfr : dp.streamBase + packedWords totalBits 1 w ≤ s₀.frontier)
    (hsafe : ∀ i < dp.c, ∀ curZ accY, accY < 2 ^ dp.b →
      safe w (((dp, j.val), (2 ^ dp.b, 2 ^ dp.b - 1)), ((i, curZ), accY)) s₀) :
    let T₁ := (extractDoubleTabSeed dp.streamBase dp.seedBitOff dp.c dp.d dp.b dp.outBits w
      s₀.mem).1
    let env := ((dp, j.val), (2 ^ dp.b, 2 ^ dp.b - 1))
    iterationSafe dtInnerStepProg safe w env dp.c ((0, z.val), 0) s₀ ∧
    Memory.FramedTriple w s₀ (dtInnerLoopProg ((env, ((0, z.val), 0)), dp.c)) (2 * dp.c) ∅
      fun r t => r.2 = (simpleTabTuple T₁ (charDigits dp.c dp.b z) j).val ∧ t = s₀ := by
  intro T₁ env
  let f : Fin dp.c → Fin (2 ^ dp.b) := fun i => T₁ i j (charDigits dp.c dp.b z i)
  refine Memory.FramedTriple.iterate
    (fun k st t =>
      ∃ hk : k ≤ dp.c,
        st = ((k, z.val >>> (k * dp.b)), (finXorPrefix f k hk).val) ∧ t = s₀)
    ⟨Nat.zero_le _, by simp [val_finXorPrefix_zero], rfl⟩
    (fun k hk st t ⟨_, hst, ht⟩ _ => by
      subst hst ht
      refine ⟨hsafe k hk _ _ (finXorPrefix f k hk.le).isLt, ?_⟩
      set ch := charDigits dp.c dp.b z ⟨k, hk⟩
      set bp := dp.seedBitOff + ((j.val * dp.c + k) * 2 ^ dp.b + ch.val) * dp.b
      have hbp_lt : bp < totalBits :=
        (topBitPos_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt) hM_pos
          (topEntry_lt hk j.isLt ch.isLt)).trans_le hbd
      have hR := readBitsAtGenProg_framedTriple (a := ⟨dp.streamBase, bp, dp.b, dp.w⟩)
        hw_eq hw hbp_lt hfr
      unfold dtInnerStepProg
      simp only [pure_bind]
      refine (hR.call (c₂ := 0) subset_rfl fun r₁ t₁ hr₁ _ => ?_).mono (by omega) fun _ _ h => h
      rw [hr₁.1, hr₁.2]
      refine Memory.FramedTriple.pure ⟨hk, Prod.ext (Prod.ext rfl ?_) ?_, rfl⟩
      · rw [Nat.add_mul, Nat.one_mul, Nat.shiftRight_add]
      · rw [val_finXorPrefix_succ f hk]
        rfl)
    (fun r t ⟨_, hr, ht⟩ _ => ⟨by
      rw [hr]
      rfl, ht⟩)

private def dtOuterStepProg : DtOuterEnv × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (((dp, zVal), ((twoPowB, maskB), botBitOff)), (j, accOut)) => do
    let innerRes ← dtInnerLoopProg ((((dp, j), (twoPowB, maskB)), ((0, zVal), 0)), dp.c)
    let botIdx ← pure (j * twoPowB + innerRes.2)
    let botPos ← pure (botBitOff + botIdx * dp.outBits)
    let t2 ← readBitsAtGenProg ⟨dp.streamBase, botPos, dp.outBits, dp.w⟩
    pure (j + 1, accOut ^^^ t2)

private def DtOuterPre (w : ℕ) : DtOuterEnv × (ℕ × ℕ) → Memory.State → Prop
  | (((dp, _zVal), ((twoPowB, maskB), botBitOff)), (j, accOut)), s =>
    EvalDoubleTabPre w (dp, 0) s ∧
    0 < dp.outBits ∧ twoPowB = 2 ^ dp.b ∧ maskB = 2 ^ dp.b - 1 ∧
    botBitOff = dp.seedBitOff + dp.c * dp.d * 2 ^ dp.b * dp.b ∧
    j < dp.d ∧ accOut < 2 ^ dp.outBits

private theorem realizes_dtOuterStep :
    Realizes .exact dtOuterStepProg
      (WordEncoding.encode (α := DtOuterEnv × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      DtOuterPre (fun _ _ => 0) := by
  realize [realizes_dtInnerLoop, realizes_readBitsAtGen]
  all_goals (
    rcases d with ⟨⟨⟨dp, zVal⟩, ⟨⟨twoPowB, maskB⟩, botBitOff⟩⟩, ⟨j, accOut⟩⟩
    obtain ⟨hpre, hM_pos, htp_eq, hmb_eq, hbo_eq, hj, hacc⟩ := h
    have hpre' := hpre
    obtain ⟨totalBits, hw_eq, hb_lt, hM_le, hfit_top, hfit_bot, hfit_end, hbd, hfr⟩ := hpre
    subst hw_eq htp_eq hmb_eq hbo_eq
    have hw_pos : 0 < dp.w := by omega
    obtain ⟨hsafe_in, hft_in⟩ := dtInnerLoop_core (z := ⟨zVal, Nat.lt_succ_self zVal⟩)
      (j := ⟨j, hj⟩) (safe := DtInnerPre) rfl hw_pos hM_pos hbd hfr
      (fun _ hi _ _ haccY => ⟨hpre', hM_pos, rfl, rfl, hj, hi, haccY⟩)
    obtain ⟨_, _, _, hr_in, hs_in⟩ := framedTriple_iff_realization.mp hft_in
    have hy_lt : ((Memory.spec 0).clientResult s
        (dtInnerLoopProg ((((dp, j), (2 ^ dp.b, 2 ^ dp.b - 1)), ((0, zVal), 0)), dp.c))).2 <
        2 ^ dp.b := by
      rw [hr_in]
      exact (simpleTabTuple _ _ _).isLt
    have hbot_idx := botEntry_lt hj hy_lt
    have hbot_pos := botBitPos_lt (off := dp.seedBitOff) (topBits := dp.c * dp.d * 2 ^ dp.b * dp.b)
      hM_pos hbot_idx
    dsimp only [BitAccessPre] at *)
  all_goals first
    | exact hsafe_in
    | exact hfit_bot.of_le hbot_idx.le
    | exact hfit_end.of_le (by omega)
    | (rw [hs_in]
       exact ⟨totalBits, rfl, hw_pos, hM_le, hbot_pos.trans_le hbd, hfr⟩)
    | exact hfit_bot.of_le (Nat.le_trans (Nat.succ_le_of_lt hj)
        (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))
    | (simp only [clientResult_readBitsAtGenProg]
       exact (Nat.xor_lt_two_pow hacc (readBitsAt_lt _ _ _ _ _)).trans_le
         (Nat.pow_le_pow_right two_pos hM_le))

private def dtOuterLoopProg : (DtOuterEnv × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((env, st₀), fuel) => iterate dtOuterStepProg env fuel st₀

private theorem realizes_dtOuterLoop :
    Realizes .exact dtOuterLoopProg
      (WordEncoding.encode (α := (DtOuterEnv × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w ((env, st₀), fuel) s =>
        iterationSafe dtOuterStepProg DtOuterPre w env fuel st₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ (WordEncoding.encode (α := DtOuterEnv))
    (WordEncoding.encode (α := ℕ × ℕ)) realizes_dtOuterStep fun _ _ => by
      simp only [dtOuterStepProg, pure_bind, memoryCost_bind', memoryCost_readBitsAtGenProg,
        memoryCost_pure]
      omega

private theorem dtOuterLoop_core {w totalBits U : ℕ} {dp : DoubleTabEvalParams}
    {z : Fin U} {s₀ : Memory.State}
    {safe : ℕ → DtOuterEnv × (ℕ × ℕ) → Memory.State → Prop}
    (hw_eq : dp.w = w) (hw : 0 < w) (hM_pos : 0 < dp.outBits)
    (hbd : dp.seedBitOff + dp.c * dp.d * 2 ^ dp.b * dp.b +
      dp.d * 2 ^ dp.b * dp.outBits ≤ totalBits)
    (hfr : dp.streamBase + packedWords totalBits 1 w ≤ s₀.frontier)
    (hsafe : ∀ j < dp.d, ∀ accOut, accOut < 2 ^ dp.outBits →
      safe w (((dp, z.val), ((2 ^ dp.b, 2 ^ dp.b - 1),
        dp.seedBitOff + dp.c * dp.d * 2 ^ dp.b * dp.b)), (j, accOut)) s₀) :
    let θ := extractDoubleTabSeed dp.streamBase dp.seedBitOff dp.c dp.d dp.b dp.outBits w s₀.mem
    let env := ((dp, z.val), ((2 ^ dp.b, 2 ^ dp.b - 1),
      dp.seedBitOff + dp.c * dp.d * 2 ^ dp.b * dp.b))
    iterationSafe dtOuterStepProg safe w env dp.d (0, 0) s₀ ∧
    Memory.FramedTriple w s₀ (dtOuterLoopProg ((env, (0, 0)), dp.d)) ((2 * dp.c + 2) * dp.d) ∅
      fun r t => r.2 = (doubleTabHash dp.c dp.d dp.b U dp.outBits θ.1 θ.2 z).val ∧ t = s₀ := by
  intro θ env
  let g : Fin dp.d → Fin (2 ^ dp.outBits) :=
    fun j => θ.2 j (simpleTabTuple θ.1 (charDigits dp.c dp.b z) j)
  refine Memory.FramedTriple.iterate
    (fun k st t =>
      ∃ hk : k ≤ dp.d, st = (k, (finXorPrefix g k hk).val) ∧ t = s₀)
    ⟨Nat.zero_le _, by simp [val_finXorPrefix_zero], rfl⟩
    (fun j hj st t ⟨_, hst, ht⟩ _ => by
      subst hst ht
      refine ⟨hsafe j hj _ (finXorPrefix g j hj.le).isLt, ?_⟩
      have hIn := (dtInnerLoop_core (z := z) (j := ⟨j, hj⟩) (safe := fun _ _ _ => True)
        hw_eq hw hM_pos hbd hfr (fun _ _ _ _ _ => trivial)).2
      set yVal := (simpleTabTuple θ.1 (charDigits dp.c dp.b z) ⟨j, hj⟩).val
      set botPos := dp.seedBitOff + dp.c * dp.d * 2 ^ dp.b * dp.b +
        (j * 2 ^ dp.b + yVal) * dp.outBits
      have hbot_lt : botPos < totalBits :=
        (botBitPos_lt hM_pos (botEntry_lt hj (simpleTabTuple _ _ _).isLt)).trans_le hbd
      have hR := readBitsAtGenProg_framedTriple (a := ⟨dp.streamBase, botPos, dp.outBits, dp.w⟩)
        hw_eq hw hbot_lt hfr
      unfold dtOuterStepProg
      simp only [pure_bind]
      refine (hIn.call (c₂ := 2) subset_rfl fun r₁ t₁ hr₁ _ => ?_).mono (by omega) fun _ _ h => h
      rw [hr₁.1, hr₁.2]
      refine (hR.call (c₂ := 0) subset_rfl fun r₂ t₂ hr₂ _ => ?_).mono (by omega) fun _ _ h => h
      rw [hr₂.1, hr₂.2]
      refine Memory.FramedTriple.pure ⟨hj, Prod.ext rfl ?_, rfl⟩
      rw [val_finXorPrefix_succ g hj]
      rfl)
    (fun r t ⟨_, hr, ht⟩ _ => ⟨by
      rw [hr]
      rfl, ht⟩)

/-- Bitstream-backed Word-RAM evaluator for `doubleTabHash` taking `(dp, zVal)`.
Uses zero scratch memory words and at most `(2 * dp.c + 2) * dp.d` memory reads. -/
def evalDoubleTabGenProg : DoubleTabEvalParams × ℕ → Memory.Prog ℕ
  | (dp, zVal) => do
    if 0 < dp.outBits then
      let twoPowB ← pure (1 <<< dp.b)
      let maskB ← pure (twoPowB - 1)
      let topEntries ← pure (dp.c * dp.d * twoPowB)
      let botBitOff ← pure (dp.seedBitOff + topEntries * dp.b)
      let out ← dtOuterLoopProg ((((dp, zVal), ((twoPowB, maskB), botBitOff)), (0, 0)), dp.d)
      pure out.2
    else
      pure 0

/-- Read-only `Memory.FramedTriple` specification of `evalDoubleTabGenProg`:
leaves `s₀` unchanged, performs at most `(2 * dp.c + 2) * dp.d` memory operations, and returns
`(doubleTabHash dp.c dp.d dp.b U dp.outBits θ.1 θ.2 z).val` for all `c, d, b, outBits` (including
`0` boundaries). -/
theorem evalDoubleTabGenProg_framedTriple {w totalBits U : ℕ} {dp : DoubleTabEvalParams}
    {z : Fin U} {s₀ : Memory.State}
    (hw_eq : dp.w = w) (hw : 0 < w)
    (hbd : dp.seedBitOff + dp.c * dp.d * 2 ^ dp.b * dp.b +
      dp.d * 2 ^ dp.b * dp.outBits ≤ totalBits)
    (hfr : dp.streamBase + packedWords totalBits 1 w ≤ s₀.frontier) :
    let θ := extractDoubleTabSeed dp.streamBase dp.seedBitOff dp.c dp.d dp.b dp.outBits w s₀.mem
    Memory.FramedTriple w s₀ (evalDoubleTabGenProg (dp, z.val)) ((2 * dp.c + 2) * dp.d) ∅
      fun r t => r = (doubleTabHash dp.c dp.d dp.b U dp.outBits θ.1 θ.2 z).val ∧ t = s₀ := by
  intro θ
  unfold evalDoubleTabGenProg
  dsimp only
  split_ifs with hM_pos
  · have hsh : 1 <<< dp.b = 2 ^ dp.b := by rw [Nat.shiftLeft_eq, one_mul]
    simp only [pure_bind, hsh]
    have hOut := (dtOuterLoop_core (z := z) (safe := fun _ _ _ => True)
      hw_eq hw hM_pos hbd hfr (fun _ _ _ _ => trivial)).2
    refine (hOut.call (c₂ := 0) subset_rfl fun r t hr _ => ?_).mono (by omega) fun _ _ h => h
    exact Memory.FramedTriple.pure hr
  · have hM0 : dp.outBits = 0 := by omega
    refine (Memory.FramedTriple.pure (w := w) (s := s₀) (S := ∅) ⟨?_, rfl⟩).mono (Nat.zero_le _)
      fun _ _ h => h
    have hlt := (doubleTabHash dp.c dp.d dp.b U dp.outBits θ.1 θ.2 z).isLt
    have h1 : 2 ^ dp.outBits = 1 := by rw [hM0, pow_zero]
    omega

/-- Uniform parameter-free (`¬ReadsWidth`) `Realizes .exact` certificate for
`evalDoubleTabGenProg`. -/
theorem realizes_evalDoubleTabGen :
    Realizes .exact evalDoubleTabGenProg
      (WordEncoding.encode (α := DoubleTabEvalParams × ℕ))
      (WordEncoding.encode (α := ℕ))
      EvalDoubleTabPre (fun _ _ => 0) := by
  realize [realizes_dtOuterLoop]
  all_goals (
    rcases d with ⟨dp, zVal⟩
    dsimp only
    obtain ⟨totalBits, hw_eq, hb_lt, hM_le, hfit_top, hfit_bot, hfit_end, hbd, hfr⟩ := h
    subst hw_eq
    have hw_pos : 0 < dp.w := by omega
    have hsh : 1 <<< dp.b = 2 ^ dp.b := by rw [Nat.shiftLeft_eq, one_mul]
    have hpowb : Fits dp.w (2 ^ dp.b) := Nat.pow_lt_pow_right Nat.one_lt_two hb_lt)
  all_goals first
    | exact hsh ▸ hpowb
    | (rw [hsh]
       exact Nat.one_le_two_pow)
    | exact hfit_top.of_le (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    | exact hsh ▸ hfit_top
    | (rw [hsh]
       exact hfit_end.of_le (by omega))
    | (rw [hsh]
       exact (dtOuterLoop_core (z := ⟨zVal, Nat.lt_succ_self zVal⟩) (safe := DtOuterPre)
         rfl hw_pos (by assumption) hbd hfr
         (fun _ hj _ hacc => ⟨⟨totalBits, rfl, hb_lt, hM_le, hfit_top, hfit_bot, hfit_end,
           hbd, hfr⟩, by assumption, rfl, rfl, rfl, hj, hacc⟩)).1)

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DoubleTabEvalProg

end
