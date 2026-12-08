/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSmallCsrProg
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Internal
import CslibFrontier.Tactic.Realize

/-!
# Certified `Memory.Prog` Implementations of `locState`, `permuteByTarget`, and `fastToCsr`

This module implements the overflow-free 2-bit `locState` accessors (`readLocStateGenProg`,
`writeLocStateGenProg`), the bucket-interval scanner `scanBucketLoopProg`, the in-place
cycle-following permutation `permuteByTargetProg` shared by `fastToCsr` and `csrToFast`, and the
`fastToCsrGenProg` transition from `FastMemRep` to `CsrMemRep`, all certified over `Basis.exact`
with zero local work via `realize` and `Realizes.iterate₀`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.readLocStateGenProg`,
  `writeLocStateGenProg`: overflow-free 2-bit `offLocState` accessors avoiding `b * totalLoc`
  product overflow when `n_max` approaches `2 ^ w`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.permuteByTargetProg`,
  `fastToCsrGenProg`: parameter-free `Memory.Prog` implementations of in-place slot permutation and
  fallback CSR compaction.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_readLocStateGen`,
  `realizes_writeLocStateGen`, `realizes_permuteByTarget`, `realizes_fastToCsrGen`: parameter-free
  `Realizes .exact` certificates.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.permuteByTargetProg_spec`,
  `fastToCsrGenProg_spec`: exact memory refinement specifications preserving `SeedWhpMemRep` and
  framing memory outside `largeSpaceWhp`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Finset
open scoped BigOperators
open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.Dynamic (logLogFactor one_le_logLogFactor)
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

/-! ## Section 1: Overflow-Free 2-Bit `offLocState` Accessors -/

section LocStateHelpers

attribute [local simp] clientResult_pure_whp clientState_pure_whp clientState_readPackedGen

/-- Compute `(wordOffset 2 w (b * totalLoc + loc), bitOffset 2 w (b * totalLoc + loc))` without
forming `b * totalLoc` directly (`d = ((totalLoc, w), (b, loc))`). -/
@[irreducible] private def locStateOffsetProg (d : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let totalLoc ← pure d.1.1
  let w ← pure d.1.2
  let b ← pure d.2.1
  let loc ← pure d.2.2
  let two_v ← pure 2
  let T2 ← pure (two_v * totalLoc)
  let L2 ← pure (two_v * loc)
  let qb ← pure (b / w)
  let rb ← pure (b % w)
  let qT ← pure (T2 / w)
  let rT ← pure (T2 % w)
  let qL ← pure (L2 / w)
  let rL ← pure (L2 % w)
  let wqT ← pure (w * qT)
  let p1 ← pure (qb * wqT)
  let p2 ← pure (qb * rT)
  let p3 ← pure (rb * qT)
  let s1 ← pure (p1 + p2)
  let s2 ← pure (s1 + p3)
  let s3 ← pure (s2 + qL)
  let rb_rT ← pure (rb * rT)
  let remSum ← pure (rb_rT + rL)
  let remDiv ← pure (remSum / w)
  let wOff ← pure (s3 + remDiv)
  let bOff ← pure (remSum % w)
  pure (wOff, bOff)

private theorem locStateOffset_eq {totalLoc w b loc : ℕ} (hw : 0 < w) :
    let T2 := 2 * totalLoc
    let L2 := 2 * loc
    let qb := b / w
    let rb := b % w
    let qT := T2 / w
    let rT := T2 % w
    let qL := L2 / w
    let rL := L2 % w
    let s3 := qb * (w * qT) + qb * rT + rb * qT + qL
    let remSum := rb * rT + rL
    s3 + remSum / w = wordOffset 2 w (b * totalLoc + loc) ∧
    remSum % w = bitOffset 2 w (b * totalLoc + loc) := by
  intro T2 L2 qb rb qT rT qL rL s3 remSum
  have hb_eq : w * qb + rb = b := Nat.div_add_mod b w
  have hT_eq : w * qT + rT = T2 := Nat.div_add_mod T2 w
  have hL_eq : w * qL + rL = L2 := Nat.div_add_mod L2 w
  have h2idx : (b * totalLoc + loc) * 2 = remSum + s3 * w := by
    dsimp only [remSum, s3]
    calc (b * totalLoc + loc) * 2
        = b * T2 + L2 := by dsimp only [T2, L2]; ring
      _ = (w * qb + rb) * (w * qT + rT) + (w * qL + rL) := by rw [hb_eq, hT_eq, hL_eq]
      _ = (rb * rT + rL) + (qb * (w * qT) + qb * rT + rb * qT + qL) * w := by ring
  rw [wordOffset_eq_mul_div hw, bitOffset_eq_mul_mod, h2idx,
    Nat.add_mul_div_right _ _ hw, Nat.add_mul_mod_self_right]
  exact ⟨Nat.add_comm _ _, rfl⟩

/-- Precondition for `locStateOffsetProg`. -/
private def LocStateOffsetPre (w : ℕ) (d : (ℕ × ℕ) × (ℕ × ℕ)) (_s : Memory.State) : Prop :=
  d.1.2 = w ∧ 3 ≤ w ∧ 2 * d.1.1 < 2 ^ w ∧ d.2.2 < d.1.1 ∧
  Fits w (wordOffset 2 w (d.2.1 * d.1.1 + d.2.2))

private theorem realizes_locStateOffset :
    Realizes .exact locStateOffsetProg
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      LocStateOffsetPre
      (fun _ _ => 0) := by
  unfold locStateOffsetProg
  realize
  all_goals (
    rcases d with ⟨⟨totalLoc, w_in⟩, b, loc⟩
    clear hmem
    dsimp only [LocStateOffsetPre] at h
    obtain ⟨hw_in, hw3, h2T, hloc_lt, hfit_wOff⟩ := h
    subst w_in
    have hw : 0 < w := by omega
    have hw_lt : w < 2 ^ w := Nat.lt_two_pow_self
    have h2_fit : Fits w 2 :=
      (by decide : 2 < 2 ^ 3).trans_le (Nat.pow_le_pow_right two_pos hw3)
    have h2L : 2 * loc < 2 ^ w := by omega
    have hmod_b : b % w < w := Nat.mod_lt _ hw
    have hmod_T : (2 * totalLoc) % w < w := Nat.mod_lt _ hw
    have hmod_L : (2 * loc) % w < w := Nat.mod_lt _ hw
    have hrem_lt : (b % w) * ((2 * totalLoc) % w) + (2 * loc) % w < 2 ^ w := by
      have hrb : b % w ≤ w - 1 := by omega
      have hrT : (2 * totalLoc) % w ≤ w - 1 := by omega
      have hrL : (2 * loc) % w ≤ w - 1 := by omega
      have hmul : (b % w) * ((2 * totalLoc) % w) ≤ (w - 1) * (w - 1) := Nat.mul_le_mul hrb hrT
      have hsum : (w - 1) * (w - 1) + (w - 1) = (w - 1) * w := by
        cases w with
        | zero => omega
        | succ w' => simp only [Nat.add_sub_cancel]; ring
      exact (Nat.add_le_add hmul hrL).trans_lt (hsum ▸ pred_mul_self_lt_two_pow (by omega))
    obtain ⟨hwOff_eq, _⟩ := locStateOffset_eq (totalLoc := totalLoc) (b := b) (loc := loc) hw
    try dsimp only at *
    set t1 := b / w * (w * (2 * totalLoc / w))
    set t2 := b / w * (2 * totalLoc % w)
    set t3 := b % w * (2 * totalLoc / w)
    set t4 := 2 * loc / w
    set t5 := (b % w * (2 * totalLoc % w) + 2 * loc % w) / w
    have hfit_sum : t1 + t2 + t3 + t4 + t5 < 2 ^ w := hwOff_eq.symm ▸ hfit_wOff
    clear_value t1 t2 t3 t4 t5
    first
    | omega
    | exact h2T
    | exact h2L
    | exact (Nat.mul_div_le (2 * totalLoc) w).trans_lt h2T
    | exact hrem_lt
    | exact (Nat.le_add_right _ _).trans_lt hrem_lt
    | (change _ < 2 ^ w; omega)
  )

private theorem locStateOffsetProg_spec {totalLoc w F b loc : ℕ} (hw : 0 < w) (s : Memory.State) :
    ExactReadSpec w F s (locStateOffsetProg ((totalLoc, w), (b, loc)))
      (wordOffset 2 w (b * totalLoc + loc), bitOffset 2 w (b * totalLoc + loc)) 0 := by
  obtain ⟨hwOff, hbOff⟩ := locStateOffset_eq (totalLoc := totalLoc) (b := b) (loc := loc) hw
  unfold locStateOffsetProg
  simp only [pure_bind]
  exact ⟨rfl, Prod.ext hwOff hbOff, rfl, validProg_pure _⟩

/-- Precondition for `readLocStateGenProg` (`d = (((base, offLoc), (totalLoc, w)), (b, loc))`). -/
@[expose] def ReadLocStatePre (w : ℕ) :
    ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.State → Prop
  | (((base, offLoc), (totalLoc, w_in)), (b, loc)), _ =>
    ∃ M,
      w_in = w ∧ 3 ≤ w ∧ 2 * totalLoc < 2 ^ w ∧
      b < M ∧ loc < totalLoc ∧
      Fits w (base + offLoc + packedWords (M * totalLoc) 2 w)

/-- Read `readPacked (base + offLoc) 2 w s.mem (b * totalLoc + loc)` without overflowing `w` bits
(`d = (((base, offLoc), (totalLoc, w)), (b, loc))`). -/
@[irreducible] def readLocStateGenProg : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog ℕ
  | (((base_in, offLoc_in), (totalLoc, w_in)), (b, loc)) => do
    let wb_pair ← locStateOffsetProg ((totalLoc, w_in), (b, loc))
    let wOff ← pure wb_pair.1
    let bOff ← pure wb_pair.2
    let base ← pure base_in
    let offLoc ← pure offLoc_in
    let w ← pure w_in
    let one_v ← pure 1
    let two_v ← pure 2
    let wb ← pure (w - bOff)
    let k0 ← if wb < two_v then pure wb else pure two_v
    let k1 ← pure (two_v - k0)
    let baseOff ← pure (base + offLoc)
    let addr0 ← pure (baseOff + wOff)
    let addr1 ← pure (addr0 + one_v)
    let word0 ← Memory.read addr0
    let word1 ← Memory.read addr1
    let m0 ← pure ((one_v <<< k0) - one_v)
    let m1 ← pure ((one_v <<< k1) - one_v)
    let low ← pure ((word0 >>> bOff) &&& m0)
    let high ← pure (word1 &&& m1)
    let highSh ← pure (high <<< k0)
    pure (low ^^^ highSh)

private theorem highSh_fits {w v1 k0 : ℕ} (hw2 : 2 ≤ w) (hk0 : k0 ≤ 2) :
    Fits w ((v1 &&& ((1 <<< (2 - k0)) - 1)) <<< k0) := by
  change ((v1 &&& ((1 <<< (2 - k0)) - 1)) <<< k0) < 2 ^ w
  rw [Nat.shiftLeft_eq, Nat.one_shiftLeft]
  have hm : v1 &&& (2 ^ (2 - k0) - 1) < 2 ^ (2 - k0) := by
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  calc (v1 &&& (2 ^ (2 - k0) - 1)) * 2 ^ k0
      < 2 ^ (2 - k0) * 2 ^ k0 := Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos _)
    _ = 2 ^ 2 := by rw [← Nat.pow_add, Nat.sub_add_cancel hk0]
    _ ≤ 2 ^ w := Nat.pow_le_pow_right two_pos hw2

private theorem low_xor_highSh_fits {w v0 v1 bOff k0 : ℕ} (hw2 : 2 ≤ w) (hk0 : k0 ≤ 2) :
    Fits w (((v0 >>> bOff) &&& ((1 <<< k0) - 1)) ^^^
      ((v1 &&& ((1 <<< (2 - k0)) - 1)) <<< k0)) := by
  refine Nat.xor_lt_two_pow ?_ (highSh_fits hw2 hk0)
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  exact (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le
    ((Nat.pow_le_pow_right two_pos hk0).trans (Nat.pow_le_pow_right two_pos hw2))

theorem realizes_readLocStateGen :
    Realizes .exact readLocStateGenProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      ReadLocStatePre
      (fun _ _ => 0) := by
  unfold readLocStateGenProg
  have hcs_r : ∀ a s', (Memory.spec 0).clientState s' (Memory.read a) = s' := fun _ _ => rfl
  realize [realizes_locStateOffset]
  all_goals (
    rcases d with ⟨⟨⟨base, offLoc⟩, totalLoc, w_in⟩, b, loc⟩
    dsimp only [ReadLocStatePre] at h
    obtain ⟨M, hw_in, hw3, h2T, hb_lt, hloc_lt, hfit_seg⟩ := h
    subst w_in
    have hw : 0 < w := by omega
    have hw2 : 2 ≤ w := by omega
    have hidx : b * totalLoc + loc < M * totalLoc := mul_add_lt_mul_bound hb_lt hloc_lt
    have hw_off_lt := wordOffset_add_one_lt_packedWords (k := 2) hw hidx
    have hb_off_lt : bitOffset 2 w (b * totalLoc + loc) < w := bitOffset_lt hw
    obtain ⟨hof_st, hof_res, _, _⟩ := locStateOffsetProg_spec (F := 0) (totalLoc := totalLoc)
      (w := w) (b := b) (loc := loc) hw s
    have h2_fit : Fits w 2 :=
      (by decide : 2 < 2 ^ 3).trans_le (Nat.pow_le_pow_right two_pos hw3)
    have h1_fit : Fits w 1 := h2_fit.of_le (by decide)
    dsimp only [LocStateOffsetPre] at *
    simp only [hof_st, hof_res, hcs_r] at *
    first
    | exact ⟨trivial, hw3, h2T, hloc_lt, hfit_seg.of_le (by omega)⟩
    | exact h1_fit
    | exact h2_fit
    | omega
    | exact hfit_seg.of_le (by omega)
    | (rw [Nat.one_shiftLeft]; exact Nat.one_le_two_pow)
    | (change 1 <<< _ < 2 ^ w; rw [Nat.one_shiftLeft]
       exact Nat.pow_lt_pow_right (by decide) (by omega))
    | (refine highSh_fits hw2 ?_; omega)
    | (refine low_xor_highSh_fits hw2 ?_; omega)
  )

private theorem ite_lowWidth_two (w idx : ℕ) :
    (if w - bitOffset 2 w idx < 2 then w - bitOffset 2 w idx else 2) = lowWidth 2 w idx := by
  unfold lowWidth; split_ifs <;> omega

theorem readLocStateGenProg_spec {c U V w n_max base b loc : ℕ} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hb : b < numBucketsWhp n_max) (hloc : loc < totalLocalCoordsWhp n_max) :
    let prog := readLocStateGenProg
      (((base, offLocState c U V w n_max), (totalLocalCoordsWhp n_max, w)), (b, loc))
    let idx := b * totalLocalCoordsWhp n_max + loc
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      readPacked (base + offLocState c U V w n_max) 2 w s.mem idx ∧
    memoryCost prog s = 2 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  have hw := henv.2.1
  set idx := b * totalLocalCoordsWhp n_max + loc
  have hidx : idx < numBucketsWhp n_max * totalLocalCoordsWhp n_max := mul_add_lt_mul_bound hb hloc
  have hseg_b := seg_add_le (base := base) (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.1
  have hlo := locStateOffsetProg_spec (F := base + largeSpaceWhp c U V w n_max)
    (totalLoc := totalLocalCoordsWhp n_max) (w := w) (b := b) (loc := loc) hw s
  suffices hspec : ExactReadSpec w (base + largeSpaceWhp c U V w n_max) s
      (readLocStateGenProg
        (((base, offLocState c U V w n_max), (totalLocalCoordsWhp n_max, w)), (b, loc)))
      (readPacked (base + offLocState c U V w n_max) 2 w s.mem idx) (0 + 2) from
    hspec.toAnd rfl rfl
  unfold readLocStateGenProg
  refine hlo.bind ?_
  simp only [pure_bind]
  have htail :
      (if w - bitOffset 2 w idx < 2 then do
        let word0 ← Memory.read (base + offLocState c U V w n_max + wordOffset 2 w idx)
        let word1 ← Memory.read (base + offLocState c U V w n_max + wordOffset 2 w idx + 1)
        pure (((word0 >>> bitOffset 2 w idx) &&& ((1 <<< (w - bitOffset 2 w idx)) - 1)) ^^^
          ((word1 &&& ((1 <<< (2 - (w - bitOffset 2 w idx))) - 1)) <<< (w - bitOffset 2 w idx)))
      else do
        let word0 ← Memory.read (base + offLocState c U V w n_max + wordOffset 2 w idx)
        let word1 ← Memory.read (base + offLocState c U V w n_max + wordOffset 2 w idx + 1)
        pure (((word0 >>> bitOffset 2 w idx) &&& ((1 <<< 2) - 1)) ^^^
          ((word1 &&& ((1 <<< (2 - 2)) - 1)) <<< 2))) =
      readPackedProg base (offLocState c U V w n_max) 2 w idx := by
    unfold readPackedProg highWidth
    simp only [Nat.one_shiftLeft, Nat.shiftRight_zero, ← ite_lowWidth_two]
    split_ifs <;> rfl
  rw [htail]
  exact ⟨clientState_readPackedProg .., clientResult_readPackedProg ..,
    memoryCost_readPackedProg .., validProg_readPacked hw hidx hseg_b⟩

/-- Precondition for `writeLocStateGenProg`
(`d = ((((base, offLoc), (totalLoc, w)), (b, loc)), val)`). -/
@[expose] def WriteLocStatePre (w : ℕ)
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) (_s : Memory.State) : Prop :=
  ReadLocStatePre w d.1 _s

/-- Write `val` (`< 4`) into `offLocState` at `b * totalLoc + loc` without overflowing `w` bits
(`d = ((((base, offLoc), (totalLoc, w)), (b, loc)), val)`). -/
@[irreducible] def writeLocStateGenProg :
    (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ → Memory.Prog Unit
  | ((((base_in, offLoc_in), (totalLoc, w_in)), (b, loc)), val_in) => do
    let wb_pair ← locStateOffsetProg ((totalLoc, w_in), (b, loc))
    let wOff ← pure wb_pair.1
    let bOff ← pure wb_pair.2
    let base ← pure base_in
    let offLoc ← pure offLoc_in
    let w ← pure w_in
    let val ← pure val_in
    let one_v ← pure 1
    let two_v ← pure 2
    let wb ← pure (w - bOff)
    let k0 ← if wb < two_v then pure wb else pure two_v
    let k1 ← pure (two_v - k0)
    let baseOff ← pure (base + offLoc)
    let addr0 ← pure (baseOff + wOff)
    let addr1 ← pure (addr0 + one_v)
    let m0 ← pure ((one_v <<< k0) - one_v)
    let m1 ← pure ((one_v <<< k1) - one_v)
    let word0 ← Memory.read addr0
    let old0 ← pure ((word0 >>> bOff) &&& m0)
    let val0 ← pure (val &&& m0)
    let diff0 ← pure ((old0 ^^^ val0) <<< bOff)
    Memory.write addr0 (word0 ^^^ diff0)
    let word1 ← Memory.read addr1
    let old1 ← pure (word1 &&& m1)
    let val1 ← pure ((val >>> k0) &&& m1)
    let diff1 ← pure (old1 ^^^ val1)
    Memory.write addr1 (word1 ^^^ diff1)

private theorem writeLoc_diff0_fits {w v0 val bOff k0 : ℕ} (hbw : bOff + k0 ≤ w) :
    Fits w ((((v0 >>> bOff) &&& ((1 <<< k0) - 1)) ^^^ (val &&& ((1 <<< k0) - 1))) <<< bOff) := by
  change ((((v0 >>> bOff) &&& ((1 <<< k0) - 1)) ^^^ (val &&& ((1 <<< k0) - 1))) <<< bOff) < 2 ^ w
  have hxor : (((v0 >>> bOff) &&& ((1 <<< k0) - 1)) ^^^ (val &&& ((1 <<< k0) - 1))) < 2 ^ k0 := by
    rw [Nat.one_shiftLeft]
    refine Nat.xor_lt_two_pow ?_ ?_ <;>
      (rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _))
  rw [Nat.shiftLeft_eq]
  calc _ < 2 ^ k0 * 2 ^ bOff := Nat.mul_lt_mul_of_pos_right hxor (Nat.two_pow_pos _)
    _ = 2 ^ (bOff + k0) := by rw [← Nat.pow_add, Nat.add_comm]
    _ ≤ 2 ^ w := Nat.pow_le_pow_right two_pos hbw

private theorem writeLoc_diff1_fits {w v1 val k0 : ℕ} (hk1 : 2 - k0 ≤ w) :
    Fits w ((v1 &&& ((1 <<< (2 - k0)) - 1)) ^^^ ((val >>> k0) &&& ((1 <<< (2 - k0)) - 1))) := by
  change ((v1 &&& ((1 <<< (2 - k0)) - 1)) ^^^ ((val >>> k0) &&& ((1 <<< (2 - k0)) - 1))) < 2 ^ w
  rw [Nat.one_shiftLeft]
  refine (Nat.xor_lt_two_pow ?_ ?_).trans_le (Nat.pow_le_pow_right two_pos hk1) <;>
    (rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _))

theorem realizes_writeLocStateGen :
    Realizes .exact writeLocStateGenProg
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := Unit))
      WriteLocStatePre
      (fun _ _ => 0) := by
  unfold writeLocStateGenProg
  have hcs_r : ∀ a s', (Memory.spec 0).clientState s' (Memory.read a) = s' := fun _ _ => rfl
  realize [realizes_locStateOffset]
  all_goals (
    rcases d with ⟨⟨⟨⟨base, offLoc⟩, totalLoc, w_in⟩, b, loc⟩, val⟩
    dsimp only [WriteLocStatePre, ReadLocStatePre] at h
    obtain ⟨M, hw_in, hw3, h2T, hb_lt, hloc_lt, hfit_seg⟩ := h
    subst w_in
    have hw : 0 < w := by omega
    have hidx : b * totalLoc + loc < M * totalLoc := mul_add_lt_mul_bound hb_lt hloc_lt
    have hw_off_lt := wordOffset_add_one_lt_packedWords (k := 2) hw hidx
    have hb_off_lt : bitOffset 2 w (b * totalLoc + loc) < w := bitOffset_lt hw
    obtain ⟨hof_st, hof_res, _, _⟩ := locStateOffsetProg_spec (F := 0) (totalLoc := totalLoc)
      (w := w) (b := b) (loc := loc) hw s
    have h2_fit : Fits w 2 :=
      (by decide : 2 < 2 ^ 3).trans_le (Nat.pow_le_pow_right two_pos hw3)
    have h1_fit : Fits w 1 := h2_fit.of_le (by decide)
    dsimp only [LocStateOffsetPre] at *
    simp only [hof_st, hof_res, hcs_r] at *
    first
    | exact ⟨trivial, hw3, h2T, hloc_lt, hfit_seg.of_le (by omega)⟩
    | exact h1_fit
    | exact h2_fit
    | omega
    | exact hfit_seg.of_le (by omega)
    | (rw [Nat.one_shiftLeft]; exact Nat.one_le_two_pow)
    | (change 1 <<< _ < 2 ^ w; rw [Nat.one_shiftLeft]
       exact Nat.pow_lt_pow_right (by decide) (by omega))
    | (refine writeLoc_diff0_fits ?_; omega)
    | (refine Nat.xor_lt_two_pow (hmem.mem_fits _) (writeLoc_diff0_fits ?_); omega)
    | (refine writeLoc_diff1_fits ?_; omega)
    | (rw [Function.update_of_ne (by omega)]
       refine Nat.xor_lt_two_pow (hmem.mem_fits _) (writeLoc_diff1_fits ?_); omega)
  )

theorem writeLocStateGenProg_spec {c U V w n_max base b loc val : ℕ} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hb : b < numBucketsWhp n_max) (hloc : loc < totalLocalCoordsWhp n_max) :
    let prog := writeLocStateGenProg
      ((((base, offLocState c U V w n_max), (totalLocalCoordsWhp n_max, w)), (b, loc)), val)
    let idx := b * totalLocalCoordsWhp n_max + loc
    (Memory.spec 0).clientState s prog =
      { mem := writePacked (base + offLocState c U V w n_max) 2 w s.mem idx val
        frontier := s.frontier } ∧
    memoryCost prog s = 4 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  have hw := henv.2.1
  have hw2 : 2 ≤ w := henv.two_le_w
  set totalLoc := totalLocalCoordsWhp n_max
  set idx := b * totalLoc + loc
  have hidx : idx < numBucketsWhp n_max * totalLoc := mul_add_lt_mul_bound hb hloc
  have hseg_b := seg_add_le (base := base) (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.1
  have hlo := locStateOffsetProg_spec (F := base + largeSpaceWhp c U V w n_max)
    (totalLoc := totalLoc) (w := w) (b := b) (loc := loc) hw s
  have hbody : ∀ {k : ℕ × ℕ → Memory.Prog Unit},
      k (wordOffset 2 w idx, bitOffset 2 w idx) =
        writePackedProg base (offLocState c U V w n_max) 2 w idx val →
      (Memory.spec 0).clientState s (locStateOffsetProg ((totalLoc, w), (b, loc)) >>= k) =
        { mem := writePacked (base + offLocState c U V w n_max) 2 w s.mem idx val
          frontier := s.frontier } ∧
      memoryCost (locStateOffsetProg ((totalLoc, w), (b, loc)) >>= k) s = 4 ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s
        (locStateOffsetProg ((totalLoc, w), (b, loc)) >>= k) := by
    intro k hk
    obtain ⟨hst, _, hmc, hvp⟩ := hlo.bind_eq k
    rw [hst, hmc, Nat.zero_add, hk]
    exact ⟨clientState_writePackedProg .., memoryCost_writePackedProg ..,
      hvp (hk ▸ validProg_writePacked hw hw2 hidx hseg_b)⟩
  dsimp only
  unfold writeLocStateGenProg
  refine hbody ?_
  simp only [pure_bind]
  unfold writePackedProg highWidth
  simp only [Nat.one_shiftLeft, Nat.shiftRight_zero, Nat.shiftLeft_zero, ← ite_lowWidth_two]
  split_ifs <;> rfl

end LocStateHelpers

/-! ## Section 2: `PermRt`, `scanBucketProg`, `permuteByTargetProg`, and `fastToCsrGenProg` -/

/-- Compact 19-word runtime parameter bundle for `permuteByTarget`, `fastToCsr`, and `csrToFast`
array loops:
`(((base, w), (n_max, M)), (((cf, cb), (frontTotal, poolSize)),`
`(((gBits, quotBits), (valBits, permActBits)),`
`((offQuot, offVal), ((offPermAct, offBktMeta), (offFbStart, (offBackPtr, offPoolOwner)))))))`. -/
abbrev PermRt : Type :=
  ((ℕ × ℕ) × (ℕ × ℕ)) ×
    (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (((ℕ × ℕ) × (ℕ × ℕ)) ×
        ((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ))))))

/-- Base word address extracted from `PermRt`. -/
@[expose] def prBase (p : PermRt) : ℕ := p.1.1.1
private def prW (p : PermRt) : ℕ := p.1.1.2
private def prNMax (p : PermRt) : ℕ := p.1.2.1
private def prM (p : PermRt) : ℕ := p.1.2.2
private def prCF (p : PermRt) : ℕ := p.2.1.1.1
private def prCB (p : PermRt) : ℕ := p.2.1.1.2
private def prFrontTotal (p : PermRt) : ℕ := p.2.1.2.1
private def prPoolSize (p : PermRt) : ℕ := p.2.1.2.2
private def prGBits (p : PermRt) : ℕ := p.2.2.1.1.1
private def prQuotBits (p : PermRt) : ℕ := p.2.2.1.1.2
private def prValBits (p : PermRt) : ℕ := p.2.2.1.2.1
private def prPermActBits (p : PermRt) : ℕ := p.2.2.1.2.2
private def prOffQuot (p : PermRt) : ℕ := p.2.2.2.1.1
private def prOffVal (p : PermRt) : ℕ := p.2.2.2.1.2
private def prOffPermAct (p : PermRt) : ℕ := p.2.2.2.2.1.1
private def prOffBktMeta (p : PermRt) : ℕ := p.2.2.2.2.1.2
private def prOffFbStart (p : PermRt) : ℕ := p.2.2.2.2.2.1
private def prOffBackPtr (p : PermRt) : ℕ := p.2.2.2.2.2.2.1
private def prOffPoolOwner (p : PermRt) : ℕ := p.2.2.2.2.2.2.2

/-- Pure constructor for `PermRt` (19 words). -/
@[expose] def mkPermRt (c U V w n_max base : ℕ) : PermRt :=
  (((base, w), (n_max, numBucketsWhp n_max)),
   (((capFrontWhp n_max, capBackWhp n_max),
     (numBucketsWhp n_max * capFrontWhp n_max, poolSizeWhp n_max)),
    (((globalPtrBits n_max, quotBitsWhp U n_max),
      (valBits V, 12 * logLogFactor n_max + 4)),
     ((offQuotWhp c w n_max, offValWhp c U w n_max),
      ((offPermAct c U V w n_max, offBktMeta c U V w n_max),
       (offFbStart c U V w n_max,
        (offBackPtr c U V w n_max, offPoolOwner c U V w n_max)))))))

/-- Runtime envelope for `PermRt` in the large regime. -/
@[expose] def PermRtEnvGen (w : ℕ) (prt : PermRt) : Prop :=
  ∃ c U V w₀ n_max,
    WhpLargeEnv c U V w₀ n_max w (prBase prt) ∧
    prt = mkPermRt c U V w₀ n_max (prBase prt)

/-- Extract `PermRt` from `(cp, base)` in 0 memory operations. -/
@[irreducible] def mkPermRtGenProg (d : WhpCoreParams × ℕ) : Memory.Prog PermRt := do
  let cp := d.1
  let base ← pure d.2
  pure (((base, wpW cp), (wpNMax cp, wpM cp)),
    (((wpCapFront cp, wpCapBack cp), (wpFrontTotal cp, wpPoolSize cp)),
     (((wpGlobalPtrBits cp, wpQuotBits cp), (wpValBits cp, wpPermActBits cp)),
      ((wpOffQuot cp, wpOffVal cp),
       ((wpOffPermAct cp, wpOffBktMeta cp),
        (wpOffFbStart cp, (wpOffBackPtr cp, wpOffPoolOwner cp)))))))

theorem realizes_mkPermRtGen :
    Realizes .exact mkPermRtGenProg
      (WordEncoding.encode (α := WhpCoreParams × ℕ))
      (WordEncoding.encode (α := PermRt))
      (fun _ _ _ => True)
      (fun _ _ => 0) := by
  unfold mkPermRtGenProg
  realize

theorem mkPermRtGenProg_spec {c U V w n_max base : ℕ} (hth : whpThreshold c ≤ n_max)
    (s : Memory.State) :
    let prog := mkPermRtGenProg (mkWhpCoreParams c U V w n_max, base)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = mkPermRt c U V w n_max base ∧
    memoryCost prog s = 0 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  unfold mkPermRtGenProg mkPermRt
  simp only [pure_bind, wp_large_w hth, wp_large_nMax hth, wp_large_M hth,
    wp_large_capFront hth, wp_large_capBack hth, wp_large_frontTotal hth, wp_large_poolSize hth,
    wp_large_globalPtrBits hth, wp_large_quotBits hth, wp_large_valBits hth,
    wp_large_permActBits hth, wp_large_offQuot hth, wp_large_offVal hth,
    wp_large_offPermAct hth, wp_large_offBktMeta hth, wp_large_offFbStart hth,
    wp_large_offBackPtr hth, wp_large_offPoolOwner hth]
  exact ⟨rfl, rfl, rfl, validProg_pure _⟩

section PermSafety

private theorem perm_bounds {c U V w n_max base : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) :
    let M := numBucketsWhp n_max
    M < n_max ∧
    M + 1 ≤ n_max ∧
    16 * M ≤ n_max ∧
    M * capBackWhp n_max ≤ n_max ∧
    poolSizeWhp n_max ≤ n_max ∧
    12 * logLogFactor n_max + 4 ≤ w ∧
    quotBitsWhp U n_max ≤ w ∧
    valBits V ≤ w ∧
    globalPtrBits n_max ≤ w := by
  have hth := henv.2.2.2.1
  have hL2 := two_le_slabScale n_max
  have hML12 := numBucketsWhp_mul_scale_pow12_le hth
  have hM_ge := (large_bounds_lt_n_max hth).1
  have h16M := sixteen_mul_numBuckets_le_n_max hth
  have hM_lt : numBucketsWhp n_max < n_max := by omega
  have hcb_le : capBackWhp n_max ≤ (slabScale n_max) ^ 12 := by
    unfold capBackWhp
    calc 2 * (slabScale n_max) ^ 11 ≤ slabScale n_max * (slabScale n_max) ^ 11 :=
          Nat.mul_le_mul_right _ hL2
      _ = (slabScale n_max) ^ 12 := by ring
  have hMcb : numBucketsWhp n_max * capBackWhp n_max ≤ n_max :=
    (Nat.mul_le_mul_left _ hcb_le).trans hML12
  have hps : poolSizeWhp n_max ≤ n_max := Nat.sub_le _ _
  have hlog_w := henv.log_lt_w
  have hlog_ge := log_ge_mul_ell hth
  have hell1 := one_le_logLogFactor n_max
  have hpa_w : 12 * logLogFactor n_max + 4 ≤ w := by omega
  have hqk : quotBitsWhp U n_max ≤ w :=
    (Nat.sub_le _ _).trans (keyBits_le_w henv.2.2.2.2.2.1)
  exact ⟨hM_lt, by omega, h16M, hMcb, hps, hpa_w, hqk,
    valBits_le_w henv.2.2.2.2.2.2.1,
    globalPtrBits_le_w henv.2.2.2.2.1 henv.2.2.2.2.2.1⟩

private theorem pr_act_safe {c U V w n_max base : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) (idx : ℕ) (hidx : idx < n_max) :
    ∃ N, w = w ∧ 0 < w ∧ 12 * logLogFactor n_max + 4 ≤ w ∧ idx < N ∧
      Fits w (base + offPermAct c U V w n_max + packedWords N (12 * logLogFactor n_max + 4) w) :=
  henv.packed_safe_of_le (perm_bounds henv).2.2.2.2.2.1 hidx
    (WhpLargeEnv.seg_end_le c U V w n_max).2.2.1

private theorem pr_bp_safe {c U V w n_max base : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) (idx : ℕ)
    (hidx : idx < numBucketsWhp n_max * capBackWhp n_max) :
    ∃ N, w = w ∧ 0 < w ∧ globalPtrBits n_max ≤ w ∧ idx < N ∧
      Fits w (base + offBackPtr c U V w n_max + packedWords N (globalPtrBits n_max) w) :=
  henv.packed_safe_of_le (perm_bounds henv).2.2.2.2.2.2.2.2 hidx
    (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.2.1

private theorem pr_po_safe {c U V w n_max base : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) (idx : ℕ) (hidx : idx < poolSizeWhp n_max) :
    ∃ N, w = w ∧ 0 < w ∧ globalPtrBits n_max ≤ w ∧ idx < N ∧
      Fits w (base + offPoolOwner c U V w n_max + packedWords N (globalPtrBits n_max) w) :=
  henv.packed_safe_of_le (perm_bounds henv).2.2.2.2.2.2.2.2 hidx
    (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.2.2.2.1

end PermSafety

/-- Step of `csrBucketOfIdx` over a packed `globalPtrBits` array at `offArr` with index multiplier
`stride ∈ {1, 2}` (`d = ((((base, offArr), (gBits, w)), (stride, target)), (k, acc))`). -/
@[irreducible] private def scanBucketStepProg :
    (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((((base_in, offArr_in), (gBits_in, w_in)), (stride_in, target_in)), (k_in, acc_in)) => do
    let base ← pure base_in
    let offArr ← pure offArr_in
    let gBits ← pure gBits_in
    let w ← pure w_in
    let stride ← pure stride_in
    let target ← pure target_in
    let k ← pure k_in
    let acc ← pure acc_in
    let one_v ← pure 1
    let k1 ← pure (k + one_v)
    let idx0 ← pure (stride * k)
    let idx1 ← pure (stride * k1)
    let lo ← readPackedGenProg (((base, offArr), (gBits, w)), idx0)
    let hi ← readPackedGenProg (((base, offArr), (gBits, w)), idx1)
    if target < lo then
      pure (k1, acc)
    else if target < hi then
      pure (k1, k)
    else
      pure (k1, acc)

private theorem memoryCost_scanBucketStep_pos
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)) (s : Memory.State) :
    0 < memoryCost (scanBucketStepProg d) s := by
  rcases d with ⟨⟨⟨⟨base, offArr⟩, gBits, w⟩, stride, target⟩, k, acc⟩
  unfold scanBucketStepProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
  change 0 < 2 + _
  omega

/-- Precondition for `scanBucketStepProg` (`stride = 1` on `offFbStart` or `stride = 2` on
`offBktMeta`, with `k < M`). -/
private def ScanBucketStepPre (w : ℕ) :
    (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.State → Prop
  | ((((base, offArr), (gBits, w_in)), (stride, _)), (k, _)), _ =>
    ∃ c U V w₀ n_max,
      WhpLargeEnv c U V w₀ n_max w base ∧
      gBits = globalPtrBits n_max ∧
      w_in = w₀ ∧
      k < numBucketsWhp n_max ∧
      ((stride = 1 ∧ offArr = offFbStart c U V w₀ n_max) ∨
       (stride = 2 ∧ offArr = offBktMeta c U V w₀ n_max))

private theorem realizes_scanBucketStep :
    Realizes .exact scanBucketStepProg
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      ScanBucketStepPre
      (fun _ _ => 0) := by
  unfold scanBucketStepProg
  have hcs : ∀ x s', (Memory.spec 0).clientState s' (readPackedGenProg x) = s' := fun _ _ => rfl
  realize [realizes_readPackedGen]
  all_goals (
    rcases d with ⟨⟨⟨⟨base, offArr⟩, gBits, w_in⟩, stride, target⟩, k, acc⟩
    clear hwords hmem
    dsimp only [ScanBucketStepPre] at h
    obtain ⟨c, U, V, w₀, n_max, henv, rfl, rfl, hk_lt, hmode⟩ := h
    have hw_eq := henv.2.2.1
    subst hw_eq
    obtain ⟨hM_lt, hM1_le, h16M, _, _, _, _, _, _⟩ := perm_bounds henv
    simp only [hcs] at *
    first
    | exact henv.fits_const (by decide)
    | exact henv.fits_of_le_n_max (by omega)
    | (rcases hmode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
       · exact henv.fits_of_le_n_max (by omega)
       · exact henv.fits_of_le_n_max (by omega))
    | (rcases hmode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
       · apply to_true_exists (w := w); refine henv.fbStart_safe ?_; omega
       · apply to_true_exists (w := w); refine henv.bktMeta_safe ?_; omega)
  )

/-- `iterate` wrapper for `scanBucketStepProg` computing `csrBucketOfIdx` across `0 .. rem - 1`. -/
@[irreducible] def scanBucketLoopProg :
    ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((cfg, acc), rem) => iterate scanBucketStepProg cfg rem acc

/-- Entry precondition for `scanBucketLoopProg`. -/
def ScanBucketLoopSafe (w : ℕ) :
    ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | ((cfg, acc), rem), s => iterationSafe scanBucketStepProg ScanBucketStepPre w cfg rem acc s

theorem realizes_scanBucketLoop :
    Realizes .exact scanBucketLoopProg
      (WordEncoding.encode (α := ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      ScanBucketLoopSafe
      (fun _ _ => 0) := by
  unfold scanBucketLoopProg ScanBucketLoopSafe
  exact Realizes.iterate₀
    (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)))
    (WordEncoding.encode (α := ℕ × ℕ))
    realizes_scanBucketStep
    memoryCost_scanBucketStep_pos

theorem scanBucketLoop_invariant {c U V w n_max base offArr stride target : ℕ}
    {s : Memory.State} (henv : WhpLargeEnv c U V w n_max w base)
    (hmode : (stride = 1 ∧ offArr = offFbStart c U V w n_max) ∨
             (stride = 2 ∧ offArr = offBktMeta c U V w n_max)) :
    let arr := fun x => readPacked (base + offArr) (globalPtrBits n_max) w s.mem (stride * x)
    let cfg := (((base, offArr), (globalPtrBits n_max, w)), (stride, target))
    let prog := scanBucketLoopProg ((cfg, (0, 0)), numBucketsWhp n_max)
    ScanBucketLoopSafe w ((cfg, (0, 0)), numBucketsWhp n_max) s ∧
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      (numBucketsWhp n_max, csrBucketOfIdx arr target (numBucketsWhp n_max)) ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  intro arr cfg
  have hw := henv.2.1
  have h16M := (perm_bounds henv).2.2.1
  have hseg := WhpLargeEnv.seg_end_le c U V w n_max
  unfold scanBucketLoopProg
  obtain ⟨hsf, hvp, hst, hres⟩ := validProg_iterate_readOnly (w := w)
    (F := base + largeSpaceWhp c U V w n_max) (body := scanBucketStepProg)
    (safe := ScanBucketStepPre) (d := cfg) (n := numBucketsWhp n_max) (s := s)
    (fun k => (k, csrBucketOfIdx arr target k)) fun k hk => by
      have hstep : CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
          (scanBucketStepProg (cfg, (k, csrBucketOfIdx arr target k))) s
          (k + 1, csrBucketOfIdx arr target (k + 1)) 4 := by
        unfold scanBucketStepProg; dsimp only [cfg]; simp only [pure_bind]
        have hr (idx : ℕ) (hidx : idx < if stride = 1 then numBucketsWhp n_max + 1
            else 16 * numBucketsWhp n_max) :
            CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
              (readPackedGenProg (((base, offArr), (globalPtrBits n_max, w)), idx)) s
              (readPacked (base + offArr) (globalPtrBits n_max) w s.mem idx) 2 := by
          rcases hmode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact .readPackedGen hw (by simpa using hidx)
              (seg_add_le (base := base) hseg.2.2.2.2.2.1) rfl
          · exact .readPackedGen hw (by simpa using hidx)
              (seg_add_le (base := base) hseg.2.2.2.2.1) rfl
        have hlt0 : stride * k < if stride = 1 then numBucketsWhp n_max + 1
            else 16 * numBucketsWhp n_max := by
          rcases hmode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega
        have hlt1 : stride * (k + 1) < if stride = 1 then numBucketsWhp n_max + 1
            else 16 * numBucketsWhp n_max := by
          rcases hmode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega
        refine ((hr _ hlt0).bind ((hr _ hlt1).bind
          (.ite (.pure s _) (.ite (.pure s _) (.pure s _))))).weaken ?_
        simp only [csrBucketOfIdx, arr, Bool.and_eq_true, decide_eq_true_eq]
        split_ifs <;> first | rfl | (congr 1; omega)
      exact ⟨⟨c, U, V, w, n_max, henv, rfl, rfl, hk, hmode⟩, hstep.validProg,
        hstep.clientState_eq, hstep.clientResult_eq⟩
  exact ⟨hsf, hst, hres, hvp⟩

/-- Evaluate `(actBit, destVal)` for `permuteByTarget` in mode `1` (`fastToCsr`) or mode `0`
(`csrToFast`), guaranteeing `destVal < prNMax prt` unconditionally (`d = ((prt, mode), x)`). -/
@[irreducible] def permEvalActDestProg : (PermRt × ℕ) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((prt, mode_in), x_in) => do
    let mode ← pure mode_in
    let x ← pure x_in
    let base ← pure (prBase prt)
    let w ← pure (prW prt)
    let nMax ← pure (prNMax prt)
    let M ← pure (prM prt)
    let cf ← pure (prCF prt)
    let cb ← pure (prCB prt)
    let frontTotal ← pure (prFrontTotal prt)
    let poolSize ← pure (prPoolSize prt)
    let gBits ← pure (prGBits prt)
    let offBm ← pure (prOffBktMeta prt)
    let offFb ← pure (prOffFbStart prt)
    let offBp ← pure (prOffBackPtr prt)
    let offPo ← pure (prOffPoolOwner prt)
    let zero_v ← pure 0
    let one_v ← pure 1
    if mode = one_v then
      if x < frontTotal then
        if zero_v < cf then
          let b ← pure (x / cf)
          let loc ← pure (x % cf)
          if b < M then
            let idxCnt ← pure (16 * b)
            let cnt ← readPackedGenProg (((base, offBm), (gBits, w)), idxCnt)
            if loc < cnt then
              let fbb ← readPackedGenProg (((base, offFb), (gBits, w)), b)
              if fbb < nMax then
                let remN ← pure (nMax - fbb)
                if loc < remN then
                  pure (one_v, fbb + loc)
                else pure (zero_v, zero_v)
              else pure (zero_v, zero_v)
            else pure (zero_v, zero_v)
          else pure (zero_v, zero_v)
        else pure (zero_v, zero_v)
      else
        let poolIdx ← pure (x - frontTotal)
        if poolIdx < poolSize then
          if zero_v < cb then
            let enc ← readPackedGenProg (((base, offPo), (gBits, w)), poolIdx)
            let b ← pure (enc / cb)
            let k ← pure (enc % cb)
            if b < M then
              let idxCnt ← pure (16 * b)
              let cnt ← readPackedGenProg (((base, offBm), (gBits, w)), idxCnt)
              if nMax < cnt then
                pure (zero_v, zero_v)
              else if cf < cnt then
                let remCnt ← pure (cnt - cf)
                if k < remCnt then
                  let idxBp ← pure (b * cb + k)
                  let bpVal ← readPackedGenProg (((base, offBp), (gBits, w)), idxBp)
                  if bpVal = poolIdx then
                    let loc ← pure (cf + k)
                    let fbb ← readPackedGenProg (((base, offFb), (gBits, w)), b)
                    if fbb < nMax then
                      let remN ← pure (nMax - fbb)
                      if loc < remN then
                        pure (one_v, fbb + loc)
                      else pure (zero_v, zero_v)
                    else pure (zero_v, zero_v)
                  else pure (zero_v, zero_v)
                else pure (zero_v, zero_v)
              else pure (zero_v, zero_v)
            else pure (zero_v, zero_v)
          else pure (zero_v, zero_v)
        else pure (zero_v, zero_v)
    else
      let N ← readPackedGenProg (((base, offFb), (gBits, w)), M)
      if x < N then
        let sb ← scanBucketLoopProg
          (((((base, offFb), (gBits, w)), (one_v, x)), (zero_v, zero_v)), M)
        let b ← pure sb.2
        if b < M then
          let fbb ← readPackedGenProg (((base, offFb), (gBits, w)), b)
          if x < fbb then
            pure (zero_v, zero_v)
          else
            let loc ← pure (x - fbb)
            if loc < cf then
              pure (one_v, b * cf + loc)
            else
              let k ← pure (loc - cf)
              if k < cb then
                let idxBp ← pure (b * cb + k)
                let bpVal ← readPackedGenProg (((base, offBp), (gBits, w)), idxBp)
                if bpVal < poolSize then
                  pure (one_v, frontTotal + bpVal)
                else pure (zero_v, zero_v)
              else pure (zero_v, zero_v)
        else pure (zero_v, zero_v)
      else pure (zero_v, zero_v)

/-- Precondition for `permEvalActDestProg`. -/
private def PermEvalPre (w : ℕ) : (PermRt × ℕ) × ℕ → Memory.State → Prop
  | ((prt, _), x), _ => PermRtEnvGen w prt ∧ x < prNMax prt

private theorem front_add_pool_lt_n_max {n_max bpVal : ℕ} (h : bpVal < poolSizeWhp n_max) :
    numBucketsWhp n_max * capFrontWhp n_max + bpVal < n_max := by
  unfold poolSizeWhp at h; omega

private theorem realizes_permEvalActDest :
    Realizes .exact permEvalActDestProg
      (WordEncoding.encode (α := (PermRt × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      PermEvalPre
      (fun _ _ => 0) := by
  unfold permEvalActDestProg
  have hcs : ∀ y s', (Memory.spec 0).clientState s' (readPackedGenProg y) = s' := fun _ _ => rfl
  realize [realizes_readPackedGen, realizes_scanBucketLoop]
  all_goals (
    rcases d with ⟨⟨prt, mode⟩, x⟩
    clear hwords hmem
    dsimp only [PermEvalPre] at h
    obtain ⟨⟨c, U, V, w₀, n_max, henv, heq_prt⟩, hx_lt⟩ := h
    have hw := henv.2.1
    have hw_eq := henv.2.2.1
    subst hw_eq
    generalize prBase prt = base at henv heq_prt
    subst heq_prt
    obtain ⟨hM_lt, hM1_le, h16M, hMcb, hps, _, _, _, _⟩ := perm_bounds henv
    have hcs_sb := (scanBucketLoop_invariant (target := x) henv (Or.inl ⟨rfl, rfl⟩) (s := s)).2.1
    dsimp only [mkPermRt, prBase, prW, prNMax, prM, prCF, prCB, prFrontTotal, prPoolSize, prGBits,
      prOffBktMeta, prOffFbStart, prOffBackPtr, prOffPoolOwner] at *
    simp only [hcs, hcs_sb] at *
    have hMcf_le : numBucketsWhp n_max * capFrontWhp n_max ≤ n_max :=
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (Nat.mul_div_le _ _)
    first
    | exact henv.fits_const (by decide)
    | omega
    | exact henv.fits_of_le_n_max (by omega)
    | (refine (henv.fits_of_le_n_max hMcb).of_le (mul_add_lt_mul_bound ?_ ?_).le
       · assumption
       · first | exact Nat.mod_lt _ (by assumption) | assumption)
    | (apply to_true_exists (w := w)
       refine pr_bp_safe henv _ (mul_add_lt_mul_bound ?_ ?_)
       · assumption
       · first | exact Nat.mod_lt _ (by assumption) | assumption)
    | (refine (henv.fits_of_le_n_max hMcf_le).of_le (mul_add_lt_mul_bound ?_ ?_).le <;> assumption)
    | (refine henv.fits_of_le_n_max (front_add_pool_lt_n_max ?_).le; assumption)
    | (apply to_true_exists (w := w); refine henv.bktMeta_safe ?_; omega)
    | (apply to_true_exists (w := w); refine henv.fbStart_safe ?_; omega)
    | (apply to_true_exists (w := w); refine pr_po_safe henv _ ?_; omega)
    | exact (scanBucketLoop_invariant (target := x) henv (Or.inl ⟨rfl, rfl⟩)).1
  )

/-- Structural `CostBoundedStep` invariant of `permEvalActDestProg`: leaves memory unchanged,
satisfies `ValidProg`, and returns `(actBit, destVal)` with `destVal < n_max`. -/
private theorem permEvalActDestProg_step {c U V w n_max base mode x : ℕ} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base) :
    ∃ r C,
      CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
        (permEvalActDestProg ((mkPermRt c U V w n_max base, mode), x)) s r C ∧
      r.2 < n_max := by
  have hw := henv.2.1
  have hn_pos : 0 < n_max := (whpThreshold_pos c).trans_le henv.2.2.2.1
  have hMcf_le : numBucketsWhp n_max * capFrontWhp n_max ≤ n_max :=
    (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (Nat.mul_div_le _ _)
  have hseg := WhpLargeEnv.seg_end_le c U V w n_max
  have hbm_b := seg_add_le (base := base) hseg.2.2.2.2.1
  have hfb_b := seg_add_le (base := base) hseg.2.2.2.2.2.1
  have hbp_b := seg_add_le (base := base) hseg.2.2.2.2.2.2.1
  have hpo_b := seg_add_le (base := base) hseg.2.2.2.2.2.2.2.2.1
  obtain ⟨_, hsb_st, _, hsb_vp⟩ :=
    scanBucketLoop_invariant (target := x) henv (Or.inl ⟨rfl, rfl⟩) (s := s)
  let F := base + largeSpaceWhp c U V w n_max
  have hret : ∀ {r : ℕ × ℕ}, r.2 < n_max →
      ∃ r' C, CostBoundedStep w F s (pure r) s r' C ∧ r'.2 < n_max :=
    fun hr => ⟨_, 0, .pure s _, hr⟩
  have hzero : ∃ r' C, CostBoundedStep w F s (pure (0, 0)) s r' C ∧ r'.2 < n_max := hret hn_pos
  have hbind : ∀ {α} {f : Memory.Prog α} {g : α → Memory.Prog (ℕ × ℕ)} {a C₁},
      CostBoundedStep w F s f s a C₁ →
      (∃ r C₂, CostBoundedStep w F s (g a) s r C₂ ∧ r.2 < n_max) →
      ∃ r C, CostBoundedStep w F s (f >>= g) s r C ∧ r.2 < n_max :=
    fun hf ⟨r, C₂, hg, hr⟩ => ⟨r, _, hf.bind hg, hr⟩
  unfold permEvalActDestProg
  dsimp only [mkPermRt, prBase, prW, prNMax, prM, prCF, prCB, prFrontTotal, prPoolSize, prGBits,
    prOffBktMeta, prOffFbStart, prOffBackPtr, prOffPoolOwner]
  simp only [pure_bind]
  by_cases hm : mode = 1
  · simp only [hm, ↓reduceIte]
    by_cases hft : x < numBucketsWhp n_max * capFrontWhp n_max
    · simp only [hft, ↓reduceIte]
      by_cases hcf : 0 < capFrontWhp n_max
      · simp only [hcf, ↓reduceIte]
        by_cases hb : x / capFrontWhp n_max < numBucketsWhp n_max
        · simp only [hb, ↓reduceIte]
          refine hbind (.readPackedGen hw (by omega) hbm_b rfl) ?_
          split_ifs
          · refine hbind (.readPackedGen hw (by omega) hfb_b rfl) ?_
            split_ifs <;> first | exact hzero | exact hret (by omega)
          · exact hzero
        · simp only [hb, ↓reduceIte]; exact hzero
      · simp only [hcf, ↓reduceIte]; exact hzero
    · simp only [hft, ↓reduceIte]
      by_cases hps : x - numBucketsWhp n_max * capFrontWhp n_max < poolSizeWhp n_max
      · simp only [hps, ↓reduceIte]
        by_cases hcb : 0 < capBackWhp n_max
        · simp only [hcb, ↓reduceIte]
          refine hbind (.readPackedGen hw hps hpo_b rfl) ?_
          split_ifs with hb
          · refine hbind (.readPackedGen hw (by omega) hbm_b rfl) ?_
            split_ifs
            · exact hzero
            · refine hbind (.readPackedGen hw
                (mul_add_lt_mul_bound hb (Nat.mod_lt _ hcb)) hbp_b rfl) ?_
              split_ifs
              · refine hbind (.readPackedGen hw (by omega) hfb_b rfl) ?_
                split_ifs <;> first | exact hzero | exact hret (by omega)
              · exact hzero
            · exact hzero
            · exact hzero
          · exact hzero
        · simp only [hcb, ↓reduceIte]; exact hzero
      · simp only [hps, ↓reduceIte]; exact hzero
  · simp only [hm, ↓reduceIte]
    refine hbind (.readPackedGen hw (Nat.lt_succ_self _) hfb_b rfl) ?_
    split_ifs
    · refine hbind ⟨hsb_st, rfl, le_rfl, hsb_vp⟩ ?_
      split_ifs with hb
      · refine hbind (.readPackedGen hw (by omega) hfb_b rfl) ?_
        split_ifs with hxf hloc hk
        · exact hzero
        · exact hret ((mul_add_lt_mul_bound hb hloc).trans_le hMcf_le)
        · refine hbind (.readPackedGen hw (mul_add_lt_mul_bound hb hk) hbp_b rfl) ?_
          split_ifs with hbp'
          · exact hret (front_add_pool_lt_n_max hbp')
          · exact hzero
        · exact hzero
      · exact hzero
    · exact hzero

/-- Step initializing `offPermAct[i] := act₀ i` (`d = ((prt, mode), i)`). -/
@[irreducible] private def permInitActStepProg (d : (PermRt × ℕ) × ℕ) : Memory.Prog ℕ := do
  let prt := d.1.1
  let i ← pure d.2
  let ad ← permEvalActDestProg d
  writePackedGenProg
    ((((prBase prt, prOffPermAct prt), (prPermActBits prt, prW prt)), i), ad.1)
  pure (i + 1)

private theorem memoryCost_permInitActStep_pos (d : (PermRt × ℕ) × ℕ) (s : Memory.State) :
    0 < memoryCost (permInitActStepProg d) s := by
  unfold permInitActStepProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
  change 0 < _ + (4 + 0)
  omega

private theorem realizes_permInitActStep :
    Realizes .exact permInitActStepProg
      (WordEncoding.encode (α := (PermRt × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      PermEvalPre
      (fun _ _ => 0) := by
  unfold permInitActStepProg
  realize [realizes_permEvalActDest, realizes_writePackedGen]
  all_goals (
    rcases d with ⟨⟨prt, mode⟩, i⟩
    clear hwords hmem
    dsimp only [PermEvalPre] at h
    obtain ⟨⟨c, U, V, w₀, n_max, henv, heq_prt⟩, hi_lt⟩ := h
    have hw_eq := henv.2.2.1
    subst hw_eq
    generalize prBase prt = base at henv heq_prt
    subst heq_prt
    dsimp only [mkPermRt, prBase, prW, prNMax, prPermActBits, prOffPermAct] at *
    first
    | exact ⟨⟨c, U, V, w, n_max, henv, rfl⟩, hi_lt⟩
    | exact henv.fits_of_le_n_max (by omega)
    | exact pr_act_safe henv i hi_lt
  )

/-- `iterate` wrapper initializing `offPermAct[0 .. rem - 1]`. -/
@[irreducible] private def permInitActLoopProg (p : ((PermRt × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ :=
  iterate permInitActStepProg p.1.1 p.2 p.1.2

private theorem realizes_permInitActLoop :
    Realizes .exact permInitActLoopProg
      (WordEncoding.encode (α := ((PermRt × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w p s => iterationSafe permInitActStepProg PermEvalPre w p.1.1 p.2 p.1.2 s)
      (fun _ _ => 0) := by
  unfold permInitActLoopProg
  exact Realizes.iterate₀
    (WordEncoding.encode (α := PermRt × ℕ))
    (WordEncoding.encode (α := ℕ))
    realizes_permInitActStep
    memoryCost_permInitActStep_pos

/-- Single step of `permuteInnerLoop`: `st = ((running, curDest), (curQ, curV))`
(`d = ((prt, mode), st)`). -/
@[irreducible] private def permInnerStepProg
    (d : (PermRt × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) : Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ)) := do
  let prt := d.1.1
  let running ← pure d.2.1.1
  let curDest ← pure d.2.1.2
  let curQ ← pure d.2.2.1
  let curV ← pure d.2.2.2
  let base ← pure (prBase prt)
  let w ← pure (prW prt)
  let qBits ← pure (prQuotBits prt)
  let vBits ← pure (prValBits prt)
  let paBits ← pure (prPermActBits prt)
  let offQ ← pure (prOffQuot prt)
  let offV ← pure (prOffVal prt)
  let offPA ← pure (prOffPermAct prt)
  let zero_v ← pure 0
  let one_v ← pure 1
  if running = zero_v then
    let _ ← Memory.read base
    pure d.2
  else
    let actBit ← readPackedGenProg (((base, offPA), (paBits, w)), curDest)
    if actBit = one_v then
      let ad ← permEvalActDestProg (d.1, curDest)
      let nxtQ ← readPackedGenProg (((base, offQ), (qBits, w)), curDest)
      let nxtV ← readPackedGenProg (((base, offV), (vBits, w)), curDest)
      writePackedGenProg ((((base, offPA), (paBits, w)), curDest), zero_v)
      writePackedGenProg ((((base, offQ), (qBits, w)), curDest), curQ)
      writePackedGenProg ((((base, offV), (vBits, w)), curDest), curV)
      pure ((one_v, ad.2), (nxtQ, nxtV))
    else
      writePackedGenProg ((((base, offQ), (qBits, w)), curDest), curQ)
      writePackedGenProg ((((base, offV), (vBits, w)), curDest), curV)
      pure ((zero_v, curDest), (curQ, curV))

private theorem memoryCost_permInnerStep_pos
    (d : (PermRt × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) (s : Memory.State) :
    0 < memoryCost (permInnerStepProg d) s := by
  unfold permInnerStepProg
  simp only [pure_bind]
  split_ifs with hr
  · simp only [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
    change 0 < 1 + 0
    omega
  · simp only [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
    change 0 < 2 + _
    omega

/-- Precondition for `permInnerStepProg` (`curDest < prNMax prt`). -/
private def PermInnerStepPre (w : ℕ)
    (d : (PermRt × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) (_s : Memory.State) : Prop :=
  PermRtEnvGen w d.1.1 ∧ d.2.1.2 < prNMax d.1.1

private theorem realizes_permInnerStep :
    Realizes .exact permInnerStepProg
      (WordEncoding.encode (α := (PermRt × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      PermInnerStepPre
      (fun _ _ => 0) := by
  unfold permInnerStepProg
  have hcs : ∀ y s', (Memory.spec 0).clientState s' (readPackedGenProg y) = s' := fun _ _ => rfl
  realize [realizes_readPackedGen, realizes_writePackedGen, realizes_permEvalActDest]
  all_goals (
    rcases d with ⟨⟨prt, mode⟩, ⟨running, curDest⟩, curQ, curV⟩
    clear hwords hmem
    dsimp only [PermInnerStepPre] at h
    obtain ⟨⟨c, U, V, w₀, n_max, henv, heq_prt⟩, hcd_lt⟩ := h
    have hw_eq := henv.2.2.1
    subst hw_eq
    generalize prBase prt = base at henv heq_prt
    subst heq_prt
    dsimp only [mkPermRt, prBase, prW, prNMax, prQuotBits, prValBits, prPermActBits,
      prOffQuot, prOffVal, prOffPermAct] at *
    simp only [hcs] at *
    first
    | exact henv.fits_const (by decide)
    | (have := henv.fits_hdr_addr (off := 0) (by decide); simpa using this)
    | exact ⟨⟨c, U, V, w, n_max, henv, rfl⟩, hcd_lt⟩
    | (apply to_true_exists (w := w); exact pr_act_safe henv curDest hcd_lt)
    | (apply to_true_exists (w := w); exact henv.quot_safe hcd_lt)
    | (apply to_true_exists (w := w); exact henv.val_safe hcd_lt)
  )

/-- `iterate` wrapper for `permInnerStepProg` (`permuteInnerLoop`). -/
@[irreducible] private def permInnerLoopProg
    (p : ((PermRt × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ) : Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ)) :=
  iterate permInnerStepProg p.1.1 p.2 p.1.2

private theorem realizes_permInnerLoop :
    Realizes .exact permInnerLoopProg
      (WordEncoding.encode (α := ((PermRt × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ))
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (fun w p s => iterationSafe permInnerStepProg PermInnerStepPre w p.1.1 p.2 p.1.2 s)
      (fun _ _ => 0) := by
  unfold permInnerLoopProg
  exact Realizes.iterate₀
    (WordEncoding.encode (α := PermRt × ℕ))
    (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
    realizes_permInnerStep
    memoryCost_permInnerStep_pos

/-- Single-pass `CostBoundedStep` semantics of `permInnerStepProg` from any `curDest < n_max`. -/
private theorem permInnerStepProg_step {c U V w n_max base mode running curDest curQ curV : ℕ}
    {s : Memory.State} (henv : WhpLargeEnv c U V w n_max w base) (hcd : curDest < n_max) :
    let prt := mkPermRt c U V w n_max base
    let actBit := readPacked (base + offPermAct c U V w n_max) (12 * logLogFactor n_max + 4) w
      s.mem curDest
    let ad := (Memory.spec 0).clientResult s (permEvalActDestProg ((prt, mode), curDest))
    let nxtQ := readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w s.mem curDest
    let nxtV := readPacked (base + offValWhp c U w n_max) (valBits V) w s.mem curDest
    let writeQV (m : ℕ → ℕ) :=
      writePacked (base + offValWhp c U w n_max) (valBits V) w
        (writePacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w m curDest curQ)
        curDest curV
    let m1 := writePacked (base + offPermAct c U V w n_max) (12 * logLogFactor n_max + 4) w
      s.mem curDest 0
    let s' : Memory.State :=
      if running = 0 then s
      else if actBit = 1 then { mem := writeQV m1, frontier := s.frontier }
      else { mem := writeQV s.mem, frontier := s.frontier }
    let r : (ℕ × ℕ) × (ℕ × ℕ) :=
      if running = 0 then ((running, curDest), (curQ, curV))
      else if actBit = 1 then ((1, ad.2), (nxtQ, nxtV))
      else ((0, curDest), (curQ, curV))
    (∃ C, CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
      (permInnerStepProg ((prt, mode), ((running, curDest), (curQ, curV)))) s' r C) ∧
    r.1.2 < n_max := by
  have hw := henv.2.1
  obtain ⟨_, _, _, _, _, hpa_w, hqk_w, hvk_w, _⟩ := perm_bounds henv
  have hseg := WhpLargeEnv.seg_end_le c U V w n_max
  have hq_b := seg_add_le (base := base) hseg.1
  have hv_b := seg_add_le (base := base) hseg.2.1
  have hpa_b := seg_add_le (base := base) hseg.2.2.1
  have hbase_lt : base < base + largeSpaceWhp c U V w n_max := by
    have : 32 ≤ largeSpaceWhp c U V w n_max := by dsimp only [largeSpaceWhp]; omega
    omega
  dsimp only
  unfold permInnerStepProg
  dsimp only [mkPermRt, prBase, prW, prQuotBits, prValBits, prPermActBits,
    prOffQuot, prOffVal, prOffPermAct]
  simp only [pure_bind]
  by_cases hr : running = 0
  · simp only [hr, ↓reduceIte]
    exact ⟨⟨_, (CostBoundedStep.memRead hbase_lt rfl).bind (.pure s _)⟩, hcd⟩
  · simp only [hr, ↓reduceIte]
    by_cases ha : readPacked (base + offPermAct c U V w n_max) (12 * logLogFactor n_max + 4) w
        s.mem curDest = 1
    · simp only [ha, ↓reduceIte]
      obtain ⟨r_pe, _, hpe, hpe_lt⟩ := permEvalActDestProg_step (mode := mode) (x := curDest)
        henv (s := s)
      have hpe_res := hpe.clientResult_eq
      dsimp only [mkPermRt] at hpe hpe_res
      refine ⟨⟨_, (CostBoundedStep.readPackedGen hw hcd hpa_b ha).bind <|
        .if_pos rfl <| (hpe.weaken hpe_res.symm le_rfl).bind <|
        (CostBoundedStep.readPackedGen hw hcd hq_b rfl).bind <|
        (CostBoundedStep.readPackedGen hw hcd hv_b rfl).bind <|
        (CostBoundedStep.writePackedGen hw hpa_w hcd hpa_b).bind <|
        (CostBoundedStep.writePackedGen hw hqk_w hcd hq_b).bind <|
        (CostBoundedStep.writePackedGen hw hvk_w hcd hv_b).bind <|
        .pure _ _⟩, hpe_res ▸ hpe_lt⟩
    · simp only [ha, ↓reduceIte]
      exact ⟨⟨_, (CostBoundedStep.readPackedGen hw hcd hpa_b rfl).bind <|
        .if_neg ha <|
        (CostBoundedStep.writePackedGen hw hqk_w hcd hq_b).bind <|
        (CostBoundedStep.writePackedGen hw hvk_w hcd hv_b).bind <| .pure _ _⟩, hcd⟩

/-- Unconditional `iterationSafe` + `ValidProg` for `permInnerLoopProg` from any
`curDest < n_max`. -/
private theorem permInnerLoop_safe_and_valid {c U V w n_max base mode : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) :
    let prt := mkPermRt c U V w n_max base
    ∀ k st (s : Memory.State),
      st.1.2 < n_max →
      let prog := permInnerLoopProg (((prt, mode), st), k)
      iterationSafe permInnerStepProg PermInnerStepPre w (prt, mode) k st s ∧
      ((Memory.spec 0).clientResult s prog).1.2 < n_max ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  intro prt k st s hcd
  unfold permInnerLoopProg
  obtain ⟨hsafe, hvp, hcd'⟩ := validProg_iterate_of_inv (w := w)
    (F := base + largeSpaceWhp c U V w n_max) (body := permInnerStepProg) (d := (prt, mode))
    (n := k) (safe := PermInnerStepPre) (fun _ (st : (ℕ × ℕ) × (ℕ × ℕ)) _ => st.1.2 < n_max)
    (fun _ _ ⟨⟨running, curDest⟩, curQ, curV⟩ s hcd => by
      obtain ⟨⟨_, hstep⟩, hlt⟩ := permInnerStepProg_step (mode := mode)
        (running := running) (curQ := curQ) (curV := curV) henv hcd (s := s)
      exact ⟨⟨⟨c, U, V, w, n_max, henv, rfl⟩, hcd⟩, hstep.validProg, hstep.clientResult_eq ▸ hlt⟩)
    hcd
  exact ⟨hsafe, hcd', hvp⟩

/-- Outer step of `permuteOuterLoop` at slot `idx` (`d = ((prt, mode), idx)`). -/
@[irreducible] private def permOuterStepProg (d : (PermRt × ℕ) × ℕ) : Memory.Prog ℕ := do
  let prt := d.1.1
  let idx ← pure d.2
  let base ← pure (prBase prt)
  let w ← pure (prW prt)
  let nMax ← pure (prNMax prt)
  let qBits ← pure (prQuotBits prt)
  let vBits ← pure (prValBits prt)
  let paBits ← pure (prPermActBits prt)
  let offQ ← pure (prOffQuot prt)
  let offV ← pure (prOffVal prt)
  let offPA ← pure (prOffPermAct prt)
  let zero_v ← pure 0
  let one_v ← pure 1
  let actBit ← readPackedGenProg (((base, offPA), (paBits, w)), idx)
  if actBit = one_v then
    let ad ← permEvalActDestProg d
    let q0 ← readPackedGenProg (((base, offQ), (qBits, w)), idx)
    let v0 ← readPackedGenProg (((base, offV), (vBits, w)), idx)
    writePackedGenProg ((((base, offPA), (paBits, w)), idx), zero_v)
    let _ ← permInnerLoopProg (((d.1, ((one_v, ad.2), (q0, v0))), nMax))
    pure (idx + one_v)
  else
    pure (idx + one_v)

private theorem memoryCost_permOuterStep_pos (d : (PermRt × ℕ) × ℕ) (s : Memory.State) :
    0 < memoryCost (permOuterStepProg d) s := by
  unfold permOuterStepProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
  change 0 < 2 + _
  omega

private theorem realizes_permOuterStep :
    Realizes .exact permOuterStepProg
      (WordEncoding.encode (α := (PermRt × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      PermEvalPre
      (fun _ _ => 0) := by
  unfold permOuterStepProg
  have hcs : ∀ y s', (Memory.spec 0).clientState s' (readPackedGenProg y) = s' := fun _ _ => rfl
  realize [realizes_readPackedGen, realizes_writePackedGen, realizes_permEvalActDest,
      realizes_permInnerLoop]
  all_goals (
    rcases d with ⟨⟨prt, mode⟩, idx⟩
    clear hwords hmem
    dsimp only [PermEvalPre] at h
    obtain ⟨⟨c, U, V, w₀, n_max, henv, heq_prt⟩, hidx_lt⟩ := h
    have hw_eq := henv.2.2.1
    subst hw_eq
    generalize prBase prt = base at henv heq_prt
    subst heq_prt
    dsimp only [mkPermRt, prBase, prW, prNMax, prQuotBits, prValBits, prPermActBits,
      prOffQuot, prOffVal, prOffPermAct] at *
    simp only [hcs] at *
    first
    | exact henv.fits_const (by decide)
    | exact henv.fits_of_le_n_max (by omega)
    | exact ⟨⟨c, U, V, w, n_max, henv, rfl⟩, hidx_lt⟩
    | (apply to_true_exists (w := w); exact pr_act_safe henv idx hidx_lt)
    | (apply to_true_exists (w := w); exact henv.quot_safe hidx_lt)
    | (apply to_true_exists (w := w); exact henv.val_safe hidx_lt)
    | (obtain ⟨r_pe, _, hpe, hlt_pe⟩ :=
         permEvalActDestProg_step (mode := mode) (x := idx) henv (s := s)
       have hlt : ((Memory.spec 0).clientResult s
           (permEvalActDestProg ((mkPermRt c U V w n_max base, mode), idx))).2 < n_max :=
         hpe.clientResult_eq ▸ hlt_pe
       dsimp only [mkPermRt] at hlt
       exact (permInnerLoop_safe_and_valid henv n_max _ _ hlt).1)
  )

/-- `iterate` wrapper for `permOuterStepProg` (`permuteOuterLoop`). -/
@[irreducible] private def permOuterLoopProg (p : ((PermRt × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ :=
  iterate permOuterStepProg p.1.1 p.2 p.1.2

private theorem realizes_permOuterLoop :
    Realizes .exact permOuterLoopProg
      (WordEncoding.encode (α := ((PermRt × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w p s => iterationSafe permOuterStepProg PermEvalPre w p.1.1 p.2 p.1.2 s)
      (fun _ _ => 0) := by
  unfold permOuterLoopProg
  exact Realizes.iterate₀
    (WordEncoding.encode (α := PermRt × ℕ))
    (WordEncoding.encode (α := ℕ))
    realizes_permOuterStep
    memoryCost_permOuterStep_pos

/-- Complete in-place `permuteByTarget` in `Memory.Prog` (`d = (prt, mode)`). -/
@[irreducible] def permuteByTargetProg (d : PermRt × ℕ) : Memory.Prog Unit := do
  let nMax ← pure (prNMax d.1)
  let zero_v ← pure 0
  let _ ← permInitActLoopProg ((d, zero_v), nMax)
  let _ ← permOuterLoopProg ((d, zero_v), nMax)
  pure ()

/-- A loop over slots `0 .. n_max - 1` whose step returns the next slot is safe under
`PermEvalPre`. -/
private theorem permSlotLoop_safe {c U V w n_max base mode : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) {step : (PermRt × ℕ) × ℕ → Memory.Prog ℕ}
    (hres : ∀ d s, (Memory.spec 0).clientResult s (step d) = d.2 + 1) (s : Memory.State) :
    iterationSafe step PermEvalPre w (mkPermRt c U V w n_max base, mode) n_max 0 s :=
  iterationSafe_of_stateless_step step PermEvalPre
    (fun _ hi _ => ⟨⟨c, U, V, w, n_max, henv, rfl⟩, hi⟩) (fun _ _ s => hres _ s) n_max 0 s
    (Nat.zero_add _).le

theorem realizes_permuteByTarget :
    Realizes .exact permuteByTargetProg
      (WordEncoding.encode (α := PermRt × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => PermRtEnvGen w d.1)
      (fun _ _ => 0) := by
  unfold permuteByTargetProg
  realize [realizes_permInitActLoop, realizes_permOuterLoop]
  all_goals (
    rcases d with ⟨prt, mode⟩
    clear hwords hmem
    obtain ⟨c, U, V, w₀, n_max, henv, heq_prt⟩ := h
    have hw_eq := henv.2.2.1
    subst hw_eq
    have hN_eq : prt.1.2.1 = n_max := congrArg prNMax heq_prt
    dsimp only [prNMax] at *
    rw [heq_prt]
    first
    | exact permSlotLoop_safe henv (fun _ _ => by
        unfold permInitActStepProg
        simp only [pure_bind, clientResult_bind, StateTransitionSpec.clientResult_pure]) _
    | exact permSlotLoop_safe henv (fun _ _ => by
        unfold permOuterStepProg
        simp only [pure_bind, clientResult_bind]
        split_ifs <;> simp only [clientResult_bind, StateTransitionSpec.clientResult_pure]) _
  )

section PermuteSpec

private theorem perm_seg_disjoint (c U V w n_max : ℕ) :
    offQuotWhp c w n_max + packedWords n_max (quotBitsWhp U n_max) w = offValWhp c U w n_max ∧
    offValWhp c U w n_max + packedWords n_max (valBits V) w = offPermAct c U V w n_max ∧
    offPermAct c U V w n_max + packedWords n_max (12 * logLogFactor n_max + 4) w =
      offLocState c U V w n_max :=
  ⟨rfl, rfl, rfl⟩

private def PermTripleMem (base c U V w n_max : ℕ) (act : ℕ → Bool) (qArr vArr : ℕ → ℕ)
    (mem₀ mem : ℕ → ℕ) : Prop :=
  (∀ i < n_max,
    readPacked (base + offPermAct c U V w n_max) (12 * logLogFactor n_max + 4) w mem i =
      if act i then 1 else 0) ∧
  (∀ i < n_max,
    readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w mem i = qArr i ∧
    qArr i < 2 ^ quotBitsWhp U n_max) ∧
  (∀ i < n_max,
    readPacked (base + offValWhp c U w n_max) (valBits V) w mem i = vArr i ∧
    vArr i < 2 ^ valBits V) ∧
  (∀ a, (a < base + offQuotWhp c w n_max ∨ base + offLocState c U V w n_max ≤ a) →
    mem a = mem₀ a)

private theorem PermTripleMem.writeAct {base c U V w n_max idx : ℕ} {act : ℕ → Bool}
    {qArr vArr mem₀ mem : ℕ → ℕ} (hw : 0 < w) (hidx : idx < n_max) (b : Bool)
    (htm : PermTripleMem base c U V w n_max act qArr vArr mem₀ mem) :
    PermTripleMem base c U V w n_max (Function.update act idx b) qArr vArr mem₀
      (writePacked (base + offPermAct c U V w n_max) (12 * logLogFactor n_max + 4) w mem idx
        (if b then 1 else 0)) := by
  have hdisj := perm_seg_disjoint c U V w n_max
  have hbv : (if b then 1 else 0) < 2 ^ (12 * logLogFactor n_max + 4) := by cases b <;> simp
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun a ha => ?_⟩
  · rw [readPacked_writePacked_update hw hbv (f := fun j => if act j then 1 else 0) (htm.1 i hi)]
    rcases eq_or_ne i idx with rfl | hne <;> simp [*]
  · rw [readPacked_writePacked_disjoint hw hi hidx (Or.inl (by omega))]; exact htm.2.1 i hi
  · rw [readPacked_writePacked_disjoint hw hi hidx (Or.inl (by omega))]; exact htm.2.2.1 i hi
  · rw [writePacked_outside hw _ hidx _ (by omega)]; exact htm.2.2.2 a ha

private theorem PermTripleMem.writeQuot {base c U V w n_max idx qv : ℕ} {act : ℕ → Bool}
    {qArr vArr mem₀ mem : ℕ → ℕ} (hw : 0 < w) (hidx : idx < n_max)
    (hqv : qv < 2 ^ quotBitsWhp U n_max)
    (htm : PermTripleMem base c U V w n_max act qArr vArr mem₀ mem) :
    PermTripleMem base c U V w n_max act (Function.update qArr idx qv) vArr mem₀
      (writePacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w mem idx qv) := by
  have hdisj := perm_seg_disjoint c U V w n_max
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun a ha => ?_⟩
  · rw [readPacked_writePacked_disjoint hw hi hidx (Or.inr (by omega))]; exact htm.1 i hi
  · refine ⟨readPacked_writePacked_update hw hqv (htm.2.1 i hi).1, ?_⟩
    rcases eq_or_ne i idx with rfl | hne <;> simp [*, (htm.2.1 i hi).2]
  · rw [readPacked_writePacked_disjoint hw hi hidx (Or.inr (by omega))]; exact htm.2.2.1 i hi
  · rw [writePacked_outside hw _ hidx _ (by omega)]; exact htm.2.2.2 a ha

private theorem PermTripleMem.writeVal {base c U V w n_max idx vv : ℕ} {act : ℕ → Bool}
    {qArr vArr mem₀ mem : ℕ → ℕ} (hw : 0 < w) (hidx : idx < n_max)
    (hvv : vv < 2 ^ valBits V)
    (htm : PermTripleMem base c U V w n_max act qArr vArr mem₀ mem) :
    PermTripleMem base c U V w n_max act qArr (Function.update vArr idx vv) mem₀
      (writePacked (base + offValWhp c U w n_max) (valBits V) w mem idx vv) := by
  have hdisj := perm_seg_disjoint c U V w n_max
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun a ha => ?_⟩
  · rw [readPacked_writePacked_disjoint hw hi hidx (Or.inr (by omega))]; exact htm.1 i hi
  · rw [readPacked_writePacked_disjoint hw hi hidx (Or.inl (by omega))]; exact htm.2.1 i hi
  · refine ⟨readPacked_writePacked_update hw hvv (htm.2.2.1 i hi).1, ?_⟩
    rcases eq_or_ne i idx with rfl | hne <;> simp [*, (htm.2.2.1 i hi).2]
  · rw [writePacked_outside hw _ hidx _ (by omega)]; exact htm.2.2.2 a ha

private theorem permInitActLoop_spec {c U V w n_max base mode : ℕ}
    {act₀ : ℕ → Bool} {qArr vArr : ℕ → ℕ} {s₀ : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hq : ∀ i < n_max,
      readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w s₀.mem i = qArr i ∧
      qArr i < 2 ^ quotBitsWhp U n_max)
    (hv : ∀ i < n_max,
      readPacked (base + offValWhp c U w n_max) (valBits V) w s₀.mem i = vArr i ∧
      vArr i < 2 ^ valBits V)
    (heval : ∀ x < n_max, ∀ s' : Memory.State,
      (∀ a, (a < base + offQuotWhp c w n_max ∨ base + offLocState c U V w n_max ≤ a) →
        s'.mem a = s₀.mem a) →
      ((Memory.spec 0).clientResult s'
        (permEvalActDestProg ((mkPermRt c U V w n_max base, mode), x))).1 =
        (if act₀ x then 1 else 0)) :
    let prog := permInitActLoopProg (((mkPermRt c U V w n_max base, mode), 0), n_max)
    let s' := (Memory.spec 0).clientState s₀ prog
    (∀ i < n_max,
      readPacked (base + offPermAct c U V w n_max) (12 * logLogFactor n_max + 4) w s'.mem i =
        if act₀ i then 1 else 0) ∧
    (∀ i < n_max,
      readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w s'.mem i = qArr i) ∧
    (∀ i < n_max,
      readPacked (base + offValWhp c U w n_max) (valBits V) w s'.mem i = vArr i) ∧
    (∀ a, (a < base + offQuotWhp c w n_max ∨ base + offLocState c U V w n_max ≤ a) →
      s'.mem a = s₀.mem a) ∧
    s'.frontier = s₀.frontier ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s₀ prog := by
  have hw := henv.2.1
  obtain ⟨_, _, _, _, _, hpa_w, _, _, _⟩ := perm_bounds henv
  have hdisj := perm_seg_disjoint c U V w n_max
  have hpa_b := seg_add_le (base := base) (WhpLargeEnv.seg_end_le c U V w n_max).2.2.1
  have hbit_lt : ∀ b : Bool, (if b then 1 else 0) < 2 ^ (12 * logLogFactor n_max + 4) := by
    intro b; cases b <;> simp
  unfold permInitActLoopProg
  obtain ⟨-, hvp, -, hact, hqr, hvr, hout, hfr⟩ := validProg_iterate_of_inv (w := w)
    (F := base + largeSpaceWhp c U V w n_max) (body := permInitActStepProg)
    (d := (mkPermRt c U V w n_max base, mode)) (n := n_max) (safe := fun _ _ _ => True)
    (fun k i t => i = k ∧
      (∀ j < k, readPacked (base + offPermAct c U V w n_max) (12 * logLogFactor n_max + 4) w
        t.mem j = if act₀ j then 1 else 0) ∧
      (∀ j < n_max,
        readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w t.mem j = qArr j) ∧
      (∀ j < n_max, readPacked (base + offValWhp c U w n_max) (valBits V) w t.mem j = vArr j) ∧
      (∀ a, (a < base + offQuotWhp c w n_max ∨ base + offLocState c U V w n_max ≤ a) →
        t.mem a = s₀.mem a) ∧
      t.frontier = s₀.frontier)
    (fun k hk a t ⟨ha, hact, hqr, hvr, hout, hfr⟩ => by
      subst a
      obtain ⟨r_pe, C_pe, hpe, _⟩ := permEvalActDestProg_step (mode := mode) (x := k) henv (s := t)
      have hr1 : r_pe.1 = if act₀ k then 1 else 0 := hpe.clientResult_eq ▸ heval k hk t hout
      have hstep : CostBoundedStep w (base + largeSpaceWhp c U V w n_max) t
          (permInitActStepProg ((mkPermRt c U V w n_max base, mode), k))
          { mem := writePacked (base + offPermAct c U V w n_max) (12 * logLogFactor n_max + 4) w
              t.mem k (if act₀ k then 1 else 0)
            frontier := t.frontier } (k + 1) (C_pe + (4 + 0)) := by
        unfold permInitActStepProg
        dsimp only [mkPermRt, prBase, prOffPermAct, prPermActBits, prW]
        dsimp only [mkPermRt] at hpe
        simp only [pure_bind]
        refine hpe.bind ?_
        rw [hr1]
        exact (CostBoundedStep.writePackedGen hw hpa_w hk hpa_b).bind (.pure _ _)
      rw [hstep.clientState_eq, hstep.clientResult_eq]
      dsimp only
      refine ⟨trivial, hstep.validProg, rfl, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
        fun a ha => ?_, hfr⟩
      · rcases eq_or_ne i k with rfl | hne
        · exact readPacked_writePacked_self _ _ _ _ _ (hbit_lt _)
        · exact (readPacked_writePacked_of_ne hw t.mem hne _).trans (hact i (by omega))
      · exact (readPacked_writePacked_disjoint hw hi hk (Or.inl (by omega))).trans (hqr i hi)
      · exact (readPacked_writePacked_disjoint hw hi hk (Or.inl (by omega))).trans (hvr i hi)
      · exact (writePacked_outside hw _ hk _ (by omega)).trans (hout a ha))
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun i hi => (hq i hi).1,
      fun i hi => (hv i hi).1, fun _ _ => rfl, rfl⟩
  exact ⟨hact, hqr, hvr, hout, hfr, hvp⟩

/-- The words `((running, curDest), (curQ, curV))` that `permInnerStepProg` carries for a chain
state. -/
private def permChainWord : PermChainState → (ℕ × ℕ) × (ℕ × ℕ)
  | (running, curDest, curQ, curV, _) => ((if running then 1 else 0, curDest), (curQ, curV))

/-- Invariant of the chain loop: the packed arrays hold the state's `(act, q, v)`, every active
slot is an initially active slot below `n_max`, and the carried slot and pair fit their fields. -/
private def PermChainInv (base c U V w n_max : ℕ) (act₀ : ℕ → Bool) (mem₀ mem : ℕ → ℕ)
    (st : PermChainState) : Prop :=
  let (_, curDest, curQ, curV, act, q, v) := st
  PermTripleMem base c U V w n_max act q v mem₀ mem ∧
  (∀ i, act i = true → i < n_max ∧ act₀ i = true) ∧
  curDest < n_max ∧ curQ < 2 ^ quotBitsWhp U n_max ∧ curV < 2 ^ valBits V

/-- One step of `permInnerStepProg` performs `permuteInnerStep` on the packed arrays. -/
private theorem permInnerStep_spec {c U V w n_max base mode : ℕ}
    {act₀ : ℕ → Bool} {dest : ℕ → ℕ} {s₀ : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (heval : ∀ x < n_max, ∀ s' : Memory.State,
      (∀ a, (a < base + offQuotWhp c w n_max ∨ base + offLocState c U V w n_max ≤ a) →
        s'.mem a = s₀.mem a) →
      act₀ x = true →
      ((Memory.spec 0).clientResult s'
        (permEvalActDestProg ((mkPermRt c U V w n_max base, mode), x))).2 = dest x ∧
      dest x < n_max)
    (st : PermChainState) (s : Memory.State)
    (hst : PermChainInv base c U V w n_max act₀ s₀.mem s.mem st) :
    let p := permInnerStepProg ((mkPermRt c U V w n_max base, mode), permChainWord st)
    (Memory.spec 0).clientResult s p = permChainWord (permuteInnerStep dest st) ∧
    PermChainInv base c U V w n_max act₀ s₀.mem ((Memory.spec 0).clientState s p).mem
      (permuteInnerStep dest st) ∧
    ((Memory.spec 0).clientState s p).frontier = s.frontier := by
  intro p
  obtain ⟨running, curDest, curQ, curV, act, q, v⟩ := st
  obtain ⟨htm, hinv, hcd, hcq, hcv⟩ := hst
  have hw := henv.2.1
  obtain ⟨⟨_, hstep⟩, _⟩ := permInnerStepProg_step (mode := mode)
    (running := if running then 1 else 0) (curQ := curQ) (curV := curV) henv hcd (s := s)
  have hst_eq : (Memory.spec 0).clientState s p = _ := hstep.clientState_eq
  have hres_eq : (Memory.spec 0).clientResult s p = _ := hstep.clientResult_eq
  cases running with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hst_eq hres_eq
    rw [hst_eq, hres_eq]
    exact ⟨rfl, ⟨htm, hinv, hcd, hcq, hcv⟩, rfl⟩
  | true =>
    have hpa_cd := htm.1 curDest hcd
    by_cases ha : act curDest = true
    · obtain ⟨_, ha0⟩ := hinv curDest ha
      obtain ⟨had2_eq, hdest_lt⟩ := heval curDest hcd s htm.2.2.2 ha0
      have hpa1 : readPacked (base + offPermAct c U V w n_max) (12 * logLogFactor n_max + 4) w
          s.mem curDest = 1 := by simpa [ha] using hpa_cd
      simp only [↓reduceIte, Nat.one_ne_zero, hpa1] at hst_eq hres_eq
      have hstep_p : permuteInnerStep dest (true, curDest, curQ, curV, act, q, v) =
          (true, dest curDest, q curDest, v curDest, Function.update act curDest false,
            Function.update q curDest curQ, Function.update v curDest curV) := by
        simp [permuteInnerStep, ha]
      rw [hst_eq, hres_eq, had2_eq, (htm.2.1 curDest hcd).1, (htm.2.2.1 curDest hcd).1, hstep_p]
      refine ⟨rfl, ⟨((htm.writeAct hw hcd false).writeQuot hw hcd hcq).writeVal hw hcd hcv,
        fun i hi => ?_, hdest_lt, (htm.2.1 curDest hcd).2, (htm.2.2.1 curDest hcd).2⟩, rfl⟩
      rcases eq_or_ne i curDest with rfl | hne
      · simp at hi
      · exact hinv i (by rwa [Function.update_of_ne hne] at hi)
    · have haf : act curDest = false := Bool.eq_false_iff.mpr ha
      have hpa0 : readPacked (base + offPermAct c U V w n_max) (12 * logLogFactor n_max + 4) w
          s.mem curDest = 0 := by simpa [haf] using hpa_cd
      simp only [↓reduceIte, Nat.one_ne_zero, hpa0, Nat.zero_ne_one] at hst_eq hres_eq
      have hstep_p : permuteInnerStep dest (true, curDest, curQ, curV, act, q, v) =
          (false, curDest, curQ, curV, act,
            Function.update q curDest curQ, Function.update v curDest curV) := by
        simp [permuteInnerStep, haf]
      rw [hst_eq, hres_eq, hstep_p]
      exact ⟨rfl, ⟨(htm.writeQuot hw hcd hcq).writeVal hw hcd hcv, hinv, hcd, hcq, hcv⟩, rfl⟩

/-- `k` steps of `permInnerLoopProg` perform `permuteInnerLoop dest k` on the packed arrays. -/
private theorem permInnerLoop_spec {c U V w n_max base mode : ℕ}
    {act₀ : ℕ → Bool} {dest : ℕ → ℕ} {s₀ : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (heval : ∀ x < n_max, ∀ s' : Memory.State,
      (∀ a, (a < base + offQuotWhp c w n_max ∨ base + offLocState c U V w n_max ≤ a) →
        s'.mem a = s₀.mem a) →
      act₀ x = true →
      ((Memory.spec 0).clientResult s'
        (permEvalActDestProg ((mkPermRt c U V w n_max base, mode), x))).2 = dest x ∧
      dest x < n_max)
    (k : ℕ) (st : PermChainState) (s : Memory.State)
    (hst : PermChainInv base c U V w n_max act₀ s₀.mem s.mem st) :
    let s' := (Memory.spec 0).clientState s
      (permInnerLoopProg (((mkPermRt c U V w n_max base, mode), permChainWord st), k))
    PermChainInv base c U V w n_max act₀ s₀.mem s'.mem (permuteInnerLoop dest k st) ∧
    s'.frontier = s.frontier := by
  unfold permInnerLoopProg
  obtain ⟨st', -, hinv, hfr, heq⟩ := iterate_invariant_of permInnerStepProg
    (mkPermRt c U V w n_max base, mode)
    (fun j a t => ∃ st', a = permChainWord st' ∧
      PermChainInv base c U V w n_max act₀ s₀.mem t.mem st' ∧ t.frontier = s.frontier ∧
      permuteInnerLoop dest j st' = permuteInnerLoop dest k st)
    (fun _ _ t ⟨st', ha, hinv, hfr, heq⟩ => by
      subst ha
      obtain ⟨hr, hinv', hfr'⟩ := permInnerStep_spec (mode := mode) henv heval st' t hinv
      exact ⟨_, hr, hinv', hfr'.trans hfr, heq⟩)
    ⟨st, rfl, hst, rfl, rfl⟩
  change st' = _ at heq
  subst heq
  exact ⟨hinv, hfr⟩

private theorem permOuterLoop_spec {c U V w n_max base mode : ℕ}
    {act₀ : ℕ → Bool} {dest qArr vArr : ℕ → ℕ} {s₀ : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (heval : ∀ x < n_max, ∀ s' : Memory.State,
      (∀ a, (a < base + offQuotWhp c w n_max ∨ base + offLocState c U V w n_max ≤ a) →
        s'.mem a = s₀.mem a) →
      act₀ x = true →
      ((Memory.spec 0).clientResult s'
        (permEvalActDestProg ((mkPermRt c U V w n_max base, mode), x))).2 = dest x ∧
      dest x < n_max) :
    let prt := mkPermRt c U V w n_max base
    let actInit : ℕ → Bool := fun i => decide (i < n_max) && act₀ i
    ∀ s₁ : Memory.State,
      PermTripleMem base c U V w n_max actInit qArr vArr s₀.mem s₁.mem →
      (∀ i, actInit i = true → i < n_max ∧ act₀ i = true) →
      let prog := permOuterLoopProg (((prt, mode), 0), n_max)
      let s' := (Memory.spec 0).clientState s₁ prog
      let fin := permuteOuterLoop n_max dest n_max (actInit, qArr, vArr)
      PermTripleMem base c U V w n_max fin.1 fin.2.1 fin.2.2 s₀.mem s'.mem ∧
      (∀ i, fin.1 i = true → i < n_max ∧ act₀ i = true) ∧
      s'.frontier = s₁.frontier ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s₁ prog := by
  intro prt actInit s₁ htm₁ hinv₁
  have hw := henv.2.1
  obtain ⟨_, _, _, _, _, hpa_w, _, _, _⟩ := perm_bounds henv
  have hseg := WhpLargeEnv.seg_end_le c U V w n_max
  have hq_b := seg_add_le (base := base) hseg.1
  have hv_b := seg_add_le (base := base) hseg.2.1
  have hpa_b := seg_add_le (base := base) hseg.2.2.1
  unfold permOuterLoopProg
  obtain ⟨-, hvp, -, htm', hinv', hfr'⟩ := validProg_iterate_of_inv (w := w)
    (F := base + largeSpaceWhp c U V w n_max) (body := permOuterStepProg) (d := (prt, mode))
    (n := n_max) (safe := fun _ _ _ => True)
    (fun k i t => i = k ∧
      PermTripleMem base c U V w n_max (permuteOuterLoop n_max dest k (actInit, qArr, vArr)).1
        (permuteOuterLoop n_max dest k (actInit, qArr, vArr)).2.1
        (permuteOuterLoop n_max dest k (actInit, qArr, vArr)).2.2 s₀.mem t.mem ∧
      (∀ i, (permuteOuterLoop n_max dest k (actInit, qArr, vArr)).1 i = true →
        i < n_max ∧ act₀ i = true) ∧
      t.frontier = s₁.frontier)
    (fun k₀ hk_lt a s ⟨ha, htm, hinv, hfr⟩ => by
      subst a
      set cur := permuteOuterLoop n_max dest k₀ (actInit, qArr, vArr)
      rcases hcur : cur with ⟨act, q, v⟩
      rw [hcur] at htm hinv
      have hpa_k := htm.1 k₀ hk_lt
      by_cases ha : act k₀ = true
      · obtain ⟨_, ha0⟩ := hinv k₀ ha
        obtain ⟨had2_eq, hdest_lt⟩ := heval k₀ hk_lt s htm.2.2.2 ha0
        obtain ⟨r_pe, C_pe, hpe, _⟩ :=
          permEvalActDestProg_step (mode := mode) (x := k₀) henv (s := s)
        have hr2 : r_pe.2 = dest k₀ := hpe.clientResult_eq ▸ had2_eq
        have hpa1 : readPacked (base + offPermAct c U V w n_max) (12 * logLogFactor n_max + 4) w
            s.mem k₀ = 1 := by simpa [ha] using hpa_k
        set s_clr : Memory.State :=
          { mem := writePacked (base + offPermAct c U V w n_max) (12 * logLogFactor n_max + 4) w
              s.mem k₀ 0
            frontier := s.frontier }
        have hinv_clr : ∀ i, Function.update act k₀ false i = true →
            i < n_max ∧ act₀ i = true := fun i hi => by
          rcases eq_or_ne i k₀ with rfl | hne
          · simp at hi
          · exact hinv i (by rwa [Function.update_of_ne hne] at hi)
        obtain ⟨⟨htm_in, hinv_in, -⟩, hf_in⟩ := permInnerLoop_spec (mode := mode) henv heval n_max
          (true, dest k₀, q k₀, v k₀, Function.update act k₀ false, q, v) s_clr
          ⟨htm.writeAct hw hk_lt false, hinv_clr, hdest_lt, (htm.2.1 k₀ hk_lt).2,
            (htm.2.2.1 k₀ hk_lt).2⟩
        have hvp_in := (permInnerLoop_safe_and_valid (mode := mode) henv n_max
          ((1, dest k₀), (q k₀, v k₀)) s_clr hdest_lt).2.2
        set s_in := (Memory.spec 0).clientState s_clr
          (permInnerLoopProg (((prt, mode), ((1, dest k₀), (q k₀, v k₀))), n_max))
        set C_in := memoryCost
          (permInnerLoopProg (((prt, mode), ((1, dest k₀), (q k₀, v k₀))), n_max)) s_clr
        have hstep : CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
            (permOuterStepProg ((prt, mode), k₀)) s_in (k₀ + 1)
            (2 + (C_pe + (2 + (2 + (4 + (C_in + 0)))))) := by
          unfold permOuterStepProg
          dsimp only [prt, mkPermRt, prBase, prW, prNMax, prQuotBits, prValBits, prPermActBits,
            prOffQuot, prOffVal, prOffPermAct]
          dsimp only [mkPermRt] at hpe hvp_in
          simp only [pure_bind]
          refine (CostBoundedStep.readPackedGen hw hk_lt hpa_b hpa1).bind <|
            .if_pos rfl <| hpe.bind <|
            (CostBoundedStep.readPackedGen hw hk_lt hq_b (htm.2.1 k₀ hk_lt).1).bind <|
            (CostBoundedStep.readPackedGen hw hk_lt hv_b (htm.2.2.1 k₀ hk_lt).1).bind <|
            (CostBoundedStep.writePackedGen hw hpa_w hk_lt hpa_b).bind ?_
          rw [hr2]
          exact (CostBoundedStep.mk (C := C_in) rfl rfl le_rfl hvp_in).bind (.pure _ _)
        have hstep_cur : permuteOuterLoop n_max dest (k₀ + 1) (actInit, qArr, vArr) =
            (let (_, _, _, _, act', q', v') :=
               permuteInnerLoop dest n_max
                 (true, dest k₀, q k₀, v k₀, Function.update act k₀ false, q, v)
             (act', q', v')) := by
          change permuteOuterStep n_max dest k₀ cur = _
          rw [hcur]; simp [permuteOuterStep, ha]
        rw [hstep.clientState_eq, hstep.clientResult_eq, hstep_cur]
        exact ⟨trivial, hstep.validProg, rfl, htm_in, hinv_in, hf_in.trans hfr⟩
      · have haf : act k₀ = false := Bool.eq_false_iff.mpr ha
        have hpa0 : readPacked (base + offPermAct c U V w n_max) (12 * logLogFactor n_max + 4) w
            s.mem k₀ = 0 := by simpa [haf] using hpa_k
        have hstep : CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
            (permOuterStepProg ((prt, mode), k₀)) s (k₀ + 1) (2 + 0) := by
          unfold permOuterStepProg
          dsimp only [prt, mkPermRt, prBase, prW, prNMax, prQuotBits, prValBits, prPermActBits,
            prOffQuot, prOffVal, prOffPermAct]
          simp only [pure_bind]
          exact (CostBoundedStep.readPackedGen hw hk_lt hpa_b hpa0).bind
            (.if_neg Nat.zero_ne_one (.pure s (k₀ + 1)))
        have hstep_cur : permuteOuterLoop n_max dest (k₀ + 1) (actInit, qArr, vArr) =
            (act, q, v) := by
          change permuteOuterStep n_max dest k₀ cur = _
          rw [hcur]; simp [permuteOuterStep, haf]
        rw [hstep.clientState_eq, hstep.clientResult_eq, hstep_cur]
        exact ⟨trivial, hstep.validProg, rfl, htm, hinv, hfr⟩)
    ⟨rfl, htm₁, hinv₁, rfl⟩
  exact ⟨htm', hinv', hfr', hvp⟩

/-- Exact memory specification of `permuteByTargetProg`: rearranges `offQuotWhp` and `offValWhp`
according to `permuteByTarget n_max dest act₀ qArr vArr` while leaving all memory words outside
`[base + offQuotWhp c w n_max, base + offLocState c U V w n_max)` unchanged. -/
theorem permuteByTargetProg_spec {c U V w n_max base mode : ℕ}
    {act₀ : ℕ → Bool} {dest qArr vArr : ℕ → ℕ} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hq : ∀ i < n_max,
      readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w s.mem i = qArr i ∧
      qArr i < 2 ^ quotBitsWhp U n_max)
    (hv : ∀ i < n_max,
      readPacked (base + offValWhp c U w n_max) (valBits V) w s.mem i = vArr i ∧
      vArr i < 2 ^ valBits V)
    (heval : ∀ x < n_max, ∀ s' : Memory.State,
      (∀ a, (a < base + offQuotWhp c w n_max ∨ base + offLocState c U V w n_max ≤ a) →
        s'.mem a = s.mem a) →
      ((Memory.spec 0).clientResult s'
        (permEvalActDestProg ((mkPermRt c U V w n_max base, mode), x))).1 =
          (if act₀ x then 1 else 0) ∧
      (act₀ x = true →
        ((Memory.spec 0).clientResult s'
          (permEvalActDestProg ((mkPermRt c U V w n_max base, mode), x))).2 = dest x ∧
        dest x < n_max)) :
    let prog := permuteByTargetProg (mkPermRt c U V w n_max base, mode)
    let s' := (Memory.spec 0).clientState s prog
    let pv := permuteByTarget n_max dest act₀ qArr vArr
    (∀ i < n_max,
      readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w s'.mem i = pv.1 i ∧
      readPacked (base + offValWhp c U w n_max) (valBits V) w s'.mem i = pv.2 i) ∧
    (∀ a, (a < base + offQuotWhp c w n_max ∨ base + offLocState c U V w n_max ≤ a) →
      s'.mem a = s.mem a) ∧
    s'.frontier = s.frontier ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  set prt := mkPermRt c U V w n_max base
  obtain ⟨hia_a, hia_q, hia_v, hia_o, hia_f, hia_vp⟩ := permInitActLoop_spec (mode := mode) henv
    hq hv (fun x hx s' hout => (heval x hx s' hout).1)
  set s1 := (Memory.spec 0).clientState s (permInitActLoopProg (((prt, mode), 0), n_max))
  let actInit : ℕ → Bool := fun i => decide (i < n_max) && act₀ i
  have htm1 : PermTripleMem base c U V w n_max actInit qArr vArr s.mem s1.mem := by
    refine ⟨fun i hi => ?_, fun i hi => ⟨hia_q i hi, (hq i hi).2⟩,
      fun i hi => ⟨hia_v i hi, (hv i hi).2⟩, hia_o⟩
    dsimp only [actInit]
    simp only [hi, decide_true, Bool.true_and]
    exact hia_a i hi
  have hinv1 : ∀ i, actInit i = true → i < n_max ∧ act₀ i = true := by
    intro i hi
    dsimp only [actInit] at hi
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using hi
  obtain ⟨hol_tm, _, hol_f, hol_vp⟩ := permOuterLoop_spec (mode := mode) (qArr := qArr)
    (vArr := vArr) henv (fun x hx s' hout ha0 => (heval x hx s' hout).2 ha0) s1 htm1 hinv1
  set s2 := (Memory.spec 0).clientState s1 (permOuterLoopProg (((prt, mode), 0), n_max))
  obtain ⟨_, hrun⟩ : ∃ C, CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
      (permuteByTargetProg (prt, mode)) s2 () C := by
    unfold permuteByTargetProg
    have hN : prNMax prt = n_max := rfl
    simp only [pure_bind, hN]
    exact ⟨_, (CostBoundedStep.mk rfl rfl le_rfl hia_vp).bind <|
      (CostBoundedStep.mk rfl rfl le_rfl hol_vp).bind (.pure _ _)⟩
  dsimp only
  rw [hrun.clientState_eq]
  exact ⟨fun i hi => ⟨(hol_tm.2.1 i hi).1, (hol_tm.2.2.1 i hi).1⟩, hol_tm.2.2.2,
    hol_f.trans hia_f, hrun.validProg⟩

end PermuteSpec

/-! ## Section 3: `fastToCsrGenProg` (`FastMemRep → CsrMemRep`) -/

/-- Step computing `fbStart[b + 1] := acc + bktCount[b]` (`d = (prt, (b, acc))`). -/
@[irreducible] private def fbPrefixStepProg (d : PermRt × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let prt := d.1
  let b ← pure d.2.1
  let acc ← pure d.2.2
  let base ← pure (prBase prt)
  let w ← pure (prW prt)
  let nMax ← pure (prNMax prt)
  let gBits ← pure (prGBits prt)
  let offBm ← pure (prOffBktMeta prt)
  let offFb ← pure (prOffFbStart prt)
  let one_v ← pure 1
  let idxCnt ← pure (16 * b)
  let cnt ← readPackedGenProg (((base, offBm), (gBits, w)), idxCnt)
  let acc1 ←
    if acc < nMax then
      let rem ← pure (nMax - acc)
      if rem < cnt then pure nMax else pure (acc + cnt)
    else pure nMax
  let b1 ← pure (b + one_v)
  writePackedGenProg ((((base, offFb), (gBits, w)), b1), acc1)
  pure (b1, acc1)

private theorem memoryCost_fbPrefixStep_pos (d : PermRt × (ℕ × ℕ)) (s : Memory.State) :
    0 < memoryCost (fbPrefixStepProg d) s := by
  unfold fbPrefixStepProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
  change 0 < 2 + _
  omega

/-- Precondition for `fbPrefixStepProg`. -/
private def FbPrefixStepPre (w : ℕ) (d : PermRt × (ℕ × ℕ)) (_s : Memory.State) : Prop :=
  PermRtEnvGen w d.1 ∧ d.2.1 < prM d.1

private theorem realizes_fbPrefixStep :
    Realizes .exact fbPrefixStepProg
      (WordEncoding.encode (α := PermRt × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      FbPrefixStepPre
      (fun _ _ => 0) := by
  unfold fbPrefixStepProg
  have hcs : ∀ y s', (Memory.spec 0).clientState s' (readPackedGenProg y) = s' := fun _ _ => rfl
  realize [realizes_readPackedGen, realizes_writePackedGen]
  all_goals (
    rcases d with ⟨prt, b, acc⟩
    clear hwords hmem
    dsimp only [FbPrefixStepPre] at h
    obtain ⟨⟨c, U, V, w₀, n_max, henv, heq_prt⟩, hb_lt⟩ := h
    have hw_eq := henv.2.2.1
    subst hw_eq
    generalize prBase prt = base at henv heq_prt
    subst heq_prt
    obtain ⟨hM_lt, hM1_le, h16M, _, _, _, _, _, _⟩ := perm_bounds henv
    dsimp only [mkPermRt, prBase, prW, prNMax, prM, prGBits, prOffBktMeta, prOffFbStart] at *
    simp only [hcs] at *
    first
    | exact henv.fits_const (by decide)
    | omega
    | exact henv.fits_of_le_n_max (by omega)
    | (apply to_true_exists (w := w); refine henv.bktMeta_safe ?_; omega)
    | (apply to_true_exists (w := w); refine henv.fbStart_safe ?_; omega)
  )

/-- `iterate` wrapper computing `offFbStart[1 .. M]`. -/
@[irreducible] private def fbPrefixLoopProg (p : (PermRt × (ℕ × ℕ)) × ℕ) : Memory.Prog (ℕ × ℕ) :=
  iterate fbPrefixStepProg p.1.1 p.2 p.1.2

private theorem realizes_fbPrefixLoop :
    Realizes .exact fbPrefixLoopProg
      (WordEncoding.encode (α := (PermRt × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w p s => iterationSafe fbPrefixStepProg FbPrefixStepPre w p.1.1 p.2 p.1.2 s)
      (fun _ _ => 0) := by
  unfold fbPrefixLoopProg
  exact Realizes.iterate₀
    (WordEncoding.encode (α := PermRt))
    (WordEncoding.encode (α := ℕ × ℕ))
    realizes_fbPrefixStep
    memoryCost_fbPrefixStep_pos

private theorem fbPrefixLoop_safe {c U V w n_max base : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) :
    let prt := mkPermRt c U V w n_max base
    ∀ rem b₀ acc (s : Memory.State),
      b₀ + rem ≤ numBucketsWhp n_max →
      iterationSafe fbPrefixStepProg FbPrefixStepPre w prt rem (b₀, acc) s := by
  intro prt rem b₀ acc s hle
  refine iterationSafe_of_stepInv _ _ _ _ (fun j p _ => p.1 + j ≤ numBucketsWhp n_max)
    (fun j p t (h : p.1 + (j + 1) ≤ _) => ⟨⟨⟨c, U, V, w, n_max, henv, rfl⟩,
      show p.1 < numBucketsWhp n_max by omega⟩, ?_⟩) hle
  show _ + j ≤ _
  obtain ⟨b, acc⟩ := p
  unfold fbPrefixStepProg
  simp only [pure_bind, clientResult_bind]
  split_ifs <;> simp only [clientResult_bind, StateTransitionSpec.clientResult_pure] <;> omega

/-- Convert `FastMemRep` in place to `CsrMemRep` (`d = (cp, base)`). -/
@[irreducible] def fastToCsrGenProg (d : WhpCoreParams × ℕ) : Memory.Prog Unit := do
  let prt ← mkPermRtGenProg d
  let zero_v ← pure 0
  let one_v ← pure 1
  let two_v ← pure 2
  writePackedGenProg ((((prBase prt, prOffFbStart prt), (prGBits prt, prW prt)), zero_v), zero_v)
  let _ ← fbPrefixLoopProg ((prt, (zero_v, zero_v)), prM prt)
  permuteByTargetProg (prt, one_v)
  Memory.write (prBase prt) two_v

theorem realizes_fastToCsrGen :
    Realizes .exact fastToCsrGenProg
      (WordEncoding.encode (α := WhpCoreParams × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => WhpLargeEnvGen w d.1 d.2)
      (fun _ _ => 0) := by
  unfold fastToCsrGenProg
  realize [realizes_mkPermRtGen, realizes_writePackedGen, realizes_fbPrefixLoop,
      realizes_permuteByTarget]
  all_goals (
    rcases d with ⟨cp, base⟩
    clear hwords hmem
    obtain ⟨c, U, V, w₀, n_max, henv, rfl⟩ := h
    have hw_eq := henv.2.2.1
    subst hw_eq
    have hth := henv.2.2.2.1
    obtain ⟨hmk_st, hmk_res, _, _⟩ := mkPermRtGenProg_spec (c := c) (U := U) (V := V)
      (w := w) (n_max := n_max) (base := base) hth s
    simp only [hmk_st, hmk_res] at *
    try dsimp only [mkPermRt, prBase, prW, prM, prGBits, prOffFbStart] at *
    first
    | exact henv.fits_const (by decide)
    | (have := henv.fits_hdr_addr (off := 0) (by decide); simpa using this)
    | exact henv.fbStart_safe (idx := 0) (by positivity)
    | exact fbPrefixLoop_safe henv (numBucketsWhp n_max) 0 0 _ (by omega)
    | exact ⟨c, U, V, w, n_max, henv, rfl⟩
  )

private theorem fbPrefixLoop_spec {c U V w n_max base : ℕ} {bktCount : ℕ → ℕ} {s₀ : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hbm : ∀ b < numBucketsWhp n_max,
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s₀.mem (16 * b) =
        bktCount b)
    (hsum_le : ∀ b ≤ numBucketsWhp n_max, buildFbStart (numBucketsWhp n_max) bktCount b ≤ n_max) :
    let M := numBucketsWhp n_max
    let fb := buildFbStart M bktCount
    let prt := mkPermRt c U V w n_max base
    ∀ s : Memory.State,
      readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w s.mem 0 = fb 0 →
      (∀ a, (a < base + offFbStart c U V w n_max ∨ base + offBackPtr c U V w n_max ≤ a) →
        s.mem a = s₀.mem a) →
      let prog := fbPrefixLoopProg ((prt, (0, fb 0)), M)
      let s' := (Memory.spec 0).clientState s prog
      (∀ x ≤ M,
        readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w s'.mem x = fb x) ∧
      (∀ a, (a < base + offFbStart c U V w n_max ∨ base + offBackPtr c U V w n_max ≤ a) →
        s'.mem a = s₀.mem a) ∧
      s'.frontier = s.frontier ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  intro M fb prt s hfb hout
  have hw := henv.2.1
  obtain ⟨_, _, h16M, _, _, _, _, _, hg_w⟩ := perm_bounds henv
  have hbm_b := seg_add_le (base := base) (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.1
  have hfb_b := seg_add_le (base := base) (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.1
  have hbm_end : offBktMeta c U V w n_max +
      packedWords (16 * M) (globalPtrBits n_max) w = offFbStart c U V w n_max := rfl
  have hfb_end : offFbStart c U V w n_max +
      packedWords (M + 1) (globalPtrBits n_max) w = offBackPtr c U V w n_max := rfl
  unfold fbPrefixLoopProg
  obtain ⟨-, hvp, -, hfb', hout', hfr⟩ := validProg_iterate_of_inv (w := w)
    (F := base + largeSpaceWhp c U V w n_max) (body := fbPrefixStepProg) (d := prt) (n := M)
    (safe := fun _ _ _ => True)
    (fun k p t => p = (k, fb k) ∧
      (∀ x ≤ k, readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w t.mem x =
        fb x) ∧
      (∀ a, (a < base + offFbStart c U V w n_max ∨ base + offBackPtr c U V w n_max ≤ a) →
        t.mem a = s₀.mem a) ∧
      t.frontier = s.frontier)
    (fun b₀ hb_lt _ t ⟨hp, hfb, hout, hfr⟩ => by
      subst hp
      have hfb_next_eq : fb (b₀ + 1) = fb b₀ + bktCount b₀ := by
        dsimp only [fb, buildFbStart]
        simp [hb_lt]
      have hfb1_le : fb (b₀ + 1) ≤ n_max := hsum_le (b₀ + 1) hb_lt
      have hle : fb b₀ + bktCount b₀ ≤ n_max := hfb_next_eq ▸ hfb1_le
      have hcnt_s : readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w t.mem
          (16 * b₀) = bktCount b₀ := by
        rw [readPacked_congr hw (hidx := show 16 * b₀ < 16 * M by omega)
          (fun a ⟨ha1, ha2⟩ => hout a (Or.inl (by omega)))]
        exact hbm b₀ hb_lt
      have hstep : CostBoundedStep w (base + largeSpaceWhp c U V w n_max) t
          (fbPrefixStepProg (prt, (b₀, fb b₀)))
          { mem := writePacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w t.mem
              (b₀ + 1) (fb (b₀ + 1))
            frontier := t.frontier } (b₀ + 1, fb (b₀ + 1)) (2 + (4 + 0)) := by
        unfold fbPrefixStepProg
        dsimp only [prt, mkPermRt, prBase, prW, prNMax, prGBits, prOffBktMeta, prOffFbStart]
        simp only [pure_bind]
        have hwr := (CostBoundedStep.writePackedGen (s := t) (v := fb (b₀ + 1)) hw hg_w
          (show b₀ + 1 < numBucketsWhp n_max + 1 by omega) hfb_b).bind
          (g := fun _ => pure (b₀ + 1, fb (b₀ + 1))) (.pure _ _)
        refine (CostBoundedStep.readPackedGen hw (by omega) hbm_b hcnt_s).bind ?_
        split_ifs
        · omega
        · rwa [← hfb_next_eq]
        · have hn : fb (b₀ + 1) = n_max := by omega
          rw [hn] at hwr ⊢
          exact hwr
      rw [hstep.clientState_eq, hstep.clientResult_eq]
      dsimp only
      refine ⟨trivial, hstep.validProg, rfl, fun x hx => ?_, fun a ha => ?_, hfr⟩
      · rcases eq_or_ne x (b₀ + 1) with rfl | hne
        · exact readPacked_writePacked_self _ _ _ _ _ (lt_two_pow_globalPtrBits_of_le_n_max hfb1_le)
        · exact (readPacked_writePacked_of_ne hw t.mem hne _).trans (hfb x (by omega))
      · exact (writePacked_outside hw _ (by omega : b₀ + 1 < M + 1) _ (by omega)).trans
          (hout a ha))
    ⟨rfl, fun x hx => by rwa [Nat.le_zero.1 hx], hout, rfl⟩
  exact ⟨hfb', hout', hfr, hvp⟩

/-- In mode `1` (`fastToCsr`), `permEvalActDestProg` returns `(1, fastToCsrDest n_max fs x)` on the
live slots `fastToCsrAct n_max fs x` and `(0, 0)` elsewhere, from any memory holding the
`bktCount`, `backPtr` and `poolOwner` arrays of `fs` and the prefix sums `buildFbStart` of the
counts. -/
private theorem clientResult_permEvalActDestProg_one {c U V w n_max base x : ℕ} {fs : FastState}
    {s : Memory.State}
    (hbm : ∀ b < numBucketsWhp n_max, readPacked (base + offBktMeta c U V w n_max)
      (globalPtrBits n_max) w s.mem (16 * b) = fs.bktCount b)
    (hfb : ∀ b < numBucketsWhp n_max, readPacked (base + offFbStart c U V w n_max)
      (globalPtrBits n_max) w s.mem b = buildFbStart (numBucketsWhp n_max) fs.bktCount b)
    (hbp : ∀ b < numBucketsWhp n_max, ∀ k < capBackWhp n_max,
      readPacked (base + offBackPtr c U V w n_max) (globalPtrBits n_max) w s.mem
        (b * capBackWhp n_max + k) = fs.backPtr b k)
    (hpo : ∀ j < poolSizeWhp n_max, readPacked (base + offPoolOwner c U V w n_max)
      (globalPtrBits n_max) w s.mem j = fs.poolOwner j)
    (hcnt : ∀ b < numBucketsWhp n_max,
      buildFbStart (numBucketsWhp n_max) fs.bktCount b + fs.bktCount b ≤ n_max) :
    (Memory.spec 0).clientResult s (permEvalActDestProg ((mkPermRt c U V w n_max base, 1), x)) =
      if fastToCsrAct n_max fs x then (1, fastToCsrDest n_max fs x) else (0, 0) := by
  unfold permEvalActDestProg
  dsimp only [mkPermRt, prBase, prW, prNMax, prM, prCF, prCB, prFrontTotal, prPoolSize, prGBits,
    prOffBktMeta, prOffFbStart, prOffBackPtr, prOffPoolOwner]
  simp only [pure_bind, ↓reduceIte]
  unfold fastToCsrAct fastToCsrDest
  by_cases hft : x < numBucketsWhp n_max * capFrontWhp n_max
  · simp only [hft, ↓reduceIte]
    by_cases hcf : 0 < capFrontWhp n_max
    · simp only [hcf, ↓reduceIte]
      by_cases hb : x / capFrontWhp n_max < numBucketsWhp n_max
      · simp only [hb, ↓reduceIte]
        rw [clientResult_bind, clientState_readPackedGen, clientResult_readPackedGen, hbm _ hb]
        by_cases hloc : x % capFrontWhp n_max < fs.bktCount (x / capFrontWhp n_max)
        · simp only [hloc, ↓reduceIte]
          rw [clientResult_bind, clientState_readPackedGen, clientResult_readPackedGen, hfb _ hb]
          have := hcnt _ hb
          rw [ite_eq_left (by omega), ite_eq_left (by omega)]
          rfl
        · simp [clientResult_pure_whp, hloc]
      · simp [clientResult_pure_whp, hb]
    · simp [clientResult_pure_whp, hcf]
  · simp only [hft, ↓reduceIte]
    set pIdx := x - numBucketsWhp n_max * capFrontWhp n_max
    by_cases hps : pIdx < poolSizeWhp n_max
    · simp only [hps, ↓reduceIte]
      by_cases hcb : 0 < capBackWhp n_max
      · simp only [hcb, ↓reduceIte]
        rw [clientResult_bind, clientState_readPackedGen, clientResult_readPackedGen, hpo _ hps]
        set b := fs.poolOwner pIdx / capBackWhp n_max
        set k := fs.poolOwner pIdx % capBackWhp n_max
        by_cases hb : b < numBucketsWhp n_max
        · simp only [hb, ↓reduceIte]
          rw [clientResult_bind, clientState_readPackedGen, clientResult_readPackedGen, hbm _ hb]
          have := hcnt _ hb
          rw [ite_eq_right (by omega : ¬n_max < fs.bktCount b)]
          by_cases hcf : capFrontWhp n_max < fs.bktCount b
          · simp only [hcf, ↓reduceIte]
            by_cases hk : k < fs.bktCount b - capFrontWhp n_max
            · simp only [hk, ↓reduceIte]
              rw [clientResult_bind, clientState_readPackedGen, clientResult_readPackedGen,
                hbp _ hb k (Nat.mod_lt _ hcb)]
              by_cases heq : fs.backPtr b k = pIdx
              · have hlt : capFrontWhp n_max + k < fs.bktCount b := by omega
                simp only [heq, hlt, ↓reduceIte, and_self, decide_true]
                rw [clientResult_bind, clientState_readPackedGen, clientResult_readPackedGen,
                  hfb _ hb, ite_eq_left (by omega), ite_eq_left (by omega)]
                simp only [clientResult_pure_whp, Nat.add_assoc]
              · simp [clientResult_pure_whp, heq]
            · have hk' : ¬(capFrontWhp n_max + k < fs.bktCount b) := by omega
              simp [clientResult_pure_whp, hk, hk']
          · have hk' : ¬(capFrontWhp n_max + k < fs.bktCount b) := by omega
            simp [clientResult_pure_whp, hcf, hk']
        · simp [clientResult_pure_whp, hb]
      · simp [clientResult_pure_whp, hcb]
    · simp [clientResult_pure_whp, hps]

/-- Exact specification of `fastToCsrGenProg`: converts any valid `FastMemRep` into `CsrMemRep` for
`fastToCsr n_max fs` while preserving `SeedWhpMemRep` and leaving memory outside
`[base, base + largeSpaceWhp c U V w n_max)` untouched. -/
theorem fastToCsrGenProg_spec {c U V w n_max base : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {dict : Dictionary.State U} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem)
    (hv : ValidFastState c U V n_max θ fs dict) :
    let prog := fastToCsrGenProg (mkWhpCoreParams c U V w n_max, base)
    let s' := (Memory.spec 0).clientState s prog
    SeedWhpMemRep base c U w n_max θ s'.mem ∧
    CsrMemRep base c U V w n_max (fastToCsr n_max fs) s'.mem ∧
    s'.frontier = s.frontier ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    (∀ a, (a < base ∨ base + largeSpaceWhp c U V w n_max ≤ a) → s'.mem a = s.mem a) := by
  have hw := henv.2.1
  obtain ⟨_, _, _, _, _, _, _, _, hg_w⟩ := perm_bounds henv
  obtain ⟨hmk_st, hmk_res, _, hmk_vp⟩ := mkPermRtGenProg_spec (c := c) (U := U) (V := V)
    (w := w) (n_max := n_max) (base := base) henv.2.2.2.1 s
  have hseg := WhpLargeEnv.seg_end_le c U V w n_max
  obtain ⟨-, hfb_adj, -, hfb_mono⟩ := buildFbStart_spec (numBucketsWhp n_max) fs.bktCount
  set M := numBucketsWhp n_max
  set fb := buildFbStart M fs.bktCount
  set prt := mkPermRt c U V w n_max base
  have hfb_le_n : ∀ x ≤ M, fb x ≤ n_max := fun x hx =>
    (hfb_mono x M hx le_rfl).trans hv.fastToCsr_spec.1.2.2.1
  have hfb_b := seg_add_le (base := base) hseg.2.2.2.2.2.1
  have hfb_end : offFbStart c U V w n_max +
      packedWords (M + 1) (globalPtrBits n_max) w = offBackPtr c U V w n_max := rfl
  have hbm_end : offBktMeta c U V w n_max +
      packedWords (16 * M) (globalPtrBits n_max) w = offFbStart c U V w n_max := rfl
  have hls_end : offLocState c U V w n_max +
      packedWords (M * totalLocalCoordsWhp n_max) 2 w = offBktMeta c U V w n_max := rfl
  have hpo_ge : offBackPtr c U V w n_max ≤ offPoolOwner c U V w n_max := by
    unfold offPoolOwner offPoolFreeStack offBackAux; omega
  have hdisj := perm_seg_disjoint c U V w n_max
  have ⟨hrep_qv, hrep_bm, hrep_bp, hrep_pool⟩ :=
    let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hqv, _, hbm, hbp, hpool, _⟩ := hrep
    (⟨hqv, hbm, hbp, hpool⟩ : _ ∧ _ ∧ _ ∧ _)
  -- Stage 1: `fbStart[0] := 0`, then the prefix-sum loop fills `fbStart[1 .. M]`.
  set s0 : Memory.State :=
    { mem := writePacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w s.mem 0 0
      frontier := s.frontier }
  have hbm_rep : ∀ b < M,
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem (16 * b) =
        fs.bktCount b := fun b hb => by
    simpa only [Nat.add_zero] using (hrep_bm b hb).1
  obtain ⟨hfb_all, hout_fb, hf_fb, hvp_fb⟩ := fbPrefixLoop_spec henv hbm_rep hfb_le_n s0
    (readPacked_writePacked_self _ _ _ _ _ (Nat.two_pow_pos _))
    (fun a ha => writePacked_outside hw _ (show 0 < M + 1 by omega) _ (by omega))
  set s_fb := (Memory.spec 0).clientState s0 (fbPrefixLoopProg ((prt, (0, fb 0)), M))
  -- Stage 2: permute the slots of the untouched `(q, v)` arrays to their CSR positions.
  have hq_sfb : ∀ i < n_max,
      readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w s_fb.mem i = fs.quotArr i ∧
      fs.quotArr i < 2 ^ quotBitsWhp U n_max := fun i hi =>
    ⟨(readPacked_congr hw (fun a ⟨_, _⟩ => hout_fb a (Or.inl (by omega))) hi).trans
      (hrep_qv i hi).1, (hv.qv_global i).1⟩
  have hv_sfb : ∀ i < n_max,
      readPacked (base + offValWhp c U w n_max) (valBits V) w s_fb.mem i = fs.valArr i ∧
      fs.valArr i < 2 ^ valBits V := fun i hi =>
    ⟨(readPacked_congr hw (fun a ⟨_, _⟩ => hout_fb a (Or.inl (by omega))) hi).trans
      (hrep_qv i hi).2,
      (hv.qv_global i).2.trans_le (max_le (Nat.le_pow_clog Nat.one_lt_two V) Nat.one_le_two_pow)⟩
  let act₀ := fastToCsrAct n_max fs
  let dest := fastToCsrDest n_max fs
  have heval : ∀ x < n_max, ∀ s' : Memory.State,
      (∀ a, (a < base + offQuotWhp c w n_max ∨ base + offLocState c U V w n_max ≤ a) →
        s'.mem a = s_fb.mem a) →
      ((Memory.spec 0).clientResult s' (permEvalActDestProg ((prt, 1), x))).1 =
          (if act₀ x then 1 else 0) ∧
      (act₀ x = true →
        ((Memory.spec 0).clientResult s' (permEvalActDestProg ((prt, 1), x))).2 = dest x ∧
        dest x < n_max) := by
    intro x hx s' hout'
    have hs' : ∀ a, base + offLocState c U V w n_max ≤ a →
        (a < base + offFbStart c U V w n_max ∨ base + offBackPtr c U V w n_max ≤ a) →
        s'.mem a = s.mem a := fun a h1 h2 => (hout' a (Or.inr h1)).trans (hout_fb a h2)
    have hbm : ∀ b < M, readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w
        s'.mem (16 * b) = fs.bktCount b := fun b hb =>
      (readPacked_congr hw (fun a ⟨_, _⟩ => hs' a (by omega) (Or.inl (by omega)))
        (show 16 * b < 16 * M by omega)).trans (hbm_rep b hb)
    have hfb : ∀ b < M, readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w
        s'.mem b = fb b := fun b hb =>
      (readPacked_congr hw (fun a ⟨_, _⟩ => hout' a (Or.inr (by omega)))
        (show b < M + 1 by omega)).trans (hfb_all b hb.le)
    have hbp : ∀ b < M, ∀ k < capBackWhp n_max,
        readPacked (base + offBackPtr c U V w n_max) (globalPtrBits n_max) w s'.mem
          (b * capBackWhp n_max + k) = fs.backPtr b k := fun b hb k hk =>
      (readPacked_congr hw (fun a ⟨h1, _⟩ => hs' a (by omega) (Or.inr h1))
        (mul_add_lt_mul_bound hb hk)).trans (hrep_bp b hb k hk)
    have hpo : ∀ j < poolSizeWhp n_max, readPacked (base + offPoolOwner c U V w n_max)
        (globalPtrBits n_max) w s'.mem j = fs.poolOwner j := fun j hj =>
      (readPacked_congr hw (fun a ⟨_, _⟩ => hs' a (by omega) (Or.inr (by omega))) hj).trans
        (hrep_pool j hj).2
    have hcnt : ∀ b < M, fb b + fs.bktCount b ≤ n_max := fun b hb =>
      hfb_adj b hb ▸ hfb_le_n (b + 1) hb
    have hres := clientResult_permEvalActDestProg_one (x := x) hbm hfb hbp hpo hcnt
    obtain ⟨r_pe, _, hpe, hlt⟩ := permEvalActDestProg_step (mode := 1) (x := x) henv (s := s')
    rw [hpe.clientResult_eq] at hres ⊢
    rw [hres] at hlt ⊢
    dsimp only [act₀, dest]
    by_cases ha : fastToCsrAct n_max fs x = true
    · rw [ite_eq_left ha] at hlt ⊢; rw [ite_eq_left ha]; exact ⟨rfl, fun _ => ⟨rfl, hlt⟩⟩
    · rw [ite_eq_right ha, ite_eq_right ha]; exact ⟨rfl, fun h => absurd h ha⟩
  obtain ⟨hp_qv, hp_out, hp_f, hp_vp⟩ :=
    permuteByTargetProg_spec (mode := 1) henv hq_sfb hv_sfb heval
  set s_p := (Memory.spec 0).clientState s_fb (permuteByTargetProg (prt, 1))
  -- Stage 3: the header word `mem[base] := 2` marks the CSR mode.
  have hbase_lt : base < base + largeSpaceWhp c U V w n_max := by
    have : 32 ≤ largeSpaceWhp c U V w n_max := by
      dsimp only [largeSpaceWhp]; omega
    omega
  obtain ⟨_, hrun⟩ : ∃ C, CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
      (fastToCsrGenProg (mkWhpCoreParams c U V w n_max, base))
      { mem := Function.update s_p.mem base 2, frontier := s_p.frontier } () C := by
    unfold fastToCsrGenProg
    simp only [pure_bind]
    exact ⟨_, (CostBoundedStep.mk hmk_st hmk_res le_rfl hmk_vp).bind <|
      (CostBoundedStep.writePackedGen hw hg_w (show 0 < M + 1 by omega) hfb_b).bind <|
      (CostBoundedStep.mk rfl rfl le_rfl hvp_fb).bind <|
      (CostBoundedStep.mk rfl rfl le_rfl hp_vp).bind <|
      .memWrite hbase_lt (henv.fits_const (by decide))⟩
  have h32_q : 32 ≤ offQuotWhp c w n_max := by
    change offHashBkt ≤ _; unfold offQuotWhp offHashFp; omega
  -- Every word but the header, outside the permuted `(q, v)` arrays and the written `fbStart`
  -- array, is unchanged.
  have hframe : ∀ a, a ≠ base → (a < base + offQuotWhp c w n_max ∨
      base + offBackPtr c U V w n_max ≤ a ∧ base + offLocState c U V w n_max ≤ a) →
      Function.update s_p.mem base 2 a = s.mem a := fun a ha hout => by
    rw [Function.update_of_ne ha]
    rcases hout with h | ⟨h1, h2⟩
    · exact (hp_out a (Or.inl h)).trans (hout_fb a (Or.inl (by omega)))
    · exact (hp_out a (Or.inr h2)).trans (hout_fb a (Or.inr h1))
  dsimp only
  rw [hrun.clientState_eq]
  refine ⟨?_, ⟨?_, fun b hb => ?_, fun i hi => ?_⟩, hp_f.trans hf_fb, hrun.validProg, ?_⟩
  · refine SeedWhpMemRep.congr_hash hw (fun a ha1 ha2 => (hframe a ?_ (Or.inl ha2)).symm) hseed
    dsimp only [offHashBkt] at ha1; omega
  · dsimp only [hdrMode]; rw [Nat.add_zero, Function.update_self]
  · rw [readPacked_update_outside hw (Nat.lt_succ_of_le hb) (Or.inl (by omega)),
      readPacked_congr hw (fun a ⟨_, _⟩ => hp_out a (Or.inr (by omega))) (Nat.lt_succ_of_le hb)]
    exact hfb_all b hb
  · rw [readPacked_update_outside hw hi (Or.inl (by omega)),
      readPacked_update_outside hw hi (Or.inl (by omega))]
    exact hp_qv i hi
  · have := hseg.2.2.2.1
    have := hseg.2.2.2.2.2.2.1
    exact fun a ha => hframe a (by omega) (by omega)

/-- Exact evaluation of `permEvalActDestProg` in mode `mode ≠ 1` (`csrToFast`). -/
theorem clientResult_permEvalActDestProg_of_ne_one {c U V w n_max base mode x : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) (hm : mode ≠ 1) (s : Memory.State) :
    let M := numBucketsWhp n_max
    let cf := capFrontWhp n_max
    let cb := capBackWhp n_max
    let gBits := globalPtrBits n_max
    let fbRd := fun k => readPacked (base + offFbStart c U V w n_max) gBits w s.mem k
    let b := csrBucketOfIdx fbRd x M
    let bpVal := readPacked (base + offBackPtr c U V w n_max) gBits w s.mem
      (b * cb + (x - fbRd b - cf))
    (Memory.spec 0).clientResult s (permEvalActDestProg ((mkPermRt c U V w n_max base, mode), x)) =
      if x < fbRd M then
        if b < M then
          if x < fbRd b then (0, 0)
          else if x - fbRd b < cf then (1, b * cf + (x - fbRd b))
          else if x - fbRd b - cf < cb then
            if bpVal < poolSizeWhp n_max then (1, M * cf + bpVal) else (0, 0)
          else (0, 0)
        else (0, 0)
      else (0, 0) := by
  obtain ⟨_, hsb_st, hsb_res, _⟩ :=
    scanBucketLoop_invariant (target := x) henv (Or.inl ⟨rfl, rfl⟩) (s := s)
  simp only [Nat.one_mul] at hsb_res
  dsimp only
  unfold permEvalActDestProg
  dsimp only [mkPermRt, prBase, prW, prNMax, prM, prCF, prCB, prFrontTotal, prPoolSize, prGBits,
    prOffBktMeta, prOffFbStart, prOffBackPtr, prOffPoolOwner]
  simp only [pure_bind, hm, ↓reduceIte]
  rw [clientResult_bind, clientState_readPackedGen, clientResult_readPackedGen]
  by_cases hxN : x < readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w s.mem
      (numBucketsWhp n_max)
  · simp only [hxN, ↓reduceIte]
    rw [clientResult_bind, hsb_st, hsb_res]
    dsimp only
    by_cases hb : csrBucketOfIdx (fun k => readPacked (base + offFbStart c U V w n_max)
        (globalPtrBits n_max) w s.mem k) x (numBucketsWhp n_max) < numBucketsWhp n_max
    · simp only [hb, ↓reduceIte]
      rw [clientResult_bind, clientState_readPackedGen, clientResult_readPackedGen]
      let fb_b := readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w s.mem
        (csrBucketOfIdx (fun k => readPacked (base + offFbStart c U V w n_max)
          (globalPtrBits n_max) w s.mem k) x (numBucketsWhp n_max))
      by_cases h1 : x < fb_b
      · rw [ite_eq_left h1, ite_eq_left h1]; rfl
      · rw [ite_eq_right h1, ite_eq_right h1]
        by_cases h2 : x - fb_b < capFrontWhp n_max
        · rw [ite_eq_left h2, ite_eq_left h2]; rfl
        · rw [ite_eq_right h2, ite_eq_right h2]
          by_cases h3 : x - fb_b - capFrontWhp n_max < capBackWhp n_max
          · rw [ite_eq_left h3, ite_eq_left h3]
            rw [clientResult_bind, clientState_readPackedGen, clientResult_readPackedGen]
            split_ifs <;> rfl
          · rw [ite_eq_right h3, ite_eq_right h3]; rfl
    · simp only [hb, ↓reduceIte]; rfl
  · simp only [hxN, ↓reduceIte]; rfl

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
