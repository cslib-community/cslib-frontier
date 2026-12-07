/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.KickTree.Metadata
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.PackedSlice
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Ring

/-!
# Generic Precomputed Four-Russians Word-RAM Lookup Tables (`FourRussiansProg`)

This module implements precomputed Four-Russians bit-block lookup tables (`popcount`, `select1`,
and nibble-packed `findKick`) in contiguous `BitPackedArray`s over `Memory.Prog`, refining
`Cslib.DataStructure.Dictionary.KickTree.FourRussians` with zero `KickTree`-specific key/hash
dependencies.

## Main definitions

* `FRTablesParams`, `frTablesParamsWords`, `FRTablesParams.Valid`: 8-word table layout descriptor
  and disjointness/fit validity predicate.
* `FRTablesRep`: pure representation invariant matching `FourRussians.popcount`,
  `FourRussians.select1`, and `findKickPure`.
* `nibbleSize`, `nibbleSizeGenProg`: nibble length `v ↦ 0` or `Nat.log 2 v / 4 + 1`.
* `initFRTablesGenProg`, `lookupPopcountProg`, `lookupSelect1Prog`, `lookupFirstZeroSliceProg`,
  `lookupFindKickProg`: table initialization and `O(1)` lookup programs.

## Main results

* `realizesBounded_*` and `framedTriple_*` for all `FourRussiansProg` programs (`¬ReadsWidth`).
* Exact pure specifications `nibbleSizeGenProg_spec`, `lookupPopcountProg_spec`,
  `lookupSelect1Prog_spec`, `lookupFirstZeroSliceProg_spec`, `lookupFindKickProg_spec`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.FourRussians

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Finset

/-! ## Section 1: Pure Four-Russians Entries, `findKickPure`, and `nibbleSize` -/

/-- Pure entry of `popcountTab`: number of `1`-bits in `x % 2 ^ b`. -/
@[expose] def popcountEntry (b x : ℕ) : ℕ :=
  FourRussians.popcount b ⟨x % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩

/-- Pure entry of `select1Tab`: `0`-indexed position of the `k`-th `1`-bit in `x % 2 ^ b`
(`b` if fewer than `k + 1` set bits exist). -/
@[expose] def select1Entry (b x k : ℕ) : ℕ :=
  match FourRussians.select1 b ⟨x % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩ k with
  | some idx => idx.val
  | none => b

/-- Pure least `0`-bit index in `[0, len)` of `x` (`b` if all `len` bits are `1`). -/
@[expose] def firstZeroSliceEntry (b len x : ℕ) : ℕ :=
  match (List.range len).find? (fun j => !x.testBit j) with
  | some j => j
  | none => b

/-- Nibble length of `v`: `0` when `v = 0`, else `Nat.log 2 v / 4 + 1`. -/
@[expose] def nibbleSize (v : ℕ) : ℕ :=
  if v = 0 then 0 else Nat.log 2 v / 4 + 1

/-- Pure `O(1)` extraction of nibble-packed entry `iVal` from `dataWord` given delimiter indices
`pPrev` and `pCur`. -/
@[expose] def extractSubChunkEntry (dataWord iVal pPrev pCur : ℕ) : ℕ :=
  let startNib := pPrev - iVal
  let nibCnt := pCur - iVal - startNib
  (dataWord >>> (4 * startNib)) &&& (2 ^ (4 * nibCnt) - 1)

/-- Prefix-match predicate for entry `r` in a `b`-bit nibble-packed `word` (`bS` items,
threshold `thr`). -/
@[expose] def findKickPred (b word bS thr r : ℕ) : Bool :=
  let pLast := select1Entry b word (bS - 1)
  let dataWord := word >>> (pLast + 1)
  let pPrev := if r = 0 then 0 else select1Entry b word (r - 1) + 1
  let pCur := select1Entry b word r
  decide (r ≤ pPrev ∧ pPrev ≤ pCur ∧ pCur ≤ b ∧
    thr ≤ extractSubChunkEntry dataWord r pPrev pCur)

/-- Pure scan specification of `findKickTab`: returns least `r < bS` satisfying `findKickPred`, or
`b` when none exists. -/
@[expose] def findKickPure (b word bS thr : ℕ) : ℕ :=
  if bS = 0 then b
  else ((List.range bS).find? (findKickPred b word bS thr)).getD b

theorem popcountEntry_le (b x : ℕ) : popcountEntry b x ≤ b := by
  unfold popcountEntry FourRussians.popcount
  exact (List.length_filter_le _ _).trans (by rw [List.length_range])

theorem popcountEntry_lt_two_pow (b x : ℕ) : popcountEntry b x < 2 ^ b :=
  (popcountEntry_le b x).trans_lt Nat.lt_two_pow_self

theorem select1Entry_le (b x k : ℕ) : select1Entry b x k ≤ b := by
  unfold select1Entry
  split
  · rename_i idx _
    exact idx.isLt.le
  · exact le_rfl

theorem select1Entry_lt_two_pow (b x k : ℕ) : select1Entry b x k < 2 ^ b :=
  (select1Entry_le b x k).trans_lt Nat.lt_two_pow_self

theorem findKickPure_le {b : ℕ} (word bS thr : ℕ) (hBd : bS ≤ b) :
    findKickPure b word bS thr ≤ b := by
  unfold findKickPure
  split_ifs with h0
  · exact le_rfl
  · cases hf : (List.range bS).find? (findKickPred b word bS thr) with
    | none => simp
    | some r => exact ((List.mem_range.mp (List.mem_of_find?_eq_some hf)).le).trans hBd

theorem findKickPure_lt_two_pow {b : ℕ} (word bS thr : ℕ) (hBd : bS ≤ b) :
    findKickPure b word bS thr < 2 ^ b :=
  (findKickPure_le word bS thr hBd).trans_lt Nat.lt_two_pow_self

private def rankAt (x bit : ℕ) : ℕ :=
  ((List.range bit).filter (fun j => x.testBit j)).length

private theorem rankAt_eq_popcountEntry {b x : ℕ} (hx : x < 2 ^ b) :
    rankAt x b = popcountEntry b x := by
  unfold rankAt popcountEntry FourRussians.popcount
  dsimp only
  rw [Nat.mod_eq_of_lt hx]

private theorem rankAt_succ_of_testBit (x bit : ℕ) :
    rankAt x (bit + 1) = rankAt x bit + if x.testBit bit then 1 else 0 := by
  unfold rankAt
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : x.testBit bit
  · simp [h]
  · simp [h]

private theorem rankAt_eq_sum_testBit (x n : ℕ) :
    rankAt x n = ∑ i ∈ Finset.range n, (x.testBit i).toNat := by
  induction n with
  | zero => simp [rankAt]
  | succ k ih =>
    rw [rankAt_succ_of_testBit, ih, Finset.sum_range_succ]
    cases x.testBit k <;> simp

private theorem rankAt_lt_popcount_of_testBit {b x bit : ℕ}
    (hx : x < 2 ^ b) (hbit : bit < b) (ht : x.testBit bit = true) :
    rankAt x bit < popcountEntry b x := by
  rw [← rankAt_eq_popcountEntry hx, rankAt_eq_sum_testBit, rankAt_eq_sum_testBit]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => (x.testBit i).toNat)
    (Finset.range_mono (Nat.succ_le_of_lt hbit)) (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_range_succ, ht] at hle
  simp only [Bool.toNat_true] at hle
  omega

private theorem shiftRight_and_one_eq_one_iff (x bit : ℕ) :
    ((x >>> bit) &&& 1) = 1 ↔ x.testBit bit = true := by
  constructor
  · intro h
    have h0 : (((x >>> bit) &&& 1).testBit 0) = true := by
      rw [h]
      rfl
    simpa [Nat.testBit_and, Nat.testBit_shiftRight] using h0
  · intro h
    have hlt : ((x >>> bit) &&& 1) < 2 := Nat.and_two_pow_sub_one_lt _ 1
    have htb : (((x >>> bit) &&& 1).testBit 0) = true := by
      simp [h]
    cases hv : (x >>> bit) &&& 1 with
    | zero =>
      rw [hv] at htb
      cases htb
    | succ k => omega

private theorem select1Entry_rankAt_of_testBit {b x bit : ℕ}
    (hx : x < 2 ^ b) (hbit : bit < b) (ht : x.testBit bit = true) :
    select1Entry b x (rankAt x bit) = bit := by
  have hmod : x % 2 ^ b = x := Nat.mod_eq_of_lt hx
  let xFin : Fin (2 ^ b) := ⟨x % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩
  let bFin : Fin b := ⟨bit, hbit⟩
  have hmem : bFin ∈ BitString.positions ((BitString.equivFin b).symm xFin) := by
    rw [BitString.mem_positions, BitString.equivFin_symm_apply]
    dsimp only [xFin, bFin]
    rwa [hmod]
  obtain ⟨k, hk_lt, hget⟩ := List.mem_iff_getElem.mp hmem
  have hget? : (BitString.positions ((BitString.equivFin b).symm xFin))[k]? = some bFin :=
    List.getElem?_eq_getElem hk_lt ▸ congrArg some hget
  have hrk := FourRussians.rank1_select1 b xFin k bFin hget?
  have hrk_eq : FourRussians.rank1 b xFin ⟨bit, Nat.lt_succ_of_lt hbit⟩ = rankAt x bit := by
    dsimp only [FourRussians.rank1, rankAt, xFin]
    rw [hmod]
  have hkeq : k = rankAt x bit := hrk.symm.trans hrk_eq
  subst hkeq
  unfold select1Entry FourRussians.select1
  change (match (BitString.positions ((BitString.equivFin b).symm xFin))[rankAt x bit]? with
    | some idx => idx.val | none => b) = bit
  rw [hget?]

private theorem select1Entry_eq_of_ge_popcount {b x k : ℕ} (hk : popcountEntry b x ≤ k) :
    select1Entry b x k = b := by
  unfold select1Entry
  cases hs : FourRussians.select1 b ⟨x % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩ k with
  | none => rfl
  | some _ =>
    have his : (FourRussians.select1 b
        ⟨x % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩ k).isSome := by simp [hs]
    rw [FourRussians.select1_isSome_iff] at his
    unfold popcountEntry at hk
    omega

private theorem log_testBit_true {x : ℕ} (hx0 : 0 < x) : x.testBit (Nat.log 2 x) = true := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hlo : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 hx0.ne'
  have hhi : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two x
  have hp := Nat.two_pow_pos (Nat.log 2 x)
  rw [Nat.pow_succ] at hhi
  have hdiv1 : x / 2 ^ Nat.log 2 x = 1 :=
    le_antisymm (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega)))
      ((Nat.le_div_iff_mul_le hp).mpr (by omega))
  rw [hdiv1]
  rfl

theorem select1Entry_popcount_sub_one_eq_log {b x : ℕ} (hx0 : 0 < x) (hxb : x < 2 ^ b) :
    select1Entry b x (popcountEntry b x - 1) = Nat.log 2 x := by
  have hlog_lt : Nat.log 2 x < b := Nat.log_lt_of_lt_pow hx0.ne' hxb
  have hbt := log_testBit_true hx0
  have htop_zero : ∀ j, Nat.log 2 x < j → j < b → x.testBit j = false := fun j hj _ =>
    Nat.testBit_lt_two_pow
      ((Nat.lt_pow_succ_log_self Nat.one_lt_two x).trans_le (Nat.pow_le_pow_right two_pos hj))
  have hpop : popcountEntry b x = rankAt x (Nat.log 2 x) + 1 := by
    rw [← rankAt_eq_popcountEntry hxb, rankAt_eq_sum_testBit, rankAt_eq_sum_testBit,
      ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hlog_lt)]
    have hrest : ∑ i ∈ Finset.Ico (Nat.log 2 x + 1) b, (x.testBit i).toNat = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [Finset.mem_Ico] at hi
        rw [htop_zero i (by omega) hi.2]
        rfl
    rw [Finset.sum_range_succ, hbt, hrest, Nat.add_zero]
    rfl
  rw [hpop, Nat.add_sub_cancel]
  exact select1Entry_rankAt_of_testBit hxb hlog_lt hbt

private theorem invMask_testBit (len x j : ℕ) :
    ((x &&& (2 ^ len - 1)) ^^^ (2 ^ len - 1)).testBit j =
      (decide (j < len) && !x.testBit j) := by
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < len
  · cases x.testBit j <;> simp [hj]
  · simp [hj]

private theorem rankAt_zero_of_find?_some {len x j₀ : ℕ}
    (hf : (List.range len).find? (fun j => !x.testBit j) = some j₀) (hj₀ : j₀ < len) :
    rankAt ((x &&& (2 ^ len - 1)) ^^^ (2 ^ len - 1)) j₀ = 0 := by
  unfold rankAt
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro i hi
  have hij : i < j₀ := List.mem_range.mp hi
  have hi_mem : i ∈ List.range len := List.mem_range.mpr (hij.trans hj₀)
  obtain ⟨_, ⟨xs, _, hxs_eq, hxs_not⟩⟩ := List.find?_eq_some_iff_append.mp hf
  have hp := List.pairwise_lt_range (n := len)
  rw [hxs_eq, List.pairwise_append] at hp
  have hixs : i ∈ xs := by
    rw [hxs_eq, List.mem_append] at hi_mem
    rcases hi_mem with h1 | h2
    · exact h1
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · exact absurd hij (Nat.lt_irrefl _)
      · exact absurd (List.rel_of_pairwise_cons hp.2.1 h2') (by omega)
  have hfalse : (!x.testBit i) = false := by simpa using hxs_not i hixs
  rw [invMask_testBit, hfalse, Bool.and_false]
  exact Bool.false_ne_true

theorem firstZeroSliceEntry_eq_select1 {b len x : ℕ} (hlen : len ≤ b) :
    firstZeroSliceEntry b len x =
      select1Entry b ((x &&& (2 ^ len - 1)) ^^^ (2 ^ len - 1)) 0 := by
  set inv := (x &&& (2 ^ len - 1)) ^^^ (2 ^ len - 1)
  have hinv_lt : inv < 2 ^ b := by
    have h1 := Nat.and_two_pow_sub_one_lt x len
    have h2 : 2 ^ len - 1 < 2 ^ len := Nat.sub_lt (Nat.two_pow_pos len) one_pos
    exact (Nat.xor_lt_two_pow h1 h2).trans_le (Nat.pow_le_pow_right two_pos hlen)
  unfold firstZeroSliceEntry
  cases hf : (List.range len).find? (fun j => !x.testBit j) with
  | none =>
    have hpop0 : popcountEntry b inv = 0 := by
      rw [← rankAt_eq_popcountEntry hinv_lt]
      unfold rankAt
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro j _
      rw [invMask_testBit]
      by_cases hjlen : j < len
      · have hjn := List.find?_eq_none.mp hf j (List.mem_range.mpr hjlen)
        have hnot : (!x.testBit j) = false := Bool.eq_false_iff.mpr fun h => by
          simpa using hjn h
        simp [hjlen, hnot]
      · simp [hjlen]
    exact (select1Entry_eq_of_ge_popcount hpop0.le).symm
  | some j₀ =>
    have hj₀ := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have ht₀ : inv.testBit j₀ = true := by
      rw [invMask_testBit, decide_eq_true hj₀, Bool.true_and]
      simpa using List.find?_some hf
    rw [← rankAt_zero_of_find?_some hf hj₀]
    exact (select1Entry_rankAt_of_testBit hinv_lt (hj₀.trans_le hlen) ht₀).symm

/-! ## Section 2: `FRTablesParams`, Regions, Validity, and `FRTablesRep` -/

/-- Eight-word runtime descriptor for precomputed Four-Russians lookup tables (`popcount`,
`select1`, and `findKick`) stored as contiguous `BitPackedArray`s under `base`. -/
structure FRTablesParams where
  /-- Base address of the Four-Russians allocation. -/
  base : ℕ
  /-- Word offset of `popcountTab` (`powB` entries of width `b`). -/
  offPop : ℕ
  /-- Word offset of `select1Tab` (`powB * b` entries of width `b`). -/
  offSel : ℕ
  /-- Word offset of `findKickTab` (`powBHalf * b * b` entries of width `b`). -/
  offKick : ℕ
  /-- Four-Russians block width `b` (`2 ≤ b`, `b % 2 = 0`, `4 * b < w`). -/
  b : ℕ
  /-- Precomputed `2 ^ b`. -/
  powB : ℕ
  /-- Precomputed `2 ^ (b / 2)`. -/
  powBHalf : ℕ
  /-- Machine word width `w`. -/
  w : ℕ
  deriving DecidableEq, Repr

/-- Explicit 8-word encoding of `FRTablesParams`. -/
word_enc_structure frTablesParamsWords : FRTablesParams where
  base : wordWords,
  offPop : wordWords,
  offSel : wordWords,
  offKick : wordWords,
  b : wordWords,
  powB : wordWords,
  powBHalf : wordWords,
  w : wordWords

/-- Memory region `[base + offPop, + packedWords powB b w)` owned by `popcountTab`. -/
@[expose, region_simps] def FRTablesParams.popRegion (p : FRTablesParams) : Set ℕ :=
  Set.Ico (p.base + p.offPop) (p.base + p.offPop + packedWords p.powB p.b p.w)

/-- Memory region `[base + offSel, + packedWords (powB * b) b w)` owned by `select1Tab`. -/
@[expose, region_simps] def FRTablesParams.selRegion (p : FRTablesParams) : Set ℕ :=
  Set.Ico (p.base + p.offSel) (p.base + p.offSel + packedWords (p.powB * p.b) p.b p.w)

/-- Memory region `[base + offKick, + packedWords (powBHalf * b * b) b w)` owned by
`findKickTab`. -/
@[expose, region_simps] def FRTablesParams.kickRegion (p : FRTablesParams) : Set ℕ :=
  Set.Ico (p.base + p.offKick)
    (p.base + p.offKick + packedWords (p.powBHalf * p.b * p.b) p.b p.w)

/-- Union of the three Four-Russians lookup table regions. -/
@[expose, region_simps] def FRTablesParams.allRegion (p : FRTablesParams) : Set ℕ :=
  p.popRegion ∪ p.selRegion ∪ p.kickRegion

/-- Validity of `FRTablesParams` against `frontier`: even block size `2 ≤ b` with `4 * b < w`,
matching powers of two, frontier bounds, and pairwise disjointness of the 3 table regions. -/
structure FRTablesParams.Valid (p : FRTablesParams) (frontier : ℕ) : Prop where
  /-- Block width is at least `2`. -/
  two_le_b : 2 ≤ p.b
  /-- Block width is even. -/
  b_even : p.b % 2 = 0
  /-- Four blocks strictly fit in one machine word. -/
  four_b_lt_w : 4 * p.b < p.w
  /-- `powB` equals `2 ^ b`. -/
  powB_eq : p.powB = 2 ^ p.b
  /-- `powBHalf` equals `2 ^ (b / 2)`. -/
  powBHalf_eq : p.powBHalf = 2 ^ (p.b / 2)
  /-- `popcountTab` lies below `frontier`. -/
  pop_in_bounds : p.base + p.offPop + packedWords p.powB p.b p.w ≤ frontier
  /-- `select1Tab` lies below `frontier`. -/
  sel_in_bounds : p.base + p.offSel + packedWords (p.powB * p.b) p.b p.w ≤ frontier
  /-- `findKickTab` lies below `frontier`. -/
  kick_in_bounds : p.base + p.offKick + packedWords (p.powBHalf * p.b * p.b) p.b p.w ≤ frontier
  /-- `popcountTab` and `select1Tab` do not overlap. -/
  disj_pop_sel : DisjointIntervals (p.base + p.offPop)
    (p.base + p.offPop + packedWords p.powB p.b p.w)
    (p.base + p.offSel) (p.base + p.offSel + packedWords (p.powB * p.b) p.b p.w)
  /-- `popcountTab` and `findKickTab` do not overlap. -/
  disj_pop_kick : DisjointIntervals (p.base + p.offPop)
    (p.base + p.offPop + packedWords p.powB p.b p.w)
    (p.base + p.offKick)
    (p.base + p.offKick + packedWords (p.powBHalf * p.b * p.b) p.b p.w)
  /-- `select1Tab` and `findKickTab` do not overlap. -/
  disj_sel_kick : DisjointIntervals (p.base + p.offSel)
    (p.base + p.offSel + packedWords (p.powB * p.b) p.b p.w)
    (p.base + p.offKick)
    (p.base + p.offKick + packedWords (p.powBHalf * p.b * p.b) p.b p.w)

/-- Representation invariant asserting that `mem` stores exact `popcount`, `select1`, and
`findKick` lookup tables under `p`. -/
structure FRTablesRep (p : FRTablesParams) (mem : ℕ → ℕ) : Prop where
  /-- `popcountTab` agrees with `popcountEntry`. -/
  pop_eq : ∀ x < p.powB, readPacked (p.base + p.offPop) p.b p.w mem x = popcountEntry p.b x
  /-- `select1Tab` agrees with `select1Entry`. -/
  sel_eq : ∀ x < p.powB, ∀ k < p.b,
    readPacked (p.base + p.offSel) p.b p.w mem (x * p.b + k) = select1Entry p.b x k
  /-- `findKickTab` agrees with `findKickPure`. -/
  kick_eq : ∀ word < p.powBHalf, ∀ bS < p.b, ∀ thr < p.b,
    readPacked (p.base + p.offKick) p.b p.w mem ((word * p.b + bS) * p.b + thr) =
      findKickPure p.b word bS thr

/-- `FRTablesRep` depends only on words in `p.allRegion`. -/
theorem FRTablesRep.congr {p : FRTablesParams} {m₁ m₂ : ℕ → ℕ}
    (hp : 0 < p.w) (h : FRTablesRep p m₁) (heq : ∀ a ∈ p.allRegion, m₁ a = m₂ a) :
    FRTablesRep p m₂ := by
  refine ⟨fun x hx => ?_, fun x hx k hk => ?_, fun word hw bS hbS thr hthr => ?_⟩
  · rw [← h.pop_eq x hx]
    exact readPacked_congr hp (fun a ha => (heq a (Or.inl (Or.inl ha))).symm) hx
  · rw [← h.sel_eq x hx k hk]
    have hidx : x * p.b + k < p.powB * p.b := by
      have h1 : (x + 1) * p.b ≤ p.powB * p.b := Nat.mul_le_mul_right _ hx
      rw [Nat.succ_mul] at h1
      omega
    exact readPacked_congr hp (fun a ha => (heq a (Or.inl (Or.inr ha))).symm) hidx
  · rw [← h.kick_eq word hw bS hbS thr hthr]
    have h1 : word * p.b + bS < p.powBHalf * p.b := by
      have h0 : (word + 1) * p.b ≤ p.powBHalf * p.b := Nat.mul_le_mul_right _ hw
      rw [Nat.succ_mul] at h0
      omega
    have hidx : (word * p.b + bS) * p.b + thr < p.powBHalf * p.b * p.b := by
      have h0 : (word * p.b + bS + 1) * p.b ≤ p.powBHalf * p.b * p.b :=
        Nat.mul_le_mul_right _ h1
      rw [Nat.succ_mul] at h0
      omega
    exact readPacked_congr hp (fun a ha => (heq a (Or.inr ha)).symm) hidx

private theorem valid_arith {p : FRTablesParams} {frontier : ℕ}
    (hv : p.Valid frontier) :
    0 < p.b ∧ 0 < p.w ∧ p.b ≤ p.w ∧ p.base < frontier ∧
      p.powB * p.b < 2 ^ p.w ∧ p.powBHalf * p.b * p.b * p.b < 2 ^ p.w := by
  have hb2 := hv.two_le_b
  have h4b := hv.four_b_lt_w
  have hb : 0 < p.b := by omega
  have hw : 0 < p.w := by omega
  have hbw : p.b ≤ p.w := by omega
  have hpB_lt : p.powB * p.b < 2 ^ p.w := by
    rw [hv.powB_eq]
    calc 2 ^ p.b * p.b ≤ 2 ^ p.b * 2 ^ p.b := Nat.mul_le_mul_left _ (@Nat.lt_two_pow_self p.b).le
      _ = 2 ^ (2 * p.b) := by rw [← Nat.pow_add, Nat.two_mul]
      _ < 2 ^ p.w := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
  have hpK_lt : p.powBHalf * p.b * p.b * p.b < 2 ^ p.w := by
    rw [hv.powBHalf_eq]
    have hbh : 2 ^ (p.b / 2) ≤ 2 ^ p.b := Nat.pow_le_pow_right two_pos (by omega)
    have hbp := (@Nat.lt_two_pow_self p.b).le
    calc 2 ^ (p.b / 2) * p.b * p.b * p.b
        ≤ 2 ^ p.b * 2 ^ p.b * 2 ^ p.b * 2 ^ p.b :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hbh hbp) hbp) hbp
      _ = 2 ^ (4 * p.b) := by
          rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
          congr 1
          omega
      _ < 2 ^ p.w := Nat.pow_lt_pow_right Nat.one_lt_two hv.four_b_lt_w
  have hbase_lt : p.base < frontier := by
    have hpop := hv.pop_in_bounds
    have h2 : 2 ≤ packedWords p.powB p.b p.w := by
      unfold packedWords
      exact Nat.le_add_left _ _
    omega
  exact ⟨hb, hw, hbw, hbase_lt, hpB_lt, hpK_lt⟩

private theorem idx_mul_add_lt {a b c d : ℕ} (ha : a < c) (hb : b < d) :
    a * d + b < c * d := by
  have h1 : (a + 1) * d ≤ c * d := Nat.mul_le_mul_right _ ha
  rw [Nat.succ_mul] at h1
  omega

/-! ## Section 3: Table Initialization (`initFRTablesGenProg`) -/

private def fillSelectStepGenProg (d : FRTablesParams × ℕ) : Memory.Prog ℕ := do
  let p := d.1
  let step := d.2
  let _ ← Memory.read p.base
  let limit ← pure (p.powB * p.b)
  if step < limit then
    writePackedGenProg ((((p.base, p.offSel), (p.b, p.w)), step), p.b)
    pure (step + 1)
  else
    pure step

private theorem one_le_memoryCost_fillSelectStep (d : FRTablesParams × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (fillSelectStepGenProg d) s :=
  one_le_memoryCost_liftBind _ _ s

private theorem realizesBounded_fillSelectStep :
    RealizesBounded .exact fillSelectStepGenProg
      (appendWords frTablesParamsWords wordWords) (WordEncoding.encode (α := ℕ))
      (fun w d s => d.1.w = w ∧ d.1.Valid s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_writePackedGen]
  all_goals (
    rcases d with ⟨p, step⟩
    dsimp only at *
    obtain ⟨hwEq, hv⟩ := h
    subst hwEq
    obtain ⟨hb, hw, hbw, hbase, hpB, _⟩ := valid_arith hv
    have hfr : Fits p.w s.frontier := hmem.frontier_fits
    have hfr_lt : s.frontier < 2 ^ p.w := hfr
    have hbw_lt : p.b < 2 ^ p.w :=
      (@Nat.lt_two_pow_self p.b).trans (Nat.pow_lt_pow_right Nat.one_lt_two (by
        have := hv.four_b_lt_w
        omega))
    dsimp only [Fits])
  all_goals first
    | omega
    | exact ⟨p.powB * p.b, rfl, hw, hbw, by assumption, hfr.of_le hv.sel_in_bounds⟩

private def fillSelectIterGenProg : (FRTablesParams × ℕ) × ℕ → Memory.Prog ℕ
  | ((p, st), fuel) => iterate fillSelectStepGenProg p fuel st

private theorem realizesBounded_fillSelectIter :
    RealizesBounded .exact fillSelectIterGenProg
      (appendWords (appendWords frTablesParamsWords wordWords) wordWords)
      (WordEncoding.encode (α := ℕ))
      (fun w d s => iterationSafe fillSelectStepGenProg
        (fun w' x s' => x.1.w = w' ∧ x.1.Valid s'.frontier) w d.1.1 d.2 d.1.2 s)
      (fun _ _ => 0) :=
  RealizesBounded.iterate₀ frTablesParamsWords (WordEncoding.encode (α := ℕ))
    realizesBounded_fillSelectStep one_le_memoryCost_fillSelectStep

private def initPopSelStepGenProg (d : FRTablesParams × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let p := d.1
  let step := d.2.1
  let cntAcc := d.2.2
  let _ ← Memory.read p.base
  let limit ← pure (p.powB * p.b)
  if step < limit then
    let x ← pure (step / p.b)
    let bit ← pure (step % p.b)
    let cnt₀ ← pure (if bit = 0 then 0 else cntAcc)
    let isSet ← pure ((x >>> bit) &&& 1)
    let cnt₁ ←
      if isSet = 1 then
        if cnt₀ < p.b then do
          let idx ← pure (x * p.b + cnt₀)
          writePackedGenProg ((((p.base, p.offSel), (p.b, p.w)), idx), bit)
          pure (cnt₀ + 1)
        else pure cnt₀
      else pure cnt₀
    if bit + 1 = p.b then
      writePackedGenProg ((((p.base, p.offPop), (p.b, p.w)), x), cnt₁)
      pure (step + 1, cnt₁)
    else
      pure (step + 1, cnt₁)
  else
    pure (step, cntAcc)

private theorem one_le_memoryCost_initPopSelStep (d : FRTablesParams × (ℕ × ℕ))
    (s : Memory.State) :
    1 ≤ memoryCost (initPopSelStepGenProg d) s :=
  one_le_memoryCost_liftBind _ _ s

private theorem appendWords_pair_snd {δ : Type} {k : ℕ} (e : δ ↪ (Fin k → ℕ)) (x : δ) (a b : ℕ)
    (j : Fin 2) :
    appendWords e (WordEncoding.encode (α := ℕ × ℕ)) (x, a, b) (Fin.natAdd k j) =
      if j = 0 then a else b := by
  simp only [appendWords, Function.Embedding.trans_apply, Fin.appendEquiv_apply,
    Function.Embedding.coeFn_mk, Fin.append_right]
  fin_cases j <;> rfl

private theorem fits_pair_snd {δ : Type} {k : ℕ} (e : δ ↪ (Fin k → ℕ)) {x : δ} {a b w : ℕ}
    (hwords : ∀ i, Fits w (appendWords e (WordEncoding.encode (α := ℕ × ℕ)) (x, a, b) i)) :
    Fits w b := by
  have h := hwords (Fin.natAdd k 1)
  rw [appendWords_pair_snd] at h
  simpa using h

private theorem pure_bind_ft {α β : Type} {w : ℕ} {s : Memory.State} {a : α}
    {k : α → Memory.Prog β} {c : ℕ} {S : Set ℕ} {Q : β → Memory.State → Prop}
    (h : Memory.FramedTriple w s (k a) c S Q) :
    Memory.FramedTriple w s (pure a >>= k) c S Q :=
  (Memory.FramedTriple.call_eq (by framed_triple : Memory.FramedTriple w s (pure a) 0 ∅
    fun r t => r = a ∧ t = s) (Set.empty_subset _) h).mono (le_of_eq (Nat.zero_add c))
    fun _ _ => id

private theorem realizesBounded_initPopSelStep :
    RealizesBounded .exact initPopSelStepGenProg
      (appendWords frTablesParamsWords (WordEncoding.encode (α := ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => d.1.w = w ∧ d.1.Valid s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_writePackedGen]
  all_goals (
    rcases d with ⟨p, step, cntAcc⟩
    dsimp only at *
    obtain ⟨hwEq, hv⟩ := h
    subst hwEq
    obtain ⟨hb, hw, hbw, hbase, hpB, _⟩ := valid_arith hv
    have hfr := hmem.frontier_fits
    have hbit : step % p.b < p.b := Nat.mod_lt _ hb
    have hcnt_w : Fits p.w cntAcc := fits_pair_snd frTablesParamsWords hwords
    have hcnt_lt : cntAcc < 2 ^ p.w := hcnt_w
    have hdiv_le : step / p.b * p.b ≤ step := Nat.div_mul_le_self step p.b
    have hbw_lt : p.b < 2 ^ p.w :=
      (@Nat.lt_two_pow_self p.b).trans (Nat.pow_lt_pow_right Nat.one_lt_two (by
        have := hv.four_b_lt_w
        omega))
    try dsimp only [Fits])
  all_goals first
    | omega
    | (have hlim : step < p.powB * p.b := by assumption
       have hx : step / p.b < p.powB := Nat.div_lt_of_lt_mul (by
         rw [mul_comm]
         exact hlim)
       have hc : (if step % p.b = 0 then 0 else cntAcc) < p.b := by assumption
       exact (idx_mul_add_lt hx hc).trans hpB)
    | (have hlim : step < p.powB * p.b := by assumption
       have hx : step / p.b < p.powB := Nat.div_lt_of_lt_mul (by
         rw [mul_comm]
         exact hlim)
       have hc : (if step % p.b = 0 then 0 else cntAcc) < p.b := by assumption
       exact ⟨p.powB * p.b, rfl, hw, hbw, idx_mul_add_lt hx hc, hfr.of_le hv.sel_in_bounds⟩)
    | (have hlim : step < p.powB * p.b := by assumption
       have hx : step / p.b < p.powB := Nat.div_lt_of_lt_mul (by
         rw [mul_comm]
         exact hlim)
       exact ⟨p.powB, rfl, hw, hbw, hx, hfr.of_le hv.pop_in_bounds⟩)

private def initPopSelIterGenProg : (FRTablesParams × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((p, st), fuel) => iterate initPopSelStepGenProg p fuel st

private theorem realizesBounded_initPopSelIter :
    RealizesBounded .exact initPopSelIterGenProg
      (appendWords (appendWords frTablesParamsWords (WordEncoding.encode (α := ℕ × ℕ)))
        wordWords)
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => iterationSafe initPopSelStepGenProg
        (fun w' x s' => x.1.w = w' ∧ x.1.Valid s'.frontier) w d.1.1 d.2 d.1.2 s)
      (fun _ _ => 0) :=
  RealizesBounded.iterate₀ frTablesParamsWords (WordEncoding.encode (α := ℕ × ℕ))
    realizesBounded_initPopSelStep one_le_memoryCost_initPopSelStep

private def probeFindKickStepProg : ((FRTablesParams × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog ℕ
  | (((p, word), (bS, thr)), r) => do
    let pLast ← readPackedGenProg (((p.base, p.offSel), (p.b, p.w)), word * p.b + (bS - 1))
    let pPrev ←
      if r = 0 then pure 0
      else do
        let v ← readPackedGenProg (((p.base, p.offSel), (p.b, p.w)), word * p.b + (r - 1))
        pure (v + 1)
    let pCur ← readPackedGenProg (((p.base, p.offSel), (p.b, p.w)), word * p.b + r)
    if r ≤ pPrev then
      if pPrev ≤ pCur then
        if pCur ≤ p.b then
          let startNib := pPrev - r
          let nibCnt := pCur - r - startNib
          let dataWord := word >>> (pLast + 1)
          let entry := (dataWord >>> (4 * startNib)) &&& ((1 <<< (4 * nibCnt)) - 1)
          if thr ≤ entry then pure 1 else pure 0
        else pure 0
      else pure 0
    else pure 0

private theorem probe_step_bounds {p : FRTablesParams} {word bS r : ℕ} {frontier : ℕ}
    (hv : p.Valid frontier) (hw : word < p.powBHalf) (hbS : bS < p.b) (hr : r < bS) :
    word * p.b + (bS - 1) < p.powB * p.b ∧
      word * p.b + (r - 1) < p.powB * p.b ∧
      word * p.b + r < p.powB * p.b := by
  have hpBh_le : p.powBHalf ≤ p.powB := by
    rw [hv.powBHalf_eq, hv.powB_eq]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have h1 : ∀ k < p.b, word * p.b + k < p.powB * p.b := fun k hk =>
    idx_mul_add_lt (hw.trans_le hpBh_le) hk
  exact ⟨h1 _ (by omega), h1 _ (by omega), h1 _ (hr.trans hbS)⟩

private theorem probe_read_sel_spec {p : FRTablesParams} {s : Memory.State} {idx : ℕ}
    (hv : p.Valid s.frontier) (hidx : idx < p.powB * p.b) :
    (Memory.spec 0).clientState s (readPackedGenProg (((p.base, p.offSel), (p.b, p.w)), idx)) = s ∧
      (Memory.spec 0).clientResult s
        (readPackedGenProg (((p.base, p.offSel), (p.b, p.w)), idx)) < 2 ^ p.b := by
  have hft := framedTriple_readPackedGen (valid_arith hv).2.1 hidx hv.sel_in_bounds
  refine ⟨?_, ?_⟩
  · rw [← clientState_width p.w]
    exact hft.post.2
  · rw [← clientResult_width p.w, hft.post.1]
    exact readPacked_lt _ _ _ _ _

private theorem realizesBounded_probeFindKickStep :
    RealizesBounded .exact probeFindKickStepProg
      (appendWords (appendWords (appendWords frTablesParamsWords wordWords)
        (WordEncoding.encode (α := ℕ × ℕ))) wordWords)
      (WordEncoding.encode (α := ℕ))
      (fun w d s => d.1.1.1.w = w ∧ d.1.1.1.Valid s.frontier ∧
        d.1.1.2 < d.1.1.1.powBHalf ∧ d.1.2.1 < d.1.1.1.b ∧ 0 < d.1.2.1 ∧ d.2 < d.1.2.1)
      (fun _ _ => 0) := by
  realize [realizesBounded_readPackedGen]
  all_goals (
    rcases d with ⟨⟨⟨p, word⟩, ⟨bS, thr⟩⟩, r⟩
    dsimp only at *
    obtain ⟨hwEq, hv, hwd, hbS, hbS0, hr⟩ := h
    subst hwEq
    obtain ⟨hb, hw, hbw, _, hpB, _⟩ := valid_arith hv
    have h4b := hv.four_b_lt_w
    have hfr := hmem.frontier_fits
    have hbd := probe_step_bounds hv hwd hbS hr
    have hsel_fit : Fits p.w (p.base + p.offSel + packedWords (p.powB * p.b) p.b p.w) :=
      hfr.of_le hv.sel_in_bounds)
  all_goals try first
    | exact ⟨p.powB * p.b, rfl, hw, hbw, hbd.1, hsel_fit⟩
    | exact ⟨p.powB * p.b, rfl, hw, hbw, hbd.2.1, hsel_fit⟩
    | exact ⟨p.powB * p.b, rfl, hw, hbw, hbd.2.2, hsel_fit⟩
  all_goals (
    have hr0 := (probe_read_sel_spec hv hbd.1).2
    have hr1 := (probe_read_sel_spec hv hbd.2.1).2
    have hr2 := (probe_read_sel_spec hv hbd.2.2).2
    try simp only [(probe_read_sel_spec hv hbd.1).1, (probe_read_sel_spec hv hbd.2.1).1] at *
    have h4bw : 4 * p.b < 2 ^ p.w := h4b.trans (@Nat.lt_two_pow_self p.w)
    have h2bw : 2 ^ p.b < 2 ^ p.w := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    try dsimp only [Fits])
  all_goals first
    | omega
    | (rw [Nat.shiftLeft_eq, one_mul]
       exact Nat.one_le_two_pow)
    | (rw [Nat.shiftLeft_eq, one_mul]
       exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega))

private def initFindKickStepGenProg (d : FRTablesParams × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let p := d.1
  let step := d.2.1
  let found := d.2.2
  let _ ← Memory.read p.base
  let limit ← pure (p.powBHalf * p.b * p.b * p.b)
  if step < limit then
    let r ← pure (step % p.b)
    let q0 ← pure (step / p.b)
    let thr ← pure (q0 % p.b)
    let q1 ← pure (q0 / p.b)
    let bS ← pure (q1 % p.b)
    let word ← pure (q1 / p.b)
    let cur ← pure (if r = 0 then p.b else found)
    let nxt ←
      if r < bS then
        if cur = p.b then do
          let ok ← probeFindKickStepProg (((p, word), (bS, thr)), r)
          if ok = 1 then pure r else pure cur
        else pure cur
      else pure cur
    if r + 1 = p.b then
      writePackedGenProg ((((p.base, p.offKick), (p.b, p.w)), q0), nxt)
      pure (step + 1, nxt)
    else
      pure (step + 1, nxt)
  else
    pure (step, found)

private theorem one_le_memoryCost_initFindKickStep (d : FRTablesParams × (ℕ × ℕ))
    (s : Memory.State) :
    1 ≤ memoryCost (initFindKickStepGenProg d) s :=
  one_le_memoryCost_liftBind _ _ s

private theorem findKick_step_bounds {p : FRTablesParams} {step frontier : ℕ}
    (hv : p.Valid frontier) (hstep : step < p.powBHalf * p.b * p.b * p.b) :
    step / p.b < p.powBHalf * p.b * p.b ∧
      ((step / p.b) / p.b) / p.b < p.powBHalf ∧
      ((step / p.b) / p.b) % p.b < p.b := by
  have hb := hv.two_le_b
  have hq0 : step / p.b < p.powBHalf * p.b * p.b :=
    Nat.div_lt_of_lt_mul (by
      rw [mul_comm]
      exact hstep)
  have hq1 : (step / p.b) / p.b < p.powBHalf * p.b :=
    Nat.div_lt_of_lt_mul (by
      rw [mul_comm]
      exact hq0)
  have hwd : ((step / p.b) / p.b) / p.b < p.powBHalf :=
    Nat.div_lt_of_lt_mul (by
      rw [mul_comm]
      exact hq1)
  exact ⟨hq0, hwd, Nat.mod_lt _ (by omega)⟩

private theorem realizesBounded_initFindKickStep :
    RealizesBounded .exact initFindKickStepGenProg
      (appendWords frTablesParamsWords (WordEncoding.encode (α := ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => d.1.w = w ∧ d.1.Valid s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_probeFindKickStep, realizesBounded_writePackedGen]
  all_goals (
    rcases d with ⟨p, step, found⟩
    dsimp only at *
    obtain ⟨hwEq, hv⟩ := h
    subst hwEq
    obtain ⟨hb, hw, hbw, hbase, _, hpK⟩ := valid_arith hv
    have hfr : Fits p.w s.frontier := hmem.frontier_fits
    have hfr_lt : s.frontier < 2 ^ p.w := hfr
    have hr_lt : step % p.b < p.b := Nat.mod_lt _ hb
    have hf_w : found < 2 ^ p.w := fits_pair_snd frTablesParamsWords hwords
    have hq0_le : step / p.b ≤ step := Nat.div_le_self _ _
    have hq1_le : (step / p.b) / p.b ≤ step / p.b := Nat.div_le_self _ _
    have hwd_le : ((step / p.b) / p.b) / p.b ≤ (step / p.b) / p.b := Nat.div_le_self _ _
    have hbw_lt : p.b < 2 ^ p.w :=
      (@Nat.lt_two_pow_self p.b).trans (Nat.pow_lt_pow_right Nat.one_lt_two (by
        have := hv.four_b_lt_w
        omega))
    have hpK3_w : p.powBHalf * p.b * p.b < 2 ^ p.w :=
      (Nat.le_mul_of_pos_right _ hb).trans_lt hpK
    have hpK2_w : p.powBHalf * p.b < 2 ^ p.w :=
      (Nat.le_mul_of_pos_right _ hb).trans_lt hpK3_w
    have hpBh_w : p.powBHalf < 2 ^ p.w :=
      (Nat.le_mul_of_pos_right _ hb).trans_lt hpK2_w
    try dsimp only [Fits])
  all_goals first
    | omega
    | (have hstep : step < p.powBHalf * p.b * p.b * p.b := by assumption
       have hs := findKick_step_bounds hv hstep
       exact ⟨p.powBHalf * p.b * p.b, rfl, hw, hbw, hs.1, hfr.of_le hv.kick_in_bounds⟩)
    | (have hstep : step < p.powBHalf * p.b * p.b * p.b := by assumption
       exact (findKick_step_bounds hv hstep).2.1)
    | (have hstep : step < p.powBHalf * p.b * p.b * p.b := by assumption
       exact (findKick_step_bounds hv hstep).2.2)

private def initFindKickIterGenProg : (FRTablesParams × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((p, st), fuel) => iterate initFindKickStepGenProg p fuel st

private theorem realizesBounded_initFindKickIter :
    RealizesBounded .exact initFindKickIterGenProg
      (appendWords (appendWords frTablesParamsWords (WordEncoding.encode (α := ℕ × ℕ)))
        wordWords)
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => iterationSafe initFindKickStepGenProg
        (fun w' x s' => x.1.w = w' ∧ x.1.Valid s'.frontier) w d.1.1 d.2 d.1.2 s)
      (fun _ _ => 0) :=
  RealizesBounded.iterate₀ frTablesParamsWords (WordEncoding.encode (α := ℕ × ℕ))
    realizesBounded_initFindKickStep one_le_memoryCost_initFindKickStep

/-- Deterministic `O(p.powB * p.b + p.powBHalf * p.b ^ 3)` Word-RAM subroutine initializing
`popcountTab`, `select1Tab`, and `findKickTab` in `p.allRegion`. -/
def initFRTablesGenProg (p : FRTablesParams) : Memory.Prog Unit := do
  let limSel ← pure (p.powB * p.b)
  let _ ← fillSelectIterGenProg ((p, 0), limSel)
  let _ ← initPopSelIterGenProg ((p, (0, 0)), limSel)
  let limKick ← pure (p.powBHalf * p.b * p.b * p.b)
  let _ ← initFindKickIterGenProg ((p, (0, p.b)), limKick)
  pure ()

private theorem fillSelect_framedTriple (p : FRTablesParams) (s₀ : Memory.State)
    (hwf : Memory.WellFormed p.w s₀) (hv : p.Valid s₀.frontier) :
    iterationSafe fillSelectStepGenProg
        (fun w' x s' => x.1.w = w' ∧ x.1.Valid s'.frontier) p.w p (p.powB * p.b) 0 s₀ ∧
      Memory.FramedTriple p.w s₀ (fillSelectIterGenProg ((p, 0), p.powB * p.b))
        (5 * (p.powB * p.b)) p.selRegion fun _ t =>
          t.frontier = s₀.frontier ∧
          Memory.WellFormed p.w t ∧
          ∀ i < p.powB * p.b, readPacked (p.base + p.offSel) p.b p.w t.mem i = p.b := by
  have ha := valid_arith hv
  refine Memory.FramedTriple.iterate
    (fun k step t => step = k ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed p.w t ∧
      ∀ i < k, readPacked (p.base + p.offSel) p.b p.w t.mem i = p.b)
    ⟨rfl, rfl, hwf, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun k hk step t ⟨hstep, htfr, htwf, hdone⟩ _ => ?_)
    fun _ _ ⟨_, htfr, htwf, hdone⟩ _ => ⟨htfr, htwf, hdone⟩
  subst step
  have hlim : k < p.powB * p.b := hk
  have hwr := framedTriple_writePackedGen (S := p.selRegion) (idx := k) (val := p.b) ha.2.1
    ha.2.2.1 hlim htwf (htfr ▸ hv.sel_in_bounds) Set.Subset.rfl
  refine ⟨⟨rfl, htfr ▸ hv⟩, ?_⟩
  have h2bw : 2 ^ p.b < 2 ^ p.w := Nat.pow_lt_pow_right Nat.one_lt_two (by
    have := hv.four_b_lt_w
    omega)
  unfold fillSelectStepGenProg
  framed_triple [htfr, h2bw]
  refine ⟨rfl, htfr, ⟨htwf.frontier_fits, fun a =>
    writePacked_lt_two_pow ha.2.2.1 htwf.mem_fits k p.b a⟩, fun i hi => ?_⟩
  rcases eq_or_ne i k with rfl | hne
  · exact readPacked_writePacked_self (p.base + p.offSel) p.b p.w t.mem i
      (@Nat.lt_two_pow_self p.b)
  · rw [readPacked_writePacked_of_ne ha.2.1 t.mem hne p.b]
    exact hdone i (by omega)

private def seenBits (b x k : ℕ) : ℕ :=
  if x * b < k then min (k - x * b) b else 0

private theorem seenBits_zero (b x : ℕ) : seenBits b x 0 = 0 := by
  simp [seenBits]

private theorem seenBits_full {b x k : ℕ} (hk : x * b + b ≤ k) : seenBits b x k = b := by
  unfold seenBits
  split_ifs with h
  · omega
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · rfl
    · omega

private theorem seenBits_succ_self {b k : ℕ} (hb : 0 < b) :
    seenBits b (k / b) k = k % b ∧ seenBits b (k / b) (k + 1) = k % b + 1 := by
  have hdiv : (k / b) * b + k % b = k := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hmod : k % b < b := Nat.mod_lt _ hb
  unfold seenBits
  refine ⟨?_, ?_⟩ <;> split_ifs <;> omega

private theorem seenBits_succ_ne {b k x : ℕ} (hb : 0 < b) (hne : x ≠ k / b) :
    seenBits b x (k + 1) = seenBits b x k := by
  have hdiv : (k / b) * b + k % b = k := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hmod : k % b < b := Nat.mod_lt _ hb
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : x * b + b ≤ k := by
      calc x * b + b = (x + 1) * b := by ring
        _ ≤ (k / b) * b := Nat.mul_le_mul_right _ hlt
        _ ≤ k := by omega
    rw [seenBits_full h1, seenBits_full (by omega)]
  · have h2 : k + 1 ≤ x * b := by
      calc k + 1 ≤ (k / b) * b + b := by omega
        _ = (k / b + 1) * b := by ring
        _ ≤ x * b := Nat.mul_le_mul_right _ hgt
    unfold seenBits
    split_ifs <;> omega

private theorem isSet_eq_ite {x bit : ℕ} :
    ((x >>> bit) &&& 1) = if x.testBit bit then 1 else 0 := by
  cases h : x.testBit bit
  · cases h' : (x >>> bit) &&& 1 with
    | zero => rfl
    | succ k =>
      have hlt : ((x >>> bit) &&& 1) < 2 := Nat.and_two_pow_sub_one_lt _ 1
      have h1 : ((x >>> bit) &&& 1) = 1 := by omega
      rw [(shiftRight_and_one_eq_one_iff _ _).mp h1] at h
      cases h
  · exact (shiftRight_and_one_eq_one_iff _ _).mpr h

private theorem mod_add_one_eq_zero_iff {k b : ℕ} (hb : 0 < b) :
    (k % b + 1 = b) ↔ (k + 1) % b = 0 := by
  have hdiv : k = b * (k / b) + k % b := (Nat.div_add_mod k b).symm
  have hlt : k % b < b := Nat.mod_lt _ hb
  constructor <;> intro h
  · have h1 : k + 1 = b * (k / b + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [h1, Nat.mul_mod_right]
  · have hmod := Nat.add_mod k 1 b
    rw [h] at hmod
    by_cases hb1 : b = 1
    · omega
    · rw [Nat.mod_eq_of_lt (by omega : 1 < b)] at hmod
      by_contra hne
      have : k % b + 1 < b := by omega
      rw [Nat.mod_eq_of_lt this] at hmod
      omega

private theorem div_add_one_of_mod_eq {k b : ℕ} (hb : 0 < b) (h : k % b + 1 = b) :
    (k + 1) / b = k / b + 1 := by
  have hdiv : k = b * (k / b) + k % b := (Nat.div_add_mod k b).symm
  have h1 : k + 1 = b * (k / b + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [h1, Nat.mul_div_right _ hb]

private theorem div_add_one_of_mod_ne {k b : ℕ} (hb : 0 < b) (h : k % b + 1 ≠ b) :
    (k + 1) / b = k / b := by
  have hdiv : k = b * (k / b) + k % b := (Nat.div_add_mod k b).symm
  have hlt : k % b < b := Nat.mod_lt _ hb
  have h1 : k + 1 = b * (k / b) + (k % b + 1) := by
    rw [← Nat.add_assoc, ← hdiv]
  rw [h1, Nat.mul_add_div hb, Nat.div_eq_of_lt (by omega : k % b + 1 < b), Nat.add_zero]

private theorem mod_add_one_of_mod_ne {k b : ℕ} (hb : 0 < b) (h : k % b + 1 ≠ b) :
    (k + 1) % b = k % b + 1 := by
  have hdiv : k = b * (k / b) + k % b := (Nat.div_add_mod k b).symm
  have hlt : k % b < b := Nat.mod_lt _ hb
  have h1 : k + 1 = b * (k / b) + (k % b + 1) := by
    rw [← Nat.add_assoc, ← hdiv]
  rw [h1, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private theorem sel_preserved_by_pop {p : FRTablesParams} {frontier x0 val : ℕ}
    (hv : p.Valid frontier) (hx0 : x0 < p.powB) (mem : ℕ → ℕ) {idx : ℕ}
    (hidx : idx < p.powB * p.b) :
    readPacked (p.base + p.offSel) p.b p.w
        (writePacked (p.base + p.offPop) p.b p.w mem x0 val) idx =
      readPacked (p.base + p.offSel) p.b p.w mem idx :=
  readPacked_writePacked_disjoint (valid_arith hv).2.1 hidx hx0 hv.disj_pop_sel.symm

private theorem pop_preserved_by_sel {p : FRTablesParams} {frontier idx val : ℕ}
    (hv : p.Valid frontier) (hidx : idx < p.powB * p.b) (mem : ℕ → ℕ) {x : ℕ}
    (hx : x < p.powB) :
    readPacked (p.base + p.offPop) p.b p.w
        (writePacked (p.base + p.offSel) p.b p.w mem idx val) x =
      readPacked (p.base + p.offPop) p.b p.w mem x :=
  readPacked_writePacked_disjoint (valid_arith hv).2.1 hx hidx hv.disj_pop_sel

private def popSelInv (p : FRTablesParams) (s₀ : Memory.State) (k : ℕ) (st : ℕ × ℕ)
    (t : Memory.State) : Prop :=
  st.1 = k ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed p.w t ∧
    (k % p.b ≠ 0 → st.2 = rankAt (k / p.b) (k % p.b)) ∧
    (∀ x < k / p.b, readPacked (p.base + p.offPop) p.b p.w t.mem x = popcountEntry p.b x) ∧
    (∀ x < p.powB, ∀ rk < p.b,
      readPacked (p.base + p.offSel) p.b p.w t.mem (x * p.b + rk) =
        if rk < rankAt x (seenBits p.b x k) then select1Entry p.b x rk else p.b)

private theorem popSelInv_mem1_step {p : FRTablesParams} {s₀ t : Memory.State} {k : ℕ}
    (hv : p.Valid s₀.frontier) (hk : k < p.powB * p.b)
    (hsel : ∀ x < p.powB, ∀ rk < p.b,
      readPacked (p.base + p.offSel) p.b p.w t.mem (x * p.b + rk) =
        if rk < rankAt x (seenBits p.b x k) then select1Entry p.b x rk else p.b)
    (hpop : ∀ x < k / p.b, readPacked (p.base + p.offPop) p.b p.w t.mem x = popcountEntry p.b x) :
    let x0 := k / p.b
    let bit := k % p.b
    let cnt0 := rankAt x0 bit
    let mem1 := if x0.testBit bit then
        writePacked (p.base + p.offSel) p.b p.w t.mem (x0 * p.b + cnt0) bit else t.mem
    (∀ x < x0, readPacked (p.base + p.offPop) p.b p.w mem1 x = popcountEntry p.b x) ∧
      (∀ x < p.powB, ∀ rk < p.b,
        readPacked (p.base + p.offSel) p.b p.w mem1 (x * p.b + rk) =
          if rk < rankAt x (seenBits p.b x (k + 1)) then select1Entry p.b x rk else p.b) := by
  intro x0 bit cnt0 mem1
  have ha := valid_arith hv
  have hb := ha.1
  have hw := ha.2.1
  have hx0 : x0 < p.powB := Nat.div_lt_of_lt_mul (by
    rw [mul_comm]
    exact hk)
  have hbit : bit < p.b := Nat.mod_lt _ hb
  have hx0_pow : x0 < 2 ^ p.b := hv.powB_eq ▸ hx0
  have hcnt0_lt : x0.testBit bit = true → cnt0 < p.b := fun ht =>
    (rankAt_lt_popcount_of_testBit hx0_pow hbit ht).trans_le (popcountEntry_le p.b x0)
  refine ⟨fun x hx => ?_, fun x hx rk hrk => ?_⟩
  · dsimp only [mem1]
    split_ifs with ht
    · rw [pop_preserved_by_sel hv (idx_mul_add_lt hx0 (hcnt0_lt ht)) _ (hx.trans hx0)]
      exact hpop x hx
    · exact hpop x hx
  · rcases eq_or_ne x x0 with rfl | hne
    · rw [(seenBits_succ_self hb (k := k)).2, rankAt_succ_of_testBit]
      by_cases htb : x0.testBit bit
      · simp only [mem1, htb, ↓reduceIte]
        rcases eq_or_ne rk cnt0 with rfl | hrne
        · rw [readPacked_writePacked_self (p.base + p.offSel) p.b p.w t.mem (x0 * p.b + cnt0)
              (hbit.trans Nat.lt_two_pow_self), select1Entry_rankAt_of_testBit hx0_pow hbit htb]
          simp [cnt0, bit, htb]
        · have hne_idx : x0 * p.b + rk ≠ x0 * p.b + cnt0 := fun h => hrne (by omega)
          rw [readPacked_writePacked_of_ne hw t.mem hne_idx bit, hsel x0 hx rk hrk,
            (seenBits_succ_self hb (k := k)).1, htb]
          dsimp only [cnt0, bit] at hrne ⊢
          split_ifs with h1 <;> first | rfl | omega
      · have hbf : x0.testBit bit = false := Bool.eq_false_iff.mpr htb
        simp only [mem1, ite_eq_right_iff.mpr fun h => absurd h htb]
        rw [hsel x0 hx rk hrk, (seenBits_succ_self hb (k := k)).1, hbf]
        simp
    · rw [seenBits_succ_ne hb hne]
      by_cases htb : x0.testBit bit
      · simp only [mem1, htb, ↓reduceIte]
        have hne_idx : x * p.b + rk ≠ x0 * p.b + cnt0 := fun h => by
          have := hcnt0_lt htb
          have hxeq : x = x0 := by nlinarith
          exact hne hxeq
        rw [readPacked_writePacked_of_ne hw t.mem hne_idx bit, hsel x hx rk hrk]
      · simp only [mem1, ite_eq_right_iff.mpr fun h => absurd h htb]
        exact hsel x hx rk hrk

private theorem popSelInv_sel_step {p : FRTablesParams} {s₀ t : Memory.State} {k : ℕ}
    (hv : p.Valid s₀.frontier) (hk : k < p.powB * p.b)
    (hsel : ∀ x < p.powB, ∀ rk < p.b,
      readPacked (p.base + p.offSel) p.b p.w t.mem (x * p.b + rk) =
        if rk < rankAt x (seenBits p.b x k) then select1Entry p.b x rk else p.b)
    (hpop : ∀ x < k / p.b, readPacked (p.base + p.offPop) p.b p.w t.mem x = popcountEntry p.b x) :
    let x0 := k / p.b
    let bit := k % p.b
    let cnt0 := rankAt x0 bit
    let cnt1 := cnt0 + if x0.testBit bit then 1 else 0
    let mem1 := if x0.testBit bit then
        writePacked (p.base + p.offSel) p.b p.w t.mem (x0 * p.b + cnt0) bit else t.mem
    let mem2 := if bit + 1 = p.b then
        writePacked (p.base + p.offPop) p.b p.w mem1 x0 cnt1 else mem1
    (∀ x < (k + 1) / p.b, readPacked (p.base + p.offPop) p.b p.w mem2 x = popcountEntry p.b x) ∧
      (∀ x < p.powB, ∀ rk < p.b,
        readPacked (p.base + p.offSel) p.b p.w mem2 (x * p.b + rk) =
          if rk < rankAt x (seenBits p.b x (k + 1)) then select1Entry p.b x rk else p.b) := by
  intro x0 bit cnt0 cnt1 mem1 mem2
  have ha := valid_arith hv
  have hb := ha.1
  have hw := ha.2.1
  have hx0 : x0 < p.powB := Nat.div_lt_of_lt_mul (by
    rw [mul_comm]
    exact hk)
  have hx0_pow : x0 < 2 ^ p.b := hv.powB_eq ▸ hx0
  obtain ⟨hpop1, hsel1⟩ := popSelInv_mem1_step hv hk hsel hpop
  refine ⟨?_, fun x hx rk hrk => ?_⟩
  · by_cases hm : bit + 1 = p.b
    · rw [div_add_one_of_mod_eq hb hm]
      intro x hx
      simp only [mem2, hm, ↓reduceIte]
      rcases eq_or_ne x x0 with rfl | hne
      · have hcnt1 : cnt1 = popcountEntry p.b x0 := by
          dsimp only [cnt1, cnt0]
          rw [← rankAt_succ_of_testBit, hm, rankAt_eq_popcountEntry hx0_pow]
        rw [hcnt1, readPacked_writePacked_self (p.base + p.offPop) p.b p.w mem1 x0
          (popcountEntry_lt_two_pow p.b x0)]
      · rw [readPacked_writePacked_of_ne hw mem1 hne cnt1]
        exact hpop1 x (by omega)
    · rw [div_add_one_of_mod_ne hb hm]
      simp only [mem2, ite_eq_right_iff.mpr fun h => absurd h hm]
      exact hpop1
  · by_cases hm : bit + 1 = p.b
    · simp only [mem2, hm, ↓reduceIte]
      rw [sel_preserved_by_pop hv hx0 mem1 (idx_mul_add_lt hx hrk)]
      exact hsel1 x hx rk hrk
    · simp only [mem2, ite_eq_right_iff.mpr fun h => absurd h hm]
      exact hsel1 x hx rk hrk

private theorem initPopSel_step_post {p : FRTablesParams} {s₀ t : Memory.State} {k : ℕ}
    (hv : p.Valid s₀.frontier) (hk : k < p.powB * p.b)
    (htfr : t.frontier = s₀.frontier) (htwf : Memory.WellFormed p.w t)
    (hpop : ∀ x < k / p.b, readPacked (p.base + p.offPop) p.b p.w t.mem x = popcountEntry p.b x)
    (hsel' : ∀ x < p.powB, ∀ rk < p.b,
      readPacked (p.base + p.offSel) p.b p.w t.mem (x * p.b + rk) =
        if rk < rankAt x (seenBits p.b x k) then select1Entry p.b x rk else p.b) :
    let x0 := k / p.b
    let bit := k % p.b
    let cnt0 := rankAt x0 bit
    let cnt1 := cnt0 + if x0.testBit bit then 1 else 0
    let mem1 := if x0.testBit bit then
        writePacked (p.base + p.offSel) p.b p.w t.mem (x0 * p.b + cnt0) bit else t.mem
    let mem2 := if bit + 1 = p.b then
        writePacked (p.base + p.offPop) p.b p.w mem1 x0 cnt1 else mem1
    popSelInv p s₀ (k + 1) (k + 1, cnt1) ⟨mem2, t.frontier⟩ := by
  intro x0 bit cnt0 cnt1 mem1 mem2
  have hbw := (valid_arith hv).2.2.1
  have hwf1 : ∀ a, mem1 a < 2 ^ p.w := fun a => by
    dsimp only [mem1]
    split_ifs
    · exact writePacked_lt_two_pow hbw htwf.mem_fits _ _ a
    · exact htwf.mem_fits a
  have hwf2 : Memory.WellFormed p.w ⟨mem2, t.frontier⟩ := ⟨htfr ▸ htwf.frontier_fits, fun a => by
    dsimp only [mem2]
    split_ifs
    · exact writePacked_lt_two_pow hbw hwf1 _ _ a
    · exact hwf1 a⟩
  have hb := (valid_arith hv).1
  have hstep := popSelInv_sel_step hv hk hsel' hpop
  refine ⟨rfl, htfr, hwf2, fun hm => ?_, hstep.1, hstep.2⟩
  by_cases hmod : bit + 1 = p.b
  · exact absurd ((mod_add_one_eq_zero_iff hb).mp hmod) hm
  · rw [mod_add_one_of_mod_ne hb hmod, div_add_one_of_mod_ne hb hmod]
    exact (rankAt_succ_of_testBit x0 bit).symm

private theorem initPopSel_afterCnt_ft {p : FRTablesParams} {s₀ t : Memory.State} {k cnt1 : ℕ}
    {mem1 : ℕ → ℕ} (hv : p.Valid s₀.frontier) (hk : k < p.powB * p.b)
    (htfr : t.frontier = s₀.frontier) (htwf : Memory.WellFormed p.w t)
    (hpop : ∀ x < k / p.b, readPacked (p.base + p.offPop) p.b p.w t.mem x = popcountEntry p.b x)
    (hsel : ∀ x < p.powB, ∀ rk < p.b, readPacked (p.base + p.offSel) p.b p.w t.mem (x * p.b + rk) =
      if rk < rankAt x (seenBits p.b x k) then select1Entry p.b x rk else p.b)
    (hcnt1 : cnt1 = rankAt (k / p.b) (k % p.b) + if (k / p.b).testBit (k % p.b) then 1 else 0)
    (hmem1 : mem1 = if (k / p.b).testBit (k % p.b) then
      writePacked (p.base + p.offSel) p.b p.w t.mem
        ((k / p.b) * p.b + rankAt (k / p.b) (k % p.b)) (k % p.b) else t.mem) :
    Memory.FramedTriple p.w ⟨mem1, t.frontier⟩
      (if k % p.b + 1 = p.b then
        writePackedGenProg ((((p.base, p.offPop), (p.b, p.w)), k / p.b), cnt1) >>=
          fun _ => pure (k + 1, cnt1)
       else pure (k + 1, cnt1))
      4 (p.popRegion ∪ p.selRegion) (popSelInv p s₀ (k + 1)) := by
  subst cnt1
  have ha := valid_arith hv
  have hx0 : k / p.b < p.powB := Nat.div_lt_of_lt_mul (Nat.mul_comm p.b p.powB ▸ hk)
  have hpost := initPopSel_step_post hv hk htfr htwf hpop hsel
  by_cases hbm : k % p.b + 1 = p.b
  · simp only [hbm, ↓reduceIte]
    have hwf1 : Memory.WellFormed p.w ⟨mem1, t.frontier⟩ := ⟨htwf.frontier_fits, fun a => by
      rw [hmem1]
      split_ifs
      · exact writePacked_lt_two_pow ha.2.2.1 htwf.mem_fits _ _ a
      · exact htwf.mem_fits a⟩
    have h2 := framedTriple_writePackedGen (S := p.popRegion ∪ p.selRegion) ha.2.1 ha.2.2.1
      hx0 hwf1 (htfr ▸ hv.pop_in_bounds) Set.subset_union_left
      (val := rankAt (k / p.b) (k % p.b) + if (k / p.b).testBit (k % p.b) then 1 else 0)
    exact Memory.FramedTriple.call_eq h2 Set.Subset.rfl (c₂ := 0) (by
      framed_triple
      simpa [hmem1, hbm] using hpost)
  · simp only [ite_eq_right_iff.mpr fun h => absurd h hbm]
    exact (by
      framed_triple
      simpa [hmem1, hbm] using hpost :
        Memory.FramedTriple p.w ⟨mem1, t.frontier⟩ _ 0 (p.popRegion ∪ p.selRegion) _).mono
      (Nat.zero_le 4) fun _ _ => id

private theorem initPopSel_step_iter_ft {p : FRTablesParams} {s₀ : Memory.State}
    (hv : p.Valid s₀.frontier) {k : ℕ} (hk : k < p.powB * p.b) {st : ℕ × ℕ} {t : Memory.State}
    (hinv : popSelInv p s₀ k st t) :
    (p.w = p.w ∧ p.Valid t.frontier) ∧
      Memory.FramedTriple p.w t (initPopSelStepGenProg (p, st)) 9 (p.popRegion ∪ p.selRegion)
        fun st' t' => popSelInv p s₀ (k + 1) st' t' := by
  have ha := valid_arith hv
  have hb := ha.1
  rcases hinv with ⟨hst, htfr, htwf, hacc, hpop, hsel'⟩
  rcases st with ⟨s1, acc⟩
  dsimp only at hst hacc
  subst s1
  set x0 := k / p.b
  set bit := k % p.b
  have hx0 : x0 < p.powB := Nat.div_lt_of_lt_mul (Nat.mul_comm p.b p.powB ▸ hk)
  have hbit : bit < p.b := Nat.mod_lt _ hb
  have hcnt0_eq : (if bit = 0 then 0 else acc) = rankAt x0 bit := by
    split_ifs with h0
    · simp [h0, rankAt]
    · exact hacc h0
  set cnt0 := rankAt x0 bit
  have hcnt0_lt : x0.testBit bit = true → cnt0 < p.b := fun ht =>
    (rankAt_lt_popcount_of_testBit (hv.powB_eq ▸ hx0) hbit ht).trans_le (popcountEntry_le p.b x0)
  refine ⟨⟨rfl, htfr ▸ hv⟩, ?_⟩
  unfold initPopSelStepGenProg
  dsimp only
  have hrd : Memory.FramedTriple p.w t (Memory.read p.base) 1 (p.popRegion ∪ p.selRegion)
      fun r t' => r = t.mem p.base ∧ t' = t := by
    framed_triple
  refine (Memory.FramedTriple.call_eq hrd Set.Subset.rfl (c₂ := 8) ?_).mono
    (by omega) fun _ _ => id
  refine pure_bind_ft ?_
  simp only [hk, ↓reduceIte]
  repeat' apply pure_bind_ft
  rw [hcnt0_eq]
  by_cases htb : (k / p.b).testBit (k % p.b)
  · have hc := hcnt0_lt htb
    simp only [isSet_eq_ite, htb, ↓reduceIte, hc]
    refine pure_bind_ft ?_
    have h1 := framedTriple_writePackedGen (S := p.popRegion ∪ p.selRegion) ha.2.1 ha.2.2.1
      (idx_mul_add_lt hx0 hc) htwf (htfr ▸ hv.sel_in_bounds) Set.subset_union_right
      (val := bit)
    refine Memory.FramedTriple.call_eq h1 Set.Subset.rfl (c₂ := 4) ?_
    refine pure_bind_ft ?_
    exact initPopSel_afterCnt_ft hv hk htfr htwf hpop hsel'
      (by simp [cnt0, x0, bit, htb]) (by simp [x0, bit, cnt0, htb])
  · have hbf : (k / p.b).testBit (k % p.b) = false := Bool.eq_false_iff.mpr htb
    have his0 : (((k / p.b) >>> (k % p.b)) &&& 1) = 0 := by
      rw [isSet_eq_ite, hbf]
      rfl
    simp only [his0, ↓reduceIte, zero_ne_one]
    refine pure_bind_ft ?_
    have hAfter := initPopSel_afterCnt_ft hv hk htfr htwf hpop hsel'
      (cnt1 := cnt0) (mem1 := t.mem) (by simp [cnt0, x0, bit, hbf]) (by simp [hbf])
    exact Memory.FramedTriple.mono (c' := 8) hAfter (by decide) fun _ _ => id

private theorem initPopSel_framedTriple (p : FRTablesParams) (s₀ : Memory.State)
    (hwf : Memory.WellFormed p.w s₀) (hv : p.Valid s₀.frontier)
    (hsel : ∀ i < p.powB * p.b, readPacked (p.base + p.offSel) p.b p.w s₀.mem i = p.b) :
    iterationSafe initPopSelStepGenProg
        (fun w' x s' => x.1.w = w' ∧ x.1.Valid s'.frontier) p.w p (p.powB * p.b) (0, 0) s₀ ∧
      Memory.FramedTriple p.w s₀ (initPopSelIterGenProg ((p, (0, 0)), p.powB * p.b))
        (9 * (p.powB * p.b)) (p.popRegion ∪ p.selRegion) fun _ t =>
          t.frontier = s₀.frontier ∧
          Memory.WellFormed p.w t ∧
          (∀ x < p.powB, readPacked (p.base + p.offPop) p.b p.w t.mem x = popcountEntry p.b x) ∧
          (∀ x < p.powB, ∀ k < p.b,
            readPacked (p.base + p.offSel) p.b p.w t.mem (x * p.b + k) = select1Entry p.b x k) := by
  have hb := (valid_arith hv).1
  refine Memory.FramedTriple.iterate (popSelInv p s₀)
    ⟨rfl, rfl, hwf, fun h => absurd (Nat.zero_mod _) h, fun _ h => by simp at h,
      fun x hx rk hrk => by simpa [seenBits_zero, rankAt] using hsel _ (idx_mul_add_lt hx hrk)⟩
    (fun _ hk _ _ hinv _ => initPopSel_step_iter_ft hv hk hinv)
    fun _ _ ⟨_, htfr, htwf, _, hpop, hsel'⟩ _ => ?_
  rw [Nat.mul_div_cancel _ hb] at hpop
  refine ⟨htfr, htwf, hpop, fun x hx k hk => ?_⟩
  rw [hsel' x hx k hk, seenBits_full (Nat.succ_mul x p.b ▸ Nat.mul_le_mul_right _ hx),
    rankAt_eq_popcountEntry (hv.powB_eq ▸ hx)]
  split_ifs with hlt
  · rfl
  · exact (select1Entry_eq_of_ge_popcount (not_lt.mp hlt)).symm

private def partialFindKick (b word bS thr m : ℕ) : ℕ :=
  if bS = 0 then b
  else ((List.range (min m bS)).find? (findKickPred b word bS thr)).getD b

private theorem partialFindKick_le {b : ℕ} (word bS thr m : ℕ) (hbS : bS ≤ b) :
    partialFindKick b word bS thr m ≤ b := by
  unfold partialFindKick
  split_ifs with h0
  · exact le_rfl
  · cases hf : (List.range (min m bS)).find? (findKickPred b word bS thr) with
    | none => simp
    | some r => exact ((List.mem_range.mp (List.mem_of_find?_eq_some hf)).le.trans
        (Nat.min_le_right _ _)).trans hbS

private theorem partialFindKick_full {b : ℕ} (word bS thr : ℕ) (hbS : bS ≤ b) :
    partialFindKick b word bS thr b = findKickPure b word bS thr := by
  unfold partialFindKick findKickPure
  rw [Nat.min_eq_right hbS]

private theorem partialFindKick_step {b : ℕ} (word bS thr m : ℕ) (hbS : bS ≤ b) :
    partialFindKick b word bS thr (m + 1) =
      if m < bS ∧ partialFindKick b word bS thr m = b then
        if findKickPred b word bS thr m then m else b
      else partialFindKick b word bS thr m := by
  unfold partialFindKick
  by_cases h0 : bS = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    by_cases hm : m < bS
    · rw [Nat.min_eq_left hm.le, Nat.min_eq_left hm, List.range_succ, List.find?_append]
      cases hf : (List.range m).find? (findKickPred b word bS thr) with
      | none =>
        simp only [Option.none_or, hm, true_and, Option.getD_none, ↓reduceIte, List.find?_cons]
        cases findKickPred b word bS thr m <;> simp
      | some r =>
        have hr : r < m := List.mem_range.mp (List.mem_of_find?_eq_some hf)
        have hne : r ≠ b := by omega
        simp [hm, hne]
    · simp [hm, Nat.min_eq_right (not_lt.mp hm), Nat.min_eq_right (by omega : bS ≤ m + 1)]

private theorem probeFindKick_framedTriple {p : FRTablesParams} {s : Memory.State}
    {word bS thr r : ℕ} (hv : p.Valid s.frontier)
    (hsel : ∀ x < p.powB, ∀ k < p.b,
      readPacked (p.base + p.offSel) p.b p.w s.mem (x * p.b + k) = select1Entry p.b x k)
    (hwd : word < p.powBHalf) (hbS : bS < p.b) (hr : r < bS) :
    Memory.FramedTriple p.w s (probeFindKickStepProg (((p, word), (bS, thr)), r)) 6 ∅
      fun res t => t = s ∧ res = if findKickPred p.b word bS thr r then 1 else 0 := by
  have ha := valid_arith hv
  have hbd := probe_step_bounds hv hwd hbS hr
  have hpBh_le : p.powBHalf ≤ p.powB := by
    rw [hv.powBHalf_eq, hv.powB_eq]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have hwd_pow : word < p.powB := hwd.trans_le hpBh_le
  have hrSel : ∀ k < p.b,
      Memory.FramedTriple p.w s
        (readPackedGenProg (((p.base, p.offSel), (p.b, p.w)), word * p.b + k)) 2 ∅
        fun res t => res = select1Entry p.b word k ∧ t = s := fun k hk => by
    have hft := framedTriple_readPackedGen ha.2.1 (idx_mul_add_lt hwd_pow hk) hv.sel_in_bounds
    exact hft.mono (Q' := fun res t => res = select1Entry p.b word k ∧ t = s) le_rfl
      fun _ _ ⟨hrd, ht⟩ => ⟨hrd.trans (hsel word hwd_pow k hk), ht⟩
  have hL := hrSel (bS - 1) (by omega)
  have hC := hrSel r (hr.trans hbS)
  have hshl : ∀ n, (1 <<< n) = 2 ^ n := fun n => by rw [Nat.shiftLeft_eq, one_mul]
  unfold probeFindKickStepProg
  refine Memory.FramedTriple.call_eq hL (Set.empty_subset _) (c₂ := 4) ?_
  by_cases hr0 : r = 0
  · simp only [hr0, ↓reduceIte]
    refine pure_bind_ft ?_
    refine Memory.FramedTriple.mono (c' := 4)
      (Memory.FramedTriple.call_eq (hr0 ▸ hC) (Set.empty_subset _) (c₂ := 0) ?_)
      (by decide) fun _ _ => id
    framed_triple [hshl]
    all_goals simp_all [findKickPred, extractSubChunkEntry]
  · simp only [hr0, ↓reduceIte]
    refine Memory.FramedTriple.call_eq (hrSel (r - 1) (by omega)) (Set.empty_subset _) (c₂ := 2) ?_
    refine pure_bind_ft ?_
    refine Memory.FramedTriple.call_eq hC (Set.empty_subset _) (c₂ := 0) ?_
    framed_triple [hshl]
    all_goals simp_all [findKickPred, extractSubChunkEntry]

private def findKickInv (p : FRTablesParams) (s₀ : Memory.State) (k : ℕ) (st : ℕ × ℕ)
    (t : Memory.State) : Prop :=
  st.1 = k ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed p.w t ∧
    (k % p.b ≠ 0 →
      let q0 := k / p.b
      let thr := q0 % p.b
      let q1 := q0 / p.b
      st.2 = partialFindKick p.b (q1 / p.b) (q1 % p.b) thr (k % p.b)) ∧
    (∀ q < k / p.b,
      readPacked (p.base + p.offKick) p.b p.w t.mem q =
        findKickPure p.b ((q / p.b) / p.b) ((q / p.b) % p.b) (q % p.b))

private theorem initFindKick_step_post {p : FRTablesParams} {s₀ t : Memory.State} {k : ℕ}
    (hv : p.Valid s₀.frontier) (hk : k < p.powBHalf * p.b * p.b * p.b)
    (htfr : t.frontier = s₀.frontier) (htwf : Memory.WellFormed p.w t)
    (hkick : ∀ q < k / p.b, readPacked (p.base + p.offKick) p.b p.w t.mem q =
      findKickPure p.b ((q / p.b) / p.b) ((q / p.b) % p.b) (q % p.b)) :
    let r := k % p.b
    let q0 := k / p.b
    let thr := q0 % p.b
    let q1 := q0 / p.b
    let bS := q1 % p.b
    let word := q1 / p.b
    let nxt := partialFindKick p.b word bS thr (r + 1)
    let mem' := if r + 1 = p.b then
        writePacked (p.base + p.offKick) p.b p.w t.mem q0 nxt else t.mem
    findKickInv p s₀ (k + 1) (k + 1, nxt) ⟨mem', t.frontier⟩ := by
  intro r q0 thr q1 bS word nxt mem'
  have ha := valid_arith hv
  have hb := ha.1
  have hw := ha.2.1
  have hbw := ha.2.2.1
  have hs := findKick_step_bounds hv hk
  have hle : nxt ≤ p.b := partialFindKick_le _ _ _ _ hs.2.2.le
  have hwf' : Memory.WellFormed p.w ⟨mem', t.frontier⟩ := ⟨htfr ▸ htwf.frontier_fits, fun a => by
    dsimp only [mem']
    split_ifs
    · exact writePacked_lt_two_pow hbw htwf.mem_fits _ _ a
    · exact htwf.mem_fits a⟩
  refine ⟨rfl, htfr, hwf', fun hm => ?_, fun q hq => ?_⟩
  · by_cases hfin : r + 1 = p.b
    · exact absurd ((mod_add_one_eq_zero_iff hb).mp hfin) hm
    · rw [mod_add_one_of_mod_ne hb hfin, div_add_one_of_mod_ne hb hfin]
  · by_cases hfin : r + 1 = p.b
    · simp only [mem', hfin, ↓reduceIte]
      rw [div_add_one_of_mod_eq hb hfin] at hq
      rcases eq_or_ne q q0 with rfl | hne
      · rw [readPacked_writePacked_self (p.base + p.offKick) p.b p.w t.mem q0
          (hle.trans_lt Nat.lt_two_pow_self)]
        dsimp only [nxt]
        rw [hfin, partialFindKick_full _ _ _ hs.2.2.le]
      · rw [readPacked_writePacked_of_ne hw t.mem hne nxt]
        exact hkick q (by omega)
    · simp only [mem', ite_eq_right_iff.mpr fun h => absurd h hfin]
      rw [div_add_one_of_mod_ne hb hfin] at hq
      exact hkick q hq

private theorem sel_preserved_in_kick {p : FRTablesParams} {s₀ t : Memory.State}
    (hv : p.Valid s₀.frontier) (htfr : t.frontier = s₀.frontier)
    (hmod : Memory.Modifies p.kickRegion s₀ t)
    (hsel : ∀ x < p.powB, ∀ k' < p.b,
      readPacked (p.base + p.offSel) p.b p.w s₀.mem (x * p.b + k') = select1Entry p.b x k') :
    ∀ x < p.powB, ∀ k' < p.b,
      readPacked (p.base + p.offSel) p.b p.w t.mem (x * p.b + k') = select1Entry p.b x k' := by
  intro x hx k' hk'
  rw [← hsel x hx k' hk']
  refine readPacked_congr (valid_arith hv).2.1 (fun a haSel => hmod.mem_eq_of_not_mem (htfr ▸ (by
    have haS := hv.sel_in_bounds
    omega)) fun haK => ?_) (idx_mul_add_lt hx hk')
  simp only [FRTablesParams.kickRegion, Set.mem_Ico] at haK
  rcases hv.disj_sel_kick with hd | hd <;> omega

private theorem initFindKick_done {p : FRTablesParams} {t : Memory.State}
    (hb : 0 < p.b) (hkick : ∀ q < (p.powBHalf * p.b * p.b * p.b) / p.b,
      readPacked (p.base + p.offKick) p.b p.w t.mem q =
        findKickPure p.b ((q / p.b) / p.b) ((q / p.b) % p.b) (q % p.b)) :
    ∀ word < p.powBHalf, ∀ bS < p.b, ∀ thr < p.b,
      readPacked (p.base + p.offKick) p.b p.w t.mem ((word * p.b + bS) * p.b + thr) =
        findKickPure p.b word bS thr := by
  rw [Nat.mul_div_cancel _ hb] at hkick
  intro word hwd bS hbS thr hthr
  rw [hkick _ (idx_mul_add_lt (idx_mul_add_lt hwd hbS) hthr)]
  have hm1 : ∀ x y, y < p.b → (x * p.b + y) / p.b = x ∧ (x * p.b + y) % p.b = y :=
    fun x y hy => ⟨by
      rw [Nat.mul_comm _ p.b, Nat.mul_add_div hb, Nat.div_eq_of_lt hy, Nat.add_zero],
      by
        rw [Nat.mul_comm _ p.b, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hy]⟩
  rw [(hm1 (word * p.b + bS) thr hthr).1, (hm1 (word * p.b + bS) thr hthr).2,
    (hm1 word bS hbS).1, (hm1 word bS hbS).2]

private theorem initFindKick_afterNxt_ft {p : FRTablesParams} {s₀ t : Memory.State} {k nxt : ℕ}
    (hv : p.Valid s₀.frontier) (hk : k < p.powBHalf * p.b * p.b * p.b)
    (htfr : t.frontier = s₀.frontier) (htwf : Memory.WellFormed p.w t)
    (hkick : ∀ q < k / p.b, readPacked (p.base + p.offKick) p.b p.w t.mem q =
      findKickPure p.b ((q / p.b) / p.b) ((q / p.b) % p.b) (q % p.b))
    (hnxt : nxt = partialFindKick p.b (((k / p.b) / p.b) / p.b) (((k / p.b) / p.b) % p.b)
      ((k / p.b) % p.b) (k % p.b + 1)) :
    Memory.FramedTriple p.w t
      (if k % p.b + 1 = p.b then
        writePackedGenProg ((((p.base, p.offKick), (p.b, p.w)), k / p.b), nxt) >>=
          fun _ => pure (k + 1, nxt)
       else pure (k + 1, nxt))
      4 p.kickRegion (findKickInv p s₀ (k + 1)) := by
  have ha := valid_arith hv
  have hs := findKick_step_bounds hv hk
  have hpost := initFindKick_step_post hv hk htfr htwf hkick
  by_cases hbm : k % p.b + 1 = p.b
  · simp only [hbm, ↓reduceIte]
    have hwr := framedTriple_writePackedGen (S := p.kickRegion) ha.2.1 ha.2.2.1 hs.1 htwf
      (htfr ▸ hv.kick_in_bounds) Set.Subset.rfl (val := nxt)
    exact Memory.FramedTriple.call_eq hwr Set.Subset.rfl (c₂ := 0) (by
      framed_triple
      simpa [hbm, hnxt] using hpost)
  · simp only [ite_eq_right_iff.mpr fun h => absurd h hbm]
    exact (by
      framed_triple
      simpa [hbm, hnxt] using hpost :
        Memory.FramedTriple p.w t _ 0 p.kickRegion _).mono (Nat.zero_le 4) fun _ _ => id

private theorem initFindKick_step_ft {p : FRTablesParams} {s₀ t : Memory.State} {k found : ℕ}
    (hv : p.Valid s₀.frontier) (hk : k < p.powBHalf * p.b * p.b * p.b)
    (htfr : t.frontier = s₀.frontier) (htwf : Memory.WellFormed p.w t)
    (hsel : ∀ x < p.powB, ∀ k' < p.b,
      readPacked (p.base + p.offSel) p.b p.w t.mem (x * p.b + k') = select1Entry p.b x k')
    (hacc : k % p.b ≠ 0 → found = partialFindKick p.b
      (((k / p.b) / p.b) / p.b) (((k / p.b) / p.b) % p.b) ((k / p.b) % p.b) (k % p.b))
    (hkick : ∀ q < k / p.b, readPacked (p.base + p.offKick) p.b p.w t.mem q =
      findKickPure p.b ((q / p.b) / p.b) ((q / p.b) % p.b) (q % p.b)) :
    Memory.FramedTriple p.w t (initFindKickStepGenProg (p, (k, found))) 11 p.kickRegion
      (findKickInv p s₀ (k + 1)) := by
  have hs := findKick_step_bounds hv hk
  have hcur : (if k % p.b = 0 then p.b else found) = partialFindKick p.b
      (((k / p.b) / p.b) / p.b) (((k / p.b) / p.b) % p.b) ((k / p.b) % p.b) (k % p.b) := by
    split_ifs with hr0
    · rw [hr0]
      unfold partialFindKick
      split_ifs <;> simp
    · exact hacc hr0
  have hstep_eq := partialFindKick_step (((k / p.b) / p.b) / p.b) (((k / p.b) / p.b) % p.b)
    ((k / p.b) % p.b) (k % p.b) hs.2.2.le
  unfold initFindKickStepGenProg
  dsimp only
  have hrd : Memory.FramedTriple p.w t (Memory.read p.base) 1 p.kickRegion fun res t' =>
      res = t.mem p.base ∧ t' = t := by
    framed_triple
    exact (valid_arith (htfr ▸ hv)).2.2.2.1
  refine Memory.FramedTriple.call_eq hrd Set.Subset.rfl (c₂ := 10) ?_
  refine pure_bind_ft ?_
  simp only [hk, ↓reduceIte]
  repeat' apply pure_bind_ft
  by_cases hr : k % p.b < ((k / p.b) / p.b) % p.b
  · simp only [hr, ↓reduceIte]
    by_cases hc : partialFindKick p.b (((k / p.b) / p.b) / p.b) (((k / p.b) / p.b) % p.b)
        ((k / p.b) % p.b) (k % p.b) = p.b
    · simp only [hcur, hc, ↓reduceIte]
      have hpr := (probeFindKick_framedTriple (thr := (k / p.b) % p.b) (htfr ▸ hv) hsel
        hs.2.1 hs.2.2 hr).mono (Q' := fun res t' => res = (if findKickPred p.b
          (((k / p.b) / p.b) / p.b) (((k / p.b) / p.b) % p.b) ((k / p.b) % p.b)
            (k % p.b) then 1 else 0) ∧ t' = t) le_rfl fun _ _ h => ⟨h.2, h.1⟩
      refine Memory.FramedTriple.call_eq hpr (Set.empty_subset _) (c₂ := 4) ?_
      by_cases hp : findKickPred p.b (((k / p.b) / p.b) / p.b) (((k / p.b) / p.b) % p.b)
          ((k / p.b) % p.b) (k % p.b) = true
      · simp only [hp, ↓reduceIte]
        refine pure_bind_ft ?_
        exact initFindKick_afterNxt_ft hv hk htfr htwf hkick
          (by simpa [hr, hc, hp] using hstep_eq.symm)
      · have hpf := Bool.eq_false_iff.mpr hp
        simp only [hpf, ↓reduceIte, zero_ne_one, Bool.false_eq_true]
        refine pure_bind_ft ?_
        exact initFindKick_afterNxt_ft hv hk htfr htwf hkick
          (by simpa [hr, hc, hpf] using hstep_eq.symm)
    · simp only [hcur, ite_eq_right_iff.mpr fun h => absurd h hc]
      refine pure_bind_ft ?_
      exact (initFindKick_afterNxt_ft hv hk htfr htwf hkick
        (by simpa [hr, hc] using hstep_eq.symm)).mono (Nat.le_add_left 4 6) fun _ _ => id
  · simp only [hcur, ite_eq_right_iff.mpr fun h => absurd h hr]
    refine pure_bind_ft ?_
    exact (initFindKick_afterNxt_ft hv hk htfr htwf hkick
      (by simpa [hr] using hstep_eq.symm)).mono (Nat.le_add_left 4 6) fun _ _ => id

private theorem initFindKick_framedTriple (p : FRTablesParams) (s₀ : Memory.State)
    (hwf : Memory.WellFormed p.w s₀) (hv : p.Valid s₀.frontier)
    (hsel : ∀ x < p.powB, ∀ k < p.b,
      readPacked (p.base + p.offSel) p.b p.w s₀.mem (x * p.b + k) = select1Entry p.b x k) :
    iterationSafe initFindKickStepGenProg
        (fun w' x s' => x.1.w = w' ∧ x.1.Valid s'.frontier) p.w p
        (p.powBHalf * p.b * p.b * p.b) (0, p.b) s₀ ∧
      Memory.FramedTriple p.w s₀
        (initFindKickIterGenProg ((p, (0, p.b)), p.powBHalf * p.b * p.b * p.b))
        (11 * (p.powBHalf * p.b * p.b * p.b)) p.kickRegion fun _ t =>
          t.frontier = s₀.frontier ∧
          Memory.WellFormed p.w t ∧
          ∀ word < p.powBHalf, ∀ bS < p.b, ∀ thr < p.b,
            readPacked (p.base + p.offKick) p.b p.w t.mem ((word * p.b + bS) * p.b + thr) =
              findKickPure p.b word bS thr := by
  have hb := (valid_arith hv).1
  refine Memory.FramedTriple.iterate (findKickInv p s₀)
    ⟨rfl, rfl, hwf, fun h => absurd (Nat.zero_mod _) h, fun _ h => by simp at h⟩
    (fun k hk st t ⟨hst, htfr, htwf, hacc, hkick⟩ hm => ?_)
    fun _ _ ⟨_, htfr, htwf, _, hkick⟩ _ => ⟨htfr, htwf, initFindKick_done hb hkick⟩
  rcases st with ⟨s1, found⟩
  dsimp only at hst hacc
  subst s1
  exact ⟨⟨rfl, htfr ▸ hv⟩,
    initFindKick_step_ft hv hk htfr htwf (sel_preserved_in_kick hv htfr hm hsel) hacc hkick⟩

/-- Frontier-bounded `RealizesBounded .exact` certificate for `initFRTablesGenProg`. -/
theorem realizesBounded_initFRTablesGen :
    RealizesBounded .exact initFRTablesGenProg frTablesParamsWords
      (WordEncoding.encode (α := Unit))
      (fun w p s => p.w = w ∧ p.Valid s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_fillSelectIter, realizesBounded_initPopSelIter,
    realizesBounded_initFindKickIter]
  all_goals (
    obtain ⟨hwEq, hv⟩ := h
    subst hwEq
    obtain ⟨hb, hw, _, _, hpB, hpK⟩ := valid_arith hv
    have hfr : Fits d.w s.frontier := hmem.frontier_fits
    have hfr_lt : s.frontier < 2 ^ d.w := hfr
    have hpB_w : d.powB < 2 ^ d.w := (Nat.le_mul_of_pos_right _ hb).trans_lt hpB
    have hpK3_w : d.powBHalf * d.b * d.b < 2 ^ d.w :=
      (Nat.le_mul_of_pos_right _ hb).trans_lt hpK
    have hpK2_w : d.powBHalf * d.b < 2 ^ d.w :=
      (Nat.le_mul_of_pos_right _ hb).trans_lt hpK3_w
    have hpBh_w : d.powBHalf < 2 ^ d.w :=
      (Nat.le_mul_of_pos_right _ hb).trans_lt hpK2_w
    have hbw_lt : d.b < 2 ^ d.w :=
      (@Nat.lt_two_pow_self d.b).trans (Nat.pow_lt_pow_right Nat.one_lt_two (by
        have := hv.four_b_lt_w
        omega))
    try dsimp only [Fits])
  all_goals first
    | omega
    | exact (fillSelect_framedTriple d s hmem hv).1
    | (have h1 := fillSelect_framedTriple d s hmem hv
       have h2 := initPopSel_framedTriple d _ h1.2.post.2.1 (h1.2.post.1 ▸ hv) h1.2.post.2.2
       simpa only [clientState_width d.w] using h2.1)
    | (have h1 := fillSelect_framedTriple d s hmem hv
       have h2 := initPopSel_framedTriple d _ h1.2.post.2.1 (h1.2.post.1 ▸ hv) h1.2.post.2.2
       have hfr2 := h2.2.post.1.trans h1.2.post.1
       have h3 := initFindKick_framedTriple d _ h2.2.post.2.1 (hfr2 ▸ hv) h2.2.post.2.2.2
       simpa only [clientState_width d.w] using h3.1)

/-- `Memory.FramedTriple` specification for `initFRTablesGenProg`: initializes `FRTablesRep` in
`p.allRegion` within `14 * (p.powB * p.b) + 11 * (p.powBHalf * p.b * p.b * p.b)` charges. -/
theorem framedTriple_initFRTablesGen (p : FRTablesParams) (s₀ : Memory.State)
    (hwf : Memory.WellFormed p.w s₀) (hv : p.Valid s₀.frontier) :
    Memory.FramedTriple p.w s₀ (initFRTablesGenProg p)
      (14 * (p.powB * p.b) + 11 * (p.powBHalf * p.b * p.b * p.b)) p.allRegion fun _ t =>
        t.frontier = s₀.frontier ∧ Memory.WellFormed p.w t ∧ FRTablesRep p t.mem := by
  have ha := valid_arith hv
  obtain ⟨_, t₁, _, _, h1e, _, hfr1, hwf1, hsel1⟩ :=
    (fillSelect_framedTriple p s₀ hwf hv).2.exists_eq
  obtain ⟨_, t₂, _, _, h2e, _, hfr2, hwf2, hpop2, hsel2⟩ :=
    (initPopSel_framedTriple p t₁ hwf1 (hfr1 ▸ hv) hsel1).2.exists_eq
  obtain ⟨_, t₃, _, _, h3e, hmod3, hfr3, hwf3, hkick3⟩ :=
    (initFindKick_framedTriple p t₂ hwf2 (hfr2 ▸ hfr1 ▸ hv) hsel2).2.exists_eq
  have hdisjPK : Disjoint p.popRegion p.kickRegion := Set.disjoint_left.mpr fun a haP haK => by
    simp only [FRTablesParams.popRegion, FRTablesParams.kickRegion, Set.mem_Ico] at haP haK
    rcases hv.disj_pop_kick with hd | hd <;> omega
  have hdisjSK : Disjoint p.selRegion p.kickRegion := Set.disjoint_left.mpr fun a haS haK => by
    simp only [FRTablesParams.selRegion, FRTablesParams.kickRegion, Set.mem_Ico] at haS haK
    rcases hv.disj_sel_kick with hd | hd <;> omega
  have hQ : t₃.frontier = s₀.frontier ∧ Memory.WellFormed p.w t₃ ∧ FRTablesRep p t₃.mem := by
    refine ⟨hfr3.trans (hfr2.trans hfr1), hwf3, ?_, ?_, hkick3⟩
    · intro x hx
      rw [← hpop2 x hx]
      exact readPacked_congr ha.2.1 (fun a haP =>
        hmod3.mem_eq_of_not_mem (by
          rw [hfr2, hfr1]
          have := hv.pop_in_bounds
          omega) (Set.disjoint_left.mp hdisjPK haP)) hx
    · intro x hx k hk
      rw [← hsel2 x hx k hk]
      exact readPacked_congr ha.2.1 (fun a haS =>
        hmod3.mem_eq_of_not_mem (by
          rw [hfr2, hfr1]
          have := hv.sel_in_bounds
          omega) (Set.disjoint_left.mp hdisjSK haS)) (idx_mul_add_lt hx hk)
  have hStep3 : Memory.FramedTriple p.w t₂
      (pure (p.powBHalf * p.b * p.b * p.b) >>= fun limKick =>
        initFindKickIterGenProg ((p, (0, p.b)), limKick) >>= fun _ => pure ())
      (11 * (p.powBHalf * p.b * p.b * p.b)) p.allRegion
      fun _ t => t.frontier = s₀.frontier ∧ Memory.WellFormed p.w t ∧ FRTablesRep p t.mem :=
    pure_bind_ft (Memory.FramedTriple.call_eq h3e Set.subset_union_right (c₂ := 0) (by
      framed_triple))
  have hStep2 : Memory.FramedTriple p.w t₁
      (initPopSelIterGenProg ((p, (0, 0)), p.powB * p.b) >>= fun _ =>
        pure (p.powBHalf * p.b * p.b * p.b) >>= fun limKick =>
          initFindKickIterGenProg ((p, (0, p.b)), limKick) >>= fun _ => pure ())
      (9 * (p.powB * p.b) + 11 * (p.powBHalf * p.b * p.b * p.b)) p.allRegion
      fun _ t => t.frontier = s₀.frontier ∧ Memory.WellFormed p.w t ∧ FRTablesRep p t.mem :=
    Memory.FramedTriple.call_eq h2e Set.subset_union_left hStep3
  unfold initFRTablesGenProg
  refine pure_bind_ft ?_
  exact (Memory.FramedTriple.call_eq h1e (Set.subset_union_right.trans Set.subset_union_left)
    hStep2).mono (le_of_eq (by omega)) fun _ _ => id

/-! ## Section 4: `O(1)` Four-Russians Query Programs and `nibbleSizeGenProg` -/

/-- `O(1)` lookup of `popcountEntry p.b x` in `popcountTab`. -/
def lookupPopcountProg : FRTablesParams × ℕ → Memory.Prog ℕ
  | (p, x) => readPackedGenProg (((p.base, p.offPop), (p.b, p.w)), x)

/-- `O(1)` lookup of `select1Entry p.b x k` in `select1Tab`. -/
def lookupSelect1Prog : FRTablesParams × (ℕ × ℕ) → Memory.Prog ℕ
  | (p, (x, k)) => readPackedGenProg (((p.base, p.offSel), (p.b, p.w)), x * p.b + k)

/-- `O(1)` lookup of the least `0`-bit in `[0, len)` (`len ≤ p.b`) of `x` (`p.b` if all `1`). -/
def lookupFirstZeroSliceProg : FRTablesParams × (ℕ × ℕ) → Memory.Prog ℕ
  | (p, (x, len)) => do
    let mask ← pure ((1 <<< len) - 1)
    let masked ← pure (x &&& mask)
    let inv ← pure (masked ^^^ mask)
    lookupSelect1Prog (p, (inv, 0))

/-- `O(1)` lookup of `findKickPure p.b word bS thr` in `findKickTab`. -/
def lookupFindKickProg : FRTablesParams × (ℕ × (ℕ × ℕ)) → Memory.Prog ℕ
  | (p, (word, (bS, thr))) =>
    readPackedGenProg (((p.base, p.offKick), (p.b, p.w)), (word * p.b + bS) * p.b + thr)

/-- `O(1)` Word-RAM computation of `nibbleSize v` for `v < 2 ^ (4 * p.b)` via 4-limb split and
`popcountTab` + `select1Tab`. -/
def nibbleSizeGenProg : FRTablesParams × ℕ → Memory.Prog ℕ
  | (p, v) => do
    if v = 0 then
      pure 0
    else
      let mask ← pure ((1 <<< p.b) - 1)
      let b2 ← pure (2 * p.b)
      let b3 ← pure (3 * p.b)
      let v0 ← pure (v &&& mask)
      let v1 ← pure ((v >>> p.b) &&& mask)
      let v2 ← pure ((v >>> b2) &&& mask)
      let v3 ← pure ((v >>> b3) &&& mask)
      let topPair ←
        if v3 = 0 then
          if v2 = 0 then
            if v1 = 0 then pure (0, v0)
            else pure (p.b, v1)
          else pure (b2, v2)
        else pure (b3, v3)
      let cnt ← lookupPopcountProg (p, topPair.2)
      if cnt = 0 then
        pure 0
      else
        let cSub ← pure (cnt - 1)
        if cSub < p.b then
          let bitPos ← lookupSelect1Prog (p, (topPair.2, cSub))
          if bitPos < p.b then
            let lg ← pure (topPair.1 + bitPos)
            pure (lg / 4 + 1)
          else pure 0
        else pure 0

/-- Frontier-bounded `RealizesBounded .exact` certificate for `lookupPopcountProg`. -/
theorem realizesBounded_lookupPopcount :
    RealizesBounded .exact lookupPopcountProg
      (appendWords frTablesParamsWords wordWords) (WordEncoding.encode (α := ℕ))
      (fun w (p, x) s => p.w = w ∧ p.Valid s.frontier ∧ x < p.powB) (fun _ _ => 0) := by
  realize [realizesBounded_readPackedGen]
  rcases d with ⟨p, x⟩
  obtain ⟨hwEq, hv, hx⟩ := h
  subst hwEq
  obtain ⟨_, hw, hbw, _⟩ := valid_arith hv
  exact ⟨p.powB, rfl, hw, hbw, hx, hmem.frontier_fits.of_le hv.pop_in_bounds⟩

/-- Frontier-bounded `RealizesBounded .exact` certificate for `lookupSelect1Prog`. -/
theorem realizesBounded_lookupSelect1 :
    RealizesBounded .exact lookupSelect1Prog
      (appendWords frTablesParamsWords (WordEncoding.encode (α := ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w (p, x, k) s => p.w = w ∧ p.Valid s.frontier ∧ x < p.powB ∧ k < p.b)
      (fun _ _ => 0) := by
  realize [realizesBounded_readPackedGen]
  all_goals (
    rcases d with ⟨p, x, k⟩
    obtain ⟨hwEq, hv, hx, hk⟩ := h
    subst hwEq
    obtain ⟨_, hw, hbw, _, hpB, _⟩ := valid_arith hv
    have hidx := idx_mul_add_lt hx hk)
  all_goals first
    | exact hidx.trans hpB
    | exact ⟨p.powB * p.b, rfl, hw, hbw, hidx, hmem.frontier_fits.of_le hv.sel_in_bounds⟩

/-- Frontier-bounded `RealizesBounded .exact` certificate for `lookupFirstZeroSliceProg`. -/
theorem realizesBounded_lookupFirstZeroSlice :
    RealizesBounded .exact lookupFirstZeroSliceProg
      (appendWords frTablesParamsWords (WordEncoding.encode (α := ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w (p, _, len) s => p.w = w ∧ p.Valid s.frontier ∧ len ≤ p.b)
      (fun _ _ => 0) := by
  realize [realizesBounded_lookupSelect1]
  all_goals (
    rcases d with ⟨p, x, len⟩
    dsimp only at *
    obtain ⟨hwEq, hv, hlen⟩ := h
    subst hwEq
    obtain ⟨hb, hw, _, _⟩ := valid_arith hv
    have h1l : (1 <<< len) = 2 ^ len := by rw [Nat.shiftLeft_eq, one_mul]
    have h2l_b : 2 ^ len ≤ 2 ^ p.b := Nat.pow_le_pow_right two_pos hlen
    have hbw : p.b < p.w := by
      have := hv.four_b_lt_w
      omega
    have h2b_w : 2 ^ p.b < 2 ^ p.w := Nat.pow_lt_pow_right Nat.one_lt_two hbw
    have h2l_w : (1 <<< len) < 2 ^ p.w := by
      rw [h1l]
      exact h2l_b.trans_lt h2b_w
    have hinv_b : (x &&& (1 <<< len - 1)) ^^^ (1 <<< len - 1) < p.powB := by
      rw [h1l, hv.powB_eq]
      exact (Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt _ _)
        (Nat.sub_lt (Nat.two_pow_pos len) one_pos)).trans_le h2l_b
    have hinv_w : (x &&& (1 <<< len - 1)) ^^^ (1 <<< len - 1) < 2 ^ p.w :=
      hinv_b.trans (hv.powB_eq ▸ h2b_w)
    try unfold Fits)
  all_goals first
    | exact h2l_w
    | (rw [h1l]
       exact Nat.one_le_two_pow)
    | exact hinv_w
    | exact rfl
    | exact hv
    | exact hinv_b
    | exact hb

/-- Frontier-bounded `RealizesBounded .exact` certificate for `lookupFindKickProg`. -/
theorem realizesBounded_lookupFindKick :
    RealizesBounded .exact lookupFindKickProg
      (appendWords frTablesParamsWords (WordEncoding.encode (α := ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ))
      (fun w (p, word, bS, thr) s =>
        p.w = w ∧ p.Valid s.frontier ∧ word < p.powBHalf ∧ bS < p.b ∧ thr < p.b)
      (fun _ _ => 0) := by
  realize [realizesBounded_readPackedGen]
  all_goals (
    rcases d with ⟨p, word, bS, thr⟩
    obtain ⟨hwEq, hv, hwd, hbS, hthr⟩ := h
    subst hwEq
    obtain ⟨hb, hw, hbw, _, _, hpK⟩ := valid_arith hv
    have h1 := idx_mul_add_lt hwd hbS
    have h2 := idx_mul_add_lt h1 hthr
    have hp_le : p.powBHalf * p.b ≤ p.powBHalf * p.b * p.b * p.b := by
      calc p.powBHalf * p.b ≤ p.powBHalf * p.b * p.b := Nat.le_mul_of_pos_right _ hb
        _ ≤ p.powBHalf * p.b * p.b * p.b := Nat.le_mul_of_pos_right _ hb
    have h2_le : p.powBHalf * p.b * p.b ≤ p.powBHalf * p.b * p.b * p.b :=
      Nat.le_mul_of_pos_right _ hb)
  all_goals first
    | exact h1.trans (hp_le.trans_lt hpK)
    | exact h2.trans (h2_le.trans_lt hpK)
    | exact ⟨p.powBHalf * p.b * p.b, rfl, hw, hbw, h2, hmem.frontier_fits.of_le hv.kick_in_bounds⟩

/-- Frontier-bounded `RealizesBounded .exact` certificate for `nibbleSizeGenProg`. -/
theorem realizesBounded_nibbleSizeGen :
    RealizesBounded .exact nibbleSizeGenProg
      (appendWords frTablesParamsWords wordWords) (WordEncoding.encode (α := ℕ))
      (fun w (p, _) s => p.w = w ∧ p.Valid s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_lookupPopcount, realizesBounded_lookupSelect1]
  all_goals (
    rcases d with ⟨p, v⟩
    dsimp only at *
    obtain ⟨hwEq, hv⟩ := h
    subst hwEq
    obtain ⟨hb, hw, _, _⟩ := valid_arith hv
    have h4bw : 4 * p.b < p.w := hv.four_b_lt_w
    have h1b : (1 <<< p.b) = 2 ^ p.b := by rw [Nat.shiftLeft_eq, one_mul]
    have h2b_w : 2 ^ p.b < 2 ^ p.w := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    have hm_b : ∀ x, x &&& (1 <<< p.b - 1) < p.powB := fun x => by
      rw [h1b, hv.powB_eq]
      exact Nat.and_two_pow_sub_one_lt _ _
    have hm_w : ∀ x, x &&& (1 <<< p.b - 1) < 2 ^ p.w := fun x =>
      (hm_b x).trans (hv.powB_eq ▸ h2b_w)
    try unfold Fits)
  all_goals first
    | omega
    | (have hlt : 3 * p.b + p.b < 2 ^ p.w :=
         (by omega : 3 * p.b + p.b ≤ 4 * p.b).trans_lt
           (h4bw.trans (@Nat.lt_two_pow_self p.w))
       omega)
    | (rw [h1b]
       exact Nat.one_le_two_pow)
    | exact hv
    | exact hm_b _

/-- `Memory.FramedTriple` specification for `lookupPopcountProg`. -/
theorem framedTriple_lookupPopcount {p : FRTablesParams} {x : ℕ} {s : Memory.State}
    (hv : p.Valid s.frontier) (hrep : FRTablesRep p s.mem) (hx : x < p.powB) :
    Memory.FramedTriple p.w s (lookupPopcountProg (p, x)) 2 ∅ fun res t =>
      t = s ∧ res = popcountEntry p.b x :=
  (framedTriple_readPackedGen (valid_arith hv).2.1 hx hv.pop_in_bounds).mono le_rfl
    fun _ _ ⟨hr, ht⟩ => ⟨ht, hr.trans (hrep.pop_eq x hx)⟩

/-- `Memory.FramedTriple` specification for `lookupSelect1Prog`. -/
theorem framedTriple_lookupSelect1 {p : FRTablesParams} {x k : ℕ} {s : Memory.State}
    (hv : p.Valid s.frontier) (hrep : FRTablesRep p s.mem) (hx : x < p.powB) (hk : k < p.b) :
    Memory.FramedTriple p.w s (lookupSelect1Prog (p, (x, k))) 2 ∅ fun res t =>
      t = s ∧ res = select1Entry p.b x k :=
  (framedTriple_readPackedGen (valid_arith hv).2.1 (idx_mul_add_lt hx hk)
    hv.sel_in_bounds).mono le_rfl fun _ _ ⟨hr, ht⟩ => ⟨ht, hr.trans (hrep.sel_eq x hx k hk)⟩

/-- `Memory.FramedTriple` specification for `lookupFirstZeroSliceProg`. -/
theorem framedTriple_lookupFirstZeroSlice {p : FRTablesParams} {x len : ℕ} {s : Memory.State}
    (hv : p.Valid s.frontier) (hrep : FRTablesRep p s.mem) (hlen : len ≤ p.b) :
    Memory.FramedTriple p.w s (lookupFirstZeroSliceProg (p, (x, len))) 2 ∅ fun res t =>
      t = s ∧ res = firstZeroSliceEntry p.b len x := by
  have h1l : (1 <<< len) = 2 ^ len := by rw [Nat.shiftLeft_eq, one_mul]
  have hinv_b : (x &&& (2 ^ len - 1)) ^^^ (2 ^ len - 1) < p.powB := by
    rw [hv.powB_eq]
    exact (Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt _ _)
      (Nat.sub_lt (Nat.two_pow_pos len) one_pos)).trans_le
      (Nat.pow_le_pow_right two_pos hlen)
  have hsel := (framedTriple_lookupSelect1 hv hrep hinv_b (k := 0) (by
    have := hv.two_le_b
    omega)).mono (Q' := fun res t =>
      res = select1Entry p.b ((x &&& (2 ^ len - 1)) ^^^ (2 ^ len - 1)) 0 ∧ t = s)
    le_rfl fun _ _ h => ⟨h.2, h.1⟩
  unfold lookupFirstZeroSliceProg
  framed_triple [h1l]
  exact ⟨rfl, (firstZeroSliceEntry_eq_select1 hlen).symm⟩

/-- `Memory.FramedTriple` specification for `lookupFindKickProg`. -/
theorem framedTriple_lookupFindKick {p : FRTablesParams} {word bS thr : ℕ} {s : Memory.State}
    (hv : p.Valid s.frontier) (hrep : FRTablesRep p s.mem)
    (hwd : word < p.powBHalf) (hbS : bS < p.b) (hthr : thr < p.b) :
    Memory.FramedTriple p.w s (lookupFindKickProg (p, (word, (bS, thr)))) 2 ∅ fun res t =>
      t = s ∧ res = findKickPure p.b word bS thr :=
  (framedTriple_readPackedGen (valid_arith hv).2.1
    (idx_mul_add_lt (idx_mul_add_lt hwd hbS) hthr) hv.kick_in_bounds).mono le_rfl
    fun _ _ ⟨hr, ht⟩ => ⟨ht, hr.trans (hrep.kick_eq word hwd bS hbS thr hthr)⟩

private theorem limb_log_eq {b v d k : ℕ} (hv0 : 0 < v) (hd : 0 < d)
    (hd_eq : v / (2 ^ b) ^ k = d) :
    k * b + Nat.log 2 d = Nat.log 2 v := by
  have hpow : 2 ^ (k * b) = (2 ^ b) ^ k := by rw [Nat.pow_mul']
  have hpos := Nat.pow_pos (a := 2) (n := k * b) (by omega)
  have hBpow : 0 < (2 ^ b) ^ k := Nat.pow_pos (Nat.two_pow_pos b)
  have hdiv : d * 2 ^ (k * b) ≤ v := by
    rw [hpow]
    exact (Nat.le_div_iff_mul_le hBpow).mp hd_eq.ge
  have hlt1 : v < (d + 1) * 2 ^ (k * b) := by
    rw [hpow]
    exact (Nat.div_lt_iff_lt_mul hBpow).mp (by omega)
  have h1 := Nat.pow_log_le_self 2 hd.ne'
  have h2 := Nat.lt_pow_succ_log_self Nat.one_lt_two d
  have hlo : 2 ^ (k * b + Nat.log 2 d) ≤ v := by
    rw [Nat.pow_add]
    exact (Nat.mul_le_mul_left _ h1).trans (by
      rw [mul_comm]
      exact hdiv)
  have hhi : v < 2 ^ (k * b + Nat.log 2 d + 1) := by
    rw [Nat.pow_succ, Nat.pow_add]
    calc v < (d + 1) * 2 ^ (k * b) := hlt1
      _ ≤ (2 ^ (Nat.log 2 d + 1)) * 2 ^ (k * b) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (k * b) * 2 ^ Nat.log 2 d * 2 := by
          rw [Nat.pow_succ]
          ring
  exact le_antisymm (Nat.le_log_of_pow_le Nat.one_lt_two hlo)
    (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hv0.ne' hhi))

private theorem limb_div_pow_lt {v B n : ℕ} (hB : 0 < B) (hlt : v < B ^ (n + 1)) :
    v / B ^ n < B :=
  (Nat.div_lt_iff_lt_mul (Nat.pow_pos hB)).mpr (by
    rw [Nat.pow_succ, Nat.mul_comm] at hlt
    exact hlt)

private theorem limb_lt_of_mod_zero {v B n : ℕ} (hB : 0 < B)
    (hlt : v < B ^ (n + 1)) (hmod : (v / B ^ n) % B = 0) : v < B ^ n := by
  have hdv := limb_div_pow_lt hB hlt
  rw [Nat.mod_eq_of_lt hdv] at hmod
  exact (Nat.div_eq_zero_iff.mp hmod).resolve_left (Nat.pow_pos hB).ne'

private theorem limb_top_eq {b v : ℕ} (hv0 : 0 < v) (hvb : v < 2 ^ (4 * b)) :
    let mask := 2 ^ b - 1
    let v0 := v &&& mask
    let v1 := (v >>> b) &&& mask
    let v2 := (v >>> (2 * b)) &&& mask
    let v3 := (v >>> (3 * b)) &&& mask
    let top := if v3 = 0 then if v2 = 0 then if v1 = 0 then (0, v0) else (b, v1)
      else (2 * b, v2) else (3 * b, v3)
    0 < top.2 ∧ top.2 < 2 ^ b ∧ top.1 + Nat.log 2 top.2 = Nat.log 2 v := by
  set B := 2 ^ b
  have hmodB : ∀ a, a &&& (B - 1) = a % B := fun a => Nat.and_two_pow_sub_one_eq_mod a b
  have hshr : ∀ a k, a >>> k = a / 2 ^ k := Nat.shiftRight_eq_div_pow
  have hpow : ∀ n, 2 ^ (n * b) = B ^ n := fun n => by rw [Nat.pow_mul']
  have hlt4 : v < B ^ 4 := by simpa [B, ← Nat.pow_mul', Nat.mul_comm 4 b] using hvb
  dsimp only
  simp only [hmodB, hshr, hpow]
  have hBpos : 0 < B := Nat.two_pow_pos b
  have hd3 := limb_div_pow_lt hBpos hlt4
  rw [Nat.mod_eq_of_lt hd3]
  split_ifs with h3 h2 h1
  · have hlt3 : v < B ^ 3 :=
      (Nat.div_eq_zero_iff.mp h3).resolve_left (Nat.pow_pos hBpos (n := 3)).ne'
    have hlt2 := limb_lt_of_mod_zero (n := 2) hBpos hlt3 (by simpa using h2)
    have hlt1 := limb_lt_of_mod_zero (n := 1) hBpos hlt2 (by simpa using h1)
    rw [Nat.pow_one] at hlt1
    rw [Nat.mod_eq_of_lt hlt1, Nat.zero_add]
    exact ⟨hv0, hlt1, rfl⟩
  · have hlt3 : v < B ^ 3 :=
      (Nat.div_eq_zero_iff.mp h3).resolve_left (Nat.pow_pos hBpos (n := 3)).ne'
    have hlt2 := limb_lt_of_mod_zero (n := 2) hBpos hlt3 (by simpa using h2)
    have hd1 : v / 2 ^ b < B := by
      simpa [B, Nat.pow_one] using limb_div_pow_lt (n := 1) hBpos hlt2
    rw [Nat.mod_eq_of_lt hd1] at h1 ⊢
    exact ⟨Nat.pos_of_ne_zero h1, hd1, by
      simpa [Nat.one_mul, B] using limb_log_eq (b := b) (d := v / B) (k := 1) hv0
        (Nat.pos_of_ne_zero h1) (by simp [B])⟩
  · have hlt3 : v < B ^ 3 :=
      (Nat.div_eq_zero_iff.mp h3).resolve_left (Nat.pow_pos hBpos (n := 3)).ne'
    have hd2 := limb_div_pow_lt (n := 2) hBpos hlt3
    rw [Nat.mod_eq_of_lt hd2] at h2 ⊢
    exact ⟨Nat.pos_of_ne_zero h2, hd2, limb_log_eq hv0 (Nat.pos_of_ne_zero h2) rfl⟩
  · exact ⟨Nat.pos_of_ne_zero h3, hd3, limb_log_eq hv0 (Nat.pos_of_ne_zero h3) rfl⟩

private theorem nibbleSize_afterTop_ft {p : FRTablesParams} {v : ℕ} {top : ℕ × ℕ}
    {s : Memory.State} (hv : p.Valid s.frontier) (hrep : FRTablesRep p s.mem)
    (hv0 : v ≠ 0) (htop1 : 0 < top.2) (htop2 : top.2 < 2 ^ p.b)
    (htop3 : top.1 + Nat.log 2 top.2 = Nat.log 2 v) :
    Memory.FramedTriple p.w s
      (do
        let cnt ← lookupPopcountProg (p, top.2)
        if cnt = 0 then pure 0
        else
          let cSub ← pure (cnt - 1)
          if cSub < p.b then do
            let bitPos ← lookupSelect1Prog (p, (top.2, cSub))
            if bitPos < p.b then do
              let lg ← pure (top.1 + bitPos)
              pure (lg / 4 + 1)
            else pure 0
          else pure 0)
      4 ∅ fun res t => t = s ∧ res = nibbleSize v := by
  have htop_pow : top.2 < p.powB := hv.powB_eq ▸ htop2
  have hpop_pos : 0 < popcountEntry p.b top.2 := by
    have hlt := rankAt_lt_popcount_of_testBit htop2 (Nat.log_lt_of_lt_pow htop1.ne' htop2)
      (log_testBit_true htop1)
    omega
  have hpop_lt : popcountEntry p.b top.2 - 1 < p.b := by
    have := popcountEntry_le p.b top.2
    omega
  have hsel_eq : select1Entry p.b top.2 (popcountEntry p.b top.2 - 1) = Nat.log 2 top.2 :=
    select1Entry_popcount_sub_one_eq_log htop1 htop2
  have hlog_lt : Nat.log 2 top.2 < p.b := Nat.log_lt_of_lt_pow htop1.ne' htop2
  have hP := (framedTriple_lookupPopcount hv hrep htop_pow).mono
    (Q' := fun res t => res = popcountEntry p.b top.2 ∧ t = s) le_rfl fun _ _ h => ⟨h.2, h.1⟩
  have hS := (framedTriple_lookupSelect1 hv hrep htop_pow hpop_lt).mono
    (Q' := fun res t => res = select1Entry p.b top.2 (popcountEntry p.b top.2 - 1) ∧ t = s)
    le_rfl fun _ _ h => ⟨h.2, h.1⟩
  refine Memory.FramedTriple.call_eq hP (Set.empty_subset _) (c₂ := 2) ?_
  simp only [hpop_pos.ne', ↓reduceIte]
  refine pure_bind_ft ?_
  simp only [hpop_lt, ↓reduceIte]
  refine Memory.FramedTriple.call_eq hS (Set.empty_subset _) (c₂ := 0) ?_
  simp only [hsel_eq, hlog_lt, ↓reduceIte]
  refine pure_bind_ft ?_
  framed_triple
  simp [nibbleSize, hv0, htop3]

/-- `Memory.FramedTriple` specification for `nibbleSizeGenProg` (`cost ≤ 4`, empty frame). -/
theorem framedTriple_nibbleSizeGen {p : FRTablesParams} {v : ℕ} {s : Memory.State}
    (hv : p.Valid s.frontier) (hrep : FRTablesRep p s.mem) (hv_lt : v < 2 ^ (4 * p.b)) :
    Memory.FramedTriple p.w s (nibbleSizeGenProg (p, v)) 4 ∅ fun res t =>
      t = s ∧ res = nibbleSize v := by
  by_cases hv0 : v = 0
  · subst hv0
    unfold nibbleSizeGenProg nibbleSize
    framed_triple
  · have hv_pos : 0 < v := Nat.pos_of_ne_zero hv0
    have h1b : (1 <<< p.b) = 2 ^ p.b := by rw [Nat.shiftLeft_eq, one_mul]
    have htop := limb_top_eq hv_pos hv_lt
    dsimp only at htop
    unfold nibbleSizeGenProg
    dsimp only
    rw [ite_eq_right_iff.mpr fun h => absurd h hv0]
    repeat' apply pure_bind_ft
    simp only [h1b]
    have hFin := fun {tp : ℕ × ℕ} (h1 : 0 < tp.2) (h2 : tp.2 < 2 ^ p.b)
        (h3 : tp.1 + Nat.log 2 tp.2 = Nat.log 2 v) =>
      pure_bind_ft (nibbleSize_afterTop_ft hv hrep hv0 h1 h2 h3)
    by_cases h3 : (v >>> (3 * p.b)) &&& (2 ^ p.b - 1) = 0
    · simp only [h3, ↓reduceIte] at htop ⊢
      by_cases h2 : (v >>> (2 * p.b)) &&& (2 ^ p.b - 1) = 0
      · simp only [h2, ↓reduceIte] at htop ⊢
        by_cases h1 : (v >>> p.b) &&& (2 ^ p.b - 1) = 0
        · simp only [h1, ↓reduceIte] at htop ⊢
          exact hFin htop.1 htop.2.1 htop.2.2
        · simp only [ite_eq_right_iff.mpr fun h => absurd h h1] at htop ⊢
          exact hFin htop.1 htop.2.1 htop.2.2
      · simp only [ite_eq_right_iff.mpr fun h => absurd h h2] at htop ⊢
        exact hFin htop.1 htop.2.1 htop.2.2
    · simp only [ite_eq_right_iff.mpr fun h => absurd h h3] at htop ⊢
      exact hFin htop.1 htop.2.1 htop.2.2

/-- Pure specification corollary of `framedTriple_lookupPopcount`. -/
theorem lookupPopcountProg_spec {p : FRTablesParams} {x : ℕ} {s : Memory.State}
    (hv : p.Valid s.frontier) (hrep : FRTablesRep p s.mem) (hx : x < p.powB) :
    (Memory.spec p.w).ValidHistory s
        ((Memory.spec p.w).clientHistory s (lookupPopcountProg (p, x))) ∧
      (Memory.spec 0).clientResult s (lookupPopcountProg (p, x)) = popcountEntry p.b x ∧
      (Memory.spec 0).clientState s (lookupPopcountProg (p, x)) = s := by
  have h := framedTriple_lookupPopcount hv hrep hx
  refine ⟨h.validHistory, ?_, ?_⟩
  · rw [← clientResult_width p.w]
    exact h.post.2
  · rw [← clientState_width p.w]
    exact h.post.1

/-- Pure specification corollary of `framedTriple_lookupSelect1`. -/
theorem lookupSelect1Prog_spec {p : FRTablesParams} {x k : ℕ} {s : Memory.State}
    (hv : p.Valid s.frontier) (hrep : FRTablesRep p s.mem) (hx : x < p.powB) (hk : k < p.b) :
    (Memory.spec p.w).ValidHistory s
        ((Memory.spec p.w).clientHistory s (lookupSelect1Prog (p, (x, k)))) ∧
      (Memory.spec 0).clientResult s (lookupSelect1Prog (p, (x, k))) = select1Entry p.b x k ∧
      (Memory.spec 0).clientState s (lookupSelect1Prog (p, (x, k))) = s := by
  have h := framedTriple_lookupSelect1 hv hrep hx hk
  refine ⟨h.validHistory, ?_, ?_⟩
  · rw [← clientResult_width p.w]
    exact h.post.2
  · rw [← clientState_width p.w]
    exact h.post.1

/-- Pure specification corollary of `framedTriple_lookupFirstZeroSlice`. -/
theorem lookupFirstZeroSliceProg_spec {p : FRTablesParams} {x len : ℕ} {s : Memory.State}
    (hv : p.Valid s.frontier) (hrep : FRTablesRep p s.mem) (hlen : len ≤ p.b) :
    (Memory.spec p.w).ValidHistory s
        ((Memory.spec p.w).clientHistory s (lookupFirstZeroSliceProg (p, (x, len)))) ∧
      (Memory.spec 0).clientResult s (lookupFirstZeroSliceProg (p, (x, len))) =
        firstZeroSliceEntry p.b len x ∧
      (Memory.spec 0).clientState s (lookupFirstZeroSliceProg (p, (x, len))) = s := by
  have h := framedTriple_lookupFirstZeroSlice (x := x) hv hrep hlen
  refine ⟨h.validHistory, ?_, ?_⟩
  · rw [← clientResult_width p.w]
    exact h.post.2
  · rw [← clientState_width p.w]
    exact h.post.1

/-- Pure specification corollary of `framedTriple_lookupFindKick`. -/
theorem lookupFindKickProg_spec {p : FRTablesParams} {word bS thr : ℕ} {s : Memory.State}
    (hv : p.Valid s.frontier) (hrep : FRTablesRep p s.mem)
    (hwd : word < p.powBHalf) (hbS : bS < p.b) (hthr : thr < p.b) :
    (Memory.spec p.w).ValidHistory s
        ((Memory.spec p.w).clientHistory s (lookupFindKickProg (p, (word, (bS, thr))))) ∧
      (Memory.spec 0).clientResult s (lookupFindKickProg (p, (word, (bS, thr)))) =
        findKickPure p.b word bS thr ∧
      (Memory.spec 0).clientState s (lookupFindKickProg (p, (word, (bS, thr)))) = s := by
  have h := framedTriple_lookupFindKick hv hrep hwd hbS hthr
  refine ⟨h.validHistory, ?_, ?_⟩
  · rw [← clientResult_width p.w]
    exact h.post.2
  · rw [← clientState_width p.w]
    exact h.post.1

/-- Pure specification corollary of `framedTriple_nibbleSizeGen`. -/
theorem nibbleSizeGenProg_spec {p : FRTablesParams} {v : ℕ} {s : Memory.State}
    (hv : p.Valid s.frontier) (hrep : FRTablesRep p s.mem) (hv_lt : v < 2 ^ (4 * p.b)) :
    (Memory.spec p.w).ValidHistory s
        ((Memory.spec p.w).clientHistory s (nibbleSizeGenProg (p, v))) ∧
      (Memory.spec 0).clientResult s (nibbleSizeGenProg (p, v)) = nibbleSize v ∧
      (Memory.spec 0).clientState s (nibbleSizeGenProg (p, v)) = s := by
  have h := framedTriple_nibbleSizeGen hv hrep hv_lt
  refine ⟨h.validHistory, ?_, ?_⟩
  · rw [← clientResult_width p.w]
    exact h.post.2
  · rw [← clientState_width p.w]
    exact h.post.1

end Cslib.DataStructure.Dictionary.WordRAM.FourRussians

end
