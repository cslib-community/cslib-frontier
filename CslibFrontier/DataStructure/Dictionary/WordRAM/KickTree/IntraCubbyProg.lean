/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.LevelTabsProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.VarBitArrayRead
public import CslibFrontier.DataStructure.Dictionary.WordRAM.RadixFreeTree.Find
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.FourRussiansProg.Init
import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.ExtractSubArrayProg
import CslibFrontier.Tactic.Realize

/-!
# Intra-Cubby Priority-Kick Word-RAM Subroutines (`IntraCubbyProg`)

This module compiles the intra-cubby `BallsToSlots.KickTree` priority-kick subroutines for the
large-capacity quotiented `k`-kick tree (`kickThreshold c ≤ n_max`) onto the Word RAM over
`LevelTabsProg` (`AuxRegion 1`), `RadixFreeTree.Find` (`AuxRegions 8..13`), `VarBitArrayRead`
(`AuxRegions 14..16`, `instIdx = 0`), and `ExtractSubArrayProg` (`FourRussiansProg` `select1` +
`findKick`):

1. **Co-Depth Sub-Chunk Fit & Invariant (`coDepthSubChunk_fit`, `coDepthOf`, `FreeDepthZero`)**:
   stores per-slot co-depths `coDepthOf st r` (`0` if free or at bottom depth, `P.depth - slotDepth`
   otherwise) in sub-chunks of size `cubbyCoDepthG ell`, proving `G + 5 * nibblePref A G ≤ bfr / 2`
   deterministically above `kickThreshold c`.
2. **Unified Runtime Context (`IntraCubbyCtx`, `IntraCubbyEnv`, `IntraCubbyPre`)**: bundles
   `FRTablesParams`, auxiliary stride, `SlotMeta` offset, `ell`, `coDepthG`, `nodeChunks`,
   `numCubbies`, `maxNodeIdx`, and `maxPages`, projecting cleanly to `ltp`, `ftp`, and `coVBA`.
3. **Width-Free Intra-Cubby Subroutines**:
   - `cubbyFindKickGenProg`: refines `(P.findKick st hx d_lvl).map Fin.val` in
     `≤ 42 * icx.nodeChunks + 16` (`O(nodeChunks)`) memory charges by combining
     `freeTreeFindInRangeGenProg` with `cubbyFindCoDepthGenProg` (`vbaReadSubChunkWordsGenProg` +
     `extractSubArrayPackedGenProg` + `lookupFindKickProg`).
   - `cubbyBinSatGenProg`: refines `if P.binSaturated st hx d_lvl then 1 else 0` in
     `≤ 84 * icx.nodeChunks + 18` (`O(nodeChunks)`) memory charges.
   - `cubbyGreedyDepthGenProg`: refines `(P.greedyUnsatDepth st hx).val` in
     `≤ (84 * icx.nodeChunks + 19) * P.depth + 2` (`O(nodeChunks * P.depth)`) memory charges.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.coDepthOf`, `FreeDepthZero`: per-slot co-depth
  encoding and free-slot zero-depth invariant.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.IntraCubbyCtx`, `intraCubbyCtxWords`,
  `IntraCubbyEnv`, `IntraCubbyPre`, `CubbyQueryInput`, `cubbyQueryInputWords`, `CubbyLevelInput`,
  `cubbyLevelInputWords`: runtime context, safety envelope/precondition, and input records.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.cubbyFindKickGenProg`, `cubbyBinSatGenProg`,
  `cubbyGreedyDepthGenProg`: width-free Word-RAM intra-cubby priority-kick subroutines.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.coDepthSubChunk_fit`: deterministic
  co-depth sub-chunk nibble-packing fit bound `G + 5 * nibblePref A G ≤ bfr n_max / 2`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.realizesBounded_cubbyFindKickGen`,
  `realizesBounded_cubbyBinSatGen`, `realizesBounded_cubbyGreedyDepthGen`: frontier-bounded
  `RealizesBounded .exact` (`¬ReadsWidth`, zero auxiliary local work) certificates.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.framedTriple_cubbyFindKickGen`,
  `framedTriple_cubbyBinSatGen`, `framedTriple_cubbyGreedyDepthGen`: read-only (`∅`-frame)
  `Memory.FramedTriple` specifications refining `findKick`, `binSaturated`, and
  `greedyUnsatDepth`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, Sections 3.1, 4.1–4.2, and 5.1, pp. 1284–1297 (`arXiv:2111.00602v2`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.FourRussians
open Cslib.DataStructure.Dictionary.WordRAM.MiniArraySlice
open Cslib.DataStructure.Dictionary.WordRAM.RadixFreeTree
open Finset

/-! ### 1. Co-depth sub-chunk fit, `coDepthOf`, and `FreeDepthZero` -/

private theorem sixteen_mul_le_two_pow : ∀ x : ℕ, 7 ≤ x → 16 * x ≤ 2 ^ x := by
  intro x hx
  induction x, hx using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    rw [Nat.pow_succ]
    have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

private theorem nibbleSize_le_div16_of_lt {ell v : ℕ} (hell : 65 ≤ ell) (hv : v < ell) :
    nibbleSize v ≤ ell / 16 := by
  unfold nibbleSize
  split_ifs with hv0
  · exact Nat.zero_le _
  · by_contra hgt
    have hlog_ge : 4 * (ell / 16) ≤ Nat.log 2 v := by omega
    have h16 := sixteen_mul_le_two_pow (Nat.log 2 v) (by omega)
    have hpow : 2 ^ Nat.log 2 v ≤ v := Nat.pow_log_le_self 2 hv0
    have h64 : 16 * (4 * (ell / 16)) ≤ v :=
      (Nat.mul_le_mul_left 16 hlog_ge).trans (h16.trans hpow)
    have hdiv := Nat.div_add_mod ell 16
    have hmod := Nat.mod_lt ell (by decide : 0 < 16)
    omega

private theorem add_one_pow7_le_two_mul {x : ℕ} (hx : 10 ≤ x) : (x + 1) ^ 7 ≤ 2 * x ^ 7 := by
  have h10 : 10 * (x + 1) ≤ 11 * x := by omega
  have hp : (10 * (x + 1)) ^ 7 ≤ (11 * x) ^ 7 := Nat.pow_le_pow_left h10 7
  rw [Nat.mul_pow, Nat.mul_pow] at hp
  have h11 : (11 ^ 7 : ℕ) ≤ 2 * 10 ^ 7 := by decide
  have hmul : 11 ^ 7 * x ^ 7 ≤ (2 * 10 ^ 7) * x ^ 7 := Nat.mul_le_mul_right _ h11
  have hle : 10 ^ 7 * (x + 1) ^ 7 ≤ 10 ^ 7 * (2 * x ^ 7) := by
    calc 10 ^ 7 * (x + 1) ^ 7 ≤ 11 ^ 7 * x ^ 7 := hp
      _ ≤ (2 * 10 ^ 7) * x ^ 7 := hmul
      _ = 10 ^ 7 * (2 * x ^ 7) := (Nat.mul_assoc 2 (10 ^ 7) (x ^ 7)).trans
        (Nat.mul_left_comm 2 (10 ^ 7) (x ^ 7))
  exact Nat.le_of_mul_le_mul_left hle (by decide)

private theorem mul_add_two_pow7_le_two_pow : ∀ d : ℕ, 4194304 * (65 + d + 2) ^ 7 ≤ 2 ^ (65 + d)
  | 0 => by decide
  | d + 1 => by
    have ih := mul_add_two_pow7_le_two_pow d
    have hst := add_one_pow7_le_two_mul (x := 65 + d + 2) (by omega)
    rw [show 65 + (d + 1) + 2 = (65 + d + 2) + 1 by omega,
      show 65 + (d + 1) = (65 + d) + 1 by omega, Nat.pow_succ]
    calc 4194304 * ((65 + d + 2) + 1) ^ 7
        ≤ 4194304 * (2 * (65 + d + 2) ^ 7) := Nat.mul_le_mul_left _ hst
      _ = 4194304 * (65 + d + 2) ^ 7 * 2 := by rw [Nat.mul_left_comm, Nat.mul_comm 2]
      _ ≤ 2 ^ (65 + d) * 2 := Nat.mul_le_mul_right 2 ih

private theorem mul_logLogFactor_pow7_le_bfr {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    65536 * (Dynamic.logLogFactor n_max) ^ 7 ≤ bfr n_max := by
  have hm_big := log_ge_big_of_kickThreshold hth
  set m := Nat.log 2 n_max
  have hm_pow : 2 ^ 65 ≤ m := (by decide : 2 ^ 65 ≤ 64000000000000000000).trans hm_big
  have hm_ge2 : 2 ≤ m := (by decide : 2 ≤ 2 ^ 65).trans hm_pow
  have ht65 : 65 ≤ Nat.log 2 m := Nat.le_log_of_pow_le Nat.one_lt_two hm_pow
  have hn_pos : n_max ≠ 0 := ((Nat.two_pow_pos _).trans_le hth).ne'
  have hmax_n : max n_max 4 = n_max := max_eq_left (((by decide : 4 ≤ 2 ^ 2).trans
    (Nat.pow_le_pow_right Nat.two_pos hm_ge2)).trans (Nat.pow_log_le_self 2 hn_pos))
  have hclog_le : Nat.clog 2 n_max ≤ 2 * m := by
    rw [Nat.clog_le_iff_le_pow Nat.one_lt_two]
    exact (Nat.lt_pow_succ_log_self Nat.one_lt_two n_max).le.trans
      (Nat.pow_le_pow_right two_pos (by omega))
  have hll_le : Dynamic.logLogFactor n_max ≤ Nat.log 2 m + 2 := by
    unfold Dynamic.logLogFactor
    rw [hmax_n, Nat.clog_le_iff_le_pow Nat.one_lt_two]
    have hlt_m : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two m
    have hpow2 : 2 * 2 ^ (Nat.log 2 m + 1) = 2 ^ (Nat.log 2 m + 2) := by
      rw [Nat.mul_comm, ← Nat.pow_succ]
    omega
  set t := Nat.log 2 m
  have hpow_m : 4194304 * (Dynamic.logLogFactor n_max) ^ 7 ≤ m := by
    calc 4194304 * (Dynamic.logLogFactor n_max) ^ 7
        ≤ 4194304 * (t + 2) ^ 7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hll_le 7)
      _ = 4194304 * (65 + (t - 65) + 2) ^ 7 := by rw [Nat.add_sub_cancel' ht65]
      _ ≤ 2 ^ (65 + (t - 65)) := mul_add_two_pow7_le_two_pow (t - 65)
      _ = 2 ^ t := by rw [Nat.add_sub_cancel' ht65]
      _ ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hdiv : 65536 * (Dynamic.logLogFactor n_max) ^ 7 ≤ m / 64 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    rw [Nat.mul_assoc, show (Dynamic.logLogFactor n_max) ^ 7 * 64 =
      64 * (Dynamic.logLogFactor n_max) ^ 7 from Nat.mul_comm _ 64, ← Nat.mul_assoc]
    exact hpow_m
  unfold bfr
  exact hdiv.trans (le_max_right 8 _)

private theorem nibblePref_five_le_half {b ell G : ℕ} (hell : 65 ≤ ell)
    (hpow7_b : 65536 * ell ^ 7 ≤ b) (hG_ub : G ≤ 46656 * ell ^ 6)
    (A : MiniArray ℕ G) (hlt : ∀ j : Fin G, A.read j < ell) :
    G + 5 * nibblePref A G ≤ b / 2 := by
  have hpref_ub : nibblePref A G ≤ G * (ell / 16) := by
    rw [nibblePref_full_eq_sum]
    calc ∑ j : Fin G, nibbleSize (A.data j)
        ≤ ∑ _j : Fin G, (ell / 16) :=
          Finset.sum_le_sum fun j _ => nibbleSize_le_div16_of_lt hell (hlt j)
      _ = G * (ell / 16) := by simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul]
  have h16_mul : 16 * (ell / 16) ≤ ell := Nat.mul_div_le ell 16
  have h5_pref : 16 * (5 * nibblePref A G) ≤ 5 * G * ell := by
    calc 16 * (5 * nibblePref A G)
        ≤ 16 * (5 * (G * (ell / 16))) := Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left 5 hpref_ub)
      _ = 5 * G * (16 * (ell / 16)) := by
          rw [Nat.mul_left_comm 16 5, Nat.mul_left_comm 16 G, ← Nat.mul_assoc 5 G]
      _ ≤ 5 * G * ell := Nat.mul_le_mul_left (5 * G) h16_mul
  have h67 : 65 * ell ^ 6 ≤ ell ^ 7 :=
    (Nat.mul_le_mul_right _ hell).trans_eq (by rw [Nat.mul_comm, ← Nat.pow_succ])
  have hG_7 : 46656 * ell ^ 6 ≤ 718 * ell ^ 7 := by omega
  have h5G_7 : 5 * G * ell ≤ 233280 * ell ^ 7 := by
    calc 5 * G * ell ≤ 5 * (46656 * ell ^ 6) * ell :=
          Nat.mul_le_mul_right ell (Nat.mul_le_mul_left 5 hG_ub)
      _ = 233280 * (ell ^ 6 * ell) := by
          rw [← Nat.mul_assoc 5 46656, Nat.mul_assoc 233280]
      _ = 233280 * ell ^ 7 := by rw [← Nat.pow_succ]
  have hsum_ub : G + 5 * nibblePref A G ≤ 32768 * ell ^ 7 := by omega
  exact hsum_ub.trans ((Nat.le_div_iff_mul_le two_pos).mpr (by omega))

/-- **Deterministic co-depth sub-chunk fit**: above `kickThreshold c`, any `G ≤ cubbyCoDepthG ell`
sub-chunk whose entries stay below `ell = Dynamic.logLogFactor n_max` satisfies
`G + 5 * nibblePref A G ≤ bfr n_max / 2`. -/
theorem coDepthSubChunk_fit {c n_max G : ℕ} (hth : kickThreshold c ≤ n_max)
    (hG : G ≤ cubbyCoDepthG (Dynamic.logLogFactor n_max))
    (A : MiniArray ℕ G) (hlt : ∀ j : Fin G, A.data j < Dynamic.logLogFactor n_max) :
    G + 5 * nibblePref A G ≤ bfr n_max / 2 :=
  have hell := sixtyFive_le_logLogFactor hth
  nibblePref_five_le_half hell (mul_logLogFactor_pow7_le_bfr hth)
    (hG.trans (cubbyCoDepthG_le (by omega))) A hlt

/-- Per-slot co-depth stored in the intra-cubby co-depth `VarBitArray`: `0` on free slots and on
bottom-depth (`slotDepth = P.depth`) occupants, and `P.depth - (st.slotDepth r).val` (`≥ 1`) on
shallower occupants. -/
@[expose] def coDepthOf {P : BallsToSlots.KickTree.Params} {α : Type*}
    (st : BallsToSlots.KickTree.State P α) (r : Fin P.slotCount) : ℕ :=
  if (st.assignment.occupant r).isSome then P.depth - (st.slotDepth r).val else 0

private theorem coDepthOf_le_depth {P : BallsToSlots.KickTree.Params} {α : Type*}
    (st : BallsToSlots.KickTree.State P α) (r : Fin P.slotCount) :
    coDepthOf st r ≤ P.depth := by
  unfold coDepthOf
  split_ifs <;> omega

/-- Free-slot zero-depth invariant (`(st.assignment.occupant r).isNone → (st.slotDepth r).val = 0`),
maintained across `State.empty`, `State.delete`, and `State.put` of absent balls. -/
@[expose] def FreeDepthZero {P : BallsToSlots.KickTree.Params} {α : Type*}
    (st : BallsToSlots.KickTree.State P α) : Prop :=
  ∀ r : Fin P.slotCount, (st.assignment.occupant r).isNone = true → (st.slotDepth r).val = 0

/-- The empty `BallsToSlots.KickTree.State` satisfies `FreeDepthZero`. -/
theorem FreeDepthZero.empty (P : BallsToSlots.KickTree.Params) (α : Type*) :
    FreeDepthZero (BallsToSlots.KickTree.State.empty P α) :=
  fun _ _ => rfl

/-- Deleting a ball preserves `FreeDepthZero`. -/
theorem FreeDepthZero.delete {P : BallsToSlots.KickTree.Params} {α : Type*} [DecidableEq α]
    {st : BallsToSlots.KickTree.State P α} (h : FreeDepthZero st) (x : α) :
    FreeDepthZero (st.delete x) := by
  intro r hr
  unfold BallsToSlots.KickTree.State.delete BallsToSlots.SlotAssignment.delete at hr ⊢
  dsimp only at hr ⊢
  split_ifs at hr ⊢
  · rfl
  · exact h r hr

/-- Inserting an absent ball `y` at slot `r` preserves `FreeDepthZero`. -/
theorem FreeDepthZero.put {P : BallsToSlots.KickTree.Params} {α : Type*} [DecidableEq α]
    {st : BallsToSlots.KickTree.State P α} (h : FreeDepthZero st)
    {r : Fin P.slotCount} {y : α} (hy : ∀ r', st.assignment.occupant r' ≠ some y)
    (d : Fin (P.depth + 1)) :
    FreeDepthZero (st.put r y d) := by
  intro r' hr'
  unfold BallsToSlots.KickTree.State.put at hr' ⊢
  rw [st.assignment.occupant_put_of_absent r hy] at hr'
  rcases eq_or_ne r' r with rfl | hne
  · rw [Function.update_self] at hr'
    cases hr'
  · rw [Function.update_of_ne hne] at hr'
    dsimp only
    rw [Function.update_of_ne hne]
    exact h r' hr'

private theorem slotDepth_lt_iff_free_or_coDepth {P : BallsToSlots.KickTree.Params} {α : Type*}
    {st : BallsToSlots.KickTree.State P α} (hfree0 : FreeDepthZero st)
    {d : Fin (P.depth + 1)} (hd : d.val ≠ 0) (r : Fin P.slotCount) :
    (st.slotDepth r < d) ↔
      ((st.assignment.occupant r).isNone = true ∨ P.depth + 1 - d.val ≤ coDepthOf st r) := by
  have hd_le : d.val ≤ P.depth := Nat.le_of_lt_succ d.isLt
  have hr_le : (st.slotDepth r).val ≤ P.depth := Nat.le_of_lt_succ (st.slotDepth r).isLt
  rw [Fin.lt_def]
  cases hocc : st.assignment.occupant r with
  | none =>
    have hz : (st.slotDepth r).val = 0 := hfree0 r (by simp only [hocc, Option.isNone_none])
    simp only [Option.isNone_none, true_or, iff_true, hz]
    omega
  | some _ =>
    unfold coDepthOf
    simp only [hocc, Option.isNone_some, Bool.false_eq_true, Option.isSome_some, ↓reduceIte,
      false_or]
    omega

/-! ### 2. `IntraCubbyCtx`, `IntraCubbyEnv`, `IntraCubbyPre`, and Input Records -/

/-- Unified 16-word runtime context for intra-cubby priority-kick subroutines (`AuxRegion 1`
`LevelTabs`, `AuxRegions 8..13` `FreeSlotTree`, and `AuxRegions 14..16` co-depth `VarBitArray` at
`instIdx = 0`). -/
structure IntraCubbyCtx where
  /-- Four-Russians table parameters (`offPop = offAuxRegion c w n_max 0`). -/
  frp : FRTablesParams
  /-- Word stride `auxRegionWords w n_max` per `AuxRegion`. -/
  regWords : ℕ
  /-- Word offset `offMeta` of `SlotMeta` page pool relative to `frp.base`. -/
  offMeta : ℕ
  /-- Scale exponent `Dynamic.logLogFactor n_max`. -/
  ell : ℕ
  /-- Elevated-bin sub-chunk size `cubbyCoDepthG ell`. -/
  coDepthG : ℕ
  /-- Number of `frp.b`-bit chunks covering `2 ^ ell` in `FreeSlotTree`. -/
  nodeChunks : ℕ
  /-- Total Zone-1 cubbies `totalCubbies n_max`. -/
  numCubbies : ℕ
  /-- Maximum level-`0` node index for `FreeSlotTree`. -/
  maxNodeIdx : ℕ
  /-- Maximum pages per `VarBitArray` slice in `SlotMeta`. -/
  maxPages : ℕ
deriving Repr, DecidableEq

/-- Explicit 16-word left-associated register encoding of `IntraCubbyCtx`. -/
word_enc_structure intraCubbyCtxWords : IntraCubbyCtx where
  frp : frTablesParamsWords,
  regWords : wordWords,
  offMeta : wordWords,
  ell : wordWords,
  coDepthG : wordWords,
  nodeChunks : wordWords,
  numCubbies : wordWords,
  maxNodeIdx : wordWords,
  maxPages : wordWords

instance : WordEncoding IntraCubbyCtx := ⟨16, intraCubbyCtxWords⟩

/-- `LevelTabsParams` projection (`AuxRegion 1`) from `IntraCubbyCtx`. -/
abbrev IntraCubbyCtx.ltp (c : IntraCubbyCtx) : LevelTabsParams :=
  ⟨c.frp, c.frp.offPop + c.regWords, c.ell⟩

/-- `FreeTreeParams` projection (`AuxRegions 8..13`) from `IntraCubbyCtx`. -/
abbrev IntraCubbyCtx.ftp (c : IntraCubbyCtx) : FreeTreeParams :=
  ⟨c.frp, 1 <<< c.ell, c.nodeChunks, c.frp.offPop + 8 * c.regWords, c.regWords, c.maxNodeIdx⟩

/-- Co-depth `VBAParams` projection (`AuxRegions 14..16`, `instIdx = 0`) from `IntraCubbyCtx`. -/
abbrev IntraCubbyCtx.coVBA (c : IntraCubbyCtx) : VBAParams :=
  ⟨c.frp, c.coDepthG, c.ell, c.numCubbies, c.frp.offPop + 14 * c.regWords, c.regWords,
    c.offMeta, 0, c.maxPages⟩

/-- State-independent Word-RAM safety envelope for `IntraCubbyCtx`. -/
structure IntraCubbyEnv (w : ℕ) (icx : IntraCubbyCtx) : Prop where
  /-- Embedded `LevelTabs` (`AuxRegion 1`) envelope. -/
  ltpEnv : LevelTabsEnv w icx.ltp
  /-- Embedded co-depth `VarBitArray` (`AuxRegions 14..16`, `instIdx = 0`) envelope. -/
  coEnv : VBAEnv w icx.coVBA
  /-- Elevated-bin sub-chunk size matches `cubbyCoDepthG icx.ell`. -/
  coDepthG_eq : icx.coDepthG = cubbyCoDepthG icx.ell
  /-- Four-Russians block width dominates `65536 * icx.ell ^ 7`. -/
  pow7_le_b : 65536 * icx.ell ^ 7 ≤ icx.frp.b
  /-- Free-tree branching factor `1 <<< icx.ell` fits inside `icx.nodeChunks` chunks. -/
  B_le_chunks : (1 <<< icx.ell) ≤ icx.nodeChunks * icx.frp.b
  /-- Free-tree chunk scan bit offset fits in a `w`-bit word. -/
  chunks_fit : icx.nodeChunks * icx.frp.b < 2 ^ w
  /-- Level stride covers `(icx.maxNodeIdx + 1) * (1 <<< icx.ell)` bits with 2-word padding. -/
  regWords_ge : ((icx.maxNodeIdx + 1) * (1 <<< icx.ell)) / w + 2 ≤ icx.regWords
  /-- All `icx.numCubbies` cubbies fit inside the `maxNodeIdx` leaf span. -/
  cubbies_le_tree : icx.numCubbies * (1 <<< icx.ell) ^ 6 ≤ (icx.maxNodeIdx + 1) * (1 <<< icx.ell)
  /-- Total leaf index range `(icx.maxNodeIdx + 1) * (1 <<< icx.ell)` fits in a `w`-bit word. -/
  maxNode_fit : (icx.maxNodeIdx + 1) * (1 <<< icx.ell) < 2 ^ w
  /-- Six tree auxiliary regions (`AuxRegions 8..13`) fit in `w`-bit addresses. -/
  fits_tree : Fits w (icx.frp.base + (icx.frp.offPop + 8 * icx.regWords) + 6 * icx.regWords)
  /-- Tree regions (`AuxRegions 8..13`) are disjoint from `icx.frp.allRegion`. -/
  disj_tree_fr : Disjoint icx.ftp.treeRegion icx.frp.allRegion

/-- Positivity `0 < icx.coDepthG` recovered from `IntraCubbyEnv`. -/
theorem IntraCubbyEnv.coDepthG_pos {w : ℕ} {icx : IntraCubbyCtx} (henv : IntraCubbyEnv w icx) :
    0 < icx.coDepthG := by
  have h2 := two_le_cubbyCoDepthG (lt_of_lt_of_le (by decide) henv.ltpEnv.ell_ge)
  dsimp only [IntraCubbyCtx.ltp] at h2
  rw [henv.coDepthG_eq]
  omega

/-- Frontier-bounded safety precondition for intra-cubby Word-RAM subroutines. -/
structure IntraCubbyPre (w : ℕ) (icx : IntraCubbyCtx) (s : Memory.State) : Prop where
  /-- State-independent word-size safety envelope. -/
  env : IntraCubbyEnv w icx
  /-- Four-Russians tables are valid against `s.frontier`. -/
  frpValid : icx.frp.Valid s.frontier
  /-- `LevelTabs` (`AuxRegion 1`) lies below `s.frontier`. -/
  haL : icx.frp.base + icx.ltp.offLvl + packedWords (icx.ell + 2) icx.ell w ≤ s.frontier
  /-- Six `FreeSlotTree` regions (`AuxRegions 8..13`) lie below `s.frontier`. -/
  haT : icx.frp.base + icx.ftp.offTree + 6 * icx.regWords ≤ s.frontier
  /-- Co-depth `VarBitArray` auxiliary regions (`AuxRegions 14..16`) lie below `s.frontier`. -/
  haCoA : icx.frp.base + icx.coVBA.offAux + 3 * icx.regWords ≤ s.frontier
  /-- Co-depth `VarBitArray` slice of `SlotMeta` lies below `s.frontier`. -/
  haM : icx.frp.base + icx.offMeta +
    (icx.maxPages * vbaPageBits icx.ell) / w + 2 ≤ s.frontier

/-- `IntraCubbyPre` is preserved by any state transition that does not shrink `frontier`. -/
theorem IntraCubbyPre.of_frontier_le {w : ℕ} {icx : IntraCubbyCtx} {s t : Memory.State}
    (hpre : IntraCubbyPre w icx s) (hle : s.frontier ≤ t.frontier) :
    IntraCubbyPre w icx t :=
  ⟨hpre.env, hpre.frpValid.mono hle, hpre.haL.trans hle, hpre.haT.trans hle,
    hpre.haCoA.trans hle, hpre.haM.trans hle⟩

private theorem IntraCubbyPre.ftp_valid {w : ℕ} {icx : IntraCubbyCtx} {s : Memory.State}
    (hpre : IntraCubbyPre w icx s) : icx.ftp.Valid s.frontier := by
  have henv := hpre.env
  have hEq := henv.ltpEnv.w_eq
  have hB_pos : 0 < icx.ftp.B := by
    dsimp only [IntraCubbyCtx.ftp]
    rw [Nat.one_shiftLeft]
    exact Nat.two_pow_pos _
  have hB6_lt : icx.ftp.B ^ 6 < 2 ^ icx.frp.w := by
    dsimp only [IntraCubbyCtx.ftp]
    rw [Nat.one_shiftLeft, ← Nat.pow_mul, Nat.mul_comm]
    exact hEq ▸ henv.coEnv.sixEll_lt_two_pow_w
  exact ⟨hpre.frpValid, hB_pos, henv.B_le_chunks, hEq ▸ henv.chunks_fit, hB6_lt,
    hEq ▸ henv.maxNode_fit, hEq ▸ henv.regWords_ge, hpre.haT, henv.disj_tree_fr⟩

private theorem IntraCubbyPre.coVBA_pre {w : ℕ} {icx : IntraCubbyCtx} {s : Memory.State}
    (hpre : IntraCubbyPre w icx s) : VBAPre w icx.coVBA s := by
  refine ⟨hpre.env.coEnv, hpre.frpValid, hpre.haCoA, ?_⟩
  dsimp only [IntraCubbyCtx.coVBA]
  rw [Nat.zero_add, Nat.one_mul]
  exact hpre.haM

/-- Input record `(icx, fc, sPref)` for cubby-level queries. -/
structure CubbyQueryInput where
  /-- Intra-cubby runtime context. -/
  icx : IntraCubbyCtx
  /-- Cubby index `fc < icx.numCubbies`. -/
  fc : ℕ
  /-- Intra-cubby preferred slot `sPref < 2 ^ (6 * icx.ell)`. -/
  sPref : ℕ
deriving Repr, DecidableEq

/-- Explicit 18-word left-associated register encoding of `CubbyQueryInput`. -/
word_enc_structure cubbyQueryInputWords : CubbyQueryInput where
  icx : intraCubbyCtxWords,
  fc : wordWords,
  sPref : wordWords

instance : WordEncoding CubbyQueryInput := ⟨18, cubbyQueryInputWords⟩

/-- Input record `(q, dVal)` for depth-specific intra-cubby queries. -/
structure CubbyLevelInput where
  /-- Cubby query context `(icx, fc, sPref)`. -/
  q : CubbyQueryInput
  /-- Priority depth `dVal ≤ P.depth`. -/
  dVal : ℕ
deriving Repr, DecidableEq

/-- Explicit 19-word left-associated register encoding of `CubbyLevelInput`. -/
word_enc_structure cubbyLevelInputWords : CubbyLevelInput where
  q : cubbyQueryInputWords,
  dVal : wordWords

instance : WordEncoding CubbyLevelInput := ⟨19, cubbyLevelInputWords⟩

/-! ### 3. Co-depth sub-array scan and `cubbyFindKickGenProg` -/

private def minOptionNat : Option ℕ → Option ℕ → Option ℕ
  | some a, some b => some (if a ≤ b then a else b)
  | some a, none => some a
  | none, some b => some b
  | none, none => none

private theorem fin_find?_or_eq_minOptionNat {N : ℕ} (p q : Fin N → Bool) :
    (Fin.find? fun r => p r || q r).map Fin.val =
      minOptionNat ((Fin.find? p).map Fin.val) ((Fin.find? q).map Fin.val) := by
  cases hp : Fin.find? p <;> cases hq : Fin.find? q
  · have hnone : (Fin.find? fun r => p r || q r) = none :=
      Fin.find?_eq_none_iff.mpr fun r => by
        simp only [Fin.find?_eq_none_iff.mp hp r, Fin.find?_eq_none_iff.mp hq r, Bool.or_self]
    simp only [hnone, Option.map_none, minOptionNat]
  · rename_i rq
    obtain ⟨hrq, hrq_min⟩ := Fin.find?_eq_some_iff.mp hq
    have hor : (Fin.find? fun r => p r || q r) = some rq := Fin.find?_eq_some_iff.mpr
      ⟨by simp only [hrq, Bool.or_true], fun r hr => by
        simp only [Fin.find?_eq_none_iff.mp hp r, Bool.false_or, hrq_min r hr]⟩
    simp only [hor, Option.map_none, Option.map_some, minOptionNat]
  · rename_i rp
    obtain ⟨hrp, hrp_min⟩ := Fin.find?_eq_some_iff.mp hp
    have hor : (Fin.find? fun r => p r || q r) = some rp := Fin.find?_eq_some_iff.mpr
      ⟨by simp only [hrp, Bool.true_or], fun r hr => by
        simp only [Fin.find?_eq_none_iff.mp hq r, Bool.or_false, hrp_min r hr]⟩
    simp only [hor, Option.map_none, Option.map_some, minOptionNat]
  · rename_i rp rq
    obtain ⟨hrp, hrp_min⟩ := Fin.find?_eq_some_iff.mp hp
    obtain ⟨hrq, hrq_min⟩ := Fin.find?_eq_some_iff.mp hq
    let rMin : Fin N := if rp ≤ rq then rp else rq
    have hrMin : (Fin.find? fun r => p r || q r) = some rMin :=
      Fin.find?_eq_some_iff.mpr ⟨by by_cases h : rp ≤ rq <;>
          simp only [rMin, h, ↓reduceIte, hrp, hrq, Bool.true_or, Bool.or_true],
        fun r hr => by
          have hle_p : rMin ≤ rp := by
            by_cases h : rp ≤ rq <;> simp only [rMin, h, ↓reduceIte] <;> omega
          have hle_q : rMin ≤ rq := by
            by_cases h : rp ≤ rq <;> simp only [rMin, h, ↓reduceIte, le_rfl]
          simp only [hrp_min r (hr.trans_le hle_p), hrq_min r (hr.trans_le hle_q), Bool.or_self]⟩
    rw [hrMin]
    dsimp only [Option.map, minOptionNat, rMin]
    by_cases h1 : rp ≤ rq <;> by_cases h2 : rp.val ≤ rq.val <;> simp only [h1, h2, ↓reduceIte]
    · exact absurd (Fin.le_def.mp h1) h2
    · exact absurd (Fin.le_def.mpr h2) h1

private def cubbyFindCoDepthGenProg (d : (CubbyQueryInput × ℕ) × ℕ) :
    Memory.Prog (Option ℕ) := do
  let icx := d.1.1.icx
  let fc := d.1.1.fc
  let sPref := d.1.1.sPref
  let bS := d.1.2
  let thr := d.2
  let coVBA : VBAParams := ⟨icx.frp, icx.coDepthG, icx.ell, icx.numCubbies,
    icx.frp.offPop + 14 * icx.regWords, icx.regWords, icx.offMeta, 0, icx.maxPages⟩
  let sh6 ← pure (6 * icx.ell)
  let cubbySz ← pure (1 <<< sh6)
  if 0 < bS then
    if bS < icx.frp.b then
      if thr < icx.frp.b then
        if fc < icx.numCubbies then
          if sPref < cubbySz then
            if 0 < icx.coDepthG then
              let qBin ← pure (sPref / bS)
              let binStart ← pure (qBin * bS)
              let globBin ← pure (fc * cubbySz + binStart)
              let sc ← pure (globBin / icx.coDepthG)
              let subStart ← pure (globBin % icx.coDepthG)
              let words ← vbaReadSubChunkWordsGenProg (coVBA, sc)
              let packed ← extractSubArrayPackedGenProg ⟨icx.frp, words.1, words.2, subStart, bS⟩
              if packed < icx.frp.powBHalf then
                let pos ← lookupFindKickProg (icx.frp, (packed, (bS, thr)))
                if pos < bS then
                  let rem ← pure (cubbySz - binStart)
                  if pos < rem then
                    let r ← pure (binStart + pos)
                    pure (some r)
                  else pure none
                else pure none
              else pure none
            else pure none
          else pure none
        else pure none
      else pure none
    else pure none
  else pure none

private theorem cubbyFindCoDepth_arith_fits {w ell numCubbies G fc sPref bS : ℕ}
    (htot_w : (numCubbies + 1) * 2 ^ (6 * ell) < 2 ^ w)
    (hfc : fc < numCubbies)
    (hsP : sPref < 1 <<< (6 * ell)) :
    let cubbySz := 1 <<< (6 * ell)
    let qBin := sPref / bS
    let binStart := qBin * bS
    let globBin := fc * cubbySz + binStart
    binStart ≤ cubbySz ∧
      qBin < 2 ^ w ∧
      binStart < 2 ^ w ∧
      globBin < 2 ^ w ∧
      globBin / G < 2 ^ w ∧
      globBin % G < 2 ^ w ∧
      (∀ pos, pos < cubbySz - binStart → binStart + pos < 2 ^ w) := by
  dsimp only
  have hs6_lt : 2 ^ (6 * ell) < 2 ^ w :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans_lt htot_w
  have hbs_le : (sPref / bS) * bS ≤ sPref := Nat.div_mul_le_self _ _
  rw [Nat.one_shiftLeft] at hsP ⊢
  have hglob_lt : fc * 2 ^ (6 * ell) + (sPref / bS) * bS < 2 ^ w :=
    Nat.lt_trans (((Nat.add_lt_add_left (hbs_le.trans_lt hsP) (fc * 2 ^ (6 * ell))).trans_eq
      (Nat.add_one_mul fc _).symm).trans_le
      (Nat.mul_le_mul_right _ ((Nat.succ_le_of_lt hfc).trans (Nat.le_succ _)))) htot_w
  exact ⟨hbs_le.trans hsP.le, (Nat.div_le_self sPref bS).trans_lt (hsP.trans hs6_lt),
    hbs_le.trans_lt (hsP.trans hs6_lt), hglob_lt, (Nat.div_le_self _ _).trans_lt hglob_lt,
    (Nat.mod_le _ _).trans_lt hglob_lt,
    fun pos _ => (by omega : (sPref / bS) * bS + pos < 2 ^ (6 * ell)).trans hs6_lt⟩

private theorem realizesBounded_cubbyFindCoDepthGen :
    RealizesBounded .exact cubbyFindCoDepthGenProg
      (appendWords (appendWords cubbyQueryInputWords wordWords) wordWords)
      (WordEncoding.encode (α := Option ℕ))
      (fun w d s => IntraCubbyPre w d.1.1.icx s)
      (fun _ _ => 0) := by
  unfold cubbyFindCoDepthGenProg
  realize [realizesBounded_vbaReadSubChunkWordsGen, realizes_extractSubArrayPackedGen,
    realizesBounded_lookupFindKick]
  all_goals
    rcases d with ⟨⟨q, bS⟩, thr⟩
    dsimp only [IntraCubbyCtx.ltp] at *
    have hwEq : q.icx.frp.w = w := h.env.ltpEnv.w_eq
    subst hwEq
    have hw : 0 < q.icx.frp.w := h.env.ltpEnv.w_pos
    have h8e : 8 * q.icx.ell < q.icx.frp.b := h.env.ltpEnv.eight_ell_lt_b
    have h4b : 4 * q.icx.frp.b < q.icx.frp.w := h.env.ltpEnv.four_b_lt_w
    have hs6_lt : (1 <<< (6 * q.icx.ell)) < 2 ^ q.icx.frp.w :=
      Eq.mp (congrArg (· < _) (Nat.one_shiftLeft _).symm) h.env.coEnv.sixEll_lt_two_pow_w
    have h1_lt : 1 < 2 ^ q.icx.frp.w := Nat.pow_lt_pow_right Nat.one_lt_two hw
    have hft := h.env.fits_tree
    have hca := h.env.coEnv.fits_aux
    have hw_pow := @Nat.lt_two_pow_self q.icx.frp.w
  all_goals unfold Fits at *
  all_goals first
    | exact h.coVBA_pre
    | exact ⟨rfl, h.frpValid.mono (Memory.frontier_le_clientState _ _)⟩
    | exact h.frpValid.mono (le_trans (Memory.frontier_le_clientState _ _)
        (Memory.frontier_le_clientState _ _))
    | exact (by assumption)
    | (have hf := cubbyFindCoDepth_arith_fits (G := q.icx.coDepthG) (bS := bS)
         h.env.coEnv.cubby_mul_lt_w (by assumption) (by assumption)
       first
         | exact hf.1 | exact hf.2.2.1 | exact hf.2.2.2.1
         | exact hf.2.2.2.2.2.2 _ (by assumption))
    | omega

private theorem findKickPred_eq_decide {b G : ℕ} (A : MiniArray ℕ G) (hG_pos : 0 < G)
    (hfit : G + 5 * nibblePref A G ≤ b) (thr r : ℕ) (hr : r < G) :
    findKickPred b (packCombined4 A) G thr r = decide (thr ≤ A.read ⟨r, hr⟩) := by
  have hfit_d : G + nibblePref A G ≤ b := by omega
  have hselLast := select1Entry_packCombined4_eq A hfit_d ⟨G - 1, Nat.sub_lt hG_pos Nat.one_pos⟩
  have hm1 := nibblePref_mono A (Nat.le_succ r)
  have hmG := nibblePref_mono A hr
  rw [Nat.succ_eq_add_one] at hm1 hmG
  have hex := extractSubChunkEntry_eq A ⟨r, hr⟩
  dsimp only [findKickPred] at hselLast hex ⊢
  rw [hselLast, Nat.sub_add_cancel hG_pos,
    show G - 1 + nibblePref A G + 1 = G + nibblePref A G by omega,
    (split_packCombined4_eq A).2, select1Entry_packCombined4_eq A hfit_d ⟨r, hr⟩]
  split_ifs with hr0
  · subst hr0
    rw [Nat.zero_add] at hm1 hmG
    simp only [Nat.zero_add, ↓reduceIte] at hex ⊢
    rw [hex]
    simp only [Nat.zero_le, (by omega : nibblePref A 1 ≤ b), true_and]
  · have hsp := select1Entry_packCombined4_eq A hfit_d ⟨r - 1, by omega⟩
    dsimp only at hsp
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hr0)] at hsp
    have heq1 : r - 1 + nibblePref A r + 1 = r + nibblePref A r := by omega
    simp only [hr0, ↓reduceIte, heq1] at hex
    rw [hsp, heq1, hex]
    simp only [(by omega : r ≤ r + nibblePref A r),
      (by omega : r + nibblePref A r ≤ r + nibblePref A (r + 1)),
      (by omega : r + nibblePref A (r + 1) ≤ b), true_and]

private theorem findKickPure_packCombined4_eq {b G : ℕ} (A : MiniArray ℕ G)
    (hfit : G + 5 * nibblePref A G ≤ b) (thr : ℕ) :
    findKickPure b (packCombined4 A) G thr =
      match Fin.find? (fun r : Fin G => decide (thr ≤ A.read r)) with
      | some r => r.val
      | none => b := by
  unfold findKickPure
  rcases Nat.eq_zero_or_pos G with rfl | hG_pos
  · simp only [↓reduceIte, Fin.find?_eq_none_iff.mpr (fun r => Fin.elim0 r)]
  · have hpred := findKickPred_eq_decide A hG_pos hfit thr
    simp only [hG_pos.ne', ↓reduceIte]
    cases hff : Fin.find? (fun r : Fin G => decide (thr ≤ A.read r)) with
    | none => exact congrArg (Option.getD · b) (List.find?_eq_none.mpr fun r hr => Bool.eq_false_iff
        |>.mp ((hpred r (List.mem_range.mp hr)).trans (Fin.find?_eq_none_iff.mp hff ⟨r, _⟩)))
    | some r₀ =>
      obtain ⟨hr₀, hmin⟩ := Fin.find?_eq_some_iff.mp hff
      refine congrArg (Option.getD · b) (List.find?_eq_some_iff_getElem.mpr
        ⟨by simp only [hpred _ r₀.isLt, hr₀], r₀.val, List.length_range.symm ▸
          r₀.isLt, by simp only [List.getElem_range], fun k hk => by simp only [List.getElem_range,
            hpred _ (hk.trans r₀.isLt), hmin ⟨k, _⟩ hk, Bool.not_false]⟩)

private theorem fin_find?_interval_eq {N binStart bS : ℕ} (h : binStart + bS ≤ N)
    (inBin : Fin N → Bool)
    (hin : ∀ r : Fin N, inBin r = true ↔ binStart ≤ r.val ∧ r.val < binStart + bS)
    (Q : Fin N → Bool) (subQ : Fin bS → Bool)
    (hQ : ∀ j : Fin bS,
      subQ j = Q ⟨binStart + j.val, (Nat.add_lt_add_left j.isLt _).trans_le h⟩) :
    (Fin.find? fun r : Fin N => inBin r && Q r).map Fin.val =
      match Fin.find? subQ with | none => none | some j₀ => some (binStart + j₀.val) := by
  have hfalse (r : Fin N) (hf : ∀ h1 h2, subQ ⟨r.val - binStart,
      Nat.sub_lt_left_of_lt_add h1 h2⟩ = false) : (inBin r && Q r) = false :=
    (Bool.eq_false_or_eq_true (inBin r)).elim (fun hb => And.elim (fun h1 h2 => hb.symm ▸
      (Bool.true_and (Q r)).trans ((congrArg Q (Fin.ext (Nat.add_sub_of_le h1).symm :
        r = ⟨_, by omega⟩)).trans ((hQ ⟨_, by omega⟩).symm.trans (hf h1 h2)))) ((hin r).mp hb))
      fun hb => hb.symm ▸ Bool.false_and (Q r)
  cases hff_sub : Fin.find? subQ with
  | none => exact Option.map_eq_none_iff.mpr (Fin.find?_eq_none_iff.mpr fun r =>
      hfalse r fun _ _ => Fin.find?_eq_none_iff.mp hff_sub _)
  | some j₀ => exact congrArg (Option.map Fin.val) <| (Fin.find?_eq_some_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨(hin _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j₀.isLt _⟩,
        (hQ j₀).symm.trans (Fin.find?_eq_some_iff.mp hff_sub).1⟩, fun r hr => hfalse r fun h1 _ =>
        (Fin.find?_eq_some_iff.mp hff_sub).2 _ (Fin.lt_def.mpr (Nat.sub_lt_left_of_lt_add h1
          (Fin.lt_def.mp hr)))⟩ : Fin.find? _ = some ⟨_, by omega⟩)

private theorem div_eq_iff_interval {r sPref bS : ℕ} (hbS : 0 < bS) :
    r / bS = sPref / bS ↔ (sPref / bS) * bS ≤ r ∧ r < (sPref / bS) * bS + bS := by
  constructor
  · intro hdiv
    have hqr := (Nat.div_add_mod r bS).symm
    have hmr := Nat.mod_lt r hbS
    rw [hdiv, Nat.mul_comm bS (sPref / bS)] at hqr
    omega
  · rintro ⟨hlo, hhi⟩
    have hr_eq : r = (r - (sPref / bS) * bS) + (sPref / bS) * bS := by omega
    rw [hr_eq, Nat.add_mul_div_right _ _ hbS, Nat.div_eq_of_lt (by omega), zero_add]

private theorem minOptionNat_findFree_coDepth_eq_findKick {P : BallsToSlots.KickTree.Params}
    {α : Type*} {st : BallsToSlots.KickTree.State P α} (hfree0 : FreeDepthZero st)
    (hx : Fin (2 ^ P.hashBits)) {d : Fin (P.depth + 1)} (hd : d.val ≠ 0) :
    minOptionNat ((P.findFree st hx d).map Fin.val)
        ((Fin.find? fun r : Fin P.slotCount =>
          decide (P.InBin hx d r) && decide (P.depth + 1 - d.val ≤ coDepthOf st r)).map Fin.val) =
      (P.findKick st hx d).map Fin.val := by
  unfold BallsToSlots.KickTree.Params.findFree BallsToSlots.KickTree.Params.findKick
  rw [← fin_find?_or_eq_minOptionNat]
  refine congrArg (Option.map Fin.val) (congrArg Fin.find? (funext fun r => ?_))
  rw [← Bool.and_or_distrib_left]
  refine congrArg (decide (P.InBin hx d r) && ·) (Bool.eq_iff_iff.mpr ?_).symm
  rw [decide_eq_true_eq, Bool.or_eq_true, decide_eq_true_eq]
  exact slotDepth_lt_iff_free_or_coDepth hfree0 hd r

private theorem cubbyBinSize_lt_b {w k : ℕ} {icx : IntraCubbyCtx} (henv : IntraCubbyEnv w icx)
    (d_lvl : Fin ((BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).depth + 1)) (hd0 : d_lvl.val ≠ 0) :
    (BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)).binSize d_lvl <
      icx.frp.b := by
  have hell : 65 ≤ icx.ell := henv.ltpEnv.ell_ge
  have hle_G : (BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).binSize d_lvl ≤ cubbyCoDepthG icx.ell :=
    Nat.le_of_dvd ((by decide : 0 < 2).trans_le (two_le_cubbyCoDepthG (by omega)))
      (cubbyBinSize_dvd_coDepthG d_lvl hd0)
  have hG_ub := cubbyCoDepthG_le (by omega : 0 < icx.ell)
  have h67 : 65 * icx.ell ^ 6 ≤ icx.ell ^ 7 :=
    (Nat.mul_le_mul_right _ hell).trans_eq (by rw [Nat.mul_comm, ← Nat.pow_succ])
  have hpos : 0 < icx.ell ^ 6 := Nat.pow_pos (by omega)
  have hpow : 46656 * icx.ell ^ 6 < 65536 * icx.ell ^ 7 := by omega
  exact (hle_G.trans hG_ub).trans_lt (hpow.trans_le henv.pow7_le_b)

private structure CubbyCoDepthSliceGeom (ell G cubbySz fc binStart bS sc subStart : ℕ) : Prop where
  bin_end_le : binStart + bS ≤ cubbySz
  sc_lt : sc < fc.succ * (cubbySz / G)
  sub_end_le : subStart + bS ≤ G

private theorem cubbyCoDepth_slice_geom {ell G fc sPref bS : ℕ}
    (hell : 65 ≤ ell) (hG_eq : G = cubbyCoDepthG ell) (_hbS_pos : 0 < bS)
    (hbS_dvd : bS ∣ G) (hsP : sPref < 2 ^ (6 * ell)) :
    CubbyCoDepthSliceGeom ell G (2 ^ (6 * ell)) fc ((sPref / bS) * bS) bS
      ((fc * 2 ^ (6 * ell) + (sPref / bS) * bS) / G)
      ((fc * 2 ^ (6 * ell) + (sPref / bS) * bS) % G) := by
  have hG_pos : 0 < G := hG_eq ▸ (by decide : 0 < 2).trans_le (two_le_cubbyCoDepthG (by omega))
  obtain ⟨mQ, hmQ⟩ := hG_eq ▸ cubbyCoDepthG_dvd (by omega : 6 ≤ ell)
  obtain ⟨mG, hmG⟩ := hbS_dvd
  have hmC : 2 ^ (6 * ell) = bS * (mG * mQ) := by rw [hmQ, hmG, Nat.mul_assoc]
  have hbs_add := Nat.mul_le_mul_right bS (Nat.div_lt_of_lt_mul (by rwa [← hmC]))
  rw [Nat.add_one_mul, Nat.mul_comm (mG * mQ) bS, ← hmC] at hbs_add
  refine ⟨hbs_add, hmQ ▸ (Nat.mul_div_cancel_left mQ hG_pos).symm ▸ Nat.div_lt_of_lt_mul ?_, ?_⟩
  · rw [Nat.mul_left_comm G fc.succ mQ, Nat.add_one_mul fc (G * mQ), ← hmQ]
    exact Nat.add_lt_add_left ((Nat.div_mul_le_self sPref bS).trans_lt hsP) _
  · rw [hmC, ← Nat.mul_assoc, Nat.mul_comm fc bS, Nat.mul_assoc bS, Nat.mul_comm (sPref / bS) bS,
      ← Nat.mul_add bS, hmG, Nat.mul_mod_mul_left, Nat.mul_comm bS, ← Nat.add_one_mul,
      Nat.mul_comm bS mG]
    exact Nat.mul_le_mul_right _ (Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 =>
      Nat.ne_of_gt hG_pos (hmG.trans ((congrArg (bS * ·) h0).trans (Nat.mul_zero bS)))))

private theorem cubbyFindCoDepth_subArr_eq {α : Type*} {w : ℕ} {icx : IntraCubbyCtx} {k : ℕ}
    (henv : IntraCubbyEnv w icx) {arr : ℕ → MiniArray ℕ icx.coDepthG} {fc : ℕ}
    {st : BallsToSlots.KickTree.State
      (BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)) α}
    (hco_entries : ∀ r : Fin (BallsToSlots.KickTree.standardParams (6 * icx.ell)
        (cubbyKickDepth k)).slotCount,
      let gIdx := fc * 2 ^ (6 * icx.ell) + r.val
      (arr (gIdx / icx.coDepthG)).read
        ⟨gIdx % icx.coDepthG, Nat.mod_lt _ henv.coDepthG_pos⟩ = coDepthOf st r)
    {binStart bS : ℕ} (hbs_add : binStart + bS ≤ 2 ^ (6 * icx.ell))
    (hsub_end : (fc * 2 ^ (6 * icx.ell) + binStart) % icx.coDepthG + bS ≤ icx.coDepthG)
    (j : Fin bS) :
    (subMiniArray (arr ((fc * 2 ^ (6 * icx.ell) + binStart) / icx.coDepthG))
      ((fc * 2 ^ (6 * icx.ell) + binStart) % icx.coDepthG) bS hsub_end).read j =
      coDepthOf st ⟨binStart + j.val, (Nat.add_lt_add_left j.isLt _).trans_le hbs_add⟩ := by
  set globBin := fc * 2 ^ (6 * icx.ell) + binStart
  have hj_sub : globBin % icx.coDepthG + j.val < icx.coDepthG :=
    (Nat.add_lt_add_left j.isLt _).trans_le hsub_end
  have hglob_eq : fc * 2 ^ (6 * icx.ell) + (binStart + j.val) =
      icx.coDepthG * (globBin / icx.coDepthG) + (globBin % icx.coDepthG + j.val) := by
    have := Nat.div_add_mod globBin icx.coDepthG
    omega
  have hce := hco_entries ⟨binStart + j.val, (Nat.add_lt_add_left j.isLt _).trans_le hbs_add⟩
  dsimp only at hce
  rw [← hce, read_subMiniArray]
  simp only [MiniArray.read, hglob_eq, Nat.mul_add_div henv.coDepthG_pos, Nat.mul_add_mod,
    Nat.div_eq_of_lt hj_sub, Nat.mod_eq_of_lt hj_sub, Nat.add_zero, globBin]

private theorem cubbyFindCoDepth_pure_tail {w : ℕ} {s : Memory.State}
    {bS b thr binStart cubbySz : ℕ} (hbS_lt_b : bS < b) (hbin_le : binStart + bS ≤ cubbySz)
    (subArr : MiniArray ℕ bS)
    (hres_eq : findKickPure b (packCombined4 subArr) bS thr =
      match Fin.find? (fun j : Fin bS => decide (thr ≤ subArr.read j)) with
      | some j => j.val
      | none => b) :
    Memory.FramedTriple w s
      (let pos := findKickPure b (packCombined4 subArr) bS thr
       if pos < bS then
         let rem := cubbySz - binStart
         if pos < rem then pure (some (binStart + pos)) else pure none
       else pure none)
      0 ∅ fun res t =>
        t = s ∧ res = match Fin.find? fun j : Fin bS => decide (thr ≤ subArr.read j) with
          | none => none
          | some j => some (binStart + j.val) := by
  dsimp only
  rw [hres_eq]
  cases Fin.find? (fun j : Fin bS => decide (thr ≤ subArr.read j)) with
  | none =>
    simp only [Nat.not_lt.mpr hbS_lt_b.le, ↓reduceIte]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
  | some j₀ =>
    have hj₀_lt : j₀.val < bS := j₀.isLt
    have hj₀_rem : j₀.val < cubbySz - binStart :=
      Nat.lt_sub_of_add_lt (by omega)
    simp only [hj₀_lt, hj₀_rem, ↓reduceIte]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

private structure CubbyTreeRel {α : Type*} (w : ℕ) (icx : IntraCubbyCtx) (k : ℕ)
    (s : Memory.State) (arr : ℕ → MiniArray ℕ icx.coDepthG) (fc : ℕ)
    (st : BallsToSlots.KickTree.State
      (BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)) α) : Prop where
  pre : IntraCubbyPre w icx s
  frp_rep : FRTablesRep icx.frp s.mem
  co_vba : VarBitArrayRep icx.coVBA arr s.mem
  lvl_rep : LevelTabsRep icx.ltp k s.mem
  fc_lt : fc < icx.numCubbies
  free0 : FreeDepthZero st
  tree_valid : (extractFreeTree icx.ftp s.mem fc).Valid
  tree_occ : ∀ r : Fin (BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).slotCount,
    (extractFreeTree icx.ftp s.mem fc).isFree r.val = (st.assignment.occupant r).isNone
  co_entries : ∀ r : Fin (BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).slotCount,
    let gIdx := fc * 2 ^ (6 * icx.ell) + r.val
    (arr (gIdx / icx.coDepthG)).read
      ⟨gIdx % icx.coDepthG, Nat.mod_lt _ pre.env.coDepthG_pos⟩ = coDepthOf st r

private theorem cubbyFindCoDepth_subArr_pk {α : Type*} {w : ℕ} {icx : IntraCubbyCtx} {k : ℕ}
    {s : Memory.State} {arr : ℕ → MiniArray ℕ icx.coDepthG} {fc : ℕ}
    {st : BallsToSlots.KickTree.State
      (BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)) α}
    (hrel : CubbyTreeRel w icx k s arr fc st)
    (hx : Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).hashBits))
    (d_lvl : Fin ((BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).depth + 1)) (hd0 : d_lvl.val ≠ 0) :
    let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)
    let bS := P.binSize d_lvl
    let sPref := (P.preferredSlot hx).val
    let binStart := (sPref / bS) * bS
    let sc := (fc * 2 ^ (6 * icx.ell) + binStart) / icx.coDepthG
    let subStart := (fc * 2 ^ (6 * icx.ell) + binStart) % icx.coDepthG
    ∃ (hgeom : CubbyCoDepthSliceGeom icx.ell icx.coDepthG (2 ^ (6 * icx.ell)) fc
        binStart bS sc subStart),
      sc < vbaNumSc icx.coVBA ∧
      icx.coDepthG + nibblePref (arr sc) icx.coDepthG ≤ icx.frp.b ∧
      bS + 5 * nibblePref (subMiniArray (arr sc) subStart bS hgeom.sub_end_le) bS ≤ icx.frp.b / 2 ∧
      packCombined4 (subMiniArray (arr sc) subStart bS hgeom.sub_end_le) < icx.frp.powBHalf ∧
      (∀ j : Fin bS, (subMiniArray (arr sc) subStart bS hgeom.sub_end_le).read j =
        coDepthOf st ⟨binStart + j.val, (Nat.add_lt_add_left j.isLt _).trans_le
          hgeom.bin_end_le⟩) := by
  have hell : 65 ≤ icx.ell := hrel.pre.env.ltpEnv.ell_ge
  have hbS_dvd := hrel.pre.env.coDepthG_eq ▸ cubbyBinSize_dvd_coDepthG d_lvl hd0
  have hgeom := cubbyCoDepth_slice_geom (fc := fc) hell hrel.pre.env.coDepthG_eq
    (Nat.two_pow_pos _) hbS_dvd (BallsToSlots.KickTree.Params.preferredSlot _ hx).isLt
  have hsc := hgeom.sc_lt.trans_le (Nat.mul_le_mul_right _ hrel.fc_lt)
  have hsub := cubbyFindCoDepth_subArr_eq hrel.pre.env hrel.co_entries hgeom.bin_end_le
    hgeom.sub_end_le
  have hfit_sub := nibblePref_five_le_half hell hrel.pre.env.pow7_le_b ((Nat.le_of_dvd
    hrel.pre.env.coDepthG_pos hbS_dvd).trans (hrel.pre.env.coDepthG_eq ▸
      cubbyCoDepthG_le (by omega))) _ fun j =>
    (hsub j).trans_lt ((coDepthOf_le_depth st _).trans_lt (cubbyDepth_lt_ell (by omega) k))
  exact ⟨hgeom, hsc, (hrel.co_vba.choose_spec.choose_spec.1 _ hsc).trans (Nat.div_le_self _ _),
    hfit_sub, hrel.pre.frpValid.powBHalf_eq ▸ (packCombined4_lt _).trans_le
      (Nat.pow_le_pow_right two_pos hfit_sub), hsub⟩

private theorem framedTriple_cubbyFindCoDepthGen {α : Type*} {w : ℕ} {icx : IntraCubbyCtx} {k : ℕ}
    {s : Memory.State} {arr : ℕ → MiniArray ℕ icx.coDepthG} {fc : ℕ}
    {st : BallsToSlots.KickTree.State
      (BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)) α}
    (hrel : CubbyTreeRel w icx k s arr fc st)
    (hx : Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).hashBits))
    (d_lvl : Fin ((BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).depth + 1)) (hd0 : d_lvl.val ≠ 0) :
    let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)
    let coProg := cubbyFindCoDepthGenProg
      ((⟨icx, fc, (P.preferredSlot hx).val⟩, P.binSize d_lvl), P.depth + 1 - d_lvl.val)
    Memory.FramedTriple w s coProg 12 ∅ fun res t =>
      t = s ∧ res = (Fin.find? fun r : Fin P.slotCount =>
        decide (P.InBin hx d_lvl r) && decide (P.depth + 1 - d_lvl.val ≤ coDepthOf st r)).map
          Fin.val := by
  obtain rfl : icx.frp.w = w := hrel.pre.env.ltpEnv.w_eq
  let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)
  obtain ⟨hgeom, hsc, hfit_A, hfit_sub, hpk, hsub_read⟩ :=
    cubbyFindCoDepth_subArr_pk hrel hx d_lvl hd0
  have hbS_lt := cubbyBinSize_lt_b hrel.pre.env d_lvl hd0
  have hthr_lt : (BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).depth + 1 - d_lvl.val < icx.frp.b := (Nat.sub_le _ _).trans_lt
    ((Nat.succ_le_of_lt (cubbyDepth_lt_ell (Nat.lt_of_lt_of_le (by decide)
      hrel.pre.env.ltpEnv.ell_ge) k)).trans_lt (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _
        (by decide)) hrel.pre.env.ltpEnv.eight_ell_lt_b))
  have hslot_lt : ((BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).preferredSlot hx).val < 2 ^ (6 * icx.ell) := (P.preferredSlot hx).isLt
  simp only [cubbyFindCoDepthGenProg, Nat.one_shiftLeft, Nat.two_pow_pos _,
    hbS_lt, hthr_lt, hrel.fc_lt, hslot_lt, hrel.pre.env.coDepthG_pos, ↓reduceIte, pure_bind]
  refine Memory.FramedTriple.call_eq ((framedTriple_vbaReadSubChunkWordsGen hrel.pre.coVBA_pre
    hrel.co_vba hsc).mono le_rfl fun _ _ h => ⟨h.2, h.1⟩) (Set.empty_subset _) (c₂ := 6) ?_
  refine Memory.FramedTriple.call_eq ((extractSubArrayPackedGenProg_framedTriple hrel.pre.frpValid
    hrel.frp_rep _ hfit_A hgeom.sub_end_le (hfit_sub.trans (Nat.div_le_self _ _))).mono
    le_rfl fun _ _ h => ⟨h.2, h.1⟩) (Set.empty_subset _) (c₂ := 2) ?_
  simp only [hpk, ↓reduceIte]
  refine Memory.FramedTriple.call_eq ((framedTriple_lookupFindKick hrel.pre.frpValid hrel.frp_rep
    hpk hbS_lt hthr_lt).mono le_rfl fun _ _ h => ⟨h.2, h.1⟩) (Set.empty_subset _)
    (c₂ := 0) ?_
  rw [fin_find?_interval_eq (N := P.slotCount) hgeom.bin_end_le
    (fun r => decide (P.InBin hx d_lvl r))
    (fun r => decide_eq_true_iff.trans (div_eq_iff_interval (Nat.two_pow_pos _))) _ _
    fun j => congrArg (fun x => decide (P.depth + 1 - d_lvl.val ≤ x)) (hsub_read j)]
  exact cubbyFindCoDepth_pure_tail hbS_lt hgeom.bin_end_le _
    (findKickPure_packCombined4_eq _ (hfit_sub.trans (Nat.div_le_self _ _)) _)

private def minOptionNatGenProg (p : Option ℕ × Option ℕ) : Memory.Prog (Option ℕ) := do
  let o1 ← pure p.1
  let o2 ← pure p.2
  match o1 with
  | some rf =>
    match o2 with
    | some rc =>
      let best ← pure (if rf ≤ rc then rf else rc)
      pure (some best)
    | none => pure (some rf)
  | none =>
    match o2 with
    | some rc => pure (some rc)
    | none => pure none

private theorem realizesBounded_minOptionNatGen :
    RealizesBounded .exact minOptionNatGenProg
      (WordEncoding.encode (α := Option ℕ × Option ℕ))
      (WordEncoding.encode (α := Option ℕ))
      (fun w _ _ => 0 < w)
      (fun _ _ => 0) := by
  unfold minOptionNatGenProg
  realize []
  all_goals
    have hw_pow := @Nat.lt_two_pow_self w
    unfold Fits at *
    omega

private def icxReadDepthGenProg (icx : IntraCubbyCtx) : Memory.Prog ℕ := do
  let offL ← pure (icx.frp.offPop + icx.regWords)
  let ltp : LevelTabsParams := ⟨icx.frp, offL, icx.ell⟩
  readCubbyDepthGenProg ltp

private theorem realizesBounded_icxReadDepthGen :
    RealizesBounded .exact icxReadDepthGenProg intraCubbyCtxWords (WordEncoding.encode (α := ℕ))
      (fun w icx _ => LevelTabsEnv w icx.ltp) (fun _ _ => 0) := by
  unfold icxReadDepthGenProg
  realize [realizesBounded_readCubbyDepthGen]
  all_goals
    have hEq : d.frp.w = w := h.w_eq
    subst hEq
    have hw : 0 < d.frp.w := h.w_pos
    have h8e : 8 * d.ell < d.frp.b := h.eight_ell_lt_b
    have h4b : 4 * d.frp.b < d.frp.w := h.four_b_lt_w
    have hfitL : Fits d.frp.w (d.frp.base + (d.frp.offPop + d.regWords) +
      packedWords (d.ell + 2) d.ell d.frp.w) := h.fits_lvl
    have hw_pow := @Nat.lt_two_pow_self d.frp.w
  all_goals unfold Fits at *
  all_goals first | exact h | omega

private def icxReadOptBinSizeGenProg (d : IntraCubbyCtx × ℕ) : Memory.Prog ℕ := do
  let offL ← pure (d.1.frp.offPop + d.1.regWords)
  let ltp : LevelTabsParams := ⟨d.1.frp, offL, d.1.ell⟩
  readCubbyOptBinSizeGenProg (ltp, d.2)

private theorem realizesBounded_icxReadOptBinSizeGen :
    RealizesBounded .exact icxReadOptBinSizeGenProg
      (appendWords intraCubbyCtxWords wordWords) (WordEncoding.encode (α := ℕ))
      (fun w d _ => LevelTabsEnv w d.1.ltp) (fun _ _ => 0) := by
  unfold icxReadOptBinSizeGenProg
  realize [realizesBounded_readCubbyOptBinSizeGen]
  all_goals
    have hEq : d.1.frp.w = w := h.w_eq
    subst hEq
    have hw : 0 < d.1.frp.w := h.w_pos
    have h8e : 8 * d.1.ell < d.1.frp.b := h.eight_ell_lt_b
    have h4b : 4 * d.1.frp.b < d.1.frp.w := h.four_b_lt_w
    have hfitL : Fits d.1.frp.w (d.1.frp.base + (d.1.frp.offPop + d.1.regWords) +
      packedWords (d.1.ell + 2) d.1.ell d.1.frp.w) := h.fits_lvl
    have hw_pow := @Nat.lt_two_pow_self d.1.frp.w
  all_goals unfold Fits at *
  all_goals first | exact h | omega

private def cubbyFindKickFreeSubProg (d : CubbyQueryInput × ℕ) :
    Memory.Prog (Option ℕ) := do
  let icx := d.1.icx
  if d.1.fc < icx.numCubbies then
    let bTree ← pure (1 <<< icx.ell)
    let offT ← pure (icx.frp.offPop + 8 * icx.regWords)
    let ftp : FreeTreeParams :=
      ⟨icx.frp, bTree, icx.nodeChunks, offT, icx.regWords, icx.maxNodeIdx⟩
    let res ← freeTreeFindInRangeGenProg (ftp, (d.1.fc, (d.1.sPref, d.2)))
    let sh6 ← pure (6 * icx.ell)
    let pow6 ← pure (1 <<< sh6)
    if res < pow6 then pure (some res) else pure none
  else
    pure none

private theorem intraCubbyPre_arith_bounds {w : ℕ} {icx : IntraCubbyCtx} {s : Memory.State}
    (hpre : IntraCubbyPre w icx s) :
    icx.frp.w = w ∧ 0 < icx.frp.w ∧ 65 ≤ icx.ell ∧
      8 * icx.ell < icx.frp.b ∧ 4 * icx.frp.b < icx.frp.w :=
  let h := hpre.env.ltpEnv
  ⟨h.w_eq, h.w_eq.symm ▸ h.w_pos, h.ell_ge, h.eight_ell_lt_b, h.w_eq.symm ▸ h.four_b_lt_w⟩

private theorem realizesBounded_cubbyFindKickFreeSub :
    RealizesBounded .exact cubbyFindKickFreeSubProg
      (appendWords cubbyQueryInputWords wordWords) (WordEncoding.encode (α := Option ℕ))
      (fun w d s => IntraCubbyPre w d.1.icx s) (fun _ _ => 0) := by
  unfold cubbyFindKickFreeSubProg
  realize [realizesBounded_freeTreeFindInRangeGen]
  all_goals
    rcases d with ⟨q, bS⟩
    dsimp only [IntraCubbyCtx.ftp] at *
    have henv := h.env
    obtain ⟨hEq, hw, hell, h8e, h4b⟩ := intraCubbyPre_arith_bounds h
    subst hEq
    have hw_pow := @Nat.lt_two_pow_self q.icx.frp.w
    have h6e_lt_w : 6 * q.icx.ell < q.icx.frp.w := by omega
    have hft := henv.fits_tree
    unfold Fits at *
  all_goals first
    | exact rfl
    | exact h.ftp_valid
    | exact (Nat.mul_le_mul_right ((1 <<< q.icx.ell) ^ 6)
        (by omega : q.fc + 1 ≤ q.icx.numCubbies)).trans henv.cubbies_le_tree
    | (rw [Nat.one_shiftLeft]
       exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
    | omega

private theorem fin_find?_map_val_cast {N₁ N₂ : ℕ} (h : N₁ = N₂) (Q : ℕ → Bool) :
    (Fin.find? fun r : Fin N₁ => Q r.val).map Fin.val =
      (Fin.find? fun r : Fin N₂ => Q r.val).map Fin.val := by
  subst h
  rfl

private theorem findFree_extractFreeTree_eq {α : Type*} {icx : IntraCubbyCtx} {k : ℕ}
    {mem : ℕ → ℕ} {fc : ℕ}
    {st : BallsToSlots.KickTree.State
      (BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)) α}
    (htree_occ : ∀ r : Fin (BallsToSlots.KickTree.standardParams (6 * icx.ell)
        (cubbyKickDepth k)).slotCount,
      (extractFreeTree icx.ftp mem fc).isFree r.val = (st.assignment.occupant r).isNone)
    (hx : Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).hashBits))
    (d_lvl : Fin ((BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).depth + 1)) :
    let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)
    let bS := if d_lvl.val = 0 then 0 else P.binSize d_lvl
    ((Fin.find? fun r : Fin (icx.ftp.B ^ 6) =>
      (extractFreeTree icx.ftp mem fc).isFree r.val &&
        decide (bS = 0 ∨ ((P.preferredSlot hx).val / bS * bS ≤ r.val ∧
          r.val < (P.preferredSlot hx).val / bS * bS + bS))).map Fin.val) =
      (P.findFree st hx d_lvl).map Fin.val := by
  intro P bS
  have hslot_eq : icx.ftp.B ^ 6 = P.slotCount := by
    change (1 <<< icx.ell) ^ 6 = 2 ^ (6 * icx.ell)
    rw [Nat.one_shiftLeft, ← Nat.pow_mul, Nat.mul_comm]
  rw [fin_find?_map_val_cast hslot_eq (fun r => (extractFreeTree icx.ftp mem fc).isFree r &&
    decide (bS = 0 ∨ ((P.preferredSlot hx).val / bS * bS ≤ r ∧
      r < (P.preferredSlot hx).val / bS * bS + bS)))]
  refine congrArg (Option.map Fin.val) (congrArg Fin.find? (funext fun r => ?_))
  rw [htree_occ r, Bool.and_comm]
  refine congrArg (· && (st.assignment.occupant r).isNone) ?_
  by_cases hd0 : d_lvl.val = 0
  · have hd_z : d_lvl = ⟨0, Nat.zero_lt_succ P.depth⟩ := Fin.ext hd0
    simp only [bS, ↓reduceIte, true_or, decide_true, hd_z, P.inBin_zero]
  · have hbS_pos : 0 < P.binSize d_lvl := Nat.two_pow_pos _
    simp only [bS, hd0, ↓reduceIte]
    exact decide_eq_decide.mpr
      ((or_iff_right (Nat.ne_of_gt hbS_pos)).trans (div_eq_iff_interval hbS_pos).symm)

private theorem ftp_B_pow6_eq {ell : ℕ} : (1 <<< ell) ^ 6 = 2 ^ (6 * ell) := by
  rw [Nat.one_shiftLeft, ← Nat.pow_mul, Nat.mul_comm]

private theorem framedTriple_clamp_opt {w N M : ℕ} {s : Memory.State} (hNM : N = M)
    (opt : Option (Fin N)) :
    Memory.FramedTriple w s
      (let r := (opt.map Fin.val).getD M
       if r < M then pure (some r) else pure none) 0 ∅ fun res t =>
      t = s ∧ res = opt.map Fin.val := by
  cases opt with
  | none =>
    simp only [Option.map_none, Option.getD_none, Nat.lt_irrefl, ↓reduceIte]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
  | some r₀ =>
    have hr₀ : r₀.val < M := hNM ▸ r₀.isLt
    simp only [Option.map_some, Option.getD_some, hr₀, ↓reduceIte]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

private theorem framedTriple_cubbyFindKickFreeSub {α : Type*} {w : ℕ} {icx : IntraCubbyCtx} {k : ℕ}
    {s : Memory.State} {arr : ℕ → MiniArray ℕ icx.coDepthG} {fc : ℕ}
    {st : BallsToSlots.KickTree.State
      (BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)) α}
    (hrel : CubbyTreeRel w icx k s arr fc st)
    (hx : Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).hashBits))
    (d_lvl : Fin ((BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).depth + 1)) :
    let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)
    let bS := if d_lvl.val = 0 then 0 else P.binSize d_lvl
    Memory.FramedTriple w s
      (cubbyFindKickFreeSubProg (⟨icx, fc, (P.preferredSlot hx).val⟩, bS))
      (42 * icx.nodeChunks) ∅ fun res t =>
        t = s ∧ res = (P.findFree st hx d_lvl).map Fin.val := by
  have hwEq := hrel.pre.env.ltpEnv.w_eq
  subst hwEq
  let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)
  let bS := if d_lvl.val = 0 then 0 else P.binSize d_lvl
  have hB6_eq : icx.ftp.B ^ 6 = 2 ^ (6 * icx.ell) := ftp_B_pow6_eq
  have hbin : bS = 0 ∨ (bS ≤ icx.ftp.frp.b ∧ (P.preferredSlot hx).val < icx.ftp.B ^ 6) := by
    by_cases hd0 : d_lvl.val = 0
    · exact Or.inl (by simp only [bS, hd0, ↓reduceIte])
    · refine Or.inr ⟨?_, hB6_eq.symm ▸ (P.preferredSlot hx).isLt⟩
      simp only [bS, hd0, ↓reduceIte]
      exact (cubbyBinSize_lt_b hrel.pre.env d_lvl hd0).le
  unfold cubbyFindKickFreeSubProg
  dsimp only [IntraCubbyCtx.ftp]
  simp only [hrel.fc_lt, ↓reduceIte, pure_bind]
  refine Memory.FramedTriple.call_eq ((framedTriple_freeTreeFindInRangeGen hrel.pre.ftp_valid
    hrel.frp_rep ((Nat.mul_le_mul_right _ hrel.fc_lt).trans hrel.pre.env.cubbies_le_tree)
    hrel.tree_valid hbin).mono le_rfl fun _ _ h => ⟨h.2, h.1⟩)
    (Set.empty_subset _) (c₂ := 0) ?_
  rw [findFree_extractFreeTree_eq hrel.tree_occ hx d_lvl, Nat.one_shiftLeft (6 * icx.ell), hB6_eq]
  exact framedTriple_clamp_opt (show P.slotCount = 2 ^ (6 * icx.ell) from rfl)
    (P.findFree st hx d_lvl)

private theorem cubbyFindKick_nz_ft {α : Type*} {w : ℕ} {icx : IntraCubbyCtx} {k : ℕ}
    {s : Memory.State} {arr : ℕ → MiniArray ℕ icx.coDepthG} {fc : ℕ}
    {st : BallsToSlots.KickTree.State
      (BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)) α}
    (hrel : CubbyTreeRel w icx k s arr fc st)
    (hx : Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).hashBits))
    (d_lvl : Fin ((BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).depth + 1)) (hd0 : d_lvl.val ≠ 0) :
    let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)
    let q : CubbyQueryInput := ⟨icx, fc, (P.preferredSlot hx).val⟩
    Memory.FramedTriple w s
      (do
        let D ← icxReadDepthGenProg icx
        if d_lvl.val ≤ D ∧ D < icx.ell then
          let bS ← icxReadOptBinSizeGenProg (icx, d_lvl.val)
          let optFree ← cubbyFindKickFreeSubProg (q, bS)
          let thr ← pure (D + 1 - d_lvl.val)
          let optCo ← cubbyFindCoDepthGenProg ((q, bS), thr)
          minOptionNatGenProg (optFree, optCo)
        else pure none)
      (42 * icx.nodeChunks + 16) ∅ fun res t =>
        t = s ∧ res = (P.findKick st hx d_lvl).map Fin.val := by
  obtain rfl : icx.frp.w = w := hrel.pre.env.ltpEnv.w_eq
  let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)
  have hD_lt_e := cubbyDepth_lt_ell (Nat.lt_of_lt_of_le (by decide) hrel.pre.env.ltpEnv.ell_ge) k
  dsimp only [icxReadDepthGenProg, icxReadOptBinSizeGenProg, IntraCubbyCtx.ltp] at hD_lt_e ⊢
  refine (Memory.FramedTriple.call_eq ((framedTriple_readCubbyDepthGen hrel.pre.env.ltpEnv
    hrel.lvl_rep hrel.pre.haL).mono le_rfl fun _ _ h => ⟨h.2, h.1⟩) (Set.empty_subset _)
    (c₂ := 2 + (42 * icx.nodeChunks + 12)) ?_).mono (by omega) fun _ _ h => h
  simp only [Nat.lt_succ_iff.mp d_lvl.isLt, hD_lt_e, and_self, ↓reduceIte, pure_bind]
  refine Memory.FramedTriple.call_eq ((framedTriple_readCubbyOptBinSizeGen hrel.pre.env.ltpEnv
    hrel.lvl_rep hrel.pre.haL d_lvl).mono le_rfl fun _ _ h => ⟨h.2, h.1⟩) (Set.empty_subset _) ?_
  have hff := framedTriple_cubbyFindKickFreeSub hrel hx d_lvl
  simp only [hd0, ↓reduceIte] at hff ⊢
  refine Memory.FramedTriple.call_eq (hff.mono le_rfl fun _ _ h => ⟨h.2, h.1⟩)
    (Set.empty_subset _) ?_
  refine Memory.FramedTriple.call_eq ((framedTriple_cubbyFindCoDepthGen hrel hx d_lvl hd0).mono
    le_rfl fun _ _ h => ⟨h.2, h.1⟩) (Set.empty_subset _) (c₂ := 0) ?_
  unfold minOptionNatGenProg
  simp only [pure_bind, ← minOptionNat_findFree_coDepth_eq_findKick hrel.free0 hx hd0]
  cases (P.findFree st hx d_lvl).map Fin.val <;> cases ((Fin.find? fun r : Fin P.slotCount =>
      decide (P.InBin hx d_lvl r) && decide (P.depth + 1 - d_lvl.val ≤ coDepthOf st r)).map
        Fin.val) <;> exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-- Width-free `O(nodeChunks)` deterministic Word-RAM subroutine computing
`(P.findKick st hx d_lvl).map Fin.val` inside cubby `d.q.fc`. -/
def cubbyFindKickGenProg (d : CubbyLevelInput) : Memory.Prog (Option ℕ) := do
  if d.dVal = 0 then
    pure none
  else
    let D ← icxReadDepthGenProg d.q.icx
    if d.dVal ≤ D ∧ D < d.q.icx.ell then
      let bS ← icxReadOptBinSizeGenProg (d.q.icx, d.dVal)
      let optFree ← cubbyFindKickFreeSubProg (d.q, bS)
      let thr ← pure (D + 1 - d.dVal)
      let optCo ← cubbyFindCoDepthGenProg ((d.q, bS), thr)
      minOptionNatGenProg (optFree, optCo)
    else
      pure none

/-- Frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`) certificate for
`cubbyFindKickGenProg`. -/
theorem realizesBounded_cubbyFindKickGen :
    RealizesBounded .exact cubbyFindKickGenProg cubbyLevelInputWords
      (WordEncoding.encode (α := Option ℕ))
      (fun w d s => IntraCubbyPre w d.q.icx s) (fun _ _ => 0) := by
  unfold cubbyFindKickGenProg
  realize [realizesBounded_icxReadDepthGen, realizesBounded_icxReadOptBinSizeGen,
    realizesBounded_cubbyFindKickFreeSub, realizesBounded_cubbyFindCoDepthGen,
    realizesBounded_minOptionNatGen]
  all_goals
    have henv := h.env
    have hEq : d.q.icx.frp.w = w := henv.ltpEnv.w_eq
    subst hEq
    have hw : 0 < d.q.icx.frp.w := henv.ltpEnv.w_pos
    have h8e : 8 * d.q.icx.ell < d.q.icx.frp.b := henv.ltpEnv.eight_ell_lt_b
    have h4b : 4 * d.q.icx.frp.b < d.q.icx.frp.w := henv.ltpEnv.four_b_lt_w
    have hell_lt : d.q.icx.ell < 2 ^ d.q.icx.frp.w :=
      (by omega : d.q.icx.ell < d.q.icx.frp.w).trans Nat.lt_two_pow_self
    unfold Fits at *
  all_goals first
    | exact henv.ltpEnv
    | exact (h.of_frontier_le (Memory.frontier_le_clientState _ _)).of_frontier_le
        (Memory.frontier_le_clientState _ _)
    | exact ((h.of_frontier_le (Memory.frontier_le_clientState _ _)).of_frontier_le
        (Memory.frontier_le_clientState _ _)).of_frontier_le (Memory.frontier_le_clientState _ _)
    | exact hw
    | omega

/-- Read-only (`∅`-frame, `cost ≤ 42 * icx.nodeChunks + 16`) `Memory.FramedTriple` specification of
`cubbyFindKickGenProg` refining `BallsToSlots.KickTree.Params.findKick`. -/
theorem framedTriple_cubbyFindKickGen {α : Type*} {w : ℕ} {icx : IntraCubbyCtx} {k : ℕ}
    {s : Memory.State} (hpre : IntraCubbyPre w icx s) (hfr_rep : FRTablesRep icx.frp s.mem)
    {arr : ℕ → MiniArray ℕ icx.coDepthG} (hco_vba : VarBitArrayRep icx.coVBA arr s.mem)
    (hlvl_rep : LevelTabsRep icx.ltp k s.mem) {fc : ℕ} (hfc : fc < icx.numCubbies)
    {st : BallsToSlots.KickTree.State
      (BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)) α}
    (hfree0 : FreeDepthZero st) (htree_valid : (extractFreeTree icx.ftp s.mem fc).Valid)
    (htree_occ : ∀ r : Fin (BallsToSlots.KickTree.standardParams (6 * icx.ell)
        (cubbyKickDepth k)).slotCount,
      (extractFreeTree icx.ftp s.mem fc).isFree r.val = (st.assignment.occupant r).isNone)
    (hco_entries : ∀ r : Fin (BallsToSlots.KickTree.standardParams (6 * icx.ell)
        (cubbyKickDepth k)).slotCount,
      let gIdx := fc * 2 ^ (6 * icx.ell) + r.val
      (arr (gIdx / icx.coDepthG)).read
        ⟨gIdx % icx.coDepthG, Nat.mod_lt _ hpre.env.coDepthG_pos⟩ = coDepthOf st r)
    (hx : Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).hashBits))
    (d_lvl : Fin ((BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).depth + 1)) :
    let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)
    Memory.FramedTriple w s
      (cubbyFindKickGenProg ⟨⟨icx, fc, (P.preferredSlot hx).val⟩, d_lvl.val⟩)
      (42 * icx.nodeChunks + 16) ∅ fun res t =>
        t = s ∧ res = (P.findKick st hx d_lvl).map Fin.val := by
  unfold cubbyFindKickGenProg
  by_cases hd0 : d_lvl.val = 0
  · simp only [hd0, ↓reduceIte]
    exact (Memory.FramedTriple.pure (c := 0) ⟨rfl, (Option.map_eq_none_iff.mpr <|
      Fin.find?_eq_none_iff.mpr fun r => Bool.and_eq_false_iff.mpr <| Or.inr <|
        decide_eq_false_iff_not.mpr <| not_lt.mpr <| Fin.le_def.mpr
          (hd0 ▸ Nat.zero_le _)).symm⟩).mono (Nat.zero_le _) fun _ _ h => h
  · simp only [hd0, ↓reduceIte]
    exact cubbyFindKick_nz_ft ⟨hpre, hfr_rep, hco_vba, hlvl_rep, hfc, hfree0, htree_valid,
      htree_occ, hco_entries⟩ hx d_lvl hd0

/-! ### 4. Bin saturation and greedy unsat depth (`cubbyBinSatGenProg`,
`cubbyGreedyDepthGenProg`) -/

/-- Width-free `O(nodeChunks)` deterministic Word-RAM subroutine computing
`if P.binSaturated st hx d_lvl then 1 else 0`. -/
def cubbyBinSatGenProg (d : CubbyLevelInput) : Memory.Prog ℕ := do
  let optBinSz ← icxReadOptBinSizeGenProg (d.q.icx, d.dVal)
  let optFree ← cubbyFindKickFreeSubProg (d.q, optBinSz)
  match optFree with
  | some _ => pure 0
  | none =>
    let optKick ← cubbyFindKickGenProg d
    match optKick with
    | some _ => pure 0
    | none => pure 1

/-- Frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`) certificate for
`cubbyBinSatGenProg`. -/
theorem realizesBounded_cubbyBinSatGen :
    RealizesBounded .exact cubbyBinSatGenProg cubbyLevelInputWords (WordEncoding.encode (α := ℕ))
      (fun w d s => IntraCubbyPre w d.q.icx s) (fun _ _ => 0) := by
  unfold cubbyBinSatGenProg
  realize [realizesBounded_icxReadOptBinSizeGen, realizesBounded_cubbyFindKickFreeSub,
    realizesBounded_cubbyFindKickGen]
  all_goals
    dsimp only [IntraCubbyCtx.ltp] at *
    have henv := h.env
    have hEq : d.q.icx.frp.w = w := henv.ltpEnv.w_eq
    subst hEq
    have hw : 0 < d.q.icx.frp.w := henv.ltpEnv.w_pos
    have hell := henv.ltpEnv.ell_ge
    have h8e := henv.ltpEnv.eight_ell_lt_b
    have h4b := henv.ltpEnv.four_b_lt_w
    have h65_w : 2 ^ 65 < 2 ^ d.q.icx.frp.w := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    have h16w := sixteen_mul_le_two_pow d.q.icx.frp.w (by omega)
  all_goals unfold Fits at *
  all_goals first
    | exact henv.ltpEnv
    | exact h.of_frontier_le (Memory.frontier_le_clientState _ _)
    | exact (h.of_frontier_le (Memory.frontier_le_clientState _ _)).of_frontier_le
        (Memory.frontier_le_clientState _ _)
    | omega

/-- Read-only (`∅`-frame, `cost ≤ 84 * icx.nodeChunks + 18`) `Memory.FramedTriple` specification of
`cubbyBinSatGenProg` refining `BallsToSlots.KickTree.Params.binSaturated`. -/
theorem framedTriple_cubbyBinSatGen {α : Type*} {w : ℕ} {icx : IntraCubbyCtx} {k : ℕ}
    {s : Memory.State} (hpre : IntraCubbyPre w icx s) (hfr_rep : FRTablesRep icx.frp s.mem)
    {arr : ℕ → MiniArray ℕ icx.coDepthG} (hco_vba : VarBitArrayRep icx.coVBA arr s.mem)
    (hlvl_rep : LevelTabsRep icx.ltp k s.mem) {fc : ℕ} (hfc : fc < icx.numCubbies)
    {st : BallsToSlots.KickTree.State
      (BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)) α}
    (hfree0 : FreeDepthZero st) (htree_valid : (extractFreeTree icx.ftp s.mem fc).Valid)
    (htree_occ : ∀ r : Fin (BallsToSlots.KickTree.standardParams (6 * icx.ell)
        (cubbyKickDepth k)).slotCount,
      (extractFreeTree icx.ftp s.mem fc).isFree r.val = (st.assignment.occupant r).isNone)
    (hco_entries : ∀ r : Fin (BallsToSlots.KickTree.standardParams (6 * icx.ell)
        (cubbyKickDepth k)).slotCount,
      let gIdx := fc * 2 ^ (6 * icx.ell) + r.val
      (arr (gIdx / icx.coDepthG)).read
        ⟨gIdx % icx.coDepthG, Nat.mod_lt _ hpre.env.coDepthG_pos⟩ = coDepthOf st r)
    (hx : Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).hashBits))
    (d_lvl : Fin ((BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).depth + 1)) :
    let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)
    Memory.FramedTriple w s
      (cubbyBinSatGenProg ⟨⟨icx, fc, (P.preferredSlot hx).val⟩, d_lvl.val⟩)
      (84 * icx.nodeChunks + 18) ∅ fun res t =>
        t = s ∧ res = if P.binSaturated st hx d_lvl then 1 else 0 := by
  have henv := hpre.env
  have hEq := henv.ltpEnv.w_eq
  subst hEq
  let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)
  have hbs := framedTriple_readCubbyOptBinSizeGen henv.ltpEnv hlvl_rep hpre.haL d_lvl
  have hff := framedTriple_cubbyFindKickFreeSub
    ⟨hpre, hfr_rep, hco_vba, hlvl_rep, hfc, hfree0, htree_valid, htree_occ, hco_entries⟩ hx d_lvl
  have hfk := framedTriple_cubbyFindKickGen hpre hfr_rep hco_vba hlvl_rep hfc hfree0 htree_valid
    htree_occ hco_entries hx d_lvl
  unfold cubbyBinSatGenProg icxReadOptBinSizeGenProg
  dsimp only [IntraCubbyCtx.ltp] at hbs ⊢
  refine (Memory.FramedTriple.call_eq (hbs.mono le_rfl fun _ _ h => ⟨h.2, h.1⟩)
    (Set.empty_subset _) (c₂ := 84 * icx.nodeChunks + 16) ?_).mono (by omega) fun _ _ h => h
  refine (Memory.FramedTriple.call_eq (hff.mono le_rfl fun _ _ h => ⟨h.2, h.1⟩)
    (Set.empty_subset _) (c₂ := 42 * icx.nodeChunks + 16) ?_).mono (by omega) fun _ _ h => h
  unfold BallsToSlots.KickTree.Params.binSaturated
  cases P.findFree st hx d_lvl with
  | some _ =>
    exact (Memory.FramedTriple.pure (c := 0) ⟨rfl, rfl⟩).mono (Nat.zero_le _) fun _ _ h => h
  | none =>
    refine Memory.FramedTriple.call_eq (hfk.mono le_rfl fun _ _ h => ⟨h.2, h.1⟩)
      (Set.empty_subset _) (c₂ := 0) ?_
    cases P.findKick st hx d_lvl <;> exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

private theorem greedyUnsatDepth_lt_succ_iff {P : BallsToSlots.KickTree.Params} {α : Type*}
    (st : BallsToSlots.KickTree.State P α) (hx : Fin (2 ^ P.hashBits))
    {i : ℕ} (hi : i < P.depth) :
    (P.greedyUnsatDepth st hx).val < i + 1 ↔
      (P.greedyUnsatDepth st hx).val < i ∨
        P.binSaturated st hx (⟨i, hi⟩ : Fin P.depth).succ = true := by
  unfold BallsToSlots.KickTree.Params.greedyUnsatDepth
  cases hf : Fin.find? (n := P.depth) fun d => P.binSaturated st hx d.succ with
  | none =>
    have hns := Fin.find?_eq_none_iff.mp hf ⟨i, hi⟩
    simp only [Fin.val_last, hns, Bool.false_eq_true, or_false,
      show ¬(P.depth < i + 1) by omega, show ¬(P.depth < i) by omega]
  | some d₀ =>
    have hm := Fin.mem_find?_iff.mp (Option.mem_def.mpr hf)
    simp only [Fin.val_castSucc]
    refine ⟨fun hlt => ?_, fun h => h.elim (fun hlt => by omega) fun hsat =>
      Nat.lt_succ_of_le (Fin.le_def.mp (not_lt.mp fun hgt => hm.2 ⟨i, hi⟩ hgt hsat))⟩
    by_cases hlt_i : d₀.val < i
    · exact Or.inl hlt_i
    · exact Or.inr ((Fin.ext (by omega : d₀.val = i) : d₀ = ⟨i, hi⟩) ▸ hm.1)

private def greedyDepthStepGenProg (d : (CubbyQueryInput × ℕ) × (ℕ × ℕ)) :
    Memory.Prog (ℕ × ℕ) := do
  let q := d.1.1
  let D := d.1.2
  let i := d.2.1
  let best := d.2.2
  let _ ← Memory.read q.icx.frp.base
  if i < D then
    let i1 ← pure (i + 1)
    let sat ← cubbyBinSatGenProg ⟨q, i1⟩
    let nextBest ← pure (if best = D then if sat = 1 then i else D else best)
    pure (i + 1, nextBest)
  else
    pure (i, best)

private theorem one_le_memoryCost_greedyDepthStep (d : (CubbyQueryInput × ℕ) × (ℕ × ℕ))
    (s : Memory.State) :
    1 ≤ memoryCost (greedyDepthStepGenProg d) s :=
  one_le_memoryCost_liftBind _ _ s

private theorem intraCubbyPre_base_lt_and_fits {w : ℕ} {icx : IntraCubbyCtx} {s : Memory.State}
    (hpre : IntraCubbyPre w icx s) :
    icx.frp.base < s.frontier ∧ icx.frp.base < 2 ^ w := by
  have hEq : icx.frp.w = w := hpre.env.ltpEnv.w_eq
  have hfl : Fits w (icx.frp.base + (icx.frp.offPop + icx.regWords) +
    packedWords (icx.ell + 2) icx.ell w) := hpre.env.ltpEnv.fits_lvl
  subst hEq
  have hpop := hpre.frpValid.pop_in_bounds
  have hpw : 2 ≤ packedWords icx.frp.powB icx.frp.b icx.frp.w := by
    unfold packedWords
    exact Nat.le_add_left 2 _
  unfold Fits at hfl
  exact ⟨by omega, by omega⟩

private theorem realizesBounded_greedyDepthStepGen :
    RealizesBounded .exact greedyDepthStepGenProg
      (appendWords (appendWords cubbyQueryInputWords wordWords) (WordEncoding.encode (α := ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => IntraCubbyPre w d.1.1.icx s ∧ d.1.2 < d.1.1.icx.ell) (fun _ _ => 0) := by
  unfold greedyDepthStepGenProg
  realize [realizesBounded_cubbyBinSatGen]
  all_goals
    obtain ⟨hpre, hD⟩ := h
    obtain ⟨hEq, hw, hell, h8e, h4b⟩ := intraCubbyPre_arith_bounds hpre
    subst hEq
    have ⟨hbase_lt, hbase_w⟩ := intraCubbyPre_base_lt_and_fits hpre
    have hi_fit : Fits d.1.1.icx.frp.w d.2.1 := hwords 19
    have hbest_fit : Fits d.1.1.icx.frp.w d.2.2 := hwords 20
    have hw_pow := @Nat.lt_two_pow_self d.1.1.icx.frp.w
    unfold Fits at *
  all_goals first
    | omega

private def greedyDepthIterGenProg :
    ((CubbyQueryInput × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((env, st), fuel) => iterate greedyDepthStepGenProg env fuel st

private theorem realizesBounded_greedyDepthIterGen :
    RealizesBounded .exact greedyDepthIterGenProg
      ((((appendWords cubbyQueryInputWords wordWords).prodMap
        (WordEncoding.encode (α := ℕ × ℕ))).trans
          (Fin.appendEquiv 19 2).toEmbedding).prodMap
        (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding |>.trans
          (Fin.appendEquiv (19 + 2) 1).toEmbedding)
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w ((env, st), fuel) s =>
        iterationSafe greedyDepthStepGenProg
          (fun w' x s' => IntraCubbyPre w' x.1.1.icx s' ∧ x.1.2 < x.1.1.icx.ell) w env fuel st s)
      (fun _ _ => 0) :=
  RealizesBounded.iterate₀ (appendWords cubbyQueryInputWords wordWords)
    (WordEncoding.encode (α := ℕ × ℕ)) realizesBounded_greedyDepthStepGen
    one_le_memoryCost_greedyDepthStep

private theorem greedyDepthStep_framedTriple {α : Type*} {w : ℕ} {icx : IntraCubbyCtx} {k : ℕ}
    {s : Memory.State} {arr : ℕ → MiniArray ℕ icx.coDepthG} {fc : ℕ}
    {st : BallsToSlots.KickTree.State
      (BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)) α}
    (hrel : CubbyTreeRel w icx k s arr fc st)
    (hx : Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).hashBits))
    {i : ℕ} (hi : i < (BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).depth)
    {best : ℕ} :
    let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)
    let pred : Fin P.depth → Bool := fun d_fin => P.binSaturated st hx d_fin.succ
    let q : CubbyQueryInput := ⟨icx, fc, (P.preferredSlot hx).val⟩
    Memory.FramedTriple w s (greedyDepthStepGenProg ((q, P.depth), (i, best)))
      (84 * icx.nodeChunks + 19) ∅ fun st' t => t = s ∧ st'.1 = i + 1 ∧
        st'.2 = if best = P.depth then (if pred ⟨i, hi⟩ then i else P.depth) else best := by
  let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)
  unfold greedyDepthStepGenProg
  simp only [pure_bind, hi, ↓reduceIte]
  refine (Memory.FramedTriple.read_bind (intraCubbyPre_base_lt_and_fits hrel.pre).1
    (c := 84 * icx.nodeChunks + 18) ?_).mono (by omega) fun _ _ h => h
  refine Memory.FramedTriple.call_eq ((framedTriple_cubbyBinSatGen hrel.pre hrel.frp_rep hrel.co_vba
    hrel.lvl_rep hrel.fc_lt hrel.free0 hrel.tree_valid hrel.tree_occ hrel.co_entries
    hx (⟨i, hi⟩ : Fin P.depth).succ).mono le_rfl fun _ _ h => ⟨h.2, h.1⟩) (Set.empty_subset _)
    (c₂ := 0) ?_
  by_cases hsat :
      (BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)).binSaturated st hx
        (⟨i, hi⟩ : Fin P.depth).succ = true <;>
    simp only [hsat, ↓reduceIte] <;> exact Memory.FramedTriple.pure ⟨rfl, rfl, rfl⟩

private theorem greedyDepthIter_framedTriple {α : Type*} {w : ℕ} {icx : IntraCubbyCtx} {k : ℕ}
    {s : Memory.State} {arr : ℕ → MiniArray ℕ icx.coDepthG} {fc : ℕ}
    {st : BallsToSlots.KickTree.State
      (BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)) α}
    (hrel : CubbyTreeRel w icx k s arr fc st)
    (hx : Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).hashBits)) :
    let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)
    let env : CubbyQueryInput × ℕ := (⟨icx, fc, (P.preferredSlot hx).val⟩, P.depth)
    iterationSafe greedyDepthStepGenProg
        (fun w' x s' => IntraCubbyPre w' x.1.1.icx s' ∧ x.1.2 < x.1.1.icx.ell)
        w env P.depth (0, P.depth) s ∧
      Memory.FramedTriple w s (greedyDepthIterGenProg ((env, (0, P.depth)), P.depth))
        ((84 * icx.nodeChunks + 19) * P.depth) ∅ fun out t =>
          t = s ∧ out.2 = (P.greedyUnsatDepth st hx).val := by
  intro P env
  have hell : 65 ≤ icx.ell := hrel.pre.env.ltpEnv.ell_ge
  let ans := (P.greedyUnsatDepth st hx).val
  let inv (i : ℕ) (st_it : ℕ × ℕ) (t : Memory.State) : Prop :=
    t = s ∧ st_it.1 = i ∧ st_it.2 = if ans < i then ans else P.depth
  refine Memory.FramedTriple.iterate inv ⟨rfl, rfl, rfl⟩
    (fun i hi st_it t ⟨ht_s, hst1, hst2⟩ _ => ?_) fun out t ⟨ht_s, _, hst2⟩ _ => ?_
  · rcases st_it with ⟨iSt, best⟩
    dsimp only at hst1 hst2
    subst t
    subst iSt
    refine ⟨⟨hrel.pre, cubbyDepth_lt_ell (by omega) k⟩,
      (greedyDepthStep_framedTriple hrel hx hi).mono le_rfl fun st' t' ⟨ht', h1, h2⟩ =>
        ⟨ht', h1, ?_⟩⟩
    dsimp only at h2
    rw [h2, hst2]
    have hiff := greedyUnsatDepth_lt_succ_iff st hx hi
    dsimp only [P, ans] at hiff hi ⊢
    by_cases hlt : ans < i
    · dsimp only [P, ans] at hlt
      have hne : ((BallsToSlots.KickTree.standardParams (6 * icx.ell)
          (cubbyKickDepth k)).greedyUnsatDepth st hx).val ≠ (BallsToSlots.KickTree.standardParams
            (6 * icx.ell) (cubbyKickDepth k)).depth := by omega
      simp only [hlt, (by omega : ((BallsToSlots.KickTree.standardParams (6 * icx.ell)
        (cubbyKickDepth k)).greedyUnsatDepth st hx).val < i + 1), hne, ↓reduceIte]
    · dsimp only [P, ans] at hlt
      simp only [hlt, ↓reduceIte]
      by_cases hsat : P.binSaturated st hx (⟨i, hi⟩ : Fin P.depth).succ = true
      · dsimp only [P] at hsat
        have hlt1 := hiff.mpr (Or.inr hsat)
        simp only [hsat, Nat.lt_add_one, ↓reduceIte, (by omega :
          ((BallsToSlots.KickTree.standardParams (6 * icx.ell)
            (cubbyKickDepth k)).greedyUnsatDepth st hx).val = i)]
      · dsimp only [P] at hsat
        have hnlt1 := mt hiff.mp fun h => h.elim hlt hsat
        simp only [hsat, hnlt1, Bool.false_eq_true, ↓reduceIte]
  · have hle := Nat.lt_succ_iff.mp (P.greedyUnsatDepth st hx).isLt
    refine ⟨ht_s, hst2.trans ?_⟩
    split_ifs <;> first | rfl | exact (le_antisymm hle (Nat.not_lt.mp (by assumption))).symm

/-- Width-free `O(nodeChunks * P.depth)` deterministic Word-RAM subroutine computing
`(P.greedyUnsatDepth st hx).val` inside cubby `q.fc`. -/
def cubbyGreedyDepthGenProg (q : CubbyQueryInput) : Memory.Prog ℕ := do
  let offL ← pure (q.icx.frp.offPop + q.icx.regWords)
  let ltp : LevelTabsParams := ⟨q.icx.frp, offL, q.icx.ell⟩
  let D ← readCubbyDepthGenProg ltp
  if D < q.icx.ell then
    let c0 ← pure 0
    let out ← greedyDepthIterGenProg (((q, D), (c0, D)), D)
    pure out.2
  else
    pure 0

/-- Frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`) certificate for
`cubbyGreedyDepthGenProg`. -/
theorem realizesBounded_cubbyGreedyDepthGen :
    RealizesBounded .exact cubbyGreedyDepthGenProg cubbyQueryInputWords
      (WordEncoding.encode (α := ℕ))
      (fun w q s => IntraCubbyPre w q.icx s) (fun _ _ => 0) := by
  unfold cubbyGreedyDepthGenProg
  realize [realizesBounded_readCubbyDepthGen, realizesBounded_greedyDepthIterGen]
  all_goals
    have henv := h.env
    have hEq : d.icx.frp.w = w := henv.ltpEnv.w_eq
    subst hEq
    have hw : 0 < d.icx.frp.w := henv.ltpEnv.w_pos
    have h8e : 8 * d.icx.ell < d.icx.frp.b := henv.ltpEnv.eight_ell_lt_b
    have h4b : 4 * d.icx.frp.b < d.icx.frp.w := henv.ltpEnv.four_b_lt_w
    have hfitL : Fits d.icx.frp.w (d.icx.frp.base + (d.icx.frp.offPop + d.icx.regWords) +
      packedWords (d.icx.ell + 2) d.icx.ell d.icx.frp.w) := henv.ltpEnv.fits_lvl
    have hw_pow := @Nat.lt_two_pow_self d.icx.frp.w
    unfold Fits at *
  all_goals first
    | exact henv.ltpEnv
    | (have hD : (Memory.spec 0).clientResult s
          (readCubbyDepthGenProg ⟨d.icx.frp, d.icx.frp.offPop + d.icx.regWords, d.icx.ell⟩) <
          d.icx.ell := by assumption
       exact iterationSafe_of_invariant (fun _ _ t => s.frontier ≤ t.frontier)
         (Memory.frontier_le_clientState _ _)
         fun _ _ _ _ hle => ⟨⟨h.of_frontier_le hle, hD⟩,
           hle.trans (Memory.frontier_le_clientState _ _)⟩)
    | omega

/-- Read-only (`∅`-frame, `cost ≤ (84 * icx.nodeChunks + 19) * P.depth + 2`) `Memory.FramedTriple`
spec of `cubbyGreedyDepthGenProg` refining `BallsToSlots.KickTree.Params.greedyUnsatDepth`. -/
theorem framedTriple_cubbyGreedyDepthGen {α : Type*} {w : ℕ} {icx : IntraCubbyCtx} {k : ℕ}
    {s : Memory.State} (hpre : IntraCubbyPre w icx s) (hfr_rep : FRTablesRep icx.frp s.mem)
    {arr : ℕ → MiniArray ℕ icx.coDepthG} (hco_vba : VarBitArrayRep icx.coVBA arr s.mem)
    (hlvl_rep : LevelTabsRep icx.ltp k s.mem) {fc : ℕ} (hfc : fc < icx.numCubbies)
    {st : BallsToSlots.KickTree.State
      (BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)) α}
    (hfree0 : FreeDepthZero st) (htree_valid : (extractFreeTree icx.ftp s.mem fc).Valid)
    (htree_occ : ∀ r : Fin (BallsToSlots.KickTree.standardParams (6 * icx.ell)
        (cubbyKickDepth k)).slotCount,
      (extractFreeTree icx.ftp s.mem fc).isFree r.val = (st.assignment.occupant r).isNone)
    (hco_entries : ∀ r : Fin (BallsToSlots.KickTree.standardParams (6 * icx.ell)
        (cubbyKickDepth k)).slotCount,
      let gIdx := fc * 2 ^ (6 * icx.ell) + r.val
      (arr (gIdx / icx.coDepthG)).read
        ⟨gIdx % icx.coDepthG, Nat.mod_lt _ hpre.env.coDepthG_pos⟩ = coDepthOf st r)
    (hx : Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).hashBits)) :
    let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)
    Memory.FramedTriple w s (cubbyGreedyDepthGenProg ⟨icx, fc, (P.preferredSlot hx).val⟩)
      ((84 * icx.nodeChunks + 19) * P.depth + 2) ∅ fun res t =>
        t = s ∧ res = (P.greedyUnsatDepth st hx).val := by
  have henv := hpre.env
  have hEq := henv.ltpEnv.w_eq
  have hell := henv.ltpEnv.ell_ge
  dsimp only [IntraCubbyCtx.ltp] at hEq hell
  subst hEq
  let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)
  have hD_lt_e : P.depth < icx.ell := cubbyDepth_lt_ell (by omega) k
  have hD := framedTriple_readCubbyDepthGen henv.ltpEnv hlvl_rep hpre.haL
  have ⟨_, hit⟩ := greedyDepthIter_framedTriple
    ⟨hpre, hfr_rep, hco_vba, hlvl_rep, hfc, hfree0, htree_valid, htree_occ, hco_entries⟩ hx
  unfold cubbyGreedyDepthGenProg
  dsimp only [IntraCubbyCtx.ltp] at hD ⊢
  refine (Memory.FramedTriple.call_eq (hD.mono le_rfl fun _ _ h => ⟨h.2, h.1⟩)
    (Set.empty_subset _) (c₂ := (84 * icx.nodeChunks + 19) * P.depth) ?_).mono
    (Nat.add_comm 2 _).le fun _ _ h => h
  simp only [P, hD_lt_e, ↓reduceIte, pure_bind]
  refine Memory.FramedTriple.bind_same (c₂ := 0) (hit.mono le_rfl fun out t ⟨ht, hout⟩ => ?_)
  rw [ht]
  exact Memory.FramedTriple.pure (c := 0) ⟨rfl, hout⟩

/-! ### 5. Closed Non-Vacuity Witness -/

private theorem witness_packedWords_le_pow2 {N k w a c m : ℕ} (hw : 2 ≤ w) (hN : N ≤ 2 ^ a)
    (hk : k ≤ 2 ^ c) (hac : 1 ≤ a + c) (hle : a + c + 1 ≤ m) :
    packedWords N k w ≤ 2 ^ m := by
  have hpw : packedWords N k w ≤ N * k + 2 := by
    unfold packedWords
    by_cases h0 : N * k = 0
    · rw [h0, Nat.zero_add, Nat.div_eq_of_lt (by omega : w - 1 < w)]
    · have hpos := Nat.pos_of_ne_zero h0
      have hsub : N * k + w - 1 ≤ N * k * w := by
        have h2 : w - 1 ≤ (N * k) * (w - 1) := Nat.le_mul_of_pos_left _ hpos
        rw [Nat.mul_sub, Nat.mul_one] at h2
        have hkw : 0 < N * k * w := Nat.mul_pos hpos (by omega)
        omega
      exact Nat.add_le_add_right (Nat.div_le_of_le_mul (Nat.mul_comm w (N * k) ▸ hsub)) 2
  exact hpw.trans ((Nat.add_le_add_right ((Nat.mul_le_mul hN hk).trans_eq
    (Nat.pow_add 2 a c).symm) 2).trans (((Nat.add_le_add_left ((by decide : 2 ≤ 2 ^ 1).trans
    (Nat.pow_le_pow_right Nat.two_pos hac)) _).trans_eq
    ((Nat.mul_two _).symm.trans (Nat.pow_succ 2 (a + c)).symm)).trans
    (Nat.pow_le_pow_right Nat.two_pos hle)))

private theorem witness_bw_bounds {b w : ℕ} (hb : b = 2 ^ 59) (hw : w = 2 ^ 66) :
    2 ≤ w ∧ b ≤ 2 ^ 60 ∧ 4 ≤ b ∧ 4 * b < w ∧ 401 ≤ b + 100 ∧ b + 182 < w ∧
      64 * b = 2 ^ 65 ∧ 64 * 65 < b ∧ 391 < w ∧ 200 < w := by
  have hb9 : 2 ^ 9 ≤ b := hb ▸ Nat.pow_le_pow_right Nat.two_pos (by decide : 9 ≤ 59)
  have hb13 : 2 ^ 13 < b := hb ▸ Nat.pow_lt_pow_right Nat.one_lt_two (by decide : 13 < 59)
  have h64b : 64 * b = 2 ^ 65 := (by decide : 64 = 2 ^ 6) ▸ hb ▸ (Nat.pow_add 2 6 59).symm
  have hw9 : 2 ^ 9 < w := hw ▸ Nat.pow_lt_pow_right Nat.one_lt_two (by decide : 9 < 66)
  have h65 : b + 182 < 2 ^ 65 + 2 ^ 65 := Nat.add_lt_add
    (hb ▸ Nat.pow_lt_pow_right Nat.one_lt_two (by decide : 59 < 65))
    ((by decide : 182 < 2 ^ 8).trans_le (Nat.pow_le_pow_right Nat.two_pos (by decide : 8 ≤ 65)))
  rw [← Nat.mul_two, ← Nat.pow_succ, ← hw] at h65
  exact ⟨by omega, hb ▸ Nat.pow_le_pow_right Nat.two_pos (by decide : 59 ≤ 60), by omega,
    (Nat.mul_lt_mul_of_pos_left (hb ▸ Nat.pow_lt_pow_right Nat.one_lt_two (by decide : 59 < 64))
      (by decide : 0 < 4)).trans_eq (((by decide : 4 = 2 ^ 2) ▸
        (Nat.pow_add 2 2 64).symm).trans hw.symm),
    by omega, h65, h64b, by omega, by omega, by omega⟩

private theorem witness_tree390 {k65 k325 k390 : ℕ} (hk65 : k65 = 65) (hk325 : k325 = 325)
    (hk390 : k390 = 390) :
    1 * (1 <<< k65) ^ 6 = 2 ^ k390 ∧ (2 ^ k325 - 1 + 1) * (1 <<< k65) = 2 ^ k390 :=
  ⟨(Nat.one_mul _).trans ((congrArg (· ^ 6) (Nat.one_shiftLeft k65)).trans
      ((Nat.pow_mul 2 k65 6).symm.trans (congrArg (2 ^ ·) (by omega : k65 * 6 = k390)))),
   (congrArg (· * (1 <<< k65)) (Nat.sub_add_cancel Nat.one_le_two_pow)).trans
      ((congrArg (2 ^ k325 * ·) (Nat.one_shiftLeft k65)).trans
        ((Nat.pow_add 2 k325 k65).symm.trans (congrArg (2 ^ ·) (by omega :
          k325 + k65 = k390))))⟩

private theorem witness_frp_valid {k401 b powB powBH regW offPop offSel offKick w p2 p3 : ℕ}
    (hk401 : k401 = 401) (hb : b = 2 ^ 59) (hpowB : powB = 2 ^ b) (hpowBH : powBH = 2 ^ (b / 2))
    (hreg : regW = 2 ^ (b + 100)) (hw : w = 2 ^ 66)
    (hp2 : p2 = packedWords (powB * b) b w) (hp3 : p3 = packedWords (powBH * b * b) b w)
    (hoffPop : offPop = 64 + regW) (hoffSel : offSel = offPop + 17 * regW)
    (hoffKick : offKick = offSel + p2) :
    let frp : FRTablesParams := ⟨0, offPop, offSel, offKick, b, powB, powBH, w⟩
    frp.Valid (offKick + p3) ∧ offKick + p3 < 2 ^ w ∧
      packedWords powB b w < regW ∧ 2 ^ k401 ≤ regW ∧ 64 + 18 * regW < 2 ^ w := by
  obtain ⟨hw2, hb60, hb4, h4b_w, h401_e, h182_e, -, -, -, -⟩ := witness_bw_bounds hb hw
  have h401 : 2 ^ k401 ≤ regW := (Nat.pow_le_pow_right Nat.two_pos (by omega)).trans_eq hreg.symm
  have hreg4 : 64 ≤ regW := (Nat.pow_le_pow_right Nat.two_pos (by omega : 6 ≤ k401)).trans h401
  have hp1 : packedWords powB b w < regW := hpowB.symm ▸ hreg.symm ▸
    (witness_packedWords_le_pow2 (a := b) (c := 60) (m := b + 99) hw2 le_rfl hb60
      (by omega) (by omega)).trans_lt (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
  have hp2_ub : p2 ≤ 2 ^ (b + 180) := hp2.symm ▸ hpowB.symm ▸
    witness_packedWords_le_pow2 (a := b + 60) (c := 60) (m := b + 180) hw2
      ((Nat.mul_le_mul_left _ hb60).trans_eq (Nat.pow_add 2 b 60).symm) hb60 (by omega) (by omega)
  have hp3_ub : p3 ≤ 2 ^ (b + 180) := hp3.symm ▸ hpowBH.symm ▸
    witness_packedWords_le_pow2 (a := b / 2 + 120) (c := 60) (m := b + 180) hw2
      ((Nat.mul_le_mul ((Nat.mul_le_mul_left _ hb60).trans_eq (Nat.pow_add 2 _ _).symm)
        hb60).trans_eq ((Nat.pow_add 2 _ _).symm.trans (by rw [Nat.add_assoc]))) hb60 (by omega)
      (by omega)
  have h18_pow : 19 * regW < 2 ^ (b + 180) := hreg.symm ▸
    ((Nat.mul_le_mul_right _ (by decide : 19 ≤ 2 ^ 5)).trans_eq
      ((Nat.mul_comm _ _).trans (Nat.pow_add 2 _ 5).symm)).trans_lt
      (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
  have h182 := ((by omega : 3 * 2 ^ (b + 180) < 2 ^ 2 * 2 ^ (b + 180)).trans_eq
    ((Nat.pow_add 2 2 (b + 180)).symm.trans (by rw [Nat.add_comm 2]))).trans
    (Nat.pow_lt_pow_right Nat.one_lt_two h182_e)
  refine ⟨⟨?_, h4b_w, hpowB, hpowBH, ?_, ?_, ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_⟩,
    ?_, hp1, h401, ?_⟩
  all_goals clear hb hw hreg hpowB hpowBH h401 hb60 h401_e h182_e hk401
  all_goals try dsimp only
  all_goals try rw [hp2.symm]
  all_goals try rw [hp3.symm]
  all_goals omega

private theorem witness_coVBA_env {powB powBH offSel offKick
    k65 k260 k390 k401 b regW offPop w : ℕ} (hk65 : k65 = 65) (hk260 : k260 = 260)
    (hk390 : k390 = 390) (hk401 : k401 = 401) (hb : b = 2 ^ 59) (hw : w = 2 ^ 66)
    (hoffPop : offPop = 64 + regW) (h401 : 2 ^ k401 ≤ regW) (h18_lt : 64 + 18 * regW < 2 ^ w) :
    let frp : FRTablesParams := ⟨0, offPop, offSel, offKick, b, powB, powBH, w⟩
    VBAEnv w ⟨frp, cubbyCoDepthG k65, k65, 1, offPop + 14 * regW, regW, 64, 0, 1⟩ := by
  let vp : VBAParams := ⟨⟨0, offPop, offSel, offKick, b, powB, powBH, w⟩, cubbyCoDepthG k65, k65,
    1, offPop + 14 * regW, regW, 64, 0, 1⟩
  obtain ⟨hw2, -, -, -, -, -, h64b, h64_65, -, h200_w⟩ := witness_bw_bounds hb hw
  have hsc : vbaNumSc vp ≤ 2 ^ k390 := by
    dsimp only [vp, vbaNumSc, vbaScPerCubby]
    rw [Nat.one_mul, show 6 * k65 = k390 by omega]
    exact Nat.div_le_self _ _
  have hp_dir := (witness_packedWords_le_pow2 (a := k390) (c := 10) (m := k401) hw2 hsc
    (by omega : 8 * k65 ≤ 2 ^ 10) (by omega) (by omega)).trans h401
  have hp_aux1 := (witness_packedWords_le_pow2 (a := k260 + 1) (c := 10) (m := k401) hw2
    ((Nat.one_mul (2 * vbaPLocal k65)).trans_le (by
      dsimp only [vbaPLocal]
      rw [show 4 * k65 = k260 by omega, ← Nat.pow_succ']))
    (by omega : 10 * k65 ≤ 2 ^ 10) (by omega) (by omega)).trans h401
  have hp_pgoff : packedWords (1 * vbaPLocal k65) (vbaPtrBits vp) w ≤ regW := by
    dsimp only [vp, vbaPLocal, vbaPtrBits]
    rw [Nat.one_mul, show 4 * k65 = k260 by omega]
    exact (witness_packedWords_le_pow2 (a := k260) (c := 66) (m := k401) hw2 le_rfl
      (h64b ▸ Nat.pow_le_pow_right Nat.two_pos (by decide : 65 ≤ 66))
      (by omega) (by omega)).trans h401
  have hpg : (((0 + 1) * 1) * vbaPageBits k65) / w + 2 ≤ 2 ^ 196 :=
    hk65 ▸ (Nat.add_le_add_right (Nat.div_le_self _ _) 2).trans (by decide)
  have hmeta : 0 + 64 + (((0 + 1) * 1) * vbaPageBits k65) / w + 2 < 2 ^ w :=
    (Nat.lt_of_le_of_lt (by omega : _ ≤ 64 + 2 ^ 196) (by decide : 64 + 2 ^ 196 < 2 ^ 200)).trans
      (Nat.pow_lt_pow_right Nat.one_lt_two h200_w)
  have hcub : (1 + 1) * 2 ^ (6 * k65) < 2 ^ w := by
    rw [show 1 + 1 = 2 by decide, show 6 * k65 = k390 by omega, ← Nat.pow_succ']
    exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega : k390 + 1 < w)
  refine ⟨rfl, le_of_eq hk65.symm, hk65 ▸ h64_65,
    h64b.symm ▸ hw.symm ▸ (by decide : 2 ^ 65 < 2 ^ 66),
    hk65 ▸ (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr (Nat.mul_comm b 64 ▸ h64b.le),
    two_le_cubbyCoDepthG (by omega),
    hk65 ▸ (cubbyCoDepthG_le (by decide)).trans
      (hb.symm ▸ (by decide : 46656 * 65 ^ 6 ≤ 2 ^ 59 / 2)),
    cubbyCoDepthG_dvd (by omega), (by decide : 0 < 3),
    (by decide : 1 + 1 < 2 ^ 2).trans (Nat.pow_lt_pow_right Nat.one_lt_two (by omega : 2 < 64 * b)),
    hcub, hp_dir, hp_aux1, hp_pgoff, ?_, hmeta⟩
  dsimp only [Fits]
  omega

private theorem witness_not_mem_frp (powBH : ℕ) {b powB p2 regW offPop offSel offKick w a : ℕ}
    (hoffPop : offPop = 64 + regW) (hoffSel : offSel = offPop + 17 * regW)
    (hoffKick : offKick = offSel + p2) (hp1_lt : packedWords powB b w < regW)
    (ha : a < 64 + regW ∨ (64 + 2 * regW ≤ a ∧ a < 64 + 18 * regW)) :
    a ∉ (FRTablesParams.mk 0 offPop offSel offKick b powB powBH w).allRegion := by
  simp only [FRTablesParams.allRegion, FRTablesParams.popRegion, FRTablesParams.selRegion,
    FRTablesParams.kickRegion, Set.mem_union, Set.mem_Ico]
  rcases ha with h | h <;> omega

private theorem witness_div_lt {k325 k390 k401 w regW : ℕ} (hk325 : k325 = 325)
    (hk390 : k390 = 390) (hk401 : k401 = 401) (hw : w = 2 ^ 66) (h401 : 2 ^ k401 ≤ regW) :
    ((2 ^ k325 - 1 + 1) * (1 <<< 65)) / w + 2 ≤ regW ∧
      (2 ^ k325 - 1 + 1) * (1 <<< 65) < 2 ^ w ∧ 2 ^ 13 ≤ regW ∧
      1 * vbaPageBits 65 / w + 2 ≤ regW := by
  have hw390 : k390 < w := (by omega : k390 < 2 ^ 9).trans
    (hw ▸ Nat.pow_lt_pow_right Nat.one_lt_two (by decide : 9 < 66))
  have h391 : 2 ^ k390 + 2 ≤ 2 ^ (k390 + 1) :=
    (Nat.add_le_add_left (Nat.pow_le_pow_right Nat.two_pos (by omega : 1 ≤ k390)) _).trans_eq
      ((Nat.mul_two _).symm.trans (Nat.pow_succ 2 k390).symm)
  rw [(witness_tree390 rfl hk325 hk390).2]
  exact ⟨(Nat.add_le_add_right (Nat.div_le_self _ _) 2).trans
    (h391.trans ((Nat.pow_le_pow_right Nat.two_pos (by omega : k390 + 1 ≤ k401)).trans h401)),
    Nat.pow_lt_pow_right Nat.one_lt_two hw390,
    (Nat.pow_le_pow_right Nat.two_pos (by omega : 13 ≤ k401)).trans h401,
    ((Nat.add_le_add_right (Nat.div_le_self _ _) 2).trans
      (by decide : 1 * vbaPageBits 65 + 2 ≤ 2 ^ 196)).trans
      ((Nat.pow_le_pow_right Nat.two_pos (by omega : 196 ≤ k401)).trans h401)⟩

private theorem witness_env {k260 k325 k390 k401 b powB powBH regW offPop offSel offKick w p2 :
    ℕ} (hk260 : k260 = 260) (hk325 : k325 = 325) (hk390 : k390 = 390) (hk401 : k401 = 401)
    (hb : b = 2 ^ 59) (hw : w = 2 ^ 66) (hoffPop : offPop = 64 + regW)
    (hoffSel : offSel = offPop + 17 * regW) (hoffKick : offKick = offSel + p2)
    (hp1_lt : packedWords powB b w < regW) (h401 : 2 ^ k401 ≤ regW)
    (h18_lt : 64 + 18 * regW < 2 ^ w) :
    let frp : FRTablesParams := ⟨0, offPop, offSel, offKick, b, powB, powBH, w⟩
    let icx : IntraCubbyCtx := ⟨frp, regW, 64, 65, cubbyCoDepthG 65, 64, 1, 2 ^ k325 - 1, 1⟩
    IntraCubbyEnv w icx ∧ Disjoint icx.ltp.region frp.allRegion ∧
      packedWords (65 + 2) 65 w ≤ 2 ^ 13 ∧ 2 ^ 13 ≤ regW ∧
      1 * vbaPageBits 65 / w + 2 ≤ regW := by
  obtain ⟨-, -, -, h4b_w, -, -, h64b, h64_65, -, -⟩ := witness_bw_bounds hb hw
  have hpL : packedWords (65 + 2) 65 w ≤ 2 ^ 13 := hw ▸ by decide
  have hdiv := witness_div_lt hk325 hk390 hk401 hw h401
  refine ⟨⟨⟨rfl, le_rfl, (by omega : 8 * 65 < b), h4b_w, (by omega : 0 + (offPop + regW) +
      packedWords (65 + 2) 65 w ≤ 64 + 18 * regW).trans_lt h18_lt⟩,
    witness_coVBA_env rfl hk260 hk390 hk401 hb hw hoffPop h401 h18_lt, rfl,
    (by decide : 65536 * 65 ^ 7 ≤ 2 ^ 59).trans_eq hb.symm, (Nat.one_shiftLeft 65).trans_le
    h64b.symm.le, h64b ▸ Nat.pow_lt_pow_right Nat.one_lt_two (by omega : 65 < w), hdiv.1,
    ((witness_tree390 rfl hk325 hk390).1.trans (witness_tree390 rfl hk325 hk390).2.symm).le,
    hdiv.2.1, (by omega : 0 + (offPop + 8 * regW) + 6 * regW ≤ 64 + 18 * regW).trans_lt h18_lt,
    ?_⟩, ?_, hpL, hdiv.2.2.1, hdiv.2.2.2⟩
  all_goals refine Set.disjoint_left.mpr fun _ ha =>
    witness_not_mem_frp powBH hoffPop hoffSel hoffKick hp1_lt (Or.inr ⟨?_, ?_⟩) <;>
    simp only [FreeTreeParams.treeRegion, LevelTabsParams.region, Set.mem_Ico] at ha <;> omega

private theorem witness_zero_safe {b powB powBH regW offPop offSel offKick w p2 p3 : ℕ}
    (hoffPop : offPop = 64 + regW) (hoffSel : offSel = offPop + 17 * regW)
    (hoffKick : offKick = offSel + p2) (hp1_lt : packedWords powB b w < regW)
    (hpL : packedWords (65 + 2) 65 w ≤ 2 ^ 13) (h8192 : 2 ^ 13 ≤ regW)
    {t₁ t₂ : Memory.State} (ht₁ : t₁.frontier = offKick + p3)
    (hmod₁ : Memory.Modifies (FRTablesParams.mk 0 offPop offSel offKick b powB powBH w).allRegion
      ⟨fun _ => 0, t₁.frontier⟩ t₁)
    (hmod₂ : Memory.Modifies
      (LevelTabsParams.mk ⟨0, offPop, offSel, offKick, b, powB, powBH, w⟩
        (offPop + regW) 65).region t₁ t₂)
    {a : ℕ} (ha : a < 64 + regW ∨ (64 + 3 * regW ≤ a ∧ a < 64 + 18 * regW)) :
    t₂.mem a = 0 := by
  have ha_ltp : a ∉ (LevelTabsParams.mk ⟨0, offPop, offSel, offKick, b, powB, powBH, w⟩
      (offPop + regW) 65).region := by
    simp only [LevelTabsParams.region, Set.mem_Ico]
    rcases ha with h | h <;> omega
  have ha_fr := witness_not_mem_frp powBH hoffPop hoffSel hoffKick hp1_lt
    (ha.imp id fun h => ⟨by omega, h.2⟩)
  have hlt : a < t₁.frontier := by omega
  have hlt₀ : a < (⟨fun _ => 0, t₁.frontier⟩ : Memory.State).frontier := hlt
  rw [hmod₂.mem_eq_of_not_mem hlt ha_ltp, hmod₁.mem_eq_of_not_mem hlt₀ ha_fr]

private theorem intraCubby_witness_tree_occ {ell k325 k390 b powB powBH regW offPop offSel offKick
    w : ℕ} (hell : ell = 65) (hk325 : k325 = 325) (hk390 : k390 = 390)
    (hoffPop : offPop = 64 + regW) {t : Memory.State}
    (hpre : IntraCubbyPre w
      ⟨⟨0, offPop, offSel, offKick, b, powB, powBH, w⟩, regW, 64, ell, cubbyCoDepthG ell,
        64, 1, 2 ^ k325 - 1, 1⟩ t)
    (hz : ∀ {a}, a < 64 + regW ∨ (64 + 3 * regW ≤ a ∧ a < 64 + 18 * regW) → t.mem a = 0) :
    let icx : IntraCubbyCtx :=
      ⟨⟨0, offPop, offSel, offKick, b, powB, powBH, w⟩, regW, 64, ell, cubbyCoDepthG ell,
        64, 1, 2 ^ k325 - 1, 1⟩
    let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth 2)
    let st := BallsToSlots.KickTree.State.empty P Unit
    (extractFreeTree icx.ftp t.mem 0).Valid ∧
      (∀ r : Fin P.slotCount,
        (extractFreeTree icx.ftp t.mem 0).isFree r.val = (st.assignment.occupant r).isNone) := by
  have htree0 : (0 + 1) * (1 <<< ell) ^ 6 ≤ (2 ^ k325 - 1 + 1) * (1 <<< ell) :=
    ((witness_tree390 hell hk325 hk390).1.trans (witness_tree390 hell hk325 hk390).2.symm).le
  refine ⟨(valid_extractFreeTree_of_zero hpre.ftp_valid (fun a ha => by
      simp only [FreeTreeParams.treeRegion, Set.mem_Ico] at ha
      exact hz (Or.inr ⟨by omega, by omega⟩)) htree0).1, fun r => ?_⟩
  have hrf : r.val < (1 <<< ell) ^ 6 := Nat.lt_of_lt_of_eq r.isLt ftp_B_pow6_eq.symm
  have hrg : ((2 ^ k325 - 1 + 1) * (1 <<< ell)) / w + 2 ≤ regW := hpre.ftp_valid.regWords_ge
  have hdiv := Nat.div_le_div_right (c := w) (((Nat.zero_mul ((1 <<< ell) ^ 6)).symm ▸
    (Nat.zero_add r.val).symm ▸ hrf.le).trans (Nat.one_mul ((1 <<< ell) ^ 6) ▸ htree0))
  rw [isFree_extractFreeTree hpre.ftp_valid.B_pos, decide_eq_true hrf, Bool.true_and, memBit,
    hz (Or.inr (by
      dsimp only [IntraCubbyCtx.ftp]
      exact ⟨Nat.le_trans (by omega) (Nat.le_add_right _ _), by omega⟩)), Nat.zero_testBit]
  rfl

private theorem intraCubby_witness
    {k260 k325 k390 k401 b powB powBH regW offPop offSel offKick w p2 p3 : ℕ}
    (hk260 : k260 = 260) (hk325 : k325 = 325) (hk390 : k390 = 390) (hk401 : k401 = 401)
    (hb : b = 2 ^ 59) (hpowB : powB = 2 ^ b) (hpowBH : powBH = 2 ^ (b / 2))
    (hreg : regW = 2 ^ (b + 100)) (hw : w = 2 ^ 66)
    (hp2 : p2 = packedWords (powB * b) b w) (hp3 : p3 = packedWords (powBH * b * b) b w)
    (hoffPop : offPop = 64 + regW) (hoffSel : offSel = offPop + 17 * regW)
    (hoffKick : offKick = offSel + p2) :
    let icx : IntraCubbyCtx := ⟨⟨0, offPop, offSel, offKick, b, powB, powBH, w⟩,
      regW, 64, 65, cubbyCoDepthG 65, 64, 1, 2 ^ k325 - 1, 1⟩
    let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth 2)
    let st := BallsToSlots.KickTree.State.empty P Unit
    ∃ (t : Memory.State),
      IntraCubbyPre w icx t ∧ FRTablesRep icx.frp t.mem ∧
      LevelTabsRep icx.ltp 2 t.mem ∧
      VarBitArrayRep icx.coVBA (fun _ => MiniArray.init 0) t.mem ∧
      Memory.FramedTriple w t (cubbyFindKickGenProg ⟨⟨icx, 0, (P.preferredSlot 0).val⟩, 0⟩)
        (42 * icx.nodeChunks + 16) ∅ (fun res s' =>
          s' = t ∧ res = (P.findKick st 0 0).map Fin.val) ∧
      Memory.FramedTriple w t (cubbyBinSatGenProg ⟨⟨icx, 0, (P.preferredSlot 0).val⟩, 0⟩)
        (84 * icx.nodeChunks + 18) ∅ (fun res s' =>
          s' = t ∧ res = if P.binSaturated st 0 0 then 1 else 0) ∧
      Memory.FramedTriple w t (cubbyGreedyDepthGenProg ⟨icx, 0, (P.preferredSlot 0).val⟩)
        ((84 * icx.nodeChunks + 19) * P.depth + 2) ∅ (fun res s' =>
          s' = t ∧ res = (P.greedyUnsatDepth st 0).val) := by
  let frp : FRTablesParams := ⟨0, offPop, offSel, offKick, b, powB, powBH, w⟩
  let icx : IntraCubbyCtx := ⟨frp, regW, 64, 65, cubbyCoDepthG 65, 64, 1, 2 ^ k325 - 1, 1⟩
  obtain ⟨hv, hfr_lt, hp1_lt, h401, h18_lt⟩ :=
    witness_frp_valid hk401 hb hpowB hpowBH hreg hw hp2 hp3 hoffPop hoffSel hoffKick
  obtain ⟨henv, hdisj_ltp, hpL, h8192, hpg⟩ :=
    witness_env hk260 hk325 hk390 hk401 hb hw hoffPop hoffSel hoffKick hp1_lt h401 h18_lt
  obtain ⟨_, t₁, _, _, _, hmod₁, hfr₁, hwf₁, hrep₁⟩ := (framedTriple_initFRTablesGen frp
    ⟨fun _ => 0, offKick + p3⟩ ⟨hfr_lt, fun _ => Nat.two_pow_pos _⟩ hv).exists_eq
  have hfr₁' : t₁.frontier = offKick + p3 := hp3 ▸ hfr₁
  have hltp_pre₁ : LevelTabsPre w icx.ltp t₁ := ⟨henv.ltpEnv, hfr₁ ▸ hv,
    hfr₁' ▸ (by omega : 0 + (offPop + regW) + packedWords (65 + 2) 65 w ≤ offKick + p3)⟩
  obtain ⟨_, t₂, _, _, _, hmod₂, hlvl₂, hfr₂, _, hrep₂⟩ :=
    (framedTriple_initLevelTabsGen (k := 2) hltp_pre₁ hrep₁ hwf₁ hdisj_ltp).exists_eq
  have hz {a} := witness_zero_safe hoffPop hoffSel hoffKick hp1_lt hpL h8192 hfr₁'
    (hfr₁ ▸ hmod₁) hmod₂ (a := a)
  have hpre₂ : IntraCubbyPre w icx t₂ := by
    refine ⟨henv, (hfr₂.trans hfr₁) ▸ hv, ?_, ?_, ?_, ?_⟩ <;> simp only [icx, frp, hfr₂, hfr₁'] <;>
      omega
  obtain ⟨htv, htree_occ⟩ := intraCubby_witness_tree_occ rfl hk325 hk390 hoffPop hpre₂ hz
  have hco_vba : VarBitArrayRep icx.coVBA (fun _ => MiniArray.init 0) t₂.mem := by
    refine vbaRep_of_zero henv.coEnv ⟨hz (Or.inl ?_), hz (Or.inl ?_)⟩ fun a ha => hz (Or.inr ?_)
    all_goals dsimp only [IntraCubbyCtx.coVBA, icx, frp] at *
    all_goals omega
  let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth 2)
  exact ⟨t₂, hpre₂, hrep₂, hlvl₂, hco_vba,
    framedTriple_cubbyFindKickGen hpre₂ hrep₂ hco_vba hlvl₂ Nat.zero_lt_one
      (FreeDepthZero.empty P Unit) htv htree_occ (fun _ => rfl) 0 0,
    framedTriple_cubbyBinSatGen hpre₂ hrep₂ hco_vba hlvl₂ Nat.zero_lt_one
      (FreeDepthZero.empty P Unit) htv htree_occ (fun _ => rfl) 0 0,
    framedTriple_cubbyGreedyDepthGen hpre₂ hrep₂ hco_vba hlvl₂ Nat.zero_lt_one
      (FreeDepthZero.empty P Unit) htv htree_occ (fun _ => rfl) 0⟩

/-- Closed non-vacuity check instantiating `IntraCubbyPre`, `cubbyFindKickGenProg`,
`cubbyBinSatGenProg`, and `cubbyGreedyDepthGenProg` over an empty kick tree. -/
private example :
    ∃ (icx : IntraCubbyCtx) (t : Memory.State),
      let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth 2)
      let st := BallsToSlots.KickTree.State.empty P Unit
      IntraCubbyPre icx.frp.w icx t ∧ FRTablesRep icx.frp t.mem ∧
      LevelTabsRep icx.ltp 2 t.mem ∧
      VarBitArrayRep icx.coVBA (fun _ => MiniArray.init 0) t.mem ∧
      Memory.FramedTriple icx.frp.w t
        (cubbyFindKickGenProg ⟨⟨icx, 0, (P.preferredSlot 0).val⟩, 0⟩)
        (42 * icx.nodeChunks + 16) ∅ (fun res s' =>
          s' = t ∧ res = (P.findKick st 0 0).map Fin.val) ∧
      Memory.FramedTriple icx.frp.w t
        (cubbyBinSatGenProg ⟨⟨icx, 0, (P.preferredSlot 0).val⟩, 0⟩)
        (84 * icx.nodeChunks + 18) ∅ (fun res s' =>
          s' = t ∧ res = if P.binSaturated st 0 0 then 1 else 0) ∧
      Memory.FramedTriple icx.frp.w t
        (cubbyGreedyDepthGenProg ⟨icx, 0, (P.preferredSlot 0).val⟩)
        ((84 * icx.nodeChunks + 19) * P.depth + 2) ∅ (fun res s' =>
          s' = t ∧ res = (P.greedyUnsatDepth st 0).val) :=
  let b := 2 ^ 59
  let regW := 2 ^ (b + 100)
  let w := 2 ^ 66
  let offPop := 64 + regW
  let offSel := offPop + 17 * regW
  let p2 := packedWords (2 ^ b * b) b w
  ⟨⟨⟨0, offPop, offSel, offSel + p2, b, 2 ^ b, 2 ^ (b / 2), w⟩,
    regW, 64, 65, cubbyCoDepthG 65, 64, 1, 2 ^ 325 - 1, 1⟩,
    intraCubby_witness rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩

end Cslib.DataStructure.Dictionary.WordRAM.KickTree

end
