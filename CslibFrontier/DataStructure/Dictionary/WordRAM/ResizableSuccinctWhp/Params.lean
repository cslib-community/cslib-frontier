/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SuccinctWhpParams
import CslibFrontier.Foundations.Data.Nat.ChooseLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Epoch Parameters and Single-Epoch Space Bounds

Single-epoch capacity safe-band invariants (`EpochCapSafe`), per-epoch metadata word counts
(`epochMetaWordsWhp`), and dense item-slot bit-widths (`epochItemBitsWhp`) for the resizable
succinct high-probability dynamic dictionary tracked by `#3167` and `#5356`. All definitions and
theorems in this module are **original**, motivated by [Bender, Farach-Colton, J. Kuszmaul, and
W. Kuszmaul, SOSA 2024][BenderFarachColtonKuszmaulKuszmaul2024].

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.EpochCapSafe`: single-epoch
  capacity safe-band predicate across the small (`N = 0`) and large hashed (`threshold ≤ N`)
  regimes.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.maxSlabsPerBktWhp`,
  `maxTailWhp`, `pageSizeWhp`: dynamic slab, tail, and page-size parameters.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.epochMetaWordsWhp`,
  `epochItemBitsWhp`: per-epoch metadata word count and dense item-slot bit-width.

## Main results

* `epochMetaWordsWhp_le_bits`: bit-packed ceiling bound on `epochMetaWordsWhp c w N` across all
  `N : ℕ` and `w : ℕ`.
* `epochMetaWordsWhp_le_of_le_four_mul`: whenever `N ≤ 4 * n_t`, metadata words of epoch `N` are
  bounded by `(960000 * n_t * Dynamic.logLogFactor n_t + w - 1) / w + 120`.
* `epochSafe_itemBits_le_optBits`: under `EpochCapSafe (whpThreshold c) U N n_t`, `n_t` item slots
  of width `epochItemBitsWhp c U V N` use at most
  `Dynamic.optBits U V n_t + (bMinWhp c + 48) * n_t * Dynamic.logLogFactor n_t` bits.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made
  Simple*][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.HashFamily.WordRAM

/-- Single-epoch safe-band invariant for epoch capacity `N` (`0` = small regime, `> 0` = large
hashed epoch) at live item count `n_t` under universe `U` and cutoff `threshold`. -/
@[expose] def EpochCapSafe (threshold U N n_t : ℕ) : Prop :=
  if N = 0 then
    n_t < 2 * threshold ∧ n_t ≤ U
  else
    threshold ≤ N ∧ N ≤ U ∧ N < 4 * n_t ∧ n_t ≤ N

/-- Maximum full slabs owned by a single bucket `4 * (slabScale N) ^ 10` (`capMaxWhp N / L^2`). -/
@[expose] def maxSlabsPerBktWhp (N : ℕ) : ℕ :=
  4 * (slabScale N) ^ 10

/-- Maximum total partial-tail items across all `M` buckets (`M * slabSize N + 4`). -/
@[expose] def maxTailWhp (N : ℕ) : ℕ :=
  numBucketsWhp N * slabSize N + 4

/-- Shared arena page size `max 32 (Nat.clog 2 (N + 2))` for the paged pair arena. -/
@[expose] def pageSizeWhp (N : ℕ) : ℕ :=
  max 32 (Nat.clog 2 (N + 2))

/-- Total metadata words `M(N)` of an epoch of capacity `N` (`0` in the small regime
`N < whpThreshold c`; salted bucket and fingerprint double-tabulation tables, dynamic `L^2`
slab and circular-tail directories, 3-role SWAR B+-tree slices, dual `BufTrie`s, and paged-arena
directory when `whpThreshold c ≤ N`). -/
@[expose] def epochMetaWordsWhp (c w N : ℕ) : ℕ :=
  if N < whpThreshold c then
    0
  else
    let M := numBucketsWhp N
    let ptrB := globalPtrBits N
    let pgB := pageSizeWhp N
    32 +
    BitPackedDoubleTabulation.space w (cTabWhp c) (dTabWhp c) (bCharWhp N) (bWhp N) +
    BitPackedDoubleTabulation.space w (cTabWhp c) (dTabWhp c) (bCharWhp N) (fpBitsWhp N) +
    packedWords (16 * M) ptrB w +
    packedWords (M * maxSlabsPerBktWhp N) ptrB w +
    packedWords (8 * M * slabSize N) ptrB w +
    packedWords (4 * (N / slabSize N + 4)) ptrB w +
    packedWords (16 * maxTailWhp N) ptrB w +
    packedWords (totalBTreeNodesWhp N) (nodeMetaBitsWhp N) w +
    packedWords (totalBTreeNodesWhp N) (keysWordBitsWhp N) w +
    packedWords (totalBTreeNodesWhp N) (valsWordBitsWhp N) w +
    2 * packedWords (maxTrieNodesWhp c N * 2 ^ bCharWhp N) ptrB w +
    2 * packedWords (6 * maxTrieNodesWhp c N) ptrB w +
    2 * packedWords (6 * qEpochWhp N + 6) ptrB w +
    packedWords (4 * (N / pgB + 4)) ptrB w +
    packedWords (16 * pgB) ptrB w

/-- Per-item bit-width `w_epoch(N)` in the dense item arena: `keyBits U + valBits V` in the small
regime (`N < whpThreshold c`) and `quotBitsWhp U N + valBits V` in the large regime
(`whpThreshold c ≤ N`). -/
@[expose] def epochItemBitsWhp (c U V N : ℕ) : ℕ :=
  if N < whpThreshold c then
    keyBits U + valBits V
  else
    quotBitsWhp U N + valBits V

/-- Upper bound on `epochMetaWordsWhp c w N` in terms of `60000 * N * Dynamic.logLogFactor N` bits
plus `120` constant overhead words, valid for all `c`, `w`, and `N`. -/
theorem epochMetaWordsWhp_le_bits (c w N : ℕ) :
    epochMetaWordsWhp c w N ≤
      (60000 * N * Dynamic.logLogFactor N + w - 1) / w + 120 := by
  unfold epochMetaWordsWhp
  split_ifs with hsmall
  · exact Nat.zero_le _
  · have hth : whpThreshold c ≤ N := Nat.le_of_not_lt hsmall
    obtain ⟨_, _, _, htc, htm, htl⟩ := sublinear_table_bits_le hth
    have hM_L12 := numBucketsWhp_mul_scale_pow12_le hth
    have hell := Dynamic.one_le_logLogFactor N
    have hb_pos : 0 < bucketBits N := bucketBits_pos_of_whpThreshold hth
    have hptr := globalPtrBits_le_two_mul_slabScale hb_pos
    have hbt := totalBTreeNodesWhp_bits_le hth
    set ell := Dynamic.logLogFactor N
    set L := slabScale N
    set M := numBucketsWhp N
    set ptrB := globalPtrBits N
    set pgB := pageSizeWhp N
    have hne : N ≤ N * ell := Nat.le_mul_of_pos_right _ hell
    let auxList : List PackedBlock :=
      [⟨1, 16 * M, ptrB⟩, ⟨1, M * maxSlabsPerBktWhp N, ptrB⟩, ⟨1, 8 * M * slabSize N, ptrB⟩,
       ⟨1, 4 * (N / slabSize N + 4), ptrB⟩, ⟨1, 16 * maxTailWhp N, ptrB⟩,
       ⟨1, totalBTreeNodesWhp N, nodeMetaBitsWhp N⟩, ⟨1, totalBTreeNodesWhp N, keysWordBitsWhp N⟩,
       ⟨1, totalBTreeNodesWhp N, valsWordBitsWhp N⟩,
       ⟨2, maxTrieNodesWhp c N * 2 ^ bCharWhp N, ptrB⟩,
       ⟨2, 6 * maxTrieNodesWhp c N, ptrB⟩, ⟨2, 6 * qEpochWhp N + 6, ptrB⟩,
       ⟨1, 4 * (N / pgB + 4), ptrB⟩, ⟨1, 16 * pgB, ptrB⟩]
    let B_aux := (auxList.map fun b => b.copies * b.count * b.bits).sum
    have haux_w := sum_mul_packedWords_le w auxList
    conv_lhs at haux_w =>
      simp only [auxList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, one_mul]
    rw [show 3 * (auxList.map PackedBlock.copies).sum = 48 by simp [auxList]] at haux_w
    have hhash := hash_tables_space_le (w := w) hth
    have hcomb := ceil_div_add_le (4 * N) 13 B_aux 48 w
    have hML_pow : ∀ k ≤ 12, M * L ^ k ≤ N := fun k hk =>
      (Nat.mul_le_mul_left M (Nat.pow_le_pow_right (slabScale_pos N) hk)).trans hM_L12
    have hML1 : M * L ≤ N := by simpa only [pow_one] using hML_pow 1 (by decide)
    have hML3 : M * L ^ 3 ≤ N := hML_pow 3 (by decide)
    have hML11 : M * L ^ 11 ≤ N := hML_pow 11 (by decide)
    have hdiv_L2 : N / L ^ 2 * L ≤ N :=
      (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) L)).trans (Nat.div_mul_le_self N (L ^ 2))
    have hL_le_N : 128 * L ≤ N := by
      have h128 : 128 * L ≤ L ^ 12 :=
        (Nat.mul_le_mul_right L ((by decide : 128 ≤ 2 ^ 11).trans
          (Nat.pow_le_pow_left (two_le_slabScale N) 11))).trans_eq (by ring)
      exact (h128.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))).trans hM_L12
    have hpg_sq : pgB ^ 2 ≤ N := by
      have hbc320 : 320 ≤ bCharWhp N :=
        (Nat.le_mul_of_pos_right 320 hell).trans (bCharWhp_ge_mul_ell hth)
      have hlt2 : N + 2 ≤ 2 ^ (Nat.log 2 N + 2) := by
        have := Nat.lt_pow_succ_log_self Nat.one_lt_two N
        have := four_le_of_whpThreshold_le hth
        rw [Nat.pow_succ]
        omega
      have hlog8 : Nat.log 2 N + 2 ≤ 8 * bCharWhp N := by
        unfold bCharWhp at hbc320 ⊢
        omega
      have hpg_le : pgB ≤ 2 ^ (bCharWhp N + 3) :=
        (max_le (by omega) (((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hlt2).trans hlog8)).trans
          ((Nat.mul_le_mul_left 8 (@Nat.lt_two_pow_self (bCharWhp N)).le).trans_eq (by
            rw [Nat.pow_add]
            ring))
      calc pgB ^ 2 ≤ (2 ^ (bCharWhp N + 3)) ^ 2 := Nat.pow_le_pow_left hpg_le 2
        _ = 2 ^ (2 * bCharWhp N + 6) := by
          rw [← Nat.pow_mul]
          ring_nf
        _ ≤ 2 ^ (3 * bCharWhp N) := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ N := two_pow_three_mul_bCharWhp_le hth
    have hptr_le_pg : ptrB ≤ pgB :=
      (Nat.clog_mono_right 2 (by omega)).trans (le_max_right 32 _)
    have hslab_sum :
        (16 * M + M * maxSlabsPerBktWhp N + 8 * M * slabSize N +
          4 * (N / slabSize N + 4) + 16 * maxTailWhp N) * ptrB ≤ 106 * N :=
      calc _ ≤ _ * (2 * L) := Nat.mul_le_mul_left _ hptr
        _ = 32 * (M * L) + 8 * (M * L ^ 11) + 48 * (M * L ^ 3) +
              8 * (N / L ^ 2 * L) + 160 * L := by
            simp only [maxSlabsPerBktWhp, maxTailWhp, (slabSize_eq_sq_of_pos hb_pos).1, M, L]
            ring
        _ ≤ 106 * N := by omega
    have hpage_sum : (4 * (N / pgB + 4) + 16 * pgB) * ptrB ≤ 36 * N := by
      have h1 := Nat.mul_le_mul_left (4 * (N / pgB + 4) + 16 * pgB) hptr_le_pg
      have h2 := Nat.div_mul_le_self N pgB
      have h32 : 32 ≤ pgB := le_max_left 32 _
      nlinarith
    have htot_bits : 4 * N + B_aux ≤ 60000 * N * ell := by
      dsimp only [B_aux, auxList]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, one_mul]
      have h2a (a b : ℕ) : 2 * a * b = 2 * (a * b) := Nat.mul_assoc 2 a b
      rw [h2a (maxTrieNodesWhp c N * 2 ^ bCharWhp N), h2a (6 * maxTrieNodesWhp c N),
        h2a (6 * qEpochWhp N + 6)]
      simp only [Nat.add_mul] at hslab_sum hpage_sum
      dsimp only [ptrB] at hslab_sum hpage_sum ⊢
      have h60k : 60000 * (N * ell) = 60000 * N * ell := by ring
      linarith
    have hdiv := Nat.div_le_div_right (c := w)
      (show 4 * N + B_aux + w - 1 ≤ 60000 * N * ell + w - 1 by omega)
    dsimp only [B_aux, M, ptrB, pgB, ell] at *
    omega

/-- Whenever `N ≤ 4 * n_t`, the metadata word count `epochMetaWordsWhp c w N` is at most
`(960000 * n_t * Dynamic.logLogFactor n_t + w - 1) / w + 120`. -/
theorem epochMetaWordsWhp_le_of_le_four_mul {c w N n_t : ℕ} (hN4 : N ≤ 4 * n_t) :
    epochMetaWordsWhp c w N ≤
      (960000 * n_t * Dynamic.logLogFactor n_t + w - 1) / w + 120 := by
  have hell_le := (Dynamic.logLogFactor_mono hN4).trans (Dynamic.logLogFactor_four_mul_le n_t)
  have hmeta := epochMetaWordsWhp_le_bits c w N
  have hbits : 60000 * N * Dynamic.logLogFactor N ≤
      960000 * n_t * Dynamic.logLogFactor n_t := by
    calc 60000 * N * Dynamic.logLogFactor N
        ≤ 60000 * (4 * n_t) * (4 * Dynamic.logLogFactor n_t) := by gcongr
      _ = 960000 * n_t * Dynamic.logLogFactor n_t := by ring
  have hdiv := Nat.div_le_div_right (c := w)
    (show 60000 * N * Dynamic.logLogFactor N + w - 1 ≤
      960000 * n_t * Dynamic.logLogFactor n_t + w - 1 by omega)
  omega

/-- Under `EpochCapSafe (whpThreshold c) U N n_t`, `n_t` dense item slots of width
`epochItemBitsWhp c U V N` use at most
`Dynamic.optBits U V n_t + (bMinWhp c + 48) * n_t * Dynamic.logLogFactor n_t` bits. -/
theorem epochSafe_itemBits_le_optBits {c U V N n_t : ℕ}
    (hsafe : EpochCapSafe (whpThreshold c) U N n_t) :
    n_t * epochItemBitsWhp c U V N ≤
      Dynamic.optBits U V n_t + (bMinWhp c + 48) * n_t * Dynamic.logLogFactor n_t := by
  have hell : 1 ≤ Dynamic.logLogFactor n_t := Dynamic.one_le_logLogFactor n_t
  by_cases hN0 : N = 0
  · subst hN0
    simp only [EpochCapSafe, ↓reduceIte] at hsafe
    obtain ⟨hlt2, hnU⟩ := hsafe
    simp only [epochItemBitsWhp, whpThreshold_pos c, ↓reduceIte]
    have hpow : n_t ≤ 2 ^ (bMinWhp c + 1) := by
      rw [Nat.pow_succ', ← whpThreshold_eq]
      exact hlt2.le
    have hexp : n_t * keyBits U ≤
        n_t + n_t * (bMinWhp c + 1) + Nat.clog 2 (U.choose n_t) :=
      Nat.mul_clog_le_add_clog_choose Nat.one_lt_two hnU hpow
    have hmul1 : (bMinWhp c + 48) * n_t ≤ (bMinWhp c + 48) * n_t * Dynamic.logLogFactor n_t :=
      Nat.le_mul_of_pos_right _ hell
    have hlin1 : n_t + n_t * (bMinWhp c + 1) ≤ (bMinWhp c + 48) * n_t := by
      rw [show (bMinWhp c + 48) * n_t = n_t * (bMinWhp c + 1) + 47 * n_t by ring]
      omega
    rw [Nat.mul_add]
    unfold Dynamic.optBits valBits
    omega
  · simp only [EpochCapSafe, hN0, ↓reduceIte] at hsafe
    obtain ⟨hth, hNU, hN4, hnN⟩ := hsafe
    simp only [epochItemBitsWhp, Nat.not_lt.mpr hth, ↓reduceIte]
    have hpow_N : N ≤ 2 ^ (bWhp N + 12 * Dynamic.logLogFactor N + 1) := by
      refine (Nat.lt_pow_succ_log_self Nat.one_lt_two N).le.trans
        (Nat.pow_le_pow_right (by decide) ?_)
      unfold bWhp
      omega
    have hexp : n_t * keyBits U ≤
        n_t + n_t * (bWhp N + 12 * Dynamic.logLogFactor N + 1) + Nat.clog 2 (U.choose n_t) :=
      Nat.mul_clog_le_add_clog_choose Nat.one_lt_two (hnN.trans hNU) (hnN.trans hpow_N)
    rw [← quotBitsWhp_add_bWhp hNU, Nat.mul_add] at hexp
    have hell_N :=
      (Dynamic.logLogFactor_mono hN4.le).trans (Dynamic.logLogFactor_four_mul_le_add_two n_t)
    have hred : n_t + n_t * (12 * Dynamic.logLogFactor N + 1) ≤
        48 * n_t * Dynamic.logLogFactor n_t := by
      have hne := Nat.le_mul_of_pos_right n_t hell
      calc n_t + n_t * (12 * Dynamic.logLogFactor N + 1)
          ≤ n_t + n_t * (12 * (Dynamic.logLogFactor n_t + 2) + 1) := by gcongr
        _ = 26 * n_t + 12 * (n_t * Dynamic.logLogFactor n_t) := by ring
        _ ≤ 48 * n_t * Dynamic.logLogFactor n_t := by nlinarith
    have hexp_q : n_t * quotBitsWhp U N ≤
        n_t + n_t * (12 * Dynamic.logLogFactor N + 1) + Nat.clog 2 (U.choose n_t) := by
      have hm_b : n_t * (bWhp N + 12 * Dynamic.logLogFactor N + 1) =
          n_t * bWhp N + n_t * (12 * Dynamic.logLogFactor N + 1) := by ring
      rw [hm_b] at hexp
      omega
    have hfac_le : 48 * n_t * Dynamic.logLogFactor n_t ≤
        (bMinWhp c + 48) * n_t * Dynamic.logLogFactor n_t :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_left 48 _))
    rw [Nat.mul_add]
    unfold Dynamic.optBits valBits
    omega

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
