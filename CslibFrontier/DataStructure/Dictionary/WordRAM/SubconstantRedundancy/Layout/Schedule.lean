/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.BridgeMath
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.Params
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.BaseSubtables
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Tactic.NatLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bitstream Layout Schedule, Word-Fit Bounds, and `O(1)` Hash Costs

Intermediate Word-RAM layout module toward `#5349` ([LiLiangYuZhou2024, Section 5]):

1. **Unconditional word-fit and `O_{q_min, p_max}(1)` Four-Russians bounds**: proves
   `validRegime_poly_mul_n_le_univ` (`16 * (p_max + 2) * n * (Nat.log 2 n) ^ 10 ≤ U`),
   `validRegime_eight_mul_n_mul_w_lt_two_pow` (`U ≤ 2 ^ w → 8 * n * w < 2 ^ w`), and explicit
   `O_{q_min, p_max}(1)` bounds on `effHalfLimbs`, `idCompressorCostBound`, and
   `routerRoundCostBound`.
2. **Contiguous pre-forest bitstream prefix (`forestBitOffOf`)**: aligns
   `canonicalMinimapEnv` (`LeafMinimap.MinimapEnv`), `canonicalMinimapReplaceLayout`
   (`LeafMinimapReplace.MinimapReplaceLayout`), and `canonicalMinimapBaseSubEnv`
   (`MinimapInit.BaseSubtables`) with per-level descriptors, hash seeds, waiting lists,
   level-3 subtree metadata, leaf spillover headers, and `O(R)` rehashing workspace up to
   `forestBitOffOf` and `canonicalLayoutOffsets` (excluding the root-forest and `V`-scaled
   payload/leaf-slot arrays; `P.valBound` still enters `leafX` and the spillover/header widths).
3. **Subtree and universe slack bounds**: proves
   `canonical_sub3TotalBits_add_idBits3_le` (`sub3TotalBits + idBits 3 ≤ Nat.log 2 n / 4`) and
   `two_mul_routerRightUniv_zero_lt_univ` / `two_mul_quotUniv_lt_univ`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.maxIdCompCost`,
  `maxRouterCost`, `maxLevelStepCost`: `O_{q_min, p_max}(1)` upper bounds on per-level
  Four-Russians ID compression and router evaluation cost.
* `scratchWords`, `clmulWords`, `canonicalMinimapEnv`, `canonicalMinimapReplaceLayout`,
  `canonicalMinimapBaseSubEnv`, `descBaseOffOf`, `forestBitOffOf`, `cumPayloadQuotBitsOf`,
  `cumPayloadSlotsOf`, `canonicalLayoutOffsets`: word-footprint and pre-forest metadata,
  shared-table, and workspace bitstream schedule.

## Main results

* `validRegime_poly_mul_n_le_univ`, `validRegime_eight_mul_n_mul_w_lt_two_pow`,
  `effHalfLimbs_canonical_le`, `idCompressorCostBound_le`, `routerRoundCostBound_le`:
  word-fit and `O_{q_min, p_max}(1)` evaluation bounds across `ValidRegime`.
* `canonical_leaf_scale_bounds`, `canonical_sub3TotalBits_add_idBits3_le`,
  `two_mul_routerRightUniv_zero_lt_univ`, `two_mul_quotUniv_lt_univ`: scale, bit-budget,
  and universe-gap bounds.

## Implementation notes

* `canonical_idBits_le_mul_log`, `canonical_branchBits_le_mul_log`,
  `idCompRightUniv_le_paddedUniv`, and `routerRightUniv_le_paddedUniv`
  provide auxiliary per-level width and universe bounds for downstream layout proofs.
* `sum_levelSeedSliceBits_eq`, `sub3_region_decomp`, and `split_leaves_bits_le` provide
  structural decompositions for downstream space-bound proofs.
* `schemeElemBitsOf P` is set to `P.idBits P.depth + 1` to match `MinimapScanEnv.schemeEndBit`
  definitionally (`n_leaf ≤ 2 ^ idBits depth` ensures every permutation element `< U_leaf + n_leaf`
  fits in `idBits depth + 1` bits).

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open Cslib.Probability
open Finset
open scoped BigOperators

/-! ## Section 1: `ValidRegime` Word-Fit and `O_{q_min, p_max}(1)` Four-Russians Bounds -/

/-- Across `ValidRegime`, the polynomial universe gap `n ^ (1 + p_min / q_min) ≤ U` dominates
`16 * (p_max + 2) * n * (Nat.log 2 n) ^ 10`. -/
theorem validRegime_poly_mul_n_le_univ {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    16 * (p_max + 2) * n * (Nat.log 2 n) ^ 10 ≤ U := by
  set L := Nat.log 2 n
  have hn2 := h.two_le_n
  have hpoly : 2560000 * (max q_min 1 + p_max + 4) ^ 4 ≤ L := h.poly_le_log
  have hbase_p : max q_min 1 + p_max + 4 ≤ (max q_min 1 + p_max + 4) ^ 4 :=
    Nat.le_self_pow (by decide) _
  set u := Nat.log 2 L
  have hu300 : 300 ≤ u := h.three_hundred_le_log_log
  have hu_pow : 2 ^ u ≤ L := Nat.pow_log_le_self 2 (by omega)
  have hL_lt_u : L < 2 ^ (u + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two L
  have hu1_sq_le_L : (u + 1) ^ 2 ≤ L := by
    have hm_ge : 150 ≤ u / 2 := by omega
    have hsq : (u / 2) ^ 2 ≤ 2 ^ (u / 2) := Nat.sq_le_two_pow (by omega)
    have hlin : u + 1 ≤ (u / 2) ^ 2 := by
      have : 4 * (u / 2) ≤ (u / 2) * (u / 2) := Nat.mul_le_mul_right _ (by omega)
      rw [← sq] at this
      omega
    have := hlin.trans hsq
    nat_log
  set D := 11 * q_min
  have hD_sq_le_L : D ^ 2 ≤ L := by
    have hqm2 : q_min ^ 2 ≤ (max q_min 1 + p_max + 4) ^ 2 :=
      Nat.pow_le_pow_left ((le_max_left q_min 1).trans (by omega)) 2
    have hp2_4 : (max q_min 1 + p_max + 4) ^ 2 ≤ (max q_min 1 + p_max + 4) ^ 4 :=
      Nat.pow_le_pow_right (by omega) (by decide)
    have h121 : D ^ 2 = 121 * q_min ^ 2 := by
      dsimp only [D]
      ring
    nlinarith
  have hDu_le_L : D * (u + 1) ≤ L :=
    (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      ((Nat.mul_pow D (u + 1) 2).symm ▸ (sq L).symm ▸ Nat.mul_le_mul hD_sq_le_L hu1_sq_le_L)
  have hLD_le_n : L ^ D ≤ n := by
    have : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
    nat_log
  have h16_le_L : 16 * (p_max + 2) ≤ L := by omega
  have hbase_L11 : 16 * (p_max + 2) * L ^ 10 ≤ L ^ 11 :=
    (Nat.mul_le_mul_right _ h16_le_L).trans_eq (pow_succ' L 10).symm
  have hpow_q : (16 * (p_max + 2) * n * L ^ 10) ^ q_min ≤ U ^ q_min := by
    calc (16 * (p_max + 2) * n * L ^ 10) ^ q_min
        = (16 * (p_max + 2) * L ^ 10) ^ q_min * n ^ q_min := by
          rw [show 16 * (p_max + 2) * n * L ^ 10 = (16 * (p_max + 2) * L ^ 10) * n by ring,
            Nat.mul_pow]
      _ ≤ (L ^ 11) ^ q_min * n ^ q_min :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbase_L11 q_min)
      _ = L ^ D * n ^ q_min := by rw [← Nat.pow_mul]
      _ ≤ n * n ^ q_min := Nat.mul_le_mul_right _ hLD_le_n
      _ = n ^ (q_min + 1) := (pow_succ' n q_min).symm
      _ ≤ U ^ q_min := h.n_pow_succ_le_univ_pow
  exact (Nat.pow_le_pow_iff_left (Nat.ne_of_gt h.q_min_pos)).mp hpow_q

/-- Across `ValidRegime`, `U ≤ 2 ^ w` unconditionally implies `8 * n * w < 2 ^ w`. -/
theorem validRegime_eight_mul_n_mul_w_lt_two_pow {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hfitU : U ≤ 2 ^ w) :
    8 * n * w < 2 ^ w := by
  set L := Nat.log 2 n
  have hL4 : 4 ≤ L := h.four_le_log
  have hn2 := h.two_le_n
  by_cases hw : w ≤ 2 * L ^ 10
  · have hpoly := validRegime_poly_mul_n_le_univ h
    have hpos : 0 < n * L ^ 10 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    have h1 : 8 * n * w ≤ 16 * (n * L ^ 10) := by
      calc 8 * n * w ≤ 8 * n * (2 * L ^ 10) := Nat.mul_le_mul_left _ hw
        _ = 16 * (n * L ^ 10) := by ring
    have hle : 8 * n * w < 16 * (p_max + 2) * n * L ^ 10 :=
      (h1.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega : 16 < 16 * (p_max + 2)) hpos)).trans_eq
        (by ring)
    exact (hle.trans_le hpoly).trans_le hfitU
  · push Not at hw
    set k := w / 2
    have hL10_ge : 4 ^ 10 ≤ L ^ 10 := Nat.pow_le_pow_left hL4 10
    have hwk_ge : L + 4 ≤ w - k := by
      have h9 : 4 ^ 9 ≤ L ^ 9 := Nat.pow_le_pow_left hL4 9
      have hL_lt : L + 4 ≤ L ^ 10 := by
        have : 4 ^ 9 * L ≤ L ^ 10 := (Nat.mul_le_mul_right L h9).trans_eq (pow_succ L 9).symm
        omega
      omega
    have hn_lt : 8 * n < 2 ^ (w - k) := by
      have hn_pow : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two n
      calc 8 * n < 2 ^ 3 * 2 ^ (L + 1) := Nat.mul_lt_mul_of_pos_left hn_pow (by decide)
        _ = 2 ^ (L + 4) := (Nat.pow_add 2 3 (L + 1)).symm.trans (congrArg (2 ^ ·) (by omega))
        _ ≤ 2 ^ (w - k) := Nat.pow_le_pow_right Nat.two_pos hwk_ge
    have hw_lt : w < 2 ^ k := by
      have hsq : k ^ 2 ≤ 2 ^ k := Nat.sq_le_two_pow (by omega)
      have hw_k2 : w < k ^ 2 := by
        have hk4 : 4 * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
        rw [← sq] at hk4
        omega
      exact hw_k2.trans_le hsq
    calc 8 * n * w < 2 ^ (w - k) * 2 ^ k := Nat.mul_lt_mul'' hn_lt hw_lt
      _ = 2 ^ w := by rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.div_le_self w 2)]

private theorem log_le_twelve_mul_clmulChunkBits (n : ℕ) :
    Nat.log 2 n ≤ 12 * clmulChunkBits n := by
  by_cases h3 : Nat.log 2 n < 3
  · have := clmulChunkBits_pos n
    omega
  · push Not at h3
    have hn2 : 2 ≤ n := by
      rcases lt_or_ge n 2 with hn | hn
      · have : Nat.log 2 n = 0 := Nat.log_eq_zero_iff.mpr (by omega)
        omega
      · exact hn
    set q := Nat.log 2 n / 3
    have hmax_q : max 1 (Nat.log 2 (max n 2) / 3) = q := by
      rw [max_eq_left hn2]
      exact max_eq_right (by omega : 1 ≤ q)
    have hlt : q < 3 ^ (clmulChunkExp n + 1) := by
      dsimp only [clmulChunkExp]
      rw [hmax_q]
      exact Nat.lt_pow_succ_log_self (by decide) q
    rw [pow_succ' 3 _] at hlt
    dsimp only [clmulChunkBits]
    omega

/-- Explicit `O_{p_max}(1)` Four-Russians half-limb bound `effHalfLimbs n t ≤ 72 * (p_max + 2)`
for every trinomial step `t = trinomialStep T s` with `T ≤ P.paddedUniv` and
`s ≤ 4 * (p_max + 2) * Nat.log 2 n`. -/
theorem effHalfLimbs_canonical_le {U V n R p_min q_min p_max q_max T s : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hT : T ≤ (canonicalSchedule h).paddedUniv)
    (hs : s ≤ 4 * (p_max + 2) * Nat.log 2 n) :
    effHalfLimbs n (trinomialStep T s) ≤ 72 * (p_max + 2) := by
  set t := trinomialStep T s
  by_cases hle : t ≤ clmulChunkExp n
  · dsimp only [effHalfLimbs, effLimbExp]
    rw [min_eq_right hle, Nat.sub_self, pow_zero]
    omega
  · push Not at hle
    have heff : effHalfLimbs n t * clmulChunkBits n = 3 ^ t := by
      have hmul := effHalfLimbs_mul_effChunkBits n t
      dsimp only [effChunkBits, effLimbExp] at hmul
      rwa [min_eq_left hle.le] at hmul
    set L := Nat.log 2 n
    have hL4 : 4 ≤ L := h.four_le_log
    have hL_cl : L ≤ 12 * clmulChunkBits n := log_le_twelve_mul_clmulChunkBits n
    have hpad := paddedUniv_le_two_pow_mul_log h
    have h4pL_pos : 1 ≤ 4 * (p_max + 2) * L := Nat.mul_pos (by omega) (by omega)
    have hcl_T : Nat.clog 2 (max T 2) ≤ 4 * (p_max + 2) * L := by
      refine Nat.clog_le_of_le_pow (max_le ?_ ?_)
      · exact hT.trans (hpad.trans (Nat.pow_le_pow_right Nat.two_pos
          (Nat.mul_le_mul_right L (by omega))))
      · exact (by decide : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right Nat.two_pos h4pL_pos
    have hdeg := trinomialDeg_le_three_mul T s
    dsimp only [trinomialDeg] at hdeg
    have h3t : 3 ^ t ≤ 6 * (p_max + 2) * L := by
      have hmul2 : 2 * 3 ^ t ≤ 2 * (6 * (p_max + 2) * L) :=
        (hdeg.trans (Nat.mul_le_mul_left 3 (max_le hcl_T (max_le hs h4pL_pos)))).trans_eq
          (by ring)
      exact Nat.le_of_mul_le_mul_left hmul2 Nat.two_pos
    have hprod : effHalfLimbs n t * clmulChunkBits n ≤ (72 * (p_max + 2)) * clmulChunkBits n := by
      rw [heff]
      exact (h3t.trans (Nat.mul_le_mul_left _ hL_cl)).trans_eq (by ring)
    exact Nat.le_of_mul_le_mul_right hprod (clmulChunkBits_pos n)

/-- Parameter-only `O_{p_max}(1)` upper bound on `idCompressorCostBound`. -/
@[expose] def maxIdCompCost (p_max : ℕ) : ℕ :=
  let L₂ := 144 * (p_max + 2)
  6 * L₂ + (2 + 30 * L₂ + 14 * L₂ ^ 2) * 2

/-- Parameter-only `O_{q_min, p_max}(1)` upper bound on `routerRoundCostBound`. -/
@[expose] def maxRouterCost (q_min p_max : ℕ) : ℕ :=
  let epsInv := routerEpsInv p_max
  let alphaInv := routerAlphaInv q_min
  let c := FeistelPerm.childRouterChars epsInv
  let q := FeistelPerm.childRouterRep epsInv alphaInv
  let dtCost := (2 * c + 2) * (2 * q * c)
  let L₂ := 144 * (p_max + 2)
  let kMax := smallRouterMaxDegree epsInv alphaInv
  let triCost := 6 * L₂ + (2 + 30 * L₂ + 14 * L₂ ^ 2) * kMax
  max dtCost triCost

/-- Combined `O_{q_min, p_max}(1)` single-level routing step cost bound. -/
@[expose] def maxLevelStepCost (q_min p_max : ℕ) : ℕ :=
  maxRouterCost q_min p_max + maxIdCompCost p_max

/-- Level-`ℓ` ID bit width is at most `8 * Nat.log 2 n` (`O(log n)`) across `ValidRegime`. -/
theorem canonical_idBits_le_mul_log {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hℓ : ℓ ≤ (canonicalSchedule h).depth) :
    (canonicalSchedule h).idBits ℓ ≤ 8 * Nat.log 2 n := by
  let P := canonicalSchedule h
  set L := Nat.log 2 n
  have hL4 : 4 ≤ L := h.four_le_log
  have hnf_le_n : P.nFloor ℓ ≤ n := by
    have hmul : P.numNodes ℓ * P.nFloor ℓ ≤ n := by
      rw [canonicalSchedule_nFloor_div_eq h hℓ]
      exact Nat.mul_div_le n _
    exact (Nat.le_mul_of_pos_left _ (P.numNodes_pos ℓ)).trans hmul
  rw [canonicalSchedule_idBits_eq h ℓ]
  dsimp only [idBits]
  rw [← canonicalSchedule_nFloor_eq h ℓ]
  change 4 * Nat.clog 2 (2 * max (P.nFloor ℓ) 1) ≤ 8 * L
  rw [max_eq_left (P.nFloor_pos ℓ hℓ)]
  have hcl : Nat.clog 2 (2 * P.nFloor ℓ) ≤ L + 2 := by
    refine Nat.clog_le_of_le_pow ?_
    have hn_lt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two n
    calc 2 * P.nFloor ℓ ≤ 2 * 2 ^ (L + 1) := by omega
      _ = 2 ^ (L + 2) := (pow_succ' 2 _).symm
  calc 4 * Nat.clog 2 (2 * P.nFloor ℓ) ≤ 4 * (L + 2) := Nat.mul_le_mul_left 4 hcl
    _ ≤ 8 * L := by omega

/-- Level-`ℓ` router output bit width is `O_{p_max}(log n)` across `ValidRegime`. -/
theorem canonical_branchBits_le_mul_log {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hℓ : ℓ < (canonicalSchedule h).depth) :
    (canonicalSchedule h).branchBits ℓ ≤ 2 * (p_max + 2) * Nat.log 2 n := by
  let P := canonicalSchedule h
  have hpad := paddedUniv_le_two_pow_mul_log h
  have hcbb : P.branchBits ℓ ≤ P.cumBranchBits P.depth := by
    have h1 : P.cumBranchBits ℓ + P.branchBits ℓ = P.cumBranchBits (ℓ + 1) := rfl
    have h2 : P.cumBranchBits (ℓ + 1) ≤ P.cumBranchBits P.depth := cumBranchBits_mono P hℓ
    omega
  have h2pow : 2 ^ P.cumBranchBits P.depth ≤ P.paddedUniv := by
    have heq := P.numNodes_mul_idUniv_mul_quotUniv (Nat.one_le_of_lt P.two_le_depth) le_rfl
    dsimp only [TreeSchedule.numNodes] at heq
    rw [Nat.mul_assoc] at heq
    have hpos : 1 ≤ 2 ^ P.idBits P.depth * P.quotUniv P.depth :=
      Nat.mul_pos (Nat.two_pow_pos _) (P.quotUniv_pos P.depth)
    exact (Nat.le_mul_of_pos_right _ hpos).trans heq.le
  exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
    ((Nat.pow_le_pow_right Nat.two_pos hcbb).trans (h2pow.trans hpad))

/-- ID-compressor right-hand universe fits inside `P.paddedUniv`. -/
theorem idCompRightUniv_le_paddedUniv (P : TreeSchedule) {ℓ : ℕ}
    (hℓ : ℓ ≤ P.depth) :
    P.idCompRightUniv ℓ ≤ P.paddedUniv := by
  dsimp only [TreeSchedule.idCompRightUniv]
  by_cases h1le : ℓ ≤ 1
  · rw [ite_eq_left h1le]
    have heq := P.numNodes_mul_idUniv_mul_quotUniv le_rfl (Nat.one_le_of_lt P.two_le_depth)
    dsimp only [TreeSchedule.quotUniv] at heq
    exact (Nat.le_mul_of_pos_left _
      (Nat.mul_pos (P.numNodes_pos 1) (Nat.two_pow_pos _))).trans heq.le
  · rw [ite_eq_right h1le]
    have heq := P.numNodes_mul_idUniv_mul_quotUniv (by omega : 1 ≤ ℓ - 1) (by omega)
    have hrem : P.remBits (ℓ - 1) ≤ P.idBits (ℓ - 1) := by
      dsimp only [TreeSchedule.remBits]
      omega
    have hpos : 1 ≤ P.numNodes (ℓ - 1) * P.quotUniv (ℓ - 1) :=
      Nat.mul_pos (P.numNodes_pos _) (P.quotUniv_pos _)
    calc 2 ^ P.remBits (ℓ - 1) ≤ 2 ^ P.idBits (ℓ - 1) := Nat.pow_le_pow_right Nat.two_pos hrem
      _ ≤ (P.numNodes (ℓ - 1) * P.quotUniv (ℓ - 1)) * 2 ^ P.idBits (ℓ - 1) :=
          Nat.le_mul_of_pos_left _ hpos
      _ = P.numNodes (ℓ - 1) * 2 ^ P.idBits (ℓ - 1) * P.quotUniv (ℓ - 1) := by ring
      _ = P.paddedUniv := heq

/-- Router right-hand universe fits inside `P.paddedUniv`. -/
theorem routerRightUniv_le_paddedUniv (P : TreeSchedule) {ℓ : ℕ}
    (hℓ : ℓ ≤ P.depth) :
    P.routerRightUniv ℓ ≤ P.paddedUniv := by
  dsimp only [TreeSchedule.routerRightUniv]
  by_cases h0 : ℓ = 0
  · subst h0
    rw [ite_eq_left rfl]
    have heq := P.numNodes_mul_idUniv_mul_quotUniv le_rfl (Nat.one_le_of_lt P.two_le_depth)
    dsimp only [TreeSchedule.quotUniv] at heq
    calc 2 ^ P.idBits 1 * P.quotOne
        ≤ P.numNodes 1 * (2 ^ P.idBits 1 * P.quotOne) :=
          Nat.le_mul_of_pos_left _ (P.numNodes_pos 1)
      _ = P.paddedUniv := by rw [← Nat.mul_assoc, heq]
  · rw [ite_eq_right h0]
    have heq := P.numNodes_mul_idUniv_mul_quotUniv (by omega : 1 ≤ ℓ) hℓ
    have hpos : 1 ≤ P.numNodes ℓ * P.quotUniv ℓ :=
      Nat.mul_pos (P.numNodes_pos ℓ) (P.quotUniv_pos ℓ)
    calc 2 ^ (P.idBits ℓ - P.branchBits ℓ) ≤ 2 ^ P.idBits ℓ :=
          Nat.pow_le_pow_right Nat.two_pos (Nat.sub_le _ _)
      _ ≤ (P.numNodes ℓ * P.quotUniv ℓ) * 2 ^ P.idBits ℓ := Nat.le_mul_of_pos_left _ hpos
      _ = P.numNodes ℓ * 2 ^ P.idBits ℓ * P.quotUniv ℓ := by ring
      _ = P.paddedUniv := heq

/-- Uniform `O_{p_max}(1)` bound on `idCompressorCostBound` across `ValidRegime`. -/
theorem idCompressorCostBound_le {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hℓ : ℓ ≤ (canonicalSchedule h).depth) :
    idCompressorCostBound (canonicalSchedule h) ℓ n ≤ maxIdCompCost p_max := by
  let P := canonicalSchedule h
  have hL₀ : effHalfLimbs n (trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)) ≤
      72 * (p_max + 2) :=
    effHalfLimbs_canonical_le h (idCompRightUniv_le_paddedUniv P hℓ)
      ((canonical_idBits_le_mul_log h hℓ).trans
        (Nat.mul_le_mul_right _ (by omega : 8 ≤ 4 * (p_max + 2))))
  dsimp only [idCompressorCostBound, maxIdCompCost]
  set L₂ := 2 * effHalfLimbs n (trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ))
  have hL₂ : L₂ ≤ 144 * (p_max + 2) := (Nat.mul_le_mul_left 2 hL₀).trans_eq (by ring)
  have hsq : L₂ ^ 2 ≤ (144 * (p_max + 2)) ^ 2 := Nat.pow_le_pow_left hL₂ 2
  nlinarith

/-- Uniform `O_{q_min, p_max}(1)` bound on `routerRoundCostBound` across `ValidRegime`. -/
theorem routerRoundCostBound_le {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hℓ : ℓ < (canonicalSchedule h).depth) :
    routerRoundCostBound (canonicalSchedule h) ℓ n ≤ maxRouterCost q_min p_max := by
  let P := canonicalSchedule h
  have heps : P.epsInv = routerEpsInv p_max := canonicalSchedule_epsInv h
  have halpha : P.alphaInv = routerAlphaInv q_min := canonicalSchedule_alphaInv h
  dsimp only [routerRoundCostBound, maxRouterCost]
  split_ifs with hdt
  · rw [heps, halpha]
    exact le_max_left _ _
  · refine le_trans ?_ (le_max_right _ _)
    have hk_le := P.smallRouterDegree_le (canonicalSchedule_concentrationReady h) hℓ hdt
    rw [heps, halpha] at hk_le
    have hL₀ : effHalfLimbs n (trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ)) ≤
        72 * (p_max + 2) :=
      effHalfLimbs_canonical_le h (routerRightUniv_le_paddedUniv P hℓ.le)
        ((canonical_branchBits_le_mul_log h hℓ).trans (Nat.mul_le_mul_right _ (by omega)))
    set L₂ := 2 * effHalfLimbs n (trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ))
    have hL₂ : L₂ ≤ 144 * (p_max + 2) := (Nat.mul_le_mul_left 2 hL₀).trans_eq (by ring)
    have hsq : L₂ ^ 2 ≤ (144 * (p_max + 2)) ^ 2 := Nat.pow_le_pow_left hL₂ 2
    have hmul : (2 + 30 * L₂ + 14 * L₂ ^ 2) * (2 * FeistelPerm.childRouterHalfInd (P.nHigh ℓ)) ≤
        (2 + 30 * (144 * (p_max + 2)) + 14 * (144 * (p_max + 2)) ^ 2) *
          smallRouterMaxDegree (routerEpsInv p_max) (routerAlphaInv q_min) :=
      Nat.mul_le_mul (by nlinarith) hk_le
    dsimp only [TrinomialEvalProg.trinomialEvalCost]
    change 6 * L₂ + (2 + 30 * L₂ + 14 * L₂ ^ 2) *
        (2 * FeistelPerm.childRouterHalfInd (P.nHigh ℓ)) ≤ _
    linarith

/-! ## Section 2: Unified Word and Bitstream Offset Schedule -/

/-- Scratch word count at `base` covering all trinomial polynomial-evaluation limb buffers. -/
@[expose] def scratchWords (P : TreeSchedule) (w : ℕ) : ℕ :=
  packedWords (18 * Nat.clog 2 (max P.paddedUniv 2) + 18) 1 w

/-- Word count of the Four-Russians carryless-multiplication table at `base + scratchWords P w`. -/
@[expose] def clmulWords (P : TreeSchedule) (w : ℕ) : ℕ :=
  packedWords (2 ^ (2 * clmulChunkBits P.cap)) (2 * clmulChunkBits P.cap) w

/-- Bit width of every `LevelDesc` field (`⌈log₂ P.univ⌉`). -/
@[expose] def descFieldBits (P : TreeSchedule) : ℕ :=
  Nat.clog 2 P.univ

/-- Combined leaf `(quot, val)` universe `Q_depth * V`. -/
@[expose] def leafX (P : TreeSchedule) : ℕ :=
  P.quotUniv P.depth * P.valBound

/-- Leaf ID universe `U_leaf = 2 ^ idBits depth`. -/
@[expose] def leafU (P : TreeSchedule) : ℕ :=
  2 ^ P.idBits P.depth

/-- Leaf capacity `n_leaf = nLow depth`. -/
@[expose] def leafN (P : TreeSchedule) : ℕ :=
  P.nLow P.depth

/-- Leaf subset count `chooseUn = C(U_leaf, n_leaf)`. -/
@[expose] def leafChooseUn (P : TreeSchedule) : ℕ :=
  (leafU P).choose (leafN P)

/-- Leaf subset index bit width `⌈log₂(chooseUn + 1)⌉`. -/
@[expose] def leafSubBitsOf (P : TreeSchedule) : ℕ :=
  Nat.clog 2 (leafChooseUn P + 1)

/-- Leaf spillover radix `Spillover.spillUniv (leafX P) n_leaf`. -/
@[expose] def leafSpillRadix (P : TreeSchedule) : ℕ :=
  Spillover.spillUniv (leafX P) (leafN P)

/-- Logical `Minimap` header bit width `max 1 ⌈log₂(headerUniv)⌉`. -/
@[expose] def leafHdrBits (P : TreeSchedule) : ℕ :=
  max 1 (Minimap.headerBits (leafU P) (leafN P) (leafX P) (leafN P))

/-- Per-leaf spillover-vector header bit width `max 1 ⌈log₂(spillRadix ^ n_leaf)⌉`. -/
@[expose] def leafSpillHdrBitsOf (P : TreeSchedule) : ℕ :=
  max 1 (Nat.clog 2 ((leafSpillRadix P) ^ (leafN P)))

/-- Slot index bit width `⌈log₂(2 * n_leaf + 2)⌉` for `MinimapEnv`. -/
@[expose] def leafSlotBits (P : TreeSchedule) : ℕ :=
  Nat.clog 2 (2 * leafN P + 2)

/-- `subTab` entry bit width `max 1 ⌈log₂(1 + n_leaf ^ 2)⌉`. -/
@[expose] def leafSubEntryBitsOf (P : TreeSchedule) : ℕ :=
  max 1 (Nat.clog 2 (1 + leafN P * leafN P))

/-- Element bit width `idBits depth + 1` for Fisher–Yates leaf permutations (`MinimapScanEnv`). -/
@[expose] def schemeElemBitsOf (P : TreeSchedule) : ℕ :=
  P.idBits P.depth + 1

/-- Pointer/counter bit width `⌈log₂(cap + 2)⌉`. -/
@[expose] def ptrBitsOf (P : TreeSchedule) : ℕ :=
  Nat.clog 2 (P.cap + 2)

/-- Sentinel count bit width `⌈log₂(cap + 1)⌉` at offset `0`. -/
@[expose] def sentCountBitsOf (P : TreeSchedule) : ℕ :=
  Nat.clog 2 (P.cap + 1)

/-- Bit offset of the active-sentinel counter at the start of the bitstream. -/
@[expose] def sentCountOff : ℕ := 0

/-- Bit offset of the single pad-cardinality flag following `sentCountOff`. -/
@[expose] def padCardOff (P : TreeSchedule) : ℕ := sentCountBitsOf P

/-- Bit offset of the Fisher–Yates leaf permutation schemes following `padCardOff`. -/
@[expose] def schemeBitOffOf (P : TreeSchedule) : ℕ :=
  padCardOff P + 1

/-- Bit offset of the leaf `Minimap` lookup table following `schemeBitOffOf`. -/
@[expose] def mmTabBitOffOf (P : TreeSchedule) : ℕ :=
  schemeBitOffOf P + leafU P * ((leafU P + leafN P) * schemeElemBitsOf P)

/-- Canonical lookup `MinimapEnv` at `streamBase` and `mmTabBitOffOf P`. -/
@[expose] def canonicalMinimapEnv (P : TreeSchedule) (w streamBase : ℕ) : MinimapEnv :=
  let mbo := mmTabBitOffOf P
  { w := w
    streamBase := streamBase
    uLeaf := leafU P
    nLeaf := leafN P
    spillRadix := leafSpillRadix P
    hdrBits := leafHdrBits P
    subEntryBits := leafSubEntryBitsOf P
    mmTabBitOff := mbo
    subTabOff := mbo + (leafN P + 1) * leafHdrBits P }

/-- Canonical transition and relocation layout `MinimapReplaceLayout` directly following
`canonicalMinimapEnv P 0 0`. -/
@[expose] def canonicalMinimapReplaceLayout (P : TreeSchedule) : MinimapReplaceLayout :=
  let mm := canonicalMinimapEnv P 0 0
  let sbb := leafSubBitsOf P
  let slb := leafSlotBits P
  let tso := mmLookupEndOff mm
  let tmo := tso + leafChooseUn P * leafN P * leafU P * sbb
  let ro := tmo + leafChooseUn P * leafN P * leafU P * (3 * slb)
  { subBits := sbb
    slotBits := slb
    transSubOff := tso
    transMetaOff := tmo
    relocOff := ro }

/-- Bit offset of the minimap subset-choice table `chooseTab`. -/
@[expose] def chooseTabOffOf (P : TreeSchedule) : ℕ :=
  mmTablesEndOff (canonicalMinimapEnv P 0 0) (canonicalMinimapReplaceLayout P)

/-- Bit offset of the minimap subset-element table `elemTab`. -/
@[expose] def elemTabOffOf (P : TreeSchedule) : ℕ :=
  chooseTabOffOf P + (leafU P + 1) * (leafN P + 1) * leafSubBitsOf P

/-- Bit offset of the Fisher–Yates active-element scratch table `actTab`. -/
@[expose] def mmActOffOf (P : TreeSchedule) : ℕ :=
  elemTabOffOf P + leafChooseUn P * leafN P * P.idBits P.depth

/-- Bit offset of the minimap slot-decoding scratch buffer. -/
@[expose] def mmBufOffOf (P : TreeSchedule) : ℕ :=
  mmActOffOf P + (leafU P + leafN P)

/-- Base bit offset of the per-level `LevelDesc` records (`0..depth`). -/
@[expose] def descBaseOffOf (P : TreeSchedule) : ℕ :=
  mmBufOffOf P + leafN P * leafSlotBits P

/-- Canonical `MinimapBaseSubEnv` wiring `canonicalMinimapEnv`, `canonicalMinimapReplaceLayout`,
and all shared minimap initialization offsets (`chooseOff`, `elemOff`, `schemeOff`, `actOff`,
`bufOff`). -/
@[expose] def canonicalMinimapBaseSubEnv (P : TreeSchedule) (w streamBase : ℕ) :
    MinimapBaseSubEnv :=
  let ctx : MinimapTablesCtx :=
    ⟨canonicalMinimapEnv P w streamBase, canonicalMinimapReplaceLayout P⟩
  let initEnv : MinimapInitEnv := ⟨ctx, leafChooseUn P, chooseTabOffOf P⟩
  let elemEnv : MinimapElemEnv := ⟨initEnv, P.idBits P.depth, elemTabOffOf P⟩
  let scanEnv : MinimapScanEnv := ⟨elemEnv, schemeBitOffOf P, mmActOffOf P⟩
  ⟨scanEnv, mmBufOffOf P⟩

/-- Bit width of the DFS initialization scratch buffer (nonzero when `3 ≤ P.depth`). -/
@[expose] def dfsScratchBitsOf (P : TreeSchedule) : ℕ :=
  if 3 ≤ P.depth then sub3TotalBits P (leafSubBitsOf P) else 0

/-- Bit offset of the DFS initialization scratch buffer after the `LevelDesc` table. -/
@[expose] def dfsScratchOffOf (P : TreeSchedule) : ℕ :=
  descBaseOffOf P + (P.depth + 1) * (24 * descFieldBits P)

/-- Bit width of the shared level-3 DFS lookup table (nonzero when `3 ≤ P.depth`). -/
@[expose] def dfsTabBitsOf (P : TreeSchedule) : ℕ :=
  if 3 ≤ P.depth then
    let tagB := Nat.clog 2 (P.cap + P.depth + 2)
    2 ^ (sub3TotalBits P (leafSubBitsOf P) + P.idBits 3) * (tagB + P.idBits 3)
  else 0

/-- Bit offset of the shared level-3 DFS lookup table. -/
@[expose] def dfsTabOffOf (P : TreeSchedule) : ℕ :=
  dfsScratchOffOf P + dfsScratchBitsOf P

/-- Per-level hash-seed slice bit width (`routerSeedBits 0` at `0`, `N_ℓ * nodeHashSeedBits ℓ` for
`1 ≤ ℓ ≤ depth`). -/
@[expose] def levelSeedSliceBits (P : TreeSchedule) (ℓ : ℕ) : ℕ :=
  if ℓ = 0 then P.routerSeedBits 0
  else if ℓ ≤ P.depth then P.numNodes ℓ * P.nodeHashSeedBits ℓ
  else 0

/-- Base bit offset of the primary per-level hash-seed region. -/
@[expose] def seedRegionOffOf (P : TreeSchedule) : ℕ :=
  dfsTabOffOf P + dfsTabBitsOf P

/-- Starting bit offset of level `ℓ`'s primary hash-seed slice. -/
@[expose] def seedBaseOffOf (P : TreeSchedule) (ℓ : ℕ) : ℕ :=
  seedRegionOffOf P + ∑ j ∈ Finset.range ℓ, levelSeedSliceBits P j

/-- Base bit offset of the alternate (global-rehash) hash-seed region. -/
@[expose] def altSeedRegionOffOf (P : TreeSchedule) : ℕ :=
  seedRegionOffOf P + ∑ j ∈ Finset.range (P.depth + 1), levelSeedSliceBits P j

/-- Starting bit offset of level `ℓ`'s alternate hash-seed slice. -/
@[expose] def altSeedBaseOffOf (P : TreeSchedule) (ℓ : ℕ) : ℕ :=
  altSeedRegionOffOf P + ∑ j ∈ Finset.range ℓ, levelSeedSliceBits P j

/-- Per-node `WaitListEnv` slice bit width at level `2 ≤ ℓ ≤ depth`. -/
@[expose] def nodeWaitSliceBits (P : TreeSchedule) (ℓ : ℕ) : ℕ :=
  Nat.clog 2 (P.waitCap ℓ + 1) +
    P.waitCap ℓ * (P.idBits ℓ + 4) +
    P.waitCap ℓ * P.idBits (ℓ - 1)

/-- Total waiting-list bit width across all `numNodes ℓ` nodes at level `2 ≤ ℓ ≤ depth`. -/
@[expose] def levelWaitSliceBits (P : TreeSchedule) (ℓ : ℕ) : ℕ :=
  if 2 ≤ ℓ ∧ ℓ ≤ P.depth then P.numNodes ℓ * nodeWaitSliceBits P ℓ else 0

/-- Base bit offset of the waiting-list region. -/
@[expose] def waitRegionOffOf (P : TreeSchedule) : ℕ :=
  altSeedRegionOffOf P + ∑ j ∈ Finset.range (P.depth + 1), levelSeedSliceBits P j

/-- Starting bit offset of level `ℓ`'s waiting-list slice. -/
@[expose] def waitBaseOffOf (P : TreeSchedule) (ℓ : ℕ) : ℕ :=
  waitRegionOffOf P + ∑ j ∈ Finset.range ℓ, levelWaitSliceBits P j

/-- Per-node SWAR `metaWord` bit width `tableCap ℓ * (idBits ℓ + 4)` at `2 ≤ ℓ < depth`. -/
@[expose] def nodeInnerMetaBits (P : TreeSchedule) (ℓ : ℕ) : ℕ :=
  P.tableCap ℓ * (P.idBits ℓ + 4)

/-- Total SWAR `metaWord` bit width across all nodes at inner level `2 ≤ ℓ < depth`. -/
@[expose] def levelInnerMetaSliceBits (P : TreeSchedule) (ℓ : ℕ) : ℕ :=
  if 2 ≤ ℓ ∧ ℓ < P.depth then P.numNodes ℓ * nodeInnerMetaBits P ℓ else 0

/-- Base bit offset of the inner-node metadata region. -/
@[expose] def metaRegionOffOf (P : TreeSchedule) : ℕ :=
  waitRegionOffOf P + ∑ j ∈ Finset.range (P.depth + 1), levelWaitSliceBits P j

/-- Starting bit offset of level `ℓ`'s inner-node metadata slice. -/
@[expose] def metaBaseOffOf (P : TreeSchedule) (ℓ : ℕ) : ℕ :=
  metaRegionOffOf P + ∑ j ∈ Finset.range ℓ, levelInnerMetaSliceBits P j

/-- Total bit width of the DFS-indexed level-3 subtree metadata region (when `3 ≤ depth`). -/
@[expose] def sub3RegionBitsOf (P : TreeSchedule) : ℕ :=
  if 3 ≤ P.depth then P.numNodes 3 * sub3TotalBits P (leafSubBitsOf P) else 0

/-- Base bit offset of the level-3 subtree metadata region. -/
@[expose] def sub3BaseOffOf (P : TreeSchedule) : ℕ :=
  metaRegionOffOf P + ∑ j ∈ Finset.range P.depth, levelInnerMetaSliceBits P j

/-- Leaf subset-index bit width when `depth < 3` (not folded into `sub3RegionBitsOf`). -/
@[expose] def leafSub2BitsOf (P : TreeSchedule) : ℕ :=
  if P.depth < 3 then P.numNodes P.depth * leafSubBitsOf P else 0

/-- Base bit offset of the depth-`< 3` leaf subset-index slice. -/
@[expose] def leafSub2BaseOffOf (P : TreeSchedule) : ℕ :=
  sub3BaseOffOf P + sub3RegionBitsOf P

/-- Base bit offset of the per-leaf spillover header array. -/
@[expose] def leafSpillHdrBaseOffOf (P : TreeSchedule) : ℕ :=
  leafSub2BaseOffOf P + leafSub2BitsOf P

/-! ### `O(R)` pre-forest rehashing and path workspace -/

/-- Maximum item count in any level-1 subtree during subtree/global rehashing. -/
@[expose] def workMaxSubtreeItems (P : TreeSchedule) : ℕ :=
  P.nHigh 1 + 2 * P.delta 1

/-- Maximum radix pass bit width for sorting level-1 subtree IDs. -/
@[expose] def maxRadBitsOf (P : TreeSchedule) : ℕ :=
  (P.idBits 1 + 3) / 4

/-- Seed bit width for the temporary root bridge router using `bridgeStepBits`. -/
@[expose] def bridgeSeedBitsOf (P : TreeSchedule) : ℕ :=
  2 * FeistelPerm.childRouterHalfInd (P.nHigh 0) *
    trinomialDeg (P.routerRightUniv 0) (bridgeStepBits P)

/-- Bit offset of the temporary minimap spillover-header scratch slot. -/
@[expose] def workTmpHdrOffOf (P : TreeSchedule) : ℕ :=
  leafSpillHdrBaseOffOf P + P.numNodes P.depth * leafSpillHdrBitsOf P

/-- Bit offset of the `depth + 1` path descriptor stack in workspace. -/
@[expose] def workPathOffOf (P : TreeSchedule) : ℕ :=
  workTmpHdrOffOf P + leafHdrBits P

/-- Bit offset of the primary radix-sort array for subtree rehashing. -/
@[expose] def workRadixArrOffOf (P : TreeSchedule) : ℕ :=
  workPathOffOf P + (P.depth + 1) * (4 * descFieldBits P)

/-- Bit offset of the auxiliary radix-sort scratch array. -/
@[expose] def workRadixTmpOffOf (P : TreeSchedule) : ℕ :=
  workRadixArrOffOf P + workMaxSubtreeItems P * (P.idBits 1 + ptrBitsOf P)

/-- Bit offset of the radix-sort histogram count array. -/
@[expose] def workRadixCntOffOf (P : TreeSchedule) : ℕ :=
  workRadixTmpOffOf P + workMaxSubtreeItems P * (P.idBits 1 + ptrBitsOf P)

/-- Bit offset of the packed subtree-items scratch buffer. -/
@[expose] def workSubtreeItemsOffOf (P : TreeSchedule) : ℕ :=
  workRadixCntOffOf P + 2 ^ maxRadBitsOf P * ptrBitsOf P

/-- Length of the workspace bucket-count array `max N₁ workMaxSubtreeItems`. -/
@[expose] def workBucketCntLenOf (P : TreeSchedule) : ℕ :=
  max (P.numNodes 1) (workMaxSubtreeItems P)

/-- Bit offset of the workspace bucket-count array. -/
@[expose] def workBucketCntOffOf (P : TreeSchedule) : ℕ :=
  workSubtreeItemsOffOf P + workMaxSubtreeItems P * (6 * descFieldBits P + 1)

/-- Bit offset of the root-bucket prefix-sum array during global rehash. -/
@[expose] def workRootPrefOffOf (P : TreeSchedule) : ℕ :=
  workBucketCntOffOf P + workBucketCntLenOf P * ptrBitsOf P

/-- Bit offset of the temporary bridge-router seed buffer during global rehash. -/
@[expose] def workBridgeSeedOffOf (P : TreeSchedule) : ℕ :=
  workRootPrefOffOf P + (P.numNodes 1 + 1) * ptrBitsOf P

/-- Bit offset of the per-root-bucket overflow count array during global rehash. -/
@[expose] def workRootOverflowCntOffOf (P : TreeSchedule) : ℕ :=
  workBridgeSeedOffOf P + bridgeSeedBitsOf P

/-- Bit offset of the root overflow-slot scratch buffer during global rehash. -/
@[expose] def workRootOverflowSlotsOffOf (P : TreeSchedule) : ℕ :=
  workRootOverflowCntOffOf P + P.numNodes 1 * ptrBitsOf P

/-- Bit offset of the global-rehash root-key scratch array following overflow slots. -/
@[expose] def workRKeysOffOf (P : TreeSchedule) : ℕ :=
  workRootOverflowSlotsOffOf P +
    P.numNodes 1 * (2 * P.delta 1) * (P.idBits 1 + Nat.clog 2 (P.quotUniv 1))

/-- Starting bit offset of the level-1 root storage forest (end of the pre-forest metadata,
shared-table, and workspace prefix). -/
@[expose] def forestBitOffOf (P : TreeSchedule) : ℕ :=
  workRKeysOffOf P + P.numNodes 1 * (2 * descFieldBits P + 1)

/-- Cumulative inner-table quotient bits across levels `2 ≤ j < ℓ`. -/
@[expose] def cumPayloadQuotBitsOf (P : TreeSchedule) (ℓ : ℕ) : ℕ :=
  ∑ j ∈ Finset.range ℓ,
    if 2 ≤ j ∧ j < P.depth then P.numNodes j * P.tableCap j * Nat.clog 2 (P.quotUniv j) else 0

/-- Cumulative inner-table payload slot count across levels `2 ≤ j < ℓ`. -/
@[expose] def cumPayloadSlotsOf (P : TreeSchedule) (ℓ : ℕ) : ℕ :=
  ∑ j ∈ Finset.range ℓ,
    if 2 ≤ j ∧ j < P.depth then P.numNodes j * P.tableCap j else 0

/-- Canonical `LayoutOffsets` passed to `mkCanonicalLevelDesc`. -/
@[expose] def canonicalLayoutOffsets (P : TreeSchedule) : LayoutOffsets where
  seedBaseOff := seedBaseOffOf P
  waitBaseOff := waitBaseOffOf P
  metaBaseOff := metaBaseOffOf P
  cumPayloadQuotBits := cumPayloadQuotBitsOf P
  cumPayloadSlots := cumPayloadSlotsOf P
  leafSubBits := leafSubBitsOf P

/-- Sum of `levelSeedSliceBits P j` over `0 ≤ j ≤ depth` equals `P.allHashSeedsBits`. -/
theorem sum_levelSeedSliceBits_eq (P : TreeSchedule) :
    (∑ j ∈ Finset.range (P.depth + 1), levelSeedSliceBits P j) = P.allHashSeedsBits := by
  have hr : Finset.range (P.depth + 1) = insert 0 (Finset.Icc 1 P.depth) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 P.depth := by
    simp only [Finset.mem_Icc]
    omega
  rw [hr, Finset.sum_insert h0]
  dsimp only [levelSeedSliceBits, TreeSchedule.allHashSeedsBits]
  rw [ite_eq_left rfl]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨h1, hjd⟩ := Finset.mem_Icc.mp hj
  rw [ite_eq_right (by omega), ite_eq_left hjd]

/-- When `3 ≤ P.depth`, `sub3RegionBitsOf P` decomposes into level `3..depth` node hash seeds,
level `3..(depth - 1)` inner metadata, and `N_depth * leafSubBitsOf P`. -/
theorem sub3_region_decomp (P : TreeSchedule) (h3 : 3 ≤ P.depth) :
    P.numNodes 3 * sub3TotalBits P (leafSubBitsOf P) =
      (∑ j ∈ Finset.Icc 3 P.depth, P.numNodes j * P.nodeHashSeedBits j) +
      (∑ j ∈ Finset.Ico 3 P.depth, P.numNodes j * nodeInnerMetaBits P j) +
      P.numNodes P.depth * leafSubBitsOf P := by
  dsimp only [sub3TotalBits]
  rw [Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.Icc 3 P.depth,
      P.numNodes 3 * ((P.numNodes j / P.numNodes 3) * sub3NodeBits P (leafSubBitsOf P) j) =
        P.numNodes j * P.nodeHashSeedBits j +
          if j < P.depth then P.numNodes j * nodeInnerMetaBits P j
          else P.numNodes P.depth * leafSubBitsOf P := by
    intro j hj
    obtain ⟨hj3, hjd⟩ := Finset.mem_Icc.mp hj
    have hcbb : P.cumBranchBits 3 ≤ P.cumBranchBits j := cumBranchBits_mono P hj3
    have hdiv : P.numNodes 3 * (P.numNodes j / P.numNodes 3) = P.numNodes j := by
      dsimp only [TreeSchedule.numNodes]
      rw [Nat.mul_comm]
      exact Nat.div_mul_cancel (Nat.pow_dvd_pow 2 hcbb)
    rw [← Nat.mul_assoc, hdiv]
    dsimp only [sub3NodeBits, nodeInnerMetaBits]
    by_cases hjlt : j < P.depth
    · rw [ite_eq_left hjlt, ite_eq_left hjlt, Nat.mul_add]
    · have hjeq : j = P.depth := by omega
      subst hjeq
      rw [ite_eq_right hjlt, ite_eq_right hjlt, Nat.mul_add]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hsplit : Finset.Icc 3 P.depth = insert P.depth (Finset.Ico 3 P.depth) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hico : ∑ x ∈ Finset.Ico 3 P.depth,
      (if x < P.depth then P.numNodes x * nodeInnerMetaBits P x
       else P.numNodes P.depth * leafSubBitsOf P) =
      ∑ x ∈ Finset.Ico 3 P.depth, P.numNodes x * nodeInnerMetaBits P x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    exact ite_eq_left (Finset.mem_Ico.mp hx).2
  have hsub : (∑ x ∈ Finset.Icc 3 P.depth,
      if x < P.depth then P.numNodes x * nodeInnerMetaBits P x
      else P.numNodes P.depth * leafSubBitsOf P) =
      P.numNodes P.depth * leafSubBitsOf P +
        ∑ x ∈ Finset.Ico 3 P.depth, P.numNodes x * nodeInnerMetaBits P x := by
    rw [hsplit, Finset.sum_insert Finset.right_notMem_Ico, ite_eq_right (lt_irrefl _), hico]
  rw [hsub]
  ring

private theorem clog_add_clog_le_clog_mul_add_one {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Nat.clog 2 a + Nat.clog 2 b ≤ Nat.clog 2 (a * b) + 1 := by
  by_cases ha1 : a ≤ 1
  · obtain rfl : a = 1 := by omega
    simp only [Nat.clog_one_right, zero_add, one_mul, Nat.le_add_right]
  · by_cases hb1 : b ≤ 1
    · obtain rfl : b = 1 := by omega
      simp only [Nat.clog_one_right, add_zero, mul_one, Nat.le_add_right]
    · push Not at ha1 hb1
      have hca : 1 ≤ Nat.clog 2 a :=
        (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by simpa only [pow_zero] using ha1)
      have hcb : 1 ≤ Nat.clog 2 b :=
        (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by simpa only [pow_zero] using hb1)
      have hpa : 2 ^ (Nat.clog 2 a - 1) < a :=
        (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp (by omega)
      have hpb : 2 ^ (Nat.clog 2 b - 1) < b :=
        (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp (by omega)
      have hprod : 2 ^ (Nat.clog 2 a + Nat.clog 2 b - 2) < a * b := by
        have heq : Nat.clog 2 a + Nat.clog 2 b - 2 = (Nat.clog 2 a - 1) + (Nat.clog 2 b - 1) := by
          omega
        rw [heq, Nat.pow_add]
        exact Nat.mul_lt_mul'' hpa hpb
      have hlt : Nat.clog 2 a + Nat.clog 2 b - 2 < Nat.clog 2 (a * b) :=
        (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr hprod
      omega

/-- Split-leaf encoding (`leafSubBitsOf + leafSpillHdrBitsOf + n_leaf * mSp`) fits within
`P.allLeavesBits + 3 * P.numNodes P.depth`. -/
theorem split_leaves_bits_le (P : TreeSchedule) :
    let mSp := Spillover.memBits (leafX P) (leafN P)
    P.numNodes P.depth * (leafSubBitsOf P + leafSpillHdrBitsOf P + leafN P * mSp) ≤
      P.allLeavesBits + 3 * P.numNodes P.depth := by
  intro mSp
  have hcu_pos : 1 ≤ leafChooseUn P :=
    Nat.choose_pos (P.nLow_le (Nat.one_le_of_lt P.two_le_depth) le_rfl).2
  have h1 : leafSubBitsOf P ≤ Nat.clog 2 (leafChooseUn P) + 1 := Nat.clog_succ_le 2 _
  have hsp : leafSpillHdrBitsOf P ≤ Nat.clog 2 ((leafSpillRadix P) ^ (leafN P)) + 1 := by
    dsimp only [leafSpillHdrBitsOf]
    omega
  have hK_pos : 1 ≤ leafSpillRadix P :=
    Spillover.spillUniv_pos (Nat.mul_pos (P.quotUniv_pos P.depth) P.val_pos) _
  have h2 : Nat.clog 2 (leafChooseUn P) + Nat.clog 2 ((leafSpillRadix P) ^ (leafN P)) ≤
      Minimap.headerBits (leafU P) (leafN P) (leafX P) (leafN P) + 1 := by
    dsimp only [Minimap.headerBits, Minimap.headerUniv, leafChooseUn, leafSpillRadix]
    exact clog_add_clog_le_clog_mul_add_one hcu_pos (Nat.one_le_pow _ _ hK_pos)
  have hper : leafSubBitsOf P + leafSpillHdrBitsOf P + leafN P * mSp ≤
      Minimap.bitWidth (leafU P) (leafN P) (leafX P) + 3 := by
    dsimp only [Minimap.bitWidth, leafU, leafN, leafX, mSp] at h1 hsp h2 ⊢
    omega
  calc P.numNodes P.depth * (leafSubBitsOf P + leafSpillHdrBitsOf P + leafN P * mSp)
      ≤ P.numNodes P.depth * (Minimap.bitWidth (leafU P) (leafN P) (leafX P) + 3) :=
        Nat.mul_le_mul_left _ hper
    _ = P.allLeavesBits + 3 * P.numNodes P.depth := by
        dsimp only [TreeSchedule.allLeavesBits, leafU, leafN, leafX]
        ring

/-! ## Section 3: Subtree, Minimap-Prefix, and Universe Slack Bounds -/

/-- Shared leaf-scale bounds across `ValidRegime` (`L = Nat.log 2 n`, `t = Nat.log 2 L`,
`s = t / 10`): `30 ≤ s`, `r ≤ 2 ^ (s + 1)`, `P.nFloor P.depth ≤ 2 ^ (9 * s + 10)`,
`P.idBits P.depth ≤ 36 * s + 44`, and `leafN P ≤ 2 ^ (9 * s + 10)`. -/
theorem canonical_leaf_scale_bounds {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    let r := redundancyRatio n R
    let s := Nat.log 2 (Nat.log 2 n) / 10
    30 ≤ s ∧ r ≤ 2 ^ (s + 1) ∧ P.nFloor P.depth ≤ 2 ^ (9 * s + 10) ∧
      P.idBits P.depth ≤ 36 * s + 44 ∧ leafN P ≤ 2 ^ (9 * s + 10) := by
  let P := canonicalSchedule h
  let r := redundancyRatio n R
  set L := Nat.log 2 n
  set t := Nat.log 2 L
  set s := t / 10
  have ht_ge : 300 ≤ t := h.three_hundred_le_log_log
  have hs_ge : 30 ≤ s := by omega
  have hL4 : 4 ≤ L := h.four_le_log
  have hL_lt : L < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two L
  have hr10 := h.redundancyRatio_bounds.2.2
  have hr_2s : r ≤ 2 ^ (s + 1) := by
    have hpow10 : r ^ 10 ≤ (2 ^ (s + 1)) ^ 10 := by
      calc r ^ 10 ≤ L := hr10
        _ ≤ 2 ^ (t + 1) := hL_lt.le
        _ ≤ 2 ^ (10 * (s + 1)) := Nat.pow_le_pow_right Nat.two_pos (by omega)
        _ = (2 ^ (s + 1)) ^ 10 := by rw [Nat.mul_comm 10, Nat.pow_mul]
    exact (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp hpow10
  obtain ⟨hT_pos, hT_le⟩ := canonical_target_bounds h
  have hnf_k_le : P.nFloor P.depth ≤ 2 * r ^ 9 := by
    have hhi := (targetSize_le_nFloor_and_lt (hT_pos _ le_rfl) (hT_le _ le_rfl)).2
    have hTk : targetSize n U r (treeDepth U r) (treeDepth U r) = r ^ 9 := by
      rw [targetSize_eq_levelScale_pow (Nat.one_le_of_lt (two_le_treeDepth U r))]
      simp only [levelScale, lt_self_iff_false, ↓reduceIte]
    rw [hTk] at hhi
    rw [canonicalSchedule_nFloor_eq h _,
      show P.depth = treeDepth U r from canonicalSchedule_depth h]
    exact hhi.le
  have hnf_s : P.nFloor P.depth ≤ 2 ^ (9 * s + 10) := by nat_log
  have hid_k_le : P.idBits P.depth ≤ 36 * s + 44 := by
    have hcl : Nat.clog 2 (2 * max (P.nFloor P.depth) 1) ≤ 9 * s + 11 := by
      rw [max_eq_left (P.nFloor_pos P.depth le_rfl)]
      nat_log
    rw [canonicalSchedule_idBits_eq h P.depth]
    dsimp only [idBits]
    rw [← canonicalSchedule_nFloor_eq h P.depth]
    change 4 * Nat.clog 2 (2 * max (P.nFloor P.depth) 1) ≤ 36 * s + 44
    omega
  have hn_leaf_le : leafN P ≤ 2 ^ (9 * s + 10) :=
    (P.nLow_le (Nat.one_le_of_lt P.two_le_depth) le_rfl).1.trans hnf_s
  exact ⟨hs_ge, hr_2s, hnf_s, hid_k_le, hn_leaf_le⟩

private theorem canonical_sub3NodeBits_le {U V n R p_min q_min p_max q_max j : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hj3 : 3 ≤ j) (hjk : j ≤ (canonicalSchedule h).depth) :
    sub3NodeBits (canonicalSchedule h) (leafSubBitsOf (canonicalSchedule h)) j ≤
      (Nat.log 2 (Nat.log 2 n)) ^ 15 := by
  let P := canonicalSchedule h
  set t := Nat.log 2 (Nat.log 2 n)
  have ht_ge : 300 ≤ t := h.three_hundred_le_log_log
  obtain ⟨hpred_j, hnf_j, hid_j, _⟩ := (canonical_sub3_level_bounds h (hj3.trans hjk)).2 j hj3 hjk
  change P.idBits (j - 1) ≤ 444 * t at hpred_j
  change P.nFloor j ≤ t ^ 11 at hnf_j
  change P.idBits j ≤ 444 * t at hid_j
  change j ≤ P.depth at hjk
  have ht_pos : 0 < t := by omega
  have hr_part : (if j < P.depth then P.routerSeedBits j else 0) ≤ t ^ 11 := by
    split_ifs with hlt
    · exact (Nat.le_self_pow two_ne_zero _).trans ((routerSeedBits_sq_le_nFloor h hlt).trans hnf_j)
    · exact Nat.zero_le _
  have hseed : P.nodeHashSeedBits j ≤ 7111 * t ^ 11 := by
    dsimp only [TreeSchedule.nodeHashSeedBits]
    rw [ite_eq_right (by omega)]
    have h_ic := P.idCompressorSeedBits_le_of_two_le (by omega : 2 ≤ j) hjk
    have ht11 : t ≤ t ^ 11 := Nat.le_self_pow (by decide) t
    omega
  have h8000 : 8000 ≤ t ^ 2 :=
    (by norm_num : 8000 ≤ 300 ^ 2).trans (Nat.pow_le_pow_left ht_ge 2)
  have ht11_12 : t ^ 11 ≤ t ^ 12 := Nat.pow_le_pow_right ht_pos (by decide)
  have ht14 : t ^ 2 * t ^ 12 ≤ t ^ 15 :=
    (Nat.pow_add t 2 12).symm ▸ Nat.pow_le_pow_right ht_pos (by decide)
  dsimp only [sub3NodeBits]
  split_ifs with hlt
  · have htc : P.tableCap j ≤ t ^ 11 :=
      (P.tableCap_le_nLow (by omega : 2 ≤ j) hjk).trans
        ((P.nLow_le (by omega : 1 ≤ j) hjk).1.trans hnf_j)
    have hmeta : P.tableCap j * (P.idBits j + 4) ≤ 448 * t ^ 12 :=
      (Nat.mul_le_mul htc (by omega : P.idBits j + 4 ≤ 448 * t)).trans_eq (by ring)
    exact ((by nlinarith : P.nodeHashSeedBits j + P.tableCap j * (P.idBits j + 4) ≤
      8000 * t ^ 12).trans (Nat.mul_le_mul_right _ h8000)).trans ht14
  · obtain rfl : j = P.depth := Nat.le_antisymm hjk (Nat.not_lt.mp hlt)
    have hnl : leafN P ≤ t ^ 11 :=
      (P.nLow_le (Nat.one_le_of_lt P.two_le_depth) le_rfl).1.trans hnf_j
    have hlsb : leafSubBitsOf P ≤ 445 * t ^ 12 := by
      have hcl : Nat.clog 2 (leafChooseUn P) ≤ 444 * t ^ 12 :=
        Nat.clog_le_of_le_pow <| by
          calc leafChooseUn P ≤ (leafU P) ^ (leafN P) := (leafU P).choose_le_pow (leafN P)
            _ = 2 ^ (P.idBits P.depth * leafN P) := (Nat.pow_mul 2 _ _).symm
            _ ≤ 2 ^ (444 * t ^ 12) := Nat.pow_le_pow_right Nat.two_pos
                ((Nat.mul_le_mul hid_j hnl).trans_eq (by ring))
      have h1 : 1 ≤ t ^ 12 := Nat.one_le_pow 12 t ht_pos
      exact (Nat.clog_succ_le 2 _).trans ((Nat.add_le_add_right hcl 1).trans (by omega))
    exact ((by nlinarith : P.nodeHashSeedBits P.depth + leafSubBitsOf P ≤ 8000 * t ^ 12).trans
      (Nat.mul_le_mul_right _ h8000)).trans ht14

/-- Level-3 subtree metadata + `idBits 3` fits inside `Nat.log 2 n / 4`. -/
theorem canonical_sub3TotalBits_add_idBits3_le {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h3 : 3 ≤ (canonicalSchedule h).depth) :
    sub3TotalBits (canonicalSchedule h) (leafSubBitsOf (canonicalSchedule h)) +
      (canonicalSchedule h).idBits 3 ≤ Nat.log 2 n / 4 := by
  let P := canonicalSchedule h
  set L := Nat.log 2 n
  set t := Nat.log 2 L
  have ht_ge : 300 ≤ t := h.three_hundred_le_log_log
  have hL4 : 4 ≤ L := h.four_le_log
  have ht_pow : 2 ^ t ≤ L := Nat.pow_log_le_self 2 (by omega)
  have h1024 : 1024 * t ^ 31 ≤ L := by
    have hd : t / 32 - 9 < 2 ^ (t / 32 - 9) := Nat.lt_two_pow_self
    have ht_2m : t ≤ 2 ^ 9 * 2 ^ (t / 32 - 9) := by omega
    nat_log
  obtain ⟨hk_3t, hb⟩ := canonical_sub3_level_bounds h h3
  change P.depth ≤ 3 * t at hk_3t
  have hterm : ∀ j ∈ Finset.Icc 3 P.depth,
      (P.numNodes j / P.numNodes 3) * sub3NodeBits P (leafSubBitsOf P) j ≤ t ^ 26 := by
    intro j hj
    obtain ⟨hj3, hjk⟩ := Finset.mem_Icc.mp hj
    exact (Nat.mul_le_mul (hb j hj3 hjk).2.2.2 (canonical_sub3NodeBits_le h hj3 hjk)).trans_eq
      (Nat.pow_add t 11 15).symm
  have hcard : (Finset.Icc 3 P.depth).card ≤ 3 * t := by
    rw [Nat.card_Icc]
    omega
  have hsum : sub3TotalBits P (leafSubBitsOf P) ≤ 3 * t ^ 27 := by
    dsimp only [sub3TotalBits]
    calc ∑ j ∈ Finset.Icc 3 P.depth,
          (P.numNodes j / P.numNodes 3) * sub3NodeBits P (leafSubBitsOf P) j
        ≤ ∑ _j ∈ Finset.Icc 3 P.depth, t ^ 26 := Finset.sum_le_sum hterm
      _ = (Finset.Icc 3 P.depth).card * t ^ 26 := by simp only [Finset.sum_const, smul_eq_mul]
      _ ≤ (3 * t) * t ^ 26 := Nat.mul_le_mul_right _ hcard
      _ = 3 * t ^ 27 := by rw [Nat.mul_assoc, ← pow_succ']
  have hid3 := (hb 3 le_rfl h3).2.2.1
  have hsum_id : sub3TotalBits P (leafSubBitsOf P) + P.idBits 3 ≤ t ^ 31 := by
    have h447 : 447 ≤ t ^ 4 :=
      (by norm_num : 447 ≤ 300 ^ 4).trans (Nat.pow_le_pow_left ht_ge 4)
    have ht27 : t ≤ t ^ 27 := Nat.le_self_pow (by decide) t
    calc sub3TotalBits P (leafSubBitsOf P) + P.idBits 3
        ≤ 3 * t ^ 27 + 444 * t ^ 27 := Nat.add_le_add hsum (by nlinarith)
      _ = 447 * t ^ 27 := by ring
      _ ≤ t ^ 4 * t ^ 27 := Nat.mul_le_mul_right _ h447
      _ = t ^ 31 := (Nat.pow_add t 4 27).symm
  have hdiv : t ^ 31 * 4 ≤ L := by omega
  exact hsum_id.trans ((Nat.le_div_iff_mul_le (by decide)).mpr hdiv)

/-- Twice `routerRightUniv 0` fits strictly inside `U` unconditionally across `ValidRegime`. -/
theorem two_mul_routerRightUniv_zero_lt_univ {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    2 * (canonicalSchedule h).routerRightUniv 0 < U := by
  let P := canonicalSchedule h
  let r := redundancyRatio n R
  let k := treeDepth U r
  set L := Nat.log 2 n
  have hn2 := h.two_le_n
  have h2nU := h.two_mul_n_le_univ
  obtain ⟨hT_pos, hT_le⟩ := canonical_target_bounds h
  have hk2 : 2 ≤ treeDepth U (redundancyRatio n R) := two_le_treeDepth U (redundancyRatio n R)
  have hB8 : 8 ≤ P.branchFactor 0 := by
    have hS17 := canonical_cumBranchBits_add_seventeen_le h
      (by omega : 0 < treeDepth U (redundancyRatio n R))
    dsimp only [P]
    rw [canonicalSchedule_branchFactor_eq h 0]
    dsimp only [r, k, branchFactor, branchBits, cumBranchBits] at hS17 ⊢
    exact (by decide : 8 = 2 ^ 3) ▸ Nat.pow_le_pow_right Nat.two_pos (by omega)
  have hid1_pow : 2 ^ P.idBits 1 ≤ 4096 * (Nat.log 2 U) ^ 36 := by
    obtain ⟨hlo1, hhi1⟩ := targetSize_le_nFloor_and_lt (hT_pos 1 (by omega)) (hT_le 1 (by omega))
    rw [targetSize_eq_levelScale_pow le_rfl] at hhi1
    dsimp only [levelScale] at hhi1
    rw [ite_eq_left (by omega)] at hhi1
    change nFloor n U r k 1 < 2 * (Nat.log 2 U) ^ 9 at hhi1
    have hy1 : 1 ≤ nFloor n U r k 1 := (hT_pos 1 (by omega)).trans hlo1
    rw [canonicalSchedule_idBits_eq h 1, idBits, max_eq_left hy1, Nat.mul_comm 4, Nat.pow_mul]
    have hcl : 2 ^ Nat.clog 2 (2 * nFloor n U r k 1) ≤ 8 * (Nat.log 2 U) ^ 9 :=
      (Nat.pow_clog_le_mul Nat.one_lt_two (by omega)).trans (by omega)
    exact (Nat.pow_le_pow_left hcl 4).trans_eq (by ring)
  have h4I_le_U : 4 * 2 ^ P.idBits 1 ≤ U := by
    have hA4 : 4 ≤ (max q_min 1 + p_max + 4) ^ 4 :=
      (by omega : 4 ≤ max q_min 1 + p_max + 4).trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)
    have h2560000 : 2560000 ≤ L :=
      (Nat.le_mul_of_pos_right 2560000 (by omega)).trans h.poly_le_log
    have hs1_L2 : Nat.log 2 U ≤ L ^ 2 := h.log_univ_le_sq_log
    calc 4 * 2 ^ P.idBits 1 ≤ 4 * (4096 * (Nat.log 2 U) ^ 36) := Nat.mul_le_mul_left 4 hid1_pow
      _ = 16384 * (Nat.log 2 U) ^ 36 := by ring
      _ ≤ L * (L ^ 2) ^ 36 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hs1_L2 36)
      _ = L ^ 73 := (congrArg (L * ·) (Nat.pow_mul L 2 36).symm).trans (pow_succ' L 72).symm
      _ ≤ 2 ^ L := Nat.pow_le_two_pow (by decide) (by omega)
      _ ≤ n := Nat.pow_log_le_self 2 (by omega)
      _ ≤ U := by omega
  have hBR_le :
      P.branchFactor 0 * P.routerRightUniv 0 ≤ U + n + P.branchFactor 0 * 2 ^ P.idBits 1 := by
    dsimp only [P, TreeSchedule.routerRightUniv, TreeSchedule.paddedUniv]
    rw [ite_eq_left rfl, canonicalSchedule_branchFactor_eq,
      canonicalSchedule_idBits_eq, canonicalSchedule_quotOne]
    dsimp only [TreeSchedule.paddedUniv, quotUnivOne]
    set st := branchFactor n U (redundancyRatio n R) (treeDepth U (redundancyRatio n R)) 0 *
      2 ^ idBits n U (redundancyRatio n R) (treeDepth U (redundancyRatio n R)) 1
    have hdiv := Nat.mul_div_le (U + n + st - 1) st
    rw [← Nat.mul_assoc]
    change st * ((U + n + st - 1) / st) ≤ _
    omega
  have hU_pos : 0 < U := by omega
  generalize P.branchFactor 0 = B at hB8 hBR_le
  generalize P.routerRightUniv 0 = R0 at hBR_le ⊢
  generalize 2 ^ P.idBits 1 = I at h4I_le_U hBR_le
  have hBI : B * (4 * I) ≤ B * U := Nat.mul_le_mul_left B h4I_le_U
  nlinarith

/-- At every level `1 ≤ ℓ ≤ depth`, `2 * quotUniv ℓ < U` unconditionally across `ValidRegime`. -/
theorem two_mul_quotUniv_lt_univ {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth) :
    2 * (canonicalSchedule h).quotUniv ℓ < U := by
  let P := canonicalSchedule h
  have hq_le : P.quotUniv ℓ ≤ P.routerRightUniv 0 := by
    have hcons := P.numNodes_mul_idUniv_mul_quotUniv h1 hℓ
    have hB0_le : P.branchFactor 0 ≤ P.numNodes ℓ := by
      have hn1 : P.numNodes 1 = P.branchFactor 0 := by
        rw [P.numNodes_succ 0, P.numNodes_zero, one_mul]
      rw [← hn1]
      exact Nat.pow_le_pow_right Nat.two_pos (cumBranchBits_mono P h1)
    have hmul_le : P.branchFactor 0 * P.quotUniv ℓ ≤ P.branchFactor 0 * P.routerRightUniv 0 := by
      calc P.branchFactor 0 * P.quotUniv ℓ
          ≤ (P.numNodes ℓ * 2 ^ P.idBits ℓ) * P.quotUniv ℓ :=
            Nat.mul_le_mul_right _ (hB0_le.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))
        _ = P.paddedUniv := hcons
        _ = P.branchFactor 0 * P.routerRightUniv 0 := by
            dsimp only [TreeSchedule.routerRightUniv, TreeSchedule.paddedUniv]
            rw [ite_eq_left rfl, Nat.mul_assoc]
    exact Nat.le_of_mul_le_mul_left hmul_le (P.branchFactor_pos 0)
  exact (Nat.mul_le_mul_left 2 hq_le).trans_lt (two_mul_routerRightUniv_zero_lt_univ h)

/-! ## Section 4: Non-Vacuity Witness -/

private example :
    ∃ (U V n R : ℕ) (h : ValidRegime U V n R 1 1 1 1),
      16 * (1 + 2) * n * (Nat.log 2 n) ^ 10 ≤ U ∧
      2 * (canonicalSchedule h).routerRightUniv 0 < U ∧
      idCompressorCostBound (canonicalSchedule h) 1 n ≤ maxLevelStepCost 1 1 := by
  let L := thresholdLogN 1 1
  let n := 2 ^ L
  let U := 2 ^ (2 * L)
  have hL4 : 4 ≤ L := ValidRegime.four_le_thresholdLogN 1 1
  have hn_pos : 0 < n := Nat.two_pow_pos L
  have hlog : Nat.log 2 n = L := Nat.log_pow Nat.one_lt_two L
  have hU_eq : n ^ (1 + 1) = U ^ 1 := by
    dsimp only [n, U]
    rw [pow_one, ← Nat.pow_mul, Nat.mul_comm L 2]
  have hR_low : n ^ 10 ≤ n ^ 10 * Nat.log 2 n := by
    rw [hlog]
    exact Nat.le_mul_of_pos_right _ (by omega)
  let h : ValidRegime U 1 n n 1 1 1 1 :=
    { p_min_pos := le_rfl
      q_min_pos := le_rfl
      q_max_pos := le_rfl
      val_pos := le_rfl
      n_ge_threshold := le_rfl
      univ_lower := hU_eq.le
      univ_upper := hU_eq.symm.le
      redundancy_pos := hn_pos
      redundancy_le := le_rfl
      redundancy_lower := hR_low }
  have hdepth : 1 ≤ (canonicalSchedule h).depth :=
    le_trans (by decide : 1 ≤ 2) (canonicalSchedule h).two_le_depth
  exact ⟨U, 1, n, n, h, validRegime_poly_mul_n_le_univ h,
    two_mul_routerRightUniv_zero_lt_univ h,
    (idCompressorCostBound_le h hdepth).trans (Nat.le_add_left _ _)⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
end
