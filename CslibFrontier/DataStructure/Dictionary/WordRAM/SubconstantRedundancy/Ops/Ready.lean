/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Bounds
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Foundations.Data.Nat.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Readiness Certificates for `TreeSchedule` and `TreeLayout`

Bridges the `TreeSchedule`/`ValidRegime` parameter bounds and unified bitstream layout
(`CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout`) to the
canonical preconditions and readiness certificates needed by downstream Word-RAM dictionary
operations toward `#5349` ([LiLiangYuZhou2024, Sections 5.3 and 5.6]):

1. **Schedule monotonicity & universe gaps**: `idBits_anti_of_le` and
   `two_mul_two_pow_idBits_lt_univ` (`2 * 2 ^ idBits ℓ < U` across `1 ≤ ℓ ≤ depth`).
2. **Canonical environment & table readiness**: `canonical_seedEvalReady` (`SeedEvalReady`),
   `canonical_rootForestEnvValid` (`RootForestEnvValid`), `canonical_levelDescFieldsLt`
   (`LevelDesc.FieldsLt` for every level descriptor `0 ≤ ℓ ≤ depth`), and `canonical_dfsProbePre`
   (`DfsProbePre` when `3 ≤ depth`).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.idBits_anti_of_le`,
  `two_mul_two_pow_idBits_lt_univ`: schedule monotonicity and per-level ID universe bounds.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.canonical_seedEvalReady`,
  `canonical_rootForestEnvValid`, `canonical_levelDescFieldsLt`, `canonical_dfsProbePre`:
  canonical readiness certificates under `U ≤ 2 ^ w`, `V ≤ 2 ^ w`, and frontier/invariant
  hypotheses.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops

open Cslib.WordRAM
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsProbe
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
open Cslib.Probability
open Finset

/-! ## Section 1: Schedule Monotonicity and Canonical Bound Helpers -/

/-- `idBits` is non-increasing along root-to-leaf edges `1 ≤ ℓ ≤ m ≤ depth`. -/
theorem idBits_anti_of_le (P : TreeSchedule) {ℓ m : ℕ}
    (h1 : 1 ≤ ℓ) (hℓm : ℓ ≤ m) (hm : m ≤ P.depth) :
    P.idBits m ≤ P.idBits ℓ := by
  have := telescoping_coord_bits P h1 hℓm hm
  omega

private theorem canonical_poly_and_log_bounds {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    2560000 * (max q_min 1 + p_max + 4) ^ 4 ≤ Nat.log 2 n ∧
    16 * ((p_max + 2) * Nat.log 2 n) < U ∧
    1 ≤ Nat.log 2 n / 3 := by
  set L := Nat.log 2 n
  have hn2 := h.two_le_n
  have hpoly : 2560000 * (max q_min 1 + p_max + 4) ^ 4 ≤ L :=
    (poly_le_thresholdLogN q_min p_max).trans h.thresholdLogN_le_log
  have hbase : max q_min 1 + p_max + 4 ≤ (max q_min 1 + p_max + 4) ^ 4 :=
    Nat.le_self_pow (by decide) _
  have h2nL : 2 ≤ n * L ^ 9 := Nat.mul_le_mul hn2 (Nat.pow_pos (by omega))
  have hp_pos : 0 < 16 * ((p_max + 2) * L) :=
    Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  have hlt_U : 16 * ((p_max + 2) * L) < U :=
    calc 16 * ((p_max + 2) * L) = 16 * ((p_max + 2) * L) * 1 := by ring
      _ < 16 * ((p_max + 2) * L) * (n * L ^ 9) := Nat.mul_lt_mul_of_pos_left h2nL hp_pos
      _ = 16 * (p_max + 2) * n * L ^ 10 := by
          rw [pow_succ' L 9]
          ring
      _ ≤ U := validRegime_poly_mul_n_le_univ h
  exact ⟨hpoly, hlt_U, by omega⟩

private theorem canonical_log_and_clmul_lt_w {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) :
    Nat.log 2 n < w ∧
    2 * clmulChunkBits (canonicalSchedule h).cap < w ∧
    13 ≤ w := by
  obtain ⟨hpoly, hL_lt_U, _⟩ := canonical_poly_and_log_bounds h
  have hbase : max q_min 1 + p_max + 4 ≤ (max q_min 1 + p_max + 4) ^ 4 :=
    Nat.le_self_pow (by decide) _
  have hn2 := h.two_le_n
  have h2nU := h.two_mul_n_le_univ
  have hn_lt : n < 2 ^ w := by omega
  have hL_lt : Nat.log 2 n < w := (Nat.log_lt_iff_lt_pow Nat.one_lt_two (by omega)).mpr hn_lt
  have hcb := clmulChunkBits_le n
  rw [max_eq_left hn2, max_eq_right (by omega : 1 ≤ Nat.log 2 n / 3)] at hcb
  rw [canonicalSchedule_cap h]
  exact ⟨hL_lt, by omega, by omega⟩

private theorem canonical_numNodes_le_n {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hℓ : ℓ ≤ (canonicalSchedule h).depth) :
    (canonicalSchedule h).numNodes ℓ ≤ n := by
  obtain ⟨hT_pos, hT_le⟩ := canonical_target_bounds h
  have hℓk : ℓ ≤ treeDepth U (redundancyRatio n R) := (canonicalSchedule_depth h) ▸ hℓ
  obtain ⟨hNT, _⟩ := numNodes_mul_targetSize_bounds (hT_pos ℓ hℓk) (hT_le ℓ hℓk)
  rw [canonicalSchedule_numNodes_eq h hℓ]
  exact (Nat.le_mul_of_pos_right _ (hT_pos ℓ hℓk)).trans hNT

private theorem canonical_branchBits_le_mul_log {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hℓ : ℓ < (canonicalSchedule h).depth) :
    (canonicalSchedule h).branchBits ℓ ≤ 2 * (p_max + 2) * Nat.log 2 n := by
  let P := canonicalSchedule h
  have hcbb : P.branchBits ℓ ≤ P.cumBranchBits P.depth := by
    have h1 : P.cumBranchBits ℓ + P.branchBits ℓ = P.cumBranchBits (ℓ + 1) := rfl
    have h2 : P.cumBranchBits (ℓ + 1) ≤ P.cumBranchBits P.depth := cumBranchBits_mono P hℓ
    omega
  have h2pow : 2 ^ P.cumBranchBits P.depth ≤ P.paddedUniv := by
    have h1d : 1 ≤ P.depth := by
      have := P.two_le_depth
      omega
    have heq := P.numNodes_mul_idUniv_mul_quotUniv h1d le_rfl
    dsimp only [TreeSchedule.numNodes] at heq
    rw [Nat.mul_assoc] at heq
    exact heq ▸ Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) (P.quotUniv_pos _))
  exact hcbb.trans ((Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
    (h2pow.trans (paddedUniv_le_two_pow_mul_log h)))

private theorem idCompRightUniv_le_paddedUniv (P : TreeSchedule) {ℓ : ℕ}
    (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth) :
    P.idCompRightUniv ℓ ≤ P.paddedUniv := by
  dsimp only [TreeSchedule.idCompRightUniv]
  by_cases hle1 : ℓ ≤ 1
  · obtain rfl : ℓ = 1 := by omega
    rw [ite_eq_left le_rfl]
    have heq := P.numNodes_mul_idUniv_mul_quotUniv le_rfl hℓ
    dsimp only [TreeSchedule.quotUniv] at heq
    have hpos : 1 ≤ P.numNodes 1 * 2 ^ P.idBits 1 :=
      Nat.mul_pos (P.numNodes_pos 1) (Nat.two_pow_pos _)
    exact heq ▸ Nat.le_mul_of_pos_left _ hpos
  · rw [ite_eq_right hle1]
    have h2pow : 2 ^ P.remBits (ℓ - 1) ≤ P.quotUniv ℓ := by
      have hq := P.quotUniv_succ_of_pos (by omega : 1 ≤ ℓ - 1)
      rw [show ℓ - 1 + 1 = ℓ by omega] at hq
      rw [hq]
      exact Nat.le_mul_of_pos_left _ (P.quotUniv_pos _)
    have heq := P.numNodes_mul_idUniv_mul_quotUniv h1 hℓ
    have hpos : 1 ≤ P.numNodes ℓ * 2 ^ P.idBits ℓ :=
      Nat.mul_pos (P.numNodes_pos ℓ) (Nat.two_pow_pos _)
    exact h2pow.trans (heq ▸ Nat.le_mul_of_pos_left _ hpos)

private theorem effHalfLimbs_canonical_le {U V n R p_min q_min p_max q_max T s : ℕ}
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
    obtain ⟨hpoly, hL_lt_U, _⟩ := canonical_poly_and_log_bounds h
    have hL_cl : L ≤ 12 * clmulChunkBits n := by
      have hlt : max 1 (Nat.log 2 (max n 2) / 3) < 3 ^ (clmulChunkExp n + 1) :=
        Nat.lt_pow_succ_log_self (by decide) _
      rw [max_eq_left h.two_le_n, max_eq_right (by omega : 1 ≤ L / 3), pow_succ'] at hlt
      change L / 3 < 3 * clmulChunkBits n at hlt
      omega
    have hpL : 1 ≤ 4 * (p_max + 2) * L := Nat.mul_pos (by omega) (by omega)
    have hcl_T : Nat.clog 2 (max T 2) ≤ 4 * (p_max + 2) * L := by
      refine Nat.clog_le_of_le_pow (max_le ?_ ?_)
      · exact hT.trans ((paddedUniv_le_two_pow_mul_log h).trans
          (Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul_right L (by omega))))
      · exact (by decide : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right Nat.two_pos hpL
    have h3t : 3 ^ t ≤ 6 * (p_max + 2) * L := by
      have hdeg := trinomialDeg_le_three_mul T s
      dsimp only [trinomialDeg] at hdeg
      change 2 * 3 ^ t ≤ 3 * max (Nat.clog 2 (max T 2)) (max s 1) at hdeg
      have hm := hdeg.trans (Nat.mul_le_mul_left 3 (max_le hcl_T (max_le hs hpL)))
      have hlin : 3 * (4 * (p_max + 2) * L) = 2 * (6 * (p_max + 2) * L) := by ring
      omega
    have hprod : effHalfLimbs n t * clmulChunkBits n ≤ (72 * (p_max + 2)) * clmulChunkBits n := by
      rw [heff]
      calc 3 ^ t ≤ 6 * (p_max + 2) * (12 * clmulChunkBits n) :=
            h3t.trans (Nat.mul_le_mul_left _ hL_cl)
        _ = (72 * (p_max + 2)) * clmulChunkBits n := by ring
    exact Nat.le_of_mul_le_mul_right hprod (clmulChunkBits_pos n)

private theorem canonical_four_mul_idUniv1_le_univ {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    4 * 2 ^ (canonicalSchedule h).idBits 1 ≤ U ∧
    8 ≤ (canonicalSchedule h).branchFactor 0 := by
  have hk2 := two_le_treeDepth U (redundancyRatio n R)
  obtain ⟨hT_pos, hT_le⟩ := canonical_target_bounds h
  have hS17 := cumBranchBits_add_seventeen_le (hT_pos 0 (Nat.zero_le _)) (hT_pos 1 (by omega))
    (hT_le 0 (Nat.zero_le _)) (two_pow_eighteen_mul_targetSize_succ_le
      h.redundancyRatio_bounds.1 h.four_mul_redundancyRatio_le_log_univ
      h.two_pow_eighteen_mul_log_univ_pow_le (by omega))
  have hB8 : 8 ≤ (canonicalSchedule h).branchFactor 0 := by
    rw [canonicalSchedule_branchFactor_eq h 0]
    dsimp only [branchFactor, branchBits, cumBranchBits] at hS17 ⊢
    exact (by decide : 8 = 2 ^ 3) ▸ Nat.pow_le_pow_right Nat.two_pos (by omega)
  obtain ⟨hlo1, hhi1⟩ := targetSize_le_nFloor_and_lt (hT_pos 1 (by omega)) (hT_le 1 (by omega))
  set s1 := Nat.log 2 U
  have hT1 : targetSize n U (redundancyRatio n R) (treeDepth U (redundancyRatio n R)) 1 =
      s1 ^ 9 := by
    rw [targetSize_eq_levelScale_pow le_rfl]
    dsimp only [levelScale]
    rw [ite_eq_left (by omega : 1 < treeDepth U (redundancyRatio n R))]
    rfl
  have hcl : 2 ^ Nat.clog 2
      (2 * max (nFloor n U (redundancyRatio n R) (treeDepth U (redundancyRatio n R)) 1) 1) ≤
      8 * s1 ^ 9 := by
    rw [max_eq_left ((hT_pos 1 (by omega)).trans hlo1)]
    calc 2 ^ Nat.clog 2
            (2 * nFloor n U (redundancyRatio n R) (treeDepth U (redundancyRatio n R)) 1) ≤
          2 * (2 * nFloor n U (redundancyRatio n R) (treeDepth U (redundancyRatio n R)) 1) :=
          Nat.pow_clog_le_mul Nat.one_lt_two (by omega)
      _ ≤ 4 * (2 * targetSize n U (redundancyRatio n R) (treeDepth U (redundancyRatio n R)) 1) :=
          by omega
      _ = 8 * s1 ^ 9 := hT1 ▸ (by ring)
  have hid1 : 2 ^ (canonicalSchedule h).idBits 1 ≤ 4096 * s1 ^ 36 := by
    rw [canonicalSchedule_idBits_eq h 1, idBits, Nat.mul_comm 4, Nat.pow_mul]
    exact (Nat.pow_le_pow_left hcl 4).trans_eq (by ring)
  set L := Nat.log 2 n
  obtain ⟨hpoly, hL_lt_U, _⟩ := canonical_poly_and_log_bounds h
  have hbase : max q_min 1 + p_max + 4 ≤ (max q_min 1 + p_max + 4) ^ 4 :=
    Nat.le_self_pow (by decide) _
  have hs1 : s1 ≤ L ^ 2 :=
    h.log_univ_bounds.2.trans ((Nat.mul_le_mul_right L (by omega)).trans (sq L).symm.le)
  have hn2 := h.two_le_n
  have h2nU := h.two_mul_n_le_univ
  have h4_le : 4 * 2 ^ (canonicalSchedule h).idBits 1 ≤ U :=
    calc 4 * 2 ^ (canonicalSchedule h).idBits 1 ≤ 4 * (4096 * s1 ^ 36) := Nat.mul_le_mul_left 4 hid1
      _ = 16384 * s1 ^ 36 := by ring
      _ ≤ L * (L ^ 2) ^ 36 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hs1 36)
      _ = L ^ 73 := by
          rw [← Nat.pow_mul]
          ring
      _ ≤ 2 ^ L := Nat.pow_le_two_pow (by decide) (by omega)
      _ ≤ n := Nat.pow_log_le_self 2 (by omega)
      _ ≤ U := by omega
  exact ⟨h4_le, hB8⟩

private theorem two_mul_routerRightUniv_zero_lt_univ {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    2 * (canonicalSchedule h).routerRightUniv 0 < U := by
  obtain ⟨h4I_le_U, hB8⟩ := canonical_four_mul_idUniv1_le_univ h
  have hn2 := h.two_le_n
  have h2nU := h.two_mul_n_le_univ
  have hBR_eq : (canonicalSchedule h).branchFactor 0 * (canonicalSchedule h).routerRightUniv 0 =
      (canonicalSchedule h).paddedUniv := by
    dsimp only [TreeSchedule.routerRightUniv, TreeSchedule.paddedUniv]
    rw [ite_eq_left rfl, Nat.mul_assoc]
  have hpad_le : (canonicalSchedule h).paddedUniv ≤
      U + n + (canonicalSchedule h).branchFactor 0 * 2 ^ (canonicalSchedule h).idBits 1 := by
    dsimp only [TreeSchedule.paddedUniv]
    rw [canonicalSchedule_branchFactor_eq, canonicalSchedule_idBits_eq, canonicalSchedule_quotOne]
    dsimp only [quotUnivOne]
    set st := branchFactor n U (redundancyRatio n R) (treeDepth U (redundancyRatio n R)) 0 *
      2 ^ idBits n U (redundancyRatio n R) (treeDepth U (redundancyRatio n R)) 1
    have hmul : ((U + n + st - 1) / st) * st ≤ U + n + st - 1 := Nat.div_mul_le_self _ st
    rw [Nat.mul_comm] at hmul
    omega
  have hBR_le := hBR_eq.trans_le hpad_le
  generalize (canonicalSchedule h).branchFactor 0 = B at hB8 hBR_le
  generalize (canonicalSchedule h).routerRightUniv 0 = R0 at hBR_le ⊢
  generalize 2 ^ (canonicalSchedule h).idBits 1 = I at h4I_le_U hBR_le
  nlinarith

/-- At every level `1 ≤ ℓ ≤ depth`, `2 * 2 ^ idBits ℓ < U` unconditionally across `ValidRegime`. -/
theorem two_mul_two_pow_idBits_lt_univ {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth) :
    2 * 2 ^ (canonicalSchedule h).idBits ℓ < U := by
  have hanti : 2 ^ (canonicalSchedule h).idBits ℓ ≤ 2 ^ (canonicalSchedule h).idBits 1 :=
    Nat.pow_le_pow_right Nat.two_pos (idBits_anti_of_le (canonicalSchedule h) le_rfl h1 hℓ)
  have hr0 := two_mul_routerRightUniv_zero_lt_univ h
  dsimp only [TreeSchedule.routerRightUniv] at hr0
  rw [ite_eq_left rfl] at hr0
  calc 2 * 2 ^ (canonicalSchedule h).idBits ℓ ≤ 2 * 2 ^ (canonicalSchedule h).idBits 1 :=
        Nat.mul_le_mul_left 2 hanti
    _ ≤ 2 * (2 ^ (canonicalSchedule h).idBits 1 * (canonicalSchedule h).quotOne) :=
        Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ (canonicalSchedule h).quotOne_pos)
    _ < U := hr0

private theorem two_mul_quotUniv_lt_univ {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth) :
    2 * (canonicalSchedule h).quotUniv ℓ < U := by
  let P := canonicalSchedule h
  have hq_le : P.quotUniv ℓ ≤ P.routerRightUniv 0 := by
    have hcons := P.numNodes_mul_idUniv_mul_quotUniv h1 hℓ
    have hB0_le : P.branchFactor 0 ≤ P.numNodes ℓ := by
      have hn1 : P.numNodes 1 = P.branchFactor 0 := by
        rw [P.numNodes_succ 0, P.numNodes_zero, one_mul]
      exact hn1 ▸ Nat.pow_le_pow_right Nat.two_pos (cumBranchBits_mono P h1)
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

private theorem canonical_nHigh_le_n {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hℓ : ℓ ≤ (canonicalSchedule h).depth) :
    (canonicalSchedule h).nHigh ℓ ≤ n := by
  by_cases h0 : ℓ = 0
  · subst h0
    dsimp only [TreeSchedule.nHigh]
    rw [ite_eq_left rfl, canonicalSchedule_cap h]
  · have h1 : 1 ≤ ℓ := by omega
    have hhd := (canonicalSchedule_concentrationReady h).two_mul_delta_le_nFloor ℓ h1 hℓ
    have hB8 := (canonical_four_mul_idUniv1_le_univ h).2
    have hN2 : 2 ≤ (canonicalSchedule h).numNodes ℓ := by
      have hn1 : (canonicalSchedule h).numNodes 1 = (canonicalSchedule h).branchFactor 0 := by
        rw [(canonicalSchedule h).numNodes_succ 0, (canonicalSchedule h).numNodes_zero, one_mul]
      have hm : (canonicalSchedule h).numNodes 1 ≤ (canonicalSchedule h).numNodes ℓ :=
        Nat.pow_le_pow_right Nat.two_pos (cumBranchBits_mono (canonicalSchedule h) h1)
      omega
    have hm : (canonicalSchedule h).numNodes ℓ * (canonicalSchedule h).nFloor ℓ ≤ n := by
      rw [canonicalSchedule_nFloor_div_eq h hℓ]
      exact Nat.mul_div_le n _
    have h2nf : 2 * (canonicalSchedule h).nFloor ℓ ≤ n :=
      (Nat.mul_le_mul_right _ hN2).trans hm
    dsimp only [TreeSchedule.nHigh]
    rw [ite_eq_right h0]
    omega

private theorem canonical_nHigh_halfInd_lt_n {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hℓ : ℓ ≤ (canonicalSchedule h).depth) :
    2 * FeistelPerm.childRouterHalfInd ((canonicalSchedule h).nHigh ℓ) < n := by
  set L := Nat.log 2 n
  obtain ⟨hpoly, hL_lt_U, _⟩ := canonical_poly_and_log_bounds h
  have hbase : max q_min 1 + p_max + 4 ≤ (max q_min 1 + p_max + 4) ^ 4 :=
    Nat.le_self_pow (by decide) _
  have h2n : 2 ≤ 2 * n := by
    have := h.two_le_n
    omega
  have hnh2 : max ((canonicalSchedule h).nHigh ℓ) 2 ≤ 2 * n :=
    max_le ((canonical_nHigh_le_n h hℓ).trans (by omega)) h2n
  have hcl : Nat.clog 2 (max ((canonicalSchedule h).nHigh ℓ) 2) ≤ L + 2 := by
    refine Nat.clog_le_of_le_pow ?_
    have hn_lt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two n
    calc max ((canonicalSchedule h).nHigh ℓ) 2 ≤ 2 * 2 ^ (L + 1) := by omega
      _ = 2 ^ (L + 2) := (pow_succ' 2 _).symm
  rw [FeistelPerm.childRouterHalfInd_eq]
  have hn_2L : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hL2 : L ^ 2 ≤ 2 ^ L := Nat.sq_le_two_pow (by omega)
  have h10L : 10 * L < L ^ 2 := by
    have : 10 * L < L * L := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    rwa [← sq] at this
  omega

private theorem sum_range_add_term_le (f : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    (∑ j ∈ Finset.range a, f j) + f a ≤ ∑ j ∈ Finset.range (b + 1), f j := by
  have hsum := Finset.sum_range_add_sum_Ico f (by omega : a ≤ b + 1)
  have hle := Finset.single_le_sum (f := f) (s := Finset.Ico a (b + 1))
    (fun _ _ => Nat.zero_le _) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
  rw [← hsum]
  omega

private theorem canonical_region_bounds {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hℓ : ℓ ≤ (canonicalSchedule h).depth) :
    let P := canonicalSchedule h
    P.nodeHashSeedBits ℓ ≤ levelSeedSliceBits P ℓ ∧
    seedBaseOffOf P ℓ + levelSeedSliceBits P ℓ ≤ altSeedRegionOffOf P ∧
    waitBaseOffOf P ℓ + (if 2 ≤ ℓ then levelWaitSliceBits P ℓ else 0) ≤ metaRegionOffOf P ∧
    metaBaseOffOf P ℓ + (if 2 ≤ ℓ ∧ ℓ < P.depth then levelInnerMetaSliceBits P ℓ else 0) ≤
      sub3BaseOffOf P ∧
    altSeedRegionOffOf P ≤ workTmpHdrOffOf P ∧
    metaRegionOffOf P ≤ workTmpHdrOffOf P ∧
    sub3BaseOffOf P ≤ workTmpHdrOffOf P ∧
    workTmpHdrOffOf P ≤ forestBitOffOf P := by
  intro P
  have hℓ' : ℓ ≤ P.depth := hℓ
  have hsl : P.nodeHashSeedBits ℓ ≤ levelSeedSliceBits P ℓ := by
    dsimp only [levelSeedSliceBits, TreeSchedule.nodeHashSeedBits]
    by_cases h0 : ℓ = 0
    · subst h0
      simp only [↓reduceIte, le_rfl]
    · rw [ite_eq_right h0, ite_eq_left hℓ', ite_eq_right h0]
      exact Nat.le_mul_of_pos_left _ (P.numNodes_pos ℓ)
  have hseed : seedBaseOffOf P ℓ + levelSeedSliceBits P ℓ ≤ altSeedRegionOffOf P := by
    have hle := sum_range_add_term_le (levelSeedSliceBits P) hℓ'
    dsimp only [seedBaseOffOf, altSeedRegionOffOf]
    omega
  have hwait : waitBaseOffOf P ℓ + (if 2 ≤ ℓ then levelWaitSliceBits P ℓ else 0) ≤
      metaRegionOffOf P := by
    have hle := sum_range_add_term_le (levelWaitSliceBits P) hℓ'
    dsimp only [waitBaseOffOf, metaRegionOffOf]
    split_ifs <;> omega
  have hmeta : metaBaseOffOf P ℓ +
      (if 2 ≤ ℓ ∧ ℓ < P.depth then levelInnerMetaSliceBits P ℓ else 0) ≤ sub3BaseOffOf P := by
    dsimp only [metaBaseOffOf, sub3BaseOffOf]
    by_cases hlt : ℓ < P.depth
    · have hsum := Finset.sum_range_add_sum_Ico (levelInnerMetaSliceBits P) hlt.le
      have hle := Finset.single_le_sum (f := levelInnerMetaSliceBits P) (fun _ _ => Nat.zero_le _)
        (Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩)
      rw [← hsum]
      split_ifs <;> omega
    · obtain rfl : ℓ = P.depth := by omega
      rw [ite_eq_right (by omega)]
      omega
  refine ⟨hsl, hseed, hwait, hmeta, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [forestBitOffOf, workRKeysOffOf, workRootOverflowSlotsOffOf,
      workRootOverflowCntOffOf, workBridgeSeedOffOf, workRootPrefOffOf, workBucketCntOffOf,
      workSubtreeItemsOffOf, workRadixCntOffOf, workRadixTmpOffOf, workRadixArrOffOf,
      workPathOffOf, workTmpHdrOffOf, leafSpillHdrBaseOffOf, leafSub2BaseOffOf, sub3BaseOffOf,
      metaRegionOffOf, waitRegionOffOf]
     omega)

private theorem canonical_streamBase_add_eq {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    (canonicalTreeLayout h w base).mm.streamBase + packedWords (layoutTotalBits h) 1 w =
      base + totalSpaceWords h w := by
  dsimp only [canonicalTreeLayout, canonicalMinimapEnv, totalSpaceWords, scratchWords, clmulWords]
  ring

private theorem cumPayloadSlotsOf_le_cap {P : TreeSchedule} {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) :
    cumPayloadSlotsOf P ℓ ≤ P.cap := by
  have hle_d : cumPayloadSlotsOf P ℓ ≤ cumPayloadSlotsOf P P.depth :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hℓ)
  have htot := P.total_value_slots_eq_cap
  have hsum_eq : cumPayloadSlotsOf P P.depth =
      ∑ j ∈ Finset.Ico 2 P.depth, P.numNodes j * P.tableCap j := by
    dsimp only [cumPayloadSlotsOf]
    rw [← Finset.sum_range_add_sum_Ico _ P.two_le_depth]
    have hz : ∑ x ∈ Finset.range 2,
        (if 2 ≤ x ∧ x < P.depth then P.numNodes x * P.tableCap x else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have := Finset.mem_range.mp hx
      exact ite_eq_right (by omega)
    rw [hz, zero_add]
    exact Finset.sum_congr rfl fun x hx => ite_eq_left (Finset.mem_Ico.mp hx)
  rw [← hsum_eq] at htot
  omega

/-! ## Section 2: Canonical `SeedEvalReady`, `RootForestEnvValid`, `FieldsLt`, and `DfsProbePre` -/

private theorem canonical_trinomial_bounds {U V n R p_min q_min p_max q_max T s_out : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hT : T ≤ (canonicalSchedule h).paddedUniv)
    (hs : 2 ^ s_out ≤ (canonicalSchedule h).paddedUniv) :
    2 * 3 ^ trinomialStep T s_out ≤
      6 * Nat.clog 2 (max (canonicalSchedule h).paddedUniv 2) + 6 ∧
    2 * 3 ^ trinomialStep T s_out < U := by
  have hdeg := trinomialDeg_le_three_mul T s_out
  dsimp only [trinomialDeg] at hdeg
  have h1 : Nat.clog 2 (max T 2) ≤ Nat.clog 2 (max (canonicalSchedule h).paddedUniv 2) :=
    Nat.clog_mono_right 2 (max_le_max_right 2 hT)
  have hs_cl : s_out ≤ Nat.clog 2 (max (canonicalSchedule h).paddedUniv 2) :=
    (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
      (hs.trans ((le_max_left _ 2).trans (Nat.le_pow_clog Nat.one_lt_two _)))
  have hcl_pos : 1 ≤ Nat.clog 2 (max (canonicalSchedule h).paddedUniv 2) :=
    (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (lt_max_of_lt_right (by decide))
  have h2_3t : 2 * 3 ^ trinomialStep T s_out ≤
      6 * Nat.clog 2 (max (canonicalSchedule h).paddedUniv 2) + 6 := by
    have hmax := max_le h1 (max_le hs_cl hcl_pos)
    omega
  obtain ⟨hpoly, hlt_U, _⟩ := canonical_poly_and_log_bounds h
  have hbase : max q_min 1 + p_max + 4 ≤ (max q_min 1 + p_max + 4) ^ 4 :=
    Nat.le_self_pow (by decide) _
  have hcl_pad : Nat.clog 2 (max (canonicalSchedule h).paddedUniv 2) ≤
      2 * (p_max + 2) * Nat.log 2 n := by
    refine Nat.clog_le_of_le_pow (max_le (paddedUniv_le_two_pow_mul_log h) ?_)
    have hpL : 1 ≤ 2 * (p_max + 2) * Nat.log 2 n := Nat.mul_pos (by omega) (by omega)
    exact (by decide : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right Nat.two_pos hpL
  have hle12 : 2 * 3 ^ trinomialStep T s_out ≤ 12 * ((p_max + 2) * Nat.log 2 n) + 6 :=
    h2_3t.trans (Nat.add_le_add_right ((Nat.mul_le_mul_left 6 hcl_pad).trans_eq (by ring)) 6)
  have h2L : 2 * Nat.log 2 n ≤ (p_max + 2) * Nat.log 2 n := Nat.mul_le_mul_right _ (by omega)
  exact ⟨h2_3t, by omega⟩

private theorem canonical_idTri_bounds {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth) :
    2 * 3 ^ trinomialStep ((canonicalSchedule h).idCompRightUniv ℓ)
        ((canonicalSchedule h).idBits ℓ) ≤
      6 * Nat.clog 2 (max (canonicalSchedule h).paddedUniv 2) + 6 ∧
    effHalfLimbs (canonicalSchedule h).cap (trinomialStep
        ((canonicalSchedule h).idCompRightUniv ℓ) ((canonicalSchedule h).idBits ℓ)) ≤
      72 * (p_max + 2) := by
  have hid_pow : 2 ^ (canonicalSchedule h).idBits ℓ ≤ (canonicalSchedule h).paddedUniv := by
    have hc := (canonicalSchedule h).numNodes_mul_idUniv_mul_quotUniv h1 hℓ
    have hp : 1 ≤ (canonicalSchedule h).numNodes ℓ * (canonicalSchedule h).quotUniv ℓ :=
      Nat.mul_pos ((canonicalSchedule h).numNodes_pos ℓ) ((canonicalSchedule h).quotUniv_pos ℓ)
    calc 2 ^ (canonicalSchedule h).idBits ℓ ≤
          2 ^ (canonicalSchedule h).idBits ℓ *
            ((canonicalSchedule h).numNodes ℓ * (canonicalSchedule h).quotUniv ℓ) :=
          Nat.le_mul_of_pos_right _ hp
      _ = (canonicalSchedule h).numNodes ℓ * 2 ^ (canonicalSchedule h).idBits ℓ *
            (canonicalSchedule h).quotUniv ℓ := by ring
      _ = (canonicalSchedule h).paddedUniv := hc
  have h2_3t := (canonical_trinomial_bounds h
    (idCompRightUniv_le_paddedUniv (canonicalSchedule h) h1 hℓ) hid_pow).1
  rw [canonicalSchedule_cap h]
  exact ⟨h2_3t, effHalfLimbs_canonical_le h
    (idCompRightUniv_le_paddedUniv (canonicalSchedule h) h1 hℓ)
    ((canonical_idBits_le_mul_log h hℓ).trans (Nat.mul_le_mul_right _ (by omega)))⟩

private theorem canonical_rtTri_bounds {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hlt : ℓ < (canonicalSchedule h).depth) :
    2 * 3 ^ trinomialStep ((canonicalSchedule h).routerRightUniv ℓ)
        ((canonicalSchedule h).branchBits ℓ) ≤
      6 * Nat.clog 2 (max (canonicalSchedule h).paddedUniv 2) + 6 ∧
    effHalfLimbs (canonicalSchedule h).cap (trinomialStep
        ((canonicalSchedule h).routerRightUniv ℓ) ((canonicalSchedule h).branchBits ℓ)) ≤
      72 * (p_max + 2) := by
  have hbr_pow : 2 ^ (canonicalSchedule h).branchBits ℓ ≤ (canonicalSchedule h).paddedUniv := by
    have hc := (canonicalSchedule h).numNodes_mul_idUniv_mul_quotUniv (by omega : 1 ≤ ℓ + 1) hlt
    have hB : 2 ^ (canonicalSchedule h).branchBits ℓ ≤ (canonicalSchedule h).numNodes (ℓ + 1) := by
      rw [(canonicalSchedule h).numNodes_succ ℓ]
      exact Nat.le_mul_of_pos_left _ ((canonicalSchedule h).numNodes_pos ℓ)
    have hp : 1 ≤ 2 ^ (canonicalSchedule h).idBits (ℓ + 1) *
        (canonicalSchedule h).quotUniv (ℓ + 1) :=
      Nat.mul_pos (Nat.two_pow_pos _) ((canonicalSchedule h).quotUniv_pos _)
    calc 2 ^ (canonicalSchedule h).branchBits ℓ ≤ (canonicalSchedule h).numNodes (ℓ + 1) := hB
      _ ≤ (canonicalSchedule h).numNodes (ℓ + 1) * (2 ^ (canonicalSchedule h).idBits (ℓ + 1) *
            (canonicalSchedule h).quotUniv (ℓ + 1)) := Nat.le_mul_of_pos_right _ hp
      _ = (canonicalSchedule h).numNodes (ℓ + 1) * 2 ^ (canonicalSchedule h).idBits (ℓ + 1) *
            (canonicalSchedule h).quotUniv (ℓ + 1) := by ring
      _ = (canonicalSchedule h).paddedUniv := hc
  have h2_3t := (canonical_trinomial_bounds h
    (routerRightUniv_le_paddedUniv (canonicalSchedule h) hlt.le) hbr_pow).1
  rw [canonicalSchedule_cap h]
  exact ⟨h2_3t, effHalfLimbs_canonical_le h
    (routerRightUniv_le_paddedUniv (canonicalSchedule h) hlt.le)
    ((canonical_branchBits_le_mul_log h hlt).trans (Nat.mul_le_mul_right _ (by omega)))⟩

private theorem canonical_scratchSafeAt {U V n R p_min q_min p_max q_max w base t_step : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (h2_3t : 2 * 3 ^ t_step ≤ 6 * Nat.clog 2 (max (canonicalSchedule h).paddedUniv 2) + 6)
    (hL0_le : effHalfLimbs (canonicalSchedule h).cap t_step ≤ 72 * (p_max + 2)) :
    ScratchSafeAt w (layoutTotalBits h)
      (base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w)
      (base + scratchWords (canonicalSchedule h) w) base
      (clmulChunkBits (canonicalSchedule h).cap)
      (effHalfLimbs (canonicalSchedule h).cap t_step)
      (effChunkBits (canonicalSchedule h).cap t_step) s := by
  obtain ⟨hpoly, hL_lt_U, _⟩ := canonical_poly_and_log_bounds h
  have hbase : max q_min 1 + p_max + 4 ≤ (max q_min 1 + p_max + 4) ^ 4 :=
    Nat.le_self_pow (by decide) _
  have h8nw := validRegime_eight_mul_n_mul_w_lt_two_pow h hU
  have h6L0_fit : Fits w (6 * effHalfLimbs (canonicalSchedule h).cap t_step) := by
    have h1 : 6 * effHalfLimbs (canonicalSchedule h).cap t_step ≤ Nat.log 2 n := by omega
    have hn2 := h.two_le_n
    have h2 : Nat.log 2 n < n := Nat.log_lt_self 2 (by omega)
    have : 1 ≤ w := by
      have := (canonical_log_and_clmul_lt_w h hU).2.2
      omega
    change 6 * effHalfLimbs (canonicalSchedule h).cap t_step < 2 ^ w
    nlinarith
  have hbits : 6 * effHalfLimbs (canonicalSchedule h).cap t_step *
      effChunkBits (canonicalSchedule h).cap t_step ≤
      18 * Nat.clog 2 (max (canonicalSchedule h).paddedUniv 2) + 18 := by
    calc 6 * effHalfLimbs (canonicalSchedule h).cap t_step *
          effChunkBits (canonicalSchedule h).cap t_step
        = 3 * (2 * effHalfLimbs (canonicalSchedule h).cap t_step *
            effChunkBits (canonicalSchedule h).cap t_step) := by ring
      _ = 3 * (2 * 3 ^ t_step) := by rw [two_mul_effHalfLimbs_mul_effChunkBits]
      _ ≤ 18 * Nat.clog 2 (max (canonicalSchedule h).paddedUniv 2) + 18 := by omega
  have hpw_le : packedWords (6 * effHalfLimbs (canonicalSchedule h).cap t_step)
      (effChunkBits (canonicalSchedule h).cap t_step) w ≤ scratchWords (canonicalSchedule h) w :=
    Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 2
  have htot_eq : base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w +
      packedWords (layoutTotalBits h) 1 w = base + totalSpaceWords h w := by
    dsimp only [totalSpaceWords]
    ring
  have hscr_le : base + packedWords (6 * effHalfLimbs (canonicalSchedule h).cap t_step)
      (effChunkBits (canonicalSchedule h).cap t_step) w ≤ base + totalSpaceWords h w := by
    omega
  exact ⟨h6L0_fit, hscr_le.trans hfr, Or.inr (by omega), Or.inr (by omega)⟩

/-- Canonical `SeedEvalReady` certificate for `canonicalSchedule h` from `ClmulTabRep` under
`U ≤ 2 ^ w`, `V ≤ 2 ^ w`, and `base + totalSpaceWords h w ≤ s.frontier`. -/
theorem canonical_seedEvalReady {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (htab : ClmulTabRep ((canonicalTreeLayout h w base).dfs.sc.clmulBase)
      (clmulChunkBits (canonicalSchedule h).cap) w s.mem) :
    SeedEvalReady (canonicalSchedule h) w (layoutTotalBits h)
      (canonicalTreeLayout h w base).mm.streamBase
      (canonicalTreeLayout h w base).dfs.sc.clmulBase base
      (canonicalSchedule h).cap s := by
  obtain ⟨_, h2b_lt, _⟩ := canonical_log_and_clmul_lt_w h hU
  obtain ⟨_, hfit_tb, _⟩ := fits_layoutTotalBits_and_space h hU hV
  have hst_eq := canonical_streamBase_add_eq (w := w) (base := base) h
  have hcl_le : (canonicalTreeLayout h w base).dfs.sc.clmulBase +
      packedWords (2 ^ (2 * clmulChunkBits (canonicalSchedule h).cap))
        (2 * clmulChunkBits (canonicalSchedule h).cap) w ≤ base + totalSpaceWords h w := by
    rw [← hst_eq]
    dsimp only [canonicalTreeLayout, canonicalMinimapEnv, mkCanonicalDfsEnv, mkCanonicalScalars,
      clmulWords]
    omega
  have hid1_lt : (canonicalSchedule h).idBits 1 < w := by
    have h1 := two_mul_two_pow_idBits_lt_univ h le_rfl
      (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth)
    exact (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
      ((by omega : 2 ^ (canonicalSchedule h).idBits 1 < U).trans_le hU)
  have hnn_fit : Fits w ((canonicalSchedule h).numNodes (canonicalSchedule h).depth) := by
    have hn2 := h.two_le_n
    have h2n := h.two_mul_n_le_univ
    have hn_lt : n < 2 ^ w := by omega
    exact (canonical_numNodes_le_n h le_rfl).trans_lt hn_lt
  refine ⟨h2b_lt, htab, hfit_tb, hst_eq ▸ hfr, hcl_le.trans hfr, hid1_lt, hnn_fit,
    fun ℓ h1 hℓ => ?_, fun ℓ hlt _ => ?_⟩
  · obtain ⟨h2_3t, hL0⟩ := canonical_idTri_bounds h h1 hℓ
    exact canonical_scratchSafeAt h hU hfr h2_3t hL0
  · obtain ⟨h2_3t, hL0⟩ := canonical_rtTri_bounds h hlt
    exact canonical_scratchSafeAt h hU hfr h2_3t hL0

/-- Canonical `RootForestEnvValid` certificate on `layoutTotalBits h`. -/
theorem canonical_rootForestEnvValid {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier) :
    RootForestEnvValid w (layoutTotalBits h) V (canonicalTreeLayout h w base).fe s := by
  obtain ⟨_, hfit_tb, _⟩ := fits_layoutTotalBits_and_space h hU hV
  have hst_eq := canonical_streamBase_add_eq (w := w) (base := base) h
  have hrf_eq : rootForestBits (canonicalRootForestEnv h w
      (canonicalTreeLayout h w base).mm.streamBase (forestBitOffOf (canonicalSchedule h))) =
      rootForestBits (canonicalRootForestEnv h 0 0 (forestBitOffOf (canonicalSchedule h))) := rfl
  have hbd : forestBitOffOf (canonicalSchedule h) +
      rootForestBits (canonicalRootForestEnv h w
        (canonicalTreeLayout h w base).mm.streamBase (forestBitOffOf (canonicalSchedule h))) <
      layoutTotalBits h := by
    rw [hrf_eq]
    dsimp only [layoutTotalBits, leafSlotsBaseOffOf, payloadBaseOffOf]
    omega
  exact canonicalRootForestEnv_valid h hU hV hbd hfit_tb.le (hst_eq ▸ hfr)

private theorem canonical_dtCharBits_lt_univ {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hlt : ℓ < (canonicalSchedule h).depth) :
    FeistelPerm.childRouterCharBits (FeistelPerm.childRouterChars (canonicalSchedule h).epsInv)
      ((canonicalSchedule h).routerRightUniv ℓ) < U := by
  obtain ⟨hpoly, hlt_U, _⟩ := canonical_poly_and_log_bounds h
  have hbase : max q_min 1 + p_max + 4 ≤ (max q_min 1 + p_max + 4) ^ 4 :=
    Nat.le_self_pow (by decide) _
  have hcl_T : Nat.clog 2 (max ((canonicalSchedule h).routerRightUniv ℓ) 2) ≤
      2 * ((p_max + 2) * Nat.log 2 n) := by
    rw [← Nat.mul_assoc]
    have hrt_pad : (canonicalSchedule h).routerRightUniv ℓ ≤
        2 ^ (2 * (p_max + 2) * Nat.log 2 n) :=
      (routerRightUniv_le_paddedUniv (canonicalSchedule h) hlt.le).trans
        (paddedUniv_le_two_pow_mul_log h)
    refine Nat.clog_le_of_le_pow (max_le hrt_pad ?_)
    have hpL : 1 ≤ 2 * (p_max + 2) * Nat.log 2 n := Nat.mul_pos (by omega) (by omega)
    exact (by decide : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right Nat.two_pos hpL
  rw [FeistelPerm.childRouterCharBits_eq]
  set cm := max (FeistelPerm.childRouterChars (canonicalSchedule h).epsInv) 1
  have hcm_pos : 1 ≤ cm := le_max_right _ _
  have hdiv_le : (Nat.clog 2 (max ((canonicalSchedule h).routerRightUniv ℓ) 2) + cm - 1) / cm ≤
      Nat.clog 2 (max ((canonicalSchedule h).routerRightUniv ℓ) 2) + 1 :=
    calc (Nat.clog 2 (max ((canonicalSchedule h).routerRightUniv ℓ) 2) + cm - 1) / cm
        ≤ (Nat.clog 2 (max ((canonicalSchedule h).routerRightUniv ℓ) 2) + cm) / cm :=
          Nat.div_le_div_right (Nat.sub_le _ _)
      _ = Nat.clog 2 (max ((canonicalSchedule h).routerRightUniv ℓ) 2) / cm + 1 :=
          Nat.add_div_right _ hcm_pos
      _ ≤ Nat.clog 2 (max ((canonicalSchedule h).routerRightUniv ℓ) 2) + 1 :=
          Nat.add_le_add_right (Nat.div_le_self _ _) 1
  have hmax_le : max 1
      ((Nat.clog 2 (max ((canonicalSchedule h).routerRightUniv ℓ) 2) + cm - 1) / cm) ≤
      2 * ((p_max + 2) * Nat.log 2 n) + 1 := max_le (by omega) (hdiv_le.trans (by omega))
  have hpL_ge : Nat.log 2 n ≤ (p_max + 2) * Nat.log 2 n := Nat.le_mul_of_pos_left _ (by omega)
  omega

private theorem canonical_cumPayloadQuotBits_lt_univ {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hℓ : ℓ ≤ (canonicalSchedule h).depth) :
    cumPayloadQuotBitsOf (canonicalSchedule h) ℓ < U := by
  have hslots := (cumPayloadSlotsOf_le_cap hℓ).trans_eq (canonicalSchedule_cap h)
  have hq_le : cumPayloadQuotBitsOf (canonicalSchedule h) ℓ ≤
      cumPayloadSlotsOf (canonicalSchedule h) ℓ * (2 * (p_max + 2) * Nat.log 2 n) := by
    dsimp only [cumPayloadQuotBitsOf, cumPayloadSlotsOf]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hj
    · refine Nat.mul_le_mul_left _ (Nat.clog_le_of_le_pow ?_)
      have hqU := two_mul_quotUniv_lt_univ h (by omega) hj.2.le
      have hU_pad : U ≤ (canonicalSchedule h).paddedUniv := by
        have hp := (canonicalSchedule h).univ_add_cap_le_paddedUniv
        rw [canonicalSchedule_univ h] at hp
        omega
      exact (by omega : (canonicalSchedule h).quotUniv j ≤ U).trans
        (hU_pad.trans (paddedUniv_le_two_pow_mul_log h))
    · simp only [zero_mul, le_rfl]
  obtain ⟨hpoly, hL_lt_U, _⟩ := canonical_poly_and_log_bounds h
  have hbase : max q_min 1 + p_max + 4 ≤ (max q_min 1 + p_max + 4) ^ 4 :=
    Nat.le_self_pow (by decide) _
  have hn2 := h.two_le_n
  have hL9 : 1 ≤ Nat.log 2 n ^ 9 := Nat.pow_pos (by omega)
  have hpos : 0 < n * Nat.log 2 n ^ 10 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  calc cumPayloadQuotBitsOf (canonicalSchedule h) ℓ ≤ n * (2 * (p_max + 2) * Nat.log 2 n) :=
        hq_le.trans (Nat.mul_le_mul_right _ hslots)
    _ ≤ 2 * (p_max + 2) * (n * Nat.log 2 n ^ 10) := by
        calc n * (2 * (p_max + 2) * Nat.log 2 n)
            = 2 * (p_max + 2) * n * Nat.log 2 n * 1 := by ring
          _ ≤ 2 * (p_max + 2) * n * Nat.log 2 n * Nat.log 2 n ^ 9 := Nat.mul_le_mul_left _ hL9
          _ = 2 * (p_max + 2) * (n * Nat.log 2 n ^ 10) := by
              rw [pow_succ' (Nat.log 2 n) 9]
              ring
    _ < 16 * (p_max + 2) * n * Nat.log 2 n ^ 10 := by
        calc 2 * (p_max + 2) * (n * Nat.log 2 n ^ 10) <
              16 * (p_max + 2) * (n * Nat.log 2 n ^ 10) :=
            Nat.mul_lt_mul_of_pos_right (by omega) hpos
          _ = 16 * (p_max + 2) * n * Nat.log 2 n ^ 10 := by ring
    _ ≤ U := validRegime_poly_mul_n_le_univ h

private theorem canonical_levelDesc_head_lt {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hℓ : ℓ ≤ (canonicalSchedule h).depth) :
    (canonicalSchedule h).cumBranchBits ℓ < U ∧
    (if ℓ < (canonicalSchedule h).depth then (canonicalSchedule h).branchBits ℓ else 0) < U ∧
    (canonicalSchedule h).nLow ℓ < U ∧
    (canonicalSchedule h).nHigh ℓ < U ∧
    (if 1 ≤ ℓ then (canonicalSchedule h).idBits ℓ else 0) < U ∧
    (if 1 ≤ ℓ ∧ ℓ < (canonicalSchedule h).depth then (canonicalSchedule h).remBits ℓ else 0) < U ∧
    (if 3 ≤ ℓ then cumRemFrom (canonicalSchedule h) 3 ℓ else 0) < U ∧
    (if 1 ≤ ℓ then Nat.clog 2 ((canonicalSchedule h).quotUniv ℓ) else 0) < U := by
  obtain ⟨hpoly, hL_lt_U, _⟩ := canonical_poly_and_log_bounds h
  have hbase : max q_min 1 + p_max + 4 ≤ (max q_min 1 + p_max + 4) ^ 4 :=
    Nat.le_self_pow (by decide) _
  have hn2 := h.two_le_n
  have h2nU := h.two_mul_n_le_univ
  have h0U : 0 < U := by omega
  have h2_16 : 2 * ((p_max + 2) * Nat.log 2 n) ≤ 16 * ((p_max + 2) * Nat.log 2 n) :=
    Nat.mul_le_mul_right _ (by decide)
  have h8_16 : 8 * Nat.log 2 n ≤ 16 * ((p_max + 2) * Nat.log 2 n) :=
    Nat.mul_le_mul (by decide) (Nat.le_mul_of_pos_left _ (by omega))
  have hcbb : (canonicalSchedule h).cumBranchBits ℓ < U :=
    ((cumBranchBits_mono (canonicalSchedule h) hℓ).trans_lt Nat.lt_two_pow_self).trans_le
      ((canonical_numNodes_le_n h le_rfl).trans (by omega : n ≤ U))
  have hnh : (canonicalSchedule h).nHigh ℓ < U :=
    (canonical_nHigh_le_n h hℓ).trans_lt (by omega)
  have hid_lt : (if 1 ≤ ℓ then (canonicalSchedule h).idBits ℓ else 0) < U := by
    split_ifs with h1
    · have := canonical_idBits_le_mul_log h hℓ
      omega
    · exact h0U
  have hrem : (if 1 ≤ ℓ ∧ ℓ < (canonicalSchedule h).depth then
      (canonicalSchedule h).remBits ℓ else 0) < U := by
    split_ifs with hr
    · have := canonical_idBits_le_mul_log h hℓ
      dsimp only [TreeSchedule.remBits]
      omega
    · exact h0U
  have hcr3 : (if 3 ≤ ℓ then cumRemFrom (canonicalSchedule h) 3 ℓ else 0) < U := by
    split_ifs with h3
    · have h2cr : 2 ^ cumRemFrom (canonicalSchedule h) 3 ℓ ≤ (canonicalSchedule h).quotUniv ℓ := by
        rw [quotUniv_mul_cumRemFrom (canonicalSchedule h) (by decide : 1 ≤ 3) h3]
        exact Nat.le_mul_of_pos_left _ ((canonicalSchedule h).quotUniv_pos 3)
      have := two_mul_quotUniv_lt_univ h (by omega) hℓ
      exact Nat.lt_of_lt_of_le (Nat.lt_two_pow_self.trans_le h2cr) (by omega)
    · exact h0U
  have hqb : (if 1 ≤ ℓ then Nat.clog 2 ((canonicalSchedule h).quotUniv ℓ) else 0) < U := by
    split_ifs with h1
    · have := two_mul_quotUniv_lt_univ h h1 hℓ
      exact (Nat.clog_le_self 2 _).trans_lt (by omega)
    · exact h0U
  refine ⟨hcbb, ?_, ((canonicalSchedule h).nLow_le_nHigh ℓ).trans_lt hnh, hnh,
    hid_lt, hrem, hcr3, hqb⟩
  split_ifs with hlt
  · have := canonical_branchBits_le_mul_log h hlt
    rw [Nat.mul_assoc 2] at this
    omega
  · exact h0U

private theorem canonical_levelDesc_tri_lt {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hℓ : ℓ ≤ (canonicalSchedule h).depth) :
    let d := mkCanonicalLevelDesc (canonicalSchedule h)
      (canonicalLayoutOffsets (canonicalSchedule h)) (canonicalSchedule h).cap ℓ
    d.usesDoubleTab < U ∧ d.dtCharBits < U ∧ d.triRouterCeff < U ∧
    d.triRouterHalfLimbs < U ∧ d.triRouterKdeg < U ∧
    d.triIdCeff < U ∧ d.triIdHalfLimbs < U := by
  obtain ⟨hpoly, hL_lt_U, hc_ge⟩ := canonical_poly_and_log_bounds h
  have hbase : max q_min 1 + p_max + 4 ≤ (max q_min 1 + p_max + 4) ^ 4 :=
    Nat.le_self_pow (by decide) _
  have hn2 := h.two_le_n
  have h0U : 0 < U := by omega
  have h2nU := h.two_mul_n_le_univ
  have h72 : 72 * (p_max + 2) < U :=
    calc 72 * (p_max + 2) = (p_max + 2) * 72 := by ring
      _ ≤ (p_max + 2) * (16 * Nat.log 2 n) := Nat.mul_le_mul_left _ (by omega)
      _ = 16 * ((p_max + 2) * Nat.log 2 n) := by ring
      _ < U := hL_lt_U
  have hceff_lt (t : ℕ) : effChunkBits (canonicalSchedule h).cap t < U := by
    have h1 := effChunkBits_le_clmulChunkBits (canonicalSchedule h).cap t
    have hcb := clmulChunkBits_le n
    rw [canonicalSchedule_cap h] at h1 ⊢
    rw [max_eq_left hn2, max_eq_right hc_ge] at hcb
    have hpL_ge : Nat.log 2 n ≤ (p_max + 2) * Nat.log 2 n := Nat.le_mul_of_pos_left _ (by omega)
    omega
  dsimp only [mkCanonicalLevelDesc]
  refine ⟨by split_ifs <;> omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · split_ifs with hd
    · exact canonical_dtCharBits_lt_univ h (of_decide_eq_true hd).1
    · exact h0U
  · split_ifs
    · exact hceff_lt _
    · exact h0U
  · split_ifs with hlt
    · exact (canonical_rtTri_bounds h hlt).2.trans_lt h72
    · exact h0U
  · split_ifs with hlt
    · exact (canonical_nHigh_halfInd_lt_n h hℓ).trans (by omega)
    · exact h0U
  · split_ifs
    · exact hceff_lt _
    · exact h0U
  · split_ifs with h1
    · exact (canonical_idTri_bounds h h1 hℓ).2.trans_lt h72
    · exact h0U

/-- Every canonical `LevelDesc` (`0 ≤ ℓ ≤ depth`) has all 24 fields strictly `< 2 ^ descFieldBits`.
-/
theorem canonical_levelDescFieldsLt {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hℓ : ℓ ≤ (canonicalSchedule h).depth) :
    (mkCanonicalLevelDesc (canonicalSchedule h)
      (canonicalLayoutOffsets (canonicalSchedule h)) (canonicalSchedule h).cap ℓ).FieldsLt
      (descFieldBits (canonicalSchedule h)) := by
  obtain ⟨hpoly, hL_lt_U, _⟩ := canonical_poly_and_log_bounds h
  have hbase : max q_min 1 + p_max + 4 ≤ (max q_min 1 + p_max + 4) ^ 4 :=
    Nat.le_self_pow (by decide) _
  have hn2 := h.two_le_n
  have h2nU := h.two_mul_n_le_univ
  have h0U : 0 < U := by omega
  have hlt_pow : ∀ x < U, x < 2 ^ descFieldBits (canonicalSchedule h) := fun _ hx => hx.trans_le
    (by
      dsimp only [descFieldBits]
      rw [canonicalSchedule_univ h]
      exact Nat.le_pow_clog Nat.one_lt_two U)
  have hfbo_lt := (forestBitOff_slack_and_lt h).2.2
  have hreg := canonical_region_bounds h hℓ
  obtain ⟨hcbb, hbr, hnl, hnh, hid_lt, hrem, hcr3, hqb⟩ := canonical_levelDesc_head_lt h hℓ
  obtain ⟨hudt, hdtc, hrtc, hrth, hrtk, hidc, hidh⟩ := canonical_levelDesc_tri_lt h hℓ
  dsimp only [LevelDesc.FieldsLt, mkCanonicalLevelDesc, canonicalLayoutOffsets]
  refine ⟨hlt_pow _ hcbb, hlt_pow _ hbr, hlt_pow _ hnl, hlt_pow _ hnh, hlt_pow _ hid_lt,
    hlt_pow _ hrem, hlt_pow _ hcr3, hlt_pow _ hqb, hlt_pow _ (by omega), hlt_pow _ ?_,
    hlt_pow _ hudt, hlt_pow _ hdtc, hlt_pow _ hrtc, hlt_pow _ hrth, hlt_pow _ hrtk,
    hlt_pow _ hidc, hlt_pow _ hidh, hlt_pow _ (by omega), hlt_pow _ (by omega), hlt_pow _ ?_,
    hlt_pow _ (by omega), hlt_pow _ (canonical_cumPayloadQuotBits_lt_univ h hℓ),
    hlt_pow _ (((cumPayloadSlotsOf_le_cap hℓ).trans_eq (canonicalSchedule_cap h)).trans_lt
      (by omega)), hlt_pow _ ?_⟩
  · split_ifs with h1
    · have hid_le : FeistelPerm.idCompressorSeedBits ((canonicalSchedule h).idBits ℓ)
          ((canonicalSchedule h).idCompRightUniv ℓ) ≤
          (canonicalSchedule h).nodeHashSeedBits ℓ := by
        dsimp only [TreeSchedule.nodeHashSeedBits]
        rw [ite_eq_right (by omega)]
        exact Nat.le_add_left _ _
      omega
    · exact h0U
  · split_ifs with h1
    · by_cases h2 : 2 ≤ ℓ
      · exact (((canonicalSchedule h).tableCap_le_nLow h2 hℓ).trans
          ((canonicalSchedule h).nLow_le_nHigh ℓ)).trans_lt hnh
      · obtain rfl : ℓ = 1 := by omega
        dsimp only [TreeSchedule.tableCap]
        rw [ite_eq_left rfl]
        exact (Nat.sub_le _ _).trans_lt hnh
    · exact h0U
  · split_ifs with h3
    · have := sub3RelOff_add_level_le_total (canonicalSchedule h)
        (leafSubBitsOf (canonicalSchedule h)) h3 hℓ
      have := canonical_sub3TotalBits_add_idBits3_le h (h3.trans hℓ)
      have hpL_ge : Nat.log 2 n ≤ (p_max + 2) * Nat.log 2 n := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · exact h0U

private theorem canonical_idBits3_le_four_mul_log_log {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h3 : 3 ≤ (canonicalSchedule h).depth) :
    (canonicalSchedule h).idBits 3 ≤ 4 * Nat.log 2 (Nat.log 2 n) := by
  set L := Nat.log 2 n
  set t := Nat.log 2 L
  obtain ⟨hT_pos, hT_le⟩ := canonical_target_bounds h
  have h3_k : 3 ≤ treeDepth U (redundancyRatio n R) := canonicalSchedule_depth h ▸ h3
  obtain ⟨_, hhi3⟩ := targetSize_le_nFloor_and_lt (hT_pos 3 h3_k) (hT_le 3 h3_k)
  have ht_ge : 300 ≤ t := h.three_hundred_le_log_log
  have hL_lt_t : L < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two L
  have hit2 : Nat.iterLog 2 U ≤ 3 * t := by
    have hpoly := (canonical_poly_and_log_bounds h).1
    have hbase : max q_min 1 + p_max + 4 ≤ (max q_min 1 + p_max + 4) ^ 4 :=
      Nat.le_self_pow (by decide) _
    have hs1_L2 : Nat.log 2 U ≤ L ^ 2 :=
      (h.log_univ_bounds.2.trans (Nat.mul_le_mul_right L (by omega))).trans (sq L).symm.le
    have hs1_pow : Nat.log 2 U < 2 ^ (3 * t + 1) :=
      calc Nat.log 2 U ≤ (2 ^ (t + 1)) ^ 2 := hs1_L2.trans (Nat.pow_le_pow_left hL_lt_t.le 2)
        _ = 2 ^ (2 * t + 2) := (Nat.pow_mul 2 (t + 1) 2).symm.trans (congrArg (2 ^ ·) (by ring))
        _ < 2 ^ (3 * t + 1) := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    have hs1_ne : Nat.log 2 U ≠ 0 := by
      have hlu := h.log_univ_bounds.1
      omega
    simpa only [Nat.iterLog_succ, Nat.iterLog_zero] using Nat.lt_succ_iff.mp
      ((Nat.log_lt_iff_lt_pow Nat.one_lt_two hs1_ne).mpr hs1_pow)
  have hls3 : levelScale U (redundancyRatio n R) (treeDepth U (redundancyRatio n R)) 3 ≤
      3 * t := by
    dsimp only [levelScale]
    split_ifs
    · exact (Nat.iterLog_anti_left U (by decide : 2 ≤ 3)).trans hit2
    · have := lt_iterLog_of_lt_treeDepth le_rfl (by omega : 2 < treeDepth U (redundancyRatio n R))
      omega
  have hnf3_le : (canonicalSchedule h).nFloor 3 ≤ t ^ 11 := by
    rw [targetSize_eq_levelScale_pow (by decide : 1 ≤ 3)] at hhi3
    have h2_3 : 2 * 3 ^ 9 ≤ t ^ 2 :=
      (by decide : 2 * 3 ^ 9 ≤ 300 ^ 2).trans (Nat.pow_le_pow_left ht_ge 2)
    rw [canonicalSchedule_nFloor_eq h 3]
    calc nFloor n U (redundancyRatio n R) (treeDepth U (redundancyRatio n R)) 3 ≤
          2 * (levelScale U (redundancyRatio n R) (treeDepth U (redundancyRatio n R)) 3) ^ 9 :=
          hhi3.le
      _ ≤ 2 * (3 * t) ^ 9 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hls3 9)
      _ = (2 * 3 ^ 9) * t ^ 9 := by ring
      _ ≤ t ^ 2 * t ^ 9 := Nat.mul_le_mul_right _ h2_3
      _ = t ^ 11 := (Nat.pow_add t 2 9).symm
  have h2nf_pow : 2 * max ((canonicalSchedule h).nFloor 3) 1 ≤ 2 ^ t := by
    have hlin : t ≤ (t / 12) ^ 2 := by
      have h13 : 13 * (t / 12) ≤ (t / 12) * (t / 12) := Nat.mul_le_mul_right (t / 12) (by omega)
      rw [← sq] at h13
      omega
    have ht_2m : t ≤ 2 ^ (t / 12) := hlin.trans (Nat.sq_le_two_pow (by omega))
    rw [max_eq_left ((canonicalSchedule h).nFloor_pos 3 h3)]
    calc 2 * (canonicalSchedule h).nFloor 3 ≤ t * t ^ 11 := Nat.mul_le_mul (by omega) hnf3_le
      _ = t ^ 12 := (pow_succ' t 11).symm
      _ ≤ (2 ^ (t / 12)) ^ 12 := Nat.pow_le_pow_left ht_2m 12
      _ = 2 ^ ((t / 12) * 12) := (Nat.pow_mul 2 (t / 12) 12).symm
      _ ≤ 2 ^ t := Nat.pow_le_pow_right Nat.two_pos (by omega)
  rw [canonicalSchedule_idBits_eq h 3]
  dsimp only [idBits]
  rw [← canonicalSchedule_nFloor_eq h 3]
  exact Nat.mul_le_mul_left 4 (Nat.clog_le_of_le_pow h2nf_pow)

private theorem canonical_log_add_log_log_lt_w {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) :
    Nat.log 2 n + 10 * Nat.log 2 (Nat.log 2 n) + 4 < w := by
  set L := Nat.log 2 n
  set t := Nat.log 2 L
  have hpoly := (canonical_poly_and_log_bounds h).1
  have hbase : max q_min 1 + p_max + 4 ≤ (max q_min 1 + p_max + 4) ^ 4 :=
    Nat.le_self_pow (by decide) _
  have ht_ge : 300 ≤ t := h.three_hundred_le_log_log
  have hn2 := h.two_le_n
  have h10t : 2 ^ (10 * t) ≤ L ^ 10 := by
    rw [Nat.mul_comm 10 t, Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 10
  have h16 : 16 * 2 ^ L * 2 ^ (10 * t) ≤ 16 * n * L ^ 10 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 16 (Nat.pow_log_le_self 2 (by omega))) h10t
  have hpos : 0 < n * L ^ 10 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hpow : 2 ^ (L + 10 * t + 4) < 16 * (p_max + 2) * n * L ^ 10 :=
    calc 2 ^ (L + 10 * t + 4) = 16 * 2 ^ L * 2 ^ (10 * t) := by
          rw [Nat.pow_add, Nat.pow_add]
          ring
      _ ≤ 16 * n * L ^ 10 := h16
      _ < 16 * (p_max + 2) * n * L ^ 10 :=
          ((Nat.mul_lt_mul_of_pos_right (by omega : 16 < 16 * (p_max + 2)) hpos).trans_eq
            (by ring)).trans_eq' (by ring)
  exact (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
    ((hpow.trans_le (validRegime_poly_mul_n_le_univ h)).trans_le hU)

private theorem canonical_dfs_bit_bounds {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    (h3 : 3 ≤ (canonicalSchedule h).depth) :
    0 < (canonicalTreeLayout h w base).dfs.tagBits ∧
    (canonicalTreeLayout h w base).dfs.tagBits + (canonicalSchedule h).idBits 3 ≤ w ∧
    (canonicalTreeLayout h w base).dfs.descBaseOff +
        ((canonicalSchedule h).depth + 1) *
          (24 * (canonicalTreeLayout h w base).dfs.descFieldBits) ≤
      forestBitOffOf (canonicalSchedule h) ∧
    (canonicalTreeLayout h w base).dfs.sub3BaseOff +
        (canonicalSchedule h).numNodes 3 * (canonicalTreeLayout h w base).dfs.sub3TotalBits ≤
      forestBitOffOf (canonicalSchedule h) ∧
    (canonicalTreeLayout h w base).dfs.dfsTabOff +
        2 ^ ((canonicalTreeLayout h w base).dfs.sub3TotalBits + (canonicalSchedule h).idBits 3) *
          (canonicalTreeLayout h w base).dfs.dfsEntryBits ≤
      forestBitOffOf (canonicalSchedule h) := by
  have hLt_lt_w := canonical_log_add_log_log_lt_w h hU
  have hn2 := h.two_le_n
  have hL4 : 4 ≤ Nat.log 2 n := h.four_le_log
  have htag_pos : 0 < (canonicalTreeLayout h w base).dfs.tagBits := by
    dsimp only [canonicalTreeLayout, mkCanonicalDfsEnv]
    rw [canonicalSchedule_cap h]
    exact (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (pow_zero 2 ▸ (by omega))
  have htag_le : (canonicalTreeLayout h w base).dfs.tagBits ≤ Nat.log 2 n + 2 := by
    dsimp only [canonicalTreeLayout, mkCanonicalDfsEnv]
    rw [canonicalSchedule_cap h]
    have hn_2L : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hk_n : (canonicalSchedule h).depth + 2 ≤ n := by
      have hr_L : redundancyRatio n R ≤ Nat.log 2 n :=
        (Nat.le_self_pow (by decide) _).trans h.redundancyRatio_bounds.2.2
      have hd_r : (canonicalSchedule h).depth ≤ redundancyRatio n R :=
        (canonicalSchedule_depth h).symm ▸ h.treeDepth_le_redundancyRatio
      have hL2 : Nat.log 2 n + 2 ≤ 2 ^ Nat.log 2 n :=
        (by nlinarith : Nat.log 2 n + 2 ≤ Nat.log 2 n * Nat.log 2 n).trans
          ((sq (Nat.log 2 n)).symm ▸ Nat.sq_le_two_pow hL4)
      omega
    refine Nat.clog_le_of_le_pow ?_
    calc n + (canonicalSchedule h).depth + 2 ≤ n + n := by omega
      _ = 2 * n := (two_mul n).symm
      _ ≤ 2 * 2 ^ (Nat.log 2 n + 1) :=
          Nat.mul_le_mul_left 2 (Nat.lt_pow_succ_log_self Nat.one_lt_two n).le
      _ = 2 ^ (Nat.log 2 n + 2) := (pow_succ' 2 _).symm
  have hid3_le : (canonicalSchedule h).idBits 3 ≤ 4 * Nat.log 2 (Nat.log 2 n) :=
    canonical_idBits3_le_four_mul_log_log h h3
  have hsub_fbo :
      leafSub2BaseOffOf (canonicalSchedule h) ≤ forestBitOffOf (canonicalSchedule h) := by
    dsimp only [forestBitOffOf, workRKeysOffOf, workRootOverflowSlotsOffOf,
      workRootOverflowCntOffOf, workBridgeSeedOffOf, workRootPrefOffOf, workBucketCntOffOf,
      workSubtreeItemsOffOf, workRadixCntOffOf, workRadixTmpOffOf, workRadixArrOffOf,
      workPathOffOf, workTmpHdrOffOf, leafSpillHdrBaseOffOf]
    omega
  have hseed_sub :
      seedRegionOffOf (canonicalSchedule h) ≤ leafSub2BaseOffOf (canonicalSchedule h) := by
    dsimp only [leafSub2BaseOffOf, sub3BaseOffOf, metaRegionOffOf, waitRegionOffOf,
      altSeedRegionOffOf]
    omega
  refine ⟨htag_pos, by omega, ?_, ?_, ?_⟩
  · refine le_trans ?_ (hseed_sub.trans hsub_fbo)
    dsimp only [canonicalTreeLayout, mkCanonicalDfsEnv, seedRegionOffOf, dfsTabOffOf,
      dfsScratchOffOf]
    omega
  · refine le_trans ?_ hsub_fbo
    dsimp only [canonicalTreeLayout, mkCanonicalDfsEnv, leafSub2BaseOffOf, sub3RegionBitsOf]
    rw [ite_eq_left h3]
  · refine le_trans ?_ (hseed_sub.trans hsub_fbo)
    dsimp only [canonicalTreeLayout, mkCanonicalDfsEnv, seedRegionOffOf, dfsTabBitsOf]
    rw [ite_eq_left h3]

/-- Canonical `DfsProbePre` certificate on `(canonicalTreeLayout h w base).dfs` when `3 ≤ depth`. -/
theorem canonical_dfsProbePre {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (h3 : 3 ≤ (canonicalSchedule h).depth)
    (u₃ : Fin ((canonicalSchedule h).numNodes 3))
    (id₃ : Fin (2 ^ (canonicalSchedule h).idBits 3))
    (q₃ : Fin ((canonicalSchedule h).quotUniv 3)) :
    DfsProbePre w ⟨(canonicalTreeLayout h w base).dfs, u₃.val, id₃.val, q₃.val⟩ s := by
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w base
  have hfit_fbo : Fits w (forestBitOffOf P) := (forestBitOff_slack_and_lt h).2.2.trans_le hU
  have hpw_le : packedWords (forestBitOffOf P) 1 w ≤ packedWords (layoutTotalBits h) 1 w := by
    refine packedWords_mono ?_ (le_refl 1)
    dsimp only [P, layoutTotalBits, leafSlotsBaseOffOf, payloadBaseOffOf]
    omega
  have hst_eq := canonical_streamBase_add_eq (w := w) (base := base) h
  have hfr_fbo : tl.dfs.sc.streamBase + packedWords (forestBitOffOf P) 1 w ≤ s.frontier :=
    (Nat.add_le_add_left hpw_le _).trans (hst_eq ▸ hfr)
  obtain ⟨htag_pos, hsum_w, hdesc_bd, hsub_bd, htab_bd⟩ :=
    canonical_dfs_bit_bounds h hU (base := base) h3
  set M := readBitsAt tl.dfs.sc.streamBase (tl.dfs.sub3BaseOff + u₃.val * tl.dfs.sub3TotalBits)
    tl.dfs.sub3TotalBits w s.mem
  have htag_bd := (hrep.dfsTabRep h3 M (readBitsAt_lt _ _ _ _ _) id₃).1
  have hfb_le : tl.dfs.descFieldBits ≤ w := by
    dsimp only [tl, canonicalTreeLayout, mkCanonicalDfsEnv, descFieldBits]
    rw [canonicalSchedule_univ h]
    exact Nat.clog_le_of_le_pow hU
  have hq_fit : Fits w (P.quotUniv P.depth) :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide))
      ((two_mul_quotUniv_lt_univ h (by omega) le_rfl).trans_le hU)
  have htag_sum : (canonicalTreeLayout h w base).dfs.tagBits +
      (canonicalSchedule h).idBits 3 ≤ w := hsum_w
  have hid3_pos : 1 ≤ (canonicalSchedule h).idBits 3 := by
    rw [canonicalSchedule_idBits_eq h 3]
    dsimp only [idBits]
    have hm : 1 ≤ max (nFloor n U (redundancyRatio n R) (treeDepth U (redundancyRatio n R)) 3) 1 :=
      le_max_right _ 1
    have hcl : 1 ≤ Nat.clog 2
        (2 * max (nFloor n U (redundancyRatio n R) (treeDepth U (redundancyRatio n R)) 3) 1) :=
      Nat.clog_pos Nat.one_lt_two (by omega)
    omega
  have htag_lt : (canonicalTreeLayout h w base).dfs.tagBits < w := by omega
  refine ⟨forestBitOffOf P, P, canonicalLayoutOffsets P, P.cap,
    ⟨rfl, h3, rfl, rfl, rfl, rfl, rfl, htag_pos, htag_lt, htag_sum,
      hfb_le, hq_fit, hdesc_bd, hdesc_bd.trans_lt hfit_fbo, hsub_bd, hsub_bd.trans_lt hfit_fbo,
      htab_bd, htab_bd.trans_lt hfit_fbo, hfr_fbo, hrep.descRep⟩,
    u₃.isLt, id₃.isLt, q₃.isLt, htag_bd⟩

/-! ## Section 3: Closed Non-Vacuity Witness -/

private theorem readyWitnessRegime :
    ValidRegime (2 ^ (2 * thresholdLogN 1 1)) 2 (2 ^ thresholdLogN 1 1)
      (2 ^ thresholdLogN 1 1) 1 1 1 1 := by
  have hU_eq : (2 ^ thresholdLogN 1 1) ^ (1 + 1) = (2 ^ (2 * thresholdLogN 1 1)) ^ 1 :=
    (pow_one (2 ^ (2 * thresholdLogN 1 1))).symm ▸
      (Nat.pow_mul 2 (thresholdLogN 1 1) 2).symm.trans
        (congrArg (2 ^ ·) (Nat.mul_comm (thresholdLogN 1 1) 2))
  exact ⟨le_rfl, le_rfl, le_rfl, by decide, le_rfl, hU_eq.le, hU_eq.symm.le,
    Nat.two_pow_pos _, le_rfl, by
      have hL4 : 4 ≤ thresholdLogN 1 1 := ValidRegime.four_le_thresholdLogN 1 1
      rw [Nat.log_pow Nat.one_lt_two]
      exact Nat.le_mul_of_pos_right _ (by omega)⟩

private example :
    ∃ (U V n R w base : ℕ) (h : ValidRegime U V n R 1 1 1 1),
      U ≤ 2 ^ w ∧ V ≤ 2 ^ w ∧
      let s : Memory.State := ⟨fun _ => 0, base + totalSpaceWords h w⟩
      RootForestEnvValid w (layoutTotalBits h) V (canonicalTreeLayout h w base).fe s ∧
      (mkCanonicalLevelDesc (canonicalSchedule h)
        (canonicalLayoutOffsets (canonicalSchedule h)) (canonicalSchedule h).cap 0).FieldsLt
        (descFieldBits (canonicalSchedule h)) ∧
      2 * 2 ^ (canonicalSchedule h).idBits 1 < U ∧
      (canonicalSchedule h).idBits (canonicalSchedule h).depth ≤
        (canonicalSchedule h).idBits 1 := by
  let w := 2 * thresholdLogN 1 1 + 1
  have hL4 : 4 ≤ thresholdLogN 1 1 := ValidRegime.four_le_thresholdLogN 1 1
  have hU_le : 2 ^ (2 * thresholdLogN 1 1) ≤ 2 ^ w :=
    Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ _)
  have hV_le : 2 ≤ 2 ^ w :=
    (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have h1d : 1 ≤ (canonicalSchedule readyWitnessRegime).depth :=
    Nat.one_le_of_lt (canonicalSchedule readyWitnessRegime).two_le_depth
  refine ⟨2 ^ (2 * thresholdLogN 1 1), 2, 2 ^ thresholdLogN 1 1, 2 ^ thresholdLogN 1 1,
    w, 0, readyWitnessRegime, hU_le, hV_le, ?_, ?_, ?_, ?_⟩
  · exact canonical_rootForestEnvValid readyWitnessRegime hU_le hV_le le_rfl
  · exact canonical_levelDescFieldsLt readyWitnessRegime (Nat.zero_le _)
  · exact two_mul_two_pow_idBits_lt_univ readyWitnessRegime le_rfl h1d
  · exact idBits_anti_of_le (canonicalSchedule readyWitnessRegime) le_rfl h1d le_rfl

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops

end
