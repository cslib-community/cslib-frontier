/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.BucketConc
public import CslibFrontier.Probability.KWiseIndependent.SaltSearch
import CslibFrontier.DataStructure.Dictionary.SuccinctWhpProb
import CslibFrontier.Foundations.Analysis.ENNRealNatDiv
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import CslibFrontier.Foundations.Data.Nat.Factorial
import CslibFrontier.Probability.KWiseIndependent.Concentration
import CslibFrontier.Probability.KWiseIndependent.FallingMoment
import CslibFrontier.Probability.KWiseIndependent.Restriction
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.NNRat.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zone-2 Directory, Salted Bucket Search, and Expected Work Concentration for `k`-Kick Trees

Intermediate building block toward the STOC 2022 `k`-kick tree dynamic dictionary tracked in
#5186 (pure mathematics only, without `Memory.Prog` compilation). Building atop
`CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.BucketConc` and
`CslibFrontier.Probability.KWiseIndependent.SaltSearch` on `KickSeedPrefix c U n_max 32`, this
module establishes:

1. **Zone-2 parameters & seed-coordinate isolation**: `sMaxKick`, `z2CapKick`, `z2BucketBits`,
   `numZ2Buckets`, `z2SubBits`, `z2TableCells`, `z2HashOf`, `updateSeedAt` (`+ _self/_ne/_idem`,
   `encodeKey_updateSeedAt_eq`, `z2BucketOf_updateSeedAt_eq`), and `GoodSeedAt` (`Seed` `GoodTop`
   tail bound `toOuterMeasure_not_goodSeedAt_le`).
2. **Zone-2 bucket load, cell-sum, and Zone-1 `z2CapKick` bounds**:
   `toOuterMeasure_z2BucketOverflow_le`, `toOuterMeasure_z2BucketOverflow_seed24_le`,
   `toOuterMeasure_z2BucketOverflow_of_inv24_le`, `toOuterMeasure_z2CubeSum_gt_le`,
   `cubbyLoad_le_three_of_conc`, `toOuterMeasure_cubbyLoad_gt_six_le`, and
   `toOuterMeasure_sPrefMaxLoad_gt_le`.
3. **Salted collision-free intra-bucket hashing & bit-length tails (`Seeds 25, 26`)**:
   instantiates `SaltSearch` via `kickSaltHash` and `supMinValidSalt` to prove
   `toOuterMeasure_saltSearchFail_le`, `toOuterMeasure_saltSearchFail_of_inv_le`,
   `toOuterMeasure_saltBitLenSum_gt_le`, `toOuterMeasure_saltBitLenSum_of_inv_le`, and
   `toOuterMeasure_supSaltLogSum_le`.
4. **Expected bucket-rebuild work**: `bktSubWork`, `expect_minValidSalt_succ_le`,
   `expect_sPrefUpdateWork_le` (`≤ 13500`), `expect_sPrefUpdateWork_z2Cap_le` (`≤ 13500`), and
   `expect_z2UpdateWork_le` (`≤ 160`).

All theorems run natively on `KickSeedPrefix c U n_max 32` and hold for all key universes `U`
without any `n_max ≤ U` assumption.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284–1297 (`arXiv:2111.00602v2`, Section 5.1).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelPerm
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.Probability
open Finset Fintype
open scoped BigOperators ENNReal Cslib.Probability.PMF

/-! ## Section 1: Zone-2 / salt parameters and arithmetic bounds -/

/-- Salted intra-bucket search cap `4 * (SuccinctWhp.cEff c + 8) * Nat.log 2 n_max`. -/
@[expose] def sMaxKick (c n_max : ℕ) : ℕ :=
  4 * (SuccinctWhp.cEff c + 8) * Nat.log 2 n_max

/-- Per-bucket capacity in Zone 2. -/
@[expose] def z2CapKick (c n_max : ℕ) : ℕ :=
  4 * (SuccinctWhp.cEff c + 7) * (Nat.log 2 n_max / Dynamic.logLogFactor n_max + 4)

/-- Bit-width `Nat.log 2 n_max - 2 * Dynamic.logLogFactor n_max + 2` of a static Zone-2 bucket
index. -/
@[expose] def z2BucketBits (n_max : ℕ) : ℕ :=
  Nat.log 2 n_max - 2 * Dynamic.logLogFactor n_max + 2

/-- Number `2 ^ z2BucketBits n_max` of static Zone-2 directory buckets. -/
@[expose] def numZ2Buckets (n_max : ℕ) : ℕ :=
  2 ^ z2BucketBits n_max

/-- Intra-facility Zone-2 sub-bucket bit-width `10 * Dynamic.logLogFactor n_max + 2`. -/
@[expose] def z2SubBits (n_max : ℕ) : ℕ :=
  10 * Dynamic.logLogFactor n_max + 2

/-- Static cell count `bktTableCells (bktCapKick n_max + 1)` per Zone-2 bucket table. -/
@[expose] def z2TableCells (n_max : ℕ) : ℕ :=
  bktTableCells (bktCapKick n_max + 1)

/-- Pure `Seed 24` salt `3` Zone-2 hash evaluation at `u : Fin U`. -/
@[expose] def z2HashOf (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (u : Fin U) : ℕ :=
  evalSingleSeed c U n_max 24 θ 3 u.val (SuccinctWhp.bCharWhp n_max)

private theorem cEff_add_le_slabScale {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    4 * (SuccinctWhp.cEff c + 8) ≤ slabScale n_max := by
  have hQ : 8 * (SuccinctWhp.cEff c + 8) ≤ qTabKick c := by
    unfold qTabKick SuccinctWhp.qTabWhp SuccinctWhp.cEff
    omega
  have hbm : qTabKick c ≤ bMinKick c := by
    rw [bMinKick_eq]
    have hq1 : 1 ≤ qTabKick c := by omega
    have h4 : 1 ≤ (cTabKick c + 4) ^ 2 := one_le_pow₀ (by omega)
    nlinarith
  exact (by omega : 4 * (SuccinctWhp.cEff c + 8) ≤ qTabKick c).trans
    (hbm.trans ((Nat.le_log_of_pow_le Nat.one_lt_two hth).trans
      (SuccinctWhp.log_le_scaleWhp n_max)))

/-- Above `kickThreshold c`, `sMaxKick c n_max < 2 ^ SuccinctWhp.bCharWhp n_max`. -/
theorem sMaxKick_lt_two_pow_bCharWhp {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    sMaxKick c n_max < 2 ^ SuccinctWhp.bCharWhp n_max := by
  have h1 := cEff_add_le_slabScale hth
  have hm_le := SuccinctWhp.log_le_scaleWhp n_max
  have h640 := bCharWhp_ge_mul_ell hth
  have hell := sixtyFive_le_logLogFactor hth
  let ell := Dynamic.logLogFactor n_max
  have hprod : sMaxKick c n_max ≤ 2 ^ (2 * ell) := by
    calc sMaxKick c n_max
        = (4 * (SuccinctWhp.cEff c + 8)) * Nat.log 2 n_max := rfl
      _ ≤ slabScale n_max * slabScale n_max := Nat.mul_le_mul h1 hm_le
      _ = 2 ^ ell * 2 ^ ell := rfl
      _ = 2 ^ (2 * ell) := by rw [← Nat.pow_add, Nat.two_mul]
  exact hprod.trans_lt (Nat.pow_lt_pow_right Nat.one_lt_two (by
    dsimp only [ell]
    omega))

private theorem sq_le_two_pow_pred : ∀ n : ℕ, 7 ≤ n → n ^ 2 ≤ 2 ^ (n - 1)
  | 7, _ => by decide
  | n + 1, hn => by
    rcases eq_or_ne n 6 with rfl | hne
    · decide
    · have ih := sq_le_two_pow_pred n (by omega)
      have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      rw [Nat.add_sub_cancel, hpow]
      nlinarith

/-- Above `kickThreshold c`, `bktCapKick n_max ≤ z2CapKick c n_max`. -/
theorem bktCapKick_le_z2CapKick {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    bktCapKick n_max ≤ z2CapKick c n_max := by
  have hell := sixtyFive_le_logLogFactor hth
  have hsq : Dynamic.logLogFactor n_max ^ 2 ≤ 2 ^ (Dynamic.logLogFactor n_max - 1) :=
    sq_le_two_pow_pred _ (by omega)
  have hpow_lt : 2 ^ (Dynamic.logLogFactor n_max - 1) < Nat.clog 2 (max n_max 4) := by
    by_contra hle
    have hcl : Dynamic.logLogFactor n_max ≤ Dynamic.logLogFactor n_max - 1 :=
      (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (not_lt.mp hle)
    omega
  have hcl_le : Nat.clog 2 (max n_max 4) ≤ Nat.log 2 n_max + 1 := by
    have hn4 : 4 ≤ n_max := (by norm_num : 4 ≤ 2 ^ 24).trans
      ((Nat.pow_le_pow_right two_pos (by
        have := log_ge_of_kickThreshold hth
        omega : 24 ≤ Nat.log 2 n_max)).trans
        (Nat.pow_log_le_self 2 ((Nat.two_pow_pos _).trans_le hth).ne'))
    rw [max_eq_left hn4]
    exact (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr
      (Nat.lt_pow_succ_log_self Nat.one_lt_two n_max).le
  have hm_ge : Dynamic.logLogFactor n_max * Dynamic.logLogFactor n_max ≤ Nat.log 2 n_max := by
    nlinarith
  have hdiv : Dynamic.logLogFactor n_max ≤ Nat.log 2 n_max / Dynamic.logLogFactor n_max :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  have hc7 : 1 ≤ SuccinctWhp.cEff c + 7 := by omega
  unfold bktCapKick z2CapKick
  nlinarith

/-- Above `kickThreshold c`, `z2CapKick c n_max ≤ (slabScale n_max) ^ 2`. -/
theorem z2CapKick_le_slabScale_sq {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    z2CapKick c n_max ≤ (slabScale n_max) ^ 2 := by
  have hcEff := cEff_add_le_slabScale hth
  have hm_le := SuccinctWhp.log_le_scaleWhp n_max
  have hell := sixtyFive_le_logLogFactor hth
  have h1 : 4 * (SuccinctWhp.cEff c + 7) ≤ slabScale n_max := by omega
  have h2 : Nat.log 2 n_max / Dynamic.logLogFactor n_max + 4 ≤ slabScale n_max := by
    have hdiv : Nat.log 2 n_max / Dynamic.logLogFactor n_max ≤ Nat.log 2 n_max / 65 :=
      Nat.div_le_div_left hell (by decide)
    omega
  exact (Nat.mul_le_mul h1 h2).trans_eq (sq _).symm

/-- Above `kickThreshold c`, `numZ2Buckets n_max ≤ 2 * n_max`. -/
theorem numZ2Buckets_le_two_mul {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    numZ2Buckets n_max ≤ 2 * n_max := by
  have hn0 : n_max ≠ 0 := ((Nat.two_pow_pos _).trans_le hth).ne'
  have h640 := bCharWhp_ge_mul_ell hth
  have hell := sixtyFive_le_logLogFactor hth
  have hbits : z2BucketBits n_max ≤ Nat.log 2 n_max := by
    unfold SuccinctWhp.bCharWhp at h640
    unfold z2BucketBits
    omega
  calc numZ2Buckets n_max ≤ 2 ^ Nat.log 2 n_max := Nat.pow_le_pow_right two_pos hbits
    _ ≤ n_max := Nat.pow_log_le_self 2 hn0
    _ ≤ 2 * n_max := by omega

/-- Above `kickThreshold c`, `SuccinctWhp.bWhp n_max + z2SubBits n_max = z2BucketBits n_max`. -/
theorem facBits_add_z2SubBits_eq {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    SuccinctWhp.bWhp n_max + z2SubBits n_max = z2BucketBits n_max := by
  have h640 := bCharWhp_ge_mul_ell hth
  unfold SuccinctWhp.bWhp SuccinctWhp.bCharWhp z2SubBits z2BucketBits at *
  omega

private theorem pow_six_le_two_pow : ∀ n : ℕ, 30 ≤ n → n ^ 6 ≤ 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h1 : 6 * m + 1 ≤ m ^ 2 := by nlinarith
    have h2 : 16 * m ^ 2 ≤ m ^ 3 := by nlinarith
    have h3 : 21 * m ^ 3 ≤ m ^ 4 := by nlinarith
    have h4 : 16 * m ^ 4 ≤ m ^ 5 := by nlinarith
    have h5 : 7 * m ^ 5 ≤ m ^ 6 := by nlinarith
    calc (m + 1) ^ 6 =
          m ^ 6 + 6 * m ^ 5 + 15 * m ^ 4 + 20 * m ^ 3 + 15 * m ^ 2 + 6 * m + 1 := by ring
      _ ≤ 2 * m ^ 6 := by linarith
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Above `kickThreshold c`, the static Zone-2 table cell and bit footprints fit inside `n_max`. -/
theorem z2StaticBits_le_nMax {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    numZ2Buckets n_max * z2TableCells n_max ≤ n_max ∧
      numZ2Buckets n_max * z2TableCells n_max * (Nat.log 2 n_max + 2) ≤ n_max := by
  have hn0 : n_max ≠ 0 := ((Nat.two_pow_pos _).trans_le hth).ne'
  have hell := sixtyFive_le_logLogFactor hth
  have h640 := bCharWhp_ge_mul_ell hth
  have hm_le_L := SuccinctWhp.log_le_scaleWhp n_max
  have hL_ge := le_slabScale_of_kickThreshold hth
  let ell := Dynamic.logLogFactor n_max
  let L := slabScale n_max
  have hz2_L2 : numZ2Buckets n_max * L ^ 2 ≤ 4 * n_max := by
    have hpow : numZ2Buckets n_max * L ^ 2 = 4 * 2 ^ Nat.log 2 n_max := by
      unfold SuccinctWhp.bCharWhp at h640
      dsimp only [L]
      unfold numZ2Buckets z2BucketBits slabScale
      rw [← Nat.pow_mul, Nat.mul_comm ell 2, ← Nat.pow_add,
        show Nat.log 2 n_max - 2 * ell + 2 + 2 * ell = 2 + Nat.log 2 n_max by omega,
        Nat.pow_add]
    rw [hpow]
    exact Nat.mul_le_mul_left 4 (Nat.pow_log_le_self 2 hn0)
  have hcells_le : z2TableCells n_max ≤ 4000 * ell ^ 3 :=
    calc z2TableCells n_max ≤ 32 * (bktCapKick n_max + 1) ^ 3 :=
          (bktTableCells_bounds (by
            unfold bktCapKick
            omega)).2
      _ ≤ 32 * (5 * ell) ^ 3 :=
          Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (by
            unfold bktCapKick
            omega) 3)
      _ = 4000 * ell ^ 3 := by ring
  have htail : 4 * (z2TableCells n_max * (Nat.log 2 n_max + 2)) ≤ L ^ 2 := by
    have hell65 : 65 ≤ ell := hell
    have hell3 : 32000 ≤ ell ^ 3 :=
      (by norm_num : 32000 ≤ 65 ^ 3).trans (Nat.pow_le_pow_left hell65 3)
    have h32k : 32000 * ell ^ 3 ≤ L :=
      (calc 32000 * ell ^ 3 ≤ ell ^ 3 * ell ^ 3 := Nat.mul_le_mul_right _ hell3
        _ = ell ^ 6 := by ring).trans (pow_six_le_two_pow ell (by omega))
    calc 4 * (z2TableCells n_max * (Nat.log 2 n_max + 2))
        ≤ 4 * ((4000 * ell ^ 3) * (L + 2)) :=
          Nat.mul_le_mul_left 4 (Nat.mul_le_mul hcells_le (Nat.add_le_add_right hm_le_L 2))
      _ = (16000 * ell ^ 3) * (L + 2) := by ring
      _ ≤ (16000 * ell ^ 3) * (2 * L) := Nat.mul_le_mul_left _ (by omega)
      _ = (32000 * ell ^ 3) * L := by ring
      _ ≤ L * L := Nat.mul_le_mul_right L h32k
      _ = L ^ 2 := by ring
  have h2 : numZ2Buckets n_max * z2TableCells n_max * (Nat.log 2 n_max + 2) ≤ n_max := by
    have hmul : 4 * (numZ2Buckets n_max * z2TableCells n_max * (Nat.log 2 n_max + 2)) ≤
        4 * n_max :=
      calc 4 * (numZ2Buckets n_max * z2TableCells n_max * (Nat.log 2 n_max + 2))
          = numZ2Buckets n_max * (4 * (z2TableCells n_max * (Nat.log 2 n_max + 2))) := by ring
        _ ≤ numZ2Buckets n_max * L ^ 2 := Nat.mul_le_mul_left _ htail
        _ ≤ 4 * n_max := hz2_L2
    omega
  exact ⟨(Nat.le_mul_of_pos_right _ (by omega : 1 ≤ Nat.log 2 n_max + 2)).trans h2, h2⟩

/-! ## Section 2: Coordinate updates on `KickSeedPrefix` and `GoodSeedAt` -/

/-- Updating coordinate `j : Fin 32` of `θ : KickSeedPrefix c U n_max 32` with `s`. -/
@[expose] def updateSeedAt {c U n_max : ℕ} (j : Fin 32) (θ : KickSeedPrefix c U n_max 32)
    (s : SingleKickSeed c U n_max) : KickSeedPrefix c U n_max 32 :=
  Function.update θ j s

@[simp] theorem updateSeedAt_self {c U n_max : ℕ} (j : Fin 32)
    (θ : KickSeedPrefix c U n_max 32) (s : SingleKickSeed c U n_max) :
    updateSeedAt j θ s j = s := by
  simp [updateSeedAt]

theorem updateSeedAt_ne {c U n_max : ℕ} {i j : Fin 32} (hij : i ≠ j)
    (θ : KickSeedPrefix c U n_max 32) (s : SingleKickSeed c U n_max) :
    updateSeedAt j θ s i = θ i := by
  simp [updateSeedAt, hij]

theorem updateSeedAt_idem {c U n_max : ℕ} (j : Fin 32) (θ : KickSeedPrefix c U n_max 32)
    (s₁ s₂ : SingleKickSeed c U n_max) :
    updateSeedAt j (updateSeedAt j θ s₁) s₂ = updateSeedAt j θ s₂ := by
  simp [updateSeedAt]

private def seedPrefix_splitEquiv {c U n_max : ℕ} (j : Fin 32) :
    KickSeedPrefix c U n_max 32 ≃
      ({i : Fin 32 // i ≠ j} → SingleKickSeed c U n_max) × SingleKickSeed c U n_max :=
  let e1 := Equiv.piEquivPiSubtypeProd (fun i : Fin 32 => i = j)
    (fun _ => SingleKickSeed c U n_max)
  let eSing : ({i : Fin 32 // i = j} → SingleKickSeed c U n_max) ≃ SingleKickSeed c U n_max :=
    { toFun := fun g => g ⟨j, rfl⟩
      invFun := fun s _ => s
      left_inv := fun g => by
        funext ⟨i, hi⟩
        subst hi
        rfl
      right_inv := fun _ => rfl }
  (e1.trans (Equiv.prodCongr eSing (Equiv.refl _))).trans (Equiv.prodComm _ _)

private theorem seedPrefix_splitEquiv_symm {c U n_max : ℕ} (j : Fin 32)
    (rest : {i : Fin 32 // i ≠ j} → SingleKickSeed c U n_max) (s : SingleKickSeed c U n_max) :
    (seedPrefix_splitEquiv (c := c) (U := U) (n_max := n_max) j).symm (rest, s) =
      updateSeedAt j
        ((seedPrefix_splitEquiv (c := c) (U := U) (n_max := n_max) j).symm
          (rest, Classical.arbitrary _))
        s := by
  funext i
  by_cases hi : i = j
  · subst hi
    simp [seedPrefix_splitEquiv, updateSeedAt, Function.update]
  · simp [seedPrefix_splitEquiv, updateSeedAt, Function.update, hi]

private theorem toOuterMeasure_split_seedAt {c U n_max : ℕ} (j : Fin 32)
    (E : Set (KickSeedPrefix c U n_max 32)) {q : ℝ≥0∞}
    (hfib : ∀ θ₀ : KickSeedPrefix c U n_max 32,
      (PMF.uniformOfFintype (SingleKickSeed c U n_max)).toOuterMeasure
        {s | updateSeedAt j θ₀ s ∈ E} ≤ q) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure E ≤ q := by
  classical
  let eSplit := seedPrefix_splitEquiv (c := c) (U := U) (n_max := n_max) j
  let s₀ : SingleKickSeed c U n_max := Classical.arbitrary _
  rw [← PMF.uniformOfFintype_map_equiv eSplit.symm, ← PMF.uniformOfFintype_prod,
    PMF.toOuterMeasure_map_apply]
  refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun rest => ?_
  rw [PMF.toOuterMeasure_map_apply]
  have hset : Prod.mk rest ⁻¹' (eSplit.symm ⁻¹' E) =
      {s | updateSeedAt j (eSplit.symm (rest, s₀)) s ∈ E} :=
    Set.ext fun s => by
      change eSplit.symm (rest, s) ∈ E ↔ updateSeedAt j (eSplit.symm (rest, s₀)) s ∈ E
      rw [seedPrefix_splitEquiv_symm j rest s]
  rw [hset]
  exact hfib (eSplit.symm (rest, s₀))

private theorem expect_split_seedAt {c U n_max : ℕ} (j : Fin 32)
    (f : KickSeedPrefix c U n_max 32 → ℝ) {B : ℝ}
    (hfib : ∀ θ₀ : KickSeedPrefix c U n_max 32,
      𝔼 s : SingleKickSeed c U n_max, f (updateSeedAt j θ₀ s) ≤ B) :
    𝔼 θ : KickSeedPrefix c U n_max 32, f θ ≤ B := by
  classical
  let eSplit := seedPrefix_splitEquiv (c := c) (U := U) (n_max := n_max) j
  let s₀ : SingleKickSeed c U n_max := Classical.arbitrary _
  rw [Fintype.expect_equiv eSplit _ (fun q => f (eSplit.symm q))
      (fun θ => by simp only [Equiv.symm_apply_apply]),
    Fintype.expect_prod_type]
  refine (Finset.expect_le_expect fun rest _ => ?_).trans_eq (Fintype.expect_const B)
  have hpt : (𝔼 s : SingleKickSeed c U n_max, f (eSplit.symm (rest, s))) =
      𝔼 s : SingleKickSeed c U n_max, f (updateSeedAt j (eSplit.symm (rest, s₀)) s) :=
    Finset.expect_congr rfl fun s _ => by rw [seedPrefix_splitEquiv_symm j rest s]
  rw [hpt]
  exact hfib (eSplit.symm (rest, s₀))

private theorem map_idx_uniformOfFintype_kickSeedPrefix (c U n_max : ℕ) (j : Fin 32) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).map (fun θ => θ j) =
      PMF.uniformOfFintype (SingleKickSeed c U n_max) := by
  classical
  let emb : Fin 1 ↪ Fin 32 := ⟨fun _ => j, fun _ _ _ => Subsingleton.elim _ _⟩
  let e : (Fin 1 → SingleKickSeed c U n_max) ≃ SingleKickSeed c U n_max :=
    { toFun := fun g => g 0
      invFun := fun s _ => s
      left_inv := fun g => funext fun i => by
        fin_cases i
        rfl
      right_inv := fun _ => rfl }
  have hcomp : (fun θ : KickSeedPrefix c U n_max 32 => θ j) = e ∘ (fun θ k => θ (emb k)) := rfl
  rw [hcomp, ← PMF.map_comp,
    Cslib.Probability.PMF.uniformOfFintype_pi_map_comp_embedding emb,
    PMF.uniformOfFintype_map_equiv e]

/-- `encodeKey` is independent of any seed coordinate `24 ≤ j.val`. -/
theorem encodeKey_updateSeedAt_eq {c U n_max : ℕ} {j : Fin 32} (h24 : 24 ≤ j.val)
    (θ : KickSeedPrefix c U n_max 32) (s : SingleKickSeed c U n_max) (u : Fin U) :
    encodeKey c U n_max (updateSeedAt j θ s) u = encodeKey c U n_max θ u := by
  have hsingle (i : Fin 32) (hi : i.val < 24) (salt xWord sOut : ℕ) :
      evalSingleSeed c U n_max i (updateSeedAt j θ s) salt xWord sOut =
        evalSingleSeed c U n_max i θ salt xWord sOut := by
    have hij : i ≠ j := fun h => by
      have hv := congrArg Fin.val h
      omega
    unfold evalSingleSeed
    rw [updateSeedAt_ne hij θ s]
  have hfac (x : ℕ) :
      evalFacSeed c U n_max (updateSeedAt j θ s) x = evalFacSeed c U n_max θ x := by
    have h0j : (0 : Fin 32) ≠ j := fun h => by
      have hv := congrArg Fin.val h
      omega
    unfold evalFacSeed
    rw [updateSeedAt_ne h0j θ s]
  have hnr (pfx : ℕ) :
      intraNREquiv c U n_max (updateSeedAt j θ s) pfx = intraNREquiv c U n_max θ pfx := by
    unfold intraNREquiv
    refine congrArg (nrComposedEquiv (cubbyExp n_max) 7) (funext fun r => ?_)
    have hr := r.isLt
    have hmk : ∀ a b : NRBlockFuncs (cubbyExp n_max),
        a.f₀ = b.f₀ → a.f₁ = b.f₁ → a.f₂ = b.f₂ → a = b := by
      rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h0 h1 h2
      cases h0
      cases h1
      cases h2
      rfl
    refine hmk _ _
      (funext fun lo => Fin.ext (hsingle ⟨3 + 3 * r.val, by omega⟩ (by
        dsimp only
        omega) 0 _ _))
      (funext fun hi => Fin.ext (hsingle ⟨3 + 3 * r.val + 1, by omega⟩ (by
        dsimp only
        omega) 0 _ _))
      (funext fun lo => Fin.ext (hsingle ⟨3 + 3 * r.val + 2, by omega⟩ (by
        dsimp only
        omega) 0 _ _))
  unfold encodeKey
  dsimp only
  simp only [hfac, hsingle 1 (by decide), hsingle 2 (by decide), hnr]

/-- `GoodTop` predicate at seed coordinate `idx : Fin 32` for `KickSeedPrefix c U n_max 32`. -/
@[expose] def GoodSeedAt {c U n_max : ℕ} (idx : Fin 32)
    (W : Finset (Fin (2 ^ SuccinctWhp.w0Whp U))) (θ : KickSeedPrefix c U n_max 32) : Prop :=
  BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
    (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
    (kIndepKick n_max) W (θ idx).alpha (θ idx).top

/-- Single-seed `GoodTop` failure bound on any `W` with `#W ≤ 8 * n_max`. -/
theorem toOuterMeasure_not_goodSeedAt_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (idx : Fin 32) (W : Finset (Fin (2 ^ SuccinctWhp.w0Whp U))) (hW : #W ≤ 8 * n_max) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | ¬ GoodSeedAt idx W θ} ≤ 1 / (256 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4)) := by
  have hproj :
      (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
        {θ | ¬ GoodSeedAt idx W θ} =
      (PMF.uniformOfFintype (SingleKickSeed c U n_max)).toOuterMeasure
        {s | ¬ BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (kIndepKick n_max) W s.alpha s.top} := by
    rw [← map_idx_uniformOfFintype_kickSeedPrefix c U n_max idx, PMF.toOuterMeasure_map_apply]
    rfl
  rw [hproj]
  refine (toOuterMeasure_not_goodTop_single_le hth W hW).trans_eq ?_
  push_cast
  rfl

/-! ## Section 3: Zone-2 hashing, bucket overflow, `z2CubeSum`, and Zone-1 `z2CapKick` bounds -/

/-- Zone-2 directory bucket `(fac ||| (z2Sub <<< bWhp n_max)) % numZ2Buckets n_max` for `u`. -/
@[expose] def z2BucketOf (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (u : Fin U) :
    Fin (numZ2Buckets n_max) :=
  let sub := z2HashOf c U n_max θ u &&& (2 ^ z2SubBits n_max - 1)
  ⟨((encodeKey c U n_max θ u).fac ||| (sub <<< SuccinctWhp.bWhp n_max)) % numZ2Buckets n_max,
    Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- `z2BucketOf` is independent of any seed coordinate `j ∉ {0, 24}`. -/
theorem z2BucketOf_updateSeedAt_eq {c U n_max : ℕ} {j : Fin 32} (hj0 : j ≠ 0) (hj24 : j ≠ 24)
    (θ : KickSeedPrefix c U n_max 32) (s : SingleKickSeed c U n_max) (u : Fin U) :
    z2BucketOf c U n_max (updateSeedAt j θ s) u = z2BucketOf c U n_max θ u := by
  apply Fin.ext
  unfold z2BucketOf z2HashOf evalSingleSeed encodeKey evalFacSeed
  dsimp only
  rw [updateSeedAt_ne hj24.symm θ s, updateSeedAt_ne hj0.symm θ s]

/-- Load of static Zone-2 directory bucket `b` in `Z2_set`. -/
@[expose] def z2Load (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32)
    (Z2_set : Finset (Fin U)) (b : Fin (numZ2Buckets n_max)) : ℕ :=
  #{u ∈ Z2_set | z2BucketOf c U n_max θ u = b}

/-- Total `bktTableCells` allocated across all multi-item Zone-2 buckets (`2 ≤ z2Load`). -/
@[expose] def z2CubeSum (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32)
    (Z2_set : Finset (Fin U)) : ℕ :=
  ∑ b : Fin (numZ2Buckets n_max),
    if 2 ≤ z2Load c U n_max θ Z2_set b then bktTableCells (z2Load c U n_max θ Z2_set b) else 0

private theorem z2Pair_pack_lt {c n_max f sb : ℕ} (hth : kickThreshold c ≤ n_max)
    (hf : f < SuccinctWhp.numBucketsWhp n_max) (hsb : sb < 2 ^ z2SubBits n_max) :
    f ||| (sb <<< SuccinctWhp.bWhp n_max) < numZ2Buckets n_max := by
  have hf' : f < 2 ^ SuccinctWhp.bWhp n_max := hf
  rw [Nat.or_shiftLeft_eq_add_mul hf']
  have heq : numZ2Buckets n_max = 2 ^ SuccinctWhp.bWhp n_max * 2 ^ z2SubBits n_max := by
    unfold numZ2Buckets
    rw [← Nat.pow_add, facBits_add_z2SubBits_eq hth]
  rw [heq]
  nlinarith

private theorem z2Pair_pack_inj {bWhp f₁ f₂ sb₁ sb₂ : ℕ}
    (hf₁ : f₁ < 2 ^ bWhp) (hf₂ : f₂ < 2 ^ bWhp)
    (heq : f₁ ||| (sb₁ <<< bWhp) = f₂ ||| (sb₂ <<< bWhp)) :
    f₁ = f₂ ∧ sb₁ = sb₂ := by
  rw [Nat.or_shiftLeft_eq_add_mul hf₁, Nat.or_shiftLeft_eq_add_mul hf₂] at heq
  have hmod := congrArg (· % 2 ^ bWhp) heq
  have hdiv := congrArg (· / 2 ^ bWhp) heq
  rw [Nat.mul_comm (2 ^ bWhp), Nat.mul_comm (2 ^ bWhp), Nat.add_mul_mod_self_right,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hf₁, Nat.mod_eq_of_lt hf₂] at hmod
  rw [Nat.mul_comm (2 ^ bWhp), Nat.mul_comm (2 ^ bWhp),
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos bWhp),
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos bWhp),
    Nat.div_eq_of_lt hf₁, Nat.div_eq_of_lt hf₂] at hdiv
  exact ⟨hmod, by omega⟩

private def z2Pair_equiv_bucket {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (2 ^ z2SubBits n_max) ≃
      Fin (numZ2Buckets n_max) :=
  { toFun := fun ⟨f, sb⟩ =>
      ⟨f.val ||| (sb.val <<< SuccinctWhp.bWhp n_max), z2Pair_pack_lt hth f.isLt sb.isLt⟩
    invFun := fun b =>
      ⟨⟨b.val % 2 ^ SuccinctWhp.bWhp n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
       ⟨b.val / 2 ^ SuccinctWhp.bWhp n_max, by
        have hmul : numZ2Buckets n_max = 2 ^ SuccinctWhp.bWhp n_max * 2 ^ z2SubBits n_max := by
          unfold numZ2Buckets
          rw [← Nat.pow_add, facBits_add_z2SubBits_eq hth]
        exact Nat.div_lt_of_lt_mul (hmul ▸ b.isLt)⟩⟩
    left_inv := fun ⟨f, sb⟩ => Prod.ext
      (Fin.ext (by
        have hf : f.val < 2 ^ SuccinctWhp.bWhp n_max := f.isLt
        dsimp only
        rw [Nat.or_shiftLeft_eq_add_mul hf, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf]))
      (Fin.ext (by
        have hf : f.val < 2 ^ SuccinctWhp.bWhp n_max := f.isLt
        dsimp only
        rw [Nat.or_shiftLeft_eq_add_mul hf, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
          Nat.div_eq_of_lt hf, Nat.zero_add]))
    right_inv := fun b => Fin.ext (by
      dsimp only
      rw [Nat.or_shiftLeft_eq_add_mul (Nat.mod_lt b.val (Nat.two_pow_pos _)),
        Nat.add_comm, Nat.div_add_mod]) }

private theorem z2CubeSum_eq_sum_pairs {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (θ : KickSeedPrefix c U n_max 32) (Z2_set : Finset (Fin U)) :
    z2CubeSum c U n_max θ Z2_set =
      ∑ f : Fin (SuccinctWhp.numBucketsWhp n_max), ∑ sb : Fin (2 ^ z2SubBits n_max),
        let m := #{u ∈ Z2_set | (encodeKey c U n_max θ u).fac = f.val ∧
          (z2HashOf c U n_max θ u &&& (2 ^ z2SubBits n_max - 1)) = sb.val}
        if 2 ≤ m then bktTableCells m else 0 := by
  unfold z2CubeSum
  rw [Fintype.sum_equiv (z2Pair_equiv_bucket hth).symm _
      (fun p =>
        if 2 ≤ #{u ∈ Z2_set | z2BucketOf c U n_max θ u = z2Pair_equiv_bucket hth p}
        then bktTableCells #{u ∈ Z2_set | z2BucketOf c U n_max θ u = z2Pair_equiv_bucket hth p}
        else 0)
      (fun b => by
        simp only [z2Load, Equiv.apply_symm_apply]
        congr 1),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun sb _ => ?_
  have hload :
      #{u ∈ Z2_set | z2BucketOf c U n_max θ u = z2Pair_equiv_bucket hth (f, sb)} =
      #{u ∈ Z2_set | (encodeKey c U n_max θ u).fac = f.val ∧
        (z2HashOf c U n_max θ u &&& (2 ^ z2SubBits n_max - 1)) = sb.val} := by
    refine congrArg Finset.card (Finset.filter_congr fun u _ => ?_)
    have hfac_u := (valid_encodeKey hth θ u).1
    have hsub_u := Nat.and_two_pow_sub_one_lt (z2HashOf c U n_max θ u) (z2SubBits n_max)
    have hpack_u := z2Pair_pack_lt hth hfac_u hsub_u
    simp only [Fin.ext_iff, z2BucketOf, z2Pair_equiv_bucket, Equiv.coe_fn_mk,
      Nat.mod_eq_of_lt hpack_u]
    exact ⟨fun h => z2Pair_pack_inj hfac_u f.isLt h, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  rw [hload]

private theorem factorial_z2CapKick_three_ell {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    let lg := Nat.log 2 n_max
    let ell := Dynamic.logLogFactor n_max
    let h := Nat.log 2 lg / 2
    let q := h - 4
    ell ≤ Nat.log 2 lg + 2 ∧ 32 ≤ h ∧ 3 * ell ≤ 2 ^ h ∧ 2 ^ h ≤ lg / ell ∧
      18 * 2 ^ q ≤ z2CapKick c n_max := by
  have hm := log_ge_big_of_kickThreshold hth
  have hell := sixtyFive_le_logLogFactor hth
  have hn0 : n_max ≠ 0 := ((Nat.two_pow_pos _).trans_le hth).ne'
  let lg := Nat.log 2 n_max
  let ell := Dynamic.logLogFactor n_max
  let k_lg := Nat.log 2 lg
  have hk65 : 65 ≤ k_lg :=
    Nat.le_log_of_pow_le Nat.one_lt_two ((by norm_num : 2 ^ 65 ≤ 64000000000000000000).trans hm)
  have hell_le : ell ≤ k_lg + 2 := by
    dsimp only [ell, k_lg, lg]
    unfold Dynamic.logLogFactor
    have hn4 : 4 ≤ n_max := (by norm_num : 4 ≤ 2 ^ 65).trans
      ((Nat.pow_le_pow_right two_pos (by omega : 65 ≤ lg)).trans (Nat.pow_log_le_self 2 hn0))
    rw [max_eq_left hn4]
    have hcl1 : Nat.clog 2 n_max ≤ lg + 1 :=
      (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (Nat.lt_pow_succ_log_self Nat.one_lt_two n_max).le
    have hlt2 : lg < 2 ^ (k_lg + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two lg
    have hlg_lt : lg < 2 * 2 ^ k_lg := by
      calc lg < 2 ^ (k_lg + 1) := hlt2
        _ = 2 * 2 ^ k_lg := by rw [Nat.pow_succ, Nat.mul_comm]
    refine (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr ?_
    calc Nat.clog 2 n_max ≤ lg + 1 := hcl1
      _ ≤ 2 * 2 ^ k_lg := hlg_lt
      _ = 2 ^ (k_lg + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ 2 ^ (k_lg + 2) := Nat.pow_le_pow_right two_pos (by omega)
  let h := k_lg / 2
  let q := h - 4
  have hh32 : 32 ≤ h := Nat.le_div_iff_mul_le (by decide) |>.mpr (by omega)
  have h3e_le : 3 * ell ≤ 2 ^ h := by
    have hp4 := @Nat.lt_two_pow_self q
    have h9 : 3 * ell ≤ 16 * q := by omega
    calc 3 * ell ≤ 16 * q := h9
      _ ≤ 2 ^ 4 * 2 ^ q := Nat.mul_le_mul_left 16 hp4.le
      _ = 2 ^ h := by rw [← Nat.pow_add, show 4 + q = h by omega]
  have hdiv_ge : 2 ^ h ≤ lg / ell := by
    have hmul : ell * 2 ^ h ≤ lg :=
      calc ell * 2 ^ h ≤ (3 * ell) * 2 ^ h := Nat.mul_le_mul_right _ (by omega)
        _ ≤ 2 ^ h * 2 ^ h := Nat.mul_le_mul_right _ h3e_le
        _ = 2 ^ (2 * h) := by rw [← Nat.pow_add, Nat.two_mul]
        _ ≤ 2 ^ k_lg := Nat.pow_le_pow_right two_pos (by
          dsimp only [h]
          omega)
        _ ≤ lg := Nat.pow_log_le_self 2 (by omega)
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by
      rw [Nat.mul_comm]
      exact hmul)
  have h18_le : 18 * 2 ^ q ≤ z2CapKick c n_max := by
    have h2q : 16 * 2 ^ q = 2 ^ h := by
      rw [show (16 : ℕ) = 2 ^ 4 by decide, ← Nat.pow_add]
      congr 1
      dsimp only [q]
      omega
    have h2h : 2 * 2 ^ h ≤ z2CapKick c n_max := by
      have : 1 ≤ SuccinctWhp.cEff c + 7 := by omega
      unfold z2CapKick
      nlinarith
    nlinarith
  exact ⟨hell_le, hh32, h3e_le, hdiv_ge, h18_le⟩

private theorem factorial_z2CapKick_exp_ge {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    let lg := Nat.log 2 n_max
    let q := Nat.log 2 lg / 2 - 4
    18 * 2 ^ q ≤ z2CapKick c n_max ∧
      9 + (SuccinctWhp.cEff c + 5) * (lg + 1) ≤ q * z2CapKick c n_max := by
  have hm := log_ge_big_of_kickThreshold hth
  have hell := sixtyFive_le_logLogFactor hth
  let lg := Nat.log 2 n_max
  let ell := Dynamic.logLogFactor n_max
  let k_lg := Nat.log 2 lg
  let h := k_lg / 2
  let q := h - 4
  obtain ⟨hell_le, hh32, _, _, h18_le⟩ := factorial_z2CapKick_three_ell hth
  have hlg_pow : 2 ^ 65 ≤ lg := (by norm_num : 2 ^ 65 ≤ 64000000000000000000).trans hm
  have hk65 : 65 ≤ k_lg := Nat.le_log_of_pow_le Nat.one_lt_two hlg_pow
  have hlg_div : lg + 1 ≤ ell * (lg / ell + 4) := by
    have hrem := Nat.div_add_mod lg ell
    have hmod := Nat.mod_lt lg (by omega : 0 < ell)
    nlinarith
  have hq4 : 45 + (k_lg + 2) ≤ 4 * q := by
    have h2h : k_lg ≤ 2 * h + 1 := by
      dsimp only [h]
      omega
    have hh32' : 32 ≤ h := hh32
    dsimp only [q]
    omega
  have hlg_el : lg + 1 ≤ (k_lg + 2) * (lg / ell + 4) :=
    hlg_div.trans (Nat.mul_le_mul_right _ hell_le)
  have hr_eq : q * z2CapKick c n_max = (4 * q) * (SuccinctWhp.cEff c + 7) * (lg / ell + 4) := by
    unfold z2CapKick
    ring
  refine ⟨h18_le, ?_⟩
  rw [hr_eq]
  have hc7 : 1 ≤ SuccinctWhp.cEff c + 7 := by omega
  have hpos : 1 ≤ lg / ell + 4 := (by omega : 1 ≤ 4).trans (Nat.le_add_left 4 _)
  have hc5 : 9 + (SuccinctWhp.cEff c + 5) * (lg + 1) ≤
      (45 + (k_lg + 2)) * (SuccinctWhp.cEff c + 7) * (lg / ell + 4) := by
    have h1 : 9 ≤ 45 * (SuccinctWhp.cEff c + 7) * (lg / ell + 4) := by nlinarith
    have h2 : (SuccinctWhp.cEff c + 5) * (lg + 1) ≤
        (k_lg + 2) * (SuccinctWhp.cEff c + 7) * (lg / ell + 4) :=
      calc (SuccinctWhp.cEff c + 5) * (lg + 1)
          ≤ (SuccinctWhp.cEff c + 7) * ((k_lg + 2) * (lg / ell + 4)) :=
            Nat.mul_le_mul (by omega) hlg_el
        _ = (k_lg + 2) * (SuccinctWhp.cEff c + 7) * (lg / ell + 4) := by ring
    linarith
  exact hc5.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hq4))

private theorem pow_mul_le_factorial {q r : ℕ} (h18 : 18 * 2 ^ q ≤ r) :
    6 ^ r * 2 ^ (q * r) ≤ r.factorial := by
  have h1 : (6 * 2 ^ q) ^ r * 3 ^ r ≤ 3 ^ r * r.factorial :=
    calc (6 * 2 ^ q) ^ r * 3 ^ r = ((6 * 2 ^ q) * 3) ^ r := (Nat.mul_pow _ 3 r).symm
      _ = (18 * 2 ^ q) ^ r := by ring_nf
      _ ≤ r ^ r := Nat.pow_le_pow_left h18 r
      _ ≤ 3 ^ r * r.factorial := Nat.pow_self_le_three_pow_mul_factorial r
  have h2 : (6 * 2 ^ q) ^ r ≤ r.factorial :=
    Nat.le_of_mul_le_mul_right (h1.trans_eq (Nat.mul_comm _ _)) (pow_pos (by decide) r)
  rwa [Nat.mul_pow, ← Nat.pow_mul] at h2

private theorem factorial_z2CapKick_ge {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    512 * 6 ^ z2CapKick c n_max * n_max ^ (SuccinctWhp.cEff c + 5) ≤
      (z2CapKick c n_max).factorial := by
  obtain ⟨h18_le, hexp_ge⟩ := factorial_z2CapKick_exp_ge hth
  let lg := Nat.log 2 n_max
  let q := Nat.log 2 lg / 2 - 4
  let r := z2CapKick c n_max
  have hr_fac : 6 ^ r * 2 ^ (q * r) ≤ r.factorial := pow_mul_le_factorial h18_le
  have hn_lt : n_max ≤ 2 ^ (lg + 1) := (Nat.lt_pow_succ_log_self Nat.one_lt_two n_max).le
  have h512 : 512 * n_max ^ (SuccinctWhp.cEff c + 5) ≤ 2 ^ (q * r) :=
    calc 512 * n_max ^ (SuccinctWhp.cEff c + 5)
        ≤ 2 ^ 9 * (2 ^ (lg + 1)) ^ (SuccinctWhp.cEff c + 5) :=
          Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hn_lt _)
      _ = 2 ^ (9 + (SuccinctWhp.cEff c + 5) * (lg + 1)) := by
          rw [← Nat.pow_mul, Nat.mul_comm (lg + 1), ← Nat.pow_add]
      _ ≤ 2 ^ (q * r) := Nat.pow_le_pow_right two_pos hexp_ge
  exact ((by ring : 512 * 6 ^ r * n_max ^ (SuccinctWhp.cEff c + 5) =
      6 ^ r * (512 * n_max ^ (SuccinctWhp.cEff c + 5))).le.trans
    (Nat.mul_le_mul_left (6 ^ r) h512)).trans hr_fac

private theorem evalSalted_goodTop_kWise {c U n_max kDeg : ℕ}
    (hth : kickThreshold c ≤ n_max) (hk : kDeg ≤ kIndepKick n_max)
    (W : Finset (Fin (2 ^ SuccinctWhp.w0Whp U)))
    {α : Fin (2 ^ (SuccinctWhp.w0Whp U - 1))}
    {t1 : DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max)}
    (hp : BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (kIndepKick n_max) W α t1) :
    IsKWiseIndependentHash kDeg
      (fun (t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max))
        (p : Fin (2 ^ SuccinctWhp.bCharWhp n_max) × W) =>
        BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (α, (t1, t2))
          (p.1, p.2.val)) := by
  have hcov_in : min (SuccinctWhp.w0Whp U) (redBitsKick c n_max) ≤
      cTabKick c * SuccinctWhp.bCharWhp n_max :=
    (min_le_right _ _).trans (redBitsKick_le_cTab_mul_bChar hth)
  exact BitPackedDoubleTabulation.isKWiseIndependentHash_evalSalted_of_goodTop
    (M_out := SuccinctWhp.bCharWhp n_max) (s_max := 2 ^ SuccinctWhp.bCharWhp n_max) le_rfl
    hcov_in ⟨hp.1, hp.2.mono hk⟩

private theorem expect_boole_eq_fin {SB : ℕ} (hSB : 0 < SB) (sb : Fin SB) :
    (𝔼 y : Fin SB, if y = sb then (1 : ℝ) else 0) = (1 : ℝ) / SB := by
  have : Nonempty (Fin SB) := ⟨⟨0, hSB⟩⟩
  rw [Fintype.expect_boole, Finset.dens_eq_card_div_card, Fintype.card_fin]
  have hcard1 : #{y : Fin SB | y = sb} = 1 :=
    Finset.card_eq_one.mpr ⟨sb, Finset.ext fun y =>
      ⟨fun h => Finset.mem_singleton.mpr (Finset.mem_filter.mp h).2,
       fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton.mp h⟩⟩⟩
  rw [hcard1, Nat.cast_one, NNRat.cast_div, NNRat.cast_one, NNRat.cast_natCast]

private theorem z2Overflow_per_dens_le {Bot₂₄ : Type*} [Fintype Bot₂₄] {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (Z2_set : Finset (Fin U))
    (facFn : Fin U → Fin (SuccinctWhp.numBucketsWhp n_max))
    (hfac_le : ∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
      #{u ∈ Z2_set | facFn u = f} ≤ 4 * (slabScale n_max) ^ 10)
    (H : Bot₂₄ → Z2_set → Fin (2 ^ z2SubBits n_max))
    (hh_ind : IsKWiseIndependentHash (z2CapKick c n_max) H)
    (fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (2 ^ z2SubBits n_max)) :
    (dens ({t : Bot₂₄ | z2CapKick c n_max <
        #{u ∈ Z2_set.attach | facFn u.val = fc.1 ∧ H t u = fc.2}} : Finset Bot₂₄) : ℝ) ≤
      1 / (2 * (n_max : ℝ) * (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4))) := by
  classical
  have : Nonempty Bot₂₄ := hh_ind.nonempty
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  let SB := 2 ^ z2SubBits n_max
  let r := z2CapKick c n_max
  have hSB_pos : 0 < SB := Nat.two_pow_pos _
  have hSB_eq : SB = 4 * (slabScale n_max) ^ 10 := by
    dsimp only [SB]
    unfold z2SubBits slabScale
    rw [Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm 10]
    ring
  let R := Z2_set.attach.filter fun u => facFn u.val = fc.1
  have hmean : ∑ _u ∈ R, (𝔼 y : Fin SB, if y = fc.2 then (1 : ℝ) else 0) ≤ 1 := by
    have hp : ∀ _u ∈ R, (𝔼 y : Fin SB, if y = fc.2 then (1 : ℝ) else 0) = (1 : ℝ) / SB :=
      fun _ _ => expect_boole_eq_fin hSB_pos fc.2
    have hcardR : #R ≤ 4 * (slabScale n_max) ^ 10 :=
      (Finset.card_le_card_of_injOn Subtype.val
        (fun u hu => Finset.mem_filter.mpr ⟨u.property, (Finset.mem_filter.mp hu).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)).trans (hfac_le fc.1)
    rw [Finset.sum_congr rfl hp, Finset.sum_const, nsmul_eq_mul, mul_one_div,
      div_le_one (Nat.cast_pos.mpr hSB_pos), hSB_eq]
    exact_mod_cast hcardR
  have hhit := dens_card_hit_ge_le hh_ind R (fun _ y => y = fc.2) hmean
  have hsub : ({t : Bot₂₄ | r < #{u ∈ Z2_set.attach | facFn u.val = fc.1 ∧ H t u = fc.2}} :
      Finset Bot₂₄) ⊆ ({t : Bot₂₄ | r ≤ #{u ∈ R | H t u = fc.2}} : Finset Bot₂₄) := by
    intro t ht
    rw [Finset.mem_filter] at ht ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have heq : {u ∈ R | H t u = fc.2} =
        {u ∈ Z2_set.attach | facFn u.val = fc.1 ∧ H t u = fc.2} := by
      ext u
      simp [R, Finset.mem_filter]
    rw [heq]
    omega
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hdens : (dens ({t : Bot₂₄ | r < #{u ∈ Z2_set.attach |
      facFn u.val = fc.1 ∧ H t u = fc.2}} : Finset Bot₂₄) : ℝ) ≤ 1 / (r.factorial : ℝ) :=
    ((NNRat.cast_le (K := ℝ)).mpr (Finset.dens_le_dens hsub)).trans
      ((le_div_iff₀' hfac_pos).mpr (hhit.trans (by rw [one_pow])))
  have hden_pos : (0 : ℝ) < 2 * (n_max : ℝ) * (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
    positivity
  have hnat : 2 * n_max * (256 * n_max ^ (SuccinctWhp.cEff c + 4)) ≤ r.factorial := by
    have h1 : (1 : ℕ) ≤ 6 ^ r := Nat.one_le_pow _ _ (by decide)
    calc 2 * n_max * (256 * n_max ^ (SuccinctWhp.cEff c + 4))
        = 512 * 1 * n_max ^ (SuccinctWhp.cEff c + 5) := by ring
      _ ≤ 512 * 6 ^ r * n_max ^ (SuccinctWhp.cEff c + 5) := by gcongr
      _ ≤ r.factorial := factorial_z2CapKick_ge hth
  exact hdens.trans (one_div_le_one_div_of_le hden_pos (by exact_mod_cast hnat))

private theorem z2Overflow_bot_dens_le {Bot₂₄ : Type*} [Fintype Bot₂₄] {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (Z2_set : Finset (Fin U))
    (facFn : Fin U → Fin (SuccinctWhp.numBucketsWhp n_max))
    (hfac_le : ∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
      #{u ∈ Z2_set | facFn u = f} ≤ 4 * (slabScale n_max) ^ 10)
    (H : Bot₂₄ → Z2_set → Fin (2 ^ z2SubBits n_max))
    (hh_ind : IsKWiseIndependentHash (z2CapKick c n_max) H) :
    (dens ({t : Bot₂₄ | ¬ ∀ (f : Fin (SuccinctWhp.numBucketsWhp n_max))
      (sb : Fin (2 ^ z2SubBits n_max)),
      #{u ∈ Z2_set.attach | facFn u.val = f ∧ H t u = sb} ≤ z2CapKick c n_max} :
      Finset Bot₂₄) : ℝ) ≤
      1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
  classical
  have : Nonempty Bot₂₄ := hh_ind.nonempty
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  let F := SuccinctWhp.numBucketsWhp n_max
  let SB := 2 ^ z2SubBits n_max
  have hFSB_le : F * SB ≤ 2 * n_max := by
    have heq : F * SB = numZ2Buckets n_max := by
      dsimp only [F, SB]
      unfold SuccinctWhp.numBucketsWhp numZ2Buckets
      rw [← Nat.pow_add, facBits_add_z2SubBits_eq hth]
    rw [heq]
    exact numZ2Buckets_le_two_mul hth
  have hbi_sub : ({t : Bot₂₄ | ¬ ∀ (f : Fin F) (sb : Fin SB),
      #{u ∈ Z2_set.attach | facFn u.val = f ∧ H t u = sb} ≤ z2CapKick c n_max} : Finset Bot₂₄) ⊆
      (Finset.univ : Finset (Fin F × Fin SB)).biUnion fun fc =>
        {t : Bot₂₄ | z2CapKick c n_max <
          #{u ∈ Z2_set.attach | facFn u.val = fc.1 ∧ H t u = fc.2}} := by
    intro t ht
    rw [Finset.mem_filter] at ht
    push Not at ht
    obtain ⟨f, sb, hgt⟩ := ht.2
    exact Finset.mem_biUnion.mpr ⟨(f, sb), Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩
  calc (dens _ : ℝ)
      ≤ (((Finset.univ : Finset (Fin F × Fin SB)).biUnion _).dens : ℝ) :=
        (NNRat.cast_le (K := ℝ)).mpr (Finset.dens_le_dens hbi_sub)
    _ ≤ ∑ fc : Fin F × Fin SB, (dens ({t : Bot₂₄ | z2CapKick c n_max <
        #{u ∈ Z2_set.attach | facFn u.val = fc.1 ∧ H t u = fc.2}} : Finset Bot₂₄) : ℝ) :=
        ((NNRat.cast_le (K := ℝ)).mpr Finset.dens_biUnion_le).trans_eq (NNRat.cast_sum _ _)
    _ ≤ ∑ _fc : Fin F × Fin SB,
          (1 / (2 * (n_max : ℝ) * (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)))) :=
        Finset.sum_le_sum fun fc _ => z2Overflow_per_dens_le hth Z2_set facFn hfac_le H hh_ind fc
    _ = ((F * SB : ℕ) : ℝ) *
          (1 / (2 * (n_max : ℝ) * (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    _ ≤ (2 * (n_max : ℝ)) *
          (1 / (2 * (n_max : ℝ) * (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hFSB_le) (by positivity)
    _ = 1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
        have hn_ne : (n_max : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        field_simp [hn_ne]

private def toW0 {U : ℕ} (u : Fin U) : Fin (2 ^ SuccinctWhp.w0Whp U) :=
  ⟨u.val, (u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)).trans_le
    (Nat.pow_le_pow_right two_pos (le_max_right 1 _))⟩

private theorem toW0_lt {U : ℕ} (u : Fin U) : u.val < 2 ^ SuccinctWhp.w0Whp U :=
  (toW0 u).isLt

private theorem z2_seed_bits_cond {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    3 < 2 ^ SuccinctWhp.bCharWhp n_max ∧ z2SubBits n_max ≤ SuccinctWhp.bCharWhp n_max := by
  have hell := sixtyFive_le_logLogFactor hth
  have h640 := bCharWhp_ge_mul_ell hth
  have hs3 : 3 < 2 ^ SuccinctWhp.bCharWhp n_max :=
    lt_of_lt_of_le (by decide : 3 < 2 ^ 4) (Nat.pow_le_pow_right two_pos (by omega))
  have hsub_le_b : z2SubBits n_max ≤ SuccinctWhp.bCharWhp n_max := by
    unfold z2SubBits
    omega
  exact ⟨hs3, hsub_le_b⟩

private theorem toOuterMeasure_seed24_of_bot_dens_le {c U n_max kDeg : ℕ}
    (hth : kickThreshold c ≤ n_max) (hk : kDeg ≤ kIndepKick n_max)
    (θ₀ : KickSeedPrefix c U n_max 32) (Z2_set : Finset (Fin U)) (hZ2 : #Z2_set ≤ 2 * n_max)
    (Bad24 : ({x : Fin (2 ^ SuccinctWhp.w0Whp U) // x ∈ Z2_set.image toW0} →
      Fin (2 ^ z2SubBits n_max)) → Prop)
    [DecidablePred Bad24]
    (hbot : ∀ {Bot₂₄ : Type} [Fintype Bot₂₄]
      (H : Bot₂₄ → {x : Fin (2 ^ SuccinctWhp.w0Whp U) // x ∈ Z2_set.image toW0} →
        Fin (2 ^ z2SubBits n_max)),
      IsKWiseIndependentHash kDeg H →
      (dens ({t2 : Bot₂₄ | Bad24 (H t2)} : Finset Bot₂₄) : ℝ) ≤
        1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4))) :
    (PMF.uniformOfFintype (SingleKickSeed c U n_max)).toOuterMeasure
      {s24 | Bad24 fun z =>
        ⟨(z2HashOf c U n_max (updateSeedAt 24 θ₀ s24) ⟨z.val.val, by
            obtain ⟨u, _, hu⟩ := Finset.mem_image.mp z.property
            have : z.val.val = u.val := congrArg Fin.val hu.symm
            omega⟩ &&& (2 ^ z2SubBits n_max - 1)),
          Nat.and_two_pow_sub_one_lt _ _⟩} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  obtain ⟨hs3, hsub_le_b⟩ := z2_seed_bits_cond hth
  let toW : Fin U → Fin (2 ^ SuccinctWhp.w0Whp U) := toW0
  let W₂₄ : Finset (Fin (2 ^ SuccinctWhp.w0Whp U)) := Z2_set.image toW
  have hW_card : #W₂₄ ≤ 8 * n_max := Finset.card_image_le.trans (hZ2.trans (by omega))
  have hset_eq : {s24 : SingleKickSeed c U n_max | Bad24 fun z =>
      ⟨(z2HashOf c U n_max (updateSeedAt 24 θ₀ s24) ⟨z.val.val, by
          obtain ⟨u, _, hu⟩ := Finset.mem_image.mp z.property
          have : z.val.val = u.val := congrArg Fin.val hu.symm
          omega⟩ &&& (2 ^ z2SubBits n_max - 1)),
        Nat.and_two_pow_sub_one_lt _ _⟩} =
      {s24 : SingleKickSeed c U n_max | Bad24 fun z =>
        ⟨(BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) s24
          (⟨3, hs3⟩, z.val)).val &&& (2 ^ z2SubBits n_max - 1),
          Nat.and_two_pow_sub_one_lt _ _⟩} := by
    ext s24
    simp only [Set.mem_ofPred]
    refine iff_of_eq (congrArg Bad24 (funext fun z => Fin.ext ?_))
    unfold z2HashOf evalSingleSeed
    simp only [updateSeedAt_self, Nat.mod_eq_of_lt hs3, Nat.mod_eq_of_lt z.val.isLt]
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
      Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hsub_le_b)]
  rw [hset_eq]
  refine toOuterMeasure_seed_bad_of_goodTop_le W₂₄ _
    (toOuterMeasure_not_goodTop_single_le hth W₂₄ hW_card) fun α t1 hp _ => ?_
  have hsalted := evalSalted_goodTop_kWise hth hk W₂₄ hp
  have hh_raw := hsalted.comp (e := fun z : W₂₄ => (⟨3, hs3⟩, z))
    (fun _ _ h => (Prod.mk.inj h).2)
  have hh_sub := isKWiseIndependentHash_mask_le hsub_le_b hh_raw
  have heq_f : ∀ (t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max)) (z : W₂₄),
      (⟨(BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
        (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
        (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (α, (t1, t2))
        (⟨3, hs3⟩, z.val)).val &&& (2 ^ z2SubBits n_max - 1),
        Nat.and_two_pow_sub_one_lt _ _⟩ : Fin (2 ^ z2SubBits n_max)) =
      (⟨(BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
        (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
        (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (α, (t1, t2))
        (⟨3, hs3⟩, z.val)).val % 2 ^ z2SubBits n_max,
        Nat.mod_lt _ (Nat.two_pow_pos _)⟩) := fun _ _ =>
    Fin.ext (Nat.and_two_pow_sub_one_eq_mod _ _)
  convert hbot _ hh_sub using 3
  ext t2
  simp only [heq_f, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- **Single-seed Zone-2 overflow bound (`Seed 24`)**: holding all seeds other than `Seed 24`
fixed at `θ₀`, if every facility has at most `4 * (slabScale n_max) ^ 10` items from `Z2_set`,
every static Zone-2 bucket receives at most `z2CapKick c n_max` items outside
`1 / (64 * n_max ^ (cEff c + 3))`. -/
theorem toOuterMeasure_z2BucketOverflow_seed24_le {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (θ₀ : KickSeedPrefix c U n_max 32)
    (Z2_set : Finset (Fin U)) (hZ2 : #Z2_set ≤ 2 * n_max)
    (hfac : ∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
      #{u ∈ Z2_set | (encodeKey c U n_max θ₀ u).fac = f.val} ≤ 4 * (slabScale n_max) ^ 10) :
    (PMF.uniformOfFintype (SingleKickSeed c U n_max)).toOuterMeasure
      {s24 : SingleKickSeed c U n_max | ¬ ∀ b : Fin (numZ2Buckets n_max),
        #{u ∈ Z2_set | z2BucketOf c U n_max (updateSeedAt 24 θ₀ s24) u = b} ≤
          z2CapKick c n_max} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  let toW : Fin U → Fin (2 ^ SuccinctWhp.w0Whp U) := toW0
  let facFn (u : Fin U) : Fin (SuccinctWhp.numBucketsWhp n_max) :=
    ⟨(encodeKey c U n_max θ₀ u).fac, (valid_encodeKey hth θ₀ u).1⟩
  have hfac' : ∀ f, #{u ∈ Z2_set | facFn u = f} ≤ 4 * (slabScale n_max) ^ 10 := fun f =>
    (le_of_eq (congrArg Finset.card (Finset.filter_congr fun u _ => by
      simp [facFn, Fin.ext_iff]))).trans (hfac f)
  have hk_le : z2CapKick c n_max ≤ kIndepKick n_max :=
    (z2CapKick_le_slabScale_sq hth).trans
      (Nat.pow_le_pow_right (slabScale_pos n_max) (by decide))
  let Bad24 (h : {x // x ∈ Z2_set.image toW} → Fin (2 ^ z2SubBits n_max)) : Prop :=
    ¬ ∀ f sb, #{u ∈ Z2_set.attach | facFn u.val = f ∧
      h ⟨toW u.val, Finset.mem_image_of_mem _ u.property⟩ = sb} ≤ z2CapKick c n_max
  refine (MeasureTheory.measure_mono fun s24 hs24 => ?_).trans
    (toOuterMeasure_seed24_of_bot_dens_le hth hk_le θ₀ Z2_set hZ2 Bad24
      fun H hh_ind => z2Overflow_bot_dens_le hth Z2_set facFn hfac'
        (fun t u => H t ⟨toW u.val, Finset.mem_image_of_mem _ u.property⟩)
        (hh_ind.comp (e := fun u : Z2_set => ⟨toW u.val, Finset.mem_image_of_mem _ u.property⟩)
          (fun _ _ h => Subtype.ext (Fin.ext (congrArg (fun x => x.val.val) h)))))
  intro hall
  apply hs24
  intro b
  obtain ⟨⟨f, sb⟩, rfl⟩ := (z2Pair_equiv_bucket hth).surjective b
  refine (le_of_eq ?_).trans (hall f sb)
  refine Finset.card_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).1⟩)
    (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩)
    (fun _ _ _ _ h => congrArg Subtype.val h) ?_
  · obtain ⟨_, hb⟩ := Finset.mem_filter.mp hu
    have hek : (encodeKey c U n_max (updateSeedAt 24 θ₀ s24) u).fac = (facFn u).val :=
      congrArg EncodedKey.fac (encodeKey_updateSeedAt_eq (j := 24) (by decide) θ₀ s24 u)
    have hfac_u : (encodeKey c U n_max (updateSeedAt 24 θ₀ s24) u).fac <
        2 ^ SuccinctWhp.bWhp n_max := (valid_encodeKey hth (updateSeedAt 24 θ₀ s24) u).1
    have hsub_u := Nat.and_two_pow_sub_one_lt
      (z2HashOf c U n_max (updateSeedAt 24 θ₀ s24) u) (z2SubBits n_max)
    simp only [z2BucketOf, z2Pair_equiv_bucket, Equiv.coe_fn_mk, Fin.ext_iff,
      Nat.mod_eq_of_lt (z2Pair_pack_lt hth hfac_u hsub_u)] at hb
    obtain ⟨hf_eq, hsb_eq⟩ := z2Pair_pack_inj hfac_u f.isLt hb
    exact ⟨Fin.ext (hek.symm.trans hf_eq), Fin.ext hsb_eq⟩
  · rintro ⟨u, huZ⟩ hu
    obtain ⟨_, hf_eq, hsb_eq⟩ := Finset.mem_filter.mp hu
    refine ⟨u, Finset.mem_filter.mpr ⟨huZ, Fin.ext ?_⟩, rfl⟩
    have hek := congrArg EncodedKey.fac (encodeKey_updateSeedAt_eq (j := 24) (by decide) θ₀ s24 u)
    have hfac_u := (valid_encodeKey hth (updateSeedAt 24 θ₀ s24) u).1
    have hsub_u := Nat.and_two_pow_sub_one_lt
      (z2HashOf c U n_max (updateSeedAt 24 θ₀ s24) u) (z2SubBits n_max)
    simp only [z2BucketOf, z2Pair_equiv_bucket, Equiv.coe_fn_mk,
      Nat.mod_eq_of_lt (z2Pair_pack_lt hth hfac_u hsub_u)]
    have hfu : (encodeKey c U n_max θ₀ u).fac = f.val := congrArg Fin.val hf_eq
    have hsbu : z2HashOf c U n_max (updateSeedAt 24 θ₀ s24) u &&&
        (2 ^ z2SubBits n_max - 1) = sb.val := by
      simpa only [toW, toW0] using congrArg Fin.val hsb_eq
    rw [hek, hfu, hsbu]

/-- **Zone-2 overflow bound for any `Seed 24`-invariant `Z2Of θ`**: conditioned on per-facility
load `≤ 4 * (slabScale n_max) ^ 10`, every Zone-2 bucket receives at most `z2CapKick c n_max`
items outside `1 / (64 * n_max ^ (cEff c + 3))`. -/
theorem toOuterMeasure_z2BucketOverflow_of_inv24_le {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (Z2Of : KickSeedPrefix c U n_max 32 → Finset (Fin U))
    (hZ2 : ∀ θ, #(Z2Of θ) ≤ 2 * n_max)
    (hinv24 : ∀ θ s, Z2Of (updateSeedAt 24 θ s) = Z2Of θ) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | (∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
          #{u ∈ Z2Of θ | (encodeKey c U n_max θ u).fac = f.val} ≤ 4 * (slabScale n_max) ^ 10) ∧
        ¬ ∀ b : Fin (numZ2Buckets n_max),
          #{u ∈ Z2Of θ | z2BucketOf c U n_max θ u = b} ≤ z2CapKick c n_max} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  refine toOuterMeasure_split_seedAt 24 _ fun θ₀ => ?_
  by_cases hfac : ∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
      #{u ∈ Z2Of θ₀ | (encodeKey c U n_max θ₀ u).fac = f.val} ≤ 4 * (slabScale n_max) ^ 10
  · refine (MeasureTheory.measure_mono fun s24 hs24 => ?_).trans
      (toOuterMeasure_z2BucketOverflow_seed24_le hth θ₀ (Z2Of θ₀) (hZ2 θ₀) hfac)
    simp only [Set.mem_ofPred] at hs24 ⊢
    rw [← hinv24 θ₀ s24]
    exact hs24.2
  · have hemp : {s24 : SingleKickSeed c U n_max | updateSeedAt 24 θ₀ s24 ∈
        {θ | (∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
            #{u ∈ Z2Of θ | (encodeKey c U n_max θ u).fac = f.val} ≤ 4 * (slabScale n_max) ^ 10) ∧
          ¬ ∀ b : Fin (numZ2Buckets n_max),
            #{u ∈ Z2Of θ | z2BucketOf c U n_max θ u = b} ≤ z2CapKick c n_max}} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun s24 ⟨hf, _⟩ => hfac fun f => ?_
      rw [hinv24 θ₀ s24] at hf
      refine (le_of_eq (congrArg Finset.card (Finset.filter_congr fun u _ => ?_))).trans (hf f)
      rw [encodeKey_updateSeedAt_eq (j := 24) (by decide) θ₀ s24 u]
    rw [hemp, MeasureTheory.measure_empty]
    exact zero_le

/-- **Zone-2 bucket capacity bound for fixed `Z2_set` (`#Z2_set ≤ 2 * n_max`)**. -/
theorem toOuterMeasure_z2BucketOverflow_le {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (Z2_set : Finset (Fin U)) (hZ2 : #Z2_set ≤ 2 * n_max) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | (∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
          #{u ∈ Z2_set | (encodeKey c U n_max θ u).fac = f.val} ≤ 4 * (slabScale n_max) ^ 10) ∧
        ¬ ∀ b : Fin (numZ2Buckets n_max),
          #{u ∈ Z2_set | z2BucketOf c U n_max θ u = b} ≤ z2CapKick c n_max} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) :=
  toOuterMeasure_z2BucketOverflow_of_inv24_le hth (fun _ => Z2_set) (fun _ => hZ2) fun _ _ => rfl

private theorem expect_z2Cube_fac_le {Bot₂₄ α : Type*} [Fintype Bot₂₄] {SB kIndep : ℕ}
    (hSB_pos : 0 < SB) (hk3 : 3 ≤ kIndep) (B : Finset α) (hB : #B ≤ SB)
    (H : Bot₂₄ → B → Fin SB) (hh : IsKWiseIndependentHash kIndep H) :
    𝔼 t : Bot₂₄, ((∑ sb : Fin SB,
      let m := #{u ∈ B.attach | H t u = sb}
      if 2 ≤ m then bktTableCells m else 0 : ℕ) : ℝ) ≤ 160 * (SB : ℝ) := by
  classical
  have : Nonempty Bot₂₄ := hh.nonempty
  have hmean (sb : Fin SB) :
      ∑ _u ∈ B.attach, (𝔼 y : Fin SB, if y = sb then (1 : ℝ) else 0) ≤ 1 := by
    have hp : ∀ _u ∈ B.attach, (𝔼 y : Fin SB, if y = sb then (1 : ℝ) else 0) = (1 : ℝ) / SB :=
      fun _ _ => expect_boole_eq_fin hSB_pos sb
    rw [Finset.sum_congr rfl hp, Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_one_div,
      div_le_one (Nat.cast_pos.mpr hSB_pos)]
    exact_mod_cast hB
  have hper (sb : Fin SB) : 𝔼 t : Bot₂₄, ((let m := #{u ∈ B.attach | H t u = sb}
      if 2 ≤ m then bktTableCells m else 0 : ℕ) : ℝ) ≤ 160 := by
    have hpt (t : Bot₂₄) : ((let m := #{u ∈ B.attach | H t u = sb}
        if 2 ≤ m then bktTableCells m else 0 : ℕ) : ℝ) ≤
        192 * (((#{u ∈ B.attach | H t u = sb}).choose 3 : ℕ) : ℝ) +
          256 * (((#{u ∈ B.attach | H t u = sb}).choose 2 : ℕ) : ℝ) := by
      exact_mod_cast bktTableCells_le_choose (#{u ∈ B.attach | H t u = sb})
    refine (Finset.expect_le_expect fun t _ => hpt t).trans ?_
    rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect]
    have hc3 := expect_choose_hit_le (hh.mono hk3) B.attach (fun _ y => y = sb) (hmean sb)
    have hc2 := expect_choose_hit_le (hh.mono (by omega : 2 ≤ kIndep)) B.attach
      (fun _ y => y = sb) (hmean sb)
    have h3! : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num
    have h2! : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
    rw [one_pow] at hc3 hc2
    rw [h3!] at hc3
    rw [h2!] at hc2
    linarith
  rw [show (fun t : Bot₂₄ => ((∑ sb : Fin SB,
      let m := #{u ∈ B.attach | H t u = sb}
      if 2 ≤ m then bktTableCells m else 0 : ℕ) : ℝ)) =
      fun t : Bot₂₄ => ∑ sb : Fin SB, ((let m := #{u ∈ B.attach | H t u = sb}
        if 2 ≤ m then bktTableCells m else 0 : ℕ) : ℝ) by
      funext t
      push_cast
      rfl,
    Finset.expect_sum_comm]
  calc ∑ sb : Fin SB, 𝔼 t : Bot₂₄, _ ≤ ∑ _sb : Fin SB, (160 : ℝ) :=
        Finset.sum_le_sum fun sb _ => hper sb
    _ = 160 * (SB : ℝ) := by simp [Finset.sum_const, mul_comm]

private theorem z2CubeSumTrunc_moment_budget {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    let SB : ℕ := 2 ^ z2SubBits n_max
    let rCap : ℕ := z2CapKick c n_max
    let D : ℕ := 32 * rCap ^ 2 * SB
    let μ : ℝ := ((160 : ℝ) * (numZ2Buckets n_max : ℝ)) / (D : ℝ)
    let a : ℝ := ((96 : ℝ) * (numZ2Buckets n_max : ℝ)) / (D : ℝ)
    0 < D ∧ 0 < a ∧ a ≤ μ ∧ 6 * (mConc c n_max : ℝ) * μ ≤ a ^ 2 := by
  intro SB rCap D μ a
  let F := SuccinctWhp.numBucketsWhp n_max
  have hr_pos : 0 < rCap := by
    have hc7 : 1 ≤ SuccinctWhp.cEff c + 7 := by omega
    dsimp only [rCap]
    unfold z2CapKick
    exact Nat.mul_pos (Nat.mul_pos (by decide) hc7) (Nat.add_pos_right _ (by decide))
  have hD_pos : 0 < D :=
    Nat.mul_pos (Nat.mul_pos (by decide : 0 < 32) (pow_pos hr_pos 2))
      (Nat.two_pow_pos (z2SubBits n_max))
  have hD_r : (0 : ℝ) < D := Nat.cast_pos.mpr hD_pos
  have ha_pos : 0 < a :=
    div_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.two_pow_pos _))) hD_r
  have haμ : a ≤ μ := div_le_div_of_nonneg_right (by
    gcongr
    norm_num) hD_r.le
  have hFSB_eq : F * SB = numZ2Buckets n_max := by
    dsimp only [F, SB]
    unfold SuccinctWhp.numBucketsWhp numZ2Buckets
    rw [← Nat.pow_add, facBits_add_z2SubBits_eq hth]
  have hF_ge : 320 * mConc c n_max * rCap ^ 2 ≤ F := by
    have hm_sq := mConc_scaled_le_slabScale_sq hth (k := 256000000) (by decide)
    have hr_sq := z2CapKick_le_slabScale_sq hth
    have h640 := bCharWhp_ge_mul_ell hth
    have hL6_F : (slabScale n_max) ^ 6 ≤ F := by
      have hbw : 6 * Dynamic.logLogFactor n_max ≤ SuccinctWhp.bWhp n_max := by
        unfold SuccinctWhp.bWhp SuccinctWhp.bCharWhp at *
        omega
      exact (Nat.pow_le_pow_right two_pos hbw).trans_eq' (by
        simp [slabScale, ← Nat.pow_mul, Nat.mul_comm _ 6])
    calc 320 * mConc c n_max * rCap ^ 2
        ≤ (slabScale n_max) ^ 2 * (slabScale n_max) ^ 4 :=
          Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left hr_sq 2).trans_eq (by ring))
      _ = (slabScale n_max) ^ 6 := by ring
      _ ≤ F := hL6_F
  have hnat : 960 * (mConc c n_max : ℝ) * (D : ℝ) ≤ 9216 * (numZ2Buckets n_max : ℝ) := by
    have h1 : 960 * mConc c n_max * (32 * rCap ^ 2) ≤ 9216 * F :=
      (le_of_eq (by ring)).trans
        ((Nat.mul_le_mul_left 96 hF_ge).trans (Nat.mul_le_mul_right F (by decide)))
    calc 960 * (mConc c n_max : ℝ) * (D : ℝ)
        = (960 * (mConc c n_max : ℝ) * (32 * (rCap : ℝ) ^ 2)) * (SB : ℝ) := by
          dsimp only [D]
          push_cast
          ring
      _ ≤ (9216 * (F : ℝ)) * (SB : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (Nat.cast_nonneg _)
      _ = 9216 * (numZ2Buckets n_max : ℝ) := by
          rw [← hFSB_eq]
          push_cast
          ring
  have hmul := mul_le_mul_of_nonneg_right hnat (by positivity : 0 ≤ (numZ2Buckets n_max : ℝ))
  refine ⟨hD_pos, ha_pos, haμ, ?_⟩
  dsimp only [μ, a]
  rw [div_pow, le_div_iff₀ (pow_pos hD_r 2)]
  calc 6 * (mConc c n_max : ℝ) * ((160 : ℝ) * (numZ2Buckets n_max : ℝ) / D) * D ^ 2
      = 960 * (mConc c n_max : ℝ) * (D : ℝ) * (numZ2Buckets n_max : ℝ) := by
        field_simp [hD_r.ne']
        ring
    _ ≤ 9216 * (numZ2Buckets n_max : ℝ) * (numZ2Buckets n_max : ℝ) := hmul
    _ = ((96 : ℝ) * (numZ2Buckets n_max : ℝ)) ^ 2 := by ring

private theorem z2CubeRaw_le_cap {α : Type*} {SB rCap : ℕ} (B : Finset α)
    (hB : #B ≤ SB) (ρ : B → Fin SB) :
    (∑ sb : Fin SB, let m_b := #{u ∈ B.attach | ρ u = sb}
      if 2 ≤ m_b ∧ m_b ≤ rCap then bktTableCells m_b else 0) ≤ 32 * rCap ^ 2 * SB := by
  have hsum : ∑ sb : Fin SB, #{u ∈ B.attach | ρ u = sb} = #B := by
    have heq := Finset.card_eq_sum_card_fiberwise (f := fun u : B => ρ u)
      (s := B.attach) (t := (Finset.univ : Finset (Fin SB)))
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    rw [Finset.card_attach] at heq
    exact heq.symm
  calc (∑ sb : Fin SB, let m_b := #{u ∈ B.attach | ρ u = sb}
        if 2 ≤ m_b ∧ m_b ≤ rCap then bktTableCells m_b else 0)
      ≤ ∑ sb : Fin SB, 32 * rCap ^ 2 * #{u ∈ B.attach | ρ u = sb} :=
        Finset.sum_le_sum fun sb _ => by
          dsimp only
          split_ifs with hcond
          · refine (bktTableCells_bounds (by omega)).2.trans ?_
            rw [show 32 * (#{u ∈ B.attach | ρ u = sb}) ^ 3 =
              32 * (#{u ∈ B.attach | ρ u = sb}) ^ 2 * #{u ∈ B.attach | ρ u = sb} by ring]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hcond.2 2))
          · exact Nat.zero_le _
    _ = 32 * rCap ^ 2 * #B := by rw [← Finset.mul_sum, hsum]
    _ ≤ 32 * rCap ^ 2 * SB := Nat.mul_le_mul_left _ hB

private theorem z2CubeScore_sum_expect_le {Bot₂₄ : Type*} [Fintype Bot₂₄] {c U n_max : ℕ}
    {Z2_set : Finset (Fin U)} {F SB rCap D : ℕ} (hSB_pos : 0 < SB)
    (hSB_eq : SB = 4 * (slabScale n_max) ^ 10) (hFSB_eq : F * SB = numZ2Buckets n_max)
    (B_f : Fin F → Finset Z2_set) (hB_card : ∀ f, #(B_f f) ≤ SB)
    (H : Bot₂₄ → Z2_set → Fin SB)
    (hh_ind : IsKWiseIndependentHash (2 * mConc c n_max * (4 * (slabScale n_max) ^ 10)) H) :
    ∑ f : Fin F, 𝔼 t : Bot₂₄,
      ((∑ sb : Fin SB, let m_b := #{u ∈ (B_f f).attach | (B_f f).restrict (H t) u = sb}
        if 2 ≤ m_b ∧ m_b ≤ rCap then bktTableCells m_b else 0 : ℕ) : ℝ) / (D : ℝ) ≤
      (160 * numZ2Buckets n_max : ℝ) / (D : ℝ) := by
  have : Nonempty Bot₂₄ := hh_ind.nonempty
  have hk3 : 3 ≤ 2 * mConc c n_max * (4 * (slabScale n_max) ^ 10) := by
    have hmc := one_le_mConc c n_max
    have hsl := slabScale_pos n_max
    have hpow : 1 ≤ (slabScale n_max) ^ 10 := one_le_pow₀ (by omega)
    nlinarith
  have hper (f : Fin F) : 𝔼 t : Bot₂₄,
      ((∑ sb : Fin SB, let m_b := #{u ∈ (B_f f).attach | (B_f f).restrict (H t) u = sb}
        if 2 ≤ m_b ∧ m_b ≤ rCap then bktTableCells m_b else 0 : ℕ) : ℝ) ≤ 160 * (SB : ℝ) := by
    refine (Finset.expect_le_expect fun t _ => Nat.cast_le.mpr
      (Finset.sum_le_sum fun sb _ => ?_)).trans
      (expect_z2Cube_fac_le hSB_pos hk3 (B_f f) (hB_card f)
        (fun t u => H t u.val) (hh_ind.comp (fun _ _ h => Subtype.ext h)))
    dsimp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd h1.1 h2
    · exact Nat.zero_le _
    · exact le_rfl
  calc ∑ f : Fin F, 𝔼 t : Bot₂₄,
        ((∑ sb : Fin SB, let m_b := #{u ∈ (B_f f).attach | (B_f f).restrict (H t) u = sb}
          if 2 ≤ m_b ∧ m_b ≤ rCap then bktTableCells m_b else 0 : ℕ) : ℝ) / (D : ℝ)
      = (∑ f : Fin F, 𝔼 t : Bot₂₄,
          ((∑ sb : Fin SB, let m_b := #{u ∈ (B_f f).attach | (B_f f).restrict (H t) u = sb}
            if 2 ≤ m_b ∧ m_b ≤ rCap then bktTableCells m_b else 0 : ℕ) : ℝ)) / (D : ℝ) := by
        simp_rw [div_eq_mul_inv, ← Finset.expect_mul, ← Finset.sum_mul]
    _ ≤ (F * (160 * SB : ℝ)) / (D : ℝ) := div_le_div_of_nonneg_right
        ((Finset.sum_le_sum fun f _ => hper f).trans_eq (by simp [Finset.sum_const]))
        (Nat.cast_nonneg _)
    _ = (160 * numZ2Buckets n_max : ℝ) / (D : ℝ) := by
        rw [← hFSB_eq]
        push_cast
        ring_nf

private theorem z2CubeRaw_sum_restrict_eq {α : Type*} {F SB rCap : ℕ}
    (Z : Finset α) (facFn : α → Fin F) (H : Z → Fin SB)
    (B_f : Fin F → Finset Z) (hB : ∀ f z, z ∈ B_f f ↔ facFn z.val = f) :
    ∑ f : Fin F, (∑ sb : Fin SB,
        let m_b := #{u ∈ (B_f f).attach | (B_f f).restrict H u = sb}
        if 2 ≤ m_b ∧ m_b ≤ rCap then bktTableCells m_b else 0) =
      ∑ f : Fin F, ∑ sb : Fin SB, let m_b := #{u ∈ Z.attach | facFn u.val = f ∧ H u = sb}
        if 2 ≤ m_b ∧ m_b ≤ rCap then bktTableCells m_b else 0 := by
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun sb _ => ?_
  have hcard : #{u ∈ (B_f f).attach | (B_f f).restrict H u = sb} =
      #{u ∈ Z.attach | facFn u.val = f ∧ H u = sb} :=
    Finset.card_bij (fun u _ => u.val)
      (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
        (hB f u.val).mp u.property, (Finset.mem_filter.mp hu).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      fun u hu =>
        ⟨⟨u, (hB f u).mpr (Finset.mem_filter.mp hu).2.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hu).2.2⟩, rfl⟩
  simp only [hcard]

private theorem inv_256_pow_five_le_four {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    (1 : ℝ) / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 5)) ≤
      1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
  have hn1 : (1 : ℝ) ≤ n_max := by
    exact_mod_cast (Nat.two_pow_pos _ : 0 < 2 ^ bMinKick c).trans_le hth
  have hpow : (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4) ≤
      (n_max : ℝ) ^ (SuccinctWhp.cEff c + 5) :=
    pow_le_pow_right₀ hn1 (by omega)
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

private theorem z2CubeSumTrunc_bot_dens_le {Bot₂₄ : Type*} [Fintype Bot₂₄] {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (Z2_set : Finset (Fin U))
    (facFn : Fin U → Fin (SuccinctWhp.numBucketsWhp n_max))
    (hfac_le : ∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
      #{u ∈ Z2_set | facFn u = f} ≤ 4 * (slabScale n_max) ^ 10)
    (H : Bot₂₄ → Z2_set → Fin (2 ^ z2SubBits n_max))
    (hh_ind : IsKWiseIndependentHash (2 * mConc c n_max * (4 * (slabScale n_max) ^ 10)) H) :
    (dens ({t : Bot₂₄ | 256 * numZ2Buckets n_max <
      ∑ f : Fin (SuccinctWhp.numBucketsWhp n_max), ∑ sb : Fin (2 ^ z2SubBits n_max),
        let m_b := #{u ∈ Z2_set.attach | facFn u.val = f ∧ H t u = sb}
        if 2 ≤ m_b ∧ m_b ≤ z2CapKick c n_max then bktTableCells m_b else 0} :
      Finset Bot₂₄) : ℝ) ≤
      1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
  classical
  have : Nonempty Bot₂₄ := hh_ind.nonempty
  have : Nonempty (Fin (2 ^ z2SubBits n_max)) := ⟨⟨0, Nat.two_pow_pos _⟩⟩
  let F := SuccinctWhp.numBucketsWhp n_max
  let SB := 2 ^ z2SubBits n_max
  let rCap := z2CapKick c n_max
  let D := 32 * rCap ^ 2 * SB
  have hSB_eq : SB = 4 * (slabScale n_max) ^ 10 := by
    dsimp only [SB]
    unfold z2SubBits slabScale
    rw [Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm 10]
    ring
  have hFSB_eq : F * SB = numZ2Buckets n_max := by
    dsimp only [F, SB]
    unfold SuccinctWhp.numBucketsWhp numZ2Buckets
    rw [← Nat.pow_add, facBits_add_z2SubBits_eq hth]
  let B_f (f : Fin F) : Finset Z2_set := {u ∈ Finset.univ | facFn u.val = f}
  have hB_card : ∀ f ∈ (Finset.univ : Finset (Fin F)), #(B_f f) ≤ 4 * (slabScale n_max) ^ 10 :=
    fun f _ => (le_of_eq (Finset.card_bij (fun u _ => u.val)
      (fun u hu => Finset.mem_filter.mpr ⟨u.property, (Finset.mem_filter.mp hu).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      fun u hu => ⟨⟨u, (Finset.mem_filter.mp hu).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, rfl⟩)).trans
      (hfac_le f)
  have hB_disj : ((Finset.univ : Finset (Fin F)) : Set (Fin F)).Pairwise
      fun f₁ f₂ => Disjoint (B_f f₁) (B_f f₂) := fun f₁ _ f₂ _ hne =>
    Finset.disjoint_left.mpr fun u hu₁ hu₂ =>
      hne ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
  let raw (f : Fin F) (ρ : B_f f → Fin SB) : ℕ :=
    ∑ sb : Fin SB, let m_b := #{u ∈ (B_f f).attach | ρ u = sb}
      if 2 ≤ m_b ∧ m_b ≤ rCap then bktTableCells m_b else 0
  obtain ⟨hD_pos, ha_pos, haμ, h6⟩ := z2CubeSumTrunc_moment_budget hth
  let score (f : Fin F) (ρ : B_f f → Fin SB) : ℝ := (raw f ρ : ℝ) / (D : ℝ)
  have hmean := z2CubeScore_sum_expect_le (Nat.two_pow_pos _) hSB_eq hFSB_eq
    (rCap := rCap) (D := D) B_f
    (fun f => (hB_card f (Finset.mem_univ _)).trans_eq hSB_eq.symm) H hh_ind
  have hconc := dens_sum_restrict_gt_le_two_pow (one_le_mConc c n_max) hh_ind le_rfl
    Finset.univ B_f hB_card hB_disj score
    (fun f _ ρ => ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hD_pos)).mpr (by
      have hcap : raw f ρ ≤ D :=
        z2CubeRaw_le_cap (B_f f) ((hB_card f (Finset.mem_univ _)).trans_eq hSB_eq.symm) ρ
      exact_mod_cast hcap)⟩)
    hmean ha_pos haμ h6
  refine ((NNRat.cast_le (K := ℝ)).mpr (Finset.dens_le_dens fun t ht => ?_)).trans
    (hconc.trans ((two_mul_half_pow_mConc_le hth).trans (inv_256_pow_five_le_four hth)))
  rw [Finset.mem_filter] at ht ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  have hsum_eq := z2CubeRaw_sum_restrict_eq (rCap := rCap) Z2_set facFn (H t) B_f (fun f z => by
    simp only [B_f, Finset.mem_filter, Finset.mem_univ, true_and])
  dsimp only [score, raw]
  change (160 * numZ2Buckets n_max : ℝ) / (D : ℝ) + (96 * numZ2Buckets n_max : ℝ) / (D : ℝ) < _
  rw [← add_div, ← Finset.sum_div, div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hD_pos),
    show (160 * numZ2Buckets n_max : ℝ) + 96 * numZ2Buckets n_max =
      ((256 * numZ2Buckets n_max : ℕ) : ℝ) by
        push_cast
        ring, ← Nat.cast_sum, hsum_eq]
  exact_mod_cast ht.2

private theorem z2CubeSumTrunc_mem_bad24 {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (θ₀ : KickSeedPrefix c U n_max 32) (s24 : SingleKickSeed c U n_max)
    (Z2_set : Finset (Fin U))
    (hovf : ∀ b : Fin (numZ2Buckets n_max),
      #{u ∈ Z2_set | z2BucketOf c U n_max (updateSeedAt 24 θ₀ s24) u = b} ≤ z2CapKick c n_max)
    (hgt : 256 * numZ2Buckets n_max < z2CubeSum c U n_max (updateSeedAt 24 θ₀ s24) Z2_set) :
    256 * numZ2Buckets n_max <
      ∑ f : Fin (SuccinctWhp.numBucketsWhp n_max), ∑ sb : Fin (2 ^ z2SubBits n_max),
        let m_b := #{u ∈ Z2_set.attach |
          (⟨(encodeKey c U n_max θ₀ u.val).fac, (valid_encodeKey hth θ₀ u.val).1⟩ :
            Fin (SuccinctWhp.numBucketsWhp n_max)) = f ∧
          (⟨z2HashOf c U n_max (updateSeedAt 24 θ₀ s24) u.val &&& (2 ^ z2SubBits n_max - 1),
            Nat.and_two_pow_sub_one_lt _ _⟩ : Fin (2 ^ z2SubBits n_max)) = sb}
        if 2 ≤ m_b ∧ m_b ≤ z2CapKick c n_max then bktTableCells m_b else 0 := by
  rw [z2CubeSum_eq_sum_pairs hth] at hgt
  refine hgt.trans_le (Nat.le_of_eq (Finset.sum_congr rfl fun f _ =>
    Finset.sum_congr rfl fun sb _ => ?_))
  have hcard : #{u ∈ Z2_set | (encodeKey c U n_max (updateSeedAt 24 θ₀ s24) u).fac = f.val ∧
        (z2HashOf c U n_max (updateSeedAt 24 θ₀ s24) u &&& (2 ^ z2SubBits n_max - 1)) =
          sb.val} =
      #{u ∈ Z2_set.attach |
        (⟨(encodeKey c U n_max θ₀ u.val).fac, (valid_encodeKey hth θ₀ u.val).1⟩ :
          Fin (SuccinctWhp.numBucketsWhp n_max)) = f ∧
        (⟨z2HashOf c U n_max (updateSeedAt 24 θ₀ s24) u.val &&& (2 ^ z2SubBits n_max - 1),
          Nat.and_two_pow_sub_one_lt _ _⟩ : Fin (2 ^ z2SubBits n_max)) = sb} :=
    Finset.card_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).1⟩)
      (fun u hu => by
        obtain ⟨_, hf_u, hsb_u⟩ := Finset.mem_filter.mp hu
        have hek := congrArg EncodedKey.fac
          (encodeKey_updateSeedAt_eq (j := 24) (by decide) θ₀ s24 u)
        exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
          Fin.ext (hek.symm.trans hf_u), Fin.ext hsb_u⟩)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      fun ⟨u, huZ⟩ hu => by
        obtain ⟨_, hf_u, hsb_u⟩ := Finset.mem_filter.mp hu
        have hek := congrArg EncodedKey.fac
          (encodeKey_updateSeedAt_eq (j := 24) (by decide) θ₀ s24 u)
        exact ⟨u, Finset.mem_filter.mpr ⟨huZ, hek.trans (congrArg Fin.val hf_u),
          congrArg Fin.val hsb_u⟩, rfl⟩
  have hcap : #{u ∈ Z2_set.attach |
        (⟨(encodeKey c U n_max θ₀ u.val).fac, (valid_encodeKey hth θ₀ u.val).1⟩ :
          Fin (SuccinctWhp.numBucketsWhp n_max)) = f ∧
        (⟨z2HashOf c U n_max (updateSeedAt 24 θ₀ s24) u.val &&& (2 ^ z2SubBits n_max - 1),
          Nat.and_two_pow_sub_one_lt _ _⟩ : Fin (2 ^ z2SubBits n_max)) = sb} ≤
      z2CapKick c n_max := by
    rw [← hcard]
    let b := z2Pair_equiv_bucket hth (f, sb)
    refine (le_of_eq ?_).trans (hovf b)
    refine Finset.card_bij (fun u _ => u) (fun u hu => ?_) (fun _ _ _ _ h => h) (fun u hu => ?_)
    · obtain ⟨huZ, hf_u, hsb_u⟩ := Finset.mem_filter.mp hu
      have hfac_u := (valid_encodeKey hth (updateSeedAt 24 θ₀ s24) u).1
      have hsub_u := Nat.and_two_pow_sub_one_lt
        (z2HashOf c U n_max (updateSeedAt 24 θ₀ s24) u) (z2SubBits n_max)
      refine Finset.mem_filter.mpr ⟨huZ, Fin.ext ?_⟩
      simp only [b, z2BucketOf, z2Pair_equiv_bucket, Equiv.coe_fn_mk,
        Nat.mod_eq_of_lt (z2Pair_pack_lt hth hfac_u hsub_u)]
      rw [hf_u, hsb_u]
    · obtain ⟨huZ, hb⟩ := Finset.mem_filter.mp hu
      have hfac_u := (valid_encodeKey hth (updateSeedAt 24 θ₀ s24) u).1
      have hsub_u := Nat.and_two_pow_sub_one_lt
        (z2HashOf c U n_max (updateSeedAt 24 θ₀ s24) u) (z2SubBits n_max)
      simp only [b, z2BucketOf, z2Pair_equiv_bucket, Equiv.coe_fn_mk, Fin.ext_iff,
        Nat.mod_eq_of_lt (z2Pair_pack_lt hth hfac_u hsub_u)] at hb
      obtain ⟨h1, h2⟩ := z2Pair_pack_inj hfac_u f.isLt hb
      exact ⟨u, Finset.mem_filter.mpr ⟨huZ, h1, h2⟩, rfl⟩
  rw [hcard]
  simp only [hcap, and_true]

private theorem toOuterMeasure_z2CubeSumTrunc_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (Z2Of : KickSeedPrefix c U n_max 32 → Finset (Fin U)) (hZ2 : ∀ θ, #(Z2Of θ) ≤ 2 * n_max)
    (hinv24 : ∀ θ s, Z2Of (updateSeedAt 24 θ s) = Z2Of θ) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | (∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
          #{u ∈ Z2Of θ | (encodeKey c U n_max θ u).fac = f.val} ≤ 4 * (slabScale n_max) ^ 10) ∧
        (∀ b : Fin (numZ2Buckets n_max),
          #{u ∈ Z2Of θ | z2BucketOf c U n_max θ u = b} ≤ z2CapKick c n_max) ∧
        256 * numZ2Buckets n_max < z2CubeSum c U n_max θ (Z2Of θ)} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  refine toOuterMeasure_split_seedAt 24 _ fun θ₀ => ?_
  by_cases hfac : ∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
      #{u ∈ Z2Of θ₀ | (encodeKey c U n_max θ₀ u).fac = f.val} ≤ 4 * (slabScale n_max) ^ 10
  · let toW : Fin U → Fin (2 ^ SuccinctWhp.w0Whp U) := toW0
    let facFn (u : Fin U) : Fin (SuccinctWhp.numBucketsWhp n_max) :=
      ⟨(encodeKey c U n_max θ₀ u).fac, (valid_encodeKey hth θ₀ u).1⟩
    have hfac' : ∀ f, #{u ∈ Z2Of θ₀ | facFn u = f} ≤ 4 * (slabScale n_max) ^ 10 := fun f =>
      (le_of_eq (congrArg Finset.card (Finset.filter_congr fun u _ => by
        simp [facFn, Fin.ext_iff]))).trans (hfac f)
    have hk_le : 2 * mConc c n_max * (4 * (slabScale n_max) ^ 10) ≤ kIndepKick n_max := by
      have h8 := mConc_scaled_le_slabScale_sq hth (k := 8) (by decide)
      have hL12 : (slabScale n_max) ^ 12 ≤ kIndepKick n_max :=
        Nat.pow_le_pow_right (slabScale_pos n_max) (by decide)
      calc 2 * mConc c n_max * (4 * (slabScale n_max) ^ 10)
          = (8 * mConc c n_max) * (slabScale n_max) ^ 10 := by ring
        _ ≤ (slabScale n_max) ^ 2 * (slabScale n_max) ^ 10 := Nat.mul_le_mul_right _ h8
        _ = (slabScale n_max) ^ 12 := by ring
        _ ≤ kIndepKick n_max := hL12
    let Bad24 (h : {x // x ∈ (Z2Of θ₀).image toW} → Fin (2 ^ z2SubBits n_max)) : Prop :=
      256 * numZ2Buckets n_max <
        ∑ f : Fin (SuccinctWhp.numBucketsWhp n_max), ∑ sb : Fin (2 ^ z2SubBits n_max),
          let m_b := #{u ∈ (Z2Of θ₀).attach | facFn u.val = f ∧
            h ⟨toW u.val, Finset.mem_image_of_mem _ u.property⟩ = sb}
          if 2 ≤ m_b ∧ m_b ≤ z2CapKick c n_max then bktTableCells m_b else 0
    refine (MeasureTheory.measure_mono fun s24 hs24 => ?_).trans
      (toOuterMeasure_seed24_of_bot_dens_le hth hk_le θ₀ (Z2Of θ₀) (hZ2 θ₀) Bad24
        fun H hh_ind => z2CubeSumTrunc_bot_dens_le hth (Z2Of θ₀) facFn hfac'
          (fun t u => H t ⟨toW u.val, Finset.mem_image_of_mem _ u.property⟩)
          (hh_ind.comp (e := fun u : Z2Of θ₀ => ⟨toW u.val, Finset.mem_image_of_mem _ u.property⟩)
            (fun _ _ h => Subtype.ext (Fin.ext (congrArg (fun x => x.val.val) h)))))
    obtain ⟨_, hovf, hgt⟩ := hs24
    rw [hinv24 θ₀ s24] at hovf hgt
    exact z2CubeSumTrunc_mem_bad24 hth θ₀ s24 (Z2Of θ₀) hovf hgt
  · have hemp : {s24 : SingleKickSeed c U n_max | updateSeedAt 24 θ₀ s24 ∈
        {θ | (∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
            #{u ∈ Z2Of θ | (encodeKey c U n_max θ u).fac = f.val} ≤ 4 * (slabScale n_max) ^ 10) ∧
          (∀ b : Fin (numZ2Buckets n_max),
            #{u ∈ Z2Of θ | z2BucketOf c U n_max θ u = b} ≤ z2CapKick c n_max) ∧
          256 * numZ2Buckets n_max < z2CubeSum c U n_max θ (Z2Of θ)}} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun s24 ⟨hf, _, _⟩ => hfac fun f => ?_
      rw [hinv24 θ₀ s24] at hf
      refine (le_of_eq (congrArg Finset.card (Finset.filter_congr fun u _ => ?_))).trans (hf f)
      rw [encodeKey_updateSeedAt_eq (j := 24) (by decide) θ₀ s24 u]
    rw [hemp, MeasureTheory.measure_empty]
    exact zero_le

/-- **High-probability Zone-2 mini-table cell-sum concentration (`Seed 24`)**: for any
`Seed 24`-invariant `Z2Of θ` (`#(Z2Of θ) ≤ 2 * n_max`), conditioned on per-facility load
`≤ 4 * (slabScale n_max) ^ 10`, `z2CubeSum ≤ 256 * numZ2Buckets n_max` holds outside
`1 / (32 * n_max ^ (cEff c + 3))`. -/
theorem toOuterMeasure_z2CubeSum_gt_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (Z2Of : KickSeedPrefix c U n_max 32 → Finset (Fin U))
    (hZ2 : ∀ θ, #(Z2Of θ) ≤ 2 * n_max)
    (hinv24 : ∀ θ s, Z2Of (updateSeedAt 24 θ s) = Z2Of θ) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | (∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
          #{u ∈ Z2Of θ | (encodeKey c U n_max θ u).fac = f.val} ≤ 4 * (slabScale n_max) ^ 10) ∧
        256 * numZ2Buckets n_max < z2CubeSum c U n_max θ (Z2Of θ)} ≤
      1 / (32 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  have hcov : {θ : KickSeedPrefix c U n_max 32 |
      (∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
        #{u ∈ Z2Of θ | (encodeKey c U n_max θ u).fac = f.val} ≤ 4 * (slabScale n_max) ^ 10) ∧
      256 * numZ2Buckets n_max < z2CubeSum c U n_max θ (Z2Of θ)} ⊆
      {θ | (∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
          #{u ∈ Z2Of θ | (encodeKey c U n_max θ u).fac = f.val} ≤ 4 * (slabScale n_max) ^ 10) ∧
        ¬ ∀ b : Fin (numZ2Buckets n_max),
          #{u ∈ Z2Of θ | z2BucketOf c U n_max θ u = b} ≤ z2CapKick c n_max} ∪
      {θ | (∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
          #{u ∈ Z2Of θ | (encodeKey c U n_max θ u).fac = f.val} ≤ 4 * (slabScale n_max) ^ 10) ∧
        (∀ b : Fin (numZ2Buckets n_max),
          #{u ∈ Z2Of θ | z2BucketOf c U n_max θ u = b} ≤ z2CapKick c n_max) ∧
        256 * numZ2Buckets n_max < z2CubeSum c U n_max θ (Z2Of θ)} := by
    intro θ ⟨hf, hgt⟩
    by_cases hovf : ∀ b, #{u ∈ Z2Of θ | z2BucketOf c U n_max θ u = b} ≤ z2CapKick c n_max
    · exact Or.inr ⟨hf, hovf, hgt⟩
    · exact Or.inl ⟨hf, hovf⟩
  refine (MeasureTheory.measure_mono hcov).trans
    ((MeasureTheory.measure_union_le _ _).trans ?_)
  refine (add_le_add (toOuterMeasure_z2BucketOverflow_of_inv24_le hth Z2Of hZ2 hinv24)
    (toOuterMeasure_z2CubeSumTrunc_le hth Z2Of hZ2 hinv24)).trans_eq ?_
  rw [show (64 : ℝ≥0∞) * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3) =
      2 * (32 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) by ring,
    one_div, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul, one_div]

private theorem deltaCub_add_one_le_cubbySize {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    deltaCub n_max + 1 ≤ cubbySize n_max := by
  have hL64 := le_slabScale_of_kickThreshold hth
  rw [show deltaCub n_max = (slabScale n_max) ^ 4 / 64 by rfl, cubbySize_eq_slabScale_pow n_max]
  have hL4 : (slabScale n_max) ^ 4 / 64 + 1 ≤ (slabScale n_max) ^ 4 := by
    have : 64 ≤ (slabScale n_max) ^ 4 :=
      (by norm_num : 64 ≤ 64000000000000000000).trans
        (hL64.trans (Nat.le_self_pow (by decide : 4 ≠ 0) _))
    omega
  exact hL4.trans (Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 6))

private theorem cubbySize_add_deltaFac_le_two_mul {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    n_max / SuccinctWhp.numBucketsWhp n_max - 4 * deltaFac n_max <
      cubbiesPerFac n_max * cubbySize n_max + cubbySize n_max ∧
    cubbySize n_max + 5 * deltaFac n_max + 1 ≤ cubbiesPerFac n_max * cubbySize n_max ∧
    deltaCub n_max + 1 ≤ cubbySize n_max := by
  have hcf_lo := cubbiesPerFac_bounds hth
  have hL64 := le_slabScale_of_kickThreshold hth
  have hK_eq : cubbySize n_max = (slabScale n_max) ^ 6 := cubbySize_eq_slabScale_pow n_max
  have hcf_rem : n_max / SuccinctWhp.numBucketsWhp n_max - 4 * deltaFac n_max <
      cubbiesPerFac n_max * cubbySize n_max + cubbySize n_max := by
    let x := n_max / SuccinctWhp.numBucketsWhp n_max - 4 * deltaFac n_max
    have hmod : x % cubbySize n_max < cubbySize n_max := Nat.mod_lt x (Nat.two_pow_pos _)
    have hdm : cubbySize n_max * (x / cubbySize n_max) + x % cubbySize n_max = x :=
      Nat.div_add_mod x (cubbySize n_max)
    have hcf_eq : cubbiesPerFac n_max = x / cubbySize n_max := rfl
    rw [hcf_eq]
    calc x = (x / cubbySize n_max) * cubbySize n_max + x % cubbySize n_max := by
          rw [Nat.mul_comm, hdm]
      _ < (x / cubbySize n_max) * cubbySize n_max + cubbySize n_max :=
          Nat.add_lt_add_left hmod _
  have hdelta : deltaFac n_max < 2 * (slabScale n_max) ^ 10 + 1 := by
    have hn_lt := SuccinctWhp.n_max_le_two_mul_numBuckets_scale_pow12 n_max
    have hF_pos : 0 < SuccinctWhp.numBucketsWhp n_max := Nat.two_pow_pos _
    have hL_pos : 0 < slabScale n_max := slabScale_pos n_max
    unfold deltaFac
    refine (Nat.div_lt_iff_lt_mul (by positivity : 0 < SuccinctWhp.numBucketsWhp n_max *
      (8 * (slabScale n_max) ^ 2))).mpr ?_
    nlinarith [show 0 < SuccinctWhp.numBucketsWhp n_max * (slabScale n_max) ^ 2 by positivity]
  have h3L10_le : cubbySize n_max + 5 * deltaFac n_max + 1 ≤
      cubbiesPerFac n_max * cubbySize n_max := by
    have h12 : (slabScale n_max) ^ 12 ≤ 2 * (cubbiesPerFac n_max * cubbySize n_max) := by
      rw [hK_eq]
      calc (slabScale n_max) ^ 12 = (slabScale n_max) ^ 6 * (slabScale n_max) ^ 6 := by ring
        _ ≤ (2 * cubbiesPerFac n_max) * (slabScale n_max) ^ 6 :=
          Nat.mul_le_mul_right _ (by omega)
        _ = 2 * (cubbiesPerFac n_max * (slabScale n_max) ^ 6) := by ring
    have h10_12 : 22 * (slabScale n_max) ^ 10 ≤ (slabScale n_max) ^ 12 := by
      have hL2 : 22 ≤ (slabScale n_max) ^ 2 := by nlinarith
      calc 22 * (slabScale n_max) ^ 10 ≤ (slabScale n_max) ^ 2 * (slabScale n_max) ^ 10 :=
            Nat.mul_le_mul_right _ hL2
        _ = (slabScale n_max) ^ 12 := by ring
    have h6_10 : cubbySize n_max + 6 ≤ (slabScale n_max) ^ 10 := by
      rw [hK_eq]
      have hL4 : 2 ≤ (slabScale n_max) ^ 4 :=
        (by norm_num : 2 ≤ 64000000000000000000).trans
          (hL64.trans (Nat.le_self_pow (by decide : 4 ≠ 0) _))
      have hL6 : 6 ≤ (slabScale n_max) ^ 6 :=
        (by norm_num : 6 ≤ 64000000000000000000).trans
          (hL64.trans (Nat.le_self_pow (by decide : 6 ≠ 0) _))
      calc (slabScale n_max) ^ 6 + 6
          ≤ (slabScale n_max) ^ 6 + (slabScale n_max) ^ 6 := Nat.add_le_add_left hL6 _
        _ = (slabScale n_max) ^ 6 * 2 := by ring
        _ ≤ (slabScale n_max) ^ 6 * (slabScale n_max) ^ 4 := Nat.mul_le_mul_left _ hL4
        _ = (slabScale n_max) ^ 10 := by ring
    omega
  exact ⟨hcf_rem, h3L10_le, deltaCub_add_one_le_cubbySize hth⟩

/-- Under `FacConc` and `CubbyConc` for `#S ≤ n_max`, every Zone-1 cubby receives at most
`3 * cubbySize n_max` items. -/
theorem cubbyLoad_le_three_of_conc {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (θ : KickSeedPrefix c U n_max 32) (S : Finset (Fin U)) (hS : #S ≤ n_max)
    (hfac : FacConc n_max #S (facLoad c U n_max θ S))
    (hcub : CubbyConc n_max (facLoad c U n_max θ S) (cubbyLoad c U n_max θ S))
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)) :
    cubbyLoad c U n_max θ S f cl ≤ 3 * cubbySize n_max := by
  have hcf_pos : 0 < cubbiesPerFac n_max := Nat.zero_lt_of_lt (cubbiesPerFac_bounds hth)
  obtain ⟨hcf_rem, h3L10_le, hdel_le⟩ := cubbySize_add_deltaFac_le_two_mul hth
  have hf1 : facLoad c U n_max θ S f ≤
      n_max / SuccinctWhp.numBucketsWhp n_max + deltaFac n_max + 1 :=
    (hfac f).1.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.div_le_div_right hS) _) 1)
  have h2k : 2 * (cubbiesPerFac n_max * cubbySize n_max) =
      cubbiesPerFac n_max * (2 * cubbySize n_max) := by ring
  have hdiv : facLoad c U n_max θ S f / cubbiesPerFac n_max ≤ 2 * cubbySize n_max :=
    (Nat.div_le_iff_le_mul_add_pred hcf_pos).mpr (by omega)
  have hc := (hcub f cl).1
  omega

/-- **High-probability `6 * cubbySize` load bound for any `#Z_pot ≤ 2 * n_max`**: splitting
`Z_pot = Z_a ∪ Z_b` (`#Z_a ≤ n_max`, `#Z_b ≤ n_max`), every Zone-1 cubby receives at most
`6 * cubbySize n_max` items outside `1 / (16 * n_max ^ (cEff c + 3))`. -/
theorem toOuterMeasure_cubbyLoad_gt_six_le {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (Z_pot : Finset (Fin U)) (hZ : #Z_pot ≤ 2 * n_max) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | ¬ ∀ f cl, cubbyLoad c U n_max θ Z_pot f cl ≤ 6 * cubbySize n_max} ≤
      1 / (16 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  let L_pot := Z_pot.toList
  let Z_a : Finset (Fin U) := (L_pot.take n_max).toFinset
  let Z_b : Finset (Fin U) := (L_pot.drop n_max).toFinset
  have hlen_L : L_pot.length ≤ 2 * n_max := Z_pot.length_toList.trans_le hZ
  have hZa : #Z_a ≤ n_max := (List.toFinset_card_le _).trans (List.length_take_le _ _)
  have hZb : #Z_b ≤ n_max := (List.toFinset_card_le _).trans (by
    rw [List.length_drop]
    omega)
  have hunion : Z_pot ⊆ Z_a ∪ Z_b := fun u hu => by
    have hm : u ∈ L_pot := Finset.mem_toList.mpr hu
    rw [← List.take_append_drop n_max L_pot, List.mem_append] at hm
    rcases hm with h1 | h2
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr h1)
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr h2)
  let Bad (S : Finset (Fin U)) : Set (KickSeedPrefix c U n_max 32) :=
    {θ | ¬ FacConc n_max #S (facLoad c U n_max θ S)} ∪
    {θ | FacConc n_max #S (facLoad c U n_max θ S) ∧
      ¬ CubbyConc n_max (facLoad c U n_max θ S) (cubbyLoad c U n_max θ S)}
  have hbad_le (S : Finset (Fin U)) (hS : #S ≤ n_max) :
      (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure (Bad S) ≤
        1 / (32 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
    refine (MeasureTheory.measure_union_le _ _).trans ?_
    refine (add_le_add (toOuterMeasure_not_facConc_le hth S hS)
      (toOuterMeasure_facConc_and_not_cubbyConc_le hth S hS)).trans_eq ?_
    rw [show (64 : ℝ≥0∞) * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3) =
        2 * (32 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) by ring,
      one_div, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul, one_div]
  have hsub : {θ : KickSeedPrefix c U n_max 32 |
      ¬ ∀ f cl, cubbyLoad c U n_max θ Z_pot f cl ≤ 6 * cubbySize n_max} ⊆ Bad Z_a ∪ Bad Z_b := by
    intro θ hnot
    by_contra hnone
    apply hnot
    intro f cl
    have hc_of (S : Finset (Fin U)) (hS : #S ≤ n_max) (hnotB : θ ∉ Bad S) :
        cubbyLoad c U n_max θ S f cl ≤ 3 * cubbySize n_max := by
      have hfac : FacConc n_max #S (facLoad c U n_max θ S) := not_not.mp fun h => hnotB (Or.inl h)
      have hcub : CubbyConc n_max (facLoad c U n_max θ S) (cubbyLoad c U n_max θ S) :=
        not_not.mp fun h => hnotB (Or.inr ⟨hfac, h⟩)
      exact cubbyLoad_le_three_of_conc hth θ S hS hfac hcub f cl
    have ha := hc_of Z_a hZa fun h => hnone (Or.inl h)
    have hb := hc_of Z_b hZb fun h => hnone (Or.inr h)
    have hle : cubbyLoad c U n_max θ Z_pot f cl ≤
        cubbyLoad c U n_max θ Z_a f cl + cubbyLoad c U n_max θ Z_b f cl :=
      (Finset.card_le_card fun u hu => by
        obtain ⟨huZ, hf, hcl⟩ := Finset.mem_filter.mp hu
        rcases Finset.mem_union.mp (hunion huZ) with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, hf, hcl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h2, hf, hcl⟩)).trans
        (Finset.card_union_le _ _)
    omega
  refine (MeasureTheory.measure_mono hsub).trans ((MeasureTheory.measure_union_le _ _).trans ?_)
  refine (add_le_add (hbad_le Z_a hZa) (hbad_le Z_b hZb)).trans_eq ?_
  rw [show (32 : ℝ≥0∞) * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3) =
      2 * (16 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) by ring,
    one_div, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul, one_div]

private theorem sPrefMaxLoad_per_dens_le {Bot₂ : Type*} [Fintype Bot₂] {c U n_max w₂ : ℕ}
    (hth : kickThreshold c ≤ n_max) (Z : Finset (Fin U)) (facFn cLocalFn : Fin U → ℕ)
    (hcub_le : ∀ (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)),
      #{u ∈ Z | facFn u = f.val ∧ cLocalFn u = cl.val} ≤ 6 * cubbySize n_max)
    (inPreFn : Fin U → Fin (2 ^ w₂))
    (hinj_uSlot : ∀ u₁ ∈ Z, ∀ u₂ ∈ Z,
      inPreFn u₁ = inPreFn u₂ → uSlotOf n_max u₁ = uSlotOf n_max u₂ → u₁ = u₂)
    (W₂ : Finset (Fin (2 ^ w₂))) (hmem_W₂ : ∀ u ∈ Z, inPreFn u ∈ W₂)
    (H : Bot₂ → W₂ → Fin (cubbySize n_max))
    (hh_ind : IsKWiseIndependentHash (z2CapKick c n_max) H)
    (fcs : (Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max)) ×
      Fin (cubbySize n_max)) :
    (dens ({t2 : Bot₂ | z2CapKick c n_max < #{u ∈ Z.attach | facFn u.val = fcs.1.1.val ∧
      cLocalFn u.val = fcs.1.2.val ∧
      (uSlotOf n_max u.val ^^^ (H t2 ⟨inPreFn u.val, hmem_W₂ u.val u.property⟩).val) =
        fcs.2.val}} : Finset Bot₂) : ℝ) ≤
      1 / ((n_max : ℝ) * (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4))) := by
  classical
  have : Nonempty Bot₂ := hh_ind.nonempty
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  let K := cubbySize n_max
  let r := z2CapKick c n_max
  let uSlot (u : {v : Fin U // v ∈ Z}) : ℕ := uSlotOf n_max u.val
  let inPre (u : {v : Fin U // v ∈ Z}) : W₂ := ⟨inPreFn u.val, hmem_W₂ u.val u.property⟩
  let Zfc := Z.attach.filter fun u => facFn u.val = fcs.1.1.val ∧ cLocalFn u.val = fcs.1.2.val
  let R := Zfc.image inPre
  have hinj : ∀ u₁ ∈ Zfc, ∀ u₂ ∈ Zfc, inPre u₁ = inPre u₂ → uSlot u₁ = uSlot u₂ → u₁ = u₂ :=
    fun u₁ _ u₂ _ hp hs =>
      Subtype.ext (hinj_uSlot u₁.val u₁.property u₂.val u₂.property (congrArg Subtype.val hp) hs)
  have hmean : ∑ z ∈ R,
      (𝔼 y : Fin K, if slotHitPred uSlot Zfc inPre fcs.2 z y then (1 : ℝ) else 0) ≤ 6 := by
    have hcard_Zfc : #Zfc ≤ 6 * K :=
      (Finset.card_le_card_of_injOn Subtype.val
        (fun u hu => Finset.mem_filter.mpr ⟨u.property, (Finset.mem_filter.mp hu).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)).trans (hcub_le fcs.1.1 fcs.1.2)
    let s₂ : Fin (2 ^ cubbyExp n_max) := fcs.2
    change ∑ z ∈ Zfc.image inPre, (𝔼 y : Fin (2 ^ cubbyExp n_max),
      if slotHitPred uSlot Zfc inPre s₂ z y then (1 : ℝ) else 0) ≤ 6
    rw [sum_expect_slotHitPred_eq (kExp := cubbyExp n_max) uSlot
      (fun u => uSlotOf_lt n_max u.val) Zfc inPre hinj s₂]
    exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.two_pow_pos _))).mpr (by exact_mod_cast hcard_Zfc)
  have hhit := dens_card_hit_ge_le hh_ind R (fun z y => slotHitPred uSlot Zfc inPre fcs.2 z y) hmean
  have hsub : ({t2 : Bot₂ | r < #{u ∈ Z.attach | facFn u.val = fcs.1.1.val ∧
      cLocalFn u.val = fcs.1.2.val ∧ (uSlot u ^^^ (H t2 (inPre u)).val) = fcs.2.val}} :
      Finset Bot₂) ⊆ ({t2 : Bot₂ | r ≤ #{z ∈ R | slotHitPred uSlot Zfc inPre fcs.2 z (H t2 z)}} :
      Finset Bot₂) := by
    intro t2 ht2
    rw [Finset.mem_filter] at ht2 ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hcard_eq : slotLoad uSlot Zfc inPre (R.restrict (H t2)) fcs.2 =
        #{u ∈ Z.attach | facFn u.val = fcs.1.1.val ∧ cLocalFn u.val = fcs.1.2.val ∧
          (uSlot u ^^^ (H t2 (inPre u)).val) = fcs.2.val} := by
      unfold slotLoad
      exact Finset.card_bij (fun u _ => u.val)
        (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
          (Finset.mem_filter.mp u.property).2.1,
          (Finset.mem_filter.mp u.property).2.2, (Finset.mem_filter.mp hu).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        fun u hu =>
          ⟨⟨u, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
              (Finset.mem_filter.mp hu).2.1, (Finset.mem_filter.mp hu).2.2.1⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hu).2.2.2⟩, rfl⟩
    rw [← slotLoad_restrict_eq_card_hit uSlot Zfc inPre hinj (H t2) fcs.2, hcard_eq]
    omega
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hdens : (dens _ : ℝ) ≤ (6 : ℝ) ^ r / (r.factorial : ℝ) :=
    ((NNRat.cast_le (K := ℝ)).mpr (Finset.dens_le_dens hsub)).trans
      ((le_div_iff₀' hfac_pos).mpr hhit)
  refine hdens.trans ?_
  rw [div_le_div_iff₀ hfac_pos (by positivity), one_mul]
  exact_mod_cast (Nat.le_mul_of_pos_left _ (by decide : 1 ≤ 2)).trans
    ((by ring : 2 * (6 ^ r * (n_max * (256 * n_max ^ (SuccinctWhp.cEff c + 4)))) =
      512 * 6 ^ r * n_max ^ (SuccinctWhp.cEff c + 5)).le.trans (factorial_z2CapKick_ge hth))

private theorem sPrefMaxLoad_bot_dens_le {Bot₂ : Type*} [Fintype Bot₂] {c U n_max w₂ : ℕ}
    (hth : kickThreshold c ≤ n_max) (Z : Finset (Fin U)) (facFn cLocalFn : Fin U → ℕ)
    (hcub_le : ∀ (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)),
      #{u ∈ Z | facFn u = f.val ∧ cLocalFn u = cl.val} ≤ 6 * cubbySize n_max)
    (inPreFn : Fin U → Fin (2 ^ w₂))
    (hinj_uSlot : ∀ u₁ ∈ Z, ∀ u₂ ∈ Z,
      inPreFn u₁ = inPreFn u₂ → uSlotOf n_max u₁ = uSlotOf n_max u₂ → u₁ = u₂)
    (W₂ : Finset (Fin (2 ^ w₂))) (hmem_W₂ : ∀ u ∈ Z, inPreFn u ∈ W₂)
    (H : Bot₂ → W₂ → Fin (cubbySize n_max))
    (hh_ind : IsKWiseIndependentHash (z2CapKick c n_max) H) :
    (dens ({t2 : Bot₂ | ∃ (f : Fin (SuccinctWhp.numBucketsWhp n_max))
        (cl : Fin (cubbiesPerFac n_max)) (s : Fin (cubbySize n_max)),
        z2CapKick c n_max < #{u ∈ Z.attach | facFn u.val = f.val ∧ cLocalFn u.val = cl.val ∧
          (uSlotOf n_max u.val ^^^
            (H t2 ⟨inPreFn u.val, hmem_W₂ u.val u.property⟩).val) = s.val}} : Finset Bot₂) :
      ℝ) ≤ 1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
  classical
  have : Nonempty Bot₂ := hh_ind.nonempty
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  let F := SuccinctWhp.numBucketsWhp n_max
  let Cf := cubbiesPerFac n_max
  let K := cubbySize n_max
  have hFCK_le : F * Cf * K ≤ n_max := by
    have hL_pos : 0 < slabScale n_max := slabScale_pos n_max
    have h4Fδ : 4 * (F * deltaFac n_max) ≤ n_max := by
      have hmul : F * deltaFac n_max ≤ n_max / (8 * (slabScale n_max) ^ 2) := by
        unfold deltaFac
        rw [Nat.le_div_iff_mul_le (by positivity : 0 < 8 * (slabScale n_max) ^ 2)]
        nlinarith [Nat.div_mul_le_self n_max (F * (8 * (slabScale n_max) ^ 2))]
      have hL : 1 ≤ (slabScale n_max) ^ 2 := one_le_pow₀ hL_pos
      calc 4 * (F * deltaFac n_max) ≤ 4 * (n_max / (8 * (slabScale n_max) ^ 2)) := by omega
        _ ≤ (8 * (slabScale n_max) ^ 2) * (n_max / (8 * (slabScale n_max) ^ 2)) :=
          Nat.mul_le_mul_right _ (by omega)
        _ ≤ n_max := Nat.mul_div_le _ _
    have hCfK : Cf * K ≤ n_max / F := (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
    calc F * Cf * K = F * (Cf * K) := by ring
      _ ≤ F * (n_max / F) := Nat.mul_le_mul_left F hCfK
      _ ≤ n_max := Nat.mul_div_le n_max F
  have hbi_sub : ({t2 : Bot₂ | ∃ (f : Fin F) (cl : Fin Cf) (s : Fin K),
      z2CapKick c n_max < #{u ∈ Z.attach | facFn u.val = f.val ∧ cLocalFn u.val = cl.val ∧
        (uSlotOf n_max u.val ^^^ (H t2 ⟨inPreFn u.val, hmem_W₂ u.val u.property⟩).val) =
          s.val}} : Finset Bot₂) ⊆
      (Finset.univ : Finset ((Fin F × Fin Cf) × Fin K)).biUnion fun fcs =>
        {t2 : Bot₂ | z2CapKick c n_max < #{u ∈ Z.attach | facFn u.val = fcs.1.1.val ∧
          cLocalFn u.val = fcs.1.2.val ∧
          (uSlotOf n_max u.val ^^^ (H t2 ⟨inPreFn u.val, hmem_W₂ u.val u.property⟩).val) =
            fcs.2.val}} := by
    intro t2 ht2
    rw [Finset.mem_filter] at ht2
    obtain ⟨f, cl, s, hgt⟩ := ht2.2
    exact Finset.mem_biUnion.mpr
      ⟨((f, cl), s), Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩
  calc (dens _ : ℝ)
      ≤ (((Finset.univ : Finset ((Fin F × Fin Cf) × Fin K)).biUnion _).dens : ℝ) :=
        (NNRat.cast_le (K := ℝ)).mpr (Finset.dens_le_dens hbi_sub)
    _ ≤ ∑ fcs : (Fin F × Fin Cf) × Fin K, _ :=
        ((NNRat.cast_le (K := ℝ)).mpr Finset.dens_biUnion_le).trans_eq (NNRat.cast_sum _ _)
    _ ≤ ∑ _fcs : (Fin F × Fin Cf) × Fin K,
          (1 / ((n_max : ℝ) * (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)))) :=
        Finset.sum_le_sum fun fcs _ =>
          sPrefMaxLoad_per_dens_le hth Z facFn cLocalFn hcub_le inPreFn hinj_uSlot W₂ hmem_W₂ H
            hh_ind fcs
    _ = ((F * Cf * K : ℕ) : ℝ) *
          (1 / ((n_max : ℝ) * (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
          Nat.cast_mul]
    _ ≤ (n_max : ℝ) * (1 / ((n_max : ℝ) * (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hFCK_le) (by positivity)
    _ = 1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
        have hn_ne : (n_max : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        field_simp [hn_ne]

/-- **High-probability `sPref` max-load bound (`≤ z2CapKick c n_max`)**: conditioned on
`cubbyLoad ≤ 6 * cubbySize n_max`, every `(f, cl, r)` slot receives at most `z2CapKick c n_max`
items outside `1 / (64 * n_max ^ (cEff c + 3))` (holds for all `U`, deriving `#Z_pot ≤ 6 * n_max`
from the cubby load bound). -/
theorem toOuterMeasure_sPrefMaxLoad_gt_le {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (Z_pot : Finset (Fin U)) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | (∀ f cl, cubbyLoad c U n_max θ Z_pot f cl ≤ 6 * cubbySize n_max) ∧
        ∃ f cl r, z2CapKick c n_max < sPrefLoad c U n_max θ Z_pot f cl r} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  by_cases hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U
  · have hs5 := bkt_hs5 hth
    have hk_le : z2CapKick c n_max ≤ kIndepKick n_max :=
      (z2CapKick_le_slabScale_sq hth).trans
        (Nat.pow_le_pow_right (slabScale_pos n_max) (by decide))
    let P01 (s0 s1 : SingleKickSeed c U n_max) : Prop :=
      ∀ (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)),
        #{u ∈ Z_pot | facOfSeed0 hs5 s0 u = f.val ∧ cLoc01Seed hs5 s0 s1 u = cl.val} ≤
          6 * cubbySize n_max
    have hZ_le : ∀ s0 s1, P01 s0 s1 → #Z_pot ≤ 8 * n_max := fun s0 s1 hp =>
      (card_le_mul_nMax_of_cubbyLoad_le hth hs5 s0 s1 Z_pot hp).trans (by omega)
    let Bad2 (s0 s1 : SingleKickSeed c U n_max)
        (h : {x : Fin (2 ^ SuccinctWhp.w0Whp U) // x ∈ Z_pot.image (fun u =>
          (⟨inPre01Seed hs5 s0 s1 u, inPre01Seed_lt hth hkey hs5 s0 s1 u⟩ :
            Fin (2 ^ SuccinctWhp.w0Whp U)))} → Fin (cubbySize n_max)) : Prop :=
      ∃ (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max))
        (s : Fin (cubbySize n_max)),
        z2CapKick c n_max < #{u ∈ Z_pot.attach | facOfSeed0 hs5 s0 u.val = f.val ∧
          cLoc01Seed hs5 s0 s1 u.val = cl.val ∧
          (uSlotOf n_max u.val ^^^ (h ⟨⟨inPre01Seed hs5 s0 s1 u.val,
            inPre01Seed_lt hth hkey hs5 s0 s1 u.val⟩,
            Finset.mem_image_of_mem _ u.property⟩).val) = s.val}
    refine (MeasureTheory.measure_mono fun θ h => ?_).trans
      (toOuterMeasure_seed2_of_bot_dens_le hth hkey hs5 hk_le (fun _ _ => Z_pot) P01 hZ_le Bad2
        (fun s0 s1 hp {Bot₂} _ H hh_ind _ => ?_))
    · obtain ⟨hcub, f, cl, r, hgt⟩ := h
      let s := (intraNREquiv c U n_max θ (f.val ||| (cl.val <<< SuccinctWhp.bWhp n_max))).symm r
      have hr : r = intraNREquiv c U n_max θ (f.val ||| (cl.val <<< SuccinctWhp.bWhp n_max)) s :=
        (Equiv.apply_symm_apply _ _).symm
      refine ⟨fun f' cl' => ?_, f, cl, s, ?_⟩
      · rw [← cubbyLoad_eq_fac0_cLoc01 hth hs5 θ Z_pot f' cl']
        exact hcub f' cl'
      · rw [hr, sPrefLoad_intraNREquiv_eq hth hkey hs5 θ Z_pot f cl s] at hgt
        exact hgt
    · have hinj_pre := (inPre01Seed_disj_and_inj hth hkey hs5 s0 s1).2
      have hinj_u : ∀ u₁ ∈ Z_pot, ∀ u₂ ∈ Z_pot,
          (⟨inPre01Seed hs5 s0 s1 u₁, inPre01Seed_lt hth hkey hs5 s0 s1 u₁⟩ :
            Fin (2 ^ SuccinctWhp.w0Whp U)) =
            ⟨inPre01Seed hs5 s0 s1 u₂, inPre01Seed_lt hth hkey hs5 s0 s1 u₂⟩ →
          uSlotOf n_max u₁ = uSlotOf n_max u₂ → u₁ = u₂ := fun u₁ _ u₂ _ h1 h2 =>
        hinj_pre u₁ u₂ h1 h2
      convert sPrefMaxLoad_bot_dens_le hth Z_pot (facOfSeed0 hs5 s0) (cLoc01Seed hs5 s0 s1) hp
        (fun u => ⟨inPre01Seed hs5 s0 s1 u, inPre01Seed_lt hth hkey hs5 s0 s1 u⟩)
        hinj_u _ (fun u hu => Finset.mem_image_of_mem _ hu) H hh_ind
  · have hlt := not_le.mp hkey
    have hemp : {θ : KickSeedPrefix c U n_max 32 |
        (∀ f cl, cubbyLoad c U n_max θ Z_pot f cl ≤ 6 * cubbySize n_max) ∧
        ∃ f cl r, z2CapKick c n_max < sPrefLoad c U n_max θ Z_pot f cl r} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun θ ⟨_, f, cl, r, hgt⟩ => ?_
      have h2 := sPrefLoad_le_two_of_lt_keyBits hth hlt θ Z_pot f cl r
      have hz2_ge : 2 ≤ z2CapKick c n_max := by
        unfold z2CapKick
        exact (by decide : 2 ≤ 4 * 1 * 4).trans (Nat.mul_le_mul
          (Nat.mul_le_mul_left 4 (by omega)) (Nat.le_add_left 4 _))
      omega
    rw [hemp, MeasureTheory.measure_empty]
    exact zero_le

/-! ## Section 4: Salted intra-bucket collision-free hashing (`Seeds 25, 26`) -/

/-- Full-width (`bCharWhp n_max` bits) salted intra-bucket hash from seed coordinate `j`. -/
@[expose] def kickFullSaltHash (c U n_max : ℕ) (j : Fin 32)
    (θ : KickSeedPrefix c U n_max 32) : ℕ × Fin U → Fin (2 ^ SuccinctWhp.bCharWhp n_max) :=
  fun p =>
    ⟨evalSingleSeed c U n_max j θ p.1 p.2.val (SuccinctWhp.bCharWhp n_max),
      Nat.and_two_pow_sub_one_lt _ _⟩

/-- Power-of-two salted mini-table hash for a bucket of cardinality `m`, masked to
`bktTableExp m` bits from seed coordinate `j`. -/
@[expose] def kickSaltHash (c U n_max : ℕ) (j : Fin 32)
    (θ : KickSeedPrefix c U n_max 32) (m : ℕ) : ℕ × Fin U → Fin (bktTableCells m) :=
  maskSaltHash (bktTableExp m) (kickFullSaltHash c U n_max j θ)

/-- Salt `s` avoids all distinct-key collisions on `B` under `kickSaltHash ... (#B)`. -/
@[expose] def kickSaltCollisionFree (c U n_max : ℕ) (j : Fin 32)
    (θ : KickSeedPrefix c U n_max 32) (B : Finset (Fin U)) (s : ℕ) : Prop :=
  SaltCollisionFree (kickSaltHash c U n_max j θ (#B)) B s

/-- Smallest collision-free salt `s < sMaxKick c n_max` on `B` under seed `j`, or
`sMaxKick c n_max` if none exists. -/
@[expose] noncomputable def kickMinValidSalt (c U n_max : ℕ) (j : Fin 32)
    (θ : KickSeedPrefix c U n_max 32) (B : Finset (Fin U)) : ℕ :=
  minValidSalt (kickSaltHash c U n_max j θ (#B)) B (sMaxKick c n_max)

/-- Supremum of `kickMinValidSalt` over all multi-item subsets `B' ⊆ B` (`2 ≤ #B'`) using
cardinality-dependent table width `bktTableExp (#B')`. -/
@[expose] noncomputable def supMinValidSalt (c U n_max : ℕ) (j : Fin 32)
    (θ : KickSeedPrefix c U n_max 32) (B : Finset (Fin U)) : ℕ :=
  supMinValidSaltMasked bktTableExp (kickFullSaltHash c U n_max j θ) B (sMaxKick c n_max)

/-- Multi-item non-overflowing Zone-1 `sPref` buckets (`2 ≤ #B ≤ bktCapKick n_max`) in `Z_pot`. -/
@[expose] noncomputable def nonOverflowSPrefBuckets (c U n_max : ℕ)
    (θ : KickSeedPrefix c U n_max 32) (Z_pot : Finset (Fin U)) : Finset (Finset (Fin U)) :=
  ((Finset.univ : Finset (Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) ×
      Fin (cubbySize n_max))).image
    fun (f, cl, sp) => {u ∈ Z_pot | (encodeKey c U n_max θ u).fac = f.val ∧
      (encodeKey c U n_max θ u).cLocal = cl.val ∧
      (encodeKey c U n_max θ u).sPref = sp.val}).filter
    fun B => 2 ≤ #B ∧ #B ≤ bktCapKick n_max

private theorem bktTableExp_le_bCharWhp {c n_max m : ℕ} (hth : kickThreshold c ≤ n_max)
    (hm : m ≤ z2CapKick c n_max) :
    bktTableExp m ≤ SuccinctWhp.bCharWhp n_max := by
  have hell := sixtyFive_le_logLogFactor hth
  have h640 := bCharWhp_ge_mul_ell hth
  have hsq := z2CapKick_le_slabScale_sq hth
  have hL2 : 2 ≤ slabScale n_max := by
    unfold slabScale
    exact (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right two_pos (by omega))
  have hmax : max m 2 ≤ 2 ^ (2 * Dynamic.logLogFactor n_max) := by
    have hpow : (slabScale n_max) ^ 2 = 2 ^ (2 * Dynamic.logLogFactor n_max) := by
      unfold slabScale
      rw [← Nat.pow_mul, Nat.mul_comm _ 2]
    rw [← hpow]
    exact max_le (hm.trans hsq) (by nlinarith)
  have hcl : Nat.clog 2 (max m 2) ≤ 2 * Dynamic.logLogFactor n_max :=
    (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hmax
  unfold bktTableExp
  omega

private theorem bktTableExp_cap_cond {c n_max m : ℕ} (hth : kickThreshold c ≤ n_max)
    (hm : m ≤ z2CapKick c n_max) :
    bktTableExp m ≤ SuccinctWhp.bCharWhp n_max ∧ 4 * m ^ 2 ≤ 2 ^ bktTableExp m := by
  refine ⟨bktTableExp_le_bCharWhp hth hm, ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  · have hmul : m ^ 2 ≤ m ^ 3 := by
      rw [pow_succ]
      exact Nat.le_mul_of_pos_right _ hm_pos
    exact (Nat.mul_le_mul_left 4 hmul).trans (bktTableCells_bounds hm_pos).1

private theorem sMaxKick_le_slabScale_sq {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    sMaxKick c n_max ≤ (slabScale n_max) ^ 2 := by
  calc sMaxKick c n_max = 4 * (SuccinctWhp.cEff c + 8) * Nat.log 2 n_max := rfl
    _ ≤ slabScale n_max * slabScale n_max :=
        Nat.mul_le_mul (cEff_add_le_slabScale hth) (SuccinctWhp.log_le_scaleWhp n_max)
    _ = (slabScale n_max) ^ 2 := (sq _).symm

private theorem two_mul_sMaxKick_le_kIndepKick {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    2 * sMaxKick c n_max ≤ kIndepKick n_max := by
  have hmc := one_le_mConc c n_max
  have hk20 := mConc_mul_le_kIndepKick hth
  have hsmax := sMaxKick_le_slabScale_sq hth
  have hL2_6 : (slabScale n_max) ^ 2 ≤ (slabScale n_max) ^ 6 :=
    Nat.pow_le_pow_right (slabScale_pos n_max) (by decide)
  calc 2 * sMaxKick c n_max ≤ 20 * mConc c n_max * (slabScale n_max) ^ 6 := by nlinarith
    _ ≤ kIndepKick n_max := hk20

private theorem mConc_mul_sMax_z2Cap_le_kIndepKick {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    2 * mConc c n_max * (sMaxKick c n_max * z2CapKick c n_max) ≤ kIndepKick n_max := by
  have hk20 := mConc_mul_le_kIndepKick hth
  have hsmax := sMaxKick_le_slabScale_sq hth
  have hcap := z2CapKick_le_slabScale_sq hth
  have hprod : sMaxKick c n_max * z2CapKick c n_max ≤ (slabScale n_max) ^ 6 := by
    calc sMaxKick c n_max * z2CapKick c n_max
        ≤ (slabScale n_max) ^ 2 * (slabScale n_max) ^ 2 := Nat.mul_le_mul hsmax hcap
      _ = (slabScale n_max) ^ 4 := by ring
      _ ≤ (slabScale n_max) ^ 6 := Nat.pow_le_pow_right (slabScale_pos n_max) (by decide)
  exact (Nat.mul_le_mul_left _ hprod).trans (by
    calc 2 * mConc c n_max * (slabScale n_max) ^ 6
        ≤ 20 * mConc c n_max * (slabScale n_max) ^ 6 := by
          gcongr
          decide
      _ ≤ kIndepKick n_max := hk20)

private theorem sMaxKick_bounds {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    1 ≤ sMaxKick c n_max ∧
    sMaxKick c n_max + 1 ≤ 2 ^ (4 * Dynamic.logLogFactor n_max) ∧
    512 * n_max ^ (SuccinctWhp.cEff c + 5) ≤ 4 ^ sMaxKick c n_max := by
  have hm_24 := (by
    have := log_ge_of_kickThreshold hth
    omega : 24 ≤ Nat.log 2 n_max)
  have hcEff := cEff_add_le_slabScale hth
  have hm_le := SuccinctWhp.log_le_scaleWhp n_max
  have hell := sixtyFive_le_logLogFactor hth
  have hs1 : 1 ≤ sMaxKick c n_max := by
    unfold sMaxKick
    nlinarith
  have hs2 : sMaxKick c n_max + 1 ≤ 2 ^ (4 * Dynamic.logLogFactor n_max) := by
    have hs_sq : sMaxKick c n_max ≤ 2 ^ (2 * Dynamic.logLogFactor n_max) := by
      calc sMaxKick c n_max = 4 * (SuccinctWhp.cEff c + 8) * Nat.log 2 n_max := rfl
        _ ≤ slabScale n_max * slabScale n_max := Nat.mul_le_mul hcEff hm_le
        _ = 2 ^ (2 * Dynamic.logLogFactor n_max) := by
          unfold slabScale
          rw [← Nat.pow_add, Nat.two_mul]
    have h4 : 2 ^ (2 * Dynamic.logLogFactor n_max) + 1 ≤ 2 ^ (4 * Dynamic.logLogFactor n_max) := by
      have hsub : 2 * 2 ^ (2 * Dynamic.logLogFactor n_max) ≤
          2 ^ (4 * Dynamic.logLogFactor n_max) := by
        calc 2 * 2 ^ (2 * Dynamic.logLogFactor n_max)
            = 2 ^ (2 * Dynamic.logLogFactor n_max + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          _ ≤ 2 ^ (4 * Dynamic.logLogFactor n_max) := Nat.pow_le_pow_right two_pos (by omega)
      have hp1 : 1 ≤ 2 ^ (2 * Dynamic.logLogFactor n_max) := Nat.two_pow_pos _
      omega
    exact (Nat.add_le_add_right hs_sq 1).trans h4
  refine ⟨hs1, hs2, ?_⟩
  have hn_lt : n_max ≤ 2 ^ (Nat.log 2 n_max + 1) :=
    (Nat.lt_pow_succ_log_self Nat.one_lt_two n_max).le
  have hexp : (SuccinctWhp.cEff c + 5) * (Nat.log 2 n_max + 1) + 9 ≤ 2 * sMaxKick c n_max := by
    unfold sMaxKick
    nlinarith
  calc 512 * n_max ^ (SuccinctWhp.cEff c + 5)
      ≤ 2 ^ 9 * (2 ^ (Nat.log 2 n_max + 1)) ^ (SuccinctWhp.cEff c + 5) :=
        Nat.mul_le_mul_left 512 (Nat.pow_le_pow_left hn_lt _)
    _ = 2 ^ ((SuccinctWhp.cEff c + 5) * (Nat.log 2 n_max + 1) + 9) := by
        rw [← Nat.pow_mul, mul_comm (Nat.log 2 n_max + 1), ← Nat.pow_add, add_comm 9]
    _ ≤ 2 ^ (2 * sMaxKick c n_max) := Nat.pow_le_pow_right two_pos hexp
    _ = 4 ^ sMaxKick c n_max := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← Nat.pow_mul, mul_comm]

private theorem toOuterMeasure_seed_salt_of_bot_dens_le {c U n_max kDeg : ℕ}
    (hth : kickThreshold c ≤ n_max) (hk : kDeg ≤ kIndepKick n_max) (j : Fin 32)
    (W_set : Finset (Fin U)) (hW : #W_set ≤ 8 * n_max)
    (BadJ : (ℕ × W_set → Fin (2 ^ SuccinctWhp.bCharWhp n_max)) → Prop)
    [DecidablePred BadJ]
    (hbot : ∀ {BotJ : Type} [Fintype BotJ]
      (H : BotJ → ℕ × W_set → Fin (2 ^ SuccinctWhp.bCharWhp n_max)),
      IsKWiseIndependentHash kDeg
        (fun t2 (p : Fin (sMaxKick c n_max) × W_set) => H t2 (p.1.val, p.2)) →
      (dens ({t2 : BotJ | BadJ (H t2)} : Finset BotJ) : ℝ) ≤
        1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4))) :
    (PMF.uniformOfFintype (SingleKickSeed c U n_max)).toOuterMeasure
      {sj | BadJ fun p =>
        ⟨evalSingleSeed c U n_max j (fun _ => sj) p.1 p.2.val.val (SuccinctWhp.bCharWhp n_max),
          Nat.and_two_pow_sub_one_lt _ _⟩} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  let toW (u : Fin U) : Fin (2 ^ SuccinctWhp.w0Whp U) :=
    ⟨u.val, (u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)).trans_le
      (Nat.pow_le_pow_right two_pos (le_max_right 1 _))⟩
  let W : Finset (Fin (2 ^ SuccinctWhp.w0Whp U)) := W_set.image toW
  have hW_card : #W ≤ 8 * n_max := Finset.card_image_le.trans hW
  have hsMax_lt := sMaxKick_lt_two_pow_bCharWhp hth
  have hset_eq : {sj : SingleKickSeed c U n_max | BadJ fun p =>
      ⟨evalSingleSeed c U n_max j (fun _ => sj) p.1 p.2.val.val (SuccinctWhp.bCharWhp n_max),
        Nat.and_two_pow_sub_one_lt _ _⟩} =
      {sj : SingleKickSeed c U n_max | BadJ fun p =>
        BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) sj
          (⟨p.1 % 2 ^ SuccinctWhp.bCharWhp n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
            toW p.2.val)} := by
    ext sj
    simp only [Set.mem_ofPred]
    refine iff_of_eq (congrArg BadJ (funext fun ⟨s, u⟩ => Fin.ext ?_))
    unfold evalSingleSeed
    dsimp only
    have hu_eq : (⟨u.val.val % 2 ^ SuccinctWhp.w0Whp U,
        Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ SuccinctWhp.w0Whp U)) = toW u.val :=
      Fin.ext (Nat.mod_eq_of_lt (toW u.val).isLt)
    rw [hu_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (Fin.isLt _)]
  rw [hset_eq]
  refine toOuterMeasure_seed_bad_of_goodTop_le W _
    (toOuterMeasure_not_goodTop_single_le hth W hW_card) fun α t1 hp _ => ?_
  have hsalted := evalSalted_goodTop_kWise hth hk W hp
  let emb : Fin (sMaxKick c n_max) × W_set ↪ Fin (2 ^ SuccinctWhp.bCharWhp n_max) × W :=
    ⟨fun p => (⟨p.1.val, p.1.isLt.trans hsMax_lt⟩,
        ⟨toW p.2.val, Finset.mem_image_of_mem _ p.2.property⟩),
      fun _ _ h => Prod.ext (Fin.ext (congrArg (fun q => q.1.val) h))
        (Subtype.ext (Fin.ext (congrArg (fun q => q.2.val.val) h)))⟩
  have hh_sub := hsalted.comp (e := emb) emb.injective
  let H (t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max)) (p : ℕ × W_set) : Fin (2 ^ SuccinctWhp.bCharWhp n_max) :=
    BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (α, (t1, t2))
      (⟨p.1 % 2 ^ SuccinctWhp.bCharWhp n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩, toW p.2.val)
  have hh_H : IsKWiseIndependentHash kDeg
      (fun t2 (p : Fin (sMaxKick c n_max) × W_set) => H t2 (p.1.val, p.2)) := by
    have heq : (fun t2 (p : Fin (sMaxKick c n_max) × W_set) =>
        BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (α, (t1, t2))
          ((emb p).1, (emb p).2.val)) =
        (fun t2 (p : Fin (sMaxKick c n_max) × W_set) => H t2 (p.1.val, p.2)) := by
      funext t2 ⟨s, u⟩
      have h1 : (emb (s, u)).1 =
          ⟨s.val % 2 ^ SuccinctWhp.bCharWhp n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (s.isLt.trans hsMax_lt)).symm
      have h2 : (emb (s, u)).2.val = toW u.val := rfl
      dsimp only [H]
      rw [h1, h2]
    exact heq ▸ hh_sub
  convert hbot H hh_H

private theorem minValidSalt_eq_of_scf_iff {Q₁ Q₂ Y₁ Y₂ : Type*}
    {h₁ : ℕ × Q₁ → Y₁} {h₂ : ℕ × Q₂ → Y₂} {B₁ : Finset Q₁} {B₂ : Finset Q₂} {sMax : ℕ}
    (hcf : ∀ s < sMax, SaltCollisionFree h₁ B₁ s ↔ SaltCollisionFree h₂ B₂ s) :
    minValidSalt h₁ B₁ sMax = minValidSalt h₂ B₂ sMax := by
  classical
  unfold minValidSalt
  split_ifs with h1 h2 h2
  · exact le_antisymm
      (Nat.find_le ⟨(Nat.find_spec h2).1, (hcf _ (Nat.find_spec h2).1).mpr (Nat.find_spec h2).2⟩)
      (Nat.find_le ⟨(Nat.find_spec h1).1, (hcf _ (Nat.find_spec h1).1).mp (Nat.find_spec h1).2⟩)
  · exact absurd ⟨_, (Nat.find_spec h1).1, (hcf _ (Nat.find_spec h1).1).mp (Nat.find_spec h1).2⟩ h2
  · exact absurd ⟨_, (Nat.find_spec h2).1, (hcf _ (Nat.find_spec h2).1).mpr (Nat.find_spec h2).2⟩ h1
  · rfl

private theorem saltSearchFail_per_dens_le {BotJ : Type*} [Fintype BotJ] {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (W_set : Finset (Fin U))
    (H : BotJ → ℕ × W_set → Fin (2 ^ SuccinctWhp.bCharWhp n_max))
    (hh_ind : IsKWiseIndependentHash (2 * sMaxKick c n_max)
      (fun t (p : Fin (sMaxKick c n_max) × W_set) => H t (p.1.val, p.2)))
    (B : Finset (Fin U)) (hB_sub : B ⊆ W_set) (hB_cap : #B ≤ z2CapKick c n_max) :
    (dens ({t : BotJ | minValidSalt (maskSaltHash (bktTableExp (#B)) (fun p =>
      if hu : p.2 ∈ W_set then H t (p.1, ⟨p.2, hu⟩) else ⟨0, Nat.two_pow_pos _⟩))
      B (sMaxKick c n_max) = sMaxKick c n_max} : Finset BotJ) : ℝ) ≤
      1 / (2 * (n_max : ℝ) * (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4))) := by
  classical
  have : Nonempty BotJ := hh_ind.nonempty
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  let emb : Fin (sMaxKick c n_max) × B ↪ Fin (sMaxKick c n_max) × W_set :=
    ⟨fun p => (p.1, ⟨p.2.val, hB_sub p.2.property⟩), fun _ _ h =>
      Prod.ext (Fin.ext (congrArg (fun q => q.1.val) h))
        (Subtype.ext (congrArg (fun q => q.2.val) h))⟩
  let Hb (t : BotJ) (p : ℕ × B) : Fin (2 ^ bktTableExp (#B)) :=
    ⟨(H t (p.1, ⟨p.2.val, hB_sub p.2.property⟩)).val &&& (2 ^ bktTableExp (#B) - 1),
      Nat.and_two_pow_sub_one_lt _ _⟩
  have hcond := bktTableExp_cap_cond hth hB_cap
  have hh_mask : IsKWiseIndependentHash (2 * sMaxKick c n_max)
      (fun t (p : Fin (sMaxKick c n_max) × B) => Hb t (p.1.val, p.2)) := by
    have heq : (fun t (p : Fin (sMaxKick c n_max) × B) =>
        (⟨(H t (p.1.val, ⟨p.2.val, hB_sub p.2.property⟩)).val % 2 ^ bktTableExp (#B),
          Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ bktTableExp (#B)))) =
        (fun t (p : Fin (sMaxKick c n_max) × B) => Hb t (p.1.val, p.2)) := by
      funext t ⟨s, u⟩
      exact Fin.ext (Nat.and_two_pow_sub_one_eq_mod _ _).symm
    exact heq ▸ (hh_ind.comp (e := emb) emb.injective).mod_two_pow hcond.1
  let B' : Finset B := Finset.univ
  have hY_le : 4 * (#B') ^ 2 ≤ Fintype.card (Fin (2 ^ bktTableExp (#B))) := by
    rw [show #B' = #B by simp [B'], Fintype.card_fin]
    exact hcond.2
  have hden := dens_minValidSalt_eq_sMax_le hh_mask B' hY_le
    (by
      rw [Fintype.card_fin]
      exact Nat.two_pow_pos _)
  have hbij : ({t : BotJ | minValidSalt (maskSaltHash (bktTableExp (#B)) (fun p =>
      if hu : p.2 ∈ W_set then H t (p.1, ⟨p.2, hu⟩) else ⟨0, Nat.two_pow_pos _⟩))
      B (sMaxKick c n_max) = sMaxKick c n_max} : Finset BotJ) ⊆
      ({t : BotJ | minValidSalt (Hb t) B' (sMaxKick c n_max) = sMaxKick c n_max} :
        Finset BotJ) := by
    intro t ht
    rw [Finset.mem_filter] at ht ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hcongr : minValidSalt (maskSaltHash (bktTableExp (#B)) (fun p =>
        if hu : p.2 ∈ W_set then H t (p.1, ⟨p.2, hu⟩) else ⟨0, Nat.two_pow_pos _⟩))
        B (sMaxKick c n_max) = minValidSalt (Hb t) B' (sMaxKick c n_max) :=
      minValidSalt_eq_of_scf_iff fun s _ =>
        ⟨fun hcf u _ v _ huv => by
          simpa only [Hb, maskSaltHash, hB_sub u.property, hB_sub v.property, ↓reduceDIte] using
            hcf u.val u.property v.val v.property (fun h => huv (Subtype.ext h)),
         fun hcf u hu v hv huv => by
          simpa only [Hb, maskSaltHash, hB_sub hu, hB_sub hv, ↓reduceDIte] using
            hcf ⟨u, hu⟩ (Finset.mem_univ _) ⟨v, hv⟩ (Finset.mem_univ _)
              (fun h => huv (congrArg Subtype.val h))⟩
    rw [← hcongr]
    exact ht.2
  have hpow4 : ((1 : ℝ) / 4) ^ sMaxKick c n_max ≤
      1 / (2 * (n_max : ℝ) * (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4))) := by
    rw [one_div, one_div, inv_pow, inv_le_inv₀ (by positivity) (by positivity)]
    exact_mod_cast (show 2 * n_max * (256 * n_max ^ (SuccinctWhp.cEff c + 4)) ≤
      4 ^ sMaxKick c n_max by calc _ = 512 * n_max ^ (SuccinctWhp.cEff c + 5) := by ring
        _ ≤ 4 ^ sMaxKick c n_max := (sMaxKick_bounds hth).2.2)
  exact (((NNRat.cast_le (K := ℝ)).mpr (Finset.dens_le_dens hbij)).trans hden).trans hpow4

private theorem saltSearchFail_bot_dens_le {BotJ : Type*} [Fintype BotJ] {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (W_set : Finset (Fin U))
    (Buckets : Finset (Finset (Fin U))) (hB_sub : ∀ B ∈ Buckets, B ⊆ W_set)
    (hB_cap : ∀ B ∈ Buckets, #B ≤ z2CapKick c n_max) (hB_card : #Buckets ≤ 2 * n_max)
    (H : BotJ → ℕ × W_set → Fin (2 ^ SuccinctWhp.bCharWhp n_max))
    (hh_ind : IsKWiseIndependentHash (2 * sMaxKick c n_max)
      (fun t (p : Fin (sMaxKick c n_max) × W_set) => H t (p.1.val, p.2))) :
    (dens ({t : BotJ | ∃ B ∈ Buckets,
      minValidSalt (maskSaltHash (bktTableExp (#B)) (fun p =>
        if hu : p.2 ∈ W_set then H t (p.1, ⟨p.2, hu⟩) else ⟨0, Nat.two_pow_pos _⟩))
        B (sMaxKick c n_max) = sMaxKick c n_max} : Finset BotJ) : ℝ) ≤
      1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
  classical
  have : Nonempty BotJ := hh_ind.nonempty
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  have hbi : ({t : BotJ | ∃ B ∈ Buckets,
      minValidSalt (maskSaltHash (bktTableExp (#B)) (fun p =>
        if hu : p.2 ∈ W_set then H t (p.1, ⟨p.2, hu⟩) else ⟨0, Nat.two_pow_pos _⟩))
        B (sMaxKick c n_max) = sMaxKick c n_max} : Finset BotJ) ⊆
      Buckets.biUnion fun B => {t : BotJ |
        minValidSalt (maskSaltHash (bktTableExp (#B)) (fun p =>
          if hu : p.2 ∈ W_set then H t (p.1, ⟨p.2, hu⟩) else ⟨0, Nat.two_pow_pos _⟩))
          B (sMaxKick c n_max) = sMaxKick c n_max} := by
    intro t ht
    rw [Finset.mem_filter] at ht
    obtain ⟨B, hB, heq⟩ := ht.2
    exact Finset.mem_biUnion.mpr ⟨B, hB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
  let invD : ℝ := 1 / (2 * (n_max : ℝ) * (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)))
  calc (dens _ : ℝ)
      ≤ ((Buckets.biUnion _).dens : ℝ) := (NNRat.cast_le (K := ℝ)).mpr (Finset.dens_le_dens hbi)
    _ ≤ ∑ B ∈ Buckets, (dens _ : ℝ) :=
        ((NNRat.cast_le (K := ℝ)).mpr Finset.dens_biUnion_le).trans_eq (NNRat.cast_sum _ _)
    _ ≤ ∑ _B ∈ Buckets, invD :=
        Finset.sum_le_sum fun B hB =>
          saltSearchFail_per_dens_le hth W_set H hh_ind B (hB_sub B hB) (hB_cap B hB)
    _ = (#Buckets : ℝ) * invD := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (n_max : ℝ)) * invD :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hB_card) (by positivity)
    _ = 1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
        have hn_ne : (n_max : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        dsimp only [invD]
        field_simp [hn_ne]

/-- **Invariant salt-search failure bound (`Seeds 25, 26`)**: for any `j`-invariant bucket family
`BucketsOf` (`≤ 2 * n_max` buckets, each of size `≤ z2CapKick c n_max`), the probability that any
bucket fails to find a collision-free salt `< sMaxKick c n_max` is at most
`1 / (64 * n_max ^ (cEff c + 3))`. -/
theorem toOuterMeasure_saltSearchFail_of_inv_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (j : Fin 32) (BucketsOf : KickSeedPrefix c U n_max 32 → Finset (Finset (Fin U)))
    (hB_inv : ∀ θ s, BucketsOf (updateSeedAt j θ s) = BucketsOf θ)
    (hB_card : ∀ θ, #(BucketsOf θ) ≤ 2 * n_max)
    (hB_cap : ∀ θ, ∀ B ∈ BucketsOf θ, #B ≤ z2CapKick c n_max)
    (hU_le : ∀ θ, #((BucketsOf θ).biUnion id) ≤ 8 * n_max) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | ∃ B ∈ BucketsOf θ, kickMinValidSalt c U n_max j θ B = sMaxKick c n_max} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  refine toOuterMeasure_split_seedAt j _ fun θ₀ => ?_
  let W_set := (BucketsOf θ₀).biUnion id
  have hB_sub : ∀ B ∈ BucketsOf θ₀, B ⊆ W_set := fun B hB =>
    Finset.subset_biUnion_of_mem id hB
  let BadJ (g : ℕ × W_set → Fin (2 ^ SuccinctWhp.bCharWhp n_max)) : Prop :=
    ∃ B ∈ BucketsOf θ₀,
      minValidSalt (maskSaltHash (bktTableExp (#B)) (fun p =>
        if hu : p.2 ∈ W_set then g (p.1, ⟨p.2, hu⟩) else ⟨0, Nat.two_pow_pos _⟩))
        B (sMaxKick c n_max) = sMaxKick c n_max
  refine (MeasureTheory.measure_mono fun sj hsj => ?_).trans
    (toOuterMeasure_seed_salt_of_bot_dens_le hth (two_mul_sMaxKick_le_kIndepKick hth) j W_set
      (hU_le θ₀) BadJ fun H hh_ind =>
        saltSearchFail_bot_dens_le hth W_set (BucketsOf θ₀) hB_sub (hB_cap θ₀) (hB_card θ₀)
          H hh_ind)
  simp only [Set.mem_ofPred] at hsj
  rw [hB_inv θ₀ sj] at hsj
  obtain ⟨B, hB, heq⟩ := hsj
  refine ⟨B, hB, ?_⟩
  have hcongr : kickMinValidSalt c U n_max j (updateSeedAt j θ₀ sj) B =
      minValidSalt (maskSaltHash (bktTableExp (#B)) (fun p =>
        if hu : p.2 ∈ W_set then
          (⟨evalSingleSeed c U n_max j (fun _ => sj) p.1 p.2.val (SuccinctWhp.bCharWhp n_max),
            Nat.and_two_pow_sub_one_lt _ _⟩ : Fin (2 ^ SuccinctWhp.bCharWhp n_max))
        else ⟨0, Nat.two_pow_pos _⟩)) B (sMaxKick c n_max) := by
    refine minValidSalt_congr fun s _ u hu => Fin.ext ?_
    have huW : u ∈ W_set := hB_sub B hB hu
    simp only [kickSaltHash, maskSaltHash, kickFullSaltHash, evalSingleSeed,
      updateSeedAt_self, huW, ↓reduceDIte]
  rw [← hcongr]
  exact heq

/-- Fixed-family salt-search failure bound on any disjoint or general collection `Buckets` of
at most `2 * n_max` buckets of cardinality `≤ z2CapKick c n_max`. -/
theorem toOuterMeasure_saltSearchFail_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (j : Fin 32) (Buckets : Finset (Finset (Fin U))) (hB_card : #Buckets ≤ 2 * n_max)
    (hB_cap : ∀ B ∈ Buckets, #B ≤ z2CapKick c n_max)
    (hU_le : #(Buckets.biUnion id) ≤ 8 * n_max) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | ∃ B ∈ Buckets, kickMinValidSalt c U n_max j θ B = sMaxKick c n_max} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) :=
  toOuterMeasure_saltSearchFail_of_inv_le hth j (fun _ => Buckets) (fun _ _ => rfl)
    (fun _ => hB_card) (fun _ => hB_cap) (fun _ => hU_le)

private theorem saltConc_moment_budget {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    let D := 4 * Dynamic.logLogFactor n_max
    let μ : ℝ := 4 * (n_max : ℝ) / (D : ℝ)
    0 < D ∧ 2 * (mConc c n_max : ℝ) ≤ 3 * μ ∧ 0 < μ ∧
      (μ + μ) * (D : ℝ) = 8 * (n_max : ℝ) ∧
      2 * (3 * (mConc c n_max : ℝ) * μ / μ ^ 2) ^ mConc c n_max ≤
        1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
  intro D μ
  have hell := sixtyFive_le_logLogFactor hth
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  have hD_pos : 0 < D := by
    dsimp only [D]
    omega
  have hD_r : (0 : ℝ) < D := Nat.cast_pos.mpr hD_pos
  have hμ_pos : 0 < μ := by positivity
  have h6m : 6 * mConc c n_max * D ≤ 4 * n_max := by
    have hmc_sq : mConc c n_max ≤ (slabScale n_max) ^ 2 :=
      mConc_scaled_le_slabScale_sq hth (k := 1) (by decide) |>.trans' (by omega)
    have hD_le : D ≤ slabScale n_max := by
      have hsq := sq_le_two_pow_pred (Dynamic.logLogFactor n_max) (by omega)
      have hpow : 2 ^ (Dynamic.logLogFactor n_max - 1) ≤ slabScale n_max := by
        unfold slabScale
        exact Nat.pow_le_pow_right two_pos (by omega)
      have h4ell : 4 * Dynamic.logLogFactor n_max ≤ Dynamic.logLogFactor n_max ^ 2 := by
        nlinarith
      calc D = 4 * Dynamic.logLogFactor n_max := rfl
        _ ≤ Dynamic.logLogFactor n_max ^ 2 := h4ell
        _ ≤ 2 ^ (Dynamic.logLogFactor n_max - 1) := hsq
        _ ≤ slabScale n_max := hpow
    have hn_L12 : (slabScale n_max) ^ 12 ≤ n_max := by
      have hF : 1 ≤ SuccinctWhp.numBucketsWhp n_max := Nat.two_pow_pos _
      calc (slabScale n_max) ^ 12 = 1 * (slabScale n_max) ^ 12 := (Nat.one_mul _).symm
        _ ≤ SuccinctWhp.numBucketsWhp n_max * (slabScale n_max) ^ 12 :=
          Nat.mul_le_mul_right _ hF
        _ ≤ n_max := numFac_mul_scale_pow12_le hth
    have hpow_le : 6 * (slabScale n_max) ^ 3 ≤ 4 * (slabScale n_max) ^ 12 := by
      have hL_ge : 2 ≤ slabScale n_max := by
        unfold slabScale
        exact (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right two_pos (by omega))
      have h9 : 6 ≤ (slabScale n_max) ^ 9 :=
        (by decide : 6 ≤ 2 ^ 9).trans (Nat.pow_le_pow_left hL_ge 9)
      calc 6 * (slabScale n_max) ^ 3 ≤ (slabScale n_max) ^ 9 * (slabScale n_max) ^ 3 :=
            Nat.mul_le_mul_right _ h9
        _ = (slabScale n_max) ^ 12 := by ring
        _ ≤ 4 * (slabScale n_max) ^ 12 := by omega
    calc 6 * mConc c n_max * D ≤ 6 * (slabScale n_max) ^ 2 * slabScale n_max := by gcongr
      _ = 6 * (slabScale n_max) ^ 3 := by ring
      _ ≤ 4 * (slabScale n_max) ^ 12 := hpow_le
      _ ≤ 4 * n_max := Nat.mul_le_mul_left 4 hn_L12
  have h6m_le : 6 * (mConc c n_max : ℝ) ≤ μ := by
    dsimp only [μ]
    rw [le_div_iff₀ hD_r]
    exact_mod_cast h6m
  refine ⟨hD_pos, by linarith, hμ_pos, by
    dsimp only [μ]
    field_simp [hD_r.ne']
    norm_num, ?_⟩
  have hrat : 3 * (mConc c n_max : ℝ) * μ / μ ^ 2 ≤ 1 / 2 := by
    rw [sq, mul_div_mul_right _ _ hμ_pos.ne', div_le_div_iff₀ hμ_pos (by norm_num)]
    linarith
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrat _) (by norm_num)).trans
    ((two_mul_half_pow_mConc_le hth).trans (inv_256_pow_five_le_four hth))

private theorem filter_attach_eq_card {α : Type*} [DecidableEq α] (W : Finset α)
    (Buckets : Finset (Finset α)) (hB_sub : ∀ B ∈ Buckets, B ⊆ W)
    (hB_disj : (Buckets : Set (Finset α)).PairwiseDisjoint id) :
    (∀ B ∈ Buckets, #(W.attach.filter fun u => u.val ∈ B) = #B) ∧
    ((Buckets : Set (Finset α)).PairwiseDisjoint fun B => W.attach.filter fun u => u.val ∈ B) := by
  refine ⟨fun B hB => Finset.card_bij (fun u _ => u.val)
    (fun u hu => (Finset.mem_filter.mp hu).2) (fun _ _ _ _ h => Subtype.ext h)
    fun u hu => ⟨⟨u, hB_sub B hB hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hu⟩, rfl⟩,
    fun B₁ h1 B₂ h2 hne => Finset.disjoint_left.mpr fun u hu1 hu2 =>
      Finset.disjoint_left.mp (hB_disj h1 h2 hne)
        (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hu2).2⟩

private theorem saltBitLenSum_restrict_eq {c U n_max : ℕ}
    (W_set : Finset (Fin U)) (B : Finset (Fin U)) (hB : B ⊆ W_set)
    (h : ℕ × W_set → Fin (2 ^ SuccinctWhp.bCharWhp n_max)) :
    minValidSalt (maskSaltHash (bktTableExp (#B)) h) (W_set.attach.filter fun u => u.val ∈ B)
      (sMaxKick c n_max) =
      minValidSalt (maskSaltHash (bktTableExp (#B)) (fun p =>
        if hu : p.2 ∈ W_set then h (p.1, ⟨p.2, hu⟩) else ⟨0, Nat.two_pow_pos _⟩))
        B (sMaxKick c n_max) :=
  minValidSalt_eq_of_scf_iff fun s _ =>
    ⟨fun hcf u hu v hv huv => by
      simpa only [maskSaltHash, hB hu, hB hv, ↓reduceDIte] using
        hcf ⟨u, hB hu⟩ (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hu⟩)
          ⟨v, hB hv⟩ (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hv⟩)
          (fun h => huv (congrArg Subtype.val h)),
     fun hcf u hu v hv huv => by
      simpa only [maskSaltHash, (Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2,
        u.property, v.property, ↓reduceDIte] using hcf u.val (Finset.mem_filter.mp hu).2 v.val
          (Finset.mem_filter.mp hv).2 (fun h => huv (Subtype.ext h))⟩

private theorem one_le_z2CapKick (c n_max : ℕ) : 1 ≤ z2CapKick c n_max := by
  unfold z2CapKick
  exact (by decide : 1 ≤ 4 * 1 * 4).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) (Nat.le_add_left 4 _))

private theorem salt_mu_mul_D_eq (n_max : ℕ) (hD_pos : 0 < 4 * Dynamic.logLogFactor n_max) :
    (4 * (n_max : ℝ) / ((4 * Dynamic.logLogFactor n_max : ℕ) : ℝ)) *
      ((4 * Dynamic.logLogFactor n_max : ℕ) : ℝ) = 4 * (n_max : ℝ) := by
  have hD_r : (0 : ℝ) < (4 * Dynamic.logLogFactor n_max : ℕ) := Nat.cast_pos.mpr hD_pos
  field_simp [hD_r.ne']

private theorem saltBitLenSum_bot_dens_le {BotJ : Type*} [Fintype BotJ] {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (W_set : Finset (Fin U))
    (Buckets : Finset (Finset (Fin U))) (hB_sub : ∀ B ∈ Buckets, B ⊆ W_set)
    (hB_cap : ∀ B ∈ Buckets, #B ≤ z2CapKick c n_max)
    (hB_disj : (Buckets : Set (Finset (Fin U))).PairwiseDisjoint id)
    (hB_card : #Buckets ≤ 2 * n_max)
    (H : BotJ → ℕ × W_set → Fin (2 ^ SuccinctWhp.bCharWhp n_max))
    (hh_ind : IsKWiseIndependentHash
      (2 * mConc c n_max * (sMaxKick c n_max * z2CapKick c n_max))
      (fun t (p : Fin (sMaxKick c n_max) × W_set) => H t (p.1.val, p.2))) :
    (dens ({t : BotJ | 8 * n_max < ∑ B ∈ Buckets, Nat.log 2 (minValidSalt
      (maskSaltHash (bktTableExp (#B)) (fun p =>
        if hu : p.2 ∈ W_set then H t (p.1, ⟨p.2, hu⟩) else ⟨0, Nat.two_pow_pos _⟩))
      B (sMaxKick c n_max) + 1)} : Finset BotJ) : ℝ) ≤
      1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
  classical
  have : Nonempty BotJ := hh_ind.nonempty
  obtain ⟨hD_pos, hmμ, hμ_pos, h8n, hpow⟩ := saltConc_moment_budget hth
  obtain ⟨hB'_card, hB'_disj⟩ := filter_attach_eq_card W_set Buckets hB_sub hB_disj
  have hI_le : (#Buckets : ℝ) ≤
      (4 * (n_max : ℝ) / ((4 * Dynamic.logLogFactor n_max : ℕ) : ℝ)) *
        ((4 * Dynamic.logLogFactor n_max : ℕ) : ℝ) :=
    ((by exact_mod_cast hB_card : (#Buckets : ℝ) ≤ 2 * n_max).trans (by linarith)).trans_eq
      (salt_mu_mul_D_eq n_max hD_pos).symm
  have hd := dens_sum_log_minValidSalt_gt_le (one_le_mConc c n_max) hD_pos
    (sMaxKick_bounds hth).2.1 hh_ind le_rfl (one_le_z2CapKick c n_max) Buckets
    (fun B => W_set.attach.filter fun u => u.val ∈ B)
    (fun B hB => (hB'_card B hB).le.trans (hB_cap B hB))
    hB'_disj (fun B hB => by
      rw [hB'_card B hB]
      exact bktTableExp_cap_cond hth (hB_cap B hB)) hI_le hmμ hμ_pos (maskExp := bktTableExp)
  refine ((NNRat.cast_le (K := ℝ)).mpr (Finset.dens_le_dens fun t ht => ?_)).trans
    (hd.trans hpow)
  rw [Finset.mem_filter] at ht ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [h8n]
  have hsum : ∑ B ∈ Buckets, (Nat.log 2 (minValidSalt (maskSaltHash (bktTableExp
      (#(W_set.attach.filter fun u => u.val ∈ B))) (H t))
      (W_set.attach.filter fun u => u.val ∈ B) (sMaxKick c n_max) + 1) : ℝ) =
      ∑ B ∈ Buckets, (Nat.log 2 (minValidSalt (maskSaltHash (bktTableExp (#B)) (fun p =>
        if hu : p.2 ∈ W_set then H t (p.1, ⟨p.2, hu⟩) else ⟨0, Nat.two_pow_pos _⟩))
        B (sMaxKick c n_max) + 1) : ℝ) :=
    Finset.sum_congr rfl fun B hB => by
      rw [hB'_card B hB, saltBitLenSum_restrict_eq W_set B (hB_sub B hB) (H t)]
  rw [hsum]
  exact_mod_cast ht.2

/-- **Invariant salted bit-length sum bound (`Seeds 25, 26`)**: for any `j`-invariant pairwise
disjoint family `BucketsOf θ` (`≤ 2 * n_max` buckets, each of size `≤ z2CapKick c n_max`),
`∑ B ∈ BucketsOf θ, Nat.log 2 (kickMinValidSalt ... B + 1) ≤ 8 * n_max` outside probability
`1 / (64 * n_max ^ (cEff c + 3))`. -/
theorem toOuterMeasure_saltBitLenSum_of_inv_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (j : Fin 32) (BucketsOf : KickSeedPrefix c U n_max 32 → Finset (Finset (Fin U)))
    (hB_inv : ∀ θ s, BucketsOf (updateSeedAt j θ s) = BucketsOf θ)
    (hB_disj : ∀ θ, (BucketsOf θ : Set (Finset (Fin U))).PairwiseDisjoint id)
    (hB_card : ∀ θ, #(BucketsOf θ) ≤ 2 * n_max)
    (hB_cap : ∀ θ, ∀ B ∈ BucketsOf θ, #B ≤ z2CapKick c n_max)
    (hU_le : ∀ θ, #((BucketsOf θ).biUnion id) ≤ 8 * n_max) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | 8 * n_max < ∑ B ∈ BucketsOf θ, Nat.log 2 (kickMinValidSalt c U n_max j θ B + 1)} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  refine toOuterMeasure_split_seedAt j _ fun θ₀ => ?_
  let W_set := (BucketsOf θ₀).biUnion id
  have hB_sub : ∀ B ∈ BucketsOf θ₀, B ⊆ W_set := fun B hB =>
    Finset.subset_biUnion_of_mem id hB
  let BadJ (g : ℕ × W_set → Fin (2 ^ SuccinctWhp.bCharWhp n_max)) : Prop :=
    8 * n_max < ∑ B ∈ BucketsOf θ₀, Nat.log 2 (minValidSalt
      (maskSaltHash (bktTableExp (#B)) (fun p =>
        if hu : p.2 ∈ W_set then g (p.1, ⟨p.2, hu⟩) else ⟨0, Nat.two_pow_pos _⟩))
      B (sMaxKick c n_max) + 1)
  refine (MeasureTheory.measure_mono fun sj hsj => ?_).trans
    (toOuterMeasure_seed_salt_of_bot_dens_le hth (mConc_mul_sMax_z2Cap_le_kIndepKick hth) j
      W_set (hU_le θ₀) BadJ fun H hh_ind =>
        saltBitLenSum_bot_dens_le hth W_set (BucketsOf θ₀) hB_sub (hB_cap θ₀) (hB_disj θ₀)
          (hB_card θ₀) H hh_ind)
  simp only [Set.mem_ofPred] at hsj
  rw [hB_inv θ₀ sj] at hsj
  refine hsj.trans_le (Nat.le_of_eq (Finset.sum_congr rfl fun B hB => ?_))
  congr 2
  refine minValidSalt_congr fun s _ u hu => Fin.ext ?_
  have huW : u ∈ W_set := hB_sub B hB hu
  simp only [kickSaltHash, maskSaltHash, kickFullSaltHash, evalSingleSeed,
    updateSeedAt_self, huW, ↓reduceDIte]

/-- Fixed-family salted bit-length sum bound for any pairwise disjoint bucket collection `Buckets`
(`#Buckets ≤ 2 * n_max`, each `≤ z2CapKick c n_max`). -/
theorem toOuterMeasure_saltBitLenSum_gt_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (j : Fin 32) (Buckets : Finset (Finset (Fin U)))
    (hB_disj : (Buckets : Set (Finset (Fin U))).PairwiseDisjoint id)
    (hB_card : #Buckets ≤ 2 * n_max) (hB_cap : ∀ B ∈ Buckets, #B ≤ z2CapKick c n_max)
    (hU_le : #(Buckets.biUnion id) ≤ 8 * n_max) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | 8 * n_max < ∑ B ∈ Buckets, Nat.log 2 (kickMinValidSalt c U n_max j θ B + 1)} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) :=
  toOuterMeasure_saltBitLenSum_of_inv_le hth j (fun _ => Buckets) (fun _ _ => rfl)
    (fun _ => hB_disj) (fun _ => hB_card) (fun _ => hB_cap) (fun _ => hU_le)

private theorem nonOverflowSPrefBuckets_props {c U n_max : ℕ}
    (θ : KickSeedPrefix c U n_max 32) (Z_pot : Finset (Fin U)) (hZ : #Z_pot ≤ 2 * n_max) :
    let Bk := nonOverflowSPrefBuckets c U n_max θ Z_pot
    (Bk : Set (Finset (Fin U))).PairwiseDisjoint id ∧
    (∀ B ∈ Bk, B ⊆ Z_pot ∧ 2 ≤ #B ∧ #B ≤ bktCapKick n_max) ∧
    (Bk.biUnion id ⊆ Z_pot) ∧
    ∑ B ∈ Bk, ((#B : ℝ) + 1) ≤ 4 * (n_max : ℝ) := by
  classical
  let Bk := nonOverflowSPrefBuckets c U n_max θ Z_pot
  have hmem : ∀ B ∈ Bk, B ⊆ Z_pot ∧ 2 ≤ #B ∧ #B ≤ bktCapKick n_max := by
    intro B hB
    obtain ⟨himg, h2, hcap⟩ := Finset.mem_filter.mp hB
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp himg
    exact ⟨Finset.filter_subset _ _, h2, hcap⟩
  have hdisj : (Bk : Set (Finset (Fin U))).PairwiseDisjoint id := by
    intro B₁ h1 B₂ h2 hne
    change Disjoint B₁ B₂
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    obtain ⟨himg1, _⟩ := Finset.mem_filter.mp h1
    obtain ⟨himg2, _⟩ := Finset.mem_filter.mp h2
    obtain ⟨⟨f₁, cl₁, sp₁⟩, _, rfl⟩ := Finset.mem_image.mp himg1
    obtain ⟨⟨f₂, cl₂, sp₂⟩, _, rfl⟩ := Finset.mem_image.mp himg2
    obtain ⟨_, hf1, hcl1, hsp1⟩ := Finset.mem_filter.mp hu1
    obtain ⟨_, hf2, hcl2, hsp2⟩ := Finset.mem_filter.mp hu2
    have hf : f₁ = f₂ := Fin.ext (hf1.symm.trans hf2)
    have hcl : cl₁ = cl₂ := Fin.ext (hcl1.symm.trans hcl2)
    have hsp : sp₁ = sp₂ := Fin.ext (hsp1.symm.trans hsp2)
    subst hf hcl hsp
    exact hne rfl
  have hbi : Bk.biUnion id ⊆ Z_pot := Finset.biUnion_subset.mpr fun B hB => (hmem B hB).1
  have hsum_card : ∑ B ∈ Bk, #B = #(Bk.biUnion id) :=
    (Finset.card_biUnion (fun B₁ h1 B₂ h2 hne => hdisj h1 h2 hne)).symm
  have hsum_le : ∑ B ∈ Bk, (#B + 1) ≤ 2 * #Z_pot := by
    calc ∑ B ∈ Bk, (#B + 1) ≤ ∑ B ∈ Bk, 2 * #B := Finset.sum_le_sum fun B hB => by
          have := (hmem B hB).2.1
          omega
      _ = 2 * ∑ B ∈ Bk, #B := (Finset.mul_sum _ _ _).symm
      _ = 2 * #(Bk.biUnion id) := by rw [hsum_card]
      _ ≤ 2 * #Z_pot := Nat.mul_le_mul_left 2 (Finset.card_le_card hbi)
  have hsum_r : ∑ B ∈ Bk, ((#B : ℝ) + 1) ≤ 4 * (n_max : ℝ) := by
    have h4 : ∑ B ∈ Bk, (#B + 1) ≤ 4 * n_max := hsum_le.trans (by omega)
    exact_mod_cast (by simpa only [Nat.cast_sum, Nat.cast_add, Nat.cast_one] using h4)
  exact ⟨hdisj, hmem, hbi, hsum_r⟩

private theorem supMinValidSaltMasked_eq_of_bij {Q₁ Q₂ : Type*}
    {bExp : ℕ} (fExp : ℕ → ℕ) (h₁ : ℕ × Q₁ → Fin (2 ^ bExp)) (h₂ : ℕ × Q₂ → Fin (2 ^ bExp))
    (S₁ : Finset Q₁) (S₂ : Finset Q₂) (sMax : ℕ) (i : Q₁ → Q₂)
    (hi_mem : ∀ u ∈ S₁, i u ∈ S₂) (hi_inj : Function.Injective i)
    (hi_surj : ∀ v ∈ S₂, ∃ u ∈ S₁, i u = v) (hi_eq : ∀ s, ∀ u ∈ S₁, h₁ (s, u) = h₂ (s, i u)) :
    supMinValidSaltMasked fExp h₁ S₁ sMax = supMinValidSaltMasked fExp h₂ S₂ sMax := by
  classical
  have hmv (Q' : Finset Q₁) (hQ' : Q' ⊆ S₁) :
      minValidSalt (maskSaltHash (fExp (#Q')) h₁) Q' sMax =
        minValidSalt (maskSaltHash (fExp (#(Q'.image i))) h₂) (Q'.image i) sMax := by
    have hcard : #(Q'.image i) = #Q' := Finset.card_image_of_injective Q' hi_inj
    refine minValidSalt_eq_of_scf_iff fun s _ => ⟨fun hcf x hx y hy hxy heq => ?_,
      fun hcf u hu v hv huv heq => hcf (i u) (Finset.mem_image_of_mem i hu) (i v)
        (Finset.mem_image_of_mem i hv) (fun h => huv (hi_inj h)) ?_⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact hcf u hu v hv (fun h => hxy (congrArg i h)) (Fin.ext (by
        simpa only [maskSaltHash, hcard, hi_eq s u (hQ' hu), hi_eq s v (hQ' hv), Fin.ext_iff]
          using congrArg Fin.val heq))
    · exact Fin.ext (by
        simpa only [maskSaltHash, hcard, hi_eq s u (hQ' hu), hi_eq s v (hQ' hv), Fin.ext_iff]
          using congrArg Fin.val heq)
  unfold supMinValidSaltMasked
  refine le_antisymm (Finset.sup_le fun Q' hQ' => ?_) (Finset.sup_le fun R hR => ?_)
  · obtain ⟨hsub, h2⟩ := Finset.mem_filter.mp hQ'
    have hsub' := Finset.mem_powerset.mp hsub
    have hmem : Q'.image i ∈ S₂.powerset.filter fun R => 2 ≤ #R := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.image_subset_iff.mpr fun u hu => hi_mem u (hsub' hu)),
        (Finset.card_image_of_injective Q' hi_inj).symm ▸ h2⟩
    exact (hmv Q' hsub').le.trans
      (Finset.le_sup (f := fun T => minValidSalt (maskSaltHash (fExp #T) h₂) T sMax) hmem)
  · obtain ⟨hsub, h2⟩ := Finset.mem_filter.mp hR
    let Q' := S₁.filter fun u => i u ∈ R
    have himg : Q'.image i = R := Finset.ext fun v =>
      ⟨fun hv => by
        obtain ⟨_, hu, heq⟩ := Finset.mem_image.mp hv
        exact heq ▸ (Finset.mem_filter.mp hu).2,
       fun hv => by
        obtain ⟨u, huS, heq⟩ := hi_surj v (Finset.mem_powerset.mp hsub hv)
        exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huS, heq.symm ▸ hv⟩, heq⟩⟩
    have hmem : Q' ∈ S₁.powerset.filter fun T => 2 ≤ #T := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), by
        rw [← Finset.card_image_of_injective Q' hi_inj, himg]
        exact h2⟩
    refine (le_of_eq ?_).trans
      (Finset.le_sup (f := fun T => minValidSalt (maskSaltHash (fExp #T) h₁) T sMax) hmem)
    rw [← himg]
    exact (hmv Q' (Finset.filter_subset _ _)).symm

private theorem supMinValidSaltMasked_eq_restrict {c U n_max : ℕ}
    (W_set B : Finset (Fin U)) (hB : B ⊆ W_set)
    (h : ℕ × W_set → Fin (2 ^ SuccinctWhp.bCharWhp n_max)) :
    supMinValidSaltMasked bktTableExp h (W_set.attach.filter fun u => u.val ∈ B)
        (sMaxKick c n_max) =
      supMinValidSaltMasked bktTableExp (fun p =>
        if hu : p.2 ∈ W_set then h (p.1, ⟨p.2, hu⟩) else ⟨0, Nat.two_pow_pos _⟩)
        B (sMaxKick c n_max) :=
  supMinValidSaltMasked_eq_of_bij bktTableExp _ _ _ _ _ Subtype.val
    (fun _ hu => (Finset.mem_filter.mp hu).2) Subtype.val_injective
    (fun v hv => ⟨⟨v, hB hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hv⟩, rfl⟩)
    fun _ u _ => by simp only [u.property, ↓reduceDIte]

private theorem supSaltLogSum_bot_dens_le {BotJ : Type*} [Fintype BotJ] {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (W_set : Finset (Fin U))
    (Buckets : Finset (Finset (Fin U))) (hB_sub : ∀ B ∈ Buckets, B ⊆ W_set)
    (hB_cap : ∀ B ∈ Buckets, #B ≤ z2CapKick c n_max)
    (hB_disj : (Buckets : Set (Finset (Fin U))).PairwiseDisjoint id)
    (hSum_le : ∑ B ∈ Buckets, ((#B : ℝ) + 1) ≤ 4 * (n_max : ℝ))
    (H : BotJ → ℕ × W_set → Fin (2 ^ SuccinctWhp.bCharWhp n_max))
    (hh_ind : IsKWiseIndependentHash
      (2 * mConc c n_max * (sMaxKick c n_max * z2CapKick c n_max))
      (fun t (p : Fin (sMaxKick c n_max) × W_set) => H t (p.1.val, p.2))) :
    (dens ({t : BotJ | 8 * n_max < ∑ B ∈ Buckets, Nat.log 2 (supMinValidSaltMasked bktTableExp
      (fun p => if hu : p.2 ∈ W_set then H t (p.1, ⟨p.2, hu⟩) else ⟨0, Nat.two_pow_pos _⟩)
      B (sMaxKick c n_max) + 1)} : Finset BotJ) : ℝ) ≤
      1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
  classical
  have : Nonempty BotJ := hh_ind.nonempty
  obtain ⟨hD_pos, hmμ, hμ_pos, h8n, hpow⟩ := saltConc_moment_budget hth
  let B' (B : Finset (Fin U)) : Finset W_set := W_set.attach.filter fun u => u.val ∈ B
  obtain ⟨hB'_card, hB'_disj⟩ := filter_attach_eq_card W_set Buckets hB_sub hB_disj
  have hI_le : ∑ B ∈ Buckets, ((#(B' B) : ℝ) + 1) ≤
      (4 * (n_max : ℝ) / ((4 * Dynamic.logLogFactor n_max : ℕ) : ℝ)) *
        ((4 * Dynamic.logLogFactor n_max : ℕ) : ℝ) :=
    ((Finset.sum_congr rfl fun B hB => by rw [hB'_card B hB]).trans_le hSum_le).trans_eq
      (salt_mu_mul_D_eq n_max hD_pos).symm
  have hd := dens_sum_log_supMinValidSalt_gt_le (one_le_mConc c n_max) hD_pos
    (sMaxKick_bounds hth).2.1 hh_ind le_rfl (one_le_z2CapKick c n_max) Buckets B'
    (fun B hB => (hB'_card B hB).le.trans (hB_cap B hB))
    hB'_disj (fun _ _ hm' => bktTableExp_cap_cond hth hm')
    hI_le hmμ hμ_pos (maskExp := bktTableExp)
  refine ((NNRat.cast_le (K := ℝ)).mpr (Finset.dens_le_dens fun t ht => ?_)).trans
    (hd.trans hpow)
  rw [Finset.mem_filter] at ht ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [h8n]
  have hsum : ∑ B ∈ Buckets, (Nat.log 2 (supMinValidSaltMasked bktTableExp (H t) (B' B)
      (sMaxKick c n_max) + 1) : ℝ) =
      ∑ B ∈ Buckets, (Nat.log 2 (supMinValidSaltMasked bktTableExp (fun p =>
        if hu : p.2 ∈ W_set then H t (p.1, ⟨p.2, hu⟩) else ⟨0, Nat.two_pow_pos _⟩)
        B (sMaxKick c n_max) + 1) : ℝ) :=
    Finset.sum_congr rfl fun B hB => by
      rw [supMinValidSaltMasked_eq_restrict W_set B (hB_sub B hB) (H t)]
  rw [hsum]
  exact_mod_cast ht.2

/-- **High-probability subset-supremum salt bit-length sum bound (`Seed 25`)**: for any
candidate set `Z_pot` (`#Z_pot ≤ 2 * n_max`), the sum of `Nat.log 2 (supMinValidSalt ... + 1)`
across all non-overflowing multi-item Zone-1 `sPref` buckets is at most `8 * n_max` outside
probability `1 / (64 * n_max ^ (cEff c + 3))`. -/
theorem toOuterMeasure_supSaltLogSum_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (Z_pot : Finset (Fin U)) (hZ : #Z_pot ≤ 2 * n_max) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | 8 * n_max < ∑ B ∈ nonOverflowSPrefBuckets c U n_max θ Z_pot,
        Nat.log 2 (supMinValidSalt c U n_max 25 θ B + 1)} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  refine toOuterMeasure_split_seedAt 25 _ fun θ₀ => ?_
  let Bk := nonOverflowSPrefBuckets c U n_max θ₀ Z_pot
  obtain ⟨hdisj, hmem, hbi, hSum⟩ := nonOverflowSPrefBuckets_props θ₀ Z_pot hZ
  have hBk_inv : ∀ s25 : SingleKickSeed c U n_max,
      nonOverflowSPrefBuckets c U n_max (updateSeedAt 25 θ₀ s25) Z_pot = Bk := fun s25 => by
    ext B
    simp only [Bk, nonOverflowSPrefBuckets, Finset.mem_filter, Finset.mem_image]
    refine and_congr_left fun _ => exists_congr fun (f, cl, sp) => and_congr_right fun _ => ?_
    have hflt : {u ∈ Z_pot | (encodeKey c U n_max (updateSeedAt 25 θ₀ s25) u).fac = f.val ∧
          (encodeKey c U n_max (updateSeedAt 25 θ₀ s25) u).cLocal = cl.val ∧
          (encodeKey c U n_max (updateSeedAt 25 θ₀ s25) u).sPref = sp.val} =
        {u ∈ Z_pot | (encodeKey c U n_max θ₀ u).fac = f.val ∧
          (encodeKey c U n_max θ₀ u).cLocal = cl.val ∧
          (encodeKey c U n_max θ₀ u).sPref = sp.val} :=
      Finset.filter_congr fun u _ => by
        rw [encodeKey_updateSeedAt_eq (j := 25) (by decide) θ₀ s25 u]
    exact Iff.of_eq (congrArg (· = B) hflt)
  let Bad25 (g : ℕ × Z_pot → Fin (2 ^ SuccinctWhp.bCharWhp n_max)) : Prop :=
    8 * n_max < ∑ B ∈ Bk, Nat.log 2 (supMinValidSaltMasked bktTableExp (fun p =>
      if hu : p.2 ∈ Z_pot then g (p.1, ⟨p.2, hu⟩) else ⟨0, Nat.two_pow_pos _⟩)
      B (sMaxKick c n_max) + 1)
  refine (MeasureTheory.measure_mono fun s25 hs25 => ?_).trans
    (toOuterMeasure_seed_salt_of_bot_dens_le hth (mConc_mul_sMax_z2Cap_le_kIndepKick hth) 25
      Z_pot (hZ.trans (by omega)) Bad25 fun H hh_ind =>
        supSaltLogSum_bot_dens_le hth Z_pot Bk (fun B hB => (hmem B hB).1)
          (fun B hB => (hmem B hB).2.2.trans (bktCapKick_le_z2CapKick hth)) hdisj hSum H hh_ind)
  simp only [Set.mem_ofPred] at hs25
  rw [hBk_inv s25] at hs25
  refine hs25.trans_le (Nat.le_of_eq (Finset.sum_congr rfl fun B hB => ?_))
  congr 2
  refine supMinValidSaltMasked_congr bktTableExp fun s _ u hu => Fin.ext ?_
  have huZ := (hmem B hB).1 hu
  simp only [kickFullSaltHash, evalSingleSeed, updateSeedAt_self, huZ, ↓reduceDIte]

/-! ## Section 5: Expected bucket-rebuild work (`O(1)` updates in Zone 1 and Zone 2) -/

/-- Worst-case `(#B') ^ 3 * (kickMinValidSalt B' + 1)` across all multi-item subsets `B' ⊆ B`
(`2 ≤ #B'`). -/
@[expose] noncomputable def bktSubWork (c U n_max : ℕ) (j : Fin 32)
    (θ : KickSeedPrefix c U n_max 32) (B : Finset (Fin U)) : ℕ :=
  (B.powerset.filter fun B' => 2 ≤ #B').sup fun B' =>
    (#B') ^ 3 * (kickMinValidSalt c U n_max j θ B' + 1)

/-- Any multi-item subset `B' ⊆ B` (`2 ≤ #B'`) has `(#B') ^ 3 * (kickMinValidSalt B' + 1)` bounded
by `bktSubWork B`. -/
theorem le_bktSubWork {c U n_max : ℕ} (j : Fin 32) (θ : KickSeedPrefix c U n_max 32)
    {B' B : Finset (Fin U)} (hsub : B' ⊆ B) (h2 : 2 ≤ #B') :
    (#B') ^ 3 * (kickMinValidSalt c U n_max j θ B' + 1) ≤ bktSubWork c U n_max j θ B := by
  unfold bktSubWork
  exact Finset.le_sup
    (f := fun B' => (#B') ^ 3 * (kickMinValidSalt c U n_max j θ B' + 1))
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, h2⟩)

open Classical in
private theorem goodTop_fail_expect_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (W : Finset (Fin (2 ^ SuccinctWhp.w0Whp U))) (hW : #W ≤ 8 * n_max) :
    𝔼 p : Fin (2 ^ (SuccinctWhp.w0Whp U - 1)) ×
        DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max),
      (if ¬ BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (kIndepKick n_max) W p.1 p.2 then (1 : ℝ) else 0) ≤
      1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
  classical
  let e := (Equiv.prodAssoc (Fin (2 ^ (SuccinctWhp.w0Whp U - 1)))
    (DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max))
    (DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max))).symm
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  have hmap : (PMF.uniformOfFintype (SingleKickSeed c U n_max)).map (Prod.fst ∘ e) =
      PMF.uniformOfFintype _ := by
    rw [← PMF.map_comp, PMF.uniformOfFintype_map_equiv e]
    exact Cslib.Probability.PMF.uniformOfFintype_prod_map_fst
  have hbad_meas : (PMF.uniformOfFintype _).toOuterMeasure
      {p : Fin (2 ^ (SuccinctWhp.w0Whp U - 1)) ×
          DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max) |
        ¬ BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (kIndepKick n_max) W p.1 p.2} ≤
      1 / (256 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4)) := by
    rw [← hmap, PMF.toOuterMeasure_map_apply]
    have hset : (Prod.fst ∘ e) ⁻¹' {p : Fin (2 ^ (SuccinctWhp.w0Whp U - 1)) ×
        DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max) |
        ¬ BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (kIndepKick n_max) W p.1 p.2} =
        {s : SingleKickSeed c U n_max |
          ¬ BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
            (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
            (kIndepKick n_max) W s.alpha s.top} :=
      Set.ext fun ⟨_, _, _⟩ => Iff.rfl
    rw [hset]
    exact (toOuterMeasure_not_goodTop_single_le hth W hW).trans_eq (by
      push_cast
      rfl)
  rw [Fintype.expect_boole, Finset.dens_eq_card_div_card]
  push_cast
  have htoReal : ((Finset.univ.filter fun i : Fin (2 ^ (SuccinctWhp.w0Whp U - 1)) ×
        DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max) =>
        ¬ BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (kIndepKick n_max) W i.1 i.2).card : ℝ) /
        Fintype.card (Fin (2 ^ (SuccinctWhp.w0Whp U - 1)) ×
          DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max)) =
      ((PMF.uniformOfFintype _).toOuterMeasure
        {p : Fin (2 ^ (SuccinctWhp.w0Whp U - 1)) ×
            DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max) |
          ¬ BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
            (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
            (kIndepKick n_max) W p.1 p.2}).toReal := by
    simpa only [Set.mem_ofPred_eq] using
      (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal
      {p : Fin (2 ^ (SuccinctWhp.w0Whp U - 1)) ×
          DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max) |
        ¬ BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (kIndepKick n_max) W p.1 p.2}).symm
  rw [htoReal]
  have hne : (1 / (256 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4))) ≠ ⊤ := by
    simp [hn_pos.ne']
  refine (ENNReal.toReal_mono hne hbad_meas).trans_eq ?_
  simp

private theorem expect_seed_bad_top_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (W : Finset (Fin (2 ^ SuccinctWhp.w0Whp U))) (hW : #W ≤ 8 * n_max)
    (g : SingleKickSeed c U n_max → ℝ) {G_max B_good : ℝ}
    (hB_nn : 0 ≤ B_good) (hG_nn : 0 ≤ G_max) (hg_le : ∀ s, g s ≤ G_max)
    (hG_bound : G_max ≤ 256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4))
    (hgood : ∀ (α : Fin (2 ^ (SuccinctWhp.w0Whp U - 1)))
      (t1 : DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max)),
      BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
        (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
        (kIndepKick n_max) W α t1 →
      𝔼 t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max),
        g (α, (t1, t2)) ≤ B_good) :
    𝔼 s : SingleKickSeed c U n_max, g s ≤ B_good + 1 := by
  classical
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  let e := (Equiv.prodAssoc (Fin (2 ^ (SuccinctWhp.w0Whp U - 1)))
    (DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max))
    (DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max))).symm
  let Good (p : Fin (2 ^ (SuccinctWhp.w0Whp U - 1)) ×
      DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max)) : Prop :=
    BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (kIndepKick n_max) W p.1 p.2
  have hbad_r := goodTop_fail_expect_le hth W hW
  have hfib (p : _ × _) : 𝔼 t2, g (e.symm (p, t2)) ≤
      B_good + (if ¬ Good p then G_max else 0) := by
    by_cases hp : Good p
    · simp only [hp, not_true_eq_false, ↓reduceIte, add_zero]
      exact hgood p.1 p.2 hp
    · simp only [hp, not_false_eq_true, ↓reduceIte]
      have hle : (𝔼 t2, g (e.symm (p, t2))) ≤
          𝔼 _t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
            (SuccinctWhp.bCharWhp n_max), G_max :=
        Finset.expect_le_expect fun t2 _ => hg_le (e.symm (p, t2))
      rw [Fintype.expect_const] at hle
      exact hle.trans (le_add_of_nonneg_left hB_nn)
  have hden_pos : (0 : ℝ) < 256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4) := by positivity
  calc 𝔼 s : SingleKickSeed c U n_max, g s
      = 𝔼 p, 𝔼 t2, g (e.symm (p, t2)) := by
        rw [Fintype.expect_equiv e _ (fun q => g (e.symm q))
          (fun s => by simp only [Equiv.symm_apply_apply]), Fintype.expect_prod_type]
    _ ≤ 𝔼 p, (B_good + (if ¬ Good p then G_max else 0)) := Finset.expect_le_expect fun p _ => hfib p
    _ = B_good + G_max * 𝔼 p, (if ¬ Good p then (1 : ℝ) else 0) := by
        rw [Finset.expect_add_distrib, Fintype.expect_const, Finset.mul_expect]
        congr 1
        refine Finset.expect_congr rfl fun p _ => ?_
        split_ifs
        · simp
        · simp
    _ ≤ B_good + G_max * (1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4))) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hbad_r hG_nn)
    _ ≤ B_good + 1 := by
        have h1 : G_max * (1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4))) ≤ 1 := by
          rw [mul_one_div, div_le_one hden_pos]
          exact hG_bound
        linarith

private theorem slabScale_pow12_le_nMax {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    (slabScale n_max) ^ 12 ≤ n_max := by
  have h12 := numFac_mul_scale_pow12_le hth
  have hF : 1 ≤ SuccinctWhp.numBucketsWhp n_max := Nat.two_pow_pos _
  have hpow : 1 * (slabScale n_max) ^ 12 ≤
      SuccinctWhp.numBucketsWhp n_max * (slabScale n_max) ^ 12 :=
    Nat.mul_le_mul_right _ hF
  exact (one_mul ((slabScale n_max) ^ 12)).symm.trans_le (hpow.trans h12)

private theorem sMaxKick_succ_le_bound {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    ((sMaxKick c n_max + 1 : ℕ) : ℝ) ≤ 256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4) := by
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  have hcEff := cEff_add_le_slabScale hth
  have hm_le := SuccinctWhp.log_le_scaleWhp n_max
  have hsmax : sMaxKick c n_max ≤ (slabScale n_max) ^ 2 := by
    calc sMaxKick c n_max = 4 * (SuccinctWhp.cEff c + 8) * Nat.log 2 n_max := rfl
      _ ≤ slabScale n_max * slabScale n_max := Nat.mul_le_mul hcEff hm_le
      _ = (slabScale n_max) ^ 2 := (sq _).symm
  have hL12 := slabScale_pow12_le_nMax hth
  have hL2_12 : (slabScale n_max) ^ 2 ≤ (slabScale n_max) ^ 12 :=
    Nat.pow_le_pow_right (slabScale_pos n_max) (by decide)
  have hpow_n : n_max ≤ n_max ^ (SuccinctWhp.cEff c + 4) :=
    Nat.le_self_pow (by omega) n_max
  exact_mod_cast (show sMaxKick c n_max + 1 ≤ 256 * n_max ^ (SuccinctWhp.cEff c + 4) by
    omega)

private theorem salt_goodTop_kWise_on {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (B : Finset (Fin U)) (α : Fin (2 ^ (SuccinctWhp.w0Whp U - 1)))
    (t1 : DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max))
    (hp : BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (kIndepKick n_max) (B.image fun u : Fin U => (⟨u.val,
        (u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)).trans_le
          (Nat.pow_le_pow_right two_pos (le_max_right 1 _))⟩ :
        Fin (2 ^ SuccinctWhp.w0Whp U))) α t1) :
    IsKWiseIndependentHash (2 * sMaxKick c n_max)
      (fun (t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max)) (p : Fin (sMaxKick c n_max) × B) =>
        BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (α, (t1, t2))
          (⟨p.1.val, p.1.isLt.trans (sMaxKick_lt_two_pow_bCharWhp hth)⟩,
            ⟨p.2.val.val, (p.2.val.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)).trans_le
              (Nat.pow_le_pow_right two_pos (le_max_right 1 _))⟩)) := by
  have hsalted := evalSalted_goodTop_kWise hth (two_mul_sMaxKick_le_kIndepKick hth) _ hp
  let toW (u : Fin U) : Fin (2 ^ SuccinctWhp.w0Whp U) :=
    ⟨u.val, (u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)).trans_le
      (Nat.pow_le_pow_right two_pos (le_max_right 1 _))⟩
  let emb : Fin (sMaxKick c n_max) × B ↪ Fin (2 ^ SuccinctWhp.bCharWhp n_max) × (B.image toW) :=
    ⟨fun p => (⟨p.1.val, p.1.isLt.trans (sMaxKick_lt_two_pow_bCharWhp hth)⟩,
        ⟨toW p.2.val, Finset.mem_image_of_mem _ p.2.property⟩),
      fun _ _ h => Prod.ext (Fin.ext (congrArg (fun q => q.1.val) h))
        (Subtype.ext (Fin.ext (congrArg (fun q => q.2.val.val) h)))⟩
  exact hsalted.comp (e := emb) emb.injective

private theorem image_toW_card_le_eight_nMax {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (B : Finset (Fin U)) (hB_cap : #B ≤ z2CapKick c n_max) :
    #(B.image fun u : Fin U =>
      (⟨u.val, (u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)).trans_le
        (Nat.pow_le_pow_right two_pos (le_max_right 1 _))⟩ : Fin (2 ^ SuccinctWhp.w0Whp U))) ≤
      8 * n_max := by
  have hz := z2CapKick_le_slabScale_sq hth
  have hl12 := slabScale_pow12_le_nMax hth
  have hl2 : (slabScale n_max) ^ 2 ≤ (slabScale n_max) ^ 12 :=
    Nat.pow_le_pow_right (slabScale_pos n_max) (by decide)
  exact Finset.card_image_le.trans (by omega)

private theorem evalSingleSeed_eq_evalSalted {c U n_max : ℕ} (j : Fin 32)
    (θ : KickSeedPrefix c U n_max 32) {s : ℕ} (hs : s < 2 ^ SuccinctWhp.bCharWhp n_max)
    {w : ℕ} (hw : w < 2 ^ SuccinctWhp.w0Whp U) (b : ℕ) :
    evalSingleSeed c U n_max j θ s w b =
      (BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
        (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
        (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (θ j)
        (⟨s, hs⟩, ⟨w, hw⟩)).val &&& (2 ^ b - 1) := by
  unfold evalSingleSeed
  change (BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (θ j)
      (⟨s % 2 ^ SuccinctWhp.bCharWhp n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
       ⟨w % 2 ^ SuccinctWhp.w0Whp U, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)).val &&&
      (2 ^ b - 1) = _
  have hs_eq : (⟨s % 2 ^ SuccinctWhp.bCharWhp n_max,
      Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ SuccinctWhp.bCharWhp n_max)) = ⟨s, hs⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hs)
  have hw_eq : (⟨w % 2 ^ SuccinctWhp.w0Whp U,
      Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ SuccinctWhp.w0Whp U)) = ⟨w, hw⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hw)
  rw [hs_eq, hw_eq]

private theorem salt_masked_goodTop_kWise_on {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (j : Fin 32) (θ₀ : KickSeedPrefix c U n_max 32) (B : Finset (Fin U))
    (hB_cap : #B ≤ z2CapKick c n_max) (α : Fin (2 ^ (SuccinctWhp.w0Whp U - 1)))
    (t1 : DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max))
    (hp : BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (kIndepKick n_max) (B.image fun u : Fin U => (⟨u.val,
        (u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)).trans_le
          (Nat.pow_le_pow_right two_pos (le_max_right 1 _))⟩ :
        Fin (2 ^ SuccinctWhp.w0Whp U))) α t1) :
    IsKWiseIndependentHash (2 * sMaxKick c n_max)
      (fun (t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max)) (p : Fin (sMaxKick c n_max) × B) =>
        maskSaltHash (bktTableExp (#B))
          (kickFullSaltHash c U n_max j (updateSeedAt j θ₀ (α, (t1, t2)))) (p.1.val, p.2.val)) := by
  have hh_raw := salt_goodTop_kWise_on hth B α t1 hp
  have hcond := bktTableExp_cap_cond hth hB_cap
  have hcomp : IsKWiseIndependentHash (2 * sMaxKick c n_max)
      (fun t2 (p : Fin (sMaxKick c n_max) × B) =>
        (⟨(BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (α, (t1, t2))
          (⟨p.1.val, p.1.isLt.trans (sMaxKick_lt_two_pow_bCharWhp hth)⟩,
            ⟨p.2.val.val, (p.2.val.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)).trans_le
              (Nat.pow_le_pow_right two_pos (le_max_right 1 _))⟩)).val % 2 ^ bktTableExp (#B),
          Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ bktTableExp (#B)))) :=
    hh_raw.mod_two_pow hcond.1
  have heq : (fun t2 (p : Fin (sMaxKick c n_max) × B) =>
      (⟨(BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
        (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
        (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (α, (t1, t2))
        (⟨p.1.val, p.1.isLt.trans (sMaxKick_lt_two_pow_bCharWhp hth)⟩,
          ⟨p.2.val.val, (p.2.val.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)).trans_le
            (Nat.pow_le_pow_right two_pos (le_max_right 1 _))⟩)).val % 2 ^ bktTableExp (#B),
        Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ bktTableExp (#B)))) =
      (fun t2 (p : Fin (sMaxKick c n_max) × B) =>
        maskSaltHash (bktTableExp (#B))
          (kickFullSaltHash c U n_max j (updateSeedAt j θ₀ (α, (t1, t2))))
          (p.1.val, p.2.val)) := by
    funext t2 ⟨s, u⟩
    apply Fin.ext
    simp only [maskSaltHash, kickFullSaltHash]
    rw [evalSingleSeed_eq_evalSalted j (updateSeedAt j θ₀ (α, (t1, t2)))
        (s.isLt.trans (sMaxKick_lt_two_pow_bCharWhp hth)) (toW0_lt u.val),
      updateSeedAt_self]
    simp_rw [Nat.and_two_pow_sub_one_eq_mod]
    rw [Nat.mod_eq_of_lt (Fin.isLt _)]
  exact heq ▸ hcomp

/-- **Expected single-bucket salted search trials (`≤ 3`)**: holding all seeds other than `j`
fixed at `θ₀`, for any bucket `B` (`#B ≤ z2CapKick c n_max`), the expected trial count
`kickMinValidSalt ... B + 1` over `Seed j` is at most `3`. -/
theorem expect_minValidSalt_succ_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (j : Fin 32) (θ₀ : KickSeedPrefix c U n_max 32) (B : Finset (Fin U))
    (hB_cap : #B ≤ z2CapKick c n_max) :
    𝔼 sd : SingleKickSeed c U n_max,
      ((kickMinValidSalt c U n_max j (updateSeedAt j θ₀ sd) B + 1 : ℕ) : ℝ) ≤ 3 := by
  classical
  let toW (u : Fin U) : Fin (2 ^ SuccinctWhp.w0Whp U) :=
    ⟨u.val, (u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)).trans_le
      (Nat.pow_le_pow_right two_pos (le_max_right 1 _))⟩
  have hW_card := image_toW_card_le_eight_nMax hth B hB_cap
  refine (expect_seed_bad_top_le hth (B.image toW) hW_card
    (fun sd => ((kickMinValidSalt c U n_max j (updateSeedAt j θ₀ sd) B + 1 : ℕ) : ℝ))
    (B_good := 2) (G_max := ((sMaxKick c n_max + 1 : ℕ) : ℝ))
    (by norm_num) (by positivity)
    (fun sd => by
      exact_mod_cast Nat.add_le_add_right (minValidSalt_le _ B (sMaxKick c n_max)) 1)
    (sMaxKick_succ_le_bound hth) fun α t1 hp => ?_).trans_eq (by norm_num)
  let H (t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max)) (p : ℕ × B) : Fin (2 ^ bktTableExp (#B)) :=
    maskSaltHash (bktTableExp (#B)) (kickFullSaltHash c U n_max j (updateSeedAt j θ₀ (α, (t1, t2))))
      (p.1, p.2.val)
  have hh_H : IsKWiseIndependentHash (2 * sMaxKick c n_max)
      (fun t2 (p : Fin (sMaxKick c n_max) × B) => H t2 (p.1.val, p.2)) :=
    salt_masked_goodTop_kWise_on hth j θ₀ B hB_cap α t1 hp
  let B' : Finset B := Finset.univ
  have hY_le : 4 * (#B') ^ 2 ≤ Fintype.card (Fin (2 ^ bktTableExp (#B))) := by
    rw [show #B' = #B by simp [B'], Fintype.card_fin]
    exact (bktTableExp_cap_cond hth hB_cap).2
  have havg := avg_minValidSalt_succ_le_two hh_H B' hY_le
    (by
      rw [Fintype.card_fin]
      exact Nat.two_pow_pos _)
  rw [← Fintype.expect_eq_sum_div_card] at havg
  refine (Finset.expect_le_expect fun t2 _ => ?_).trans havg
  have hcongr : kickMinValidSalt c U n_max j (updateSeedAt j θ₀ (α, (t1, t2))) B =
      minValidSalt (H t2) B' (sMaxKick c n_max) :=
    minValidSalt_eq_of_scf_iff fun s _ =>
      ⟨fun hcf u _ v _ huv => hcf u.val u.property v.val v.property (fun h => huv (Subtype.ext h)),
       fun hcf u hu v hv huv => hcf ⟨u, hu⟩ (Finset.mem_univ _) ⟨v, hv⟩ (Finset.mem_univ _)
        (fun h => huv (congrArg Subtype.val h))⟩
  rw [hcongr]

private theorem supMinValidSalt_eq_restrict {c U n_max : ℕ}
    (B : Finset (Fin U)) (h : ℕ × B → Fin (2 ^ SuccinctWhp.bCharWhp n_max)) :
    supMinValidSaltMasked bktTableExp (fun p =>
      if hp : p.2 ∈ B then h (p.1, ⟨p.2, hp⟩) else ⟨0, Nat.two_pow_pos _⟩) B (sMaxKick c n_max) =
      supMinValidSaltMasked bktTableExp h (Finset.univ : Finset B) (sMaxKick c n_max) :=
  (supMinValidSaltMasked_eq_of_bij bktTableExp _ _ _ _ _ Subtype.val
    (fun u _ => u.property) Subtype.val_injective
    (fun v hv => ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩)
    fun _ u _ => by simp only [u.property, ↓reduceDIte]).symm

private theorem expect_sup_minValidSalt_succ_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (j : Fin 32) (θ₀ : KickSeedPrefix c U n_max 32) (B : Finset (Fin U))
    (hB_cap : #B ≤ z2CapKick c n_max) :
    𝔼 sd : SingleKickSeed c U n_max,
      ((supMinValidSalt c U n_max j (updateSeedAt j θ₀ sd) B + 1 : ℕ) : ℝ) ≤ (#B : ℝ) + 3 := by
  classical
  let toW (u : Fin U) : Fin (2 ^ SuccinctWhp.w0Whp U) :=
    ⟨u.val, (u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)).trans_le
      (Nat.pow_le_pow_right two_pos (le_max_right 1 _))⟩
  have hW_card := image_toW_card_le_eight_nMax hth B hB_cap
  refine (expect_seed_bad_top_le hth (B.image toW) hW_card
    (fun sd => ((supMinValidSalt c U n_max j (updateSeedAt j θ₀ sd) B + 1 : ℕ) : ℝ))
    (B_good := (#B : ℝ) + 2) (G_max := ((sMaxKick c n_max + 1 : ℕ) : ℝ))
    (by positivity) (by positivity)
    (fun sd => by
      exact_mod_cast Nat.add_le_add_right
        (supMinValidSaltMasked_le bktTableExp _ B (sMaxKick c n_max)) 1)
    (sMaxKick_succ_le_bound hth) fun α t1 hp => ?_).trans_eq (by ring)
  have hh_raw := salt_goodTop_kWise_on hth B α t1 hp
  let H (t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max)) (p : ℕ × B) : Fin (2 ^ SuccinctWhp.bCharWhp n_max) :=
    kickFullSaltHash c U n_max j (updateSeedAt j θ₀ (α, (t1, t2))) (p.1, p.2.val)
  have hh_H : IsKWiseIndependentHash (2 * sMaxKick c n_max)
      (fun t2 (p : Fin (sMaxKick c n_max) × B) => H t2 (p.1.val, p.2)) := by
    have heq : (fun t2 (p : Fin (sMaxKick c n_max) × B) =>
        BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (α, (t1, t2))
          (⟨p.1.val, p.1.isLt.trans (sMaxKick_lt_two_pow_bCharWhp hth)⟩,
            ⟨p.2.val.val, (p.2.val.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)).trans_le
              (Nat.pow_le_pow_right two_pos (le_max_right 1 _))⟩)) =
        (fun t2 (p : Fin (sMaxKick c n_max) × B) => H t2 (p.1.val, p.2)) := by
      funext t2 ⟨s, u⟩
      apply Fin.ext
      simp only [H, kickFullSaltHash]
      rw [evalSingleSeed_eq_evalSalted j (updateSeedAt j θ₀ (α, (t1, t2)))
          (s.isLt.trans (sMaxKick_lt_two_pow_bCharWhp hth)) (toW0_lt u.val),
        updateSeedAt_self, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (Fin.isLt _)]
    exact heq ▸ hh_raw
  let B' : Finset B := Finset.univ
  have havg := avg_sup_minValidSalt_succ_le_add_two hh_H B' fun m hm2 hmB => by
    rw [show #B' = #B by simp [B']] at hmB
    exact bktTableExp_cap_cond hth (hmB.trans hB_cap)
  rw [← Fintype.expect_eq_sum_div_card, show #B' = #B by simp [B']] at havg
  refine (Finset.expect_le_expect fun t2 _ => ?_).trans havg
  have hcongr : supMinValidSalt c U n_max j (updateSeedAt j θ₀ (α, (t1, t2))) B =
      supMinValidSaltMasked bktTableExp (H t2) B' (sMaxKick c n_max) := by
    rw [← supMinValidSalt_eq_restrict B (H t2)]
    refine supMinValidSaltMasked_congr bktTableExp fun s _ u hu => ?_
    simp only [H, hu, ↓reduceDIte]
  rw [hcongr]

private theorem expect_split_seedAt_le_expect {c U n_max : ℕ} (j : Fin 32)
    (f g : KickSeedPrefix c U n_max 32 → ℝ)
    (hfib : ∀ θ₀ : KickSeedPrefix c U n_max 32,
      𝔼 sd : SingleKickSeed c U n_max, f (updateSeedAt j θ₀ sd) ≤
        𝔼 sd : SingleKickSeed c U n_max, g (updateSeedAt j θ₀ sd)) :
    𝔼 θ : KickSeedPrefix c U n_max 32, f θ ≤ 𝔼 θ : KickSeedPrefix c U n_max 32, g θ := by
  classical
  let eSplit := seedPrefix_splitEquiv (c := c) (U := U) (n_max := n_max) j
  let s₀ : SingleKickSeed c U n_max := Classical.arbitrary _
  rw [Fintype.expect_equiv eSplit _ (fun q => f (eSplit.symm q))
      (fun θ => by simp only [Equiv.symm_apply_apply]),
    Fintype.expect_equiv eSplit _ (fun q => g (eSplit.symm q))
      (fun θ => by simp only [Equiv.symm_apply_apply]),
    Fintype.expect_prod_type, Fintype.expect_prod_type]
  refine Finset.expect_le_expect fun rest _ => ?_
  have hpt1 : (𝔼 s : SingleKickSeed c U n_max, f (eSplit.symm (rest, s))) =
      𝔼 s : SingleKickSeed c U n_max, f (updateSeedAt j (eSplit.symm (rest, s₀)) s) :=
    Finset.expect_congr rfl fun s _ => by rw [seedPrefix_splitEquiv_symm j rest s]
  have hpt2 : (𝔼 s : SingleKickSeed c U n_max, g (eSplit.symm (rest, s))) =
      𝔼 s : SingleKickSeed c U n_max, g (updateSeedAt j (eSplit.symm (rest, s₀)) s) :=
    Finset.expect_congr rfl fun s _ => by rw [seedPrefix_splitEquiv_symm j rest s]
  rw [hpt1, hpt2]
  exact hfib (eSplit.symm (rest, s₀))

private theorem expect_salt_factor_out {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (j : Fin 32) (BOf : KickSeedPrefix c U n_max 32 → Finset (Fin U))
    (Cond : KickSeedPrefix c U n_max 32 → Prop) [DecidablePred Cond]
    (hB_inv : ∀ θ sd, BOf (updateSeedAt j θ sd) = BOf θ)
    (hC_inv : ∀ θ sd, Cond (updateSeedAt j θ sd) ↔ Cond θ)
    (hB_bounds : ∀ θ, Cond θ → 2 ≤ #(BOf θ) ∧ #(BOf θ) ≤ z2CapKick c n_max) :
    (𝔼 θ : KickSeedPrefix c U n_max 32,
      if Cond θ then (bktSubWork c U n_max j θ (BOf θ) : ℝ) else 0) ≤
      𝔼 θ : KickSeedPrefix c U n_max 32,
        if Cond θ then 3 * (#(BOf θ) : ℝ) ^ 4 else 0 := by
  refine expect_split_seedAt_le_expect j _ _ fun θ₀ => ?_
  by_cases hC : Cond θ₀
  · have hC' : ∀ sd, Cond (updateSeedAt j θ₀ sd) := fun sd => (hC_inv θ₀ sd).mpr hC
    obtain ⟨hB2, hB_cap⟩ := hB_bounds θ₀ hC
    simp_rw [hB_inv θ₀]
    have hpt (sd : SingleKickSeed c U n_max) :
        (if Cond (updateSeedAt j θ₀ sd) then
          (bktSubWork c U n_max j (updateSeedAt j θ₀ sd) (BOf θ₀) : ℝ) else 0) ≤
          (#(BOf θ₀) : ℝ) ^ 3 *
            ((supMinValidSalt c U n_max j (updateSeedAt j θ₀ sd) (BOf θ₀) + 1 : ℕ) : ℝ) := by
      simp only [hC' sd, ↓reduceIte]
      have hle : bktSubWork c U n_max j (updateSeedAt j θ₀ sd) (BOf θ₀) ≤
          (#(BOf θ₀)) ^ 3 *
            (supMinValidSalt c U n_max j (updateSeedAt j θ₀ sd) (BOf θ₀) + 1) := by
        unfold bktSubWork supMinValidSalt supMinValidSaltMasked
        refine Finset.sup_le fun B' hB' => Nat.mul_le_mul
          (Nat.pow_le_pow_left (Finset.card_le_card (Finset.mem_powerset.mp
            (Finset.mem_filter.mp hB').1)) 3)
          (Nat.add_le_add_right (Finset.le_sup (f := fun Q' =>
            minValidSalt (maskSaltHash (bktTableExp (#Q')) _) Q' (sMaxKick c n_max)) hB') 1)
      exact_mod_cast hle
    have hsup := expect_sup_minValidSalt_succ_le hth j θ₀ (BOf θ₀) hB_cap
    have hmul : (#(BOf θ₀) : ℝ) ^ 3 * ((#(BOf θ₀) : ℝ) + 3) ≤ 3 * (#(BOf θ₀) : ℝ) ^ 4 := by
      have hm2 : (2 : ℝ) ≤ #(BOf θ₀) := by exact_mod_cast hB2
      nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ #(BOf θ₀)) 3]
    calc 𝔼 sd, (if Cond (updateSeedAt j θ₀ sd) then
            (bktSubWork c U n_max j (updateSeedAt j θ₀ sd) (BOf θ₀) : ℝ) else 0)
        ≤ 𝔼 sd, (#(BOf θ₀) : ℝ) ^ 3 *
            ((supMinValidSalt c U n_max j (updateSeedAt j θ₀ sd) (BOf θ₀) + 1 : ℕ) : ℝ) :=
          Finset.expect_le_expect fun sd _ => hpt sd
      _ = (#(BOf θ₀) : ℝ) ^ 3 *
            𝔼 sd, ((supMinValidSalt c U n_max j (updateSeedAt j θ₀ sd) (BOf θ₀) + 1 : ℕ) : ℝ) :=
          (Finset.mul_expect _ _ _).symm
      _ ≤ (#(BOf θ₀) : ℝ) ^ 3 * ((#(BOf θ₀) : ℝ) + 3) :=
          mul_le_mul_of_nonneg_left hsup (by positivity)
      _ ≤ 3 * (#(BOf θ₀) : ℝ) ^ 4 := hmul
      _ = 𝔼 sd : SingleKickSeed c U n_max,
            if Cond (updateSeedAt j θ₀ sd) then 3 * (#(BOf θ₀) : ℝ) ^ 4 else 0 := by
          simp_rw [hC' _]
          simp
  · have hC' : ∀ sd, ¬ Cond (updateSeedAt j θ₀ sd) := fun sd h => hC ((hC_inv θ₀ sd).mp h)
    refine le_of_eq (Finset.expect_congr rfl fun sd _ => ?_)
    simp [hC' sd]

private theorem choose_three_mul_six : ∀ n : ℕ,
    6 * (n + 3).choose 3 = (n + 3) * (n + 2) * (n + 1)
  | 0 => by decide
  | n + 1 => by
    have ih := choose_three_mul_six n
    have h2 : 2 * (n + 3).choose 2 = (n + 3) * (n + 2) := by
      rw [Nat.choose_two_right, show n + 3 - 1 = n + 2 by omega]
      have hmul : (n + 3) * (n + 2) / 2 * 2 = (n + 3) * (n + 2) := by
        have := Nat.even_mul_pred_self (n + 3)
        rw [show n + 3 - 1 = n + 2 by omega] at this
        exact Nat.div_mul_cancel (even_iff_two_dvd.mp this)
      omega
    rw [Nat.choose_succ_succ (n + 3) 2]
    nlinarith

private theorem choose_four_mul_twentyFour : ∀ n : ℕ,
    24 * (n + 4).choose 4 = (n + 4) * (n + 3) * (n + 2) * (n + 1)
  | 0 => by decide
  | n + 1 => by
    have ih := choose_four_mul_twentyFour n
    have h3 := choose_three_mul_six (n + 1)
    rw [Nat.choose_succ_succ (n + 4) 3]
    nlinarith

private theorem pow_four_add_one_eq_choose : ∀ m : ℕ,
    (m + 1) ^ 4 = 1 + 15 * m + 50 * m.choose 2 + 60 * m.choose 3 + 24 * m.choose 4
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | n + 4 => by
    have h2 : 2 * (n + 4).choose 2 = (n + 4) * (n + 3) := by
      rw [Nat.choose_two_right]
      have := even_iff_two_dvd.mp (Nat.even_mul_pred_self (n + 4))
      rw [show n + 4 - 1 = n + 3 by omega] at this
      exact (Nat.mul_div_cancel' this).trans (by ring)
    have h3 := choose_three_mul_six (n + 1)
    have h4 := choose_four_mul_twentyFour n
    nlinarith

private theorem expect_fourth_pow_succ_hit_le {ι X Y : Type*} [Fintype ι] [Fintype Y]
    [DecidableEq Y] {kIndep : ℕ} {H : ι → X → Y} (hk : 4 ≤ kIndep)
    (hh : IsKWiseIndependentHash kIndep H) (R : Finset X) (P : X → Y → Prop) [DecidableRel P]
    {μ : ℝ} (hmean : ∑ z ∈ R, (𝔼 y, if P z y then (1 : ℝ) else 0) ≤ μ) :
    𝔼 t : ι, (((1 + #{z ∈ R | P z (H t z)} : ℕ) : ℝ) ^ 4) ≤
      1 + 15 * μ + 25 * μ ^ 2 + 10 * μ ^ 3 + μ ^ 4 := by
  have : Nonempty ι := hh.nonempty
  have h1 := expect_choose_hit_le (hh.mono (by omega : 1 ≤ kIndep)) R P hmean
  have h2 := expect_choose_hit_le (hh.mono (by omega : 2 ≤ kIndep)) R P hmean
  have h3 := expect_choose_hit_le (hh.mono (by omega : 3 ≤ kIndep)) R P hmean
  have h4 := expect_choose_hit_le (hh.mono hk) R P hmean
  have hpt (t : ι) : (((1 + #{z ∈ R | P z (H t z)} : ℕ) : ℝ) ^ 4) =
      1 + 15 * ((#{z ∈ R | P z (H t z)} : ℕ) : ℝ) +
        50 * (((#{z ∈ R | P z (H t z)}).choose 2 : ℕ) : ℝ) +
        60 * (((#{z ∈ R | P z (H t z)}).choose 3 : ℕ) : ℝ) +
        24 * (((#{z ∈ R | P z (H t z)}).choose 4 : ℕ) : ℝ) := by
    have hnat := pow_four_add_one_eq_choose #{z ∈ R | P z (H t z)}
    rw [add_comm 1 #{z ∈ R | P z (H t z)}]
    exact_mod_cast hnat
  simp_rw [hpt, Nat.choose_one_right] at *
  simp only [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]
  norm_num at h1 h2 h3 h4
  linarith

private theorem expect_bucket_fourth_pow_fib_le {Bot X Y : Type*} [Fintype Bot] [Fintype Y]
    [DecidableEq Y] {kIndep : ℕ} {H : Bot → X → Y} (hh : IsKWiseIndependentHash (kIndep + 1) H)
    (hk : 4 ≤ kIndep) (x₀ : X) (R : Finset {z : X // z ≠ x₀})
    (P : Y → {z : X // z ≠ x₀} → Y → Prop) [∀ y₀, DecidableRel (P y₀)]
    {μ : ℝ} (hmean : ∀ y₀ : Y, ∑ z ∈ R, (𝔼 y : Y, if P y₀ z y then (1 : ℝ) else 0) ≤ μ) :
    𝔼 t : Bot, (((1 + #{z ∈ R | P (H t x₀) z (H t z.val)} : ℕ) : ℝ) ^ 4) ≤
      1 + 15 * μ + 25 * μ ^ 2 + 10 * μ ^ 3 + μ ^ 4 := by
  have : Nonempty Y := by
    have : Nonempty Bot := hh.nonempty
    exact ⟨H (Classical.arbitrary Bot) x₀⟩
  rw [hh.expect_eq_expect_fiber x₀]
  refine (Finset.expect_le_expect fun y₀ _ => ?_).trans_eq (Fintype.expect_const _)
  have hfib := (hh.fiber x₀ y₀).2
  refine (Finset.expect_le_expect fun s _ => le_of_eq ?_).trans
    (expect_fourth_pow_succ_hit_le hk hfib R (P y₀) (hmean y₀))
  congr 3
  refine congrArg Finset.card (Finset.filter_congr fun z _ => ?_)
  rw [s.property]

private theorem z2CapKick_pow_four_le {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    3 * (z2CapKick c n_max : ℝ) ^ 4 ≤ 256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4) := by
  have hz := z2CapKick_le_slabScale_sq hth
  have h12 := slabScale_pow12_le_nMax hth
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  have hpow8 : (slabScale n_max) ^ 8 ≤ (slabScale n_max) ^ 12 :=
    Nat.pow_le_pow_right (slabScale_pos n_max) (by decide)
  have hpow_n : n_max ≤ n_max ^ (SuccinctWhp.cEff c + 4) :=
    Nat.le_self_pow (by omega) n_max
  have hnat : 3 * (z2CapKick c n_max) ^ 4 ≤ 256 * n_max ^ (SuccinctWhp.cEff c + 4) := by
    calc 3 * (z2CapKick c n_max) ^ 4 ≤ 3 * ((slabScale n_max) ^ 2) ^ 4 :=
          Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hz 4)
      _ = 3 * (slabScale n_max) ^ 8 := by ring
      _ ≤ 3 * n_max := Nat.mul_le_mul_left 3 (hpow8.trans h12)
      _ ≤ 256 * n_max ^ (SuccinctWhp.cEff c + 4) := by nlinarith
  exact_mod_cast hnat

private theorem sPref_good_hmean {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (s0 s1 : SingleKickSeed c U n_max)
    (S : Finset (Fin U)) (x : Fin U)
    (hcub_le : #{u ∈ S | facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
      cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x} ≤ 6 * cubbySize n_max)
    (W₂ : Finset (Fin (2 ^ SuccinctWhp.w0Whp U)))
    (x₀ : W₂) (Z_diff : Finset (Fin U))
    (hZ_sub : Z_diff ⊆ S.filter fun u => facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
      cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x)
    (emb : Z_diff → {z : W₂ // z ≠ x₀})
    (hemb : ∀ u : Z_diff, (emb u).val.val = ⟨inPre01Seed hs5 s0 s1 u.val,
      inPre01Seed_lt hth hkey hs5 s0 s1 u.val⟩)
    (y₀ : Fin (cubbySize n_max)) :
    ∑ z ∈ Z_diff.attach.image emb, (𝔼 y : Fin (cubbySize n_max),
      if (∃ u ∈ Z_diff, inPre01Seed hs5 s0 s1 u = z.val.val.val ∧
        (uSlotOf n_max u ^^^ y.val) = (uSlotOf n_max x ^^^ y₀.val)) then (1 : ℝ) else 0) ≤ 6 := by
  classical
  let K := cubbySize n_max
  have hinj_pre := (inPre01Seed_disj_and_inj hth hkey hs5 s0 s1).2
  let inPre : {v : Fin U // v ∈ Z_diff} → {z : W₂ // z ≠ x₀} := fun u => emb u
  let uSlot : {v : Fin U // v ∈ Z_diff} → ℕ := fun u => uSlotOf n_max u.val
  have hinj_u : ∀ u₁ ∈ Z_diff.attach, ∀ u₂ ∈ Z_diff.attach,
      inPre u₁ = inPre u₂ → uSlot u₁ = uSlot u₂ → u₁ = u₂ := fun u₁ _ u₂ _ hp hs =>
    Subtype.ext (hinj_pre u₁.val u₂.val
      ((hemb u₁).symm.trans ((congrArg (fun z => z.val.val) hp).trans (hemb u₂))) hs)
  let s_tgt : Fin K := ⟨uSlotOf n_max x ^^^ y₀.val,
    Nat.xor_lt_two_pow (uSlotOf_lt n_max x) y₀.isLt⟩
  have hP_eq : ∀ z, ∀ y : Fin K,
      ((∃ u ∈ Z_diff, inPre01Seed hs5 s0 s1 u = z.val.val.val ∧
          (uSlotOf n_max u ^^^ y.val) = (uSlotOf n_max x ^^^ y₀.val)) ↔
        slotHitPred uSlot Z_diff.attach inPre s_tgt z y) := fun z y => by
    dsimp only [slotHitPred, s_tgt, uSlot, inPre]
    refine ⟨fun ⟨u, hu, hz, hxor⟩ => ⟨⟨u, hu⟩, Finset.mem_attach _ _,
        Subtype.ext (Subtype.ext (Fin.ext ((congrArg Fin.val (hemb ⟨u, hu⟩)).trans hz))), hxor⟩,
      fun ⟨u, _, hz, hxor⟩ => ⟨u.val, u.property, (congrArg Fin.val (hemb u)).symm.trans
        (congrArg (fun z => z.val.val.val) hz), hxor⟩⟩
  have hcongr : ∑ z ∈ Z_diff.attach.image emb, (𝔼 y : Fin K,
      if (∃ u ∈ Z_diff, inPre01Seed hs5 s0 s1 u = z.val.val.val ∧
        (uSlotOf n_max u ^^^ y.val) = (uSlotOf n_max x ^^^ y₀.val)) then (1 : ℝ) else 0) =
      (#Z_diff.attach : ℝ) / (K : ℝ) := by
    calc _ = ∑ z ∈ Z_diff.attach.image emb,
          (𝔼 y : Fin K, if slotHitPred uSlot Z_diff.attach inPre s_tgt z y then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun z _ => Finset.expect_congr rfl fun y _ => by
            rw [if_congr (hP_eq z y) rfl rfl]
      _ = (#Z_diff.attach : ℝ) / (K : ℝ) :=
          sum_expect_slotHitPred_eq uSlot (fun u => uSlotOf_lt n_max u.val) Z_diff.attach
            inPre hinj_u s_tgt
  rw [hcongr, Finset.card_attach]
  have hcard_le : #Z_diff ≤ 6 * K := (Finset.card_le_card hZ_sub).trans hcub_le
  exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.two_pow_pos _))).mpr (by exact_mod_cast hcard_le)

private theorem mem_W2_of_insert {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (s0 s1 : SingleKickSeed c U n_max)
    (S : Finset (Fin U)) (x : Fin U) (W₂ : Finset (Fin (2 ^ SuccinctWhp.w0Whp U)))
    (hx₀ : (⟨inPre01Seed hs5 s0 s1 x, inPre01Seed_lt hth hkey hs5 s0 s1 x⟩ :
      Fin (2 ^ SuccinctWhp.w0Whp U)) ∈ W₂)
    (hinPre_mem : ∀ u ∈ S.filter (fun u => facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
      cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x),
      (⟨inPre01Seed hs5 s0 s1 u, inPre01Seed_lt hth hkey hs5 s0 s1 u⟩ :
        Fin (2 ^ SuccinctWhp.w0Whp U)) ∈ W₂)
    {u : Fin U} (hu : u ∈ insert x (S.filter fun u =>
      facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
      cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x)) :
    (⟨inPre01Seed hs5 s0 s1 u, inPre01Seed_lt hth hkey hs5 s0 s1 u⟩ :
      Fin (2 ^ SuccinctWhp.w0Whp U)) ∈ W₂ := by
  rcases Finset.mem_insert.mp hu with rfl | hu'
  · exact hx₀
  · exact hinPre_mem u hu'

private theorem sPref_diff_sub_image {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (s0 s1 : SingleKickSeed c U n_max)
    (S : Finset (Fin U)) (x : Fin U) (W₂ : Finset (Fin (2 ^ SuccinctWhp.w0Whp U)))
    (hx₀ : (⟨inPre01Seed hs5 s0 s1 x, inPre01Seed_lt hth hkey hs5 s0 s1 x⟩ :
      Fin (2 ^ SuccinctWhp.w0Whp U)) ∈ W₂)
    (hinPre_mem : ∀ u ∈ S.filter (fun u => facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
      cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x),
      (⟨inPre01Seed hs5 s0 s1 u, inPre01Seed_lt hth hkey hs5 s0 s1 u⟩ :
        Fin (2 ^ SuccinctWhp.w0Whp U)) ∈ W₂)
    (Z_diff : Finset (Fin U))
    (hZ_eq : Z_diff = (S.erase x |>.filter fun u =>
      facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
        cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x ∧
        inPre01Seed hs5 s0 s1 u ≠ inPre01Seed hs5 s0 s1 x))
    (emb : Z_diff → {z : W₂ // z ≠ ⟨⟨inPre01Seed hs5 s0 s1 x,
      inPre01Seed_lt hth hkey hs5 s0 s1 x⟩, hx₀⟩})
    (hemb : ∀ u : Z_diff, (emb u).val.val = ⟨inPre01Seed hs5 s0 s1 u.val,
      inPre01Seed_lt hth hkey hs5 s0 s1 u.val⟩)
    (h : W₂ → Fin (cubbySize n_max)) :
    (((insert x (S.filter fun u => facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
        cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x)).attach.filter fun u =>
      (uSlotOf n_max u.val ^^^ (h ⟨⟨inPre01Seed hs5 s0 s1 u.val,
        inPre01Seed_lt hth hkey hs5 s0 s1 u.val⟩,
        mem_W2_of_insert hth hkey hs5 s0 s1 S x W₂ hx₀ hinPre_mem u.property⟩).val) =
      (uSlotOf n_max x ^^^ (h ⟨⟨inPre01Seed hs5 s0 s1 x,
        inPre01Seed_lt hth hkey hs5 s0 s1 x⟩, hx₀⟩).val)).image Subtype.val).erase x ⊆
      (Z_diff.attach.filter fun u =>
        (uSlotOf n_max u.val ^^^ (h (emb u).val).val) =
        (uSlotOf n_max x ^^^ (h ⟨⟨inPre01Seed hs5 s0 s1 x,
          inPre01Seed_lt hth hkey hs5 s0 s1 x⟩, hx₀⟩).val)).image Subtype.val := by
  classical
  have hinj_pre := (inPre01Seed_disj_and_inj hth hkey hs5 s0 s1).2
  let x₀ : W₂ := ⟨⟨inPre01Seed hs5 s0 s1 x, inPre01Seed_lt hth hkey hs5 s0 s1 x⟩, hx₀⟩
  intro u hu
  obtain ⟨hne, huB⟩ := Finset.mem_erase.mp hu
  obtain ⟨⟨u', hu'⟩, hflt, rfl⟩ := Finset.mem_image.mp huB
  obtain ⟨_, hxor⟩ := Finset.mem_filter.mp hflt
  have huS : u' ∈ S ∧ facOfSeed0 hs5 s0 u' = facOfSeed0 hs5 s0 x ∧
      cLoc01Seed hs5 s0 s1 u' = cLoc01Seed hs5 s0 s1 x := by
    have hm := (Finset.mem_insert.mp hu').resolve_left hne
    exact ⟨(Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2⟩
  have hne_pre : inPre01Seed hs5 s0 s1 u' ≠ inPre01Seed hs5 s0 s1 x := by
    intro heq
    have heq_w : (⟨⟨inPre01Seed hs5 s0 s1 u', inPre01Seed_lt hth hkey hs5 s0 s1 u'⟩,
        mem_W2_of_insert hth hkey hs5 s0 s1 S x W₂ hx₀ hinPre_mem hu'⟩ : W₂) = x₀ :=
      Subtype.ext (Fin.ext heq)
    have hxor_eq : uSlotOf n_max u' ^^^ (h x₀).val = uSlotOf n_max x ^^^ (h x₀).val := by
      nth_rw 1 [← heq_w]
      exact hxor
    have huSlot : uSlotOf n_max u' = uSlotOf n_max x := by
      have hc := congrArg (· ^^^ (h x₀).val) hxor_eq
      simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using hc
    exact hne (hinj_pre u' x (Fin.ext heq) huSlot)
  have huZ : u' ∈ Z_diff := by
    rw [hZ_eq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, huS.1⟩, huS.2.1, huS.2.2, hne_pre⟩
  refine Finset.mem_image.mpr ⟨⟨u', huZ⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, rfl⟩
  have hemb_w : (⟨⟨inPre01Seed hs5 s0 s1 u', inPre01Seed_lt hth hkey hs5 s0 s1 u'⟩,
      mem_W2_of_insert hth hkey hs5 s0 s1 S x W₂ hx₀ hinPre_mem hu'⟩ : W₂) =
      (emb ⟨u', huZ⟩).val := Subtype.ext (hemb ⟨u', huZ⟩).symm
  rw [← hemb_w]
  exact hxor

private theorem sPref_good_card_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (s0 s1 : SingleKickSeed c U n_max)
    (S : Finset (Fin U)) (x : Fin U) (W₂ : Finset (Fin (2 ^ SuccinctWhp.w0Whp U)))
    (hx₀ : (⟨inPre01Seed hs5 s0 s1 x, inPre01Seed_lt hth hkey hs5 s0 s1 x⟩ :
      Fin (2 ^ SuccinctWhp.w0Whp U)) ∈ W₂)
    (hinPre_mem : ∀ u ∈ S.filter (fun u => facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
      cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x),
      (⟨inPre01Seed hs5 s0 s1 u, inPre01Seed_lt hth hkey hs5 s0 s1 u⟩ :
        Fin (2 ^ SuccinctWhp.w0Whp U)) ∈ W₂)
    (Z_diff : Finset (Fin U))
    (hZ_eq : Z_diff = (S.erase x |>.filter fun u =>
      facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
        cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x ∧
        inPre01Seed hs5 s0 s1 u ≠ inPre01Seed hs5 s0 s1 x))
    (emb : Z_diff → {z : W₂ // z ≠ ⟨⟨inPre01Seed hs5 s0 s1 x,
      inPre01Seed_lt hth hkey hs5 s0 s1 x⟩, hx₀⟩})
    (hemb : ∀ u : Z_diff, (emb u).val.val = ⟨inPre01Seed hs5 s0 s1 u.val,
      inPre01Seed_lt hth hkey hs5 s0 s1 u.val⟩)
    (h : W₂ → Fin (cubbySize n_max)) :
    #{u ∈ (insert x (S.filter fun u => facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
        cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x)).attach |
      (uSlotOf n_max u.val ^^^ (h ⟨⟨inPre01Seed hs5 s0 s1 u.val,
        inPre01Seed_lt hth hkey hs5 s0 s1 u.val⟩,
        mem_W2_of_insert hth hkey hs5 s0 s1 S x W₂ hx₀ hinPre_mem u.property⟩).val) =
      (uSlotOf n_max x ^^^ (h ⟨⟨inPre01Seed hs5 s0 s1 x,
        inPre01Seed_lt hth hkey hs5 s0 s1 x⟩, hx₀⟩).val)} ≤
      1 + #{z ∈ Z_diff.attach.image emb |
        ∃ u ∈ Z_diff, inPre01Seed hs5 s0 s1 u = z.val.val.val ∧
          (uSlotOf n_max u ^^^ (h z.val).val) =
          (uSlotOf n_max x ^^^ (h ⟨⟨inPre01Seed hs5 s0 s1 x,
            inPre01Seed_lt hth hkey hs5 s0 s1 x⟩, hx₀⟩).val)} := by
  classical
  have hinj_pre := (inPre01Seed_disj_and_inj hth hkey hs5 s0 s1).2
  let Zfc := insert x (S.filter fun u => facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
    cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x)
  let x₀ : W₂ := ⟨⟨inPre01Seed hs5 s0 s1 x, inPre01Seed_lt hth hkey hs5 s0 s1 x⟩, hx₀⟩
  let B' : Finset (Fin U) :=
    (Zfc.attach.filter fun u =>
      (uSlotOf n_max u.val ^^^ (h ⟨⟨inPre01Seed hs5 s0 s1 u.val,
        inPre01Seed_lt hth hkey hs5 s0 s1 u.val⟩,
        mem_W2_of_insert hth hkey hs5 s0 s1 S x W₂ hx₀ hinPre_mem u.property⟩).val) =
      (uSlotOf n_max x ^^^ (h x₀).val)).image Subtype.val
  have hB'_eq : #B' = #{u ∈ Zfc.attach |
      (uSlotOf n_max u.val ^^^ (h ⟨⟨inPre01Seed hs5 s0 s1 u.val,
        inPre01Seed_lt hth hkey hs5 s0 s1 u.val⟩,
        mem_W2_of_insert hth hkey hs5 s0 s1 S x W₂ hx₀ hinPre_mem u.property⟩).val) =
      (uSlotOf n_max x ^^^ (h x₀).val)} :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have hsub := sPref_diff_sub_image hth hkey hs5 s0 s1 S x W₂ hx₀ hinPre_mem Z_diff hZ_eq emb
    hemb h
  have hmap : (Z_diff.attach.filter fun u => (uSlotOf n_max u.val ^^^ (h (emb u).val).val) =
      (uSlotOf n_max x ^^^ (h x₀).val)).card ≤
      #{z ∈ Z_diff.attach.image emb | ∃ u ∈ Z_diff, inPre01Seed hs5 s0 s1 u = z.val.val.val ∧
        (uSlotOf n_max u ^^^ (h z.val).val) = (uSlotOf n_max x ^^^ (h x₀).val)} := by
    refine Finset.card_le_card_of_injOn (fun u => emb u) (fun u hu => ?_) ?_
    · obtain ⟨_, hxor⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_attach _ _),
        u.val, u.property, (congrArg Fin.val (hemb u)).symm, hxor⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      obtain ⟨_, hx1⟩ := Finset.mem_filter.mp hu₁
      obtain ⟨_, hx2⟩ := Finset.mem_filter.mp hu₂
      have huSlot : uSlotOf n_max u₁.val = uSlotOf n_max u₂.val := by
        have hH : h (emb u₁).val = h (emb u₂).val := congrArg (fun z => h z.val) heq
        have hx12 : uSlotOf n_max u₁.val ^^^ (h (emb u₁).val).val =
            uSlotOf n_max u₂.val ^^^ (h (emb u₁).val).val := by
          rw [hx1, ← hx2, hH]
        have hc := congrArg (· ^^^ (h (emb u₁).val).val) hx12
        simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using hc
      exact Subtype.ext (hinj_pre u₁.val u₂.val
        ((hemb u₁).symm.trans ((congrArg (fun z => z.val.val) heq).trans (hemb u₂))) huSlot)
  have her : #B' ≤ 1 + #(B'.erase x) := by
    by_cases hx : x ∈ B'
    · rw [Finset.card_erase_of_mem hx]
      omega
    · rw [Finset.erase_eq_of_notMem hx]
      omega
  rw [← hB'_eq]
  exact her.trans (Nat.add_le_add_left ((Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans hmap)) 1)

private theorem sPref_good_cond_expect_le {Bot₂ : Type*} [Fintype Bot₂] {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (s0 s1 : SingleKickSeed c U n_max)
    (S : Finset (Fin U)) (x : Fin U)
    (hcub_le : #{u ∈ S | facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
      cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x} ≤ 6 * cubbySize n_max)
    (W₂ : Finset (Fin (2 ^ SuccinctWhp.w0Whp U)))
    (hx₀ : (⟨inPre01Seed hs5 s0 s1 x, inPre01Seed_lt hth hkey hs5 s0 s1 x⟩ :
      Fin (2 ^ SuccinctWhp.w0Whp U)) ∈ W₂)
    (hinPre_mem : ∀ u ∈ S.filter (fun u => facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
      cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x),
      (⟨inPre01Seed hs5 s0 s1 u, inPre01Seed_lt hth hkey hs5 s0 s1 u⟩ :
        Fin (2 ^ SuccinctWhp.w0Whp U)) ∈ W₂)
    (H : Bot₂ → W₂ → Fin (cubbySize n_max))
    (hh_ind : IsKWiseIndependentHash (kIndepKick n_max) H) :
    𝔼 t2 : Bot₂, (((#{u ∈ (insert x (S.filter fun u =>
        facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
        cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x)).attach |
      (uSlotOf n_max u.val ^^^ (H t2 ⟨⟨inPre01Seed hs5 s0 s1 u.val,
        inPre01Seed_lt hth hkey hs5 s0 s1 u.val⟩,
        mem_W2_of_insert hth hkey hs5 s0 s1 S x W₂ hx₀ hinPre_mem u.property⟩).val) =
      (uSlotOf n_max x ^^^ (H t2 ⟨⟨inPre01Seed hs5 s0 s1 x,
        inPre01Seed_lt hth hkey hs5 s0 s1 x⟩, hx₀⟩).val)} : ℕ) : ℝ) ^ 4) ≤ 4447 := by
  classical
  let K := cubbySize n_max
  let x₀ : W₂ := ⟨⟨inPre01Seed hs5 s0 s1 x, inPre01Seed_lt hth hkey hs5 s0 s1 x⟩, hx₀⟩
  let Z_diff := S.erase x |>.filter fun u =>
    facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
      cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x ∧
      inPre01Seed hs5 s0 s1 u ≠ inPre01Seed hs5 s0 s1 x
  let emb : Z_diff → {z : W₂ // z ≠ x₀} := fun u =>
    ⟨⟨⟨inPre01Seed hs5 s0 s1 u.val, inPre01Seed_lt hth hkey hs5 s0 s1 u.val⟩,
      hinPre_mem u.val (Finset.mem_filter.mpr
        ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp u.property).1).2,
          (Finset.mem_filter.mp u.property).2.1, (Finset.mem_filter.mp u.property).2.2.1⟩)⟩,
      fun h => (Finset.mem_filter.mp u.property).2.2.2 (congrArg (fun z => z.val.val) h)⟩
  let P (y₀ : Fin K) (z : {z : W₂ // z ≠ x₀}) (y : Fin K) : Prop :=
    ∃ u ∈ Z_diff, inPre01Seed hs5 s0 s1 u = z.val.val.val ∧
      (uSlotOf n_max u ^^^ y.val) = (uSlotOf n_max x ^^^ y₀.val)
  have hmean := fun y₀ => sPref_good_hmean hth hkey hs5 s0 s1 S x hcub_le W₂ x₀ Z_diff
    (fun u hu => by
      obtain ⟨he, hf, hc, _⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp he).2, hf, hc⟩)
    emb (fun _ => rfl) y₀
  have hk_ge : 4 + 1 ≤ kIndepKick n_max := by
    have := one_le_mConc c n_max
    have := mConc_mul_le_kIndepKick hth
    have : 1 ≤ (slabScale n_max) ^ 6 := one_le_pow₀ (slabScale_pos n_max)
    nlinarith
  have hfib := expect_bucket_fourth_pow_fib_le (hh_ind.mono hk_ge) le_rfl x₀
    (Z_diff.attach.image emb) P hmean
  refine (Finset.expect_le_expect fun t2 _ => ?_).trans (hfib.trans_eq (by norm_num))
  have hle := sPref_good_card_le hth hkey hs5 s0 s1 S x W₂ hx₀ hinPre_mem
    Z_diff rfl emb (fun _ => rfl) (H t2)
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hle) 4

private theorem sPref_same_bucket_iff {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (θ : KickSeedPrefix c U n_max 32)
    (u x : Fin U)
    (hf : facOfSeed0 hs5 (θ 0) u = facOfSeed0 hs5 (θ 0) x)
    (hc : cLoc01Seed hs5 (θ 0) (θ 1) u = cLoc01Seed hs5 (θ 0) (θ 1) x) :
    ((encodeKey c U n_max θ u).sPref = (encodeKey c U n_max θ x).sPref) ↔
      (uSlotOf n_max u ^^^ (maskSaltedSeed2 (θ 2)
        ⟨inPre01Seed hs5 (θ 0) (θ 1) u, inPre01Seed_lt hth hkey hs5 (θ 0) (θ 1) u⟩).val) =
      (uSlotOf n_max x ^^^ (maskSaltedSeed2 (θ 2)
        ⟨inPre01Seed hs5 (θ 0) (θ 1) x, inPre01Seed_lt hth hkey hs5 (θ 0) (θ 1) x⟩).val) := by
  rw [encodeKey_sPref_eq_prePerm hth hs5 θ u, encodeKey_sPref_eq_prePerm hth hs5 θ x, hf, hc]
  have hmask (v : Fin U) :
      ((((v.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) ^^^
        evalSingleSeed c U n_max 2 θ 0 (inPre01Seed hs5 (θ 0) (θ 1) v) (cubbyExp n_max)) %
          cubbySize n_max =
      (uSlotOf n_max v ^^^ (maskSaltedSeed2 (θ 2)
        ⟨inPre01Seed hs5 (θ 0) (θ 1) v, inPre01Seed_lt hth hkey hs5 (θ 0) (θ 1) v⟩).val) := by
    have hlt : uSlotOf n_max v ^^^ (maskSaltedSeed2 (θ 2)
        ⟨inPre01Seed hs5 (θ 0) (θ 1) v,
          inPre01Seed_lt hth hkey hs5 (θ 0) (θ 1) v⟩).val < cubbySize n_max :=
      Nat.xor_lt_two_pow (uSlotOf_lt n_max v) (Fin.isLt _)
    have hev : evalSingleSeed c U n_max 2 θ 0 (inPre01Seed hs5 (θ 0) (θ 1) v) (cubbyExp n_max) =
        (maskSaltedSeed2 (θ 2) ⟨inPre01Seed hs5 (θ 0) (θ 1) v,
          inPre01Seed_lt hth hkey hs5 (θ 0) (θ 1) v⟩).val := by
      rw [evalSingleSeed_eq_evalSalted 2 θ (Nat.two_pow_pos _)
        (inPre01Seed_lt hth hkey hs5 (θ 0) (θ 1) v)]
      rfl
    change (uSlotOf n_max v ^^^ evalSingleSeed c U n_max 2 θ 0
        (inPre01Seed hs5 (θ 0) (θ 1) v) (cubbyExp n_max)) % cubbySize n_max = _
    rw [hev, Nat.mod_eq_of_lt hlt]
  constructor
  · intro hsp
    have hfin := (intraNREquiv c U n_max θ (facOfSeed0 hs5 (θ 0) x |||
      (cLoc01Seed hs5 (θ 0) (θ 1) x <<< SuccinctWhp.bWhp n_max))).injective (Fin.ext hsp)
    simpa only [Fin.ext_iff, hmask u, hmask x] using hfin
  · intro hxor
    have hfin : (⟨((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&&
          (cubbySize n_max - 1)) ^^^ evalSingleSeed c U n_max 2 θ 0
            (inPre01Seed hs5 (θ 0) (θ 1) u) (cubbyExp n_max)) % cubbySize n_max,
          Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (cubbySize n_max)) =
        ⟨((((x.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&&
          (cubbySize n_max - 1)) ^^^ evalSingleSeed c U n_max 2 θ 0
            (inPre01Seed hs5 (θ 0) (θ 1) x) (cubbyExp n_max)) % cubbySize n_max,
          Nat.mod_lt _ (Nat.two_pow_pos _)⟩ :=
      Fin.ext (by simpa only [hmask u, hmask x] using hxor)
    exact congrArg Fin.val (congrArg (intraNREquiv c U n_max θ (facOfSeed0 hs5 (θ 0) x |||
      (cLoc01Seed hs5 (θ 0) (θ 1) x <<< SuccinctWhp.bWhp n_max))) hfin)

private theorem sPref_card_le_of_seed2 {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max)
    (SOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Finset (Fin U))
    (xOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Fin U)
    (θ₀ : KickSeedPrefix c U n_max 32)
    (α : Fin (2 ^ (SuccinctWhp.w0Whp U - 1)))
    (t1 : DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max))
    (t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max)) :
    let s0 := θ₀ 0
    let s1 := θ₀ 1
    let S := SOf s0 s1
    let x := xOf s0 s1
    let Zfc := insert x (S.filter fun u => facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
      cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x)
    let θ := updateSeedAt 2 θ₀ (α, (t1, t2))
    #{u ∈ insert (xOf (θ 0) (θ 1)) (SOf (θ 0) (θ 1)) |
        (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ (xOf (θ 0) (θ 1))).fac ∧
        (encodeKey c U n_max θ u).cLocal = (encodeKey c U n_max θ (xOf (θ 0) (θ 1))).cLocal ∧
        (encodeKey c U n_max θ u).sPref = (encodeKey c U n_max θ (xOf (θ 0) (θ 1))).sPref} ≤
      #{u ∈ Zfc.attach | (uSlotOf n_max u.val ^^^ (maskSaltedSeed2 (α, (t1, t2))
        ⟨inPre01Seed hs5 s0 s1 u.val, inPre01Seed_lt hth hkey hs5 s0 s1 u.val⟩).val) =
        (uSlotOf n_max x ^^^ (maskSaltedSeed2 (α, (t1, t2))
          ⟨inPre01Seed hs5 s0 s1 x, inPre01Seed_lt hth hkey hs5 s0 s1 x⟩).val)} := by
  classical
  intro s0 s1 S x Zfc θ
  have hθ0 : θ 0 = s0 := updateSeedAt_ne (by decide) θ₀ _
  have hθ1 : θ 1 = s1 := updateSeedAt_ne (by decide) θ₀ _
  have hθ2 : θ 2 = (α, (t1, t2)) := updateSeedAt_self 2 θ₀ _
  have hmem_fn : ∀ v, v ∈ {u ∈ insert (xOf (θ 0) (θ 1)) (SOf (θ 0) (θ 1)) |
      (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ (xOf (θ 0) (θ 1))).fac ∧
      (encodeKey c U n_max θ u).cLocal = (encodeKey c U n_max θ (xOf (θ 0) (θ 1))).cLocal ∧
      (encodeKey c U n_max θ u).sPref = (encodeKey c U n_max θ (xOf (θ 0) (θ 1))).sPref} →
      v ∈ Zfc := by
    intro v hv
    obtain ⟨hv_ins, hf, hc, _⟩ := Finset.mem_filter.mp hv
    rw [hθ0, hθ1] at hv_ins
    rcases Finset.mem_insert.mp hv_ins with hvx | hvS
    · rw [hvx]
      exact Finset.mem_insert_self _ _
    · simp only [encodeKey_fac_eq_facOfSeed0 hs5, encodeKey_cLocal_eq_cLoc01Seed hth hs5,
        hθ0, hθ1] at hf hc
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hvS, hf, hc⟩)
  rw [← Finset.card_attach]
  refine Finset.card_le_card_of_injOn (fun u => ⟨u.val, hmem_fn u.val u.property⟩)
    (fun u _ => by
      obtain ⟨_, hf, hc, hsp⟩ := Finset.mem_filter.mp u.property
      have hx01 : xOf (θ 0) (θ 1) = x := by
        dsimp only [x]
        rw [hθ0, hθ1]
      have hf' : facOfSeed0 hs5 (θ 0) u.val = facOfSeed0 hs5 (θ 0) x :=
        (encodeKey_fac_eq_facOfSeed0 hs5 θ u.val).symm.trans
          (hf.trans (hx01 ▸ encodeKey_fac_eq_facOfSeed0 hs5 θ x))
      have hc' : cLoc01Seed hs5 (θ 0) (θ 1) u.val = cLoc01Seed hs5 (θ 0) (θ 1) x :=
        (encodeKey_cLocal_eq_cLoc01Seed hth hs5 θ u.val).symm.trans
          (hc.trans (hx01 ▸ encodeKey_cLocal_eq_cLoc01Seed hth hs5 θ x))
      have hsp' : (encodeKey c U n_max θ u.val).sPref = (encodeKey c U n_max θ x).sPref :=
        hx01 ▸ hsp
      have hxor := (sPref_same_bucket_iff hth hkey hs5 θ u.val x hf' hc').mp hsp'
      have hu_pre : (⟨inPre01Seed hs5 (θ 0) (θ 1) u.val,
          inPre01Seed_lt hth hkey hs5 (θ 0) (θ 1) u.val⟩ : Fin (2 ^ SuccinctWhp.w0Whp U)) =
          ⟨inPre01Seed hs5 s0 s1 u.val, inPre01Seed_lt hth hkey hs5 s0 s1 u.val⟩ :=
        Fin.ext (congr_arg₂ (fun a b => inPre01Seed hs5 a b u.val) hθ0 hθ1)
      have hx_pre : (⟨inPre01Seed hs5 (θ 0) (θ 1) x,
          inPre01Seed_lt hth hkey hs5 (θ 0) (θ 1) x⟩ : Fin (2 ^ SuccinctWhp.w0Whp U)) =
          ⟨inPre01Seed hs5 s0 s1 x, inPre01Seed_lt hth hkey hs5 s0 s1 x⟩ :=
        Fin.ext (congr_arg₂ (fun a b => inPre01Seed hs5 a b x) hθ0 hθ1)
      have hxor' : uSlotOf n_max u.val ^^^ (maskSaltedSeed2 (α, (t1, t2))
            ⟨inPre01Seed hs5 s0 s1 u.val, inPre01Seed_lt hth hkey hs5 s0 s1 u.val⟩).val =
          uSlotOf n_max x ^^^ (maskSaltedSeed2 (α, (t1, t2))
            ⟨inPre01Seed hs5 s0 s1 x, inPre01Seed_lt hth hkey hs5 s0 s1 x⟩).val := by
        rw [← hu_pre, ← hx_pre, ← hθ2]
        exact hxor
      exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hxor'⟩)
    (fun _ _ _ _ h => Subtype.ext (congrArg (fun q => q.val) h))

private theorem sPref_W2_card_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (x : Fin U) (F_set : Finset (Fin U)) (hF : #F_set ≤ 6 * cubbySize n_max)
    (toW₂ : Fin U → Fin (2 ^ SuccinctWhp.w0Whp U)) :
    #((insert x F_set).image toW₂) ≤ 8 * n_max := by
  have hl12 := slabScale_pow12_le_nMax hth
  have hl6 := cubbySize_eq_slabScale_pow n_max
  have hl6_12 : (slabScale n_max) ^ 6 ≤ (slabScale n_max) ^ 12 :=
    Nat.pow_le_pow_right (slabScale_pos n_max) (by decide)
  have hn1 : 1 ≤ n_max := (Nat.two_pow_pos _).trans_le hth
  calc #((insert x F_set).image toW₂) ≤ #(insert x F_set) := Finset.card_image_le
    _ ≤ #F_set + 1 := Finset.card_insert_le _ _
    _ ≤ 8 * n_max := by omega

private theorem expect_ite_mul_pow4_le {Bot : Type*} [Fintype Bot] [Nonempty Bot]
    {P : Bot → Prop} [DecidablePred P] {f g : Bot → ℕ} {B : ℝ}
    (hg : (𝔼 t : Bot, (g t : ℝ) ^ 4) ≤ B) (hf : ∀ t, P t → f t ≤ g t) :
    (𝔼 t : Bot, if P t then 3 * (f t : ℝ) ^ 4 else 0) ≤ 3 * B := by
  have hexp3 := mul_le_mul_of_nonneg_left hg (by norm_num : (0 : ℝ) ≤ 3)
  rw [Finset.mul_expect] at hexp3
  refine (Finset.expect_le_expect fun t _ => ?_).trans hexp3
  split_ifs with hP
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hf t hP) 4) (by norm_num)
  · positivity

private theorem expect_ite_eq_zero_of_false {α : Type*} [Fintype α] [Nonempty α]
    {P : α → Prop} [DecidablePred P] (f : α → ℝ) (hf : ∀ x, ¬ P x) :
    (𝔼 x : α, if P x then f x else 0) = 0 :=
  (Finset.expect_congr rfl fun x _ => ite_eq_right_iff.mpr fun h => absurd h (hf x)).trans
    (Fintype.expect_const _)

private theorem sPref_fiber_seed2_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max)
    (SOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Finset (Fin U))
    (xOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Fin U)
    (θ₀ : KickSeedPrefix c U n_max 32)
    (hcub : #{u ∈ SOf (θ₀ 0) (θ₀ 1) |
        facOfSeed0 hs5 (θ₀ 0) u = facOfSeed0 hs5 (θ₀ 0) (xOf (θ₀ 0) (θ₀ 1)) ∧
        cLoc01Seed hs5 (θ₀ 0) (θ₀ 1) u = cLoc01Seed hs5 (θ₀ 0) (θ₀ 1) (xOf (θ₀ 0) (θ₀ 1))} ≤
      6 * cubbySize n_max) :
    (𝔼 s2 : SingleKickSeed c U n_max,
      (let θ := updateSeedAt 2 θ₀ s2
       let S := SOf (θ 0) (θ 1)
       let x := xOf (θ 0) (θ 1)
       let B := {u ∈ insert x S |
          (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ x).fac ∧
          (encodeKey c U n_max θ u).cLocal = (encodeKey c U n_max θ x).cLocal ∧
          (encodeKey c U n_max θ u).sPref = (encodeKey c U n_max θ x).sPref}
       if #{u ∈ S | (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ x).fac ∧
            (encodeKey c U n_max θ u).cLocal = (encodeKey c U n_max θ x).cLocal} ≤
            6 * cubbySize n_max ∧ 2 ≤ #B ∧ #B ≤ z2CapKick c n_max then
         3 * (#B : ℝ) ^ 4 else 0)) ≤ 13500 := by
  classical
  have h640 := bCharWhp_ge_mul_ell hth
  have hsix_le_b : cubbyExp n_max ≤ SuccinctWhp.bCharWhp n_max := by
    unfold cubbyExp
    omega
  let s0 := θ₀ 0
  let s1 := θ₀ 1
  let S := SOf s0 s1
  let x := xOf s0 s1
  let toW₂ (u : Fin U) : Fin (2 ^ SuccinctWhp.w0Whp U) :=
    ⟨inPre01Seed hs5 s0 s1 u, inPre01Seed_lt hth hkey hs5 s0 s1 u⟩
  let Zfc := insert x (S.filter fun u => facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
    cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x)
  let W₂ := Zfc.image toW₂
  have hW₂ : #W₂ ≤ 8 * n_max := sPref_W2_card_le hth x _ hcub toW₂
  refine (expect_seed_bad_top_le hth W₂ hW₂ _ (B_good := 13341)
    (G_max := 3 * (z2CapKick c n_max : ℝ) ^ 4) (by norm_num) (by positivity)
    (fun s2 => by
      dsimp only
      split_ifs with hC
      · exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hC.2.2) 4) (by norm_num)
      · positivity)
    (z2CapKick_pow_four_le hth) fun α t1 hp => ?_).trans (by norm_num)
  have hsalted := evalSalted_goodTop_kWise hth le_rfl W₂ hp
  have hh_raw := hsalted.comp (e := fun z : W₂ => (⟨0, Nat.two_pow_pos _⟩, z))
    (fun _ _ h => (Prod.mk.inj h).2)
  have hh_H : IsKWiseIndependentHash (kIndepKick n_max)
      (fun t2 (z : W₂) => maskSaltedSeed2 (α, (t1, t2)) z.val) := by
    have heq : (fun t2 (z : W₂) =>
        (⟨(BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (α, (t1, t2))
          (⟨0, Nat.two_pow_pos _⟩, z.val)).val % 2 ^ cubbyExp n_max,
          Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ cubbyExp n_max))) =
        (fun t2 z => maskSaltedSeed2 (α, (t1, t2)) z.val) := by
      funext t2 z
      apply Fin.ext
      exact (Nat.and_two_pow_sub_one_eq_mod _ _).symm
    exact heq ▸ (isKWiseIndependentHash_mask_le hsix_le_b hh_raw)
  have hx₀ : toW₂ x ∈ W₂ := Finset.mem_image_of_mem _ (Finset.mem_insert_self x _)
  have hin_mem : ∀ u ∈ S.filter (fun u => facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
      cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x), toW₂ u ∈ W₂ := fun u hu =>
    Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hu)
  have hexp := sPref_good_cond_expect_le hth hkey hs5 s0 s1 S x hcub W₂ hx₀ hin_mem _ hh_H
  exact (expect_ite_mul_pow4_le hexp fun t2 _ =>
    sPref_card_le_of_seed2 hth hkey hs5 SOf xOf θ₀ α t1 t2).trans (by norm_num)

private theorem sPref_smallU_card_le_three {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hlt : keyBits U < SuccinctWhp.bWhp n_max + cubbyExp n_max + 2)
    (θ : KickSeedPrefix c U n_max 32) (S : Finset (Fin U)) (x : Fin U) :
    #{u ∈ insert x S |
      (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ x).fac ∧
      (encodeKey c U n_max θ u).cLocal = (encodeKey c U n_max θ x).cLocal ∧
      (encodeKey c U n_max θ u).sPref = (encodeKey c U n_max θ x).sPref} ≤ 3 := by
  let B := {u ∈ insert x S |
    (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ x).fac ∧
    (encodeKey c U n_max θ u).cLocal = (encodeKey c U n_max θ x).cLocal ∧
    (encodeKey c U n_max θ u).sPref = (encodeKey c U n_max θ x).sPref}
  let f : Fin (SuccinctWhp.numBucketsWhp n_max) :=
    ⟨(encodeKey c U n_max θ x).fac, (valid_encodeKey hth θ x).1⟩
  let cl : Fin (cubbiesPerFac n_max) :=
    ⟨(encodeKey c U n_max θ x).cLocal, (valid_encodeKey hth θ x).2.1⟩
  let r : Fin (cubbySize n_max) :=
    ⟨(encodeKey c U n_max θ x).sPref, (valid_encodeKey hth θ x).2.2.2.1⟩
  have h2 := sPrefLoad_le_two_of_lt_keyBits hth hlt θ S f cl r
  have hsub : B.erase x ⊆ {u ∈ S | (encodeKey c U n_max θ u).fac = f.val ∧
      (encodeKey c U n_max θ u).cLocal = cl.val ∧
      (encodeKey c U n_max θ u).sPref = r.val} := fun u hu => by
    obtain ⟨hne, huB⟩ := Finset.mem_erase.mp hu
    obtain ⟨hu_ins, h⟩ := Finset.mem_filter.mp huB
    exact Finset.mem_filter.mpr ⟨(Finset.mem_insert.mp hu_ins).resolve_left hne, h⟩
  have hc2 : #(B.erase x) ≤ 2 := (Finset.card_le_card hsub).trans h2
  change #B ≤ 3
  by_cases hx : x ∈ B
  · rw [Finset.card_erase_of_mem hx] at hc2
    omega
  · rw [Finset.erase_eq_of_notMem hx] at hc2
    omega

/-- **Expected Zone-1 bucket-rebuild subset work (`z2CapKick` capacity, all `U`)**:
conditioned on `cubbyLoad ≤ 6 * cubbySize n_max` and `#B ≤ z2CapKick c n_max`, the expected
subset-supremum work `bktSubWork 25 B` is at most `13500`. -/
theorem expect_sPrefUpdateWork_z2Cap_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (SOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Finset (Fin U))
    (xOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Fin U) :
    (𝔼 θ : KickSeedPrefix c U n_max 32,
      (let S := SOf (θ 0) (θ 1)
       let x := xOf (θ 0) (θ 1)
       let B := {u ∈ insert x S |
          (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ x).fac ∧
          (encodeKey c U n_max θ u).cLocal = (encodeKey c U n_max θ x).cLocal ∧
          (encodeKey c U n_max θ u).sPref = (encodeKey c U n_max θ x).sPref}
       if #{u ∈ S | (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ x).fac ∧
            (encodeKey c U n_max θ u).cLocal = (encodeKey c U n_max θ x).cLocal} ≤
            6 * cubbySize n_max ∧ 2 ≤ #B ∧ #B ≤ z2CapKick c n_max then
         (bktSubWork c U n_max 25 θ B : ℝ) else 0)) ≤ 13500 := by
  classical
  have hs5 := bkt_hs5 hth
  let BOf (θ : KickSeedPrefix c U n_max 32) : Finset (Fin U) :=
    {u ∈ insert (xOf (θ 0) (θ 1)) (SOf (θ 0) (θ 1)) |
      (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ (xOf (θ 0) (θ 1))).fac ∧
      (encodeKey c U n_max θ u).cLocal = (encodeKey c U n_max θ (xOf (θ 0) (θ 1))).cLocal ∧
      (encodeKey c U n_max θ u).sPref = (encodeKey c U n_max θ (xOf (θ 0) (θ 1))).sPref}
  let Cond (θ : KickSeedPrefix c U n_max 32) : Prop :=
    #{u ∈ SOf (θ 0) (θ 1) |
        (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ (xOf (θ 0) (θ 1))).fac ∧
        (encodeKey c U n_max θ u).cLocal = (encodeKey c U n_max θ (xOf (θ 0) (θ 1))).cLocal} ≤
      6 * cubbySize n_max ∧ 2 ≤ #(BOf θ) ∧ #(BOf θ) ≤ z2CapKick c n_max
  have hB_inv : ∀ θ sd, BOf (updateSeedAt 25 θ sd) = BOf θ := fun θ sd => by
    ext u
    simp only [BOf, Finset.mem_filter, Finset.mem_insert,
      updateSeedAt_ne (by decide : (0 : Fin 32) ≠ 25),
      updateSeedAt_ne (by decide : (1 : Fin 32) ≠ 25),
      encodeKey_updateSeedAt_eq (j := 25) (by decide) θ sd]
  have hC_inv : ∀ θ sd, Cond (updateSeedAt 25 θ sd) ↔ Cond θ := fun θ sd => by
    simp only [Cond, hB_inv θ sd, updateSeedAt_ne (by decide : (0 : Fin 32) ≠ 25),
      updateSeedAt_ne (by decide : (1 : Fin 32) ≠ 25),
      encodeKey_updateSeedAt_eq (j := 25) (by decide) θ sd]
  refine (expect_salt_factor_out hth 25 BOf Cond hB_inv hC_inv fun θ h => h.2).trans ?_
  by_cases hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U
  · refine expect_split_seedAt 2 _ fun θ₀ => ?_
    by_cases hcub : #{u ∈ SOf (θ₀ 0) (θ₀ 1) |
        facOfSeed0 hs5 (θ₀ 0) u = facOfSeed0 hs5 (θ₀ 0) (xOf (θ₀ 0) (θ₀ 1)) ∧
        cLoc01Seed hs5 (θ₀ 0) (θ₀ 1) u = cLoc01Seed hs5 (θ₀ 0) (θ₀ 1) (xOf (θ₀ 0) (θ₀ 1))} ≤
        6 * cubbySize n_max
    · exact sPref_fiber_seed2_le hth hkey hs5 SOf xOf θ₀ hcub
    · have hnf : ∀ s2 : SingleKickSeed c U n_max, ¬ Cond (updateSeedAt 2 θ₀ s2) := by
        intro s2 ⟨hc_le, _⟩
        apply hcub
        refine (le_of_eq (congrArg Finset.card (Finset.filter_congr fun u _ => ?_))).trans hc_le
        simp only [updateSeedAt_ne (by decide : (0 : Fin 32) ≠ 2),
          updateSeedAt_ne (by decide : (1 : Fin 32) ≠ 2)]
        rw [encodeKey_fac_eq_facOfSeed0 hs5, encodeKey_fac_eq_facOfSeed0 hs5,
          encodeKey_cLocal_eq_cLoc01Seed hth hs5, encodeKey_cLocal_eq_cLoc01Seed hth hs5]
        rfl
      exact (expect_ite_eq_zero_of_false _ hnf).le.trans (by norm_num)
  · refine (Finset.expect_le_expect fun θ _ => ?_).trans_eq (Fintype.expect_const _)
    split_ifs with hC
    · have hr3 : (#(BOf θ) : ℝ) ≤ 3 := by
        exact_mod_cast sPref_smallU_card_le_three hth (not_le.mp hkey) θ (SOf (θ 0) (θ 1))
          (xOf (θ 0) (θ 1))
      calc 3 * (#(BOf θ) : ℝ) ^ 4 ≤ 3 * (3 : ℝ) ^ 4 := by gcongr
        _ ≤ 13500 := by norm_num
    · norm_num

/-- **Expected Zone-1 bucket-rebuild subset work (`bktCapKick` capacity, all `U`)**:
conditioned on `cubbyLoad ≤ 6 * cubbySize n_max` and `#B ≤ bktCapKick n_max`, the expected
subset-supremum work `bktSubWork 25 B` is at most `13500`. -/
theorem expect_sPrefUpdateWork_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (SOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Finset (Fin U))
    (xOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Fin U) :
    (𝔼 θ : KickSeedPrefix c U n_max 32,
      (let S := SOf (θ 0) (θ 1)
       let x := xOf (θ 0) (θ 1)
       let B := {u ∈ insert x S |
          (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ x).fac ∧
          (encodeKey c U n_max θ u).cLocal = (encodeKey c U n_max θ x).cLocal ∧
          (encodeKey c U n_max θ u).sPref = (encodeKey c U n_max θ x).sPref}
       if #{u ∈ S | (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ x).fac ∧
            (encodeKey c U n_max θ u).cLocal = (encodeKey c U n_max θ x).cLocal} ≤
            6 * cubbySize n_max ∧ 2 ≤ #B ∧ #B ≤ bktCapKick n_max then
         (bktSubWork c U n_max 25 θ B : ℝ) else 0)) ≤ 13500 := by
  refine (Finset.expect_le_expect fun θ _ => ?_).trans
    (expect_sPrefUpdateWork_z2Cap_le hth SOf xOf)
  dsimp only
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exfalso
    exact h2 ⟨h1.1, h1.2.1, h1.2.2.trans (bktCapKick_le_z2CapKick hth)⟩
  · positivity
  · exact le_rfl

private theorem z2_good_card_le {U n_max : ℕ} (Z₂ : Finset (Fin U)) (x : Fin U) (facFn : Fin U → ℕ)
    (W₂₄ : Finset (Fin (2 ^ SuccinctWhp.w0Whp U)))
    (htoW : ∀ u ∈ insert x Z₂,
      (⟨u.val, (u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)).trans_le
        (Nat.pow_le_pow_right two_pos (le_max_right 1 _))⟩ : Fin (2 ^ SuccinctWhp.w0Whp U)) ∈
        W₂₄)
    (Z_fac : Finset (Fin U)) (hZ_fac : Z_fac = (Z₂.erase x |>.filter fun u => facFn u = facFn x))
    (emb : Z_fac → {z : W₂₄ // z ≠ ⟨⟨x.val,
      (x.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)).trans_le
        (Nat.pow_le_pow_right two_pos (le_max_right 1 _))⟩,
      htoW x (Finset.mem_insert_self x Z₂)⟩})
    (hemb : ∀ u : Z_fac, (emb u).val.val.val = u.val.val)
    (h : W₂₄ → Fin (2 ^ z2SubBits n_max)) :
    #{u ∈ (insert x Z₂).attach | facFn u.val = facFn x ∧
      (h ⟨⟨u.val.val, (u.val.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)).trans_le
        (Nat.pow_le_pow_right two_pos (le_max_right 1 _))⟩, htoW u.val u.property⟩).val =
      (h ⟨⟨x.val, (x.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)).trans_le
        (Nat.pow_le_pow_right two_pos (le_max_right 1 _))⟩,
        htoW x (Finset.mem_insert_self x Z₂)⟩).val} ≤
      1 + #{z ∈ Z_fac.attach.image emb |
        h z.val = h ⟨⟨x.val, (x.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)).trans_le
          (Nat.pow_le_pow_right two_pos (le_max_right 1 _))⟩,
          htoW x (Finset.mem_insert_self x Z₂)⟩} := by
  classical
  let toW (u : Fin U) : Fin (2 ^ SuccinctWhp.w0Whp U) :=
    ⟨u.val, (u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)).trans_le
      (Nat.pow_le_pow_right two_pos (le_max_right 1 _))⟩
  let x₀ : W₂₄ := ⟨toW x, htoW x (Finset.mem_insert_self x Z₂)⟩
  let B' := (insert x Z₂).attach.filter fun u => facFn u.val = facFn x ∧
    (h ⟨toW u.val, htoW u.val u.property⟩).val = (h x₀).val
  let B_u := B'.image Subtype.val
  have hB_u : #B_u = #B' := Finset.card_image_of_injective _ Subtype.val_injective
  have hsub : B_u.erase x ⊆
      (Z_fac.attach.filter fun u => h (emb u).val = h x₀).image Subtype.val :=
    fun u hu => by
      obtain ⟨hne, huB⟩ := Finset.mem_erase.mp hu
      obtain ⟨⟨u', hu'⟩, hflt, rfl⟩ := Finset.mem_image.mp huB
      obtain ⟨_, hf, heq⟩ := Finset.mem_filter.mp hflt
      have huZ : u' ∈ Z_fac := by
        rw [hZ_fac]
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hne, (Finset.mem_insert.mp hu').resolve_left hne⟩, hf⟩
      refine Finset.mem_image.mpr ⟨⟨u', huZ⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_attach _ _, ?_⟩, rfl⟩
      have hemb_w : (emb ⟨u', huZ⟩).val = ⟨toW u', htoW u' hu'⟩ :=
        Subtype.ext (Fin.ext (hemb ⟨u', huZ⟩))
      rw [hemb_w]
      exact Fin.ext heq
  have hmap : (Z_fac.attach.filter fun u => h (emb u).val = h x₀).card ≤
      #{z ∈ Z_fac.attach.image emb | h z.val = h x₀} :=
    Finset.card_le_card_of_injOn (fun u => emb u)
      (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_attach _ _),
        (Finset.mem_filter.mp hu).2⟩)
      (fun u₁ _ u₂ _ heq => Subtype.ext (Fin.ext
        ((hemb u₁).symm.trans ((congrArg (fun z => z.val.val.val) heq).trans (hemb u₂)))))
  have her : #B_u ≤ 1 + #(B_u.erase x) := by
    by_cases hx : x ∈ B_u
    · rw [Finset.card_erase_of_mem hx]
      omega
    · rw [Finset.erase_eq_of_notMem hx]
      omega
  rw [← hB_u]
  exact her.trans (Nat.add_le_add_left ((Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans hmap)) 1)

private theorem z2_good_cond_expect_le {Bot₂₄ : Type*} [Fintype Bot₂₄] {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (Z₂ : Finset (Fin U)) (x : Fin U) (facFn : Fin U → ℕ)
    (hfac_le : #{u ∈ Z₂ | facFn u = facFn x} ≤ 4 * (slabScale n_max) ^ 10)
    (W₂₄ : Finset (Fin (2 ^ SuccinctWhp.w0Whp U)))
    (htoW : ∀ u ∈ insert x Z₂,
      (⟨u.val, (u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)).trans_le
        (Nat.pow_le_pow_right two_pos (le_max_right 1 _))⟩ : Fin (2 ^ SuccinctWhp.w0Whp U)) ∈
        W₂₄)
    (H : Bot₂₄ → W₂₄ → Fin (2 ^ z2SubBits n_max))
    (hh_ind : IsKWiseIndependentHash (kIndepKick n_max) H) :
    𝔼 t2 : Bot₂₄, (((#{u ∈ (insert x Z₂).attach | facFn u.val = facFn x ∧
      (H t2 ⟨⟨u.val.val, (u.val.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)).trans_le
        (Nat.pow_le_pow_right two_pos (le_max_right 1 _))⟩, htoW u.val u.property⟩).val =
      (H t2 ⟨⟨x.val, (x.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)).trans_le
        (Nat.pow_le_pow_right two_pos (le_max_right 1 _))⟩,
        htoW x (Finset.mem_insert_self x Z₂)⟩).val} : ℕ) : ℝ) ^ 4) ≤ 52 := by
  classical
  let SB := 2 ^ z2SubBits n_max
  let toW (u : Fin U) : Fin (2 ^ SuccinctWhp.w0Whp U) :=
    ⟨u.val, (u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)).trans_le
      (Nat.pow_le_pow_right two_pos (le_max_right 1 _))⟩
  let x₀ : W₂₄ := ⟨toW x, htoW x (Finset.mem_insert_self x Z₂)⟩
  let Z_fac := Z₂.erase x |>.filter fun u => facFn u = facFn x
  let emb : Z_fac → {z : W₂₄ // z ≠ x₀} := fun u =>
    ⟨⟨toW u.val, htoW u.val (Finset.mem_insert_of_mem
        (Finset.mem_erase.mp (Finset.mem_filter.mp u.property).1).2)⟩,
      fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp u.property).1).1
        (Fin.ext (congrArg (fun z => z.val.val) h))⟩
  let R : Finset {z : W₂₄ // z ≠ x₀} := Z_fac.attach.image emb
  let P (y₀ : Fin SB) (_z : {z : W₂₄ // z ≠ x₀}) (y : Fin SB) : Prop := y = y₀
  have hmean (y₀ : Fin SB) : ∑ _z ∈ R, (𝔼 y : Fin SB, if P y₀ _z y then (1 : ℝ) else 0) ≤ 1 := by
    have hp : ∀ z ∈ R, (𝔼 y : Fin SB, if P y₀ z y then (1 : ℝ) else 0) = (1 : ℝ) / SB := by
      intro z _
      rw [Fintype.expect_boole, Finset.dens_eq_card_div_card, Fintype.card_fin]
      have hcard1 : #{y : Fin SB | P y₀ z y} = 1 :=
        Finset.card_eq_one.mpr ⟨y₀, Finset.ext fun y =>
          ⟨fun h => Finset.mem_singleton.mpr (Finset.mem_filter.mp h).2,
           fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton.mp h⟩⟩⟩
      rw [hcard1, Nat.cast_one, NNRat.cast_div, NNRat.cast_one, NNRat.cast_natCast]
    have hSB_eq : SB = 4 * (slabScale n_max) ^ 10 := by
      dsimp only [SB]
      unfold z2SubBits slabScale
      rw [Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm 10]
      ring
    have hR_le : #R ≤ SB := by
      calc #R ≤ #Z_fac.attach := Finset.card_image_le
        _ = #Z_fac := Finset.card_attach
        _ ≤ #{u ∈ Z₂ | facFn u = facFn x} := Finset.card_le_card fun u hu => by
              obtain ⟨he, hf⟩ := Finset.mem_filter.mp hu
              exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp he).2, hf⟩
        _ ≤ 4 * (slabScale n_max) ^ 10 := hfac_le
        _ = SB := hSB_eq.symm
    rw [Finset.sum_congr rfl hp, Finset.sum_const, nsmul_eq_mul, mul_one_div,
      div_le_one (Nat.cast_pos.mpr (Nat.two_pow_pos _))]
    exact_mod_cast hR_le
  have hk_ge : 4 + 1 ≤ kIndepKick n_max := by
    have := one_le_mConc c n_max
    have := mConc_mul_le_kIndepKick hth
    have : 1 ≤ (slabScale n_max) ^ 6 := one_le_pow₀ (slabScale_pos n_max)
    nlinarith
  have hfib := expect_bucket_fourth_pow_fib_le (hh_ind.mono hk_ge) le_rfl x₀ R P hmean
  refine (Finset.expect_le_expect fun t2 _ => ?_).trans (hfib.trans_eq (by norm_num))
  have hle := z2_good_card_le Z₂ x facFn W₂₄ htoW Z_fac rfl emb (fun _ => rfl) (H t2)
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hle) 4

private theorem z2_card_le_of_seed24 {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hs3 : 3 < 2 ^ SuccinctWhp.bCharWhp n_max)
    (hsub_le_b : z2SubBits n_max ≤ SuccinctWhp.bCharWhp n_max)
    (Z2Of : KickSeedPrefix c U n_max 32 → Finset (Fin U))
    (hZ2_24 : ∀ θ sd, Z2Of (updateSeedAt 24 θ sd) = Z2Of θ)
    (xOf : KickSeedPrefix c U n_max 32 → Fin U)
    (hx_24 : ∀ θ sd, xOf (updateSeedAt 24 θ sd) = xOf θ)
    (θ₀ : KickSeedPrefix c U n_max 32)
    (α : Fin (2 ^ (SuccinctWhp.w0Whp U - 1)))
    (t1 : DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max))
    (t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max)) :
    let θ := updateSeedAt 24 θ₀ (α, (t1, t2))
    let Z₂ := Z2Of θ₀
    let x := xOf θ₀
    #{u ∈ insert (xOf θ) (Z2Of θ) | z2BucketOf c U n_max θ u = z2BucketOf c U n_max θ (xOf θ)} ≤
      #{u ∈ (insert x Z₂).attach | (encodeKey c U n_max θ₀ u.val).fac =
          (encodeKey c U n_max θ₀ x).fac ∧
        ((BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (α, (t1, t2))
          (⟨3, hs3⟩, ⟨u.val.val, (u.val.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)).trans_le
            (Nat.pow_le_pow_right two_pos (le_max_right 1 _))⟩)).val &&&
          (2 ^ z2SubBits n_max - 1)) =
        ((BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (α, (t1, t2))
          (⟨3, hs3⟩, ⟨x.val, (x.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)).trans_le
            (Nat.pow_le_pow_right two_pos (le_max_right 1 _))⟩)).val &&&
          (2 ^ z2SubBits n_max - 1))} := by
  classical
  intro θ Z₂ x
  let toW (u : Fin U) : Fin (2 ^ SuccinctWhp.w0Whp U) :=
    ⟨u.val, (u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)).trans_le
      (Nat.pow_le_pow_right two_pos (le_max_right 1 _))⟩
  have hmem_fn : ∀ v, v ∈ insert (xOf θ) (Z2Of θ) → v ∈ insert x Z₂ := by
    intro v hv
    dsimp only [θ, Z₂, x] at hv ⊢
    rw [hZ2_24 θ₀ _, hx_24 θ₀ _] at hv
    exact hv
  rw [← Finset.card_attach]
  refine Finset.card_le_card_of_injOn
    (fun u => (⟨u.val, hmem_fn u.val (Finset.mem_filter.mp u.property).1⟩ : ↥(insert x Z₂)))
    (fun u _ => by
      have hu_mem := Finset.mem_filter.mp u.property
      have hb : z2BucketOf c U n_max θ u.val = z2BucketOf c U n_max θ x :=
        hu_mem.2.trans (congrArg (z2BucketOf c U n_max θ) (by
          dsimp only [θ, x]
          exact hx_24 θ₀ _))
      have hfac_u : (encodeKey c U n_max θ u.val).fac < 2 ^ SuccinctWhp.bWhp n_max :=
        (valid_encodeKey hth θ u.val).1
      have hfac_x : (encodeKey c U n_max θ x).fac < 2 ^ SuccinctWhp.bWhp n_max :=
        (valid_encodeKey hth θ x).1
      have hb_eq : (encodeKey c U n_max θ u.val).fac |||
            ((z2HashOf c U n_max θ u.val &&& (2 ^ z2SubBits n_max - 1)) <<<
              SuccinctWhp.bWhp n_max) =
          (encodeKey c U n_max θ x).fac |||
            ((z2HashOf c U n_max θ x &&& (2 ^ z2SubBits n_max - 1)) <<<
              SuccinctWhp.bWhp n_max) := by
        have hlt_u := z2Pair_pack_lt hth hfac_u
          (Nat.and_two_pow_sub_one_lt (z2HashOf c U n_max θ u.val) (z2SubBits n_max))
        have hlt_x := z2Pair_pack_lt hth hfac_x
          (Nat.and_two_pow_sub_one_lt (z2HashOf c U n_max θ x) (z2SubBits n_max))
        simpa only [z2BucketOf, Fin.ext_iff, Nat.mod_eq_of_lt hlt_u, Nat.mod_eq_of_lt hlt_x]
          using hb
      obtain ⟨hf, hsub⟩ := z2Pair_pack_inj hfac_u hfac_x hb_eq
      dsimp only [θ] at hf
      rw [encodeKey_updateSeedAt_eq (j := 24) (by decide) θ₀ _ u.val,
        encodeKey_updateSeedAt_eq (j := 24) (by decide) θ₀ _ x] at hf
      refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hf, ?_⟩
      have hmask (v : Fin U) :
          (BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
            (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
            (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (α, (t1, t2))
            (⟨3, hs3⟩, toW v)).val &&& (2 ^ z2SubBits n_max - 1) =
          z2HashOf c U n_max θ v &&& (2 ^ z2SubBits n_max - 1) := by
        dsimp only [θ, z2HashOf, evalSingleSeed]
        rw [updateSeedAt_self,
          (Fin.ext (Nat.mod_eq_of_lt hs3) : (⟨3 % 2 ^ SuccinctWhp.bCharWhp n_max,
            Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin _) = ⟨3, hs3⟩),
          (Fin.ext (Nat.mod_eq_of_lt (toW v).isLt) :
            (⟨v.val % 2 ^ SuccinctWhp.w0Whp U, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin _) = toW v)]
        simp_rw [Nat.and_two_pow_sub_one_eq_mod]
        rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hsub_le_b)]
      rw [hmask u.val, hmask x]
      exact hsub)
    (fun _ _ _ _ h => Subtype.ext (congrArg (fun q => q.val) h))

private theorem z2_fiber_seed24_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (Z2Of : KickSeedPrefix c U n_max 32 → Finset (Fin U)) (hZ2 : ∀ θ, #(Z2Of θ) ≤ 2 * n_max)
    (hZ2_24 : ∀ θ sd, Z2Of (updateSeedAt 24 θ sd) = Z2Of θ)
    (xOf : KickSeedPrefix c U n_max 32 → Fin U)
    (hx_24 : ∀ θ sd, xOf (updateSeedAt 24 θ sd) = xOf θ)
    (θ₀ : KickSeedPrefix c U n_max 32)
    (hfac : #{u ∈ Z2Of θ₀ | (encodeKey c U n_max θ₀ u).fac =
      (encodeKey c U n_max θ₀ (xOf θ₀)).fac} ≤ 4 * (slabScale n_max) ^ 10) :
    (𝔼 s24 : SingleKickSeed c U n_max,
      (let θ := updateSeedAt 24 θ₀ s24
       let x := xOf θ
       let B := {u ∈ insert x (Z2Of θ) | z2BucketOf c U n_max θ u = z2BucketOf c U n_max θ x}
       if #{u ∈ Z2Of θ | (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ x).fac} ≤
            4 * (slabScale n_max) ^ 10 ∧ 2 ≤ #B ∧ #B ≤ z2CapKick c n_max then
         3 * (#B : ℝ) ^ 4 else 0)) ≤ 160 := by
  classical
  obtain ⟨hs3, hsub_le_b⟩ := z2_seed_bits_cond hth
  let toW : Fin U → Fin (2 ^ SuccinctWhp.w0Whp U) := toW0
  let Z₂ := Z2Of θ₀
  let x := xOf θ₀
  let W₂₄ := (insert x Z₂).image toW
  have hW₂₄ : #W₂₄ ≤ 8 * n_max := by
    have hz : #Z₂ ≤ 2 * n_max := hZ2 θ₀
    have hn1 : 1 ≤ n_max := (Nat.two_pow_pos _).trans_le hth
    exact Finset.card_image_le.trans ((Finset.card_insert_le _ _).trans (by omega))
  refine (expect_seed_bad_top_le hth W₂₄ hW₂₄ _ (B_good := 156)
    (G_max := 3 * (z2CapKick c n_max : ℝ) ^ 4) (by norm_num) (by positivity)
    (fun s24 => by
      dsimp only
      split_ifs with hC
      · exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hC.2.2) 4) (by norm_num)
      · positivity)
    (z2CapKick_pow_four_le hth) fun α t1 hp => ?_).trans (by norm_num)
  have hsalted := evalSalted_goodTop_kWise hth le_rfl W₂₄ hp
  have hh_raw := hsalted.comp (e := fun z : W₂₄ => (⟨3, hs3⟩, z))
    (fun _ _ h => (Prod.mk.inj h).2)
  have hh_sub := isKWiseIndependentHash_mask_le hsub_le_b hh_raw
  have htoW : ∀ u ∈ insert x Z₂, toW u ∈ W₂₄ := fun u hu => Finset.mem_image_of_mem _ hu
  have hexp := z2_good_cond_expect_le hth Z₂ x (fun u => (encodeKey c U n_max θ₀ u).fac)
    hfac W₂₄ htoW _ hh_sub
  exact (expect_ite_mul_pow4_le hexp fun t2 _ =>
    z2_card_le_of_seed24 hth hs3 hsub_le_b Z2Of hZ2_24 xOf hx_24 θ₀ α t1 t2).trans
    (by norm_num)

/-- **Expected Zone-2 bucket-rebuild subset work (`≤ 160`, all `U`)**: for any `(24, 26)`-invariant
Zone-2 candidate set `Z2Of θ` (`#(Z2Of θ) ≤ 2 * n_max`) and target key `xOf θ`, conditioned on
facility load `≤ 4 * (slabScale n_max) ^ 10` and `2 ≤ #B ≤ z2CapKick c n_max`, the expected
subset-supremum work `bktSubWork 26 B` is at most `160`. -/
theorem expect_z2UpdateWork_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (Z2Of : KickSeedPrefix c U n_max 32 → Finset (Fin U)) (hZ2 : ∀ θ, #(Z2Of θ) ≤ 2 * n_max)
    (hZ2_24 : ∀ θ sd, Z2Of (updateSeedAt 24 θ sd) = Z2Of θ)
    (hZ2_26 : ∀ θ sd, Z2Of (updateSeedAt 26 θ sd) = Z2Of θ)
    (xOf : KickSeedPrefix c U n_max 32 → Fin U)
    (hx_24 : ∀ θ sd, xOf (updateSeedAt 24 θ sd) = xOf θ)
    (hx_26 : ∀ θ sd, xOf (updateSeedAt 26 θ sd) = xOf θ) :
    (𝔼 θ : KickSeedPrefix c U n_max 32,
      (let x := xOf θ
       let B := {u ∈ insert x (Z2Of θ) | z2BucketOf c U n_max θ u = z2BucketOf c U n_max θ x}
       if #{u ∈ Z2Of θ | (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ x).fac} ≤
            4 * (slabScale n_max) ^ 10 ∧ 2 ≤ #B ∧ #B ≤ z2CapKick c n_max then
         (bktSubWork c U n_max 26 θ B : ℝ) else 0)) ≤ 160 := by
  classical
  let BOf (θ : KickSeedPrefix c U n_max 32) : Finset (Fin U) :=
    {u ∈ insert (xOf θ) (Z2Of θ) | z2BucketOf c U n_max θ u = z2BucketOf c U n_max θ (xOf θ)}
  let Cond (θ : KickSeedPrefix c U n_max 32) : Prop :=
    #{u ∈ Z2Of θ | (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ (xOf θ)).fac} ≤
        4 * (slabScale n_max) ^ 10 ∧
      2 ≤ #(BOf θ) ∧ #(BOf θ) ≤ z2CapKick c n_max
  have hB_inv : ∀ θ sd, BOf (updateSeedAt 26 θ sd) = BOf θ := fun θ sd => by
    ext u
    simp only [BOf, Finset.mem_filter, Finset.mem_insert, hZ2_26 θ sd, hx_26 θ sd,
      z2BucketOf_updateSeedAt_eq (by decide : (26 : Fin 32) ≠ 0) (by decide : (26 : Fin 32) ≠ 24)
        θ sd]
  have hC_inv : ∀ θ sd, Cond (updateSeedAt 26 θ sd) ↔ Cond θ := fun θ sd => by
    simp only [Cond, hB_inv θ sd, hZ2_26 θ sd, hx_26 θ sd,
      encodeKey_updateSeedAt_eq (j := 26) (by decide) θ sd]
  refine (expect_salt_factor_out hth 26 BOf Cond hB_inv hC_inv fun θ h => h.2).trans ?_
  refine expect_split_seedAt 24 _ fun θ₀ => ?_
  by_cases hfac : #{u ∈ Z2Of θ₀ | (encodeKey c U n_max θ₀ u).fac =
      (encodeKey c U n_max θ₀ (xOf θ₀)).fac} ≤ 4 * (slabScale n_max) ^ 10
  · exact z2_fiber_seed24_le hth Z2Of hZ2 hZ2_24 xOf hx_24 θ₀ hfac
  · have hnf : ∀ s24 : SingleKickSeed c U n_max, ¬ Cond (updateSeedAt 24 θ₀ s24) := by
      intro s24 ⟨hc_le, _⟩
      apply hfac
      rw [hZ2_24 θ₀ s24, hx_24 θ₀ s24] at hc_le
      refine (le_of_eq (congrArg Finset.card (Finset.filter_congr fun u _ => ?_))).trans hc_le
      simp only [encodeKey_updateSeedAt_eq (j := 24) (by decide) θ₀ s24]
    exact (expect_ite_eq_zero_of_false _ hnf).le.trans (by norm_num)

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
