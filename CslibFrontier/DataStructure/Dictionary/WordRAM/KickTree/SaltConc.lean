/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.Z2Conc
public import CslibFrontier.Probability.KWiseIndependent.SaltSearch
import CslibFrontier.DataStructure.Dictionary.SuccinctWhpProb
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.NNRat.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pure Salted Intra-Bucket Search Concentration for `k`-Kick Trees

Intermediate building block toward the STOC 2022 `k`-kick tree dynamic dictionary tracked in
#5186 (pure mathematics only, without `Memory.Prog` compilation). Building atop
`CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.Z2Conc` and
`CslibFrontier.Probability.KWiseIndependent.SaltSearch`, this module establishes:

1. **Salt search budget & mini-table sizing**: `sMaxKick`, `sMaxKick_lt_two_pow_bCharWhp`,
   `bktTableExp_cap_cond`, and `two_mul_sMaxKick_le_kIndepKick`.
2. **Salted intra-bucket search primitives**: `kickFullSaltHash`, `kickSaltHash`,
   `kickSaltCollisionFree`, `kickMinValidSalt`, `supMinValidSalt`, and
   `nonOverflowSPrefBuckets`.
3. **Failure & bit-length concentration (`Seeds 25, 26`)**:
   `toOuterMeasure_saltSearchFail_of_inv_le`, `toOuterMeasure_saltSearchFail_le`,
   `toOuterMeasure_saltBitLenSum_of_inv_le`, `toOuterMeasure_saltBitLenSum_gt_le`, and
   `toOuterMeasure_supSaltLogSum_le` (no `n_max ≤ U` universe assumption).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.Probability
open Finset
open scoped BigOperators ENNReal

/-! ## Section 1: Salt cap and mini-table sizing bounds -/

/-- Salted intra-bucket search cap `4 * (SuccinctWhp.cEff c + 8) * Nat.log 2 n_max`. -/
@[expose] def sMaxKick (c n_max : ℕ) : ℕ :=
  4 * (SuccinctWhp.cEff c + 8) * Nat.log 2 n_max

private theorem cEff_add_le_slabScale {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    4 * (SuccinctWhp.cEff c + 8) ≤ slabScale n_max := by
  have hbm : qTabKick c ≤ bMinKick c := by
    rw [bMinKick_eq]
    have h16 : 16 ≤ (cTabKick c + 4) ^ 2 :=
      (by decide : 16 ≤ 4 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
    nlinarith
  calc 4 * (SuccinctWhp.cEff c + 8) ≤ qTabKick c := by
        unfold qTabKick SuccinctWhp.qTabWhp SuccinctWhp.cEff
        omega
    _ ≤ bMinKick c := hbm
    _ ≤ Nat.log 2 n_max := Nat.le_log_of_pow_le Nat.one_lt_two hth
    _ ≤ slabScale n_max := SuccinctWhp.log_le_scaleWhp n_max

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

private theorem four_mul_le_two_pow_pred : ∀ n : ℕ, 7 ≤ n → 4 * n ≤ 2 ^ (n - 1)
  | 7, _ => by decide
  | n + 1, hn => by
    rcases eq_or_ne n 6 with rfl | _
    · decide
    · have ih := four_mul_le_two_pow_pred n (by omega)
      have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      rw [Nat.add_sub_cancel, hpow]
      omega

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

/-- For any bucket size `m ≤ z2CapKick c n_max`, `bktTableExp m` fits in `bCharWhp n_max` bits
and provides at least `4 * m ^ 2` mini-table cells. -/
theorem bktTableExp_cap_cond {c n_max m : ℕ} (hth : kickThreshold c ≤ n_max)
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

/-- Above `kickThreshold c`, `2 * sMaxKick c n_max ≤ kIndepKick n_max`. -/
theorem two_mul_sMaxKick_le_kIndepKick {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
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
  have hm_24 : 24 ≤ Nat.log 2 n_max := by
    have := log_ge_of_kickThreshold hth
    omega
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

/-! ## Section 2: Salted intra-bucket search primitives -/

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

/-! ## Section 3: Salt-search failure bounds (`Seeds 25, 26`) -/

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

private def toW0Salt {U : ℕ} (u : Fin U) : Fin (2 ^ SuccinctWhp.w0Whp U) :=
  ⟨u.val, (u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)).trans_le
    (Nat.pow_le_pow_right two_pos (le_max_right 1 _))⟩

private theorem evalSalted_salt_kWise_emb {c U n_max kDeg : ℕ}
    (hth : kickThreshold c ≤ n_max) (hk : kDeg ≤ kIndepKick n_max) (W_set : Finset (Fin U))
    {α : Fin (2 ^ (SuccinctWhp.w0Whp U - 1))}
    {t1 : DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max)}
    (hp : BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (kIndepKick n_max) (W_set.image toW0Salt) α t1) :
    IsKWiseIndependentHash kDeg
      (fun (t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max)) (p : Fin (sMaxKick c n_max) × W_set) =>
        BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (α, (t1, t2))
          (⟨p.1.val % 2 ^ SuccinctWhp.bCharWhp n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
            toW0Salt p.2.val)) := by
  have hsMax_lt := sMaxKick_lt_two_pow_bCharWhp hth
  let emb : Fin (sMaxKick c n_max) × W_set ↪
      Fin (2 ^ SuccinctWhp.bCharWhp n_max) × (W_set.image toW0Salt) :=
    ⟨fun p => (⟨p.1.val, p.1.isLt.trans hsMax_lt⟩,
        ⟨toW0Salt p.2.val, Finset.mem_image_of_mem _ p.2.property⟩),
      fun _ _ h => Prod.ext (Fin.ext (congrArg (fun q => q.1.val) h))
        (Subtype.ext (Fin.ext (congrArg (fun q => q.2.val.val) h)))⟩
  have hh_sub := (evalSalted_goodTop_kWise hth hk (W_set.image toW0Salt) hp).comp
    (e := emb) emb.injective
  have heq : (fun t2 (p : Fin (sMaxKick c n_max) × W_set) =>
      BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
        (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
        (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (α, (t1, t2))
        ((emb p).1, (emb p).2.val)) =
      (fun t2 (p : Fin (sMaxKick c n_max) × W_set) =>
      BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
        (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
        (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (α, (t1, t2))
        (⟨p.1.val % 2 ^ SuccinctWhp.bCharWhp n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
          toW0Salt p.2.val)) := by
    funext t2 ⟨s, u⟩
    have h1 : (emb (s, u)).1 =
        ⟨s.val % 2 ^ SuccinctWhp.bCharWhp n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (s.isLt.trans hsMax_lt)).symm
    have h2 : (emb (s, u)).2.val = toW0Salt u.val := rfl
    rw [h1, h2]
  exact heq ▸ hh_sub

private theorem toOuterMeasure_seed_salt_of_bot_dens_le {c U n_max kDeg : ℕ}
    (hth : kickThreshold c ≤ n_max) (hk : kDeg ≤ kIndepKick n_max) (j : Fin 32)
    (W_set : Finset (Fin U)) (hW : #W_set ≤ 8 * n_max)
    (BadJ : (ℕ × W_set → Fin (2 ^ SuccinctWhp.bCharWhp n_max)) → Prop)
    (hbot : ∀ {BotJ : Type} [Fintype BotJ]
      (H : BotJ → ℕ × W_set → Fin (2 ^ SuccinctWhp.bCharWhp n_max)),
      IsKWiseIndependentHash kDeg
        (fun t2 (p : Fin (sMaxKick c n_max) × W_set) => H t2 (p.1.val, p.2)) →
      ∀ [DecidablePred (fun t2 : BotJ => BadJ (H t2))],
        (dens ({t2 : BotJ | BadJ (H t2)} : Finset BotJ) : ℝ) ≤
          1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4))) :
    (PMF.uniformOfFintype (SingleKickSeed c U n_max)).toOuterMeasure
      {sj | BadJ fun p =>
        ⟨evalSingleSeed c U n_max j (fun _ => sj) p.1 p.2.val.val (SuccinctWhp.bCharWhp n_max),
          Nat.and_two_pow_sub_one_lt _ _⟩} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  let W : Finset (Fin (2 ^ SuccinctWhp.w0Whp U)) := W_set.image toW0Salt
  have hW_card : #W ≤ 8 * n_max := Finset.card_image_le.trans hW
  have hset_eq : {sj : SingleKickSeed c U n_max | BadJ fun p =>
      ⟨evalSingleSeed c U n_max j (fun _ => sj) p.1 p.2.val.val (SuccinctWhp.bCharWhp n_max),
        Nat.and_two_pow_sub_one_lt _ _⟩} =
      {sj : SingleKickSeed c U n_max | BadJ fun p =>
        BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) sj
          (⟨p.1 % 2 ^ SuccinctWhp.bCharWhp n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
            toW0Salt p.2.val)} := by
    ext sj
    simp only [Set.mem_ofPred_eq]
    refine iff_of_eq (congrArg BadJ (funext fun ⟨s, u⟩ => Fin.ext ?_))
    unfold evalSingleSeed
    dsimp only
    have hu_eq : (⟨u.val.val % 2 ^ SuccinctWhp.w0Whp U,
        Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ SuccinctWhp.w0Whp U)) = toW0Salt u.val :=
      Fin.ext (Nat.mod_eq_of_lt (toW0Salt u.val).isLt)
    rw [hu_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (Fin.isLt _)]
  rw [hset_eq]
  refine toOuterMeasure_seed_bad_of_goodTop_le W _
    (toOuterMeasure_not_goodTop_single_le hth W hW_card) fun α t1 hp _ => ?_
  let H (t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max)) (p : ℕ × W_set) : Fin (2 ^ SuccinctWhp.bCharWhp n_max) :=
    BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (α, (t1, t2))
      (⟨p.1 % 2 ^ SuccinctWhp.bCharWhp n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
        toW0Salt p.2.val)
  convert hbot H (evalSalted_salt_kWise_emb hth hk W_set hp)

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

private theorem saltSearchFail_pow4_le {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    ((1 : ℝ) / 4) ^ sMaxKick c n_max ≤
      1 / (2 * (n_max : ℝ) * (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4))) := by
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  rw [one_div, one_div, inv_pow, inv_le_inv₀ (by positivity) (by positivity)]
  exact_mod_cast (show 2 * n_max * (256 * n_max ^ (SuccinctWhp.cEff c + 4)) ≤
    4 ^ sMaxKick c n_max by calc _ = 512 * n_max ^ (SuccinctWhp.cEff c + 5) := by ring
      _ ≤ 4 ^ sMaxKick c n_max := (sMaxKick_bounds hth).2.2)

private theorem saltSearchFail_subset_Hb {BotJ : Type*} [Fintype BotJ] {c U n_max : ℕ}
    (W_set : Finset (Fin U)) (H : BotJ → ℕ × W_set → Fin (2 ^ SuccinctWhp.bCharWhp n_max))
    (B : Finset (Fin U)) (hB_sub : B ⊆ W_set) :
    let Hb (t : BotJ) (p : ℕ × B) : Fin (2 ^ bktTableExp (#B)) :=
      maskLowBits (bktTableExp (#B)) (H t (p.1, ⟨p.2.val, hB_sub p.2.property⟩))
    ({t : BotJ | minValidSalt (maskSaltHash (bktTableExp (#B)) (fun p =>
      if hu : p.2 ∈ W_set then H t (p.1, ⟨p.2, hu⟩) else ⟨0, Nat.two_pow_pos _⟩))
      B (sMaxKick c n_max) = sMaxKick c n_max} : Finset BotJ) ⊆
      ({t : BotJ | minValidSalt (Hb t) (Finset.univ : Finset B) (sMaxKick c n_max) =
        sMaxKick c n_max} : Finset BotJ) := by
  classical
  intro Hb t ht
  rw [Finset.mem_filter] at ht ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  have hcongr : minValidSalt (maskSaltHash (bktTableExp (#B)) (fun p =>
      if hu : p.2 ∈ W_set then H t (p.1, ⟨p.2, hu⟩) else ⟨0, Nat.two_pow_pos _⟩))
      B (sMaxKick c n_max) =
      minValidSalt (Hb t) (Finset.univ : Finset B) (sMaxKick c n_max) :=
    minValidSalt_eq_of_scf_iff fun s _ =>
      ⟨fun hcf u _ v _ huv => by
        simpa only [Hb, maskSaltHash, hB_sub u.property, hB_sub v.property, ↓reduceDIte] using
          hcf u.val u.property v.val v.property (fun h => huv (Subtype.ext h)),
       fun hcf u hu v hv huv => by
        simpa only [Hb, maskSaltHash, hB_sub hu, hB_sub hv, ↓reduceDIte] using
          hcf ⟨u, hu⟩ (Finset.mem_univ _) ⟨v, hv⟩ (Finset.mem_univ _)
            (fun h => huv (congrArg Subtype.val h))⟩
  exact hcongr.symm.trans ht.2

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
  let emb : Fin (sMaxKick c n_max) × B ↪ Fin (sMaxKick c n_max) × W_set :=
    ⟨fun p => (p.1, ⟨p.2.val, hB_sub p.2.property⟩), fun _ _ h =>
      Prod.ext (Fin.ext (congrArg (fun q => q.1.val) h))
        (Subtype.ext (congrArg (fun q => q.2.val) h))⟩
  let Hb (t : BotJ) (p : ℕ × B) : Fin (2 ^ bktTableExp (#B)) :=
    maskLowBits (bktTableExp (#B)) (H t (p.1, ⟨p.2.val, hB_sub p.2.property⟩))
  have hcond := bktTableExp_cap_cond hth hB_cap
  have hh_mask : IsKWiseIndependentHash (2 * sMaxKick c n_max)
      (fun t (p : Fin (sMaxKick c n_max) × B) => Hb t (p.1.val, p.2)) :=
    (hh_ind.comp (e := emb) emb.injective).maskLowBits hcond.1
  have hY_le : 4 * (#(Finset.univ : Finset B)) ^ 2 ≤ Fintype.card (Fin (2 ^ bktTableExp (#B))) := by
    rw [Finset.card_univ, Fintype.card_coe, Fintype.card_fin]
    exact hcond.2
  have hden := dens_minValidSalt_eq_sMax_le hh_mask (Finset.univ : Finset B) hY_le
    (by
      rw [Fintype.card_fin]
      exact Nat.two_pow_pos _)
  have hbij := saltSearchFail_subset_Hb (c := c) (n_max := n_max) W_set H B hB_sub
  exact (((NNRat.cast_le (K := ℝ)).mpr (Finset.dens_le_dens hbij)).trans hden).trans
    (saltSearchFail_pow4_le hth)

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
    (hB_inv : ∀ θ s, BucketsOf (Function.update θ j s) = BucketsOf θ)
    (hB_card : ∀ θ, #(BucketsOf θ) ≤ 2 * n_max)
    (hB_cap : ∀ θ, ∀ B ∈ BucketsOf θ, #B ≤ z2CapKick c n_max)
    (hU_le : ∀ θ, #((BucketsOf θ).biUnion id) ≤ 8 * n_max) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | ∃ B ∈ BucketsOf θ, kickMinValidSalt c U n_max j θ B = sMaxKick c n_max} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  refine Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_pi_le_of_update j _ fun θ₀ => ?_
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
      (hU_le θ₀) BadJ fun H hh_ind _ => by
        convert saltSearchFail_bot_dens_le hth W_set (BucketsOf θ₀) hB_sub (hB_cap θ₀) (hB_card θ₀)
          H hh_ind)
  simp only [Set.mem_ofPred_eq] at hsj
  rw [hB_inv θ₀ sj] at hsj
  obtain ⟨B, hB, heq⟩ := hsj
  refine ⟨B, hB, ?_⟩
  have hcongr : kickMinValidSalt c U n_max j (Function.update θ₀ j sj) B =
      minValidSalt (maskSaltHash (bktTableExp (#B)) (fun p =>
        if hu : p.2 ∈ W_set then
          (⟨evalSingleSeed c U n_max j (fun _ => sj) p.1 p.2.val (SuccinctWhp.bCharWhp n_max),
            Nat.and_two_pow_sub_one_lt _ _⟩ : Fin (2 ^ SuccinctWhp.bCharWhp n_max))
        else ⟨0, Nat.two_pow_pos _⟩)) B (sMaxKick c n_max) := by
    refine minValidSalt_congr fun s _ u hu => Fin.ext ?_
    have huW : u ∈ W_set := hB_sub B hB hu
    simp only [kickSaltHash, maskSaltHash, kickFullSaltHash, evalSingleSeed,
      Function.update_self, huW, ↓reduceDIte]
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

/-! ## Section 4: `2m`-th moment salted bit-length sums & subset-supremum bound -/

private theorem inv_256_pow_five_le_four {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    (1 : ℝ) / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 5)) ≤
      1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
  have hn1 : (1 : ℝ) ≤ n_max := by
    exact_mod_cast (Nat.two_pow_pos _ : 0 < 2 ^ bMinKick c).trans_le hth
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 (by omega)) (by norm_num))

private theorem six_mul_mConc_mul_ell_le_nMax {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    6 * mConc c n_max * (4 * Dynamic.logLogFactor n_max) ≤ 4 * n_max := by
  have hell := sixtyFive_le_logLogFactor hth
  have hmc_sq : mConc c n_max ≤ (slabScale n_max) ^ 2 :=
    mConc_scaled_le_slabScale_sq hth (k := 1) (by decide) |>.trans' (by omega)
  have hD_le : 4 * Dynamic.logLogFactor n_max ≤ slabScale n_max :=
    (four_mul_le_two_pow_pred (Dynamic.logLogFactor n_max) (by omega)).trans
      (Nat.pow_le_pow_right two_pos (by omega))
  have hn_L12 : (slabScale n_max) ^ 12 ≤ n_max := by
    have hF : 1 ≤ SuccinctWhp.numBucketsWhp n_max := Nat.two_pow_pos _
    calc (slabScale n_max) ^ 12 = 1 * (slabScale n_max) ^ 12 := (Nat.one_mul _).symm
      _ ≤ SuccinctWhp.numBucketsWhp n_max * (slabScale n_max) ^ 12 := Nat.mul_le_mul_right _ hF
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
  calc 6 * mConc c n_max * (4 * Dynamic.logLogFactor n_max)
      ≤ 6 * (slabScale n_max) ^ 2 * slabScale n_max := by gcongr
    _ = 6 * (slabScale n_max) ^ 3 := by ring
    _ ≤ 4 * (slabScale n_max) ^ 12 := hpow_le
    _ ≤ 4 * n_max := Nat.mul_le_mul_left 4 hn_L12

private theorem saltConc_moment_budget {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    let D := 4 * Dynamic.logLogFactor n_max
    let μ : ℝ := 4 * (n_max : ℝ) / (D : ℝ)
    0 < D ∧ 2 * (mConc c n_max : ℝ) ≤ 3 * μ ∧ 0 < μ ∧
      (μ + μ) * (D : ℝ) = 8 * (n_max : ℝ) ∧
      2 * (3 * (mConc c n_max : ℝ) * μ / μ ^ 2) ^ mConc c n_max ≤
        1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
  intro D μ
  have hell := sixtyFive_le_logLogFactor hth
  have hD_pos : 0 < D := by
    dsimp only [D]
    omega
  have hD_r : (0 : ℝ) < D := Nat.cast_pos.mpr hD_pos
  have hμ_pos : 0 < μ := by
    have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
    positivity
  have h6m_le : 6 * (mConc c n_max : ℝ) ≤ μ := by
    dsimp only [μ]
    rw [le_div_iff₀ hD_r]
    exact_mod_cast six_mul_mConc_mul_ell_le_nMax hth
  refine ⟨hD_pos, by linarith, hμ_pos, by
    dsimp only [μ]
    field_simp [hD_r.ne']
    ring, ?_⟩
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
    (hB_inv : ∀ θ s, BucketsOf (Function.update θ j s) = BucketsOf θ)
    (hB_disj : ∀ θ, (BucketsOf θ : Set (Finset (Fin U))).PairwiseDisjoint id)
    (hB_card : ∀ θ, #(BucketsOf θ) ≤ 2 * n_max)
    (hB_cap : ∀ θ, ∀ B ∈ BucketsOf θ, #B ≤ z2CapKick c n_max)
    (hU_le : ∀ θ, #((BucketsOf θ).biUnion id) ≤ 8 * n_max) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | 8 * n_max < ∑ B ∈ BucketsOf θ, Nat.log 2 (kickMinValidSalt c U n_max j θ B + 1)} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  refine Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_pi_le_of_update j _ fun θ₀ => ?_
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
      W_set (hU_le θ₀) BadJ fun H hh_ind _ => by
        convert saltBitLenSum_bot_dens_le hth W_set (BucketsOf θ₀) hB_sub (hB_cap θ₀) (hB_disj θ₀)
          (hB_card θ₀) H hh_ind)
  simp only [Set.mem_ofPred_eq] at hsj
  rw [hB_inv θ₀ sj] at hsj
  refine hsj.trans_le (Nat.le_of_eq (Finset.sum_congr rfl fun B hB => ?_))
  congr 2
  refine minValidSalt_congr fun s _ u hu => Fin.ext ?_
  have huW : u ∈ W_set := hB_sub B hB hu
  simp only [kickSaltHash, maskSaltHash, kickFullSaltHash, evalSingleSeed,
    Function.update_self, huW, ↓reduceDIte]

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

private theorem maskLowBits_eq_iff_of_eq {b e₁ e₂ : ℕ} (he : e₁ = e₂) (x y : Fin (2 ^ b)) :
    maskLowBits e₁ x = maskLowBits e₁ y ↔ maskLowBits e₂ x = maskLowBits e₂ y := by
  subst he
  rfl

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
      refine hcf u hu v hv (fun h => hxy (congrArg i h)) ?_
      simp only [maskSaltHash, hi_eq s u (hQ' hu), hi_eq s v (hQ' hv)] at heq ⊢
      exact (maskLowBits_eq_iff_of_eq (congrArg fExp hcard) _ _).mp heq
    · simp only [maskSaltHash, hi_eq s u (hQ' hu), hi_eq s v (hQ' hv)] at heq ⊢
      exact (maskLowBits_eq_iff_of_eq (congrArg fExp hcard) _ _).mpr heq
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
  refine Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_pi_le_of_update 25 _ fun θ₀ => ?_
  let Bk := nonOverflowSPrefBuckets c U n_max θ₀ Z_pot
  obtain ⟨hdisj, hmem, _, hSum⟩ := nonOverflowSPrefBuckets_props θ₀ Z_pot hZ
  have hBk_inv : ∀ s25 : SingleKickSeed c U n_max,
      nonOverflowSPrefBuckets c U n_max (Function.update θ₀ 25 s25) Z_pot = Bk := fun s25 => by
    ext B
    simp only [Bk, nonOverflowSPrefBuckets, Finset.mem_filter, Finset.mem_image]
    refine and_congr_left fun _ => exists_congr fun (f, cl, sp) => and_congr_right fun _ => ?_
    have hflt : {u ∈ Z_pot | (encodeKey c U n_max (Function.update θ₀ 25 s25) u).fac = f.val ∧
          (encodeKey c U n_max (Function.update θ₀ 25 s25) u).cLocal = cl.val ∧
          (encodeKey c U n_max (Function.update θ₀ 25 s25) u).sPref = sp.val} =
        {u ∈ Z_pot | (encodeKey c U n_max θ₀ u).fac = f.val ∧
          (encodeKey c U n_max θ₀ u).cLocal = cl.val ∧
          (encodeKey c U n_max θ₀ u).sPref = sp.val} :=
      Finset.filter_congr fun u _ => by
        rw [encodeKey_update_eq (j := 25) (by decide) θ₀ s25 u]
    exact Iff.of_eq (congrArg (· = B) hflt)
  let Bad25 (g : ℕ × Z_pot → Fin (2 ^ SuccinctWhp.bCharWhp n_max)) : Prop :=
    8 * n_max < ∑ B ∈ Bk, Nat.log 2 (supMinValidSaltMasked bktTableExp (fun p =>
      if hu : p.2 ∈ Z_pot then g (p.1, ⟨p.2, hu⟩) else ⟨0, Nat.two_pow_pos _⟩)
      B (sMaxKick c n_max) + 1)
  refine (MeasureTheory.measure_mono fun s25 hs25 => ?_).trans
    (toOuterMeasure_seed_salt_of_bot_dens_le hth (mConc_mul_sMax_z2Cap_le_kIndepKick hth) 25
      Z_pot (hZ.trans (by omega)) Bad25 fun H hh_ind _ => by
        convert supSaltLogSum_bot_dens_le hth Z_pot Bk (fun B hB => (hmem B hB).1)
          (fun B hB => (hmem B hB).2.2.trans (bktCapKick_le_z2CapKick hth)) hdisj hSum H hh_ind)
  simp only [Set.mem_ofPred_eq] at hs25
  rw [hBk_inv s25] at hs25
  refine hs25.trans_le (Nat.le_of_eq (Finset.sum_congr rfl fun B hB => ?_))
  congr 2
  refine supMinValidSaltMasked_congr bktTableExp fun s _ u hu => Fin.ext ?_
  have huZ := (hmem B hB).1 hu
  simp only [kickFullSaltHash, evalSingleSeed, Function.update_self, huZ, ↓reduceDIte]

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
