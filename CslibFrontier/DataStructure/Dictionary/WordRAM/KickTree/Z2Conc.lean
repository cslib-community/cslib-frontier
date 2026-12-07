/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.ConcHelpers
import CslibFrontier.DataStructure.Dictionary.SuccinctWhpProb
import CslibFrontier.Foundations.Data.Nat.Factorial
import CslibFrontier.Probability.KWiseIndependent.Concentration
import CslibFrontier.Probability.KWiseIndependent.FallingMoment
import CslibFrontier.Probability.KWiseIndependent.Restriction
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.NNRat.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pure Zone-2 Directory Concentration and Seed-Coordinate Isolation for `k`-Kick Trees

Intermediate building block toward the STOC 2022 `k`-kick tree dynamic dictionary tracked in
#5186 (pure mathematics only, without `Memory.Prog` compilation). Building atop
`CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.ConcHelpers` on
`KickSeedPrefix c U n_max 32`, this module establishes:

1. **Zone-2 geometry & seed-coordinate isolation**: `z2CapKick`, `z2BucketBits`, `numZ2Buckets`,
   `z2SubBits`, `z2TableCells`, `z2HashOf`, `updateSeedAt` (`+ _self/_ne/_idem`,
   `encodeKey_updateSeedAt_eq`, `z2BucketOf_updateSeedAt_eq`), and `GoodSeedAt` (`Seed` `GoodTop`
   tail bound `toOuterMeasure_not_goodSeedAt_le`).
2. **Zone-2 bucket load, cell-sum, and Zone-1 `z2CapKick` bounds**:
   `toOuterMeasure_z2BucketOverflow_le`, `toOuterMeasure_z2BucketOverflow_seed24_le`,
   `toOuterMeasure_z2BucketOverflow_of_inv24_le`, `toOuterMeasure_z2CubeSum_gt_le`,
   `cubbyLoad_le_three_of_conc`, `toOuterMeasure_cubbyLoad_gt_six_le`, and
   `toOuterMeasure_sPrefMaxLoad_gt_le`.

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
open scoped BigOperators ENNReal

/-! ## Section 1: Zone-2 parameters and arithmetic bounds -/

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

private theorem z2BucketOf_eq_pair_iff {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (θ : KickSeedPrefix c U n_max 32) (u : Fin U)
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (sb : Fin (2 ^ z2SubBits n_max)) :
    z2BucketOf c U n_max θ u = z2Pair_equiv_bucket hth (f, sb) ↔
      (encodeKey c U n_max θ u).fac = f.val ∧
      (z2HashOf c U n_max θ u &&& (2 ^ z2SubBits n_max - 1)) = sb.val := by
  have hfac_u := (valid_encodeKey hth θ u).1
  have hsub_u := Nat.and_two_pow_sub_one_lt (z2HashOf c U n_max θ u) (z2SubBits n_max)
  have hpack_u := z2Pair_pack_lt hth hfac_u hsub_u
  simp only [Fin.ext_iff, z2BucketOf, z2Pair_equiv_bucket, Equiv.coe_fn_mk,
    Nat.mod_eq_of_lt hpack_u]
  exact ⟨fun h => z2Pair_pack_inj hfac_u f.isLt h, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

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
        (z2HashOf c U n_max θ u &&& (2 ^ z2SubBits n_max - 1)) = sb.val} :=
    congrArg Finset.card (Finset.filter_congr fun u _ => z2BucketOf_eq_pair_iff hth θ u f sb)
  rw [hload]

private theorem logLogFactor_le_log_log_add_two {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    Dynamic.logLogFactor n_max ≤ Nat.log 2 (Nat.log 2 n_max) + 2 := by
  have hm := log_ge_big_of_kickThreshold hth
  have hn0 : n_max ≠ 0 := ((Nat.two_pow_pos _).trans_le hth).ne'
  let lg := Nat.log 2 n_max
  let k_lg := Nat.log 2 lg
  have hk65 : 65 ≤ k_lg :=
    Nat.le_log_of_pow_le Nat.one_lt_two ((by norm_num : 2 ^ 65 ≤ 64000000000000000000).trans hm)
  have hn4 : 4 ≤ n_max := (by norm_num : 4 ≤ 2 ^ 65).trans
    ((Nat.pow_le_pow_right two_pos (by omega : 65 ≤ lg)).trans (Nat.pow_log_le_self 2 hn0))
  unfold Dynamic.logLogFactor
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

private theorem factorial_z2CapKick_three_ell {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    let lg := Nat.log 2 n_max
    let ell := Dynamic.logLogFactor n_max
    let h := Nat.log 2 lg / 2
    let q := h - 4
    ell ≤ Nat.log 2 lg + 2 ∧ 32 ≤ h ∧ 3 * ell ≤ 2 ^ h ∧ 2 ^ h ≤ lg / ell ∧
      18 * 2 ^ q ≤ z2CapKick c n_max := by
  have hm := log_ge_big_of_kickThreshold hth
  have hell := sixtyFive_le_logLogFactor hth
  let lg := Nat.log 2 n_max
  let ell := Dynamic.logLogFactor n_max
  let k_lg := Nat.log 2 lg
  have hk65 : 65 ≤ k_lg :=
    Nat.le_log_of_pow_le Nat.one_lt_two ((by norm_num : 2 ^ 65 ≤ 64000000000000000000).trans hm)
  have hell_le : ell ≤ k_lg + 2 := logLogFactor_le_log_log_add_two hth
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

private theorem two_pow_z2SubBits_eq (n_max : ℕ) :
    2 ^ z2SubBits n_max = 4 * (slabScale n_max) ^ 10 := by
  unfold z2SubBits slabScale
  rw [Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm 10]
  ring

private theorem numFac_mul_z2Sub_eq {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    SuccinctWhp.numBucketsWhp n_max * 2 ^ z2SubBits n_max = numZ2Buckets n_max := by
  unfold SuccinctWhp.numBucketsWhp numZ2Buckets
  rw [← Nat.pow_add, facBits_add_z2SubBits_eq hth]

private theorem z2Overflow_per_dens_le {Bot₂₄ : Type*} [Fintype Bot₂₄] {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (Z2_set : Finset (Fin U))
    (facFn : Fin U → Fin (SuccinctWhp.numBucketsWhp n_max))
    (hfac_le : ∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
      #{u ∈ Z2_set | facFn u = f} ≤ 4 * (slabScale n_max) ^ 10)
    (H : Bot₂₄ → Z2_set → Fin (2 ^ z2SubBits n_max))
    (hh_ind : IsKWiseIndependentHash (z2CapKick c n_max) H)
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (sb : Fin (2 ^ z2SubBits n_max)) :
    (dens ({t : Bot₂₄ | z2CapKick c n_max <
        #{u ∈ Z2_set.attach | facFn u.val = f ∧ H t u = sb}} : Finset Bot₂₄) : ℝ) ≤
      1 / (2 * (n_max : ℝ) * (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4))) := by
  classical
  have : Nonempty Bot₂₄ := hh_ind.nonempty
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  let SB := 2 ^ z2SubBits n_max
  let r := z2CapKick c n_max
  have hSB_pos : 0 < SB := Nat.two_pow_pos _
  let R := Z2_set.attach.filter fun u => facFn u.val = f
  have hmean : ∑ _u ∈ R, (𝔼 y : Fin SB, if y = sb then (1 : ℝ) else 0) ≤ 1 := by
    have hp : ∀ _u ∈ R, (𝔼 y : Fin SB, if y = sb then (1 : ℝ) else 0) = (1 : ℝ) / SB :=
      fun _ _ => expect_boole_eq_fin hSB_pos sb
    have hcardR : #R ≤ 4 * (slabScale n_max) ^ 10 :=
      (Finset.card_le_card_of_injOn Subtype.val
        (fun u hu => Finset.mem_filter.mpr ⟨u.property, (Finset.mem_filter.mp hu).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)).trans (hfac_le f)
    rw [Finset.sum_congr rfl hp, Finset.sum_const, nsmul_eq_mul, mul_one_div,
      div_le_one (Nat.cast_pos.mpr hSB_pos)]
    dsimp only [SB]
    rw [two_pow_z2SubBits_eq n_max]
    exact_mod_cast hcardR
  have hhit := dens_card_hit_ge_le hh_ind R (fun _ y => y = sb) hmean
  have hsub : ({t : Bot₂₄ | r < #{u ∈ Z2_set.attach | facFn u.val = f ∧ H t u = sb}} :
      Finset Bot₂₄) ⊆ ({t : Bot₂₄ | r ≤ #{u ∈ R | H t u = sb}} : Finset Bot₂₄) := by
    intro t ht
    rw [Finset.mem_filter] at ht ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have heq : {u ∈ R | H t u = sb} =
        {u ∈ Z2_set.attach | facFn u.val = f ∧ H t u = sb} := by
      ext u
      simp [R, Finset.mem_filter]
    rw [heq]
    omega
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hdens : (dens ({t : Bot₂₄ | r < #{u ∈ Z2_set.attach |
      facFn u.val = f ∧ H t u = sb}} : Finset Bot₂₄) : ℝ) ≤ 1 / (r.factorial : ℝ) :=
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
  have hFSB_le : F * SB ≤ 2 * n_max :=
    (numFac_mul_z2Sub_eq hth).symm ▸ numZ2Buckets_le_two_mul hth
  have hbi_sub : ({t : Bot₂₄ | ¬ ∀ (f : Fin F) (sb : Fin SB),
      #{u ∈ Z2_set.attach | facFn u.val = f ∧ H t u = sb} ≤ z2CapKick c n_max} : Finset Bot₂₄) ⊆
      (Finset.univ : Finset (Fin F × Fin SB)).biUnion fun ⟨f, sb⟩ =>
        {t : Bot₂₄ | z2CapKick c n_max <
          #{u ∈ Z2_set.attach | facFn u.val = f ∧ H t u = sb}} := by
    intro t ht
    rw [Finset.mem_filter] at ht
    push Not at ht
    obtain ⟨f, sb, hgt⟩ := ht.2
    exact Finset.mem_biUnion.mpr ⟨(f, sb), Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩
  calc (dens _ : ℝ)
      ≤ (((Finset.univ : Finset (Fin F × Fin SB)).biUnion _).dens : ℝ) :=
        (NNRat.cast_le (K := ℝ)).mpr (Finset.dens_le_dens hbi_sub)
    _ ≤ ∑ ⟨f, sb⟩ : Fin F × Fin SB, (dens ({t : Bot₂₄ | z2CapKick c n_max <
        #{u ∈ Z2_set.attach | facFn u.val = f ∧ H t u = sb}} : Finset Bot₂₄) : ℝ) :=
        ((NNRat.cast_le (K := ℝ)).mpr Finset.dens_biUnion_le).trans_eq (NNRat.cast_sum _ _)
    _ ≤ ∑ _fc : Fin F × Fin SB,
          (1 / (2 * (n_max : ℝ) * (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)))) :=
        Finset.sum_le_sum fun ⟨f, sb⟩ _ =>
          z2Overflow_per_dens_le hth Z2_set facFn hfac_le H hh_ind f sb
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

private def maskSaltedSeed24 {c U n_max : ℕ} (s24 : SingleKickSeed c U n_max)
    (hs3 : 3 < 2 ^ SuccinctWhp.bCharWhp n_max) (x : Fin (2 ^ SuccinctWhp.w0Whp U)) :
    Fin (2 ^ z2SubBits n_max) :=
  maskLowBits (z2SubBits n_max)
    (BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) s24 (⟨3, hs3⟩, x))

private theorem z2Hash_mask_eq_maskSaltedSeed24 {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (θ₀ : KickSeedPrefix c U n_max 32) (s24 : SingleKickSeed c U n_max) (u : Fin U) :
    (⟨z2HashOf c U n_max (updateSeedAt 24 θ₀ s24) u &&& (2 ^ z2SubBits n_max - 1),
        Nat.and_two_pow_sub_one_lt _ _⟩ : Fin (2 ^ z2SubBits n_max)) =
      maskSaltedSeed24 s24 (z2_seed_bits_cond hth).1 (toW0 u) := by
  have ⟨hs3, hsub_le_b⟩ := z2_seed_bits_cond hth
  have hu_lt : u.val < 2 ^ SuccinctWhp.w0Whp U := (toW0 u).isLt
  apply Fin.ext
  unfold z2HashOf evalSingleSeed maskSaltedSeed24 maskLowBits
  simp only [updateSeedAt_self, Nat.mod_eq_of_lt hs3, toW0, Nat.mod_eq_of_lt hu_lt,
    Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hsub_le_b)]

private theorem toOuterMeasure_seed24_of_bot_dens_le {c U n_max kDeg : ℕ}
    (hth : kickThreshold c ≤ n_max) (hk : kDeg ≤ kIndepKick n_max)
    (Z2_set : Finset (Fin U)) (hZ2 : #Z2_set ≤ 2 * n_max)
    (Bad24 : ({x : Fin (2 ^ SuccinctWhp.w0Whp U) // x ∈ Z2_set.image toW0} →
      Fin (2 ^ z2SubBits n_max)) → Prop)
    (hbot : ∀ {Bot₂₄ : Type} [Fintype Bot₂₄]
      (H : Bot₂₄ → {x : Fin (2 ^ SuccinctWhp.w0Whp U) // x ∈ Z2_set.image toW0} →
        Fin (2 ^ z2SubBits n_max)),
      IsKWiseIndependentHash kDeg H →
      ∀ [DecidablePred (fun t2 : Bot₂₄ => Bad24 (H t2))],
        (dens ({t2 : Bot₂₄ | Bad24 (H t2)} : Finset Bot₂₄) : ℝ) ≤
          1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4))) :
    (PMF.uniformOfFintype (SingleKickSeed c U n_max)).toOuterMeasure
      {s24 | Bad24 fun z => maskSaltedSeed24 s24 (z2_seed_bits_cond hth).1 z.val} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  obtain ⟨hs3, hsub_le_b⟩ := z2_seed_bits_cond hth
  let W₂₄ : Finset (Fin (2 ^ SuccinctWhp.w0Whp U)) := Z2_set.image toW0
  have hW_card : #W₂₄ ≤ 8 * n_max := Finset.card_image_le.trans (hZ2.trans (by omega))
  refine toOuterMeasure_seed_bad_of_goodTop_le W₂₄ _
    (toOuterMeasure_not_goodTop_single_le hth W₂₄ hW_card) fun α t1 hp _ => ?_
  have hsalted := evalSalted_goodTop_kWise hth hk W₂₄ hp
  have hh_raw := hsalted.comp (e := fun z : W₂₄ => (⟨3, hs3⟩, z))
    (fun _ _ h => (Prod.mk.inj h).2)
  exact hbot (fun t2 z => maskSaltedSeed24 (α, (t1, t2)) hs3 z.val)
    (hh_raw.maskLowBits hsub_le_b)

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
  let facFn (u : Fin U) : Fin (SuccinctWhp.numBucketsWhp n_max) :=
    ⟨(encodeKey c U n_max θ₀ u).fac, (valid_encodeKey hth θ₀ u).1⟩
  have hfac' : ∀ f, #{u ∈ Z2_set | facFn u = f} ≤ 4 * (slabScale n_max) ^ 10 := fun f =>
    (le_of_eq (congrArg Finset.card (Finset.filter_congr fun u _ => by
      simp [facFn, Fin.ext_iff]))).trans (hfac f)
  have hk_le : z2CapKick c n_max ≤ kIndepKick n_max :=
    (z2CapKick_le_slabScale_sq hth).trans
      (Nat.pow_le_pow_right (slabScale_pos n_max) (by decide))
  let Bad24 (h : {x // x ∈ Z2_set.image toW0} → Fin (2 ^ z2SubBits n_max)) : Prop :=
    ¬ ∀ f sb, #{u ∈ Z2_set.attach | facFn u.val = f ∧
      h ⟨toW0 u.val, Finset.mem_image_of_mem _ u.property⟩ = sb} ≤ z2CapKick c n_max
  refine (MeasureTheory.measure_mono fun s24 hs24 => ?_).trans
    (toOuterMeasure_seed24_of_bot_dens_le hth hk_le Z2_set hZ2 Bad24 fun H hh_ind _ => by
      convert z2Overflow_bot_dens_le hth Z2_set facFn hfac'
        (fun t u => H t ⟨toW0 u.val, Finset.mem_image_of_mem _ u.property⟩)
        (hh_ind.comp (e := fun u : Z2_set => ⟨toW0 u.val, Finset.mem_image_of_mem _ u.property⟩)
          (fun _ _ h => Subtype.ext (Fin.ext (congrArg (fun x => x.val.val) h)))) using 3
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad24])
  intro hall
  refine hs24 fun b => ?_
  obtain ⟨⟨f, sb⟩, rfl⟩ := (z2Pair_equiv_bucket hth).surjective b
  refine (le_of_eq ?_).trans (hall f sb)
  refine Finset.card_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).1⟩)
    (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩)
    (fun _ _ _ _ h => congrArg Subtype.val h) ?_
  · obtain ⟨hf_eq, hsb_eq⟩ :=
      (z2BucketOf_eq_pair_iff hth _ u f sb).mp (Finset.mem_filter.mp hu).2
    have hek := congrArg EncodedKey.fac (encodeKey_updateSeedAt_eq (j := 24) (by decide) θ₀ s24 u)
    exact ⟨Fin.ext (hek.symm.trans hf_eq),
      (z2Hash_mask_eq_maskSaltedSeed24 hth θ₀ s24 u).symm.trans (Fin.ext hsb_eq)⟩
  · rintro ⟨u, huZ⟩ hu
    obtain ⟨_, hf_eq, hsb_eq⟩ := Finset.mem_filter.mp hu
    have hek := congrArg EncodedKey.fac (encodeKey_updateSeedAt_eq (j := 24) (by decide) θ₀ s24 u)
    have hmask := congrArg Fin.val ((z2Hash_mask_eq_maskSaltedSeed24 hth θ₀ s24 u).trans hsb_eq)
    exact ⟨u, Finset.mem_filter.mpr ⟨huZ, (z2BucketOf_eq_pair_iff hth _ u f sb).mpr
      ⟨hek.trans (congrArg Fin.val hf_eq), hmask⟩⟩, rfl⟩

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

private theorem z2CubeSumTrunc_budget_nat {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    let SB : ℕ := 2 ^ z2SubBits n_max
    let rCap : ℕ := z2CapKick c n_max
    let D : ℕ := 32 * rCap ^ 2 * SB
    960 * (mConc c n_max : ℝ) * (D : ℝ) ≤ 9216 * (numZ2Buckets n_max : ℝ) := by
  intro SB rCap D
  let F : ℕ := SuccinctWhp.numBucketsWhp n_max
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
        rw [mul_assoc, ← Nat.cast_mul,
          show F * SB = numZ2Buckets n_max from numFac_mul_z2Sub_eq hth]

private theorem z2CubeSumTrunc_moment_budget {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    let SB : ℕ := 2 ^ z2SubBits n_max
    let rCap : ℕ := z2CapKick c n_max
    let D : ℕ := 32 * rCap ^ 2 * SB
    let μ : ℝ := ((160 : ℝ) * (numZ2Buckets n_max : ℝ)) / (D : ℝ)
    let a : ℝ := ((96 : ℝ) * (numZ2Buckets n_max : ℝ)) / (D : ℝ)
    0 < D ∧ 0 < a ∧ a ≤ μ ∧ 6 * (mConc c n_max : ℝ) * μ ≤ a ^ 2 := by
  intro SB rCap D μ a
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
  have hmul := mul_le_mul_of_nonneg_right (z2CubeSumTrunc_budget_nat hth)
    (by positivity : 0 ≤ (numZ2Buckets n_max : ℝ))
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
    (hFSB_eq : F * SB = numZ2Buckets n_max)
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
  have hmean := z2CubeScore_sum_expect_le (Nat.two_pow_pos _) (numFac_mul_z2Sub_eq hth)
    (rCap := rCap) (D := D) B_f
    (fun f => (hB_card f (Finset.mem_univ _)).trans_eq (two_pow_z2SubBits_eq n_max).symm) H hh_ind
  have hconc := dens_sum_restrict_gt_le_two_pow (one_le_mConc c n_max) hh_ind le_rfl
    Finset.univ B_f hB_card hB_disj score
    (fun f _ ρ => ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hD_pos)).mpr (by
      exact_mod_cast z2CubeRaw_le_cap (B_f f)
        ((hB_card f (Finset.mem_univ _)).trans_eq (two_pow_z2SubBits_eq n_max).symm) ρ)⟩)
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
          maskSaltedSeed24 s24 (z2_seed_bits_cond hth).1 (toW0 u.val) = sb}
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
        maskSaltedSeed24 s24 (z2_seed_bits_cond hth).1 (toW0 u.val) = sb} :=
    Finset.card_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).1⟩)
      (fun u hu => by
        obtain ⟨_, hf_u, hsb_u⟩ := Finset.mem_filter.mp hu
        have hek := congrArg EncodedKey.fac
          (encodeKey_updateSeedAt_eq (j := 24) (by decide) θ₀ s24 u)
        exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, Fin.ext (hek.symm.trans hf_u),
          (z2Hash_mask_eq_maskSaltedSeed24 hth θ₀ s24 u).symm.trans (Fin.ext hsb_u)⟩)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      fun ⟨u, huZ⟩ hu => by
        obtain ⟨_, hf_u, hsb_u⟩ := Finset.mem_filter.mp hu
        have hek := congrArg EncodedKey.fac
          (encodeKey_updateSeedAt_eq (j := 24) (by decide) θ₀ s24 u)
        have hmask := congrArg Fin.val ((z2Hash_mask_eq_maskSaltedSeed24 hth θ₀ s24 u).trans hsb_u)
        exact ⟨u, Finset.mem_filter.mpr ⟨huZ, hek.trans (congrArg Fin.val hf_u), hmask⟩, rfl⟩
  have hcap : #{u ∈ Z2_set | (encodeKey c U n_max (updateSeedAt 24 θ₀ s24) u).fac = f.val ∧
        (z2HashOf c U n_max (updateSeedAt 24 θ₀ s24) u &&& (2 ^ z2SubBits n_max - 1)) =
          sb.val} ≤ z2CapKick c n_max := by
    refine (le_of_eq ?_).trans (hovf (z2Pair_equiv_bucket hth (f, sb)))
    exact congrArg Finset.card (Finset.filter_congr fun u _ =>
      (z2BucketOf_eq_pair_iff hth _ u f sb).symm)
  rw [← hcard]
  simp only [hcap, and_true]

private theorem z2_mConc_scale_le_kIndep {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    2 * mConc c n_max * (4 * (slabScale n_max) ^ 10) ≤ kIndepKick n_max := by
  have h8 := mConc_scaled_le_slabScale_sq hth (k := 8) (by decide)
  have hL12 : (slabScale n_max) ^ 12 ≤ kIndepKick n_max :=
    Nat.pow_le_pow_right (slabScale_pos n_max) (by decide)
  calc 2 * mConc c n_max * (4 * (slabScale n_max) ^ 10)
      = (8 * mConc c n_max) * (slabScale n_max) ^ 10 := by ring
    _ ≤ (slabScale n_max) ^ 2 * (slabScale n_max) ^ 10 := Nat.mul_le_mul_right _ h8
    _ = (slabScale n_max) ^ 12 := by ring
    _ ≤ kIndepKick n_max := hL12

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
  · let facFn (u : Fin U) : Fin (SuccinctWhp.numBucketsWhp n_max) :=
      ⟨(encodeKey c U n_max θ₀ u).fac, (valid_encodeKey hth θ₀ u).1⟩
    have hfac' : ∀ f, #{u ∈ Z2Of θ₀ | facFn u = f} ≤ 4 * (slabScale n_max) ^ 10 := fun f =>
      (le_of_eq (congrArg Finset.card (Finset.filter_congr fun u _ => by
        simp [facFn, Fin.ext_iff]))).trans (hfac f)
    let Bad24 (h : {x // x ∈ (Z2Of θ₀).image toW0} → Fin (2 ^ z2SubBits n_max)) : Prop :=
      256 * numZ2Buckets n_max <
        ∑ f : Fin (SuccinctWhp.numBucketsWhp n_max), ∑ sb : Fin (2 ^ z2SubBits n_max),
          let m_b := #{u ∈ (Z2Of θ₀).attach | facFn u.val = f ∧
            h ⟨toW0 u.val, Finset.mem_image_of_mem _ u.property⟩ = sb}
          if 2 ≤ m_b ∧ m_b ≤ z2CapKick c n_max then bktTableCells m_b else 0
    refine (MeasureTheory.measure_mono fun s24 hs24 => ?_).trans
      (toOuterMeasure_seed24_of_bot_dens_le hth (z2_mConc_scale_le_kIndep hth) (Z2Of θ₀)
        (hZ2 θ₀) Bad24 fun H hh_ind _ => by
          convert z2CubeSumTrunc_bot_dens_le hth (Z2Of θ₀) facFn hfac'
            (fun t u => H t ⟨toW0 u.val, Finset.mem_image_of_mem _ u.property⟩)
            (hh_ind.comp (e := fun u : Z2Of θ₀ =>
              ⟨toW0 u.val, Finset.mem_image_of_mem _ u.property⟩)
              (fun _ _ h => Subtype.ext (Fin.ext (congrArg (fun x => x.val.val) h)))) using 3
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad24])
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

private theorem toOuterMeasure_facOrCubbyBad_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (S : Finset (Fin U)) (hS : #S ≤ n_max) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      ({θ | ¬ FacConc n_max #S (facLoad c U n_max θ S)} ∪
        {θ | FacConc n_max #S (facLoad c U n_max θ S) ∧
          ¬ CubbyConc n_max (facLoad c U n_max θ S) (cubbyLoad c U n_max θ S)}) ≤
      1 / (32 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  refine (MeasureTheory.measure_union_le _ _).trans ?_
  refine (add_le_add (toOuterMeasure_not_facConc_le hth S hS)
    (toOuterMeasure_facConc_and_not_cubbyConc_le hth S hS)).trans_eq ?_
  rw [show (64 : ℝ≥0∞) * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3) =
      2 * (32 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) by ring,
    one_div, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul, one_div]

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
  refine (add_le_add (toOuterMeasure_facOrCubbyBad_le hth Z_a hZa)
    (toOuterMeasure_facOrCubbyBad_le hth Z_b hZb)).trans_eq ?_
  rw [show (32 : ℝ≥0∞) * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3) =
      2 * (16 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) by ring,
    one_div, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul, one_div]

private theorem z2CapKick_pow_div_factorial_le {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    (6 : ℝ) ^ z2CapKick c n_max / ((z2CapKick c n_max).factorial : ℝ) ≤
      1 / ((n_max : ℝ) * (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4))) := by
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  have hfac_pos : (0 : ℝ) < ((z2CapKick c n_max).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [div_le_div_iff₀ hfac_pos (by positivity), one_mul]
  exact_mod_cast (Nat.le_mul_of_pos_left _ (by decide : 1 ≤ 2)).trans
    ((by ring : 2 * (6 ^ z2CapKick c n_max * (n_max * (256 * n_max ^ (SuccinctWhp.cEff c + 4)))) =
      512 * 6 ^ z2CapKick c n_max * n_max ^ (SuccinctWhp.cEff c + 5)).le.trans
      (factorial_z2CapKick_ge hth))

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
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max))
    (s : Fin (cubbySize n_max)) :
    (dens ({t2 : Bot₂ | z2CapKick c n_max < #{u ∈ Z.attach | facFn u.val = f.val ∧
      cLocalFn u.val = cl.val ∧
      (uSlotOf n_max u.val ^^^ (H t2 ⟨inPreFn u.val, hmem_W₂ u.val u.property⟩).val) =
        s.val}} : Finset Bot₂) : ℝ) ≤
      1 / ((n_max : ℝ) * (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4))) := by
  classical
  have : Nonempty Bot₂ := hh_ind.nonempty
  let K := cubbySize n_max
  let r := z2CapKick c n_max
  let uSlot (u : {v : Fin U // v ∈ Z}) : ℕ := uSlotOf n_max u.val
  let inPre (u : {v : Fin U // v ∈ Z}) : W₂ := ⟨inPreFn u.val, hmem_W₂ u.val u.property⟩
  let Zfc := Z.attach.filter fun u => facFn u.val = f.val ∧ cLocalFn u.val = cl.val
  let R := Zfc.image inPre
  have hinj : ∀ u₁ ∈ Zfc, ∀ u₂ ∈ Zfc, inPre u₁ = inPre u₂ → uSlot u₁ = uSlot u₂ → u₁ = u₂ :=
    fun u₁ _ u₂ _ hp hs =>
      Subtype.ext (hinj_uSlot u₁.val u₁.property u₂.val u₂.property (congrArg Subtype.val hp) hs)
  have hmean : ∑ z ∈ R,
      (𝔼 y : Fin K, if hashHitIndicator uSlot Zfc inPre s z y then (1 : ℝ) else 0) ≤ 6 := by
    have hcard_Zfc : #Zfc ≤ 6 * K :=
      (Finset.card_le_card_of_injOn Subtype.val
        (fun u hu => Finset.mem_filter.mpr ⟨u.property, (Finset.mem_filter.mp hu).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)).trans (hcub_le f cl)
    let s₂ : Fin (2 ^ cubbyExp n_max) := s
    change ∑ z ∈ Zfc.image inPre, (𝔼 y : Fin (2 ^ cubbyExp n_max),
      if hashHitIndicator uSlot Zfc inPre s₂ z y then (1 : ℝ) else 0) ≤ 6
    rw [sum_expect_hashHitIndicator_eq (kExp := cubbyExp n_max) uSlot
      (fun u => uSlotOf_lt n_max u.val) Zfc inPre hinj s₂]
    exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.two_pow_pos _))).mpr (by exact_mod_cast hcard_Zfc)
  have hhit := dens_card_hit_ge_le hh_ind R (fun z y => hashHitIndicator uSlot Zfc inPre s z y)
    hmean
  have hsub : ({t2 : Bot₂ | r < #{u ∈ Z.attach | facFn u.val = f.val ∧
      cLocalFn u.val = cl.val ∧ (uSlot u ^^^ (H t2 (inPre u)).val) = s.val}} :
      Finset Bot₂) ⊆ ({t2 : Bot₂ | r ≤ #{z ∈ R | hashHitIndicator uSlot Zfc inPre s z (H t2 z)}} :
      Finset Bot₂) := by
    intro t2 ht2
    rw [Finset.mem_filter] at ht2 ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hcard_eq := hashLoad_filter_and_eq uSlot Z.attach (fun u => facFn u.val = f.val)
      (fun u => cLocalFn u.val = cl.val) inPre (H t2) s
    rw [← hashLoad_restrict_eq_card_hit uSlot Zfc inPre hinj (H t2) s, hcard_eq]
    omega
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hdens : (dens _ : ℝ) ≤ (6 : ℝ) ^ r / (r.factorial : ℝ) :=
    ((NNRat.cast_le (K := ℝ)).mpr (Finset.dens_le_dens hsub)).trans
      ((le_div_iff₀' hfac_pos).mpr hhit)
  exact hdens.trans (z2CapKick_pow_div_factorial_le hth)

open Classical in
private theorem dens_filter_exists_three_le {Bot F Cf K : Type*}
    [Fintype Bot] [Fintype F] [Fintype Cf] [Fintype K]
    (P : Bot → F → Cf → K → Prop) :
    (dens ({t : Bot | ∃ f cl s, P t f cl s} : Finset Bot) : ℝ) ≤
      ∑ f : F, ∑ cl : Cf, ∑ s : K, (dens ({t : Bot | P t f cl s} : Finset Bot) : ℝ) := by
  have hsub1 : ({t : Bot | ∃ f cl s, P t f cl s} : Finset Bot) ⊆
      (Finset.univ : Finset F).biUnion fun f => {t : Bot | ∃ cl s, P t f cl s} := by
    intro t ht
    obtain ⟨_, f, cl, s, hp⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_biUnion.mpr
      ⟨f, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, cl, s, hp⟩⟩
  have hsub2 (f : F) : ({t : Bot | ∃ cl s, P t f cl s} : Finset Bot) ⊆
      (Finset.univ : Finset Cf).biUnion fun cl => {t : Bot | ∃ s, P t f cl s} := by
    intro t ht
    obtain ⟨_, cl, s, hp⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_biUnion.mpr
      ⟨cl, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hp⟩⟩
  have hsub3 (f : F) (cl : Cf) : ({t : Bot | ∃ s, P t f cl s} : Finset Bot) ⊆
      (Finset.univ : Finset K).biUnion fun s => {t : Bot | P t f cl s} := by
    intro t ht
    obtain ⟨_, s, hp⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_biUnion.mpr
      ⟨s, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
  have h1 : (dens ({t : Bot | ∃ f cl s, P t f cl s} : Finset Bot) : ℝ) ≤
      ∑ f : F, (dens ({t : Bot | ∃ cl s, P t f cl s} : Finset Bot) : ℝ) :=
    ((NNRat.cast_le (K := ℝ)).mpr ((Finset.dens_le_dens hsub1).trans
      Finset.dens_biUnion_le)).trans_eq (NNRat.cast_sum _ _)
  have h2 (f : F) : (dens ({t : Bot | ∃ cl s, P t f cl s} : Finset Bot) : ℝ) ≤
      ∑ cl : Cf, (dens ({t : Bot | ∃ s, P t f cl s} : Finset Bot) : ℝ) :=
    ((NNRat.cast_le (K := ℝ)).mpr ((Finset.dens_le_dens (hsub2 f)).trans
      Finset.dens_biUnion_le)).trans_eq (NNRat.cast_sum _ _)
  have h3 (f : F) (cl : Cf) : (dens ({t : Bot | ∃ s, P t f cl s} : Finset Bot) : ℝ) ≤
      ∑ s : K, (dens ({t : Bot | P t f cl s} : Finset Bot) : ℝ) :=
    ((NNRat.cast_le (K := ℝ)).mpr ((Finset.dens_le_dens (hsub3 f cl)).trans
      Finset.dens_biUnion_le)).trans_eq (NNRat.cast_sum _ _)
  exact h1.trans (Finset.sum_le_sum fun f _ => (h2 f).trans (Finset.sum_le_sum fun cl _ => h3 f cl))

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
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  let F := SuccinctWhp.numBucketsWhp n_max
  let Cf := cubbiesPerFac n_max
  let K := cubbySize n_max
  let P (t2 : Bot₂) (f : Fin F) (cl : Fin Cf) (s : Fin K) : Prop :=
    z2CapKick c n_max < #{u ∈ Z.attach | facFn u.val = f.val ∧ cLocalFn u.val = cl.val ∧
      (uSlotOf n_max u.val ^^^ (H t2 ⟨inPreFn u.val, hmem_W₂ u.val u.property⟩).val) = s.val}
  calc (dens _ : ℝ)
      ≤ ∑ f : Fin F, ∑ cl : Fin Cf, ∑ s : Fin K, (dens ({t2 : Bot₂ | P t2 f cl s} :
          Finset Bot₂) : ℝ) := by
        convert dens_filter_exists_three_le P
    _ ≤ ∑ _f : Fin F, ∑ _cl : Fin Cf, ∑ _s : Fin K,
          (1 / ((n_max : ℝ) * (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)))) :=
        Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun cl _ => Finset.sum_le_sum fun s _ => by
          convert sPrefMaxLoad_per_dens_le hth Z facFn cLocalFn hcub_le inPreFn hinj_uSlot W₂
            hmem_W₂ H hh_ind f cl s
    _ = ((F * Cf * K : ℕ) : ℝ) *
          (1 / ((n_max : ℝ) * (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)))) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ (n_max : ℝ) * (1 / ((n_max : ℝ) * (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast numFac_mul_cubbies_mul_cubbySize_le n_max)
          (by positivity)
    _ = 1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
        have hn_ne : (n_max : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        field_simp [hn_ne]

private theorem toOuterMeasure_sPrefMaxLoad_gt_le_of_keyBits {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (Z_pot : Finset (Fin U)) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | (∀ f cl, cubbyLoad c U n_max θ Z_pot f cl ≤ 6 * cubbySize n_max) ∧
        ∃ f cl r, z2CapKick c n_max < sPrefLoad c U n_max θ Z_pot f cl r} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  have hs5 := bkt_hs5 hth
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
  by_cases hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U
  · exact toOuterMeasure_sPrefMaxLoad_gt_le_of_keyBits hth hkey Z_pot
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

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
