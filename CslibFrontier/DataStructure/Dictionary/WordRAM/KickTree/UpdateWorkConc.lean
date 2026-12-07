/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SaltConc
import CslibFrontier.DataStructure.Dictionary.SuccinctWhpProb
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.KWiseIndependent.FallingMoment
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected Bucket-Rebuild Work for Salted `k`-Kick Trees

Final pure probability layer of the STOC 2022 `k`-kick tree concentration stack tracked in #5186
(no `Memory.Prog` compilation, no `n_max ≤ U` universe assumption). Building atop
`CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SaltConc`, this module establishes
`O(1)` expected bucket-rebuild work bounds under single-seed resampling:

1. **Subset-supremum work primitive**: `bktSubWork` and `le_bktSubWork`.
2. **Single-bucket expected salt trials**: `expect_minValidSalt_succ_le` (`≤ 3`).
3. **Zone-1 & Zone-2 expected rebuild work**: `expect_sPrefUpdateWork_z2Cap_le` (`≤ 13500`),
   `expect_sPrefUpdateWork_le` (`≤ 13500`), and `expect_z2UpdateWork_le` (`≤ 160`).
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

/-! ## Section 1: Subset-supremum work primitive & single-bucket expected trials -/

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

private theorem goodTop_fail_meas_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (W : Finset (Fin (2 ^ SuccinctWhp.w0Whp U))) (hW : #W ≤ 8 * n_max) :
    (PMF.uniformOfFintype (Fin (2 ^ (SuccinctWhp.w0Whp U - 1)) ×
        DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max))).toOuterMeasure
      {p | ¬ BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (kIndepKick n_max) W p.1 p.2} ≤
      1 / (256 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4)) := by
  let e := (Equiv.prodAssoc (Fin (2 ^ (SuccinctWhp.w0Whp U - 1)))
    (DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max))
    (DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max))).symm
  have hmap : (PMF.uniformOfFintype (SingleKickSeed c U n_max)).map (Prod.fst ∘ e) =
      PMF.uniformOfFintype _ := by
    rw [← PMF.map_comp, PMF.uniformOfFintype_map_equiv e]
    exact Cslib.Probability.PMF.uniformOfFintype_prod_map_fst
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
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  have hbad_meas := goodTop_fail_meas_le hth W hW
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

private theorem expect_seed_bad_top_fib {P B : Type*} [Fintype B] [Nonempty B] (g : P × B → ℝ)
    (Good : P → Prop) [DecidablePred Good] {G_max B_good : ℝ}
    (hB_nn : 0 ≤ B_good) (hg_le : ∀ s, g s ≤ G_max)
    (hgood : ∀ p, Good p → 𝔼 t2 : B, g (p, t2) ≤ B_good) (p : P) :
    (𝔼 t2 : B, g (p, t2)) ≤ B_good + (if ¬ Good p then G_max else 0) := by
  by_cases hp : Good p
  · simp only [hp, not_true_eq_false, ↓reduceIte, add_zero]
    exact hgood p hp
  · simp only [hp, not_false_eq_true, ↓reduceIte]
    have hle : (𝔼 t2 : B, g (p, t2)) ≤ 𝔼 _t2 : B, G_max :=
      Finset.expect_le_expect fun t2 _ => hg_le (p, t2)
    rw [Fintype.expect_const] at hle
    exact hle.trans (le_add_of_nonneg_left hB_nn)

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
          (SuccinctWhp.bCharWhp n_max), g (α, (t1, t2)) ≤ B_good) :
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
  have hden_pos : (0 : ℝ) < 256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4) := by positivity
  calc 𝔼 s : SingleKickSeed c U n_max, g s
      = 𝔼 p, 𝔼 t2, g (e.symm (p, t2)) := by
        rw [Fintype.expect_equiv e _ (fun q => g (e.symm q))
          (fun s => by simp only [Equiv.symm_apply_apply]), Fintype.expect_prod_type]
    _ ≤ 𝔼 p, (B_good + (if ¬ Good p then G_max else 0)) :=
        Finset.expect_le_expect fun p _ => expect_seed_bad_top_fib (fun q => g (e.symm q)) Good
          hB_nn (fun q => hg_le _) (fun q hq => hgood q.1 q.2 hq) p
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
      (kIndepKick n_max) (B.image toW0) α t1) :
    IsKWiseIndependentHash (2 * sMaxKick c n_max)
      (fun (t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max)) (p : Fin (sMaxKick c n_max) × B) =>
        BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (α, (t1, t2))
          (⟨p.1.val, p.1.isLt.trans (sMaxKick_lt_two_pow_bCharWhp hth)⟩, toW0 p.2.val)) := by
  have hsalted := evalSalted_goodTop_kWise hth (two_mul_sMaxKick_le_kIndepKick hth) _ hp
  let emb : Fin (sMaxKick c n_max) × B ↪
      Fin (2 ^ SuccinctWhp.bCharWhp n_max) × (B.image toW0) :=
    ⟨fun p => (⟨p.1.val, p.1.isLt.trans (sMaxKick_lt_two_pow_bCharWhp hth)⟩,
        ⟨toW0 p.2.val, Finset.mem_image_of_mem _ p.2.property⟩),
      fun _ _ h => Prod.ext (Fin.ext (congrArg (fun q => q.1.val) h))
        (Subtype.ext (Fin.ext (congrArg (fun q => q.2.val.val) h)))⟩
  exact hsalted.comp (e := emb) emb.injective

private theorem image_toW_card_le_eight_nMax {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (B : Finset (Fin U)) (hB_cap : #B ≤ z2CapKick c n_max) :
    #(B.image (toW0 (U := U))) ≤ 8 * n_max := by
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

private theorem kickFullSaltHash_update_evalSalted {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (j : Fin 32) (θ₀ : KickSeedPrefix c U n_max 32) (sd : SingleKickSeed c U n_max)
    (s : Fin (sMaxKick c n_max)) (u : Fin U) :
    BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
        (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
        (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) sd
        (⟨s.val, s.isLt.trans (sMaxKick_lt_two_pow_bCharWhp hth)⟩, toW0 u) =
      kickFullSaltHash c U n_max j (Function.update θ₀ j sd) (s.val, u) := by
  apply Fin.ext
  simp only [kickFullSaltHash]
  rw [evalSingleSeed_eq_evalSalted j (Function.update θ₀ j sd)
      (s.isLt.trans (sMaxKick_lt_two_pow_bCharWhp hth)) (w := u.val) (toW0 u).isLt,
    Function.update_self, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (Fin.isLt _)]
  rfl

private theorem salt_masked_goodTop_kWise_on {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (j : Fin 32) (θ₀ : KickSeedPrefix c U n_max 32) (B : Finset (Fin U))
    (hB_cap : #B ≤ z2CapKick c n_max) (α : Fin (2 ^ (SuccinctWhp.w0Whp U - 1)))
    (t1 : DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max))
    (hp : BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (kIndepKick n_max) (B.image toW0) α t1) :
    IsKWiseIndependentHash (2 * sMaxKick c n_max)
      (fun (t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max)) (p : Fin (sMaxKick c n_max) × B) =>
        maskSaltHash (bktTableExp (#B))
          (kickFullSaltHash c U n_max j (Function.update θ₀ j (α, (t1, t2))))
          (p.1.val, p.2.val)) := by
  have hh_raw := salt_goodTop_kWise_on hth B α t1 hp
  have hcond := bktTableExp_cap_cond hth hB_cap
  have hcomp := hh_raw.maskLowBits hcond.1
  have heq : (fun t2 (p : Fin (sMaxKick c n_max) × B) =>
      maskLowBits (bktTableExp (#B)) (BitPackedDoubleTabulation.evalSalted
        (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U) (redBitsKick c n_max) (cTabKick c)
        (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max)
        (2 ^ SuccinctWhp.bCharWhp n_max) (α, (t1, t2))
        (⟨p.1.val, p.1.isLt.trans (sMaxKick_lt_two_pow_bCharWhp hth)⟩, toW0 p.2.val))) =
      (fun t2 (p : Fin (sMaxKick c n_max) × B) =>
        maskSaltHash (bktTableExp (#B))
          (kickFullSaltHash c U n_max j (Function.update θ₀ j (α, (t1, t2))))
          (p.1.val, p.2.val)) := by
    funext t2 ⟨s, u⟩
    exact congrArg (maskLowBits (bktTableExp (#B)))
      (kickFullSaltHash_update_evalSalted hth j θ₀ (α, (t1, t2)) s u.val)
  exact heq ▸ hcomp

/-- **Expected single-bucket salted search trials (`≤ 3`)**: holding all seeds other than `j`
fixed at `θ₀`, for any bucket `B` (`#B ≤ z2CapKick c n_max`), the expected trial count
`kickMinValidSalt ... B + 1` over `Seed j` is at most `3`. -/
theorem expect_minValidSalt_succ_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (j : Fin 32) (θ₀ : KickSeedPrefix c U n_max 32) (B : Finset (Fin U))
    (hB_cap : #B ≤ z2CapKick c n_max) :
    𝔼 sd : SingleKickSeed c U n_max,
      ((kickMinValidSalt c U n_max j (Function.update θ₀ j sd) B + 1 : ℕ) : ℝ) ≤ 3 := by
  classical
  have hW_card := image_toW_card_le_eight_nMax hth B hB_cap
  refine (expect_seed_bad_top_le hth (B.image toW0) hW_card
    (fun sd => ((kickMinValidSalt c U n_max j (Function.update θ₀ j sd) B + 1 : ℕ) : ℝ))
    (B_good := 2) (G_max := ((sMaxKick c n_max + 1 : ℕ) : ℝ))
    (by norm_num) (by positivity)
    (fun sd => by
      exact_mod_cast Nat.add_le_add_right (minValidSalt_le _ B (sMaxKick c n_max)) 1)
    (sMaxKick_succ_le_bound hth) fun α t1 hp => ?_).trans_eq (by norm_num)
  let H (t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max)) (p : ℕ × B) : Fin (2 ^ bktTableExp (#B)) :=
    maskSaltHash (bktTableExp (#B))
      (kickFullSaltHash c U n_max j (Function.update θ₀ j (α, (t1, t2)))) (p.1, p.2.val)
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
  have hcongr : kickMinValidSalt c U n_max j (Function.update θ₀ j (α, (t1, t2))) B =
      minValidSalt (H t2) B' (sMaxKick c n_max) :=
    minValidSalt_eq_of_scf_iff fun s _ =>
      ⟨fun hcf u _ v _ huv => hcf u.val u.property v.val v.property (fun h => huv (Subtype.ext h)),
       fun hcf u hu v hv huv => hcf ⟨u, hu⟩ (Finset.mem_univ _) ⟨v, hv⟩ (Finset.mem_univ _)
         (fun h => huv (congrArg Subtype.val h))⟩
  rw [hcongr]

private theorem supMinValidSalt_eq_restrict {c U n_max : ℕ} (j : Fin 32)
    (θ : KickSeedPrefix c U n_max 32) (B : Finset (Fin U)) :
    supMinValidSalt c U n_max j θ B =
      supMinValidSaltMasked bktTableExp (fun p : ℕ × B =>
        kickFullSaltHash c U n_max j θ (p.1, p.2.val)) (Finset.univ : Finset B)
        (sMaxKick c n_max) :=
  (supMinValidSaltMasked_eq_of_bij bktTableExp _ _ Finset.univ B (sMaxKick c n_max)
    Subtype.val (fun u _ => u.property) Subtype.val_injective
    (fun v hv => ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩) (fun _ _ _ _ => rfl)).symm

private theorem sup_salt_kWise_on {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (j : Fin 32) (θ₀ : KickSeedPrefix c U n_max 32) (B : Finset (Fin U))
    (α : Fin (2 ^ (SuccinctWhp.w0Whp U - 1)))
    (t1 : DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max))
    (hp : BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (kIndepKick n_max) (B.image toW0) α t1) :
    IsKWiseIndependentHash (2 * sMaxKick c n_max)
      (fun (t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max)) (p : Fin (sMaxKick c n_max) × B) =>
        kickFullSaltHash c U n_max j (Function.update θ₀ j (α, (t1, t2))) (p.1.val, p.2.val)) := by
  have hh_raw := salt_goodTop_kWise_on hth B α t1 hp
  have heq : (fun t2 (p : Fin (sMaxKick c n_max) × B) =>
      BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
        (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
        (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (α, (t1, t2))
        (⟨p.1.val, p.1.isLt.trans (sMaxKick_lt_two_pow_bCharWhp hth)⟩, toW0 p.2.val)) =
      (fun t2 (p : Fin (sMaxKick c n_max) × B) =>
        kickFullSaltHash c U n_max j (Function.update θ₀ j (α, (t1, t2)))
          (p.1.val, p.2.val)) := by
    funext t2 ⟨s, u⟩
    exact kickFullSaltHash_update_evalSalted hth j θ₀ (α, (t1, t2)) s u.val
  exact heq ▸ hh_raw

private theorem expect_sup_minValidSalt_succ_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (j : Fin 32) (θ₀ : KickSeedPrefix c U n_max 32) (B : Finset (Fin U))
    (hB_cap : #B ≤ z2CapKick c n_max) :
    𝔼 sd : SingleKickSeed c U n_max,
      ((supMinValidSalt c U n_max j (Function.update θ₀ j sd) B + 1 : ℕ) : ℝ) ≤ (#B : ℝ) + 3 := by
  classical
  have hW_card := image_toW_card_le_eight_nMax hth B hB_cap
  refine (expect_seed_bad_top_le hth (B.image toW0) hW_card
    (fun sd => ((supMinValidSalt c U n_max j (Function.update θ₀ j sd) B + 1 : ℕ) : ℝ))
    (B_good := (#B : ℝ) + 2) (G_max := ((sMaxKick c n_max + 1 : ℕ) : ℝ))
    (by positivity) (by positivity)
    (fun sd => by
      exact_mod_cast Nat.add_le_add_right
        (supMinValidSaltMasked_le bktTableExp _ B (sMaxKick c n_max)) 1)
    (sMaxKick_succ_le_bound hth) fun α t1 hp => ?_).trans_eq (by ring)
  let H (t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max)) (p : ℕ × B) : Fin (2 ^ SuccinctWhp.bCharWhp n_max) :=
    kickFullSaltHash c U n_max j (Function.update θ₀ j (α, (t1, t2))) (p.1, p.2.val)
  have hh_H : IsKWiseIndependentHash (2 * sMaxKick c n_max)
      (fun t2 (p : Fin (sMaxKick c n_max) × B) => H t2 (p.1.val, p.2)) :=
    sup_salt_kWise_on hth j θ₀ B α t1 hp
  let B' : Finset B := Finset.univ
  have havg := avg_sup_minValidSalt_succ_le_add_two hh_H B' fun m _ hmB => by
    rw [show #B' = #B by simp [B']] at hmB
    exact bktTableExp_cap_cond hth (hmB.trans hB_cap)
  rw [← Fintype.expect_eq_sum_div_card, show #B' = #B by simp [B']] at havg
  refine (Finset.expect_le_expect fun t2 _ => ?_).trans havg
  rw [supMinValidSalt_eq_restrict j (Function.update θ₀ j (α, (t1, t2))) B]

private theorem expect_split_seedAt_le_expect {c U n_max : ℕ} (j : Fin 32)
    (f g : KickSeedPrefix c U n_max 32 → ℝ)
    (hfib : ∀ θ₀ : KickSeedPrefix c U n_max 32,
      𝔼 sd : SingleKickSeed c U n_max, f (Function.update θ₀ j sd) ≤
        𝔼 sd : SingleKickSeed c U n_max, g (Function.update θ₀ j sd)) :
    𝔼 θ : KickSeedPrefix c U n_max 32, f θ ≤ 𝔼 θ : KickSeedPrefix c U n_max 32, g θ := by
  classical
  let e := (Equiv.piSplitAt j (fun _ : Fin 32 => SingleKickSeed c U n_max)).trans
    (Equiv.prodComm _ _)
  let s₀ : SingleKickSeed c U n_max := Classical.arbitrary _
  rw [Fintype.expect_equiv e _ (fun q => f (e.symm q))
      (fun θ => by simp only [Equiv.symm_apply_apply]),
    Fintype.expect_equiv e _ (fun q => g (e.symm q))
      (fun θ => by simp only [Equiv.symm_apply_apply]),
    Fintype.expect_prod_type, Fintype.expect_prod_type]
  refine Finset.expect_le_expect fun rest _ => ?_
  have hupd (s : SingleKickSeed c U n_max) :
      e.symm (rest, s) = Function.update (e.symm (rest, s₀)) j s := by
    funext i
    by_cases hi : i = j
    · subst hi
      simp [e]
    · simp [e, hi]
  rw [Finset.expect_congr rfl fun s _ => congrArg f (hupd s),
    Finset.expect_congr rfl fun s _ => congrArg g (hupd s)]
  exact hfib (e.symm (rest, s₀))

private theorem expect_split_seedAt {c U n_max : ℕ} (j : Fin 32)
    (f : KickSeedPrefix c U n_max 32 → ℝ) {B : ℝ}
    (hfib : ∀ θ₀ : KickSeedPrefix c U n_max 32,
      𝔼 s : SingleKickSeed c U n_max, f (Function.update θ₀ j s) ≤ B) :
    𝔼 θ : KickSeedPrefix c U n_max 32, f θ ≤ B :=
  (expect_split_seedAt_le_expect j f (fun _ => B) fun θ₀ =>
    (hfib θ₀).trans_eq (Fintype.expect_const B).symm).trans_eq (Fintype.expect_const B)

private theorem expect_salt_factor_out {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (j : Fin 32) (BOf : KickSeedPrefix c U n_max 32 → Finset (Fin U))
    (Cond : KickSeedPrefix c U n_max 32 → Prop) [DecidablePred Cond]
    (hB_inv : ∀ θ sd, BOf (Function.update θ j sd) = BOf θ)
    (hC_inv : ∀ θ sd, Cond (Function.update θ j sd) ↔ Cond θ)
    (hB_bounds : ∀ θ, Cond θ → 2 ≤ #(BOf θ) ∧ #(BOf θ) ≤ z2CapKick c n_max) :
    (𝔼 θ : KickSeedPrefix c U n_max 32,
      if Cond θ then (bktSubWork c U n_max j θ (BOf θ) : ℝ) else 0) ≤
      𝔼 θ : KickSeedPrefix c U n_max 32,
        if Cond θ then 3 * (#(BOf θ) : ℝ) ^ 4 else 0 := by
  refine expect_split_seedAt_le_expect j _ _ fun θ₀ => ?_
  by_cases hC : Cond θ₀
  · have hC' : ∀ sd, Cond (Function.update θ₀ j sd) := fun sd => (hC_inv θ₀ sd).mpr hC
    obtain ⟨hB2, hB_cap⟩ := hB_bounds θ₀ hC
    simp_rw [hB_inv θ₀]
    have hpt (sd : SingleKickSeed c U n_max) :
        (if Cond (Function.update θ₀ j sd) then
          (bktSubWork c U n_max j (Function.update θ₀ j sd) (BOf θ₀) : ℝ) else 0) ≤
          (#(BOf θ₀) : ℝ) ^ 3 *
            ((supMinValidSalt c U n_max j (Function.update θ₀ j sd) (BOf θ₀) + 1 : ℕ) : ℝ) := by
      simp only [hC' sd, ↓reduceIte]
      have hle : bktSubWork c U n_max j (Function.update θ₀ j sd) (BOf θ₀) ≤
          (#(BOf θ₀)) ^ 3 *
            (supMinValidSalt c U n_max j (Function.update θ₀ j sd) (BOf θ₀) + 1) := by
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
    calc 𝔼 sd, (if Cond (Function.update θ₀ j sd) then
            (bktSubWork c U n_max j (Function.update θ₀ j sd) (BOf θ₀) : ℝ) else 0)
        ≤ 𝔼 sd, (#(BOf θ₀) : ℝ) ^ 3 *
            ((supMinValidSalt c U n_max j (Function.update θ₀ j sd) (BOf θ₀) + 1 : ℕ) : ℝ) :=
          Finset.expect_le_expect fun sd _ => hpt sd
      _ = (#(BOf θ₀) : ℝ) ^ 3 *
            𝔼 sd, ((supMinValidSalt c U n_max j (Function.update θ₀ j sd)
              (BOf θ₀) + 1 : ℕ) : ℝ) :=
          (Finset.mul_expect _ _ _).symm
      _ ≤ (#(BOf θ₀) : ℝ) ^ 3 * ((#(BOf θ₀) : ℝ) + 3) :=
          mul_le_mul_of_nonneg_left hsup (by positivity)
      _ ≤ 3 * (#(BOf θ₀) : ℝ) ^ 4 := hmul
      _ = 𝔼 sd : SingleKickSeed c U n_max,
            if Cond (Function.update θ₀ j sd) then 3 * (#(BOf θ₀) : ℝ) ^ 4 else 0 := by
          simp_rw [hC' _]
          simp
  · have hC' : ∀ sd, ¬ Cond (Function.update θ₀ j sd) := fun sd h => hC ((hC_inv θ₀ sd).mp h)
    refine le_of_eq (Finset.expect_congr rfl fun sd _ => ?_)
    simp [hC' sd]

/-! ## Section 2: Fourth-moment bucket bound & Zone-1 expected rebuild work -/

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
  let inPre : Z_diff → {z : W₂ // z ≠ x₀} := fun u => emb u
  let uSlot : Z_diff → ℕ := fun u => uSlotOf n_max u.val
  have hinj_u : ∀ u₁ ∈ Z_diff.attach, ∀ u₂ ∈ Z_diff.attach,
      inPre u₁ = inPre u₂ → uSlot u₁ = uSlot u₂ → u₁ = u₂ := fun u₁ _ u₂ _ hp hs =>
    Subtype.ext (hinj_pre u₁.val u₂.val
      ((hemb u₁).symm.trans ((congrArg (fun z => z.val.val) hp).trans (hemb u₂))) hs)
  let s_tgt : Fin K := ⟨uSlotOf n_max x ^^^ y₀.val,
    Nat.xor_lt_two_pow (uSlotOf_lt n_max x) y₀.isLt⟩
  have hP_eq : ∀ z, ∀ y : Fin K,
      ((∃ u ∈ Z_diff, inPre01Seed hs5 s0 s1 u = z.val.val.val ∧
          (uSlotOf n_max u ^^^ y.val) = (uSlotOf n_max x ^^^ y₀.val)) ↔
        hashHitIndicator uSlot Z_diff.attach inPre s_tgt z y) := fun z y => by
    dsimp only [hashHitIndicator, s_tgt, uSlot, inPre]
    refine ⟨fun ⟨u, hu, hz, hxor⟩ => ⟨⟨u, hu⟩, Finset.mem_attach _ _,
        Subtype.ext (Subtype.ext (Fin.ext ((congrArg Fin.val (hemb ⟨u, hu⟩)).trans hz))), hxor⟩,
      fun ⟨u, _, hz, hxor⟩ => ⟨u.val, u.property, (congrArg Fin.val (hemb u)).symm.trans
        (congrArg (fun z => z.val.val.val) hz), hxor⟩⟩
  have hcongr : ∑ z ∈ Z_diff.attach.image emb, (𝔼 y : Fin K,
      if (∃ u ∈ Z_diff, inPre01Seed hs5 s0 s1 u = z.val.val.val ∧
        (uSlotOf n_max u ^^^ y.val) = (uSlotOf n_max x ^^^ y₀.val)) then (1 : ℝ) else 0) =
      (#Z_diff.attach : ℝ) / (K : ℝ) := by
    calc _ = ∑ z ∈ Z_diff.attach.image emb,
          (𝔼 y : Fin K,
            if hashHitIndicator uSlot Z_diff.attach inPre s_tgt z y then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun z _ => Finset.expect_congr rfl fun y _ => by
            rw [if_congr (hP_eq z y) rfl rfl]
      _ = (#Z_diff.attach : ℝ) / (K : ℝ) :=
          sum_expect_hashHitIndicator_eq (kExp := cubbyExp n_max) uSlot
            (fun u => uSlotOf_lt n_max u.val) Z_diff.attach inPre hinj_u s_tgt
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

private theorem sPref_diff_ne_pre {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (s0 s1 : SingleKickSeed c U n_max)
    (W₂ : Finset (Fin (2 ^ SuccinctWhp.w0Whp U))) (h : W₂ → Fin (cubbySize n_max))
    (x u : Fin U) (hne : u ≠ x)
    (hx₀ : (⟨inPre01Seed hs5 s0 s1 x, inPre01Seed_lt hth hkey hs5 s0 s1 x⟩ :
      Fin (2 ^ SuccinctWhp.w0Whp U)) ∈ W₂)
    (hu₀ : (⟨inPre01Seed hs5 s0 s1 u, inPre01Seed_lt hth hkey hs5 s0 s1 u⟩ :
      Fin (2 ^ SuccinctWhp.w0Whp U)) ∈ W₂)
    (hxor : (uSlotOf n_max u ^^^ (h ⟨_, hu₀⟩).val) = (uSlotOf n_max x ^^^ (h ⟨_, hx₀⟩).val)) :
    inPre01Seed hs5 s0 s1 u ≠ inPre01Seed hs5 s0 s1 x := by
  have hinj_pre := (inPre01Seed_disj_and_inj hth hkey hs5 s0 s1).2
  intro heq
  have heq_w : (⟨⟨inPre01Seed hs5 s0 s1 u, inPre01Seed_lt hth hkey hs5 s0 s1 u⟩, hu₀⟩ : W₂) =
      ⟨⟨inPre01Seed hs5 s0 s1 x, inPre01Seed_lt hth hkey hs5 s0 s1 x⟩, hx₀⟩ :=
    Subtype.ext (Fin.ext heq)
  have hxor_eq : uSlotOf n_max u ^^^ (h ⟨_, hx₀⟩).val =
      uSlotOf n_max x ^^^ (h ⟨_, hx₀⟩).val := by
    nth_rw 1 [← heq_w]
    exact hxor
  have huSlot : uSlotOf n_max u = uSlotOf n_max x := by
    have hc := congrArg (· ^^^ (h ⟨_, hx₀⟩).val) hxor_eq
    simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using hc
  exact hne (hinj_pre u x (Fin.ext heq) huSlot)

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
  intro u hu
  obtain ⟨hne, huB⟩ := Finset.mem_erase.mp hu
  obtain ⟨⟨u', hu'⟩, hflt, rfl⟩ := Finset.mem_image.mp huB
  obtain ⟨_, hxor⟩ := Finset.mem_filter.mp hflt
  have huS : u' ∈ S ∧ facOfSeed0 hs5 s0 u' = facOfSeed0 hs5 s0 x ∧
      cLoc01Seed hs5 s0 s1 u' = cLoc01Seed hs5 s0 s1 x := by
    have hm := (Finset.mem_insert.mp hu').resolve_left hne
    exact ⟨(Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2⟩
  have hne_pre := sPref_diff_ne_pre hth hkey hs5 s0 s1 W₂ h x u' hne hx₀
    (mem_W2_of_insert hth hkey hs5 s0 s1 S x W₂ hx₀ hinPre_mem hu') hxor
  have huZ : u' ∈ Z_diff := by
    rw [hZ_eq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, huS.1⟩, huS.2.1, huS.2.2, hne_pre⟩
  refine Finset.mem_image.mpr ⟨⟨u', huZ⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, rfl⟩
  have hemb_w : (⟨⟨inPre01Seed hs5 s0 s1 u', inPre01Seed_lt hth hkey hs5 s0 s1 u'⟩,
      mem_W2_of_insert hth hkey hs5 s0 s1 S x W₂ hx₀ hinPre_mem hu'⟩ : W₂) =
      (emb ⟨u', huZ⟩).val := Subtype.ext (hemb ⟨u', huZ⟩).symm
  rw [← hemb_w]
  exact hxor

private theorem sPref_diff_attach_card_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (s0 s1 : SingleKickSeed c U n_max)
    (W₂ : Finset (Fin (2 ^ SuccinctWhp.w0Whp U))) (x₀ : W₂) (Z_diff : Finset (Fin U))
    (emb : Z_diff → {z : W₂ // z ≠ x₀})
    (hemb : ∀ u : Z_diff, (emb u).val.val = ⟨inPre01Seed hs5 s0 s1 u.val,
      inPre01Seed_lt hth hkey hs5 s0 s1 u.val⟩)
    (h : W₂ → Fin (cubbySize n_max)) (x : Fin U) :
    (Z_diff.attach.filter fun u => (uSlotOf n_max u.val ^^^ (h (emb u).val).val) =
      (uSlotOf n_max x ^^^ (h x₀).val)).card ≤
      #{z ∈ Z_diff.attach.image emb | ∃ u ∈ Z_diff, inPre01Seed hs5 s0 s1 u = z.val.val.val ∧
        (uSlotOf n_max u ^^^ (h z.val).val) = (uSlotOf n_max x ^^^ (h x₀).val)} := by
  have hinj_pre := (inPre01Seed_disj_and_inj hth hkey hs5 s0 s1).2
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
  let Zfc := insert x (S.filter fun u => facOfSeed0 hs5 s0 u = facOfSeed0 hs5 s0 x ∧
    cLoc01Seed hs5 s0 s1 u = cLoc01Seed hs5 s0 s1 x)
  let x₀ : W₂ := ⟨⟨inPre01Seed hs5 s0 s1 x, inPre01Seed_lt hth hkey hs5 s0 s1 x⟩, hx₀⟩
  let B' : Finset (Fin U) := (Zfc.attach.filter fun u =>
    (uSlotOf n_max u.val ^^^ (h ⟨⟨inPre01Seed hs5 s0 s1 u.val,
      inPre01Seed_lt hth hkey hs5 s0 s1 u.val⟩,
      mem_W2_of_insert hth hkey hs5 s0 s1 S x W₂ hx₀ hinPre_mem u.property⟩).val) =
    (uSlotOf n_max x ^^^ (h x₀).val)).image Subtype.val
  have her : #B' ≤ 1 + #(B'.erase x) := by
    by_cases hx : x ∈ B'
    · rw [Finset.card_erase_of_mem hx]
      omega
    · rw [Finset.erase_eq_of_notMem hx]
      omega
  rw [← Finset.card_image_of_injective _ Subtype.val_injective]
  exact her.trans (Nat.add_le_add_left ((Finset.card_le_card (sPref_diff_sub_image hth hkey hs5 s0
    s1 S x W₂ hx₀ hinPre_mem Z_diff hZ_eq emb hemb h)).trans (Finset.card_image_le.trans
      (sPref_diff_attach_card_le hth hkey hs5 s0 s1 W₂ x₀ Z_diff emb hemb h x))) 1)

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

private theorem sPref_card_le_of_seed2_mem {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max)
    (SOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Finset (Fin U))
    (xOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Fin U)
    (θ₀ : KickSeedPrefix c U n_max 32) (s2 : SingleKickSeed c U n_max) :
    let θ := Function.update θ₀ 2 s2
    let Zfc := insert (xOf (θ₀ 0) (θ₀ 1)) ((SOf (θ₀ 0) (θ₀ 1)).filter fun u =>
      facOfSeed0 hs5 (θ₀ 0) u = facOfSeed0 hs5 (θ₀ 0) (xOf (θ₀ 0) (θ₀ 1)) ∧
      cLoc01Seed hs5 (θ₀ 0) (θ₀ 1) u = cLoc01Seed hs5 (θ₀ 0) (θ₀ 1) (xOf (θ₀ 0) (θ₀ 1)))
    ∀ v ∈ {u ∈ insert (xOf (θ 0) (θ 1)) (SOf (θ 0) (θ 1)) |
      (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ (xOf (θ 0) (θ 1))).fac ∧
      (encodeKey c U n_max θ u).cLocal = (encodeKey c U n_max θ (xOf (θ 0) (θ 1))).cLocal ∧
      (encodeKey c U n_max θ u).sPref = (encodeKey c U n_max θ (xOf (θ 0) (θ 1))).sPref},
      v ∈ Zfc := by
  intro θ Zfc v hv
  have hθ0 : θ 0 = θ₀ 0 := Function.update_of_ne (by decide : (0 : Fin 32) ≠ 2) s2 θ₀
  have hθ1 : θ 1 = θ₀ 1 := Function.update_of_ne (by decide : (1 : Fin 32) ≠ 2) s2 θ₀
  obtain ⟨hv_ins, hf, hc, _⟩ := Finset.mem_filter.mp hv
  rw [hθ0, hθ1] at hv_ins
  rcases Finset.mem_insert.mp hv_ins with hvx | hvS
  · exact hvx ▸ Finset.mem_insert_self _ _
  · simp only [encodeKey_fac_eq_facOfSeed0 hs5, encodeKey_cLocal_eq_cLoc01Seed hth hs5,
      hθ0, hθ1] at hf hc
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hvS, hf, hc⟩)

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
    let θ := Function.update θ₀ 2 (α, (t1, t2))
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
  have hθ0 : θ 0 = s0 := Function.update_of_ne (by decide) _ θ₀
  have hθ1 : θ 1 = s1 := Function.update_of_ne (by decide) _ θ₀
  have hθ2 : θ 2 = (α, (t1, t2)) := Function.update_self 2 _ θ₀
  have hmem_fn := sPref_card_le_of_seed2_mem hth hs5 SOf xOf θ₀ (α, (t1, t2))
  rw [← Finset.card_attach]
  refine Finset.card_le_card_of_injOn (fun u => ⟨u.val, hmem_fn u.val u.property⟩) (fun u _ => ?_)
    (fun _ _ _ _ h => Subtype.ext (congrArg (fun q => q.val) h))
  obtain ⟨_, hf, hc, hsp⟩ := Finset.mem_filter.mp u.property
  have hx01 : xOf (θ 0) (θ 1) = x := by simp only [x, hθ0, hθ1]
  have hf' : facOfSeed0 hs5 (θ 0) u.val = facOfSeed0 hs5 (θ 0) x :=
    (encodeKey_fac_eq_facOfSeed0 hs5 θ u.val).symm.trans
      (hf.trans (hx01 ▸ encodeKey_fac_eq_facOfSeed0 hs5 θ x))
  have hc' : cLoc01Seed hs5 (θ 0) (θ 1) u.val = cLoc01Seed hs5 (θ 0) (θ 1) x :=
    (encodeKey_cLocal_eq_cLoc01Seed hth hs5 θ u.val).symm.trans
      (hc.trans (hx01 ▸ encodeKey_cLocal_eq_cLoc01Seed hth hs5 θ x))
  have hxor := (sPref_same_bucket_iff hth hkey hs5 θ u.val x hf' hc').mp (hx01 ▸ hsp)
  have hpre (v : Fin U) : (⟨inPre01Seed hs5 (θ 0) (θ 1) v,
      inPre01Seed_lt hth hkey hs5 (θ 0) (θ 1) v⟩ : Fin (2 ^ SuccinctWhp.w0Whp U)) =
      ⟨inPre01Seed hs5 s0 s1 v, inPre01Seed_lt hth hkey hs5 s0 s1 v⟩ :=
    Fin.ext (congr_arg₂ (fun a b => inPre01Seed hs5 a b v) hθ0 hθ1)
  refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩
  rw [← hpre u.val, ← hpre x, ← hθ2]
  exact hxor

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

private theorem expect_ite_mul_pow4_le {Bot : Type*} [Fintype Bot]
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

private theorem sPref_bot_kWise_mask {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hsix_le_b : cubbyExp n_max ≤ SuccinctWhp.bCharWhp n_max)
    (W₂ : Finset (Fin (2 ^ SuccinctWhp.w0Whp U)))
    (α : Fin (2 ^ (SuccinctWhp.w0Whp U - 1)))
    (t1 : DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max))
    (hp : BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (kIndepKick n_max) W₂ α t1) :
    IsKWiseIndependentHash (kIndepKick n_max)
      (fun (t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max)) (z : W₂) => maskSaltedSeed2 (α, (t1, t2)) z.val) :=
  ((evalSalted_goodTop_kWise hth le_rfl W₂ hp).comp (e := fun z : W₂ =>
    (⟨0, Nat.two_pow_pos _⟩, z)) (fun _ _ h => (Prod.mk.inj h).2)).maskLowBits hsix_le_b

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
      (let θ := Function.update θ₀ 2 s2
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
  have hh_H := sPref_bot_kWise_mask hth hsix_le_b W₂ α t1 hp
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
  unfold sPrefLoad at h2
  have hsub : B.erase x ⊆ sPrefBucket c U n_max θ S f cl r := fun u hu => by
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

private theorem sPrefUpdateWork_inv {c U n_max : ℕ}
    (SOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Finset (Fin U))
    (xOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Fin U) :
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
    (∀ θ sd, BOf (Function.update θ 25 sd) = BOf θ) ∧
      (∀ θ sd, Cond (Function.update θ 25 sd) ↔ Cond θ) := by
  intro BOf Cond
  have hB : ∀ θ sd, BOf (Function.update θ 25 sd) = BOf θ := fun θ sd => by
    ext u
    simp only [BOf, Finset.mem_filter, Finset.mem_insert,
      Function.update_of_ne (by decide : (0 : Fin 32) ≠ 25),
      Function.update_of_ne (by decide : (1 : Fin 32) ≠ 25),
      encodeKey_update_eq (j := 25) (by decide) θ sd]
  refine ⟨hB, fun θ sd => ?_⟩
  simp only [Cond, hB θ sd, Function.update_of_ne (by decide : (0 : Fin 32) ≠ 25),
    Function.update_of_ne (by decide : (1 : Fin 32) ≠ 25),
    encodeKey_update_eq (j := 25) (by decide) θ sd]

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
  obtain ⟨hB_inv, hC_inv⟩ := sPrefUpdateWork_inv (c := c) (n_max := n_max) SOf xOf
  refine (expect_salt_factor_out hth 25 BOf Cond hB_inv hC_inv fun θ h => h.2).trans ?_
  by_cases hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U
  · refine expect_split_seedAt 2 _ fun θ₀ => ?_
    by_cases hcub : #{u ∈ SOf (θ₀ 0) (θ₀ 1) |
        facOfSeed0 hs5 (θ₀ 0) u = facOfSeed0 hs5 (θ₀ 0) (xOf (θ₀ 0) (θ₀ 1)) ∧
        cLoc01Seed hs5 (θ₀ 0) (θ₀ 1) u = cLoc01Seed hs5 (θ₀ 0) (θ₀ 1) (xOf (θ₀ 0) (θ₀ 1))} ≤
        6 * cubbySize n_max
    · exact sPref_fiber_seed2_le hth hkey hs5 SOf xOf θ₀ hcub
    · have hnf : ∀ s2 : SingleKickSeed c U n_max, ¬ Cond (Function.update θ₀ 2 s2) := by
        intro s2 ⟨hc_le, _⟩
        apply hcub
        refine (le_of_eq (congrArg Finset.card (Finset.filter_congr fun u _ => ?_))).trans hc_le
        simp only [Function.update_of_ne (by decide : (0 : Fin 32) ≠ 2),
          Function.update_of_ne (by decide : (1 : Fin 32) ≠ 2)]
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

/-! ## Section 3: Zone-2 expected bucket-rebuild work (`O(1)` updates) -/

private theorem z2_diff_sub_image {U n_max : ℕ} (Z₂ : Finset (Fin U)) (x : Fin U)
    (facFn : Fin U → ℕ) (W₂₄ : Finset (Fin (2 ^ SuccinctWhp.w0Whp U)))
    (htoW : ∀ u ∈ insert x Z₂, toW0 u ∈ W₂₄)
    (Z_fac : Finset (Fin U)) (hZ_fac : Z_fac = (Z₂.erase x |>.filter fun u => facFn u = facFn x))
    (emb : Z_fac → {z : W₂₄ // z ≠ ⟨toW0 x, htoW x (Finset.mem_insert_self x Z₂)⟩})
    (hemb : ∀ u : Z_fac, (emb u).val.val.val = u.val.val)
    (h : W₂₄ → Fin (2 ^ z2SubBits n_max)) :
    (((insert x Z₂).attach.filter fun u => facFn u.val = facFn x ∧
      (h ⟨toW0 u.val, htoW u.val u.property⟩).val =
      (h ⟨toW0 x, htoW x (Finset.mem_insert_self x Z₂)⟩).val).image Subtype.val).erase x ⊆
      (Z_fac.attach.filter fun u => h (emb u).val =
        h ⟨toW0 x, htoW x (Finset.mem_insert_self x Z₂)⟩).image Subtype.val := by
  intro u hu
  obtain ⟨hne, huB⟩ := Finset.mem_erase.mp hu
  obtain ⟨⟨u', hu'⟩, hflt, rfl⟩ := Finset.mem_image.mp huB
  obtain ⟨_, hf, heq⟩ := Finset.mem_filter.mp hflt
  have huZ : u' ∈ Z_fac := by
    rw [hZ_fac]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hne, (Finset.mem_insert.mp hu').resolve_left hne⟩, hf⟩
  refine Finset.mem_image.mpr ⟨⟨u', huZ⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_attach _ _, ?_⟩, rfl⟩
  have hemb_w : (emb ⟨u', huZ⟩).val = ⟨toW0 u', htoW u' hu'⟩ :=
    Subtype.ext (Fin.ext (hemb ⟨u', huZ⟩))
  rw [hemb_w]
  exact Fin.ext heq

private theorem z2_good_card_le {U n_max : ℕ} (Z₂ : Finset (Fin U)) (x : Fin U) (facFn : Fin U → ℕ)
    (W₂₄ : Finset (Fin (2 ^ SuccinctWhp.w0Whp U)))
    (htoW : ∀ u ∈ insert x Z₂, toW0 u ∈ W₂₄)
    (Z_fac : Finset (Fin U)) (hZ_fac : Z_fac = (Z₂.erase x |>.filter fun u => facFn u = facFn x))
    (emb : Z_fac → {z : W₂₄ // z ≠ ⟨toW0 x, htoW x (Finset.mem_insert_self x Z₂)⟩})
    (hemb : ∀ u : Z_fac, (emb u).val.val.val = u.val.val)
    (h : W₂₄ → Fin (2 ^ z2SubBits n_max)) :
    #{u ∈ (insert x Z₂).attach | facFn u.val = facFn x ∧
      (h ⟨toW0 u.val, htoW u.val u.property⟩).val =
      (h ⟨toW0 x, htoW x (Finset.mem_insert_self x Z₂)⟩).val} ≤
      1 + #{z ∈ Z_fac.attach.image emb |
        h z.val = h ⟨toW0 x, htoW x (Finset.mem_insert_self x Z₂)⟩} := by
  classical
  let x₀ : W₂₄ := ⟨toW0 x, htoW x (Finset.mem_insert_self x Z₂)⟩
  let B' := (insert x Z₂).attach.filter fun u => facFn u.val = facFn x ∧
    (h ⟨toW0 u.val, htoW u.val u.property⟩).val = (h x₀).val
  let B_u := B'.image Subtype.val
  have hB_u : #B_u = #B' := Finset.card_image_of_injective _ Subtype.val_injective
  have hsub := z2_diff_sub_image Z₂ x facFn W₂₄ htoW Z_fac hZ_fac emb hemb h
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

private theorem z2_good_hmean {U n_max : ℕ} (Z₂ : Finset (Fin U)) (x : Fin U) (facFn : Fin U → ℕ)
    (hfac_le : #{u ∈ Z₂ | facFn u = facFn x} ≤ 4 * (slabScale n_max) ^ 10)
    (W₂₄ : Finset (Fin (2 ^ SuccinctWhp.w0Whp U))) (x₀ : W₂₄)
    (R : Finset {z : W₂₄ // z ≠ x₀})
    (hR_sub : #R ≤ #{u ∈ Z₂ | facFn u = facFn x}) (y₀ : Fin (2 ^ z2SubBits n_max)) :
    ∑ _z ∈ R, (𝔼 y : Fin (2 ^ z2SubBits n_max), if y = y₀ then (1 : ℝ) else 0) ≤ 1 := by
  classical
  let SB := 2 ^ z2SubBits n_max
  have hp : ∀ z ∈ R, (𝔼 y : Fin SB, if y = y₀ then (1 : ℝ) else 0) = (1 : ℝ) / SB := by
    intro z _
    rw [Fintype.expect_boole, Finset.dens_eq_card_div_card, Fintype.card_fin]
    have hcard1 : #{y : Fin SB | y = y₀} = 1 := by
      rw [Finset.filter_eq', ite_eq_left_iff.mpr fun h => absurd (Finset.mem_univ _) h,
        Finset.card_singleton]
    rw [hcard1, Nat.cast_one, NNRat.cast_div, NNRat.cast_one, NNRat.cast_natCast]
  have hSB_eq : SB = 4 * (slabScale n_max) ^ 10 := by
    dsimp only [SB]
    unfold z2SubBits slabScale
    rw [Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm 10]
    ring
  have hR_le : #R ≤ SB := (hR_sub.trans hfac_le).trans hSB_eq.symm.le
  rw [Finset.sum_congr rfl hp, Finset.sum_const, nsmul_eq_mul, mul_one_div,
    div_le_one (Nat.cast_pos.mpr (Nat.two_pow_pos _))]
  exact_mod_cast hR_le

private theorem z2_good_cond_expect_le {Bot₂₄ : Type*} [Fintype Bot₂₄] {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (Z₂ : Finset (Fin U)) (x : Fin U) (facFn : Fin U → ℕ)
    (hfac_le : #{u ∈ Z₂ | facFn u = facFn x} ≤ 4 * (slabScale n_max) ^ 10)
    (W₂₄ : Finset (Fin (2 ^ SuccinctWhp.w0Whp U)))
    (htoW : ∀ u ∈ insert x Z₂, toW0 u ∈ W₂₄)
    (H : Bot₂₄ → W₂₄ → Fin (2 ^ z2SubBits n_max))
    (hh_ind : IsKWiseIndependentHash (kIndepKick n_max) H) :
    𝔼 t2 : Bot₂₄, (((#{u ∈ (insert x Z₂).attach | facFn u.val = facFn x ∧
      (H t2 ⟨toW0 u.val, htoW u.val u.property⟩).val =
      (H t2 ⟨toW0 x, htoW x (Finset.mem_insert_self x Z₂)⟩).val} : ℕ) : ℝ) ^ 4) ≤ 52 := by
  classical
  let SB := 2 ^ z2SubBits n_max
  let x₀ : W₂₄ := ⟨toW0 x, htoW x (Finset.mem_insert_self x Z₂)⟩
  let Z_fac := Z₂.erase x |>.filter fun u => facFn u = facFn x
  let emb : Z_fac → {z : W₂₄ // z ≠ x₀} := fun u =>
    ⟨⟨toW0 u.val, htoW u.val (Finset.mem_insert_of_mem
        (Finset.mem_erase.mp (Finset.mem_filter.mp u.property).1).2)⟩,
      fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp u.property).1).1
        (Fin.ext (congrArg (fun z => z.val.val) h))⟩
  let R : Finset {z : W₂₄ // z ≠ x₀} := Z_fac.attach.image emb
  have hR_sub : #R ≤ #{u ∈ Z₂ | facFn u = facFn x} := by
    calc #R ≤ #Z_fac.attach := Finset.card_image_le
      _ = #Z_fac := Finset.card_attach
      _ ≤ #{u ∈ Z₂ | facFn u = facFn x} := Finset.card_le_card fun u hu => by
            obtain ⟨he, hf⟩ := Finset.mem_filter.mp hu
            exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp he).2, hf⟩
  have hk_ge : 4 + 1 ≤ kIndepKick n_max := by
    have := one_le_mConc c n_max
    have := mConc_mul_le_kIndepKick hth
    have : 1 ≤ (slabScale n_max) ^ 6 := one_le_pow₀ (slabScale_pos n_max)
    nlinarith
  have hfib := expect_bucket_fourth_pow_fib_le (hh_ind.mono hk_ge) le_rfl x₀ R
    (fun (y₀ : Fin SB) (_ : {z : W₂₄ // z ≠ x₀}) (y : Fin SB) => y = y₀)
    (fun y₀ => z2_good_hmean Z₂ x facFn hfac_le W₂₄ x₀ R hR_sub y₀)
  refine (Finset.expect_le_expect fun t2 _ => ?_).trans (hfib.trans_eq (by norm_num))
  have hle := z2_good_card_le Z₂ x facFn W₂₄ htoW Z_fac rfl emb (fun _ => rfl) (H t2)
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hle) 4

private theorem z2BucketOf_eq_imp_fac_and_sub {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (θ : KickSeedPrefix c U n_max 32) (u x : Fin U)
    (hb : z2BucketOf c U n_max θ u = z2BucketOf c U n_max θ x) :
    (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ x).fac ∧
      (z2HashOf c U n_max θ u &&& (2 ^ z2SubBits n_max - 1)) =
      (z2HashOf c U n_max θ x &&& (2 ^ z2SubBits n_max - 1)) := by
  have hfac_u := (valid_encodeKey hth θ u).1
  have hfac_x := (valid_encodeKey hth θ x).1
  have hpack_lt (v : Fin U) :
      (encodeKey c U n_max θ v).fac |||
        ((z2HashOf c U n_max θ v &&& (2 ^ z2SubBits n_max - 1)) <<< SuccinctWhp.bWhp n_max) <
        numZ2Buckets n_max := by
    have hf : (encodeKey c U n_max θ v).fac < 2 ^ SuccinctWhp.bWhp n_max :=
      (valid_encodeKey hth θ v).1
    have hsb := Nat.and_two_pow_sub_one_lt (z2HashOf c U n_max θ v) (z2SubBits n_max)
    have hmul : numZ2Buckets n_max = 2 ^ SuccinctWhp.bWhp n_max * 2 ^ z2SubBits n_max := by
      rw [numZ2Buckets, ← Nat.pow_add, facBits_add_z2SubBits_eq hth]
    rw [Nat.or_shiftLeft_eq_add_mul hf, hmul]
    nlinarith
  have hb_eq : (encodeKey c U n_max θ u).fac |||
        ((z2HashOf c U n_max θ u &&& (2 ^ z2SubBits n_max - 1)) <<< SuccinctWhp.bWhp n_max) =
      (encodeKey c U n_max θ x).fac |||
        ((z2HashOf c U n_max θ x &&& (2 ^ z2SubBits n_max - 1)) <<< SuccinctWhp.bWhp n_max) := by
    simpa only [z2BucketOf, Fin.ext_iff, Nat.mod_eq_of_lt (hpack_lt u),
      Nat.mod_eq_of_lt (hpack_lt x)] using hb
  exact or_shift_inj hfac_u hfac_x hb_eq

private theorem z2_evalSalted_mask_eq {c U n_max : ℕ}
    (hs3 : 3 < 2 ^ SuccinctWhp.bCharWhp n_max)
    (hsub_le_b : z2SubBits n_max ≤ SuccinctWhp.bCharWhp n_max)
    (θ₀ : KickSeedPrefix c U n_max 32)
    (α : Fin (2 ^ (SuccinctWhp.w0Whp U - 1)))
    (t1 : DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max))
    (t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max))
    (v : Fin U) :
    (BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (α, (t1, t2))
      (⟨3, hs3⟩, toW0 v)).val &&& (2 ^ z2SubBits n_max - 1) =
      z2HashOf c U n_max (Function.update θ₀ 24 (α, (t1, t2))) v &&& (2 ^ z2SubBits n_max - 1) := by
  dsimp only [z2HashOf, evalSingleSeed]
  rw [Function.update_self,
    (Fin.ext (Nat.mod_eq_of_lt hs3) : (⟨3 % 2 ^ SuccinctWhp.bCharWhp n_max,
      Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin _) = ⟨3, hs3⟩),
    (Fin.ext (Nat.mod_eq_of_lt (toW0 v).isLt) :
      (⟨v.val % 2 ^ SuccinctWhp.w0Whp U, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin _) =
        toW0 v)]
  simp_rw [Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hsub_le_b)]

private theorem z2_card_le_of_seed24 {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hs3 : 3 < 2 ^ SuccinctWhp.bCharWhp n_max)
    (hsub_le_b : z2SubBits n_max ≤ SuccinctWhp.bCharWhp n_max)
    (Z2Of : KickSeedPrefix c U n_max 32 → Finset (Fin U))
    (hZ2_24 : ∀ θ sd, Z2Of (Function.update θ 24 sd) = Z2Of θ)
    (xOf : KickSeedPrefix c U n_max 32 → Fin U)
    (hx_24 : ∀ θ sd, xOf (Function.update θ 24 sd) = xOf θ)
    (θ₀ : KickSeedPrefix c U n_max 32)
    (α : Fin (2 ^ (SuccinctWhp.w0Whp U - 1)))
    (t1 : DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max))
    (t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max)) :
    let θ := Function.update θ₀ 24 (α, (t1, t2))
    let Z₂ := Z2Of θ₀
    let x := xOf θ₀
    #{u ∈ insert (xOf θ) (Z2Of θ) | z2BucketOf c U n_max θ u = z2BucketOf c U n_max θ (xOf θ)} ≤
      #{u ∈ (insert x Z₂).attach | (encodeKey c U n_max θ₀ u.val).fac =
          (encodeKey c U n_max θ₀ x).fac ∧
        ((BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (α, (t1, t2))
          (⟨3, hs3⟩, toW0 u.val)).val &&& (2 ^ z2SubBits n_max - 1)) =
        ((BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (α, (t1, t2))
          (⟨3, hs3⟩, toW0 x)).val &&& (2 ^ z2SubBits n_max - 1))} := by
  classical
  intro θ Z₂ x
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
        hu_mem.2.trans (congrArg (z2BucketOf c U n_max θ) (hx_24 θ₀ _))
      obtain ⟨hf, hsub⟩ := z2BucketOf_eq_imp_fac_and_sub hth θ u.val x hb
      dsimp only [θ] at hf
      rw [encodeKey_update_eq (j := 24) (by decide) θ₀ _ u.val,
        encodeKey_update_eq (j := 24) (by decide) θ₀ _ x] at hf
      refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hf, ?_⟩
      rw [z2_evalSalted_mask_eq hs3 hsub_le_b θ₀ α t1 t2 u.val,
        z2_evalSalted_mask_eq hs3 hsub_le_b θ₀ α t1 t2 x]
      exact hsub)
    (fun _ _ _ _ h => Subtype.ext (congrArg (fun q => q.val) h))

private theorem z2_fiber_seed24_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (Z2Of : KickSeedPrefix c U n_max 32 → Finset (Fin U)) (hZ2 : ∀ θ, #(Z2Of θ) ≤ 2 * n_max)
    (hZ2_24 : ∀ θ sd, Z2Of (Function.update θ 24 sd) = Z2Of θ)
    (xOf : KickSeedPrefix c U n_max 32 → Fin U)
    (hx_24 : ∀ θ sd, xOf (Function.update θ 24 sd) = xOf θ)
    (θ₀ : KickSeedPrefix c U n_max 32)
    (hfac : #{u ∈ Z2Of θ₀ | (encodeKey c U n_max θ₀ u).fac =
      (encodeKey c U n_max θ₀ (xOf θ₀)).fac} ≤ 4 * (slabScale n_max) ^ 10) :
    (𝔼 s24 : SingleKickSeed c U n_max,
      (let θ := Function.update θ₀ 24 s24
       let x := xOf θ
       let B := {u ∈ insert x (Z2Of θ) | z2BucketOf c U n_max θ u = z2BucketOf c U n_max θ x}
       if #{u ∈ Z2Of θ | (encodeKey c U n_max θ u).fac = (encodeKey c U n_max θ x).fac} ≤
            4 * (slabScale n_max) ^ 10 ∧ 2 ≤ #B ∧ #B ≤ z2CapKick c n_max then
         3 * (#B : ℝ) ^ 4 else 0)) ≤ 160 := by
  classical
  obtain ⟨hs3, hsub_le_b⟩ := z2_seed_bits_cond hth
  let Z₂ := Z2Of θ₀
  let x := xOf θ₀
  let W₂₄ := (insert x Z₂).image (toW0 (U := U))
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
  have hh_sub := hh_raw.maskLowBits hsub_le_b
  have htoW : ∀ u ∈ insert x Z₂, toW0 u ∈ W₂₄ := fun u hu => Finset.mem_image_of_mem _ hu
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
    (hZ2_24 : ∀ θ sd, Z2Of (Function.update θ 24 sd) = Z2Of θ)
    (hZ2_26 : ∀ θ sd, Z2Of (Function.update θ 26 sd) = Z2Of θ)
    (xOf : KickSeedPrefix c U n_max 32 → Fin U)
    (hx_24 : ∀ θ sd, xOf (Function.update θ 24 sd) = xOf θ)
    (hx_26 : ∀ θ sd, xOf (Function.update θ 26 sd) = xOf θ) :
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
  have hB_inv : ∀ θ sd, BOf (Function.update θ 26 sd) = BOf θ := fun θ sd => by
    ext u
    simp only [BOf, Finset.mem_filter, Finset.mem_insert, hZ2_26 θ sd, hx_26 θ sd,
      z2BucketOf_update_eq (by decide : (26 : Fin 32) ≠ 0) (by decide : (26 : Fin 32) ≠ 24)
        θ sd]
  have hC_inv : ∀ θ sd, Cond (Function.update θ 26 sd) ↔ Cond θ := fun θ sd => by
    simp only [Cond, hB_inv θ sd, hZ2_26 θ sd, hx_26 θ sd,
      encodeKey_update_eq (j := 26) (by decide) θ sd]
  refine (expect_salt_factor_out hth 26 BOf Cond hB_inv hC_inv fun θ h => h.2).trans ?_
  refine expect_split_seedAt 24 _ fun θ₀ => ?_
  by_cases hfac : #{u ∈ Z2Of θ₀ | (encodeKey c U n_max θ₀ u).fac =
      (encodeKey c U n_max θ₀ (xOf θ₀)).fac} ≤ 4 * (slabScale n_max) ^ 10
  · exact z2_fiber_seed24_le hth Z2Of hZ2 hZ2_24 xOf hx_24 θ₀ hfac
  · have hnf : ∀ s24 : SingleKickSeed c U n_max, ¬ Cond (Function.update θ₀ 24 s24) := by
      intro s24 ⟨hc_le, _⟩
      apply hfac
      rw [hZ2_24 θ₀ s24, hx_24 θ₀ s24] at hc_le
      refine (le_of_eq (congrArg Finset.card (Finset.filter_congr fun u _ => ?_))).trans hc_le
      simp only [encodeKey_update_eq (j := 24) (by decide) θ₀ s24]
    exact (expect_ite_eq_zero_of_false _ hnf).le.trans (by norm_num)

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
