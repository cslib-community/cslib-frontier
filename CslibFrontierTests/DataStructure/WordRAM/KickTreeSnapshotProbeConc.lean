/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.EpochTraj
import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SnapshotProbeConc

/-!
# Concrete Unit Tests for `KickTree.SnapshotProbeConc`

Plain `import` tests covering both universe regimes for `toOuterMeasure_snapshotProbeSum_gt_le`:
1. Small-universe (`U = 2 < kickThreshold 0`, `keyBits 2` below the concentration cutoff)
   routed single-key (`0 : Fin 2`) check with an explicitly non-empty routed cubby witnessed via
   `valid_encodeKey`.
2. Large-universe (`U = 2 ^ (bWhp n_max + cubbyExp n_max + 3 * logLogFactor n_max + 1)`,
   explicitly meeting the `FeistelQuotient.keyBits U` concentration cutoff) checks of
   `toOuterMeasure_snapshotProbeSum_gt_le`:
   * single-key routed (`0 : Fin U`) check over `singleKeyOps`, `cubbyPairOfSeeds01`, and
     `encodeKey_cubbyPair_eq_cubbyPairOfSeeds01`;
   * multi-cubby nonempty-snapshot (`multiCubbyAOf` across two distinct cubbies `fc0 ≠ fc2`,
     plus nonempty `multiCubbySOf` at `zeroKickSeed`) check exercising multiple active cubbies
     and non-empty `SOf`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DataStructure.WordRAM.KickTreeSnapshotProbeConc

open Cslib.DataStructure
open Cslib.DataStructure.BallsToSlots
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM.KickTree
open Cslib.Probability
open Finset
open scoped BigOperators ENNReal

private def singleKeyOps (U : ℕ) [NeZero U] (s0 s1 : SingleKickSeed 0 U (kickThreshold 0))
    (fc : Fin (SuccinctWhp.numBucketsWhp (kickThreshold 0)) ×
      Fin (cubbiesPerFac (kickThreshold 0))) :
    List (BallsToSlots.Op (Fin U)) :=
  if cubbyPairOfSeeds01 (bkt_hs5 (c := 0) le_rfl) s0 s1 0 = (fc.1.val, fc.2.val) then
    [.insert 0]
  else []

private theorem validOpSeq_singleKeyOps {U : ℕ} [NeZero U] s0 s1 fc :
    BallsToSlots.ValidOpSeq (cubbySize (kickThreshold 0)) (singleKeyOps U s0 s1 fc) := by
  dsimp only [singleKeyOps]
  split_ifs
  · exact ⟨Or.inl (Nat.two_pow_pos (cubbyExp (kickThreshold 0))), trivial⟩
  · trivial

private theorem singleKeyOps_selected {U : ℕ} [NeZero U]
    (s0 s1 : SingleKickSeed 0 U (kickThreshold 0)) :
    ∃ fc, singleKeyOps U s0 s1 fc = [.insert 0] := by
  let θ : KickSeedPrefix 0 U (kickThreshold 0) 32 := fun i => if i.val = 0 then s0 else s1
  have hv := valid_encodeKey (c := 0) (U := U) (n_max := kickThreshold 0) le_rfl θ 0
  let fc : Fin (SuccinctWhp.numBucketsWhp (kickThreshold 0)) ×
      Fin (cubbiesPerFac (kickThreshold 0)) :=
    (⟨(encodeKey 0 U (kickThreshold 0) θ 0).fac, hv.1⟩,
     ⟨(encodeKey 0 U (kickThreshold 0) θ 0).cLocal, hv.2.1⟩)
  refine ⟨fc, ?_⟩
  have heq := encodeKey_cubbyPair_eq_cubbyPairOfSeeds01 (c := 0) (U := U)
    (n_max := kickThreshold 0) le_rfl (bkt_hs5 (c := 0) le_rfl) θ 0
  have h0 : θ 0 = s0 := rfl
  have h1 : θ 1 = s1 := rfl
  rw [h0, h1] at heq
  dsimp only [singleKeyOps]
  exact ite_eq_left_iff.mpr fun hne => False.elim (hne heq.symm)

private theorem singleKeyOps_cubby {U : ℕ} [NeZero U] :
    ∀ s0 s1 fc, ∀ u ∈ BallsToSlots.opsBalls (singleKeyOps U s0 s1 fc),
      ∀ θ : KickSeedPrefix 0 U (kickThreshold 0) 32, θ 0 = s0 → θ 1 = s1 →
        (encodeKey 0 U (kickThreshold 0) θ u).fac = fc.1.val ∧
          (encodeKey 0 U (kickThreshold 0) θ u).cLocal = fc.2.val := by
  intro s0 s1 fc u hu θ h0 h1
  dsimp only [singleKeyOps] at hu
  split_ifs at hu with hpair
  · have hu0 : u = 0 := by simpa [opsBalls] using hu
    subst hu0
    have heq := encodeKey_cubbyPair_eq_cubbyPairOfSeeds01 (c := 0) (U := U)
      (n_max := kickThreshold 0) le_rfl (bkt_hs5 (c := 0) le_rfl) θ 0
    rw [h0, h1, hpair] at heq
    exact Prod.mk.inj heq
  · simp [opsBalls] at hu

private theorem snapshotProbeSum_singleKey_gt_le (U : ℕ) [NeZero U] :
    let c := 0
    let k := 2
    let n_max := kickThreshold c
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ : KickSeedPrefix c U n_max 32 |
        1300 * n_max * max (Nat.iterLog (k + 1) n_max) 1 <
          ∑ fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max),
            let h := cubbyKickHash c U k n_max θ
            ∑ x ∈ (BallsToSlots.activeSet (singleKeyOps U (θ 0) (θ 1) fc)).attach,
              (cubbyKickParams k n_max).snapshotProbeBound h ∅ x.val} ≤
      1 / (16 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  have hn64 : 64 ≤ kickThreshold 0 := by
    have hbm := le_bMinKick 0
    exact (by decide : 64 ≤ 2 ^ 6).trans
      ((Nat.pow_le_pow_right two_pos (by omega : 6 ≤ bMinKick 0)).trans le_rfl)
  exact toOuterMeasure_snapshotProbeSum_gt_le (c := 0) (U := U) (k := 2) le_rfl
    (fun s0 s1 fc => BallsToSlots.activeSet (singleKeyOps U s0 s1 fc))
    (fun _ _ _ _ => ∅)
    (fun s0 s1 fc => BallsToSlots.card_activeSet_le (validOpSeq_singleKeyOps s0 s1 fc))
    (fun _ _ _ x => ⟨Finset.notMem_empty x.val, by simp [cubbySize]⟩)
    (fun s0 s1 fc x u hu => by
      rcases Finset.mem_insert.mp hu with rfl | hu0
      · exact singleKeyOps_cubby s0 s1 fc x.val
          (BallsToSlots.activeSet_subset_opsBalls _ x.property)
      · exact False.elim (Finset.notMem_empty _ hu0))
    fun s0 s1 => by
      have hsub :
          (Finset.univ.biUnion fun fc =>
            (BallsToSlots.activeSet (singleKeyOps U s0 s1 fc)).attach.biUnion fun x =>
              insert x.val (∅ : Finset (Fin U))) ⊆
          ({0} : Finset (Fin U)) := by
        refine Finset.biUnion_subset.mpr fun fc _ => Finset.biUnion_subset.mpr fun x _ => ?_
        have hx_b := BallsToSlots.activeSet_subset_opsBalls _ x.property
        have hballs : BallsToSlots.opsBalls (singleKeyOps U s0 s1 fc) ⊆ ({0} : Finset (Fin U)) := by
          dsimp only [singleKeyOps]
          split_ifs <;> simp [opsBalls]
        exact Finset.insert_subset_iff.mpr ⟨hballs hx_b, Finset.empty_subset _⟩
      exact (Finset.card_le_card hsub).trans
        ((Finset.card_singleton (0 : Fin U)).le.trans (by omega))

/-- Small-universe (`U = 2 < kickThreshold 0`) routed single-key (`0 : Fin 2`) check of
`toOuterMeasure_snapshotProbeSum_gt_le` with an explicitly non-empty selected cubby. -/
private theorem test_toOuterMeasure_snapshotProbeSum_gt_le_small :
    let c := 0
    let U := 2
    let k := 2
    let n_max := kickThreshold c
    U < n_max ∧
      FeistelQuotient.keyBits U <
        SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ∧
      ∃ opsOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max →
          Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) →
          List (BallsToSlots.Op (Fin U)),
        (∀ s0 s1, ∃ fc, opsOf s0 s1 fc = [.insert 0]) ∧
        (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
          {θ : KickSeedPrefix c U n_max 32 |
            1300 * n_max * max (Nat.iterLog (k + 1) n_max) 1 <
              ∑ fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max),
                let h := cubbyKickHash c U k n_max θ
                ∑ x ∈ (BallsToSlots.activeSet (opsOf (θ 0) (θ 1) fc)).attach,
                  (cubbyKickParams k n_max).snapshotProbeBound h ∅ x.val} ≤
          1 / (16 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  intro c U k n_max
  have hn64 : 64 ≤ n_max := by
    have hbm := le_bMinKick c
    exact (by decide : 64 ≤ 2 ^ 6).trans
      ((Nat.pow_le_pow_right two_pos (by omega : 6 ≤ bMinKick c)).trans le_rfl)
  have hlt_cut : FeistelQuotient.keyBits U <
      SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 := by
    have hlog := log_ge_big_of_kickThreshold (c := c) (n_max := n_max) le_rfl
    have h1 : 2 ^ 64 < Nat.log 2 n_max :=
      lt_of_lt_of_le (by norm_num : 2 ^ 64 < 64000000000000000000) hlog
    have h2 : 2 ^ 64 < Nat.clog 2 (max n_max 4) :=
      h1.trans_le ((Nat.log_mono_right ((le_max_left n_max 4).trans
        (Nat.le_pow_clog Nat.one_lt_two _))).trans_eq (Nat.log_pow Nat.one_lt_two _))
    have hll : 65 ≤ Dynamic.logLogFactor n_max :=
      (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr h2
    have hkey : FeistelQuotient.keyBits U = 1 := by decide
    omega
  exact ⟨by omega, hlt_cut, singleKeyOps U, singleKeyOps_selected,
    snapshotProbeSum_singleKey_gt_le U⟩

/-- Large-universe (`U = 2 ^ (bWhp n_max + cubbyExp n_max + 3 * logLogFactor n_max + 1)`)
routed single-key (`0 : Fin U`) check of `toOuterMeasure_snapshotProbeSum_gt_le` meeting the
`FeistelQuotient.keyBits U` concentration cutoff. -/
private theorem test_toOuterMeasure_snapshotProbeSum_gt_le_routed :
    let c := 0
    let k := 2
    let n_max := kickThreshold c
    let U := 2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max +
      3 * Dynamic.logLogFactor n_max + 1)
    letI : NeZero U := ⟨(Nat.two_pow_pos _).ne'⟩
    SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ≤
        FeistelQuotient.keyBits U ∧
      ∃ opsOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max →
          Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) →
          List (BallsToSlots.Op (Fin U)),
        (∀ s0 s1, ∃ fc, opsOf s0 s1 fc = [.insert 0]) ∧
        (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
          {θ : KickSeedPrefix c U n_max 32 |
            1300 * n_max * max (Nat.iterLog (k + 1) n_max) 1 <
              ∑ fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max),
                let h := cubbyKickHash c U k n_max θ
                ∑ x ∈ (BallsToSlots.activeSet (opsOf (θ 0) (θ 1) fc)).attach,
                  (cubbyKickParams k n_max).snapshotProbeBound h ∅ x.val} ≤
          1 / (16 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  intro c k n_max U
  have : NeZero U := ⟨(Nat.two_pow_pos _).ne'⟩
  have hcut : SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ≤
      FeistelQuotient.keyBits U := by
    rw [FeistelQuotient.keyBits, show U = 2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max +
      3 * Dynamic.logLogFactor n_max + 1) from rfl, Nat.clog_pow _ _ Nat.one_lt_two]
  exact ⟨hcut, singleKeyOps U, singleKeyOps_selected, snapshotProbeSum_singleKey_gt_le U⟩

private def zeroKickSeed {U : ℕ} : SingleKickSeed 0 U (kickThreshold 0) :=
  (⟨0, Nat.two_pow_pos _⟩, fun _ _ _ => ⟨0, Nat.two_pow_pos _⟩, fun _ _ => ⟨0, Nat.two_pow_pos _⟩)

private theorem evalSalted_zeroKickSeed {U : ℕ}
    (p : Fin (2 ^ SuccinctWhp.bCharWhp (kickThreshold 0)) × Fin (2 ^ SuccinctWhp.w0Whp U)) :
    (Cslib.DataStructure.HashFamily.WordRAM.BitPackedDoubleTabulation.evalSalted
      (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick 0 (kickThreshold 0)) (cTabKick 0) (dTabKick 0)
      (SuccinctWhp.bCharWhp (kickThreshold 0)) (SuccinctWhp.bCharWhp (kickThreshold 0))
      (2 ^ SuccinctWhp.bCharWhp (kickThreshold 0)) zeroKickSeed p).val = 0 := by
  let M := SuccinctWhp.bCharWhp (kickThreshold 0)
  have h0 : Cslib.BitString.equivFin M (0 : Cslib.BitString M) = ⟨0, Nat.two_pow_pos M⟩ :=
    Fin.ext (Cslib.BitString.val_equivFin_false M)
  have hsymm : (Cslib.BitString.equivFin M).symm ⟨0, Nat.two_pow_pos M⟩ = 0 := by
    rw [← h0, Equiv.symm_apply_apply]
  change (Cslib.BitString.equivFin M (∑ _ : Fin (dTabKick 0),
    (Cslib.BitString.equivFin M).symm ⟨0, Nat.two_pow_pos M⟩)).val = 0
  rw [Finset.sum_congr rfl (fun _ _ => hsymm), Finset.sum_const_zero]
  exact Cslib.BitString.val_equivFin_false M

private theorem facOfSeed0_zeroKickSeed {U : ℕ} [NeZero U]
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp (kickThreshold 0)) (u : Fin U) :
    facOfSeed0 hs5 (zeroKickSeed (U := U)) u =
      u.val &&& (2 ^ SuccinctWhp.bWhp (kickThreshold 0) - 1) := by
  have hb : 0 < SuccinctWhp.bCharWhp (kickThreshold 0) := by
    by_contra hle
    have hb0 : SuccinctWhp.bCharWhp (kickThreshold 0) = 0 := by omega
    rw [hb0, pow_zero] at hs5
    omega
  have hev : (Cslib.DataStructure.HashFamily.WordRAM.MultiLimbDoubleTabulation.evalMultiLimb
      (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick 0 (kickThreshold 0)) (cTabKick 0) (dTabKick 0)
      (SuccinctWhp.bCharWhp (kickThreshold 0)) 0 5 (SuccinctWhp.bWhp (kickThreshold 0))
      (by simpa only [Nat.zero_add] using hs5) zeroKickSeed
      ⟨u.val >>> SuccinctWhp.bWhp (kickThreshold 0) % 2 ^ SuccinctWhp.w0Whp U,
        Nat.mod_lt _ (Nat.two_pow_pos _)⟩).val = 0 := by
    refine Nat.eq_of_testBit_eq fun idx => ?_
    rw [Nat.zero_testBit]
    by_cases hidx : idx < SuccinctWhp.bWhp (kickThreshold 0)
    · rw [Cslib.DataStructure.HashFamily.WordRAM.MultiLimbDoubleTabulation.testBit_evalMultiLimb
        hb _ _ hidx]
      split_ifs
      · rw [evalSalted_zeroKickSeed]
        exact Nat.zero_testBit _
      · rfl
    · exact Nat.testBit_eq_false_of_lt
        ((Fin.isLt _).trans_le (Nat.pow_le_pow_right two_pos (not_lt.mp hidx)))
  unfold facOfSeed0
  rw [hev, Nat.xor_zero]

private theorem cLoc01Seed_zeroKickSeed {U : ℕ} [NeZero U]
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp (kickThreshold 0)) (u : Fin U) :
    cLoc01Seed hs5 (zeroKickSeed (U := U)) zeroKickSeed u =
      ((u.val >>> SuccinctWhp.bWhp (kickThreshold 0)) &&& (cubbySize (kickThreshold 0) - 1)) %
        cubbiesPerFac (kickThreshold 0) := by
  unfold cLoc01Seed
  dsimp only
  rw [evalSalted_zeroKickSeed, Nat.zero_mod, Nat.add_zero]

private def multiCubbyAOf (U : ℕ) [NeZero U] (u₀ u₂ : Fin U)
    (s0 s1 : SingleKickSeed 0 U (kickThreshold 0))
    (fc : Fin (SuccinctWhp.numBucketsWhp (kickThreshold 0)) ×
      Fin (cubbiesPerFac (kickThreshold 0))) : Finset (Fin U) :=
  ({u₀, u₂} : Finset (Fin U)).filter fun u =>
    cubbyPairOfSeeds01 (bkt_hs5 (c := 0) le_rfl) s0 s1 u = (fc.1.val, fc.2.val)

private def multiCubbySOf (U : ℕ) [NeZero U] (u₀ u₁ u₂ : Fin U)
    (s0 s1 : SingleKickSeed 0 U (kickThreshold 0))
    (fc : Fin (SuccinctWhp.numBucketsWhp (kickThreshold 0)) ×
      Fin (cubbiesPerFac (kickThreshold 0)))
    (x : multiCubbyAOf U u₀ u₂ s0 s1 fc) : Finset (Fin U) :=
  if x.val = u₀ ∧
      cubbyPairOfSeeds01 (bkt_hs5 (c := 0) le_rfl) s0 s1 u₁ = (fc.1.val, fc.2.val) then
    {u₁}
  else ∅

private theorem multiCubby_snapshotProbeSum_gt_le (U : ℕ) [NeZero U] (u₀ u₁ u₂ : Fin U)
    (hne01 : u₀ ≠ u₁) :
    let c := 0
    let k := 2
    let n_max := kickThreshold c
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ : KickSeedPrefix c U n_max 32 |
        1300 * n_max * max (Nat.iterLog (k + 1) n_max) 1 <
          ∑ fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max),
            let h := cubbyKickHash c U k n_max θ
            ∑ x ∈ (multiCubbyAOf U u₀ u₂ (θ 0) (θ 1) fc).attach,
              (cubbyKickParams k n_max).snapshotProbeBound h
                (multiCubbySOf U u₀ u₁ u₂ (θ 0) (θ 1) fc x) x.val} ≤
      1 / (16 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  intro c k n_max
  have hn64 : 64 ≤ n_max := by
    have hbm := le_bMinKick 0
    exact (by decide : 64 ≤ 2 ^ 6).trans
      ((Nat.pow_le_pow_right two_pos (by omega : 6 ≤ bMinKick 0)).trans le_rfl)
  have hcs64 : 64 ≤ cubbySize n_max := by
    unfold cubbySize cubbyExp
    have h1 := Dynamic.one_le_logLogFactor n_max
    exact (by decide : 64 ≤ 2 ^ 6).trans (Nat.pow_le_pow_right two_pos (by omega))
  refine toOuterMeasure_snapshotProbeSum_gt_le (c := 0) (U := U) (k := 2) le_rfl
    (multiCubbyAOf U u₀ u₂) (multiCubbySOf U u₀ u₁ u₂) ?_ ?_ ?_ ?_
  · intro s0 s1 fc
    exact (Finset.card_filter_le _ _).trans
      (Finset.card_le_two.trans ((by decide : 2 ≤ 64).trans hcs64))
  · intro s0 s1 fc x
    dsimp only [multiCubbySOf]
    split_ifs with h
    · refine ⟨by simpa [h.1] using hne01, ?_⟩
      rw [Finset.card_singleton]
      exact (by decide : 1 < 64).trans_le hcs64
    · refine ⟨Finset.notMem_empty _, ?_⟩
      rw [Finset.card_empty]
      exact (by decide : 0 < 64).trans_le hcs64
  · intro s0 s1 fc x u hu θ h0 h1
    have hmemA : x.val ∈ multiCubbyAOf U u₀ u₂ s0 s1 fc := x.property
    have hpair : cubbyPairOfSeeds01 (bkt_hs5 (c := 0) le_rfl) s0 s1 u = (fc.1.val, fc.2.val) := by
      rcases Finset.mem_insert.mp hu with rfl | huS
      · exact (Finset.mem_filter.mp hmemA).2
      · dsimp only [multiCubbySOf] at huS
        split_ifs at huS with hcond
        · rw [Finset.mem_singleton.mp huS]
          exact hcond.2
        · cases Finset.notMem_empty _ huS
    have heq := encodeKey_cubbyPair_eq_cubbyPairOfSeeds01 (c := 0) (U := U)
      (n_max := n_max) le_rfl (bkt_hs5 (c := 0) le_rfl) θ u
    rw [h0, h1, hpair] at heq
    exact Prod.mk.inj heq
  · intro s0 s1
    have hsub :
        (Finset.univ.biUnion fun fc => (multiCubbyAOf U u₀ u₂ s0 s1 fc).attach.biUnion fun x =>
          insert x.val (multiCubbySOf U u₀ u₁ u₂ s0 s1 fc x)) ⊆
        ({u₀, u₁, u₂} : Finset (Fin U)) := by
      intro u hu
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_attach, true_and,
        Subtype.exists] at hu
      rcases hu with ⟨fc, x, hx, hu⟩
      have hx02 : x ∈ ({u₀, u₂} : Finset (Fin U)) := (Finset.mem_filter.mp hx).1
      rcases Finset.mem_insert.mp hu with rfl | huS
      · rcases Finset.mem_insert.mp hx02 with rfl | hx2
        · simp
        · simp [Finset.mem_singleton.mp hx2]
      · dsimp only [multiCubbySOf] at huS
        split_ifs at huS
        · simp [Finset.mem_singleton.mp huS]
        · cases Finset.notMem_empty _ huS
    refine (Finset.card_le_card hsub).trans ?_
    have h3 : ({u₀, u₁, u₂} : Finset (Fin U)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
    exact h3.trans ((by decide : 3 ≤ 8 * 64).trans (Nat.mul_le_mul_left 8 hn64))

private theorem cubbyPair_zeroKickSeed_three_keys (U : ℕ) [NeZero U]
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp (kickThreshold 0))
    (hb_ge1 : 1 ≤ SuccinctWhp.bWhp (kickThreshold 0))
    (u₀ u₁ u₂ : Fin U) (hu0 : u₀ = 0)
    (hu1 : u₁.val = 2 ^ (SuccinctWhp.bWhp (kickThreshold 0) + cubbyExp (kickThreshold 0)))
    (hu2 : u₂.val = 1) :
    cubbyPairOfSeeds01 hs5 zeroKickSeed zeroKickSeed u₀ = (0, 0) ∧
    cubbyPairOfSeeds01 hs5 zeroKickSeed zeroKickSeed u₁ = (0, 0) ∧
    cubbyPairOfSeeds01 hs5 zeroKickSeed zeroKickSeed u₂ = (1, 0) := by
  let n_max := kickThreshold 0
  have hp0 : cubbyPairOfSeeds01 hs5 zeroKickSeed zeroKickSeed u₀ = (0, 0) := by
    rw [cubbyPairOfSeeds01, facOfSeed0_zeroKickSeed, cLoc01Seed_zeroKickSeed, hu0]
    simp
  have hp1 : cubbyPairOfSeeds01 hs5 zeroKickSeed zeroKickSeed u₁ = (0, 0) := by
    rw [cubbyPairOfSeeds01, facOfSeed0_zeroKickSeed, cLoc01Seed_zeroKickSeed, hu1]
    have hfac1 : 2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max) &&&
        (2 ^ SuccinctWhp.bWhp n_max - 1) = 0 := by
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.pow_add, Nat.mul_mod_right]
    have hcl1 : ((2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max) >>> SuccinctWhp.bWhp n_max) &&&
        (cubbySize n_max - 1)) % cubbiesPerFac n_max = 0 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_add, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
      change (2 ^ cubbyExp n_max &&& (2 ^ cubbyExp n_max - 1)) % cubbiesPerFac n_max = 0
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self, Nat.zero_mod]
    rw [hfac1, hcl1]
  have hp2 : cubbyPairOfSeeds01 hs5 zeroKickSeed zeroKickSeed u₂ = (1, 0) := by
    rw [cubbyPairOfSeeds01, facOfSeed0_zeroKickSeed, cLoc01Seed_zeroKickSeed, hu2]
    have h1lt : 1 < 2 ^ SuccinctWhp.bWhp n_max :=
      (by decide : 1 < 2 ^ 1).trans_le (Nat.pow_le_pow_right two_pos hb_ge1)
    have hfac2 : 1 &&& (2 ^ SuccinctWhp.bWhp n_max - 1) = 1 := by
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h1lt]
    have hcl2 : ((1 >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) %
        cubbiesPerFac n_max = 0 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h1lt]
      simp
    rw [hfac2, hcl2]
  exact ⟨hp0, hp1, hp2⟩

/-- Large-universe multi-cubby nonempty-snapshot check of `toOuterMeasure_snapshotProbeSum_gt_le`:
for `U = 2 ^ (bWhp n_max + cubbyExp n_max + 3 * logLogFactor n_max + 1)` and keys `u₀ = 0`,
`u₁ = 2 ^ (bWhp n_max + cubbyExp n_max)`, `u₂ = 1`, `multiCubbyAOf` populates two distinct cubbies
`fc0 ≠ fc2` and `multiCubbySOf` is nonempty at `zeroKickSeed`. -/
private theorem test_toOuterMeasure_snapshotProbeSum_gt_le_multiCubby :
    let c := 0
    let k := 2
    let n_max := kickThreshold c
    let U := 2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max +
      3 * Dynamic.logLogFactor n_max + 1)
    letI : NeZero U := ⟨(Nat.two_pow_pos _).ne'⟩
    ∃ (u₀ u₁ u₂ : Fin U),
      (∃ fc0 fc2, fc0 ≠ fc2 ∧ u₀ ∈ multiCubbyAOf U u₀ u₂ zeroKickSeed zeroKickSeed fc0 ∧
        u₂ ∈ multiCubbyAOf U u₀ u₂ zeroKickSeed zeroKickSeed fc2 ∧
        ∃ h0 : u₀ ∈ multiCubbyAOf U u₀ u₂ zeroKickSeed zeroKickSeed fc0,
          (multiCubbySOf U u₀ u₁ u₂ zeroKickSeed zeroKickSeed fc0 ⟨u₀, h0⟩).Nonempty) ∧
      (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
        {θ : KickSeedPrefix c U n_max 32 |
          1300 * n_max * max (Nat.iterLog (k + 1) n_max) 1 <
            ∑ fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max),
              let h := cubbyKickHash c U k n_max θ
              ∑ x ∈ (multiCubbyAOf U u₀ u₂ (θ 0) (θ 1) fc).attach,
                (cubbyKickParams k n_max).snapshotProbeBound h
                  (multiCubbySOf U u₀ u₁ u₂ (θ 0) (θ 1) fc x) x.val} ≤
        1 / (16 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  intro c k n_max U
  have : NeZero U := ⟨(Nat.two_pow_pos _).ne'⟩
  have hlog := log_ge_of_kickThreshold (c := 0) (n_max := n_max) le_rfl
  have h640 := bCharWhp_ge_mul_ell (c := 0) (n_max := n_max) le_rfl
  have h4b : 4 * SuccinctWhp.bCharWhp n_max ≤ Nat.log 2 n_max := Nat.mul_div_le _ 4
  have hb_ge1 : 1 ≤ SuccinctWhp.bWhp n_max := by
    unfold SuccinctWhp.bWhp SuccinctWhp.bCharWhp at *
    omega
  let u₀ : Fin U := 0
  let u₁ : Fin U := ⟨2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max), by
    refine Nat.pow_lt_pow_right Nat.one_lt_two ?_
    have := Dynamic.one_le_logLogFactor n_max
    omega⟩
  let u₂ : Fin U := ⟨1, Nat.one_lt_pow (by omega) Nat.one_lt_two⟩
  have hne01 : u₀ ≠ u₁ := fun h => by
    have hval := congrArg Fin.val h
    exact (Nat.two_pow_pos _).ne' hval.symm
  have hs5 := bkt_hs5 (c := 0) le_rfl
  have hcf_pos : 0 < cubbiesPerFac n_max :=
    Nat.zero_lt_of_lt (cubbiesPerFac_bounds (c := 0) (n_max := n_max) le_rfl)
  have hnum_ge2 : 2 ≤ SuccinctWhp.numBucketsWhp n_max := by
    unfold SuccinctWhp.numBucketsWhp
    exact (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right two_pos hb_ge1)
  let fc0 : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) :=
    (⟨0, by omega⟩, ⟨0, hcf_pos⟩)
  let fc2 : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) :=
    (⟨1, by omega⟩, ⟨0, hcf_pos⟩)
  have hfc_ne : fc0 ≠ fc2 := fun h => by
    have hv := congrArg (fun p => p.1.val) h
    simp [fc0, fc2] at hv
  obtain ⟨hp0, hp1, hp2⟩ := cubbyPair_zeroKickSeed_three_keys U hs5 hb_ge1 u₀ u₁ u₂ rfl rfl rfl
  have h0_mem : u₀ ∈ multiCubbyAOf U u₀ u₂ zeroKickSeed zeroKickSeed fc0 :=
    Finset.mem_filter.mpr ⟨by simp, hp0⟩
  have h2_mem : u₂ ∈ multiCubbyAOf U u₀ u₂ zeroKickSeed zeroKickSeed fc2 :=
    Finset.mem_filter.mpr ⟨by simp, hp2⟩
  have hS_ne : (multiCubbySOf U u₀ u₁ u₂ zeroKickSeed zeroKickSeed fc0 ⟨u₀, h0_mem⟩).Nonempty := by
    refine ⟨u₁, ?_⟩
    dsimp only [multiCubbySOf]
    split_ifs with hcond
    · exact Finset.mem_singleton_self u₁
    · exact absurd ⟨rfl, hp1⟩ hcond
  exact ⟨u₀, u₁, u₂, ⟨fc0, fc2, hfc_ne, h0_mem, h2_mem, h0_mem, hS_ne⟩,
    multiCubby_snapshotProbeSum_gt_le U u₀ u₁ u₂ hne01⟩

end CslibFrontierTests.DataStructure.WordRAM.KickTreeSnapshotProbeConc
