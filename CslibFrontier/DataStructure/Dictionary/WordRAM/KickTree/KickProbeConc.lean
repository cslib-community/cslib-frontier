/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.QuotientCode
import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SnapshotProbeConc

/-!
# Cross-Cubby History Bin-Exponent and Probe-Complexity Concentration for `k`-Kick Trees

Intermediate building block toward the STOC 2022 `k`-kick tree dynamic dictionary tracked in
#5186 (not the full dictionary endpoint; later epoch and dynamic dictionary guarantees remain open
under #5186). Applying `toOuterMeasure_snapshotProbeSum_gt_le` from `SnapshotProbeConc`, this
module derives **original** explicit-seed intermediate cross-cubby concentration bounds
(`toOuterMeasure_cubbyBinExpSum_gt_le` and `toOuterMeasure_cubbyProbeSum_gt_le`) for
`(Seed 0, Seed 1)`-determined valid cubby operation histories across all key universes `U`,
supporting Section 5.3 of [BenderFarachColtonKuszmaulKuszmaulLiu2022] (`arXiv:2111.00602v2`).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.toOuterMeasure_cubbyBinExpSum_gt_le`:
  cross-cubby `BallsToSlots.KickTree.slotBinExpSum` concentration across `(Seed 0, Seed 1)`-
  determined valid cubby operation histories.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.toOuterMeasure_cubbyProbeSum_gt_le`:
  cross-cubby `BallsToSlots.totalProbeComplexity` concentration corollary via
  `BallsToSlots.KickTree.totalProbeComplexity_le_slotBinExpSum`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284–1297 (`arXiv:2111.00602v2`, Section 5.3).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Cslib.Probability
open Finset
open scoped BigOperators ENNReal

/-- **Cross-cubby `SlotMeta` bin-exponent sum concentration**:
for any family of cubby operation histories `opsOf s0 s1 fc` depending ONLY on `(Seed 0, Seed 1)`
such that every `opsOf s0 s1 fc` is a valid `cubbySize n_max`-slot operation sequence whose balls
all map to cubby `fc` under `(s0, s1)` and the union of surviving keys and their insertion-time
`epochPreSet ∅` snapshots has size at most `8 * n_max`, the total
`BallsToSlots.KickTree.slotBinExpSum` across all `numBucketsWhp n_max * cubbiesPerFac n_max` cubbies
is at most `1300 * n_max * max (Nat.iterLog (k + 1) n_max) 1` outside probability
`1 / (16 * n_max ^ (SuccinctWhp.cEff c + 3))`. -/
theorem toOuterMeasure_cubbyBinExpSum_gt_le {c U k n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (opsOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max →
      Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) →
      List (BallsToSlots.Op (Fin U)))
    (hval : ∀ s0 s1 fc, BallsToSlots.ValidOpSeq (cubbySize n_max) (opsOf s0 s1 fc))
    (hcubby : ∀ s0 s1 fc, ∀ u ∈ BallsToSlots.opsBalls (opsOf s0 s1 fc),
      ∀ θ : KickSeedPrefix c U n_max 32,
        θ 0 = s0 → θ 1 = s1 →
        (encodeKey c U n_max θ u).fac = fc.1.val ∧
          (encodeKey c U n_max θ u).cLocal = fc.2.val)
    (hsnap_sum : ∀ s0 s1,
      #(Finset.univ.biUnion fun fc =>
          (BallsToSlots.activeSet (opsOf s0 s1 fc)).biUnion fun x =>
            insert x (BallsToSlots.KickTree.epochPreSet ∅ (opsOf s0 s1 fc) x)) ≤
        8 * n_max) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ : KickSeedPrefix c U n_max 32 |
        1300 * n_max * max (Nat.iterLog (k + 1) n_max) 1 <
          ∑ fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max),
            let h := cubbyKickHash c U k n_max θ
            let ops := opsOf (θ 0) (θ 1) fc
            BallsToSlots.KickTree.slotBinExpSum (cubbyKickParams k n_max)
              ((cubbyKickParams k n_max).run h ops)} ≤
      1 / (16 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  let AOf s0 s1 fc := BallsToSlots.activeSet (opsOf s0 s1 fc)
  let SOf s0 s1 fc (x : AOf s0 s1 fc) : Finset (Fin U) :=
    BallsToSlots.KickTree.epochPreSet ∅ (opsOf s0 s1 fc) x.val
  have hep s0 s1 fc (x : AOf s0 s1 fc) :=
    BallsToSlots.KickTree.epochPreSet_spec (M := cubbySize n_max)
      (A₀ := ∅) (by simp) (hval s0 s1 fc) x.property
  have hsub_balls s0 s1 fc (x : AOf s0 s1 fc) :
      insert x.val (SOf s0 s1 fc x) ⊆ BallsToSlots.opsBalls (opsOf s0 s1 fc) := fun u hu => by
    rcases Finset.mem_insert.mp hu with rfl | hu_ep
    · exact BallsToSlots.activeSet_subset_opsBalls _ x.property
    · have hsub := (hep s0 s1 fc x).2.2
      rw [Finset.empty_union] at hsub
      exact hsub hu_ep
  refine (MeasureTheory.OuterMeasure.mono _ fun θ hlt =>
    lt_of_lt_of_le hlt (Finset.sum_le_sum fun fc _ => by
      have hrun := (BallsToSlots.KickTree.slotBinExpSum_run_append_le (cubbyKickParams k n_max)
        (cubbyKickHash c U k n_max θ) (A₀ := ∅) (epochOps := opsOf (θ 0) (θ 1) fc)
        (by simp) (hval _ _ fc)).2 [] List.nodup_nil List.toFinset_nil
      change _ ≤ ∑ x ∈ AOf (θ 0) (θ 1) fc, _ at hrun
      rwa [← Finset.sum_attach (AOf (θ 0) (θ 1) fc)] at hrun)).trans
    (toOuterMeasure_snapshotProbeSum_gt_le (k := k) hth AOf SOf
      (fun s0 s1 fc => BallsToSlots.card_activeSet_le (hval s0 s1 fc))
      (fun s0 s1 fc x => ⟨(hep s0 s1 fc x).1, (hep s0 s1 fc x).2.1⟩)
      (fun s0 s1 fc x u hu => hcubby s0 s1 fc u (hsub_balls s0 s1 fc x hu))
      fun s0 s1 => (Finset.card_le_card <| Finset.biUnion_subset.mpr fun fc _ =>
        Finset.biUnion_subset.mpr fun x _ _ hu =>
          Finset.mem_biUnion.mpr ⟨fc, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨x.val, x.property, hu⟩⟩).trans (hsnap_sum s0 s1))

/-- **Cross-cubby `SlotMeta` probe-complexity concentration** (immediate corollary of
`toOuterMeasure_cubbyBinExpSum_gt_le` via
`BallsToSlots.KickTree.totalProbeComplexity_le_slotBinExpSum`). -/
theorem toOuterMeasure_cubbyProbeSum_gt_le {c U k n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (opsOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max →
      Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) →
      List (BallsToSlots.Op (Fin U)))
    (hval : ∀ s0 s1 fc, BallsToSlots.ValidOpSeq (cubbySize n_max) (opsOf s0 s1 fc))
    (hcubby : ∀ s0 s1 fc, ∀ u ∈ BallsToSlots.opsBalls (opsOf s0 s1 fc),
      ∀ θ : KickSeedPrefix c U n_max 32,
        θ 0 = s0 → θ 1 = s1 →
        (encodeKey c U n_max θ u).fac = fc.1.val ∧
          (encodeKey c U n_max θ u).cLocal = fc.2.val)
    (hsnap_sum : ∀ s0 s1,
      #(Finset.univ.biUnion fun fc =>
          (BallsToSlots.activeSet (opsOf s0 s1 fc)).biUnion fun x =>
            insert x (BallsToSlots.KickTree.epochPreSet ∅ (opsOf s0 s1 fc) x)) ≤
        8 * n_max) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ : KickSeedPrefix c U n_max 32 |
        1300 * n_max * max (Nat.iterLog (k + 1) n_max) 1 <
          ∑ fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max),
            let h := cubbyKickHash c U k n_max θ
            let ops := opsOf (θ 0) (θ 1) fc
            BallsToSlots.totalProbeComplexity ((cubbyKickParams k n_max).probeSeq h)
              ((cubbyKickParams k n_max).run h ops).assignment} ≤
      1 / (16 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) :=
  (MeasureTheory.OuterMeasure.mono _ fun _ hlt => by
    have hlt' := lt_of_lt_of_le hlt <|
      (Finset.sum_le_sum fun _ _ =>
        BallsToSlots.KickTree.totalProbeComplexity_le_slotBinExpSum
          (BallsToSlots.KickTree.Params.ValidState.run (cubbyKickParams k n_max) _ _)).trans_eq
        (Nat.cast_sum ..).symm
    have hmax : max (Nat.iterLog (k + 1) n_max : ℕ∞) 1 =
        ((max (Nat.iterLog (k + 1) n_max) 1 : ℕ) : ℕ∞) := by
      rw [← Nat.cast_one]
      have hmono : Monotone ((↑) : ℕ → ℕ∞) := fun _ _ => ENat.natCast_le_natCast.mpr
      exact hmono.map_max.symm
    have h1300 :
        1300 * (n_max : ℕ∞) * max (Nat.iterLog (k + 1) n_max : ℕ∞) 1 =
        ((1300 * n_max * max (Nat.iterLog (k + 1) n_max) 1 : ℕ) : ℕ∞) := by
      rw [hmax]
      simp only [Nat.cast_mul, Nat.cast_ofNat]
    exact ENat.natCast_lt_natCast.mp (h1300 ▸ hlt')).trans
    (toOuterMeasure_cubbyBinExpSum_gt_le hth opsOf hval hcubby hsnap_sum)

end Cslib.DataStructure.Dictionary.WordRAM.KickTree

end
