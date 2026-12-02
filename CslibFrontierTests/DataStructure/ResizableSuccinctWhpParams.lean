/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.Params
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.Probability

/-!
# Resizable WHP Epoch Parameters and Concentration Tests

Concrete tight and off-by-one boundary witnesses for `EpochCapSafe`, small and large safe-band
space witnesses, a non-empty 3-key `EpochWindowSpec` concentration witness, and both
non-degenerate regimes of `uniform_not_goodEpochSeeds_le_of_epochCapSafe`.
-/

public section

namespace CslibFrontierTests.DataStructure.ResizableSuccinctWhpParams

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
open Cslib.Probability
open Finset
open scoped ENNReal

private theorem whpThreshold_one_ge_64 : 64 ≤ whpThreshold 1 := by
  have hb := le_bMinWhp 1
  calc 64 = 2 ^ 6 := by decide
    _ ≤ 2 ^ bMinWhp 1 := Nat.pow_le_pow_right (by decide) (by omega)
    _ = whpThreshold 1 := (whpThreshold_eq 1).symm

theorem epochCapSafe_boundary_witness :
    EpochCapSafe 10 100 0 19 ∧
    ¬EpochCapSafe 10 100 0 20 ∧
    EpochCapSafe 10 100 39 10 ∧
    ¬EpochCapSafe 10 100 40 10 ∧
    EpochCapSafe 10 100 10 10 ∧
    ¬EpochCapSafe 10 100 9 10 ∧
    ¬EpochCapSafe 10 100 20 21 := by
  simp [EpochCapSafe]

theorem smallRegime_safe_witness :
    EpochCapSafe (whpThreshold 1) (2 ^ 16) 0 12 ∧
    epochMetaWordsWhp 1 64 0 = 0 ∧
    epochItemBitsWhp 1 (2 ^ 16) (2 ^ 8) 0 = 24 ∧
    epochMetaWordsWhp 1 64 0 ≤ (960000 * 12 * Dynamic.logLogFactor 12 + 64 - 1) / 64 + 120 ∧
    12 * epochItemBitsWhp 1 (2 ^ 16) (2 ^ 8) 0 ≤
      Dynamic.optBits (2 ^ 16) (2 ^ 8) 12 +
        (bMinWhp 1 + 48) * 12 * Dynamic.logLogFactor 12 := by
  have h64 : 64 ≤ whpThreshold 1 := whpThreshold_one_ge_64
  have hsafe : EpochCapSafe (whpThreshold 1) (2 ^ 16) 0 12 := by
    simp only [EpochCapSafe, ↓reduceIte]
    exact ⟨by omega, by decide⟩
  have h0_lt : 0 < whpThreshold 1 := by omega
  have hmeta0 : epochMetaWordsWhp 1 64 0 = 0 := by
    simp only [epochMetaWordsWhp, h0_lt, ↓reduceIte]
  have hbits0 : epochItemBitsWhp 1 (2 ^ 16) (2 ^ 8) 0 = 24 := by
    simp only [epochItemBitsWhp, h0_lt, ↓reduceIte]
    rw [keyBits, valBits, Nat.clog_pow 2 16 Nat.one_lt_two, Nat.clog_pow 2 8 Nat.one_lt_two]
  exact ⟨hsafe, hmeta0, hbits0, epochMetaWordsWhp_le_of_le_four_mul (by omega),
    epochSafe_itemBits_le_optBits hsafe⟩

theorem largeRegime_safe_witness :
    let N := 2 * whpThreshold 1
    let n_t := whpThreshold 1
    EpochCapSafe (whpThreshold 1) N N n_t ∧
    epochItemBitsWhp 1 N (2 ^ 16) N = quotBitsWhp N N + 16 ∧
    epochMetaWordsWhp 1 64 N ≤ (60000 * N * Dynamic.logLogFactor N + 64 - 1) / 64 + 120 ∧
    epochMetaWordsWhp 1 64 N ≤ (960000 * n_t * Dynamic.logLogFactor n_t + 64 - 1) / 64 + 120 ∧
    n_t * epochItemBitsWhp 1 N (2 ^ 16) N ≤
      Dynamic.optBits N (2 ^ 16) n_t +
        (bMinWhp 1 + 48) * n_t * Dynamic.logLogFactor n_t := by
  dsimp only
  have h64 : 64 ≤ whpThreshold 1 := whpThreshold_one_ge_64
  have hN_ne : 2 * whpThreshold 1 ≠ 0 := by omega
  have hsafe : EpochCapSafe (whpThreshold 1) (2 * whpThreshold 1) (2 * whpThreshold 1)
      (whpThreshold 1) := by
    simp only [EpochCapSafe, hN_ne, ↓reduceIte]
    exact ⟨by omega, le_rfl, by omega, by omega⟩
  have hnot_lt : ¬(2 * whpThreshold 1 < whpThreshold 1) := by omega
  have hitem : epochItemBitsWhp 1 (2 * whpThreshold 1) (2 ^ 16) (2 * whpThreshold 1) =
      quotBitsWhp (2 * whpThreshold 1) (2 * whpThreshold 1) + 16 := by
    simp only [epochItemBitsWhp, hnot_lt, ↓reduceIte]
    rw [valBits, Nat.clog_pow 2 16 Nat.one_lt_two]
  exact ⟨hsafe, hitem, epochMetaWordsWhp_le_bits 1 64 _,
    epochMetaWordsWhp_le_of_le_four_mul (by omega),
    epochSafe_itemBits_le_optBits hsafe⟩

private def k0 : Fin (2 * whpThreshold 1) :=
  ⟨0, by
    have := whpThreshold_one_ge_64
    omega⟩

/-- Concrete test key `1` in `Fin (2 * whpThreshold 1)`. -/
def k1 : Fin (2 * whpThreshold 1) :=
  ⟨1, by
    have := whpThreshold_one_ge_64
    omega⟩

private def k2 : Fin (2 * whpThreshold 1) :=
  ⟨2, by
    have := whpThreshold_one_ge_64
    omega⟩

/-- Concrete non-empty 3-key epoch window at `N = U = 2 * whpThreshold 1`. -/
def sampleWindow : EpochWindowSpec (2 * whpThreshold 1) (2 * whpThreshold 1) where
  allKeys := {k0, k1, k2}
  numSnaps := 2
  snaps := fun i => if i.val = 0 then {k0, k1} else {k1, k2}
  numSubs := 2
  subUnions := fun e => if e.val = 0 then {k0, k1} else {k0, k1, k2}
  subBatches := fun e => if e.val = 0 then {k0} else {k1, k2}
  card_allKeys_le := by
    have := whpThreshold_one_ge_64
    exact Finset.card_le_three.trans (by omega)
  numSnaps_le := by
    have := whpThreshold_one_ge_64
    omega
  snap_sub := fun i => by split_ifs <;> simp
  card_snap_le := fun i => by
    have := whpThreshold_one_ge_64
    split_ifs
    · exact Finset.card_le_two.trans (by omega)
    · exact Finset.card_le_two.trans (by omega)
  numSubs_le := by
    have := whpThreshold_one_ge_64
    omega
  subUnion_sub := fun e => by split_ifs <;> simp
  card_subUnion_le := fun e => by
    have := whpThreshold_one_ge_64
    split_ifs
    · exact Finset.card_le_two.trans (by omega)
    · exact Finset.card_le_three.trans (by omega)
  subBatch_sub := fun e => by split_ifs <;> simp
  card_subBatch_le := fun e => by
    have h2 : 2 ≤ qEpochWhp (2 * whpThreshold 1) := by
      unfold qEpochWhp
      calc 2 ≤ 2 ^ 18 := by decide
        _ ≤ slabScale (2 * whpThreshold 1) ^ 18 :=
            Nat.pow_le_pow_left (two_le_slabScale _) 18
    split_ifs
    · simp only [Finset.card_singleton]
      omega
    · exact Finset.card_le_two.trans h2

theorem probability_nonempty_window_witness (seeds : SeedWhp 1 (2 * whpThreshold 1)
    (2 * whpThreshold 1)) :
    let h1 := bktHash 1 (2 * whpThreshold 1) (2 * whpThreshold 1) seeds.1
    sampleWindow.allKeys.Nonempty ∧
    feistelBucket (bWhp (2 * whpThreshold 1)) h1 k1.val <
      numBucketsWhp (2 * whpThreshold 1) ∧
    feistelReconstruct (bWhp (2 * whpThreshold 1)) h1
      (feistelBucket (bWhp (2 * whpThreshold 1)) h1 k1.val)
      (keyQuotient (bWhp (2 * whpThreshold 1)) k1.val) = 1 ∧
    (seedLawWhp 1 (2 * whpThreshold 1) (2 * whpThreshold 1)).toOuterMeasure
      {s | ¬GoodEpochSeeds sampleWindow s} ≤
      ((1 : ℝ≥0∞) / 2) * (((2 * whpThreshold 1 : ℕ) : ℝ≥0∞)⁻¹ ^ 1) ∧
    (seedLawWhp 1 (2 * whpThreshold 1) (2 * whpThreshold 1)).toOuterMeasure
      {s | ¬GoodEpochSeeds sampleWindow s} ≤
      ((1 : ℝ≥0∞) / 2) * (((max (whpThreshold 1 + 10) (whpThreshold 1) : ℕ) : ℝ≥0∞)⁻¹ ^ 1) ∧
    (seedLawWhp 1 (2 * whpThreshold 1) (2 * whpThreshold 1)).toOuterMeasure
      {s | ¬GoodEpochSeeds sampleWindow s} ≤
      ((1 : ℝ≥0∞) / 2) * (((max (whpThreshold 1 - 10) (whpThreshold 1) : ℕ) : ℝ≥0∞)⁻¹ ^ 1) := by
  dsimp only
  have h64 := whpThreshold_one_ge_64
  have hN_ne : 2 * whpThreshold 1 ≠ 0 := by omega
  have hsafe_hi : EpochCapSafe (whpThreshold 1) (2 * whpThreshold 1) (2 * whpThreshold 1)
      (whpThreshold 1 + 10) := by
    simp only [EpochCapSafe, hN_ne, ↓reduceIte]
    exact ⟨by omega, le_rfl, by omega, by omega⟩
  have hsafe_lo : EpochCapSafe (whpThreshold 1) (2 * whpThreshold 1) (2 * whpThreshold 1)
      (whpThreshold 1 - 10) := by
    simp only [EpochCapSafe, hN_ne, ↓reduceIte]
    exact ⟨by omega, le_rfl, by omega, by omega⟩
  exact ⟨⟨k0, Finset.mem_insert_self k0 _⟩,
    feistelBucket_lt (bWhp _) _ k1.val,
    feistelReconstruct_feistelBucket (bWhp _) _ k1.val,
    uniform_not_goodEpochSeeds_le (by omega) sampleWindow,
    uniform_not_goodEpochSeeds_le_of_epochCapSafe (by omega) hsafe_hi sampleWindow,
    uniform_not_goodEpochSeeds_le_of_epochCapSafe (by omega) hsafe_lo sampleWindow⟩

end CslibFrontierTests.DataStructure.ResizableSuccinctWhpParams
