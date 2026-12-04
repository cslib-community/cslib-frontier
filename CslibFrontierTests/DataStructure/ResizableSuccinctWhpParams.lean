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
# Resizable WHP Epoch Parameters and Window Tests

Concrete tight and off-by-one boundary witnesses for `EpochCapSafe`, concrete small- and
large-regime parameter evaluations, and an inhabited non-empty 3-key `EpochWindowSpec`.
-/

public section

namespace CslibFrontierTests.DataStructure.ResizableSuccinctWhpParams

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
open Finset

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
  simp [EpochCapSafe,
    Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.epochValid_iff_capacity_bounds]

theorem smallRegime_safe_witness :
    EpochCapSafe (whpThreshold 1) (2 ^ 16) 0 12 ∧
    epochMetaWordsWhp 1 64 0 = 0 ∧
    epochItemBitsWhp 1 (2 ^ 16) (2 ^ 8) 0 = 24 := by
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
  exact ⟨hsafe, hmeta0, hbits0⟩

theorem largeRegime_safe_witness :
    let N := 2 * whpThreshold 1
    let n_t := whpThreshold 1
    EpochCapSafe (whpThreshold 1) N N n_t ∧
    epochItemBitsWhp 1 N (2 ^ 16) N = quotBitsWhp N N + 16 := by
  dsimp only
  have h64 : 64 ≤ whpThreshold 1 := whpThreshold_one_ge_64
  have hN_ne : 2 * whpThreshold 1 ≠ 0 := by omega
  have hsafe : EpochCapSafe (whpThreshold 1) (2 * whpThreshold 1) (2 * whpThreshold 1)
      (whpThreshold 1) := by
    simp only [EpochCapSafe, hN_ne, ↓reduceIte,
      Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.epochValid_iff_capacity_bounds]
    exact ⟨by omega, ⟨by omega, by omega, le_rfl⟩, by omega⟩
  have hnot_lt : ¬(2 * whpThreshold 1 < whpThreshold 1) := by omega
  have hitem : epochItemBitsWhp 1 (2 * whpThreshold 1) (2 ^ 16) (2 * whpThreshold 1) =
      quotBitsWhp (2 * whpThreshold 1) (2 * whpThreshold 1) + 16 := by
    simp only [epochItemBitsWhp, hnot_lt, ↓reduceIte]
    rw [valBits, Nat.clog_pow 2 16 Nat.one_lt_two]
  exact ⟨hsafe, hitem⟩

private def k0 : Fin (2 * whpThreshold 1) :=
  ⟨0, by
    have := whpThreshold_one_ge_64
    omega⟩

private def k1 : Fin (2 * whpThreshold 1) :=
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

theorem sampleWindow_nonempty : sampleWindow.allKeys.Nonempty :=
  ⟨k0, Finset.mem_insert_self k0 _⟩

end CslibFrontierTests.DataStructure.ResizableSuccinctWhpParams
