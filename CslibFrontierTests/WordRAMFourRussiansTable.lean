/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.FourRussians.Table
public import CslibFrontier.DataStructure.WordRAM.FourRussians.PackedTable
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.LoopFrame
import CslibFrontier.Tactic.Realize

/-!
# Four-Russians Table and PackedTable Regression Tests

Covers concrete `StorageBackend` (`wordAligned` and `bitPacked`) equations and a genuine
input-dependent DP `Tabulatable.ofStep` witness (`dpPrefixTable`) whose step program reads the
prior entry `i - 1` from the partially initialized table on both backends.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMFourRussiansTable

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.WordRAM.FourRussians
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

private abbrev concreteLayout : TableLayout := ⟨0, 4, 3, 16⟩
private abbrev concreteMem : Memory.State := ⟨fun _ => 0, 10⟩

private theorem concreteMem_wf : Memory.WellFormed 16 concreteMem :=
  ⟨by decide, fun _ => by simp⟩

/-! ## `StorageBackend.wordAligned` and `StorageBackend.bitPacked` equations -/

example : StorageBackend.wordAligned.words 4 3 16 = 4 := by simp
example : StorageBackend.wordAligned.lookupCost = 1 ∧ StorageBackend.wordAligned.writeCost = 1 := by
  simp
example : StorageBackend.wordAligned.read concreteLayout
    (StorageBackend.wordAligned.write concreteLayout concreteMem.mem 2 5) 2 = 5 := by
  simp

example : StorageBackend.bitPacked.words 4 3 16 = 3 := by simp [packedWords]
example : StorageBackend.bitPacked.lookupCost = 2 ∧ StorageBackend.bitPacked.writeCost = 4 := by
  simp
example : StorageBackend.bitPacked.read concreteLayout
    (StorageBackend.bitPacked.write concreteLayout concreteMem.mem 2 5) 2 = 5 := by
  simpa [StorageBackend.bitPacked_read, StorageBackend.bitPacked_write] using
    StorageBackend.bitPacked.read_write_self (L := concreteLayout) (m := concreteMem.mem)
      (i := 2) (v := 5) (by decide) (by decide) (by decide) (by decide)

/-! ## Non-trivial DP `Tabulatable.ofStep` witness (`dpPrefixSum`) -/

private def dpPrefixSum (i : ℕ) : ℕ :=
  (List.range (i + 1)).sum

private theorem dpPrefixSum_succ (n : ℕ) : dpPrefixSum (n + 1) = dpPrefixSum n + (n + 1) := by
  simp [dpPrefixSum, List.range_succ, Nat.add_assoc]

private theorem dpPrefixSum_lt_eight {i : ℕ} (hi : i < 4) : dpPrefixSum i < 8 := by
  rcases i with _ | _ | _ | _ | _
  all_goals first | decide | omega

example : dpPrefixSum 0 = 0 ∧ dpPrefixSum 1 = 1 ∧ dpPrefixSum 2 = 3 ∧ dpPrefixSum 3 = 6 := by
  decide

private def dpPrefixStep (S : StorageBackend) : (Unit × TableLayout) × ℕ → Memory.Prog ℕ
  | ((_, L), i) =>
    if i = 0 then pure 0
    else do
      let prev ← S.lookupProg (L, i - 1)
      pure (prev + i)

private theorem dpPrefixStep_realizes (S : StorageBackend) :
    RealizesBounded .exact (dpPrefixStep S)
      (appendWords (appendWords (WordEncoding.encode (α := Unit)) tableLayoutWords)
        (WordEncoding.encode (α := ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w ((_, L), i) s => L.wordWidth = w ∧
        (L.Ok S.toStorageOps s.frontier ∧ L.numEntries = 4 ∧ L.entryBits = 3) ∧
        Memory.WellFormed w s ∧ i < 4 ∧ ∀ j < i, S.read L s.mem j = dpPrefixSum j)
      (fun _ _ => 0) := by
  dsimp only [dpPrefixStep]
  realize [S.realizes_lookup]
  all_goals (
    rcases d with ⟨⟨_, L⟩, i⟩
    dsimp only at *
    obtain ⟨rfl, ⟨hok, hnum, hbits⟩, hwf, hi, hpref⟩ := h
    have h8 : 8 ≤ 2 ^ L.wordWidth :=
      (by decide : 2 ^ 3 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right two_pos (hbits ▸ hok.2.1))
    try dsimp only [Fits]
    first
    | done
    | omega
    | (have hprev_lt : i - 1 < i := by omega
       have hprev_val : (Memory.spec 0).clientResult s (S.lookupProg (L, i - 1)) =
           dpPrefixSum (i - 1) := by
         have hres :=
           (framedTriple_iff_realization.mp (S.triple_lookup hok (hnum ▸ hprev_lt.trans hi))).2.2.2
         exact hres.1.trans (hpref (i - 1) hprev_lt)
       have hsum_lt : dpPrefixSum (i - 1) + i < 8 := by
         rcases i with _ | n
         · omega
         · rw [Nat.add_sub_cancel, ← dpPrefixSum_succ n]
           exact dpPrefixSum_lt_eight hi
       rw [hprev_val]
       omega))

private theorem dpPrefixStep_triple (S : StorageBackend) {L : TableLayout} {i : ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed L.wordWidth s)
    (hv : L.Ok S.toStorageOps s.frontier ∧ L.numEntries = 4 ∧ L.entryBits = 3)
    (hi : i < 4) (hpref : ∀ j < i, S.read L s.mem j = dpPrefixSum j) :
    Memory.FramedTriple L.wordWidth s (dpPrefixStep S (((), L), i)) S.lookupCost (S.region L)
      fun v t => t.frontier = s.frontier ∧ Memory.WellFormed L.wordWidth t ∧
        v = dpPrefixSum i ∧ ∀ j < i, S.read L t.mem j = dpPrefixSum j := by
  by_cases hi0 : i = 0
  · subst hi0
    simp only [dpPrefixStep, ↓reduceIte]
    exact (Memory.FramedTriple.pure
      ⟨rfl, hwf, rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩).mono
      (Nat.zero_le S.lookupCost) fun _ _ h => h
  · have hprev : i - 1 < i := by omega
    simp only [dpPrefixStep, hi0, ↓reduceIte]
    refine (Memory.FramedTriple.bind_same (c₂ := 0)
      (((S.triple_lookup hv.1 (hv.2.1 ▸ hprev.trans hi)).frame_mono
        (Set.empty_subset (S.region L))).mono le_rfl
        (fun prev t hpt => ?_))).mono (Nat.add_zero _).le fun _ _ h => h
    rcases hpt with ⟨hpr, rfl⟩
    rcases i with _ | n
    · exact absurd rfl hi0
    · exact Memory.FramedTriple.pure ⟨rfl, hwf, by
        rw [hpr, hpref (n + 1 - 1) hprev, Nat.add_sub_cancel, dpPrefixSum_succ], hpref⟩

private abbrev dpPrefixTable (S : StorageBackend) :
    Tabulatable S (WordEncoding.encode (α := Unit)) (fun _ => 4) (fun _ => 3)
      (fun _ => 4 * (S.lookupCost + S.writeCost)) (fun _ => dpPrefixSum) :=
  Tabulatable.ofStep S (WordEncoding.encode (α := Unit)) (fun _ => 4) (fun _ => 3)
    (fun _ => S.lookupCost) (fun _ => dpPrefixSum)
    (fun _ L fr => L.Ok S.toStorageOps fr ∧ L.numEntries = 4 ∧ L.entryBits = 3)
    (fun h => h)
    (fun {_ _ _ _} _ hi => dpPrefixSum_lt_eight hi)
    (dpPrefixStep S)
    (dpPrefixStep_realizes S)
    (fun hwf hv hi hpref => dpPrefixStep_triple S hwf hv hi hpref)

example : Memory.FramedTriple 16 concreteMem
    (do
      (dpPrefixTable StorageBackend.wordAligned).initProg ((), concreteLayout)
      StorageBackend.wordAligned.lookupProg (concreteLayout, 3))
    9 (StorageBackend.wordAligned.region concreteLayout)
    fun r t => r = 6 ∧ t.frontier = 10 := by
  have hok : concreteLayout.Ok StorageBackend.wordAligned.toStorageOps concreteMem.frontier := by
    simp
  have htriple : Memory.FramedTriple 16 concreteMem
      (do
        (dpPrefixTable StorageBackend.wordAligned).initProg ((), concreteLayout)
        StorageBackend.wordAligned.lookupProg (concreteLayout, 3))
      (4 * (StorageBackend.wordAligned.lookupCost + StorageBackend.wordAligned.writeCost) +
        StorageBackend.wordAligned.lookupCost)
      (StorageBackend.wordAligned.region concreteLayout)
      fun r t => r = 6 ∧ t.frontier = 10 := by
    refine Memory.FramedTriple.bind_same
      (((dpPrefixTable StorageBackend.wordAligned).triple_init concreteMem_wf
        ⟨hok, rfl, rfl⟩).mono le_rfl ?_)
    intro _ t ⟨hfr, _, hrep⟩
    have hok' : concreteLayout.Ok StorageBackend.wordAligned.toStorageOps t.frontier := hfr ▸ hok
    exact ((framedTriple_tableLookup hok' (by decide) hrep).frame_mono (Set.empty_subset _)).mono
      le_rfl fun r u ⟨hr, hu⟩ => ⟨hr.trans (by decide : dpPrefixSum 3 = 6), hu ▸ hfr⟩
  simpa using htriple

example : Memory.FramedTriple 16 concreteMem
    (do
      (dpPrefixTable StorageBackend.bitPacked).initProg ((), concreteLayout)
      StorageBackend.bitPacked.lookupProg (concreteLayout, 3))
    26 (StorageBackend.bitPacked.region concreteLayout)
    fun r t => r = 6 ∧ t.frontier = 10 := by
  have hok : concreteLayout.Ok StorageBackend.bitPacked.toStorageOps concreteMem.frontier := by
    simp [packedWords]
  have htriple : Memory.FramedTriple 16 concreteMem
      (do
        (dpPrefixTable StorageBackend.bitPacked).initProg ((), concreteLayout)
        StorageBackend.bitPacked.lookupProg (concreteLayout, 3))
      (4 * (StorageBackend.bitPacked.lookupCost + StorageBackend.bitPacked.writeCost) +
        StorageBackend.bitPacked.lookupCost)
      (StorageBackend.bitPacked.region concreteLayout)
      fun r t => r = 6 ∧ t.frontier = 10 := by
    refine Memory.FramedTriple.bind_same
      (((dpPrefixTable StorageBackend.bitPacked).triple_init concreteMem_wf
        ⟨hok, rfl, rfl⟩).mono le_rfl ?_)
    intro _ t ⟨hfr, _, hrep⟩
    have hok' : concreteLayout.Ok StorageBackend.bitPacked.toStorageOps t.frontier := hfr ▸ hok
    exact ((framedTriple_tableLookup hok' (by decide) hrep).frame_mono (Set.empty_subset _)).mono
      le_rfl fun r u ⟨hr, hu⟩ => ⟨hr.trans (by decide : dpPrefixSum 3 = 6), hu ▸ hfr⟩
  simpa using htriple

end CslibFrontierTests.WordRAMFourRussiansTable
