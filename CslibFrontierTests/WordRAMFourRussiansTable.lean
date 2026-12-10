/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Computability.WordRAM.FourRussians.Table
import CslibFrontier.DataStructure.WordRAM.FourRussians.PackedTable
import CslibFrontier.Computability.WordRAM.Realization.LoopFrame

/-!
# Four-Russians Packed Storage and Tabulatable Regression Tests

Tests `StorageBackend.bitPacked` lookup, write, word-straddling access at `w = 7`, the zero-bit
memory-admissibility boundary, and a genuine input-dependent DP `Tabulatable.ofStep` witness
(`dpPrefixTable`) whose step program reads prior entry `i - 1` from the partially initialized
table.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMFourRussiansTable

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.WordRAM.FourRussians
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

private theorem bitPacked_write_read_straddling :
    let L : TableLayout := ⟨1, 8, 5, 7⟩
    let s : Memory.State := ⟨fun a => if a = 0 then 91 else if a = 9 then 42 else 0, 10⟩
    Memory.FramedTriple 7 s
      (do
        StorageBackend.bitPacked.writeProg ((L, 3), 19)
        StorageBackend.bitPacked.lookupProg (L, 3))
      6 (StorageBackend.bitPacked.region L)
      fun r t => r = 19 ∧ t.frontier = 10 ∧ t.mem 0 = 91 ∧ t.mem 9 = 42 := by
  intro L s
  have hwf : Memory.WellFormed 7 s :=
    ⟨by decide, fun a => by dsimp only [Fits, s]; split_ifs <;> decide⟩
  have hok : L.Ok StorageBackend.bitPacked.toStorageOps s.frontier := by
    simp [StorageBackend.bitPacked_ok, L, s, packedWords]
  rw [← show StorageBackend.bitPacked.writeCost + StorageBackend.bitPacked.lookupCost = 6 by
    simp [StorageBackend.bitPacked_writeCost, StorageBackend.bitPacked_lookupCost]]
  refine Memory.FramedTriple.bind_same
    ((StorageBackend.bitPacked.triple_write (i := 3) (v := 19) hok (by decide) (by decide)
      hwf).mono le_rfl ?_)
  intro _ t₁ ⟨hfr₁, hwf₁, hmem₁⟩
  have hok₁ : L.Ok StorageBackend.bitPacked.toStorageOps t₁.frontier := hfr₁ ▸ hok
  refine ((StorageBackend.bitPacked.triple_lookup hok₁ (by decide)).frame_mono
    (Set.empty_subset _)).mono le_rfl fun r t₂ ⟨hr, ht₂⟩ => ?_
  subst ht₂
  refine ⟨?_, hfr₁, ?_, ?_⟩
  · rw [hr, hmem₁, StorageBackend.bitPacked.read_write_self (by decide) (by decide) (by decide)
      (by decide)]
  · rw [hmem₁, StorageBackend.bitPacked_write]
    exact writePacked_outside (N := 8) (by decide) s.mem (by decide) 19
      (by dsimp only [L]; omega)
  · rw [hmem₁, StorageBackend.bitPacked_write]
    refine writePacked_outside (N := 8) (by decide) s.mem (by decide) 19 ?_
    change ¬(1 ≤ 9 ∧ 9 < 1 + packedWords 8 5 7)
    decide

private theorem zero_bit_layout_ok_exceeding_width :
    let L : TableLayout := ⟨0, 2 ^ 16, 0, 16⟩
    L.Ok StorageBackend.bitPacked.toStorageOps 2 ∧ ¬Fits 16 L.numEntries := by
  simp [StorageBackend.bitPacked_ok, packedWords, Fits]

private abbrev concreteLayout : TableLayout := ⟨0, 4, 3, 16⟩
private abbrev concreteMem : Memory.State := ⟨fun _ => 0, 10⟩

private theorem concreteMem_wf : Memory.WellFormed 16 concreteMem :=
  ⟨by decide, fun _ => by simp⟩

private def dpPrefixSum (i : ℕ) : ℕ :=
  (List.range (i + 1)).sum

private theorem dpPrefixSum_succ (n : ℕ) : dpPrefixSum (n + 1) = dpPrefixSum n + (n + 1) := by
  simp [dpPrefixSum, List.range_succ, Nat.add_assoc]

private theorem dpPrefixSum_lt_eight {i : ℕ} (hi : i < 4) : dpPrefixSum i < 8 := by
  rcases i with _ | _ | _ | _ | _
  all_goals first | decide | omega

private def dpPrefixStep (S : StorageBackend) : (Unit × TableLayout) × ℕ → Memory.Prog ℕ
  | ((_, L), i) =>
    if i = 0 then pure 0
    else do
      let prev ← S.lookupProg (L, i - 1)
      pure (prev + i)

private theorem dpPrefixStep_realizes (S : StorageBackend) :
    Tabulatable.StepRealizes S (WordEncoding.encode (α := Unit)) (fun _ => 4)
      (fun _ => dpPrefixSum)
      (fun _ L fr => L.Ok S.toStorageOps fr ∧ L.numEntries = 4 ∧ L.entryBits = 3)
      (dpPrefixStep S) := by
  unfold dpPrefixStep
  realize [S.realizes_lookup]
  all_goals (
    rcases d with ⟨⟨_, L⟩, i⟩
    dsimp only at *
    obtain ⟨rfl, ⟨hok, hnum, hbits⟩, hi, hpref⟩ := h
    have h8 : 8 ≤ 2 ^ L.wordWidth :=
      (by decide : 2 ^ 3 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right two_pos (hbits ▸ hok.2.1))
    dsimp only [Fits] at *
    try rw [hnum]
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

private def dpPrefixTable (S : StorageBackend)
    (hwrite : ∀ x s, 1 ≤ memoryCost (S.writeProg x) s) :
    Tabulatable S (WordEncoding.encode (α := Unit)) (fun _ => 4) (fun _ => 3)
      (fun _ => 4 * (S.lookupCost + S.writeCost)) (fun _ => dpPrefixSum)
      (fun _ L fr => L.Ok S.toStorageOps fr ∧ L.numEntries = 4 ∧ L.entryBits = 3) :=
  Tabulatable.ofStep S (WordEncoding.encode (α := Unit)) (fun _ => 4) (fun _ => 3)
    (fun _ => S.lookupCost) (fun _ => dpPrefixSum)
    (fun _ L fr => L.Ok S.toStorageOps fr ∧ L.numEntries = 4 ∧ L.entryBits = 3)
    (fun h => h)
    (fun _ hi => dpPrefixSum_lt_eight hi)
    (dpPrefixStep S)
    hwrite
    (dpPrefixStep_realizes S)
    (fun hwf hv hi hpref => dpPrefixStep_triple S hwf hv hi hpref)

private theorem dpPrefixTable_lookup_spec (S : StorageBackend)
    (hwrite : ∀ x s, 1 ≤ memoryCost (S.writeProg x) s)
    (hok : concreteLayout.Ok S.toStorageOps concreteMem.frontier) :
    Memory.FramedTriple 16 concreteMem
      (do
        (dpPrefixTable S hwrite).initProg ((), concreteLayout)
        S.lookupProg (concreteLayout, 3))
      (4 * (S.lookupCost + S.writeCost) + S.lookupCost)
      (S.region concreteLayout)
      fun r t => r = 6 ∧ t.frontier = 10 := by
  refine Memory.FramedTriple.bind_same
    (((dpPrefixTable S hwrite).triple_init concreteMem_wf ⟨hok, rfl, rfl⟩).mono le_rfl ?_)
  intro _ t ⟨hfr, _, hrep⟩
  have hok' : concreteLayout.Ok S.toStorageOps t.frontier := hfr ▸ hok
  exact ((S.triple_lookup hok' (by decide)).frame_mono (Set.empty_subset _)).mono
    le_rfl fun r u ⟨hr, hu⟩ =>
      ⟨hr.trans ((hrep 3 (by decide)).trans (by decide : dpPrefixSum 3 = 6)), hu ▸ hfr⟩

example : Memory.FramedTriple 16 concreteMem
    (do
      (dpPrefixTable StorageBackend.bitPacked StorageBackend.bitPacked_one_le_writeMem).initProg
        ((), concreteLayout)
      StorageBackend.bitPacked.lookupProg (concreteLayout, 3))
    26 (StorageBackend.bitPacked.region concreteLayout)
    fun r t => r = 6 ∧ t.frontier = 10 := by
  have hok : concreteLayout.Ok StorageBackend.bitPacked.toStorageOps concreteMem.frontier := by
    simp [packedWords]
  simpa using dpPrefixTable_lookup_spec StorageBackend.bitPacked
    StorageBackend.bitPacked_one_le_writeMem hok

end CslibFrontierTests.WordRAMFourRussiansTable
