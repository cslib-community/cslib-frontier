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

/-!
# Four-Russians Packed Storage Regression Tests

Tests `StorageBackend.bitPacked` lookup, write, word-straddling access at `w = 7`, and the zero-bit
memory-admissibility boundary.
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

end CslibFrontierTests.WordRAMFourRussiansTable
