/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.FourRussians.Table
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic

/-!
# Bit-Packed Storage Backend for Four-Russians Lookup Tables

Instantiates `Cslib.WordRAM.FourRussians.StorageBackend` with the overflow-free bit-packed array
primitives from `CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg`, yielding
`StorageBackend.bitPacked` with `2`-query lookup and `4`-query write bounds.

## Main definitions

* `Cslib.WordRAM.FourRussians.StorageBackend.bitPacked`: certified `StorageBackend`
  storing `L.numEntries` entries of `L.entryBits` bits in `packedWords L.numEntries L.entryBits
  L.wordWidth` machine words.
-/

namespace Cslib.DataStructure.WordRAM.FourRussians

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.WordRAM.FourRussians
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

private abbrev eN := WordEncoding.encode (α := ℕ)
private abbrev eU := WordEncoding.encode (α := Unit)

private abbrev bitPackedOps : StorageOps where
  words := packedWords
  read L mem i := readPacked L.base L.entryBits L.wordWidth mem i
  write L mem i v := writePacked L.base L.entryBits L.wordWidth mem i v
  lookupCost := 2
  writeCost := 4
  lookupProg := fun (L, i) => readPackedGenProg (((L.base, 0), (L.entryBits, L.wordWidth)), i)
  writeProg := fun ((L, i), v) =>
    writePackedGenProg ((((L.base, 0), (L.entryBits, L.wordWidth)), i), v)

private theorem bitPacked_realizes_lookup :
    RealizesBounded .exact bitPackedOps.lookupProg
      (appendWords tableLayoutWords eN) eN
      (fun w (L, i) s => L.wordWidth = w ∧ L.Ok bitPackedOps s.frontier ∧ i < L.numEntries)
      (fun _ _ => 0) := by
  dsimp only [bitPackedOps, eN]
  realize [realizesBounded_readPackedGen]
  obtain ⟨rfl, ⟨hw, hkw, hfr⟩, hi⟩ := h
  refine ⟨d.1.numEntries, rfl, hw, hkw, hi, ?_⟩
  have hfr' : d.1.base + 0 + packedWords d.1.numEntries d.1.entryBits d.1.wordWidth ≤
      s.frontier := by
    simpa [bitPackedOps, Nat.add_zero] using hfr
  exact hfr'.trans_lt hmem.frontier_fits

private theorem bitPacked_realizes_write :
    RealizesBounded .exact bitPackedOps.writeProg
      (appendWords (appendWords tableLayoutWords eN) eN) eU
      (fun w ((L, i), v) s => L.wordWidth = w ∧ L.Ok bitPackedOps s.frontier ∧
        i < L.numEntries ∧ v < 2 ^ L.entryBits) (fun _ _ => 0) := by
  dsimp only [bitPackedOps, eN, eU]
  realize [realizesBounded_writePackedGen]
  obtain ⟨rfl, ⟨hw, hkw, hfr⟩, hi, _⟩ := h
  refine ⟨d.1.1.numEntries, rfl, hw, hkw, hi, ?_⟩
  have hfr' : d.1.1.base + 0 + packedWords d.1.1.numEntries d.1.1.entryBits d.1.1.wordWidth ≤
      s.frontier := by
    simpa [bitPackedOps, Nat.add_zero] using hfr
  exact hfr'.trans_lt hmem.frontier_fits

end Cslib.DataStructure.WordRAM.FourRussians

namespace Cslib.WordRAM.FourRussians

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.WordRAM.FourRussians

public section

/-- Bit-packed storage backend storing `L.numEntries` entries of `L.entryBits` bits in
`packedWords L.numEntries L.entryBits L.wordWidth` machine words, with `2`-query lookup and
`4`-query write bounds. -/
def StorageBackend.bitPacked : StorageBackend where
  toStorageOps := bitPackedOps
  read_congr hw hi hmem := readPacked_congr hw (fun _ ha => hmem _ ha) hi
  read_write_self {_ _ _ _} _ _ _ hv := readPacked_writePacked_self _ _ _ _ _ hv
  read_write_of_ne {_ _ _ _ _} hw _ _ _ hne := readPacked_writePacked_of_ne hw _ hne.symm _
  realizes_lookup := bitPacked_realizes_lookup
  triple_lookup hok hi := by
    obtain ⟨hw, _, hfr⟩ := hok
    exact framedTriple_readPacked0 hw hi hfr
  realizes_write := bitPacked_realizes_write
  triple_write hok hi _hv hwf := by
    obtain ⟨hw, hkw, hfr⟩ := hok
    exact (framedTriple_writePacked0 hw hkw hi hwf hfr subset_rfl).mono le_rfl
      fun _ _ ⟨_, ht⟩ => ht ▸ ⟨rfl, wellFormed_writePacked hkw hwf, rfl⟩

/-- `StorageBackend.bitPacked` allocates `packedWords numEntries entryBits wordWidth` machine
words. -/
@[simp] theorem StorageBackend.bitPacked_words (numEntries entryBits wordWidth : ℕ) :
    StorageBackend.bitPacked.words numEntries entryBits wordWidth =
      packedWords numEntries entryBits wordWidth := by rfl

/-- `StorageBackend.bitPacked` reads entry `i` via `readPacked`. -/
@[simp] theorem StorageBackend.bitPacked_read (L : TableLayout) (mem : ℕ → ℕ) (i : ℕ) :
    StorageBackend.bitPacked.read L mem i =
      readPacked L.base L.entryBits L.wordWidth mem i := by rfl

/-- `StorageBackend.bitPacked` writes `v` at entry `i` via `writePacked`. -/
@[simp] theorem StorageBackend.bitPacked_write (L : TableLayout) (mem : ℕ → ℕ) (i v : ℕ) :
    StorageBackend.bitPacked.write L mem i v =
      writePacked L.base L.entryBits L.wordWidth mem i v := by rfl

/-- `StorageBackend.bitPacked` performs lookups in `2` memory queries. -/
@[simp] theorem StorageBackend.bitPacked_lookupCost :
    StorageBackend.bitPacked.lookupCost = 2 := by rfl

/-- `StorageBackend.bitPacked` performs writes in `4` memory queries. -/
@[simp] theorem StorageBackend.bitPacked_writeCost :
    StorageBackend.bitPacked.writeCost = 4 := by rfl

/-- `StorageBackend.bitPacked` executes `lookupProg` via `readPackedGenProg`. -/
@[simp] theorem StorageBackend.bitPacked_lookupProg (L : TableLayout) (i : ℕ) :
    StorageBackend.bitPacked.lookupProg (L, i) =
      readPackedGenProg (((L.base, 0), (L.entryBits, L.wordWidth)), i) := by rfl

/-- `StorageBackend.bitPacked` executes `writeProg` via `writePackedGenProg`. -/
@[simp] theorem StorageBackend.bitPacked_writeProg (L : TableLayout) (i v : ℕ) :
    StorageBackend.bitPacked.writeProg ((L, i), v) =
      writePackedGenProg ((((L.base, 0), (L.entryBits, L.wordWidth)), i), v) := by rfl

/-- `StorageBackend.bitPacked` owns `[L.base, L.base + packedWords ...)` in memory. -/
@[simp] theorem StorageBackend.bitPacked_region (L : TableLayout) :
    StorageBackend.bitPacked.region L =
      Set.Ico L.base (L.base + packedWords L.numEntries L.entryBits L.wordWidth) := by rfl

/-- `TableLayout.Ok` specialized to `StorageBackend.bitPacked`. -/
@[simp] theorem StorageBackend.bitPacked_ok (L : TableLayout) (fr : ℕ) :
    L.Ok StorageBackend.bitPacked.toStorageOps fr ↔
      0 < L.wordWidth ∧ L.entryBits ≤ L.wordWidth ∧
        L.base + packedWords L.numEntries L.entryBits L.wordWidth ≤ fr := by rfl

/-- Every `StorageBackend.bitPacked` write issues at least one memory query. -/
theorem StorageBackend.bitPacked_one_le_writeMem (x : (TableLayout × ℕ) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (StorageBackend.bitPacked.writeProg x) s := by
  rcases x with ⟨⟨L, i⟩, v⟩
  rw [StorageBackend.bitPacked_writeProg, memoryCost_writePackedGen]
  decide

end

end Cslib.WordRAM.FourRussians
