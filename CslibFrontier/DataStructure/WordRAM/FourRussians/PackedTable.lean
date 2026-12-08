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
import CslibFrontier.Tactic.Realize

/-!
# Bit-Packed Storage Backend for Four-Russians Lookup Tables

Instantiates `Cslib.WordRAM.FourRussians.StorageBackend` with the overflow-free bit-packed array
primitives from `CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg`, yielding
`StorageBackend.bitPacked` with `2`-query lookup and `4`-query write costs.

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

public section

/-- Bit-packed storage backend storing `L.numEntries` entries of `L.entryBits` bits in
`packedWords L.numEntries L.entryBits L.wordWidth` machine words, with `2`-query lookup and
`4`-query write costs. -/
def _root_.Cslib.WordRAM.FourRussians.StorageBackend.bitPacked : StorageBackend where
  toStorageOps := bitPackedOps
  one_le_writeMem x s := by
    rcases x with ⟨⟨L, i⟩, v⟩
    change 1 ≤ memoryCost (writePackedProg L.base 0 L.entryBits L.wordWidth i v) s
    rw [memoryCost_writePackedProg]
    decide
  read_congr {L m₁ m₂ i} hw hi hmem := by
    dsimp only [bitPackedOps, StorageOps.region] at hmem ⊢
    exact readPacked_congr hw (fun _ ha => hmem _ ha) hi
  read_write_self {_ _ _ _} _ _ _ hv := readPacked_writePacked_self _ _ _ _ _ hv
  read_write_of_ne {_ _ _ _ _} hw _ _ _ hne := readPacked_writePacked_of_ne hw _ hne.symm _
  realizes_lookup := bitPacked_realizes_lookup
  triple_lookup {L i s} hok hi := by
    have hfr : L.base + 0 + packedWords L.numEntries L.entryBits L.wordWidth ≤ s.frontier := by
      simpa [bitPackedOps, Nat.add_zero] using hok.2.2
    refine (framedTriple_readPackedGen hok.1 hi hfr).mono le_rfl ?_
    rintro _ _ ⟨hr, rfl⟩
    exact ⟨by simpa [bitPackedOps, Nat.add_zero] using hr, rfl⟩
  realizes_write := bitPacked_realizes_write
  triple_write {L i v s} hok hi hv hwf := by
    have hfr : L.base + 0 + packedWords L.numEntries L.entryBits L.wordWidth ≤ s.frontier := by
      simpa [bitPackedOps, Nat.add_zero] using hok.2.2
    have hsub : Set.Ico (L.base + 0)
        (L.base + 0 + packedWords L.numEntries L.entryBits L.wordWidth) ⊆
        bitPackedOps.region L := by
      intro a ha
      simpa [bitPackedOps, StorageOps.region, Nat.add_zero] using ha
    refine (framedTriple_writePackedGen hok.1 hok.2.1 hi hwf hfr hsub).mono le_rfl ?_
    rintro _ _ ⟨_, rfl⟩
    refine ⟨rfl, wellFormed_writePacked hok.2.1 hwf, ?_⟩
    simp

/-- `StorageBackend.bitPacked` allocates `packedWords numEntries entryBits wordWidth` machine
words. -/
@[simp] theorem _root_.Cslib.WordRAM.FourRussians.StorageBackend.bitPacked_words
    (numEntries entryBits wordWidth : ℕ) :
    StorageBackend.bitPacked.words numEntries entryBits wordWidth =
      packedWords numEntries entryBits wordWidth := by rfl

/-- `StorageBackend.bitPacked` reads entry `i` via `readPacked`. -/
@[simp] theorem _root_.Cslib.WordRAM.FourRussians.StorageBackend.bitPacked_read
    (L : TableLayout) (mem : ℕ → ℕ) (i : ℕ) :
    StorageBackend.bitPacked.read L mem i =
      readPacked L.base L.entryBits L.wordWidth mem i := by rfl

/-- `StorageBackend.bitPacked` writes `v` at entry `i` via `writePacked`. -/
@[simp] theorem _root_.Cslib.WordRAM.FourRussians.StorageBackend.bitPacked_write
    (L : TableLayout) (mem : ℕ → ℕ) (i v : ℕ) :
    StorageBackend.bitPacked.write L mem i v =
      writePacked L.base L.entryBits L.wordWidth mem i v := by rfl

/-- `StorageBackend.bitPacked` performs lookups in `2` memory queries. -/
@[simp] theorem _root_.Cslib.WordRAM.FourRussians.StorageBackend.bitPacked_lookupCost :
    StorageBackend.bitPacked.lookupCost = 2 := by rfl

/-- `StorageBackend.bitPacked` performs writes in `4` memory queries. -/
@[simp] theorem _root_.Cslib.WordRAM.FourRussians.StorageBackend.bitPacked_writeCost :
    StorageBackend.bitPacked.writeCost = 4 := by rfl

/-- `StorageBackend.bitPacked` executes `lookupProg` via `readPackedGenProg`. -/
@[simp] theorem _root_.Cslib.WordRAM.FourRussians.StorageBackend.bitPacked_lookupProg
    (L : TableLayout) (i : ℕ) :
    StorageBackend.bitPacked.lookupProg (L, i) =
      readPackedGenProg (((L.base, 0), (L.entryBits, L.wordWidth)), i) := by rfl

/-- `StorageBackend.bitPacked` executes `writeProg` via `writePackedGenProg`. -/
@[simp] theorem _root_.Cslib.WordRAM.FourRussians.StorageBackend.bitPacked_writeProg
    (L : TableLayout) (i v : ℕ) :
    StorageBackend.bitPacked.writeProg ((L, i), v) =
      writePackedGenProg ((((L.base, 0), (L.entryBits, L.wordWidth)), i), v) := by rfl

/-- `StorageBackend.bitPacked` owns `[L.base, L.base + packedWords ...)` in memory. -/
@[simp] theorem _root_.Cslib.WordRAM.FourRussians.StorageBackend.bitPacked_region
    (L : TableLayout) :
    StorageBackend.bitPacked.region L =
      Set.Ico L.base (L.base + packedWords L.numEntries L.entryBits L.wordWidth) := by rfl

/-- `TableLayout.Ok` specialized to `StorageBackend.bitPacked`. -/
@[simp] theorem _root_.Cslib.WordRAM.FourRussians.StorageBackend.bitPacked_ok
    (L : TableLayout) (fr : ℕ) :
    L.Ok StorageBackend.bitPacked.toStorageOps fr ↔
      0 < L.wordWidth ∧ L.entryBits ≤ L.wordWidth ∧
        L.base + packedWords L.numEntries L.entryBits L.wordWidth ≤ fr := by rfl

end

end Cslib.DataStructure.WordRAM.FourRussians

