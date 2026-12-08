/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Memory.TripleFrame

/-!
# Generic Tabular Storage Backends for the Word RAM

Original Word-RAM infrastructure defining backend-agnostic table layouts (`TableLayout`),
certified `StorageBackend` interfaces (`StorageOps`, `TableLayout.Ok`), and the pure table
representation invariant (`TableRep`, `TableRep.congr`).

`TableLayout.Ok` checks **memory admissibility** (positive word width, `entryBits ≤ wordWidth`,
and packed word footprint fitting below frontier `fr`), while `Memory.FramedTriple` bounds
`Memory.Prog` **memory-query counts** (`lookupCost`, `writeCost`). Native Word-RAM running time
(`O(memoryCost + 1)`) comes from `RealizesBounded` and additionally requires register-fit
(`∀ i, Fits w (encoded i)`); for `entryBits = 0`, memory fits even when `numEntries` exceeds
`2 ^ wordWidth` (for example, `⟨0, 2 ^ 16, 0, 16⟩` satisfies `L.Ok` at frontier `2`).

### Relation to existing table representations

This module models a **single contiguous offset-free lookup table** over `[L.base, L.base +
S.words ...)` whose layout admissibility `L.Ok S fr` depends only on `L` and `fr`. Distinct
specialized representations elsewhere in `CslibFrontier` include:
- `CslibFrontier/DataStructure/Dictionary/WordRAM/FourRussiansProg.lean` (`FRTablesParams`,
  `FRTablesRep`, `initPopSelIterGenProg`): packs three offset-addressed tables under one `base`
  initialized by a fused loop where `findKick` reads `select1` in memory;
- `CslibFrontier/DataStructure/HashFamily/WordRAM/KWise.lean` (`TableRep`),
  `CslibFrontier/DataStructure/HashFamily/WordRAM/ReducedKWise.lean` (`TableRep`), and
  `CslibFrontier/DataStructure/HashFamily/WordRAM/RuntimeReducedKWise/ParamsInit.lean`
  (`initTableGenProg`): fixed-register `Code .exact` / header + word-aligned or non-straddling
  `getLimb` layouts;
- `CslibFrontier/DataStructure/Dictionary/WordRAM/PackedSlice.lean` (`packedView_congr`) and
  `CslibFrontier/Computability/WordRAM/Realization/ArrayFill.lean` (`fillConstProg`): general
  contiguous bit-slice framing and constant array fill.

## Main definitions

* `Cslib.WordRAM.FourRussians.TableLayout`, `Cslib.WordRAM.FourRussians.tableLayoutWords`,
  `Cslib.WordRAM.FourRussians.TableLayout.Ok`: 4-word descriptor `(base, numEntries, entryBits,
  wordWidth)`, its `word_enc_structure` embedding into `Fin 4 → ℕ`, and memory admissibility.
* `Cslib.WordRAM.FourRussians.StorageOps`, `Cslib.WordRAM.FourRussians.StorageOps.region`,
  `Cslib.WordRAM.FourRussians.StorageBackend`: storage interface and certified `RealizesBounded` +
  `Memory.FramedTriple` contracts for `lookupProg` and `writeProg`.
* `Cslib.WordRAM.FourRussians.TableRep`: pure table representation invariant asserting every
  entry `i < L.numEntries` holds `spec i`.

## Main results

* `Cslib.WordRAM.FourRussians.TableRep.congr`: heap-frame congruence on `S.region L`.
-/

namespace Cslib.WordRAM.FourRussians

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory

public section

/-! ## Table layout and backend interface -/

/-- Four-word descriptor `(base, numEntries, entryBits, wordWidth)` for an integer lookup table. -/
structure TableLayout where
  /-- Base word address in Word-RAM memory. -/
  base : ℕ
  /-- Number of logical table entries `[0, numEntries)`. -/
  numEntries : ℕ
  /-- Bit width per logical entry (`entryBits ≤ wordWidth`). -/
  entryBits : ℕ
  /-- Machine word width `w`. -/
  wordWidth : ℕ
  deriving DecidableEq, Repr

/-- Faithful 4-word register embedding of `TableLayout`. -/
word_enc_structure tableLayoutWords : TableLayout where
  base : wordWords, numEntries : wordWords, entryBits : wordWords, wordWidth : wordWords

/-- Pure storage layout operations and `Memory.Prog` read/write primitives for a table backend. -/
structure StorageOps where
  /-- Word footprint `words numEntries entryBits wordWidth`. -/
  words : ℕ → ℕ → ℕ → ℕ
  /-- Pure logical read of entry `i`. -/
  read : TableLayout → (ℕ → ℕ) → ℕ → ℕ
  /-- Pure logical write of `v` at entry `i`. -/
  write : TableLayout → (ℕ → ℕ) → ℕ → ℕ → (ℕ → ℕ)
  /-- Deterministic `Memory.Prog` lookup memory-query count bound. -/
  lookupCost : ℕ
  /-- Deterministic `Memory.Prog` write memory-query count bound. -/
  writeCost : ℕ
  /-- Compiled `Memory.Prog` lookup subroutine taking `(L, i)`. -/
  lookupProg : TableLayout × ℕ → Memory.Prog ℕ
  /-- Compiled `Memory.Prog` write subroutine taking `((L, i), v)`. -/
  writeProg : (TableLayout × ℕ) × ℕ → Memory.Prog Unit

/-- Address interval `[L.base, L.base + S.words L.numEntries L.entryBits L.wordWidth)` owned by a
table under storage backend `S`. -/
@[expose] def StorageOps.region (S : StorageOps) (L : TableLayout) : Set ℕ :=
  Set.Ico L.base (L.base + S.words L.numEntries L.entryBits L.wordWidth)

/-- Memory admissibility predicate (`0 < wordWidth`, `entryBits ≤ wordWidth`, and packed footprint
below `fr`). Separate from Word-RAM register-fit (`∀ i, Fits wordWidth (tableLayoutWords L i)`):
when `entryBits = 0`, `L.Ok` can hold even if `L.numEntries ≥ 2 ^ L.wordWidth`. -/
@[expose] def TableLayout.Ok (S : StorageOps) (L : TableLayout) (fr : ℕ) : Prop :=
  0 < L.wordWidth ∧ L.entryBits ≤ L.wordWidth ∧
    L.base + S.words L.numEntries L.entryBits L.wordWidth ≤ fr

/-- Certified table storage backend pairing `StorageOps` with congruence, read-after-write,
frontier-bounded `RealizesBounded .exact`, and `Memory.FramedTriple` contracts. -/
structure StorageBackend extends StorageOps where
  /-- Every table write issues at least one memory query (enabling loop termination absorption). -/
  one_le_writeMem : ∀ x s, 1 ≤ memoryCost (writeProg x) s
  /-- Logical reads depend only on addresses in `region L`. -/
  read_congr : ∀ {L m₁ m₂ i}, 0 < L.wordWidth → i < L.numEntries →
    (∀ a ∈ toStorageOps.region L, m₁ a = m₂ a) → read L m₁ i = read L m₂ i
  /-- Reading back the index just written returns the written value `< 2 ^ L.entryBits`. -/
  read_write_self : ∀ {L m i v}, 0 < L.wordWidth → L.entryBits ≤ L.wordWidth →
    i < L.numEntries → v < 2 ^ L.entryBits → read L (write L m i v) i = v
  /-- Writing index `i` leaves every distinct entry `j ≠ i` unchanged. -/
  read_write_of_ne : ∀ {L m i j v}, 0 < L.wordWidth → L.entryBits ≤ L.wordWidth →
    i < L.numEntries → j < L.numEntries → i ≠ j → read L (write L m i v) j = read L m j
  /-- Uniform parameter-free frontier-bounded realization of `lookupProg`. -/
  realizes_lookup : RealizesBounded .exact lookupProg
    (appendWords tableLayoutWords (WordEncoding.encode (α := ℕ)))
    (WordEncoding.encode (α := ℕ))
    (fun w (L, i) s => L.wordWidth = w ∧ L.Ok toStorageOps s.frontier ∧ i < L.numEntries)
    (fun _ _ => 0)
  /-- Zero-frame `FramedTriple` memory-query specification of `lookupProg`. -/
  triple_lookup : ∀ {L i s}, L.Ok toStorageOps s.frontier → i < L.numEntries →
    Memory.FramedTriple L.wordWidth s (lookupProg (L, i)) lookupCost ∅
      fun r t => r = read L s.mem i ∧ t = s
  /-- Uniform parameter-free frontier-bounded realization of `writeProg`. -/
  realizes_write : RealizesBounded .exact writeProg
    (appendWords (appendWords tableLayoutWords (WordEncoding.encode (α := ℕ)))
      (WordEncoding.encode (α := ℕ)))
    (WordEncoding.encode (α := Unit))
    (fun w ((L, i), v) s => L.wordWidth = w ∧ L.Ok toStorageOps s.frontier ∧
      i < L.numEntries ∧ v < 2 ^ L.entryBits) (fun _ _ => 0)
  /-- Region-framed `FramedTriple` memory-query specification of `writeProg`. -/
  triple_write : ∀ {L i v s}, L.Ok toStorageOps s.frontier → i < L.numEntries →
    v < 2 ^ L.entryBits → Memory.WellFormed L.wordWidth s →
    Memory.FramedTriple L.wordWidth s (writeProg ((L, i), v)) writeCost (toStorageOps.region L)
      fun _ t => t.frontier = s.frontier ∧ Memory.WellFormed L.wordWidth t ∧
        t.mem = write L s.mem i v

/-! ## Table representation invariant -/

/-- Representation invariant stating that `mem` stores `spec i` at every index `i < L.numEntries`
under storage backend `S`. -/
@[expose] def TableRep (S : StorageBackend) (L : TableLayout)
    (spec : ℕ → ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ i < L.numEntries, S.read L mem i = spec i

/-- `TableRep` depends only on memory words inside `S.region L`. -/
theorem TableRep.congr {S : StorageBackend} {L : TableLayout} {spec : ℕ → ℕ}
    {m₁ m₂ : ℕ → ℕ} (hw : 0 < L.wordWidth) (h : TableRep S L spec m₁)
    (heq : ∀ a ∈ S.region L, m₂ a = m₁ a) : TableRep S L spec m₂ :=
  fun i hi => (S.read_congr hw hi heq).trans (h i hi)

end

end Cslib.WordRAM.FourRussians
