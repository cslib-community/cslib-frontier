/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Absorb
public import CslibFrontier.Computability.WordRAM.Realization.RWConfined
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.LoopFrame
import CslibFrontier.Computability.WordRAM.Realization.Structure

/-!
# Generic Tabular Storage Backends and `Tabulatable` Initialization Contracts

Original Word-RAM infrastructure defining backend-agnostic table layouts (`TableLayout`),
certified `StorageBackend` interfaces (with `StorageBackend.wordAligned` built directly on
`Memory.read`/`Memory.write`), `TableRep`, and the `Tabulatable` contract for deterministic
table builders (`Tabulatable.ofStep`, `Tabulatable.ofPointwise`, `framedTriple_tableLookup`).

## Main definitions

* `Cslib.WordRAM.FourRussians.TableLayout`, `Cslib.WordRAM.FourRussians.tableLayoutWords`,
  `Cslib.WordRAM.FourRussians.TableLayout.Ok`: 4-word descriptor `(base, numEntries, entryBits,
  wordWidth)`, its embedding into `Fin 4 → ℕ`, and frontier/width validity.
* `Cslib.WordRAM.FourRussians.StorageOps`, `Cslib.WordRAM.FourRussians.StorageOps.region`,
  `Cslib.WordRAM.FourRussians.StorageBackend`: storage interface and certified `RealizesBounded` +
  `Memory.FramedTriple` contracts for `lookupProg` and `writeProg`.
* `Cslib.WordRAM.FourRussians.StorageBackend.wordAligned`: plain word-per-entry backend.
* `Cslib.WordRAM.FourRussians.TableRep`, `Cslib.WordRAM.FourRussians.Tabulatable`: pure table
  representation invariant and compiled initialization specification.

## Main results

* `Cslib.WordRAM.FourRussians.TableRep.congr`: heap-frame congruence on `S.region L`.
* `Cslib.WordRAM.FourRussians.framedTriple_tableLookup`: zero-frame `O(1)` lookup specification
  against `spec`.
* `Cslib.WordRAM.FourRussians.Tabulatable.ofStep`,
  `Cslib.WordRAM.FourRussians.Tabulatable.ofPointwise`: iterative DP/Gray-code and pointwise
  `Tabulatable` builders certified via `RealizesBounded.iterate₀` and `Memory.FramedTriple`.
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
@[expose] def tableLayoutWords : TableLayout ↪ (Fin 4 → ℕ) where
  toFun L := ![L.base, L.numEntries, L.entryBits, L.wordWidth]
  inj' L₁ L₂ h := by
    have h0 : L₁.base = L₂.base := congrFun h 0
    have h1 : L₁.numEntries = L₂.numEntries := congrFun h 1
    have h2 : L₁.entryBits = L₂.entryBits := congrFun h 2
    have h3 : L₁.wordWidth = L₂.wordWidth := congrFun h 3
    cases L₁
    cases L₂
    simp only at h0 h1 h2 h3
    subst h0 h1 h2 h3
    rfl

/-- Pure storage layout operations and `Memory.Prog` read/write primitives for a table backend. -/
structure StorageOps where
  /-- Word footprint `words numEntries entryBits wordWidth`. -/
  words : ℕ → ℕ → ℕ → ℕ
  /-- Pure logical read of entry `i`. -/
  read : TableLayout → (ℕ → ℕ) → ℕ → ℕ
  /-- Pure logical write of `v` at entry `i`. -/
  write : TableLayout → (ℕ → ℕ) → ℕ → ℕ → (ℕ → ℕ)
  /-- Deterministic `Memory.Prog` lookup cost upper bound. -/
  lookupCost : ℕ
  /-- Deterministic `Memory.Prog` write cost upper bound. -/
  writeCost : ℕ
  /-- Compiled `Memory.Prog` lookup subroutine taking `(L, i)`. -/
  lookupProg : TableLayout × ℕ → Memory.Prog ℕ
  /-- Compiled `Memory.Prog` write subroutine taking `((L, i), v)`. -/
  writeProg : (TableLayout × ℕ) × ℕ → Memory.Prog Unit

/-- Address interval `[L.base, L.base + S.words L.numEntries L.entryBits L.wordWidth)` owned by a
table under storage backend `S`. -/
@[expose] def StorageOps.region (S : StorageOps) (L : TableLayout) : Set ℕ :=
  Set.Ico L.base (L.base + S.words L.numEntries L.entryBits L.wordWidth)

/-- Layout, bit-width, and frontier admissibility predicate for `TableLayout` under `S`. -/
@[expose] def TableLayout.Ok (S : StorageOps) (L : TableLayout) (fr : ℕ) : Prop :=
  0 < L.wordWidth ∧ L.entryBits ≤ L.wordWidth ∧
    L.base + S.words L.numEntries L.entryBits L.wordWidth ≤ fr

/-- Certified table storage backend pairing `StorageOps` with congruence, read-after-write,
frontier-bounded `RealizesBounded .exact`, and `Memory.FramedTriple` contracts. -/
structure StorageBackend extends StorageOps where
  /-- Every table write issues at least one memory query (enabling `RealizesBounded.iterate₀`). -/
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
  /-- Zero-frame `FramedTriple` specification of `lookupProg`. -/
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
  /-- Region-framed `FramedTriple` specification of `writeProg`. -/
  triple_write : ∀ {L i v s}, L.Ok toStorageOps s.frontier → i < L.numEntries →
    v < 2 ^ L.entryBits → Memory.WellFormed L.wordWidth s →
    Memory.FramedTriple L.wordWidth s (writeProg ((L, i), v)) writeCost (toStorageOps.region L)
      fun _ t => t.frontier = s.frontier ∧ Memory.WellFormed L.wordWidth t ∧
        t.mem = write L s.mem i v

/-! ## Word-aligned storage backend -/

end

private abbrev wordAlignedOps : StorageOps where
  words numEntries _ _ := numEntries
  read L mem i := mem (L.base + i)
  write L mem i v := Function.update mem (L.base + i) v
  lookupCost := 1
  writeCost := 1
  lookupProg := fun (L, i) => Memory.read (L.base + i)
  writeProg := fun ((L, i), v) => Memory.write (L.base + i) v

private theorem wordAligned_realizes_lookup :
    RealizesBounded .exact wordAlignedOps.lookupProg
      (appendWords tableLayoutWords (WordEncoding.encode (α := ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w (L, i) s => L.wordWidth = w ∧ L.Ok wordAlignedOps s.frontier ∧ i < L.numEntries)
      (fun _ _ => 0) := by
  realize
  obtain ⟨rfl, hok, hi⟩ := h
  obtain ⟨_, _, hfr⟩ := hok
  dsimp only [wordAlignedOps] at hfr
  have hlt : d.1.base + d.2 < s.frontier := by omega
  have hfit : s.frontier < 2 ^ d.1.wordWidth := hmem.frontier_fits
  exact hlt.trans hfit

private theorem wordAligned_realizes_write :
    RealizesBounded .exact wordAlignedOps.writeProg
      (appendWords (appendWords tableLayoutWords (WordEncoding.encode (α := ℕ)))
        (WordEncoding.encode (α := ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w ((L, i), v) s => L.wordWidth = w ∧ L.Ok wordAlignedOps s.frontier ∧
        i < L.numEntries ∧ v < 2 ^ L.entryBits) (fun _ _ => 0) := by
  realize
  rcases d with ⟨⟨L, i⟩, v⟩
  dsimp only at *
  obtain ⟨rfl, hok, hi, _⟩ := h
  obtain ⟨_, _, hfr⟩ := hok
  dsimp only [wordAlignedOps] at hfr
  have hlt : L.base + i < s.frontier := by omega
  have hfit : s.frontier < 2 ^ L.wordWidth := hmem.frontier_fits
  exact hlt.trans hfit

public section

/-- Word-aligned backend storing entry `i < L.numEntries` directly at word address `L.base + i`
with `1`-query lookup and `1`-query write. -/
def StorageBackend.wordAligned : StorageBackend where
  toStorageOps := wordAlignedOps
  one_le_writeMem _ _ := le_rfl
  read_congr {L m₁ m₂ i} _ hi hmem := by
    have : L.base + i ∈ wordAlignedOps.region L := ⟨Nat.le_add_right _ _, by
      dsimp only [wordAlignedOps]
      omega⟩
    exact hmem (L.base + i) this
  read_write_self {_ _ _ _} _ _ _ _ := Function.update_self ..
  read_write_of_ne {_ _ _ _ _} _ _ _ _ hne := Function.update_of_ne (by omega) ..
  realizes_lookup := wordAligned_realizes_lookup
  triple_lookup {L i s} hok hi := by
    have ha : L.base + i < s.frontier := by
      have := hok.2.2
      dsimp only [wordAlignedOps] at this
      omega
    exact Memory.FramedTriple.read ha ⟨rfl, rfl⟩
  realizes_write := wordAligned_realizes_write
  triple_write {L i v s} hok hi hv hwf := by
    have ha : L.base + i < s.frontier := by
      have := hok.2.2
      dsimp only [wordAlignedOps] at this
      omega
    have hfit : Fits L.wordWidth v := hv.trans_le (Nat.pow_le_pow_right two_pos hok.2.1)
    have haS : L.base + i ∈ wordAlignedOps.region L := ⟨Nat.le_add_right _ _, by
      dsimp only [wordAlignedOps]
      omega⟩
    exact Memory.FramedTriple.write ha hfit haS
      ⟨rfl, hwf.step (o := .write (L.base + i) v) ⟨ha, hfit⟩, rfl⟩

/-- `StorageBackend.wordAligned` allocates `numEntries` machine words. -/
@[simp] theorem StorageBackend.wordAligned_words (numEntries entryBits wordWidth : ℕ) :
    StorageBackend.wordAligned.words numEntries entryBits wordWidth = numEntries := by rfl

/-- `StorageBackend.wordAligned` reads address `L.base + i`. -/
@[simp] theorem StorageBackend.wordAligned_read (L : TableLayout) (mem : ℕ → ℕ) (i : ℕ) :
    StorageBackend.wordAligned.read L mem i = mem (L.base + i) := by rfl

/-- `StorageBackend.wordAligned` writes `v` at address `L.base + i`. -/
@[simp] theorem StorageBackend.wordAligned_write (L : TableLayout) (mem : ℕ → ℕ) (i v : ℕ) :
    StorageBackend.wordAligned.write L mem i v = Function.update mem (L.base + i) v := by rfl

/-- `StorageBackend.wordAligned` performs lookups in `1` memory query. -/
@[simp] theorem StorageBackend.wordAligned_lookupCost :
    StorageBackend.wordAligned.lookupCost = 1 := by rfl

/-- `StorageBackend.wordAligned` performs writes in `1` memory query. -/
@[simp] theorem StorageBackend.wordAligned_writeCost :
    StorageBackend.wordAligned.writeCost = 1 := by rfl

/-- `StorageBackend.wordAligned` executes `lookupProg` as `Memory.read (L.base + i)`. -/
@[simp] theorem StorageBackend.wordAligned_lookupProg (L : TableLayout) (i : ℕ) :
    StorageBackend.wordAligned.lookupProg (L, i) = Memory.read (L.base + i) := by rfl

/-- `StorageBackend.wordAligned` executes `writeProg` as `Memory.write (L.base + i) v`. -/
@[simp] theorem StorageBackend.wordAligned_writeProg (L : TableLayout) (i v : ℕ) :
    StorageBackend.wordAligned.writeProg ((L, i), v) = Memory.write (L.base + i) v := by rfl

/-- `StorageBackend.wordAligned` owns the address interval `[L.base, L.base + L.numEntries)`. -/
@[simp] theorem StorageBackend.wordAligned_region (L : TableLayout) :
    StorageBackend.wordAligned.region L = Set.Ico L.base (L.base + L.numEntries) := by rfl

/-- `TableLayout.Ok` specialized to `StorageBackend.wordAligned`. -/
@[simp] theorem StorageBackend.wordAligned_ok (L : TableLayout) (fr : ℕ) :
    L.Ok StorageBackend.wordAligned.toStorageOps fr ↔
      0 < L.wordWidth ∧ L.entryBits ≤ L.wordWidth ∧ L.base + L.numEntries ≤ fr := by rfl

/-! ## Table representation invariant and `Tabulatable` builders -/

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

/-- Framed `O(1)` lookup specification for a table satisfying `TableRep S L spec s.mem`. -/
theorem framedTriple_tableLookup {S : StorageBackend} {L : TableLayout} {spec : ℕ → ℕ}
    {i : ℕ} {s : Memory.State} (hok : L.Ok S.toStorageOps s.frontier) (hi : i < L.numEntries)
    (hrep : TableRep S L spec s.mem) :
    Memory.FramedTriple L.wordWidth s (S.lookupProg (L, i)) S.lookupCost ∅
      fun r t => r = spec i ∧ t = s :=
  (S.triple_lookup hok hi).mono le_rfl fun _ _ ⟨hr, ht⟩ => ⟨hr.trans (hrep i hi), ht⟩

/-- Compiled deterministic builder contract for a family of lookup tables indexed by configuration
`Cfg` under storage backend `S`. -/
structure Tabulatable (S : StorageBackend) {Cfg : Type} {kCfg : ℕ}
    (cfgEnc : Cfg ↪ (Fin kCfg → ℕ)) (numEntries entryBits buildCost : Cfg → ℕ)
    (spec : Cfg → ℕ → ℕ) where
  /-- Validity predicate relating configuration `cfg`, layout `L`, and memory frontier `fr`. -/
  valid : Cfg → TableLayout → ℕ → Prop
  /-- Validity implies layout admissibility and exact entry count / entry bit width. -/
  valid_ok : ∀ {cfg L fr}, valid cfg L fr →
    L.Ok S.toStorageOps fr ∧ L.numEntries = numEntries cfg ∧ L.entryBits = entryBits cfg
  /-- All table outputs fit in `entryBits cfg` bits. -/
  spec_lt : ∀ {cfg L fr i}, valid cfg L fr → i < numEntries cfg →
    spec cfg i < 2 ^ entryBits cfg
  /-- Compiled `Memory.Prog` initializer filling `[0, numEntries cfg)`. -/
  initProg : Cfg × TableLayout → Memory.Prog Unit
  /-- Uniform parameter-free `RealizesBounded .exact` certificate for `initProg`. -/
  realizes_init : RealizesBounded .exact initProg
    (appendWords cfgEnc tableLayoutWords) (WordEncoding.encode (α := Unit))
    (fun w (cfg, L) s => L.wordWidth = w ∧ valid cfg L s.frontier) (fun _ _ => 0)
  /-- Region-framed `FramedTriple` specification for `initProg`. -/
  triple_init : ∀ {cfg L s}, Memory.WellFormed L.wordWidth s → valid cfg L s.frontier →
    Memory.FramedTriple L.wordWidth s (initProg (cfg, L)) (buildCost cfg) (S.region L)
      fun _ t => t.frontier = s.frontier ∧ Memory.WellFormed L.wordWidth t ∧
        TableRep S L (spec cfg) t.mem

end

private abbrev stepWriteBody (S : StorageBackend) {Cfg : Type}
    (stepProg : (Cfg × TableLayout) × ℕ → Memory.Prog ℕ) :
    (Cfg × TableLayout) × ℕ → Memory.Prog ℕ :=
  fun x =>
    Prod.casesOn x.1 fun _ L => do
      let v ← stepProg x
      S.writeProg ((L, x.2), v)
      pure (x.2 + 1)

private theorem stepWriteBody_framed {S : StorageBackend} {Cfg : Type}
    {numEntries entryBits stepCost : Cfg → ℕ} {spec : Cfg → ℕ → ℕ}
    {valid : Cfg → TableLayout → ℕ → Prop}
    (valid_ok : ∀ cfg L fr, valid cfg L fr →
      L.Ok S.toStorageOps fr ∧ L.numEntries = numEntries cfg ∧ L.entryBits = entryBits cfg)
    (spec_lt : ∀ cfg L fr i, valid cfg L fr → i < numEntries cfg →
      spec cfg i < 2 ^ entryBits cfg)
    (stepProg : (Cfg × TableLayout) × ℕ → Memory.Prog ℕ)
    (triple_step : ∀ cfg L i s, Memory.WellFormed L.wordWidth s → valid cfg L s.frontier →
      i < numEntries cfg → (∀ j < i, S.read L s.mem j = spec cfg j) →
      Memory.FramedTriple L.wordWidth s (stepProg ((cfg, L), i)) (stepCost cfg) (S.region L)
        fun v t => t.frontier = s.frontier ∧ Memory.WellFormed L.wordWidth t ∧
          v = spec cfg i ∧ ∀ j < i, S.read L t.mem j = spec cfg j)
    {cfg : Cfg} {L : TableLayout} {i : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed L.wordWidth s) (hv : valid cfg L s.frontier)
    (hi : i < numEntries cfg) (hpref : ∀ j < i, S.read L s.mem j = spec cfg j) :
    Memory.FramedTriple L.wordWidth s (stepWriteBody S stepProg ((cfg, L), i))
      (stepCost cfg + S.writeCost) (S.region L) fun r t =>
      r = i + 1 ∧ t.frontier = s.frontier ∧ Memory.WellFormed L.wordWidth t ∧
      ∀ j < i + 1, S.read L t.mem j = spec cfg j := by
  obtain ⟨hok, hnum, hbits⟩ := valid_ok cfg L s.frontier hv
  have hs := triple_step cfg L i s hwf hv hi hpref
  refine Memory.FramedTriple.bind_same (hs.mono le_rfl ?_)
  intro v t₁ ⟨hfr₁, hwf₁, hv_eq, hpref₁⟩
  have hok₁ : L.Ok S.toStorageOps t₁.frontier := hfr₁.symm ▸ hok
  have hiL : i < L.numEntries := hnum ▸ hi
  have hv_lt : v < 2 ^ L.entryBits := hv_eq ▸ hbits ▸ spec_lt cfg L s.frontier i hv hi
  have hw := S.triple_write hok₁ hiL hv_lt hwf₁
  refine Memory.FramedTriple.bind_same (c₂ := 0) (hw.mono le_rfl ?_)
  intro _ t₂ ⟨hfr₂, hwf₂, hmem₂⟩
  refine Memory.FramedTriple.pure ?_
  refine ⟨rfl, hfr₂.trans hfr₁, hwf₂, fun j hj => ?_⟩
  rw [hmem₂]
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hj_lt
  · exact (S.read_write_self (m := t₁.mem) hok.1 hok.2.1 hiL hv_lt).trans hv_eq
  · have hjm : j < L.numEntries := hnum ▸ (hj_lt.trans hi)
    rw [S.read_write_of_ne hok.1 hok.2.1 hiL hjm (by omega)]
    exact hpref₁ j hj_lt

private theorem stepWriteLoop_framed {S : StorageBackend} {Cfg : Type}
    {numEntries entryBits stepCost : Cfg → ℕ} {spec : Cfg → ℕ → ℕ}
    {valid : Cfg → TableLayout → ℕ → Prop}
    (valid_ok : ∀ cfg L fr, valid cfg L fr →
      L.Ok S.toStorageOps fr ∧ L.numEntries = numEntries cfg ∧ L.entryBits = entryBits cfg)
    (spec_lt : ∀ cfg L fr i, valid cfg L fr → i < numEntries cfg →
      spec cfg i < 2 ^ entryBits cfg)
    (stepProg : (Cfg × TableLayout) × ℕ → Memory.Prog ℕ)
    (triple_step : ∀ cfg L i s, Memory.WellFormed L.wordWidth s → valid cfg L s.frontier →
      i < numEntries cfg → (∀ j < i, S.read L s.mem j = spec cfg j) →
      Memory.FramedTriple L.wordWidth s (stepProg ((cfg, L), i)) (stepCost cfg) (S.region L)
        fun v t => t.frontier = s.frontier ∧ Memory.WellFormed L.wordWidth t ∧
          v = spec cfg i ∧ ∀ j < i, S.read L t.mem j = spec cfg j)
    {cfg : Cfg} {L : TableLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.wordWidth s) (hv : valid cfg L s.frontier) :
    let safeStep := fun w ((cfg, L), i) u => L.wordWidth = w ∧ valid cfg L u.frontier ∧
      Memory.WellFormed w u ∧ i < numEntries cfg ∧ ∀ j < i, S.read L u.mem j = spec cfg j
    iterationSafe (stepWriteBody S stepProg) safeStep L.wordWidth (cfg, L) (numEntries cfg) 0 s ∧
    Memory.FramedTriple L.wordWidth s
      (iterate (stepWriteBody S stepProg) (cfg, L) (numEntries cfg) 0)
      (numEntries cfg * (stepCost cfg + S.writeCost)) (S.region L) fun r t =>
      r = numEntries cfg ∧ t.frontier = s.frontier ∧ Memory.WellFormed L.wordWidth t ∧
      TableRep S L (spec cfg) t.mem := by
  intro safeStep
  have hlp := iterate_framedTriple_of_step (stepWriteBody S stepProg) safeStep
    L.wordWidth (cfg, L) (stepCost cfg + S.writeCost) (numEntries cfg)
    (fun k r t => r = k ∧ t.frontier = s.frontier ∧ Memory.WellFormed L.wordWidth t ∧
      ∀ j < k, S.read L t.mem j = spec cfg j)
    (S.region L)
    (fun k hk r t ⟨hr, hfr, hwft, hpref⟩ => by
      subst hr
      have hv_t : valid cfg L t.frontier := hfr.symm ▸ hv
      refine ⟨fun _ => ⟨rfl, hv_t, hwft, hk, hpref⟩, ?_⟩
      refine (stepWriteBody_framed valid_ok spec_lt stepProg triple_step
        hwft hv_t hk hpref).mono
        le_rfl fun r' t' ⟨hr', hfr', hwf', hpref'⟩ =>
        ⟨hr', hfr'.trans hfr, hwf', hpref'⟩)
    0 s ⟨rfl, rfl, hwf, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  have hnum := (valid_ok cfg L s.frontier hv).2.1
  refine ⟨hlp.1, hlp.2.mono (by rw [Nat.mul_comm]) fun r t ⟨hr, hfr, hwft, hmem⟩ =>
    ⟨hr, hfr, hwft, fun j hj => hmem j (hnum ▸ hj)⟩⟩

private theorem stepWrite_write_realizes {S : StorageBackend} {Cfg : Type} {kCfg : ℕ}
    (cfgEnc : Cfg ↪ (Fin kCfg → ℕ)) :
    let eN := WordEncoding.encode (α := ℕ)
    let env := appendWords (appendWords (appendWords cfgEnc tableLayoutWords) eN) eN
    RealizesBounded .exact (fun (((_, L), i), v) => S.writeProg ((L, i), v))
      env (WordEncoding.encode (α := Unit))
      (fun w (((_, L), i), v) s => L.wordWidth = w ∧ L.Ok S.toStorageOps s.frontier ∧
        i < L.numEntries ∧ v < 2 ^ L.entryBits) (fun _ _ => 0) := by
  let eN := WordEncoding.encode (α := ℕ)
  let env := appendWords (appendWords (appendWords cfgEnc tableLayoutWords) eN) eN
  let ixW : Fin ((4 + WordEncoding.width ℕ) + WordEncoding.width ℕ) →
      Fin (((kCfg + 4) + WordEncoding.width ℕ) + WordEncoding.width ℕ) :=
    Fin.addCases
      (Fin.addCases (fun j => Fin.castAdd _ (Fin.castAdd _ (Fin.natAdd kCfg j)))
        (fun j => Fin.castAdd _ (Fin.natAdd (kCfg + 4) j)))
      (fun j => Fin.natAdd ((kCfg + 4) + WordEncoding.width ℕ) j)
  have hwW : ∀ d : ((Cfg × TableLayout) × ℕ) × ℕ, ∀ j,
      appendWords (appendWords tableLayoutWords eN) eN ((d.1.1.2, d.1.2), d.2) j =
        env d (ixW j) := fun d =>
    Fin.addCases
      (Fin.addCases
        (fun j => by
          simp only [ixW, env, Fin.addCases_left, appendWords_castAdd, appendWords_natAdd])
        (fun j => by
          simp only [ixW, env, Fin.addCases_left, Fin.addCases_right, appendWords_castAdd,
            appendWords_natAdd]))
      (fun j => by simp only [ixW, env, Fin.addCases_right, appendWords_natAdd])
  exact S.realizes_write.reindex (fun (((_, L), i), v) => ((L, i), v)) env ixW hwW

private theorem stepWrite_pureSucc_realizes {Cfg : Type} {kCfg : ℕ}
    (cfgEnc : Cfg ↪ (Fin kCfg → ℕ)) :
    let eN := WordEncoding.encode (α := ℕ)
    let eU := WordEncoding.encode (α := Unit)
    let env := appendWords
      (appendWords (appendWords (appendWords cfgEnc tableLayoutWords) eN) eN) eU
    RealizesBounded .exact (fun ((((_, _), i), _), (_ : Unit)) => pure (i + 1)) env eN
      (fun w ((((_, L), i), _), _) _ => L.wordWidth = w ∧ Fits w (i + 1)) (fun _ _ => 0) := by
  let eN := WordEncoding.encode (α := ℕ)
  let eU := WordEncoding.encode (α := Unit)
  let env := appendWords
    (appendWords (appendWords (appendWords cfgEnc tableLayoutWords) eN) eN) eU
  let ixI : Fin ((((kCfg + 4) + WordEncoding.width ℕ) + WordEncoding.width ℕ) +
      WordEncoding.width Unit) :=
    Fin.castAdd _ (Fin.castAdd _ (Fin.natAdd (kCfg + 4) 0))
  have h0 := RealizesBounded.pure₀ (B := .exact) env eN
    (fun ((((_, _), i), _), (_ : Unit)) => i + 1) (fun _ v => v ixI + 1)
    (P := fun _ => True) (bound := fun v => v ixI + 1) (need := fun w v => Fits w (v ixI + 1))
    (fun d j => by
      rcases d with ⟨⟨⟨⟨cfg, L⟩, i⟩, v⟩, u⟩
      fin_cases j
      simp [eN, WordEncoding.encode, ixI, env, appendWords_castAdd, appendWords_natAdd])
    (fun _ => GlueComputable.add (GlueComputable.proj ixI fun _ _ => Nat.le_succ _)
      (GlueComputable.const 1 fun _ _ => Nat.le_add_left _ _) fun _ _ => le_rfl)
    (fun _ _ _ _ h => h)
  refine h0.consequence_valid fun w d _ _ _ _ h => ?_
  rcases d with ⟨⟨⟨⟨cfg, L⟩, i⟩, v⟩, u⟩
  refine ⟨trivial, ?_⟩
  simpa [ixI, env, appendWords_castAdd, appendWords_natAdd, eN, WordEncoding.encode] using h.2

private theorem stepWriteBody_realizes {S : StorageBackend} {Cfg : Type} {kCfg : ℕ}
    {cfgEnc : Cfg ↪ (Fin kCfg → ℕ)} {numEntries entryBits : Cfg → ℕ} {spec : Cfg → ℕ → ℕ}
    {valid : Cfg → TableLayout → ℕ → Prop}
    (valid_ok : ∀ cfg L fr, valid cfg L fr →
      L.Ok S.toStorageOps fr ∧ L.numEntries = numEntries cfg ∧ L.entryBits = entryBits cfg)
    (spec_lt : ∀ cfg L fr i, valid cfg L fr → i < numEntries cfg →
      spec cfg i < 2 ^ entryBits cfg)
    {stepProg : (Cfg × TableLayout) × ℕ → Memory.Prog ℕ}
    (realizes_step : RealizesBounded .exact stepProg
      (appendWords (appendWords cfgEnc tableLayoutWords) (WordEncoding.encode (α := ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w ((cfg, L), i) s => L.wordWidth = w ∧ valid cfg L s.frontier ∧
        Memory.WellFormed w s ∧ i < numEntries cfg ∧ ∀ j < i, S.read L s.mem j = spec cfg j)
      (fun _ _ => 0))
    {stepCost : Cfg → ℕ}
    (triple_step : ∀ cfg L i s, Memory.WellFormed L.wordWidth s → valid cfg L s.frontier →
      i < numEntries cfg → (∀ j < i, S.read L s.mem j = spec cfg j) →
      Memory.FramedTriple L.wordWidth s (stepProg ((cfg, L), i)) (stepCost cfg) (S.region L)
        fun v t => t.frontier = s.frontier ∧ Memory.WellFormed L.wordWidth t ∧
          v = spec cfg i ∧ ∀ j < i, S.read L t.mem j = spec cfg j) :
    RealizesBounded .exact (stepWriteBody S stepProg)
      (appendWords (appendWords cfgEnc tableLayoutWords) (WordEncoding.encode (α := ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w ((cfg, L), i) s => L.wordWidth = w ∧ valid cfg L s.frontier ∧
        Memory.WellFormed w s ∧ i < numEntries cfg ∧ ∀ j < i, S.read L s.mem j = spec cfg j)
      (fun _ _ => 0) := by
  refine (realizes_step.bind₀ ((stepWrite_write_realizes (S := S) cfgEnc).bind₀
    (stepWrite_pureSucc_realizes cfgEnc))).consequence_valid ?_
  intro w ⟨⟨cfg, L⟩, i⟩ s hwords _ _ ⟨rfl, hv, hwf, hi, hpref⟩
  obtain ⟨hok, hnum, hbits⟩ := valid_ok cfg L s.frontier hv
  have hs := triple_step cfg L i s hwf hv hi hpref
  obtain ⟨hfr₁, _, hres₁, _⟩ := (framedTriple_iff_realization.mp hs).2.2.2
  have hok₁ : L.Ok S.toStorageOps
      ((Memory.spec 0).clientState s (stepProg ((cfg, L), i))).frontier :=
    hfr₁.symm ▸ hok
  have hiL : i < L.numEntries := hnum ▸ hi
  have hv_lt : (Memory.spec 0).clientResult s (stepProg ((cfg, L), i)) < 2 ^ L.entryBits :=
    hres₁ ▸ hbits ▸ spec_lt cfg L s.frontier i hv hi
  have hnum_fit : L.numEntries < 2 ^ L.wordWidth := by
    have hw1 := hwords (Fin.castAdd (WordEncoding.width ℕ) (Fin.natAdd kCfg 1))
    rw [appendWords_castAdd, appendWords_natAdd] at hw1
    exact hw1
  refine ⟨⟨rfl, hv, hwf, hi, hpref⟩, ⟨rfl, hok₁, hiL, hv_lt⟩, rfl, ?_⟩
  have : i + 1 ≤ L.numEntries := hiL
  exact this.trans_lt hnum_fit

private theorem ofStep_realizes_init {S : StorageBackend} {Cfg : Type} {kCfg : ℕ}
    {cfgEnc : Cfg ↪ (Fin kCfg → ℕ)} {numEntries entryBits stepCost : Cfg → ℕ}
    {spec : Cfg → ℕ → ℕ} {valid : Cfg → TableLayout → ℕ → Prop}
    (valid_ok : ∀ cfg L fr, valid cfg L fr →
      L.Ok S.toStorageOps fr ∧ L.numEntries = numEntries cfg ∧ L.entryBits = entryBits cfg)
    (spec_lt : ∀ cfg L fr i, valid cfg L fr → i < numEntries cfg →
      spec cfg i < 2 ^ entryBits cfg)
    {stepProg : (Cfg × TableLayout) × ℕ → Memory.Prog ℕ}
    (realizes_step : RealizesBounded .exact stepProg
      (appendWords (appendWords cfgEnc tableLayoutWords) (WordEncoding.encode (α := ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w ((cfg, L), i) s => L.wordWidth = w ∧ valid cfg L s.frontier ∧
        Memory.WellFormed w s ∧ i < numEntries cfg ∧ ∀ j < i, S.read L s.mem j = spec cfg j)
      (fun _ _ => 0))
    (triple_step : ∀ cfg L i s, Memory.WellFormed L.wordWidth s → valid cfg L s.frontier →
      i < numEntries cfg → (∀ j < i, S.read L s.mem j = spec cfg j) →
      Memory.FramedTriple L.wordWidth s (stepProg ((cfg, L), i)) (stepCost cfg) (S.region L)
        fun v t => t.frontier = s.frontier ∧ Memory.WellFormed L.wordWidth t ∧
          v = spec cfg i ∧ ∀ j < i, S.read L t.mem j = spec cfg j) :
    RealizesBounded .exact (fun p : Cfg × TableLayout => do
        let _ ← iterate (stepWriteBody S stepProg) p p.2.numEntries 0
        pure ())
      (appendWords cfgEnc tableLayoutWords) (WordEncoding.encode (α := Unit))
      (fun w (cfg, L) s => L.wordWidth = w ∧ valid cfg L s.frontier) (fun _ _ => 0) := by
  let eN := WordEncoding.encode (α := ℕ)
  let eU := WordEncoding.encode (α := Unit)
  let env := appendWords cfgEnc tableLayoutWords
  have hbody := stepWriteBody_realizes valid_ok spec_lt realizes_step triple_step
  have hloop := RealizesBounded.iterate₀ env eN hbody
    fun ⟨⟨cfg, L⟩, i⟩ s => by
      dsimp only [stepWriteBody]
      rw [memoryCost_bind', memoryCost_bind']
      have := S.one_le_writeMem ((L, i),
        (Memory.spec 0).clientResult s (stepProg ((cfg, L), i)))
        ((Memory.spec 0).clientState s (stepProg ((cfg, L), i)))
      omega
  have hStage0 : RealizesBounded .exact (fun _ : Cfg × TableLayout => pure 0) env eN
      (fun w _ _ => Fits w 0) (fun _ _ => 0) := by
    have h0 := RealizesBounded.pure₀ (B := .exact) env eN (fun _ : Cfg × TableLayout => 0)
      (fun _ _ => 0) (P := fun _ => True) (bound := fun _ => 0) (need := fun w _ => Fits w 0)
      (fun _ j => by
        fin_cases j
        rfl)
      (fun _ => GlueComputable.const 0 fun _ _ => le_rfl)
      (fun _ _ _ _ h => h)
    exact h0.consequence_valid fun _ _ _ _ _ _ h => ⟨trivial, h⟩
  let ixL : Fin (((kCfg + 4) + WordEncoding.width ℕ) + 1) →
      Fin ((kCfg + 4) + WordEncoding.width ℕ) :=
    Fin.addCases (fun j => j) (fun _ => Fin.castAdd _ (Fin.natAdd kCfg 1))
  let envIter :=
    ((env.prodMap eN).trans (Fin.appendEquiv (kCfg + 4) (WordEncoding.width ℕ)).toEmbedding).prodMap
      (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding |>.trans
      (Fin.appendEquiv ((kCfg + 4) + WordEncoding.width ℕ) 1).toEmbedding
  have hwL : ∀ d : (Cfg × TableLayout) × ℕ, ∀ j,
      envIter ((d.1, d.2), d.1.2.numEntries) j = appendWords env eN d (ixL j) := fun d =>
    Fin.addCases
      (fun j => by simp [ixL, envIter, appendWords, Fin.appendEquiv])
      (fun j => by
        have hL : envIter ((d.1, d.2), d.1.2.numEntries)
            (Fin.natAdd (kCfg + 4 + WordEncoding.width ℕ) j) = d.1.2.numEntries := by
          rw [show envIter = appendWords (appendWords env eN) eN from rfl, appendWords_natAdd]
          rfl
        have hR : appendWords env eN d
            (ixL (Fin.natAdd (kCfg + 4 + WordEncoding.width ℕ) j)) = d.1.2.numEntries := by
          simp only [ixL, Fin.addCases_right]
          change appendWords (appendWords cfgEnc tableLayoutWords) eN d
            (Fin.castAdd (WordEncoding.width ℕ) (Fin.natAdd kCfg 1)) = d.1.2.numEntries
          rw [appendWords_castAdd, appendWords_natAdd]
          rfl
        exact hL.trans hR.symm)
  have hLoop := hloop.reindex (fun (d : (Cfg × TableLayout) × ℕ) => (d, d.1.2.numEntries))
    (appendWords env eN) ixL hwL
  have hDone : RealizesBounded .exact (fun _ : ((Cfg × TableLayout) × ℕ) × ℕ => pure ())
      (appendWords (appendWords env eN) eN) eU (fun _ _ _ => True) (fun _ _ => 0) :=
    (RealizesBounded.pure₀ (B := .exact) (appendWords (appendWords env eN) eN) eU
      (fun _ => ()) (fun j => j.elim0) (P := fun _ => True) (bound := fun _ => 0)
      (need := fun _ _ => True) (fun _ j => j.elim0) (fun j => j.elim0)
      (fun _ _ _ _ _ => fits_zero _)).consequence_valid fun _ _ _ _ _ _ _ => ⟨trivial, trivial⟩
  refine (hStage0.bind₀ (hLoop.bind₀ hDone)).consequence_valid ?_
  intro w ⟨cfg, L⟩ s _ hwf _ ⟨rfl, hv⟩
  obtain ⟨_, hnum, _⟩ := valid_ok cfg L s.frontier hv
  refine ⟨fits_zero L.wordWidth, ?_, trivial⟩
  rw [hnum]
  exact (stepWriteLoop_framed valid_ok spec_lt stepProg triple_step hwf hv).1

private theorem pointwise_step_realizes {S : StorageBackend} {Cfg : Type} {kCfg : ℕ}
    {cfgEnc : Cfg ↪ (Fin kCfg → ℕ)} {numEntries : Cfg → ℕ}
    {valid : Cfg → TableLayout → ℕ → Prop} {evalProg : Cfg × ℕ → Memory.Prog ℕ}
    {spec : Cfg → ℕ → ℕ}
    (realizes_eval : RealizesBounded .exact evalProg
      (appendWords cfgEnc (WordEncoding.encode (α := ℕ))) (WordEncoding.encode (α := ℕ))
      (fun w (cfg, i) s => ∃ L, L.wordWidth = w ∧ valid cfg L s.frontier ∧
        Memory.WellFormed w s ∧ i < numEntries cfg)
      (fun _ _ => 0)) :
    RealizesBounded .exact (fun ((cfg, _), i) => evalProg (cfg, i))
      (appendWords (appendWords cfgEnc tableLayoutWords) (WordEncoding.encode (α := ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w ((cfg, L), i) s => L.wordWidth = w ∧ valid cfg L s.frontier ∧
        Memory.WellFormed w s ∧ i < numEntries cfg ∧ ∀ j < i, S.read L s.mem j = spec cfg j)
      (fun _ _ => 0) := by
  let eN := WordEncoding.encode (α := ℕ)
  let ix : Fin (kCfg + WordEncoding.width ℕ) → Fin ((kCfg + 4) + WordEncoding.width ℕ) :=
    Fin.addCases (fun j => Fin.castAdd _ (Fin.castAdd 4 j)) (fun j => Fin.natAdd (kCfg + 4) j)
  have hw : ∀ d : (Cfg × TableLayout) × ℕ, ∀ j,
      appendWords cfgEnc eN (d.1.1, d.2) j =
        appendWords (appendWords cfgEnc tableLayoutWords) eN d (ix j) := fun d =>
    Fin.addCases
      (fun j => by simp only [ix, Fin.addCases_left, appendWords_castAdd])
      (fun j => by simp only [ix, Fin.addCases_right, appendWords_natAdd])
  exact (realizes_eval.reindex (fun (d : (Cfg × TableLayout) × ℕ) => (d.1.1, d.2))
    (appendWords (appendWords cfgEnc tableLayoutWords) eN) ix hw).consequence_valid
    fun _ d _ _ _ _ ⟨rfl, hv, hwf, hi, _⟩ => ⟨d.1.2, rfl, hv, hwf, hi⟩

public section

/-- Build a `Tabulatable` instance from a sequential `stepProg` that may read previously filled
entries `[0, i)` and pays total build cost `numEntries cfg * (stepCost cfg + S.writeCost)`. -/
@[expose] def Tabulatable.ofStep (S : StorageBackend) {Cfg : Type} {kCfg : ℕ}
    (cfgEnc : Cfg ↪ (Fin kCfg → ℕ)) (numEntries entryBits stepCost : Cfg → ℕ)
    (spec : Cfg → ℕ → ℕ) (valid : Cfg → TableLayout → ℕ → Prop)
    (valid_ok : ∀ {cfg L fr}, valid cfg L fr →
      L.Ok S.toStorageOps fr ∧ L.numEntries = numEntries cfg ∧ L.entryBits = entryBits cfg)
    (spec_lt : ∀ {cfg L fr i}, valid cfg L fr → i < numEntries cfg →
      spec cfg i < 2 ^ entryBits cfg)
    (stepProg : (Cfg × TableLayout) × ℕ → Memory.Prog ℕ)
    (realizes_step : RealizesBounded .exact stepProg
      (appendWords (appendWords cfgEnc tableLayoutWords) (WordEncoding.encode (α := ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w ((cfg, L), i) s => L.wordWidth = w ∧ valid cfg L s.frontier ∧
        Memory.WellFormed w s ∧ i < numEntries cfg ∧ ∀ j < i, S.read L s.mem j = spec cfg j)
      (fun _ _ => 0))
    (triple_step : ∀ {cfg L i s}, Memory.WellFormed L.wordWidth s → valid cfg L s.frontier →
      i < numEntries cfg → (∀ j < i, S.read L s.mem j = spec cfg j) →
      Memory.FramedTriple L.wordWidth s (stepProg ((cfg, L), i)) (stepCost cfg) (S.region L)
        fun v t => t.frontier = s.frontier ∧ Memory.WellFormed L.wordWidth t ∧
          v = spec cfg i ∧ ∀ j < i, S.read L t.mem j = spec cfg j) :
    Tabulatable S cfgEnc numEntries entryBits
      (fun cfg => numEntries cfg * (stepCost cfg + S.writeCost)) spec where
  valid := valid
  valid_ok := valid_ok
  spec_lt := spec_lt
  initProg := fun p => do
    let _ ← iterate (fun x =>
      Prod.casesOn x.1 fun _ L => do
        let v ← stepProg x
        S.writeProg ((L, x.2), v)
        pure (x.2 + 1)) p p.2.numEntries 0
    pure ()
  realizes_init := by
    exact ofStep_realizes_init (fun cfg L fr h => @valid_ok cfg L fr h)
      (fun cfg L fr i hv hi => @spec_lt cfg L fr i hv hi) realizes_step
      (fun cfg L i s hwf hv hi hp => @triple_step cfg L i s hwf hv hi hp)
  triple_init := fun {cfg L s} hwf hv => by
    have hnum := (valid_ok hv).2.1
    have hl := (stepWriteLoop_framed (fun cfg L fr h => @valid_ok cfg L fr h)
      (fun cfg L fr i hv' hi' => @spec_lt cfg L fr i hv' hi') stepProg
      (fun cfg L i s hwf' hv' hi' hp' => @triple_step cfg L i s hwf' hv' hi' hp')
      hwf hv).2
    rw [← hnum] at hl
    have hbind : Memory.FramedTriple L.wordWidth s
        (do
          let _ ← iterate (stepWriteBody S stepProg) (cfg, L) L.numEntries 0
          pure ())
        (L.numEntries * (stepCost cfg + S.writeCost) + 0) (S.region L)
        fun _ t => t.frontier = s.frontier ∧ Memory.WellFormed L.wordWidth t ∧
          TableRep S L (spec cfg) t.mem := by
      refine Memory.FramedTriple.bind_same (c₂ := 0) (hl.mono le_rfl ?_)
      intro _ t ⟨_, hfr, hwft, hrep⟩
      exact Memory.FramedTriple.pure ⟨hfr, hwft, hrep⟩
    exact hbind.mono (by simp [hnum]) fun _ _ h => h

/-- Build a `Tabulatable` instance from a read-only pointwise evaluator `evalProg` taking
`(cfg, i)`. -/
@[expose] def Tabulatable.ofPointwise (S : StorageBackend) {Cfg : Type} {kCfg : ℕ}
    (cfgEnc : Cfg ↪ (Fin kCfg → ℕ)) (numEntries entryBits evalCost : Cfg → ℕ)
    (spec : Cfg → ℕ → ℕ) (valid : Cfg → TableLayout → ℕ → Prop)
    (valid_ok : ∀ {cfg L fr}, valid cfg L fr →
      L.Ok S.toStorageOps fr ∧ L.numEntries = numEntries cfg ∧ L.entryBits = entryBits cfg)
    (spec_lt : ∀ {cfg L fr i}, valid cfg L fr → i < numEntries cfg →
      spec cfg i < 2 ^ entryBits cfg)
    (evalProg : Cfg × ℕ → Memory.Prog ℕ)
    (realizes_eval : RealizesBounded .exact evalProg
      (appendWords cfgEnc (WordEncoding.encode (α := ℕ))) (WordEncoding.encode (α := ℕ))
      (fun w (cfg, i) s => ∃ L, L.wordWidth = w ∧ valid cfg L s.frontier ∧
        Memory.WellFormed w s ∧ i < numEntries cfg)
      (fun _ _ => 0))
    (triple_eval : ∀ {cfg L i s}, Memory.WellFormed L.wordWidth s → valid cfg L s.frontier →
      i < numEntries cfg →
      Memory.FramedTriple L.wordWidth s (evalProg (cfg, i)) (evalCost cfg) ∅
        fun v t => t = s ∧ v = spec cfg i) :
    Tabulatable S cfgEnc numEntries entryBits
      (fun cfg => numEntries cfg * (evalCost cfg + S.writeCost)) spec :=
  Tabulatable.ofStep S cfgEnc numEntries entryBits evalCost spec valid valid_ok spec_lt
    (fun ((cfg, _), i) => evalProg (cfg, i))
    (by exact pointwise_step_realizes realizes_eval)
    (fun hwf hv hi hpref =>
      ((triple_eval hwf hv hi).frame_mono (Set.empty_subset _)).mono le_rfl
        fun _ _ ⟨ht, hveq⟩ => ⟨congrArg Memory.State.frontier ht, ht ▸ hwf, hveq, fun j hj => by
          rw [ht]
          exact hpref j hj⟩)

end

end Cslib.WordRAM.FourRussians
