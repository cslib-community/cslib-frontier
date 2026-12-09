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
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.LoopFrame

/-!
# Generic Tabular Storage Backends and Builders for the Word RAM

Original Word-RAM infrastructure defining backend-agnostic table layouts (`TableLayout`),
certified `StorageBackend` interfaces (`StorageOps`, `TableLayout.Ok`), pure table
representation invariants (`TableRep`, `TableRep.congr`), and the generic sequential DP
table builder `Tabulatable.ofStep`.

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
* `Cslib.WordRAM.FourRussians.Tabulatable`: generic compiled table-builder contract pairing a
  uniform `RealizesBounded .exact` native certificate with a region-framed `FramedTriple`.

## Main results

* `Cslib.WordRAM.FourRussians.TableRep.congr`: heap-frame congruence on `S.region L`.
* `Cslib.WordRAM.FourRussians.Tabulatable.ofStep`: compiles any certified prefix-reading
  row-step program into a `Tabulatable` builder using `forRangeProg` and `S.writeProg`.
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

/-- Shared row-step realization safety domain for `Tabulatable.ofStep`: requires word-width match,
layout/configuration validity `valid cfg L s.frontier`, index bound `i < numEntries cfg`, and the
prefix invariant on `[0, i)`. -/
abbrev Tabulatable.StepSafe (S : StorageBackend) {Cfg : Type}
    (numEntries : Cfg → ℕ) (spec : Cfg → ℕ → ℕ) (valid : Cfg → TableLayout → ℕ → Prop) :
    ℕ → (Cfg × TableLayout) × ℕ → Memory.State → Prop
  | w, ((cfg, L), i), s =>
    L.wordWidth = w ∧ valid cfg L s.frontier ∧ i < numEntries cfg ∧
      ∀ j < i, S.read L s.mem j = spec cfg j

/-- Shared `RealizesBounded .exact` row-step contract required by `Tabulatable.ofStep`. -/
abbrev Tabulatable.StepRealizes (S : StorageBackend) {Cfg : Type} {kCfg : ℕ}
    (cfgEnc : Cfg ↪ (Fin kCfg → ℕ)) (numEntries : Cfg → ℕ)
    (spec : Cfg → ℕ → ℕ) (valid : Cfg → TableLayout → ℕ → Prop)
    (stepProg : (Cfg × TableLayout) × ℕ → Memory.Prog ℕ) : Prop :=
  RealizesBounded .exact stepProg
    (appendWords (appendWords cfgEnc tableLayoutWords) (WordEncoding.encode (α := ℕ)))
    (WordEncoding.encode (α := ℕ))
    (Tabulatable.StepSafe S numEntries spec valid) (fun _ _ => 0)

/-- Compiled deterministic builder contract for a family of lookup tables indexed by configuration
`Cfg` under storage backend `S`. `buildCost cfg` bounds `Memory.Prog` memory-query counts in
`triple_init`; native Word-RAM running time scales as `O(memoryCost + 1)` via `realizes_init`
under register-fit of `appendWords cfgEnc tableLayoutWords (cfg, L)`. -/
structure Tabulatable (S : StorageBackend) {Cfg : Type} {kCfg : ℕ}
    (cfgEnc : Cfg ↪ (Fin kCfg → ℕ)) (numEntries entryBits buildCost : Cfg → ℕ)
    (spec : Cfg → ℕ → ℕ) (valid : Cfg → TableLayout → ℕ → Prop) where
  /-- Validity implies layout admissibility and exact entry count / entry bit width. -/
  valid_ok : ∀ {cfg L fr}, valid cfg L fr →
    L.Ok S.toStorageOps fr ∧ L.numEntries = numEntries cfg ∧ L.entryBits = entryBits cfg
  /-- All table outputs fit in `entryBits cfg` bits. -/
  spec_lt : ∀ {cfg L fr i}, valid cfg L fr → i < numEntries cfg →
    spec cfg i < 2 ^ entryBits cfg
  /-- Compiled `Memory.Prog` initializer filling `[0, numEntries cfg)`. -/
  initProg : Cfg × TableLayout → Memory.Prog Unit
  /-- Uniform parameter-free `RealizesBounded .exact` certificate for `initProg` (native cost
  `O(memoryCost + 1)` when encoded `(cfg, L)` coordinates fit machine registers). -/
  realizes_init : RealizesBounded .exact initProg
    (appendWords cfgEnc tableLayoutWords) (WordEncoding.encode (α := Unit))
    (fun w (cfg, L) s => L.wordWidth = w ∧ valid cfg L s.frontier) (fun _ _ => 0)
  /-- Region-framed `FramedTriple` memory-query specification for `initProg`. -/
  triple_init : ∀ {cfg L s}, Memory.WellFormed L.wordWidth s → valid cfg L s.frontier →
    Memory.FramedTriple L.wordWidth s (initProg (cfg, L)) (buildCost cfg) (S.region L)
      fun _ t => t.frontier = s.frontier ∧ Memory.WellFormed L.wordWidth t ∧
        TableRep S L (spec cfg) t.mem

end

private structure StepContract (S : StorageBackend) {Cfg : Type} {kCfg : ℕ}
    (cfgEnc : Cfg ↪ (Fin kCfg → ℕ)) (numEntries entryBits stepCost : Cfg → ℕ)
    (spec : Cfg → ℕ → ℕ) (valid : Cfg → TableLayout → ℕ → Prop) where
  valid_ok : ∀ {cfg L fr}, valid cfg L fr →
    L.Ok S.toStorageOps fr ∧ L.numEntries = numEntries cfg ∧ L.entryBits = entryBits cfg
  spec_lt : ∀ {cfg L fr i}, valid cfg L fr → i < numEntries cfg →
    spec cfg i < 2 ^ entryBits cfg
  stepProg : (Cfg × TableLayout) × ℕ → Memory.Prog ℕ
  one_le_writeMem : ∀ x s, 1 ≤ memoryCost (S.writeProg x) s
  realizes_step : Tabulatable.StepRealizes S cfgEnc numEntries spec valid stepProg
  triple_step : ∀ {cfg L i s}, Memory.WellFormed L.wordWidth s → valid cfg L s.frontier →
    i < numEntries cfg → (∀ j < i, S.read L s.mem j = spec cfg j) →
    Memory.FramedTriple L.wordWidth s (stepProg ((cfg, L), i)) (stepCost cfg) (S.region L)
      fun v t => t.frontier = s.frontier ∧ Memory.WellFormed L.wordWidth t ∧
        v = spec cfg i ∧ ∀ j < i, S.read L t.mem j = spec cfg j

private abbrev stepWriteBody (S : StorageBackend) {Cfg : Type}
    (stepProg : (Cfg × TableLayout) × ℕ → Memory.Prog ℕ) :
    (Cfg × TableLayout) × ℕ → Memory.Prog Unit :=
  fun x =>
    Prod.casesOn x.1 fun _ L => do
      let v ← stepProg x
      S.writeProg ((L, x.2), v)

private theorem stepWriteBody_framed {S : StorageBackend} {Cfg : Type} {kCfg : ℕ}
    {cfgEnc : Cfg ↪ (Fin kCfg → ℕ)} {numEntries entryBits stepCost : Cfg → ℕ}
    {spec : Cfg → ℕ → ℕ} {valid : Cfg → TableLayout → ℕ → Prop}
    (c : StepContract S cfgEnc numEntries entryBits stepCost spec valid)
    {cfg : Cfg} {L : TableLayout} {i : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed L.wordWidth s) (hv : valid cfg L s.frontier)
    (hi : i < numEntries cfg) (hpref : ∀ j < i, S.read L s.mem j = spec cfg j) :
    Memory.FramedTriple L.wordWidth s (stepWriteBody S c.stepProg ((cfg, L), i))
      (stepCost cfg + S.writeCost) (S.region L) fun () t =>
      t.frontier = s.frontier ∧ Memory.WellFormed L.wordWidth t ∧
      ∀ j < i + 1, S.read L t.mem j = spec cfg j := by
  obtain ⟨hok, hnum, hbits⟩ := c.valid_ok hv
  obtain ⟨v, t₁, -, -, hst, -, hfr₁, hwf₁, hv_eq, hpref₁⟩ :=
    (c.triple_step hwf hv hi hpref).exists_eq
  have hv_lt : v < 2 ^ L.entryBits := hv_eq ▸ hbits ▸ c.spec_lt hv hi
  obtain ⟨_, t₂, -, -, hwr, -, hfr₂, hwf₂, hmem₂⟩ :=
    (S.triple_write (hfr₁.symm ▸ hok) (hnum ▸ hi) hv_lt hwf₁).exists_eq
  unfold stepWriteBody
  framed_triple
  refine ⟨hfr₂.trans hfr₁, hwf₂, fun j hj => ?_⟩
  rw [hmem₂]
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hj_lt
  · exact (S.read_write_self (m := t₁.mem) hok.1 hok.2.1 (hnum ▸ hi) hv_lt).trans hv_eq
  · rw [S.read_write_of_ne hok.1 hok.2.1 (hnum ▸ hi) (hnum ▸ (hj_lt.trans hi)) (by omega)]
    exact hpref₁ j hj_lt

private theorem stepWriteLoop_framed {S : StorageBackend} {Cfg : Type} {kCfg : ℕ}
    {cfgEnc : Cfg ↪ (Fin kCfg → ℕ)} {numEntries entryBits stepCost : Cfg → ℕ}
    {spec : Cfg → ℕ → ℕ} {valid : Cfg → TableLayout → ℕ → Prop}
    (c : StepContract S cfgEnc numEntries entryBits stepCost spec valid)
    {cfg : Cfg} {L : TableLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.wordWidth s) (hv : valid cfg L s.frontier) :
    forRangeSafe (stepWriteBody S c.stepProg)
      (Tabulatable.StepSafe S numEntries spec valid) L.wordWidth (cfg, L) (numEntries cfg) s ∧
    Memory.FramedTriple L.wordWidth s
      (forRangeProg (stepWriteBody S c.stepProg) (cfg, L) (numEntries cfg))
      (numEntries cfg * (stepCost cfg + S.writeCost)) (S.region L) fun () t =>
      t.frontier = s.frontier ∧ Memory.WellFormed L.wordWidth t ∧
      TableRep S L (spec cfg) t.mem := by
  have hlp := forRangeProg_framed (body := stepWriteBody S c.stepProg)
    (bodySafe := Tabulatable.StepSafe S numEntries spec valid)
    (w := L.wordWidth) (c := stepCost cfg + S.writeCost) (S := S.region L)
    (env := (cfg, L)) (n := numEntries cfg) (s := s)
    (Q := fun t => t.frontier = s.frontier ∧ Memory.WellFormed L.wordWidth t ∧
      TableRep S L (spec cfg) t.mem)
    (fun k t => t.frontier = s.frontier ∧ Memory.WellFormed L.wordWidth t ∧
      ∀ j < k, S.read L t.mem j = spec cfg j)
    ⟨rfl, hwf, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    (fun k hk t ⟨hfr, hwft, hpref⟩ _ => by
      have hv_t : valid cfg L t.frontier := hfr.symm ▸ hv
      refine ⟨⟨rfl, hv_t, hk, hpref⟩, ?_⟩
      exact (stepWriteBody_framed c hwft hv_t hk hpref).mono
        le_rfl fun () t' ⟨hfr', hwf', hpref'⟩ => ⟨hfr'.trans hfr, hwf', hpref'⟩)
    fun t ⟨hfr, hwft, hmem⟩ _ => ⟨hfr, hwft, fun j hj => hmem j ((c.valid_ok hv).2.1 ▸ hj)⟩
  exact ⟨hlp.1, hlp.2.mono (by rw [Nat.mul_comm]) fun _ _ h => h⟩

private theorem stepWriteBody_realizes {S : StorageBackend} {Cfg : Type} {kCfg : ℕ}
    {cfgEnc : Cfg ↪ (Fin kCfg → ℕ)} {numEntries entryBits stepCost : Cfg → ℕ}
    {spec : Cfg → ℕ → ℕ} {valid : Cfg → TableLayout → ℕ → Prop}
    (c : StepContract S cfgEnc numEntries entryBits stepCost spec valid) :
    RealizesBounded .exact (stepWriteBody S c.stepProg)
      (appendWords (appendWords cfgEnc tableLayoutWords) (WordEncoding.encode (α := ℕ)))
      (WordEncoding.encode (α := Unit))
      (Tabulatable.StepSafe S numEntries spec valid) (fun _ _ => 0) := by
  let eN := WordEncoding.encode (α := ℕ)
  let envW := appendWords (appendWords (appendWords cfgEnc tableLayoutWords) eN) eN
  let ixW : Fin ((4 + WordEncoding.width ℕ) + WordEncoding.width ℕ) →
      Fin (((kCfg + 4) + WordEncoding.width ℕ) + WordEncoding.width ℕ) :=
    Fin.addCases (Fin.addCases (fun j => Fin.castAdd _ (Fin.castAdd _ (Fin.natAdd kCfg j)))
      (fun j => Fin.castAdd _ (Fin.natAdd (kCfg + 4) j)))
      (fun j => Fin.natAdd ((kCfg + 4) + WordEncoding.width ℕ) j)
  have hW := S.realizes_write.reindex (fun (((_, L), i), v) => ((L, i), v)) envW ixW fun _ =>
    Fin.addCases (Fin.addCases
      (fun j => by simp [ixW, envW, appendWords_castAdd, appendWords_natAdd])
      (fun j => by simp [ixW, envW, eN, appendWords_castAdd, appendWords_natAdd]))
      (fun j => by simp [ixW, envW, eN, appendWords_natAdd])
  refine (c.realizes_step.bind₀ hW).consequence_valid ?_
  intro w ⟨⟨cfg, L⟩, i⟩ s _ hwf _ ⟨rfl, hv, hi, hpref⟩
  obtain ⟨hok, hnum, hbits⟩ := c.valid_ok hv
  obtain ⟨hfr₁, _, hres₁, _⟩ :=
    (framedTriple_iff_realization.mp (c.triple_step hwf hv hi hpref)).2.2.2
  exact ⟨⟨rfl, hv, hi, hpref⟩,
    ⟨rfl, hfr₁.symm ▸ hok, hnum ▸ hi, hres₁ ▸ hbits ▸ c.spec_lt hv hi⟩⟩

private theorem ofStep_realizes_init {S : StorageBackend} {Cfg : Type} {kCfg : ℕ}
    {cfgEnc : Cfg ↪ (Fin kCfg → ℕ)} {numEntries entryBits stepCost : Cfg → ℕ}
    {spec : Cfg → ℕ → ℕ} {valid : Cfg → TableLayout → ℕ → Prop}
    (c : StepContract S cfgEnc numEntries entryBits stepCost spec valid) :
    RealizesBounded .exact
      (fun p : Cfg × TableLayout => forRangeProg (stepWriteBody S c.stepProg) p p.2.numEntries)
      (appendWords cfgEnc tableLayoutWords) (WordEncoding.encode (α := Unit))
      (fun w (cfg, L) s => L.wordWidth = w ∧ valid cfg L s.frontier) (fun _ _ => 0) := by
  let instCfg : WordEncoding Cfg := ⟨kCfg, cfgEnc⟩
  let instLay : WordEncoding TableLayout := ⟨4, tableLayoutWords⟩
  have hloop := realizesBounded_forRangeProg (Env := Cfg × TableLayout) (stepWriteBody_realizes c)
    fun ⟨⟨_, L⟩, i⟩ s => one_le_memoryCost_bind_right fun _ t => c.one_le_writeMem ((L, i), _) t
  let ixL : Fin ((kCfg + 4) + 1) → Fin (kCfg + 4) :=
    Fin.addCases id (fun _ => Fin.natAdd kCfg 1)
  have hLoop := hloop.reindex (fun p : Cfg × TableLayout => (p, p.2.numEntries))
    (appendWords cfgEnc tableLayoutWords) ixL fun _ => Fin.addCases
      (fun j => by simp [ixL, WordEncoding.encode, WordEncoding.width, appendWords, instCfg,
        instLay])
      (fun j => by simp [ixL, WordEncoding.encode, WordEncoding.width, appendWords, instCfg,
        instLay, tableLayoutWords_coord_1])
  refine hLoop.consequence_valid fun w ⟨cfg, L⟩ s _ hwf _ ⟨rfl, hv⟩ => ?_
  rw [(c.valid_ok hv).2.1]
  exact (stepWriteLoop_framed c hwf hv).1

public section

/-- Build a `Tabulatable` instance from a sequential `stepProg` that may read previously filled
entries `[0, i)` and pays total memory-query bound `numEntries cfg * (stepCost cfg + S.writeCost)`.
-/
def Tabulatable.ofStep (S : StorageBackend) {Cfg : Type} {kCfg : ℕ}
    (cfgEnc : Cfg ↪ (Fin kCfg → ℕ)) (numEntries entryBits stepCost : Cfg → ℕ)
    (spec : Cfg → ℕ → ℕ) (valid : Cfg → TableLayout → ℕ → Prop)
    (valid_ok : ∀ {cfg L fr}, valid cfg L fr →
      L.Ok S.toStorageOps fr ∧ L.numEntries = numEntries cfg ∧ L.entryBits = entryBits cfg)
    (spec_lt : ∀ {cfg L fr i}, valid cfg L fr → i < numEntries cfg →
      spec cfg i < 2 ^ entryBits cfg)
    (stepProg : (Cfg × TableLayout) × ℕ → Memory.Prog ℕ)
    (one_le_writeMem : ∀ x s, 1 ≤ memoryCost (S.writeProg x) s)
    (realizes_step : Tabulatable.StepRealizes S cfgEnc numEntries spec valid stepProg)
    (triple_step : ∀ {cfg L i s}, Memory.WellFormed L.wordWidth s → valid cfg L s.frontier →
      i < numEntries cfg → (∀ j < i, S.read L s.mem j = spec cfg j) →
      Memory.FramedTriple L.wordWidth s (stepProg ((cfg, L), i)) (stepCost cfg) (S.region L)
        fun v t => t.frontier = s.frontier ∧ Memory.WellFormed L.wordWidth t ∧
          v = spec cfg i ∧ ∀ j < i, S.read L t.mem j = spec cfg j) :
    Tabulatable S cfgEnc numEntries entryBits
      (fun cfg => numEntries cfg * (stepCost cfg + S.writeCost)) spec valid :=
  let c : StepContract S cfgEnc numEntries entryBits stepCost spec valid :=
    ⟨valid_ok, spec_lt, stepProg, one_le_writeMem, realizes_step, triple_step⟩
  { valid_ok := valid_ok
    spec_lt := spec_lt
    initProg := fun p => forRangeProg (stepWriteBody S stepProg) p p.2.numEntries
    realizes_init := ofStep_realizes_init c
    triple_init := fun {cfg L s} hwf hv => by
      simpa only [(valid_ok hv).2.1] using (stepWriteLoop_framed c hwf hv).2 }

end

end Cslib.WordRAM.FourRussians
