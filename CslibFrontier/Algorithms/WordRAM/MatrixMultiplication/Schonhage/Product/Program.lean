/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Pruned.Bounds
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Wanted.Memory
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Protected buffers, program code, caller scalars and transfers for queried products

Defines the protected buffer layout, the fixed 160-register queried-product program, its copy
wrapper, caller-scalar protocol and protected original-input / coordinate transfers.

## Main definitions

* `QueriedProduct.inputEnd`, `QueriedProduct.snapshotBase`, `QueriedProduct.offsetBase`,
  `QueriedProduct.codeBase`, `QueriedProduct.originalBase`, `QueriedProduct.groupedBase`,
  `QueriedProduct.outputBase`, `QueriedProduct.scratchBase`: protected buffer addresses.
* `QueriedProduct.program`, `QueriedProduct.tileStep`, `QueriedProduct.reconstruct`: fixed native
  composition, per-tile call step and original-order reconstruction code.
* `QueriedProduct.Parameters`: persistent computed caller-register protocol.

## Main results

* `QueriedProduct.producer_fits`, `QueriedProduct.exec_parameters`: original admission covers both
  producers and computes the caller scalar header.
* `QueriedProduct.Parameters.reframe`, `QueriedProduct.exec_setupCopy`: low-bank register framing
  and native copy setup.
* `QueriedProduct.exec_saveInput`, `QueriedProduct.exec_prepareQueries`,
  `QueriedProduct.exec_restoreInput`: protected original-input snapshot, coordinate adaptation
  and restoration.
-/

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.QueriedProduct

open Cslib.WordRAM
open Cslib.Algorithms.MatrixMultiplication.Schonhage

/-! ### Protected buffers and original envelopes -/

section

/-- One past the original initialized input, including the native length word. -/
@[expose] public def inputEnd (m N Q : ℕ) : ℕ := 5 + 2 * (N * D m) + 2 * Q

/-- Original coordinate pairs follow both row-major input matrices. -/
@[expose] public def queryInputBase (m N : ℕ) : ℕ := 5 + 2 * (N * D m)

/-- The sum reserves disjoint space above the input and both low producer allocations.
Using a sum permits direct arithmetic without a hidden maximum/layout operation. -/
@[expose] public def snapshotBase (L m N Q : ℕ) : ℕ :=
  BandPreparation.memoryEnd L m N + Wanted.memoryLimit L m N Q + inputEnd m N Q

/-- Actual prefix offsets are saved here before the band producer reuses low memory. -/
@[expose] public def offsetBase (L m N Q : ℕ) : ℕ :=
  snapshotBase L m N Q + inputEnd m N Q

/-- The grouped numerical codes follow all offsets, including their terminal word. -/
@[expose] public def codeBase (L m N Q : ℕ) : ℕ :=
  offsetBase L m N Q + numBands L m N ^ 2 + 1

/-- The actual original-index permutation follows the grouped codes. -/
@[expose] public def originalBase (L m N Q : ℕ) : ℕ := codeBase L m N Q + Q

/-- Kernel reporting writes answers in grouped order into this separate array. -/
@[expose] public def groupedBase (L m N Q : ℕ) : ℕ := originalBase L m N Q + Q

/-- Reconstructed answers in original list order; repeated requests have separate cells. -/
@[expose] public def outputBase (L m N Q : ℕ) : ℕ := groupedBase L m N Q + Q

/-- Every source, saved routing array and answer block precedes reusable kernel scratch. -/
@[expose] public def scratchBase (L m N Q : ℕ) : ℕ := outputBase L m N Q + Q

/-- The shared timestamp directory follows the kernel's actual frames and depth rows. -/
@[expose] public def stampBase (L m N Q : ℕ) : ℕ :=
  scratchBase L m N Q + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L

/-- One past the explicit whole-program allocation. -/
@[expose] public def memoryEnd (L m N Q : ℕ) : ℕ := stampBase L m N Q + 10 ^ L

/-- Every tile call increases its actual returned epoch by at most this total envelope. -/
@[expose] public def epochBound (L m N : ℕ) : ℕ :=
  numBands L m N ^ 2 * (1 + PrunedQuery.epochAllowance L)

/-- Ordinary scalar bound covering all producer, caller and kernel address arithmetic.
Signed arithmetic has its separate original-entry magnitude envelope. -/
@[expose] public def wordBudget (L m N Q : ℕ) : ℕ :=
  1024 * (BandPreparation.wordBudget L m N + Wanted.wordBudget L m N Q +
    PrunedQuery.kernelBudget L (scratchBase L m N Q) (BandPreparation.memoryEnd L m N)
      (BandPreparation.memoryEnd L m N) (codeBase L m N Q) (outputBase L m N Q) Q
      (epochBound L m N) + memoryEnd L m N Q + inputEnd m N Q + L + N + Q + 16)

/-- The source's magnitude bounds on shared encodings derive the kernel's operand bounds. -/
@[expose] public def magnitudeBound (L A : ℕ) : ℕ :=
  PrunedQuery.magnitudeBound L (7 ^ L * A) (7 ^ L * A) + A

attribute [local wram_arith] snapshotBase queryInputBase inputEnd wordBudget memoryEnd stampBase
  scratchBase

/-- Both low producer work areas and the complete original input precede its snapshot. -/
public theorem producers_le_snapshot (L m N Q : ℕ) :
    BandPreparation.memoryEnd L m N ≤ snapshotBase L m N Q ∧
      Wanted.memoryLimit L m N Q ≤ snapshotBase L m N Q ∧
      inputEnd m N Q ≤ snapshotBase L m N Q := by
  wram_omega

/-- The high buffers are adjacent and ordered, including zero-length answer arrays. -/
public theorem buffer_order (L m N Q : ℕ) :
    snapshotBase L m N Q + inputEnd m N Q = offsetBase L m N Q ∧
      offsetBase L m N Q + numBands L m N ^ 2 + 1 = codeBase L m N Q ∧
      codeBase L m N Q + Q = originalBase L m N Q ∧
      originalBase L m N Q + Q = groupedBase L m N Q ∧
      groupedBase L m N Q + Q = outputBase L m N Q ∧
      outputBase L m N Q + Q = scratchBase L m N Q := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Real original query addresses lie strictly inside the original input prefix. -/
public theorem query_address_lt {m N Q i s : ℕ} (hi : i < Q) (hs : s < 2) :
    queryInputBase m N + 2 * i + s < inputEnd m N Q := by wram_omega

/-- For any tensor level `L`, the reconstructed output slice lies within the word budget. -/
public theorem outputBase_le_wordBudget (L m N Q : ℕ) :
    outputBase L m N Q ≤ wordBudget L m N Q := by wram_omega [Nat.zero_le (10 ^ L)]

end

/-! ### Producer, tile-kernel and reconstruction code -/

/-- Reuse each existing native program in the same low 96-register bank. -/
@[expose] public def bank (i : Fin 96) : Fin 160 := ⟨i.val, by omega⟩
/-- The unchanged copy routine uses the first seven low registers. -/
@[expose] public def copyBank (i : Fin 7) : Fin 160 := ⟨i.val, by omega⟩

namespace Reg

/-- Persistent caller depth. -/
public abbrev depth : Fin 160 := 96
/-- Original inner depth, determining the shared dimension `4^m`. -/
public abbrev inner : Fin 160 := 97
/-- Original outer matrix dimension. -/
public abbrev rows : Fin 160 := 98
/-- Number of original request occurrences, including duplicates. -/
public abbrev queryCount : Fin 160 := 99
/-- Computed shared dimension `4^m`. -/
public abbrev columns : Fin 160 := 100
/-- Number of masks visited by the actual subset-table scan. -/
public abbrev masks : Fin 160 := 101
/-- Number of cells in each padded band array. -/
public abbrev cells : Fin 160 := 102
/-- Number of leaf entries in each shared encoding. -/
public abbrev leaves : Fin 160 := 103
/-- Computed number of row bands, also used for column bands. -/
public abbrev bands : Fin 160 := 104
/-- Number of tile calls, the square of the band count. -/
public abbrev tiles : Fin 160 := 105
/-- Length of the complete original memory prefix, including word zero. -/
public abbrev inputSize : Fin 160 := 106
/-- Protected snapshot pointer used to restore the original input. -/
public abbrev snapshot : Fin 160 := 107
/-- Protected copy of the router's immutable prefix offsets. -/
public abbrev offsets : Fin 160 := 108
/-- Protected copy of the actual grouped query codes. -/
public abbrev codes : Fin 160 := 109
/-- Protected permutation from grouped positions to original occurrence indices. -/
public abbrev originals : Fin 160 := 110
/-- Base of the grouped answers written by tile calls. -/
public abbrev grouped : Fin 160 := 111
/-- Base of the reconstructed original-order answers, returned by halt. -/
public abbrev output : Fin 160 := 112
/-- Base of reusable pruned-kernel stack and cache space. -/
public abbrev scratch : Fin 160 := 113
/-- Base of the timestamp directory shared by all tiles. -/
public abbrev stamps : Fin 160 := 114
/-- One past the complete caller and kernel allocation. -/
public abbrev memoryLimit : Fin 160 := 115
/-- Returned kernel epoch propagated to the next tile. -/
public abbrev epoch : Fin 160 := 116
/-- Current tile, directory-entry or reporting-loop index. -/
public abbrev index : Fin 160 := 117
/-- First grouped position of the current tile's actual span. -/
public abbrev first : Fin 160 := 118
/-- One past the last grouped position of the current tile. -/
public abbrev stop : Fin 160 := 119
/-- Row band computed by division of the current tile key. -/
public abbrev rowBand : Fin 160 := 120
/-- Column band computed by remainder of the current tile key. -/
public abbrev colBand : Fin 160 := 121
/-- Actual shared left-encoding pointer for the current tile. -/
public abbrev leftPointer : Fin 160 := 122
/-- Actual shared right-encoding pointer for the current tile. -/
public abbrev rightPointer : Fin 160 := 123
/-- Actual grouped-query pointer passed to the kernel. -/
public abbrev queryPointer : Fin 160 := 124
/-- Current grouped-answer pointer passed to the kernel. -/
public abbrev answerPointer : Fin 160 := 125
/-- Source pointer supplied to a real native copy. -/
public abbrev source : Fin 160 := 126
/-- Destination pointer supplied to a real native copy. -/
public abbrev destination : Fin 160 := 127
/-- Number of words supplied to a real native copy. -/
public abbrev length : Fin 160 := 128
/-- Temporary address for scalar loads, stores and reporting. -/
public abbrev address : Fin 160 := 129
/-- Temporary loaded matrix value, answer or original-position index. -/
public abbrev value : Fin 160 := 130
/-- Persistent unsigned zero. -/
public abbrev zero : Fin 160 := 131
/-- Persistent loop-increment constant one. -/
public abbrev one : Fin 160 := 132
/-- Persistent multiplier two for raw-to-signed conversion. -/
public abbrev two : Fin 160 := 133
/-- Persistent constant four for header offsets and kernel stack sizing. -/
public abbrev four : Fin 160 := 134
/-- First original matrix-payload address, immediately after the four headers. -/
public abbrev five : Fin 160 := 135
/-- Persistent constant six used in the computed router allocation. -/
public abbrev six : Fin 160 := 136
/-- Total word count of both original matrix payloads. -/
public abbrev matrixWords : Fin 160 := 137
/-- Original coordinate-pair block address. -/
public abbrev queryOffset : Fin 160 := 138
/-- One past the actual router allocation. -/
public abbrev wantedEnd : Fin 160 := 139
/-- One past the shared-band producer allocation. -/
public abbrev bandEnd : Fin 160 := 140
/-- Temporary product used while computing separated buffer addresses. -/
public abbrev temporary : Fin 160 := 141
/-- Base of the producer's shared two-sided encoding catalogue. -/
public abbrev catalogue : Fin 160 := 145
/-- Persistent constant three used in the router allocation. -/
public abbrev three : Fin 160 := 146

end Reg

/-- Compute genuine band scalars before selecting a protected caller area. No memory writes. -/
@[expose] public def parameters : Code .standard 160 :=
  .seq (BandPreparation.header.rename bank) (BandPreparation.countCode.rename bank)

/-- Preserve the computed original parameters and calculate every caller buffer address. -/
@[expose] public def layout : Code .standard 160 :=
  let bLevels := bank BandPreparation.levels
  let bInner := bank BandPreparation.inner
  let bRows := bank BandPreparation.rows
  let bColumns := bank BandPreparation.columns
  let bMasks := bank BandPreparation.masks
  let bCells := bank BandPreparation.cells
  let bLeaves := bank BandPreparation.leaves
  let bBands := bank BandPreparation.bands
  let bCatalogue := bank BandPreparation.catalogue
  ram[
  Reg.depth ← bLevels; Reg.inner ← bInner; Reg.rows ← bRows;
  Reg.address ← #4; Reg.queryCount ← *Reg.address;
  Reg.columns ← bColumns; Reg.masks ← bMasks; Reg.cells ← bCells; Reg.leaves ← bLeaves;
  Reg.bands ← bBands; Reg.catalogue ← bCatalogue;
  Reg.zero ← #0; Reg.one ← #1; Reg.two ← #2; Reg.three ← #3; Reg.four ← #4; Reg.five ← #5;
  Reg.six ← #6;
  Reg.tiles ← Reg.bands * Reg.bands;
  Reg.matrixWords ← Reg.rows * Reg.columns; Reg.matrixWords ← Reg.matrixWords * Reg.two;
  Reg.queryOffset ← Reg.matrixWords + Reg.five;
  Reg.inputSize ← Reg.queryCount * Reg.two; Reg.inputSize ← Reg.inputSize + Reg.queryOffset;
  Reg.bandEnd ← Reg.bands * Reg.leaves; Reg.bandEnd ← Reg.bandEnd * Reg.two;
  Reg.bandEnd ← Reg.bandEnd + Reg.catalogue;
  Reg.wantedEnd ← Reg.queryCount * Reg.four; Reg.wantedEnd ← Reg.wantedEnd + Reg.six;
  Reg.temporary ← Reg.masks * Reg.two; Reg.wantedEnd ← Reg.wantedEnd + Reg.temporary;
  Reg.temporary ← Reg.tiles * Reg.three; Reg.wantedEnd ← Reg.wantedEnd + Reg.temporary;
  Reg.snapshot ← Reg.bandEnd + Reg.wantedEnd; Reg.snapshot ← Reg.snapshot + Reg.inputSize;
  Reg.offsets ← Reg.snapshot + Reg.inputSize;
  Reg.codes ← Reg.offsets + Reg.tiles; Reg.codes ← Reg.codes + Reg.one;
  Reg.originals ← Reg.codes + Reg.queryCount; Reg.grouped ← Reg.originals + Reg.queryCount;
  Reg.output ← Reg.grouped + Reg.queryCount; Reg.scratch ← Reg.output + Reg.queryCount;
  Reg.temporary ← Reg.depth + Reg.one; Reg.temporary ← Reg.temporary * Reg.four;
  Reg.stamps ← Reg.scratch + Reg.temporary;
  Reg.temporary ← Reg.depth + Reg.one; Reg.temporary ← Reg.temporary * Reg.leaves;
  Reg.temporary ← Reg.temporary * Reg.two; Reg.stamps ← Reg.stamps + Reg.temporary;
  Reg.memoryLimit ← Reg.stamps + Reg.leaves ]

/-- Real argument setup followed by the unchanged dynamic-length native copy. -/
@[expose] public def copyCall : Code .standard 160 :=
  let copySrc : Fin 160 := 0
  let copyDst : Fin 160 := 1
  let copyLen : Fin 160 := 2
  ram[
  copySrc ← Reg.source; copyDst ← Reg.destination; copyLen ← Reg.length;
  ⟪ArrayCopy.program.rename copyBank⟫ ]

/-- Save the entire ordinary input, including its length word and coordinate list. -/
@[expose] public def saveInput : Code .standard 160 :=
  .seq (ram[ Reg.source ← Reg.zero; Reg.destination ← Reg.snapshot; Reg.length ← Reg.inputSize ])
    copyCall

/-- Put the original raw coordinate pairs in the actual Wanted input convention. -/
@[expose] public def prepareQueries : Code .standard 160 :=
  .seq (ram[ Reg.source ← Reg.snapshot + Reg.queryOffset; Reg.destination ← Reg.five;
    Reg.length ← Reg.queryCount * Reg.two ]) copyCall

/-- Save every computed tile offset, including the terminal offset. -/
@[expose] public def saveOffsets : Code .standard 160 :=
  let wOffsets := bank Wanted.offsets
  .seq (ram[ Reg.source ← wOffsets; Reg.destination ← Reg.offsets;
    Reg.length ← Reg.tiles + Reg.one ]) copyCall

/-- Save the actual grouped query codes. -/
@[expose] public def saveCodes : Code .standard 160 :=
  let wCodes := bank Wanted.codes
  .seq (ram[ Reg.source ← wCodes; Reg.destination ← Reg.codes; Reg.length ← Reg.queryCount ])
    copyCall

/-- Save the actual original-position permutation. -/
@[expose] public def saveOriginals : Code .standard 160 :=
  let wOriginals := bank Wanted.originals
  .seq (ram[ Reg.source ← wOriginals; Reg.destination ← Reg.originals;
    Reg.length ← Reg.queryCount ]) copyCall

/-- Preserve the computed arrays before the band producer reuses the low work area. -/
@[expose] public def saveGroups : Code .standard 160 :=
  .seq saveOffsets (.seq saveCodes saveOriginals)

/-- One actual load, unsigned doubling and store converts a raw nonnegative matrix entry. -/
@[expose] public def bitCopyStep : Code .standard 160 := ram[
  Reg.address ← Reg.source + Reg.index; Reg.value ← *Reg.address; Reg.value ← Reg.value * Reg.two;
  Reg.address ← Reg.four + Reg.index; *Reg.address ← Reg.value; Reg.index ← Reg.index + Reg.one ]

/-- Copy real matrix words into the band producer's adjacent front input blocks.
The bit-input variant executes the conversion instruction at every entry. -/
@[expose] public def prepareMatrices (bits : Bool) : Code .standard 160 :=
  if bits then
    .seq (ram[ Reg.source ← Reg.snapshot + Reg.five; Reg.index ← #0 ])
      (.loop (.lt Reg.index Reg.matrixWords) bitCopyStep)
  else
    .seq (ram[ Reg.source ← Reg.snapshot + Reg.five; Reg.destination ← Reg.four;
      Reg.length ← Reg.matrixWords ]) copyCall

/-- Initialize the one timestamp directory by actual stores, once for the entire product. -/
@[expose] public def initializeDirectory : Code .standard 160 := ram[
  Reg.index ← #0;
  while Reg.index < Reg.leaves do [
    Reg.address ← Reg.stamps + Reg.index; *Reg.address ← Reg.zero;
    Reg.index ← Reg.index + Reg.one ];
  Reg.epoch ← #0; Reg.index ← #0 ]

/-- Load actual group endpoints and compute both shared catalogue pointers and kernel ABI. -/
@[expose] public def tileArguments : Code .standard 160 :=
  let kDepth := bank PrunedQuery.inputDepth
  let kLeft := bank PrunedQuery.arrayA
  let kRight := bank PrunedQuery.arrayB
  let kQueries := bank PrunedQuery.queries
  let kCount := bank PrunedQuery.queryCount
  let kOutput := bank PrunedQuery.output
  let kScratch := bank PrunedQuery.scratch
  let kEpoch := bank PrunedQuery.epoch
  ram[
  Reg.address ← Reg.offsets + Reg.index; Reg.first ← *Reg.address;
  Reg.address ← Reg.address + Reg.one; Reg.stop ← *Reg.address;
  Reg.rowBand ← Reg.index / Reg.bands; Reg.colBand ← Reg.index % Reg.bands;
  Reg.leftPointer ← Reg.rowBand * Reg.leaves; Reg.leftPointer ← Reg.leftPointer + Reg.catalogue;
  Reg.rightPointer ← Reg.colBand + Reg.bands; Reg.rightPointer ← Reg.rightPointer * Reg.leaves;
  Reg.rightPointer ← Reg.rightPointer + Reg.catalogue;
  Reg.queryPointer ← Reg.codes + Reg.first; Reg.answerPointer ← Reg.grouped + Reg.first;
  kDepth ← Reg.depth; kLeft ← Reg.leftPointer; kRight ← Reg.rightPointer;
  kQueries ← Reg.queryPointer; kCount ← Reg.stop - Reg.first; kOutput ← Reg.answerPointer;
  kScratch ← Reg.scratch; kEpoch ← Reg.epoch ]

/-- One real pruned-kernel call, with the returned epoch propagated to the next tile. -/
@[expose] public def tileStep : Code .standard 160 :=
  let kEpoch := bank PrunedQuery.epoch
  .seq tileArguments (.seq (PrunedQuery.kernel.rename bank)
    (ram[ Reg.epoch ← kEpoch; Reg.index ← Reg.index + Reg.one ]))

/-- Compute all tiles from the actual group arrays; the zero-tile case never divides by zero. -/
@[expose] public def evaluateTiles : Code .standard 160 :=
  .loop (.lt Reg.index Reg.tiles) tileStep

/-- Read one actual original index and scatter its computed answer into request order. -/
@[expose] public def reconstructStep : Code .standard 160 := ram[
  Reg.address ← Reg.originals + Reg.index; Reg.temporary ← *Reg.address;
  Reg.address ← Reg.grouped + Reg.index; Reg.value ← *Reg.address;
  Reg.address ← Reg.output + Reg.temporary; *Reg.address ← Reg.value;
  Reg.index ← Reg.index + Reg.one ]

/-- Every original occurrence is reconstructed by charged native reads and stores. -/
@[expose] public def reconstruct : Code .standard 160 := ram[
  Reg.index ← #0; while Reg.index < Reg.queryCount do [ ⟪reconstructStep⟫ ] ]

/-- Restore the complete actual input after all private low-memory reuse has finished. -/
@[expose] public def restoreInput : Code .standard 160 :=
  .seq (ram[ Reg.source ← Reg.snapshot; Reg.destination ← Reg.zero; Reg.length ← Reg.inputSize ])
    copyCall

/-- Complete actual routing preparation and protected preservation of the original input. -/
@[expose] public def prepareRouting : Code .standard 160 :=
  .seq parameters (.seq layout (.seq saveInput (.seq prepareQueries
    (.seq (Wanted.program.rename bank) saveGroups))))

/-- The complete fixed producer/consumer program. `bits=false` takes canonical signed matrix
words; `bits=true` takes raw unsigned words of nonnegative entries and performs actual per-entry
doubling. -/
@[expose] public def program (bits : Bool) : Code .standard 160 :=
  .seq prepareRouting (.seq (prepareMatrices bits)
    (.seq (BandPreparation.program.rename bank) (.seq initializeDirectory
      (.seq evaluateTiles (.seq reconstruct restoreInput)))))

/-! ### Native array copy wrapper -/

/-- Each existing 96-register callee has exactly its original register semantics. -/
public theorem bank_injective : Function.Injective bank := by
  intro i j h
  exact Fin.ext (congrArg (fun i : Fin 160 => i.val) h)

/-- Dynamic native argument setup and every copy instruction are charged. The caller's
source/destination/length registers, and every register beyond the seven-register callee,
are preserved. Source and destination separation is a numerical layout obligation. -/
public theorem exec_copyCall {w : ℕ} (x : Data 160) (h1 : Fits w 1)
    (hs : Fits w (x.regs Reg.source + x.regs Reg.length))
    (hd : Fits w (x.regs Reg.destination + x.regs Reg.length))
    (hsep : x.regs Reg.source + x.regs Reg.length ≤ x.regs Reg.destination ∨
      x.regs Reg.destination + x.regs Reg.length ≤ x.regs Reg.source ∨
      x.regs Reg.source = x.regs Reg.destination) :
    ∃ y, ExecWithin w copyCall x y (7 * x.regs Reg.length + 7) ∧
      y.mem =
        ArrayCopy.copyPrefix x.mem (x.regs Reg.source) (x.regs Reg.destination)
          (x.regs Reg.length) ∧
      (∀ i, 7 ≤ i.val → y.regs i = x.regs i) := by
  wram_exec [copyCall]
  wram_call @ArrayCopy.exec_of_separated_or_eq renamed [h1, hs, hd, hsep]
    with y ⟨⟨hm, _⟩, hframe⟩
  wram_simp at hm ⊢
  refine ⟨by omega, hm, fun i hi => ?_⟩
  rw [hframe i (fun j hj => by have hv := congrArg Fin.val hj; change j.val = i.val at hv; omega)]
  wram_simp

/-! ### Caller scalars from native parameters -/

/-- Numerical admission is on original scalar parameters, not machine states. -/
public theorem producer_fits {w L m N Q : ℕ} (hfit : Fits w (wordBudget L m N Q)) :
    Fits w (BandPreparation.wordBudget L m N) ∧ Fits w (Wanted.wordBudget L m N Q) := by
  constructor <;> apply hfit.of_le <;> unfold wordBudget <;> omega

/-- A common numerical margin covers caller counters, all allocation endpoints and constants. -/
public theorem caller_fits {w L m N Q : ℕ} (hfit : Fits w (wordBudget L m N Q)) :
    Fits w (16 * (L + N + Q + memoryEnd L m N Q + 16)) := by
  apply hfit.of_le
  unfold wordBudget
  omega

/-- All actual parameter computation is charged, and the original matrix/query memory is
untouched. Reusing the low bank preserves every high caller register. -/
public theorem exec_parameters {w L m N Q : ℕ} (hm : m ≤ L) (x : Data 160)
    (hL : x.mem 1 = L) (hmemory : x.mem 2 = m) (hN : x.mem 3 = N)
    (hfit : Fits w (wordBudget L m N Q)) :
    ∃ y, ExecWithin w parameters x y
        ((16 * L + 49) + ((6 * L + 16) * 2 ^ L + 16)) ∧
      BandPreparation.BandParameters L m N (y.comap bank) ∧ y.mem = x.mem ∧
      (∀ i, 96 ≤ i.val → y.regs i = x.regs i) := by
  obtain ⟨h, hh, hp, hm⟩ := BandPreparation.exec_header hm (x.comap bank) hL hmemory hN
    (producer_fits hfit).1
  obtain ⟨c, hc, cp, cm⟩ := BandPreparation.exec_countCode h hp (producer_fits hfit).1
  obtain ⟨y, hy, ⟨hp, hm⟩, hframe⟩ :=
    ExecWithin.rename_post (x := x)
      (Q := fun y => BandPreparation.BandParameters L m N y ∧ y.mem = x.mem)
      bank_injective ⟨c, hh.seq hc, cp, cm.trans hm⟩
  refine ⟨y, hy, hp, hm, fun i hi => hframe i ?_⟩
  intro j hj
  have hv := congrArg (fun r : Fin 160 => r.val) hj
  change j.val = i.val at hv
  omega

/-! ### Persistent caller scalar protocol and layout execution -/

/-- Persistent high-register contents after the native layout calculation. -/
public structure Parameters (L m N Q : ℕ) (x : Data 160) : Prop where
  /-- Original depth. -/
  depth : x.regs Reg.depth = L
  /-- Original inner depth. -/
  inner : x.regs Reg.inner = m
  /-- Original outer matrix dimension. -/
  rows : x.regs Reg.rows = N
  /-- Original request count, including repetitions. -/
  queryCount : x.regs Reg.queryCount = Q
  /-- Original thin dimension. -/
  columns : x.regs Reg.columns = D m
  /-- Complete subset-scan size. -/
  masks : x.regs Reg.masks = 2 ^ L
  /-- Original band-array size. -/
  cells : x.regs Reg.cells = 7 ^ L
  /-- Shared encoding-array size. -/
  leaves : x.regs Reg.leaves = 10 ^ L
  /-- Computed number of shared bands. -/
  bands : x.regs Reg.bands = numBands L m N
  /-- Computed number of tile calls. -/
  tiles : x.regs Reg.tiles = numBands L m N ^ 2
  /-- Complete original prefix size. -/
  inputSize : x.regs Reg.inputSize = inputEnd m N Q
  /-- Protected source snapshot. -/
  snapshot : x.regs Reg.snapshot = snapshotBase L m N Q
  /-- Saved actual offsets. -/
  offsets : x.regs Reg.offsets = offsetBase L m N Q
  /-- Saved actual query codes. -/
  codes : x.regs Reg.codes = codeBase L m N Q
  /-- Saved original-position permutation. -/
  originals : x.regs Reg.originals = originalBase L m N Q
  /-- Grouped-answer block. -/
  grouped : x.regs Reg.grouped = groupedBase L m N Q
  /-- Original-order answer block. -/
  output : x.regs Reg.output = outputBase L m N Q
  /-- Reusable native kernel scratch. -/
  scratch : x.regs Reg.scratch = scratchBase L m N Q
  /-- Shared timestamp directory. -/
  stamps : x.regs Reg.stamps = stampBase L m N Q
  /-- One past the complete allocation. -/
  memoryLimit : x.regs Reg.memoryLimit = memoryEnd L m N Q
  /-- Constant zero. -/
  zero : x.regs Reg.zero = 0
  /-- Constant one. -/
  one : x.regs Reg.one = 1
  /-- Unsigned multiplier for signed encoding. -/
  two : x.regs Reg.two = 2
  /-- Constant three. -/
  three : x.regs Reg.three = 3
  /-- Constant four. -/
  four : x.regs Reg.four = 4
  /-- Original matrix payload offset. -/
  five : x.regs Reg.five = 5
  /-- Constant six. -/
  six : x.regs Reg.six = 6
  /-- Both original matrix payloads. -/
  matrixWords : x.regs Reg.matrixWords = 2 * (N * D m)
  /-- Original coordinate-pair offset. -/
  queryOffset : x.regs Reg.queryOffset = queryInputBase m N
  /-- Low routing allocation end. -/
  wantedEnd : x.regs Reg.wantedEnd = Wanted.memoryLimit L m N Q
  /-- Low producer allocation end. -/
  bandEnd : x.regs Reg.bandEnd = BandPreparation.memoryEnd L m N
  /-- Computed low shared catalogue base. -/
  catalogue : x.regs Reg.catalogue = BandPreparation.catalogueBase L m N

/-- Registers holding the persistent caller protocol. -/
@[expose] public def parameterRegisters : Finset (Fin 160) :=
  {Reg.depth, Reg.inner, Reg.rows, Reg.queryCount, Reg.columns, Reg.masks, Reg.cells, Reg.leaves,
    Reg.bands, Reg.tiles, Reg.inputSize, Reg.snapshot, Reg.offsets, Reg.codes, Reg.originals,
    Reg.grouped, Reg.output, Reg.scratch, Reg.stamps, Reg.memoryLimit, Reg.zero, Reg.one, Reg.two,
    Reg.three, Reg.four, Reg.five, Reg.six, Reg.matrixWords, Reg.queryOffset, Reg.wantedEnd,
    Reg.bandEnd, Reg.catalogue}

/-- Preserve the protocol through operations on any of the other caller work registers. -/
public theorem Parameters.of_frame {L m N Q : ℕ} {x y : Data 160}
    (hx : Parameters L m N Q x) (h : ∀ i ∈ parameterRegisters, y.regs i = x.regs i) :
    Parameters L m N Q y := by
  regs_frame

/-- Existing native callees operate below register 96, leaving this caller protocol intact. -/
public theorem Parameters.reframe {L m N Q : ℕ} {x y : Data 160}
    (hx : Parameters L m N Q x) (h : ∀ i, 96 ≤ i.val → y.regs i = x.regs i) :
    Parameters L m N Q y := by
  regs_frame

/-- Assigning a working register does not change any persistent parameter. -/
public theorem Parameters.set_work {L m N Q : ℕ} {x : Data 160}
    (hx : Parameters L m N Q x) (i : Fin 160) (hi : i ∉ parameterRegisters) (v : ℕ) :
    Parameters L m N Q (x.set i v) := hx.of_frame (by
  intro j hj
  have hji : j ≠ i := fun heq => hi (heq ▸ hj)
  simp only [Data.set_regs, Function.update_of_ne hji])

/-- Memory writes preserve the scalar protocol. -/
public theorem Parameters.write {L m N Q : ℕ} {x : Data 160}
    (hx : Parameters L m N Q x) (a v : ℕ) : Parameters L m N Q (x.write a v) :=
  hx.of_frame (by intro i _; rfl)

/-! ### Protected original-input and coordinate transfers -/

/-- Original input, its protected copy and the coordinate adaptation all fit the allocation. -/
public theorem transfer_bounds (L m N Q : ℕ) :
    inputEnd m N Q ≤ snapshotBase L m N Q ∧
      snapshotBase L m N Q + inputEnd m N Q ≤ memoryEnd L m N Q ∧
      5 + 2 * Q ≤ snapshotBase L m N Q + queryInputBase m N ∧
      snapshotBase L m N Q + queryInputBase m N + 2 * Q ≤ memoryEnd L m N Q := by
  have h10 := Nat.zero_le (10 ^ L)
  unfold memoryEnd stampBase scratchBase outputBase groupedBase originalBase codeBase
    offsetBase snapshotBase queryInputBase inputEnd
  omega

/-- Any allocated endpoint fits without assumptions about intermediate machine states. -/
public theorem allocated_fits {w L m N Q a : ℕ} (hfit : Fits w (wordBudget L m N Q))
    (ha : a ≤ memoryEnd L m N Q + 16) : Fits w a :=
  (caller_fits hfit).of_le (by omega)

/-- Three charged argument instructions that leave source `s`, destination `d` and length `n` in
the copy registers, followed by the native copy. The caller protocol and every register beyond the
copy routine other than the three arguments are preserved; the fits and the separation of the two
ranges are numerical layout obligations. -/
public theorem exec_setupCopy {w L m N Q s d n : ℕ} {setup : Code .standard 160} (x : Data 160)
    (hp : Parameters L m N Q x) (hfit : Fits w (wordBudget L m N Q))
    (hsetup : ExecWithin w setup x
      (((x.set Reg.source s).set Reg.destination d).set Reg.length n) 3)
    (hs : s + n ≤ memoryEnd L m N Q + 16) (hd : d + n ≤ memoryEnd L m N Q + 16)
    (hsep : s + n ≤ d ∨ d + n ≤ s ∨ s = d) :
    ∃ y, ExecWithin w (.seq setup copyCall) x y (7 * n + 10) ∧ Parameters L m N Q y ∧
      y.mem = ArrayCopy.copyPrefix x.mem s d n ∧
      (∀ i, 7 ≤ i.val → i ≠ Reg.source → i ≠ Reg.destination → i ≠ Reg.length →
        y.regs i = x.regs i) := by
  let z := ((x.set Reg.source s).set Reg.destination d).set Reg.length n
  have zp : Parameters L m N Q z := by regs_frame
  obtain ⟨y, he, hm, hf⟩ := exec_copyCall z (allocated_fits hfit (by omega))
    (by dsimp only [z]
        wram_simp
        exact allocated_fits hfit hs)
    (by dsimp only [z]
        wram_simp
        exact allocated_fits hfit hd)
    (by dsimp only [z]
        wram_simp
        exact hsep)
  dsimp only [z] at he hm
  wram_simp at he hm
  refine ⟨y, (hsetup.seq he).mono (by omega), zp.reframe fun i hi => hf i (by omega),
    hm, fun i hi hs hd hl => ?_⟩
  rw [hf i hi]
  dsimp only [z]
  wram_simp

/-- The actual input snapshot uses three argument instructions and the native copy loop. -/
public theorem exec_saveInput {w L m N Q : ℕ} (x : Data 160)
    (hp : Parameters L m N Q x) (hfit : Fits w (wordBudget L m N Q)) :
    ∃ y, ExecWithin w saveInput x y (7 * inputEnd m N Q + 10) ∧
      Parameters L m N Q y ∧
      y.mem = ArrayCopy.copyPrefix x.mem 0 (snapshotBase L m N Q) (inputEnd m N Q) := by
  have hb := transfer_bounds L m N Q
  obtain ⟨y, he, hy, hm, -⟩ := exec_setupCopy x hp hfit (show ExecWithin (B := .standard) w (ram[
      Reg.source ← Reg.zero;
      Reg.destination ← Reg.snapshot;
      Reg.length ← Reg.inputSize ]) x _ 3 by wram_exec *)
    (by omega) (by omega) (.inl (by omega))
  exact ⟨y, he, hy, hm⟩

/-- Real coordinate words are copied from the protected original input to address five.
The caller's original prefix remains protected in its snapshot for final restoration. -/
public theorem exec_prepareQueries {w L m N Q : ℕ} (x : Data 160)
    (hp : Parameters L m N Q x) (hfit : Fits w (wordBudget L m N Q)) :
    ∃ y, ExecWithin w prepareQueries x y (14 * Q + 10) ∧ Parameters L m N Q y ∧
      y.mem = ArrayCopy.copyPrefix x.mem
        (snapshotBase L m N Q + queryInputBase m N) 5 (2 * Q) := by
  have hb := transfer_bounds L m N Q
  have hs : Fits w (snapshotBase L m N Q + queryInputBase m N) :=
    allocated_fits hfit (by omega)
  have hn : Fits w (Q * 2) := allocated_fits hfit (by
    have := Nat.zero_le (10 ^ L)
    unfold memoryEnd stampBase scratchBase outputBase groupedBase originalBase codeBase
      offsetBase snapshotBase inputEnd
    omega)
  obtain ⟨y, he, hy, hm, -⟩ := exec_setupCopy x hp hfit (show ExecWithin (B := .standard) w (ram[
      Reg.source ← Reg.snapshot + Reg.queryOffset;
      Reg.destination ← Reg.five;
      Reg.length ← Reg.queryCount * Reg.two ]) x _ 3 by wram_exec * [hs, hn])
    (by omega) (by omega) (.inr (.inl (by omega)))
  exact ⟨y, he.mono (by omega), hy, by rw [hm, Nat.mul_comm]⟩

/-- Restore the entire original prefix through the same actual copy routine. Answers and
all memory outside the prefix remain unchanged. -/
public theorem exec_restoreInput {w L m N Q : ℕ} (x : Data 160)
    (hp : Parameters L m N Q x) (hfit : Fits w (wordBudget L m N Q)) :
    ∃ y, ExecWithin w restoreInput x y (7 * inputEnd m N Q + 10) ∧
      Parameters L m N Q y ∧
      y.mem = ArrayCopy.copyPrefix x.mem (snapshotBase L m N Q) 0 (inputEnd m N Q) := by
  have hb := transfer_bounds L m N Q
  obtain ⟨y, he, hy, hm, -⟩ := exec_setupCopy x hp hfit (show ExecWithin (B := .standard) w (ram[
      Reg.source ← Reg.snapshot;
      Reg.destination ← Reg.zero;
      Reg.length ← Reg.inputSize ]) x _ 3 by wram_exec *)
    (by omega) (by omega) (.inr (.inl (by omega)))
  exact ⟨y, he, hy, hm⟩

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.QueriedProduct
