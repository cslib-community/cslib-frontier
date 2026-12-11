/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxBatch
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Product.Input
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Product.Routing
import CslibFrontier.Computability.WordRAM.Admission
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Foundations.Data.Nat.PowClog
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.List.GetD

/-!
# Layout, controller, input, state, width admission and charge ledger for routed box products

Defines the shared box-geometry allocation, one-geometry controller code, appended-threshold input
convention, persistent state invariants, front/snapshot program prefixes, original-input width
admission and per-tile charge ledger.

## Main definitions

* `BoxProduct.directoryBase`, `BoxProduct.recordBase`, `BoxProduct.valueBase`,
  `BoxProduct.stackBase`, `BoxProduct.resultBase`, `BoxProduct.memoryEnd`,
  `BoxProduct.wordBudget`: shared box-geometry allocation and envelopes.
* `BoxProduct.program`, `BoxProduct.programFromSnapshot`, `BoxProduct.front`,
  `BoxProduct.frontFromSnapshot`: complete and post-snapshot fixed native box-product code.
* `BoxProduct.input`: original matrices, coordinates and appended ordinary threshold word.
* `BoxProduct.Parameters`, `BoxProduct.Geometry`: persistent high-register and geometry invariants.
* `BoxProduct.admissionWidth`, `BoxProduct.wordBound`: original-input width and word bounds.
* `BoxProduct.batchUnit`, `BoxProduct.tileCharge`, `BoxProduct.timeBound`: instruction ledger.

## Main results

* `BoxProduct.input_fits`, `BoxProduct.input_prefix`, `BoxProduct.input_threshold`: initialized
  input fit and readback.
* `BoxProduct.admission_bounds`, `BoxProduct.program_size_le`, `BoxProduct.not_readsWidth`:
  logarithmic width admission and fixed width-free code bounds.
* `BoxProduct.sum_tileCharge`: exact occurrence-sensitive tile-charge sum.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxProduct

open Cslib.WordRAM Cslib.Algorithms.MatrixMultiplication.Schonhage
open scoped BigOperators

/-! ### Allocation and original-input bounds -/

/-- First shared box-directory word, above every existing producer/caller buffer. -/
@[expose] def directoryBase (L m N Q : ℕ) : ℕ := QueriedProduct.memoryEnd L m N Q

/-- Compact geometry follows all shared directory slots. -/
@[expose] def recordBase (L m t N Q : ℕ) : ℕ :=
  directoryBase L m N Q + (m - t + 1) * 10 ^ L

/-- Each tile's retained signed values follow the compact three-word geometry. -/
@[expose] def valueBase (L m t N Q : ℕ) : ℕ :=
  recordBase L m t N Q + 3 * (boxes L m t).card

/-- Reusable sparse-query stack, beyond all retained values. -/
@[expose] def stackBase (L m t N Q : ℕ) : ℕ :=
  valueBase L m t N Q + (boxes L m t).card

/-- Reusable temporary answers, copied into the actual grouped span after each tile. -/
@[expose] def resultBase (L m t N Q : ℕ) : ℕ :=
  stackBase L m t N Q + 5 * BoxQuery.stackCapacity L

/-- One past every possible write, including the largest temporary answer span. -/
@[expose] def memoryEnd (L m t N Q : ℕ) : ℕ := resultBase L m t N Q + Q

/-- Original matrix entries bound all shared encoding operands. -/
@[expose] def encodedBound (L A : ℕ) : ℕ := 7 ^ L * A

/-- One original-entry magnitude envelope covers both the existing producer and sparse boxes. -/
@[expose] def magnitudeBound (L A : ℕ) : ℕ :=
  QueriedProduct.magnitudeBound L A +
    BoxQuery.magnitudeBound L (encodedBound L A) (encodedBound L A)

/-- Original scalar/allocation envelope; no intermediate-state fit certificate is an input. -/
@[expose] def wordBudget (L m t N Q : ℕ) : ℕ :=
  10000 * (QueriedProduct.wordBudget L m N Q + memoryEnd L m t N Q +
    directoryBase L m N Q + recordBase L m t N Q + valueBase L m t N Q +
    (m - t + 1) * 10 ^ L + (L + 1) * 10 ^ L + L + m + t + N + Q + 64)

/-! ### Original scalar and magnitude admission -/

/-- The old router, producer and reconstruction use a smaller original scalar envelope. -/
theorem old_fits {W L m t N Q : ℕ} (h : Fits W (wordBudget L m t N Q)) :
    Fits W (QueriedProduct.wordBudget L m N Q) :=
  h.of_le (by unfold wordBudget; omega)

/-- Every old signed producer admission follows from the common original-entry envelope. -/
theorem old_magnitude {w L A : ℕ} (h : magnitudeBound L A < 2 ^ (w - 1)) :
    QueriedProduct.magnitudeBound L A < 2 ^ (w - 1) := by
  unfold magnitudeBound at h
  omega

/-- Original matrix entries admit the new sparse-query envelope for both shared encodings. -/
theorem box_magnitude {w L A : ℕ} (hw : 0 < w)
    (h : magnitudeBound L A < 2 ^ (w - 1)) :
    GenericRAM.Signed.Fits w
      (BoxQuery.magnitudeBound L (encodedBound L A) (encodedBound L A) : ℕ) := by
  have hb : BoxQuery.magnitudeBound L (encodedBound L A) (encodedBound L A) <
      2 ^ (w - 1) := by unfold magnitudeBound at h; omega
  refine ⟨hw, ?_, by exact_mod_cast hb⟩
  have hnonneg : 0 ≤
      (BoxQuery.magnitudeBound L (encodedBound L A) (encodedBound L A) : ℤ) := by positivity
  have hpow : 0 ≤ (2 : ℤ) ^ (w - 1) := by positivity
  omega

/-! ### One-geometry box-product controller -/

/-- Reuse the unchanged fixed box kernels in the caller's low register bank. -/
@[expose] def boxBank (i : Fin 64) : Fin 160 := ⟨i.val, by omega⟩

theorem boxBank_injective : Function.Injective boxBank := by
  intro i j h
  exact Fin.ext (congrArg (fun i : Fin 160 => i.val) h)

namespace Reg

/-- Ordinary original threshold, retained before low-memory producer reuse. -/
abbrev threshold : Fin 160 := 147
/-- Actual shared box-directory base. -/
abbrev directory : Fin 160 := 148
/-- Actual compact descriptor base. -/
abbrev records : Fin 160 := 149
/-- Actual reusable signed value-table base. -/
abbrev values : Fin 160 := 150
/-- Actual computed compact box count. -/
abbrev count : Fin 160 := 151
/-- Actual reusable temporary-answer base, above the work stack. -/
abbrev results : Fin 160 := 152

end Reg

/-- Supply original scalars to the actual geometry constructor. -/
@[expose] def geometryHead : Code .standard 160 :=
  let L := boxBank BoxTable.Reg.levels
  let m := boxBank BoxTable.Reg.inner
  let t := boxBank BoxTable.Reg.threshold
  let D := boxBank BoxTable.Reg.directory
  ram[ Reg.directory ← QueriedProduct.Reg.memoryLimit;
    L ← QueriedProduct.Reg.depth; m ← QueriedProduct.Reg.inner;
    t ← Reg.threshold; D ← Reg.directory ]

/-- Retain the computed geometry and initialize the actual tile index and temporary answers. -/
@[expose] def geometryFinish : Code .standard 160 :=
  let R := boxBank BoxTable.Reg.records
  let V := boxBank BoxTable.Reg.values
  let K := boxBank BoxTable.Reg.count
  ram[ Reg.records ← R; Reg.values ← V; Reg.count ← K;
    Reg.results ← QueriedProduct.Reg.depth + QueriedProduct.Reg.one;
    Reg.results ← Reg.results * QueriedProduct.Reg.leaves;
    QueriedProduct.Reg.temporary ← #10;
    Reg.results ← Reg.results + QueriedProduct.Reg.temporary;
    QueriedProduct.Reg.temporary ← #5;
    Reg.results ← Reg.results * QueriedProduct.Reg.temporary;
    Reg.results ← Reg.results + Reg.values; Reg.results ← Reg.results + Reg.count;
    QueriedProduct.Reg.index ← #0 ]

/-- Construct the real geometry once, before the entire tile loop. -/
@[expose] def prepareGeometry : Code .standard 160 :=
  .seq geometryHead (.seq (BoxTable.geometry.rename boxBank) geometryFinish)

/-- Restore every low scalar read by the retained-value constructor after ordinary span setup. -/
@[expose] def restoreBoxArguments : Code .standard 160 :=
  let L := boxBank BoxTable.Reg.levels
  let m := boxBank BoxTable.Reg.inner
  let t := boxBank BoxTable.Reg.threshold
  let H := boxBank BoxTable.Reg.height
  let T := boxBank BoxTable.Reg.span
  let D := boxBank BoxTable.Reg.directory
  let R := boxBank BoxTable.Reg.records
  let V := boxBank BoxTable.Reg.values
  let K := boxBank BoxTable.Reg.count
  let A := boxBank BoxTable.Reg.arrayA
  let B := boxBank BoxTable.Reg.arrayB
  let S := boxBank BoxTable.Reg.slots
  let oldA := QueriedProduct.bank PrunedQuery.arrayA
  let oldB := QueriedProduct.bank PrunedQuery.arrayB
  ram[ ⟪BoxTable.constants.rename boxBank⟫; A ← oldA; B ← oldB;
    L ← QueriedProduct.Reg.depth; m ← QueriedProduct.Reg.inner; t ← Reg.threshold;
    H ← m - t; T ← QueriedProduct.Reg.leaves; D ← Reg.directory;
    R ← Reg.records; V ← Reg.values; K ← Reg.count;
    S ← H + QueriedProduct.Reg.one; S ← S * T ]

/-- Save the computed low ABI before its registers are reused by the box constructor. -/
@[expose] def batchArguments : Code .standard 160 :=
  let next := boxBank BoxBatch.Reg.next
  let stop := boxBank BoxBatch.Reg.stop
  let output := boxBank BoxBatch.Reg.output
  let queries := QueriedProduct.bank PrunedQuery.queries
  let count := QueriedProduct.bank PrunedQuery.queryCount
  let answers := QueriedProduct.bank PrunedQuery.output
  ram[ next ← queries; stop ← queries + count; output ← Reg.results;
    QueriedProduct.Reg.destination ← answers; QueriedProduct.Reg.length ← count ]

/-- Reuse actual span/pointer arithmetic, retain the real cursors and fully restore the box ABI. -/
@[expose] def tileArguments : Code .standard 160 :=
  .seq QueriedProduct.tileArguments (.seq batchArguments restoreBoxArguments)

/-- Actual temporary-result copy, retaining the original protected grouped-answer layout. -/
@[expose] def copyResults : Code .standard 160 :=
  .seq (ram[ QueriedProduct.Reg.source ← Reg.results ]) QueriedProduct.copyCall

/-- One native retained table, all sparse queries in its real span, and actual answer delivery. -/
@[expose] def tileStep : Code .standard 160 :=
  .seq tileArguments (.seq (BoxTable.tile.rename boxBank)
    (.seq (BoxBatch.queryProgram.rename boxBank)
      (.seq copyResults (ram[
        QueriedProduct.Reg.index ← QueriedProduct.Reg.index + QueriedProduct.Reg.one ]))))

/-- All tiles use the same compact geometry and reusable value/query/result allocation. -/
@[expose] def evaluateTiles : Code .standard 160 :=
  .loop (.lt QueriedProduct.Reg.index QueriedProduct.Reg.tiles) tileStep

/-! ### Original matrix, coordinate and threshold input -/

/-- Original matrix/coordinate words, followed by one ordinary threshold word. -/
@[expose] def input {m N : ℕ} (bits : Bool) (L t : ℕ)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) : List ℕ := QueriedProduct.input bits L X Y qs ++ [t]

/-- Every original word, including the threshold and native length header, has this extent. -/
theorem input_length {m N : ℕ} (bits : Bool) (L t : ℕ)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) :
    (input bits L t X Y qs).length = QueriedProduct.inputEnd m N qs.length := by
  simpa only [input, List.length_append, List.length_singleton] using
    QueriedProduct.input_length bits L X Y qs

/-- Appending the threshold preserves every original positive-address matrix/coordinate word.
Address zero instead records the new literal input length. -/
theorem input_prefix {L m t N : ℕ} (bits : Bool)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (p : ℕ) (hp : 0 < p)
    (hbound : p < QueriedProduct.inputEnd m N qs.length) :
    (State.init (input bits L t X Y qs) : State 160).data.mem p =
      (State.init (QueriedProduct.input bits L X Y qs) : State 160).data.mem p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  change (Data.init (input bits L t X Y qs) : Data 160).mem (k + 1) =
    (Data.init (QueriedProduct.input bits L X Y qs) : Data 160).mem (k + 1)
  rw [Data.init_mem_succ, Data.init_mem_succ]
  exact List.getD_append _ _ _ _
    (Nat.lt_of_succ_lt_succ (hbound.trans_eq (QueriedProduct.input_length bits L X Y qs).symm))

/-- The final original word contains precisely the supplied threshold. -/
theorem input_threshold {L m t N : ℕ} (bits : Bool)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) :
    (State.init (input bits L t X Y qs) : State 160).data.mem
      (QueriedProduct.inputEnd m N qs.length) = t := by
  rw [← QueriedProduct.input_length bits L X Y qs]
  change (Data.init (input bits L t X Y qs) : Data 160).mem
    ((QueriedProduct.input bits L X Y qs).length + 1) = t
  rw [Data.init_mem_succ]
  simp [input]

/-- All original words fit from original dimensions, threshold and entry magnitudes. -/
theorem input_fits {w L m t N A : ℕ} (hw : 0 < w) (hm : m ≤ L) (bits : Bool)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (hX : ∀ i k, |X i k| ≤ (A : ℤ))
    (hY : ∀ k j, |Y k j| ≤ (A : ℤ)) (hmag : magnitudeBound L A < 2 ^ (w - 1))
    (hfit : Fits (w + 2) (wordBudget L m t N qs.length)) :
    InputFits (w + 2) (input bits L t X Y qs) := by
  have hold := QueriedProduct.input_fits hw hm bits X Y qs hX hY
    (old_magnitude hmag) (old_fits hfit)
  constructor
  · rw [input_length]
    exact hfit.of_le (by unfold wordBudget QueriedProduct.wordBudget; omega)
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact hold.2 v hv
    · obtain rfl := List.mem_singleton.mp hv
      exact hfit.of_le (by unfold wordBudget; omega)

/-! ### Persistent box-product geometry and fit bounds -/

section

attribute [local wram_arith] recordBase valueBase wordBudget

/-- Actual high-register contents retained between all tile calls. -/
structure Parameters (L m t N Q : ℕ) (x : Data 160) : Prop where
  /-- Original threshold. -/
  threshold : x.regs Reg.threshold = t
  /-- Shared directory. -/
  directory : x.regs Reg.directory = directoryBase L m N Q
  /-- Computed compact descriptors. -/
  records : x.regs Reg.records = recordBase L m t N Q
  /-- Reusable compact signed values. -/
  values : x.regs Reg.values = valueBase L m t N Q
  /-- Actual compact count. -/
  count : x.regs Reg.count = (boxes L m t).card
  /-- Reusable actual temporary results. -/
  results : x.regs Reg.results = resultBase L m t N Q

/-- Pure directory/descriptor readback, with no execution, frame or cost certificate. -/
structure Geometry (L m t N Q : ℕ) (μ : ℕ → ℕ) : Prop where
  /-- Actual directory ranks, including invalid zero words. -/
  directory : ∀ s < (m - t + 1) * 10 ^ L,
    μ (directoryBase L m N Q + s) = BoxTable.directoryWord L (m - t) s
  /-- Actual completed leaf codes. -/
  code : ∀ s < (m - t + 1) * 10 ^ L, BoxTable.Eligible L (m - t) s →
    μ (recordBase L m t N Q + 3 * Nat.count (BoxTable.Eligible L (m - t)) s) =
      BoxTable.recordCode L s
  /-- Actual star counts. -/
  stars : ∀ s < (m - t + 1) * 10 ^ L, BoxTable.Eligible L (m - t) s →
    μ (recordBase L m t N Q + 3 * Nat.count (BoxTable.Eligible L (m - t)) s + 1) =
      BoxTable.recordStars L s
  /-- Actual highest-star place values. -/
  stride : ∀ s < (m - t + 1) * 10 ^ L, BoxTable.Eligible L (m - t) s →
    μ (recordBase L m t N Q + 3 * Nat.count (BoxTable.Eligible L (m - t)) s + 2) =
      BoxTable.recordStride L s

/-- The current geometry supplies the constructor's readonly catalogue without tying its
outside frame to a previous tile's values. -/
theorem Geometry.catalogue {L m t N Q : ℕ} {μ : ℕ → ℕ} (h : Geometry L m t N Q μ) :
    BoxTable.CataloguePrefix L (m - t) (directoryBase L m N Q) (recordBase L m t N Q)
      ((m - t + 1) * 10 ^ L) μ μ :=
  ⟨h.directory, h.code, h.stars, h.stride, fun _ _ _ => rfl⟩

/-- Writes outside the directory and compact descriptors preserve the actual shared geometry. -/
theorem Geometry.reframe {L m t N Q : ℕ} {μ ν : ℕ → ℕ} (h : Geometry L m t N Q μ)
    (hf : ∀ p, directoryBase L m N Q ≤ p → p < valueBase L m t N Q → ν p = μ p) :
    Geometry L m t N Q ν := by
  have hrec (d : ℕ) {s : ℕ} (hs : s < (m - t + 1) * 10 ^ L) (hv : BoxTable.Eligible L (m - t) s)
      (hd : d < 3) :
      ν (recordBase L m t N Q + 3 * Nat.count (BoxTable.Eligible L (m - t)) s + d) =
        μ (recordBase L m t N Q + 3 * Nat.count (BoxTable.Eligible L (m - t)) s + d) := by
    have hk := BoxTable.count_lt_card_boxes hs hv
    exact hf _ (by wram_omega) (by wram_omega)
  refine ⟨fun s hs => ?_, fun s hs hv => (hrec 0 hs hv (by decide)).trans (h.code s hs hv),
    fun s hs hv => (hrec 1 hs hv (by decide)).trans (h.stars s hs hv),
    fun s hs hv => (hrec 2 hs hv (by decide)).trans (h.stride s hs hv)⟩
  rw [hf _ (by omega) (by wram_omega)]
  exact h.directory s hs

/-- The full allocation and one-past-end cursor values fit the original envelope. -/
theorem allocated_fits {w L m t N Q n : ℕ} (hfit : Fits w (wordBudget L m t N Q))
    (hn : n ≤ memoryEnd L m t N Q) : Fits w n :=
  hfit.of_le (by wram_omega)

attribute [local wram_arith] directoryBase resultBase stackBase memoryEnd BoxBatch.addressBound
  BoxQuery.queryAddressBound QueriedProduct.memoryEnd QueriedProduct.stampBase
  QueriedProduct.scratchBase QueriedProduct.outputBase QueriedProduct.groupedBase
  QueriedProduct.originalBase QueriedProduct.codeBase QueriedProduct.offsetBase

/-- Every old producer/group buffer precedes the shared box geometry, followed in order
by compact records, retained values, query stack and temporary answers. -/
theorem allocation_order (L m t N Q : ℕ) :
    BandPreparation.memoryEnd L m N ≤ directoryBase L m N Q ∧
    QueriedProduct.groupedBase L m N Q + Q ≤ directoryBase L m N Q ∧
    QueriedProduct.codeBase L m N Q + Q ≤ directoryBase L m N Q ∧
    directoryBase L m N Q ≤ recordBase L m t N Q ∧
    recordBase L m t N Q ≤ valueBase L m t N Q ∧
    valueBase L m t N Q + (boxes L m t).card ≤ resultBase L m t N Q := by
  wram_omega [(QueriedProduct.producers_le_snapshot L m N Q).1, Nat.zero_le (10 ^ L)]

/-- Original admission covers one retained-value constructor on any actual producer pointers. -/
theorem tile_fits {W L m t N Q AA BB : ℕ} (hfit : Fits W (wordBudget L m t N Q))
    (hA : AA ≤ directoryBase L m N Q) (hB : BB ≤ directoryBase L m N Q) :
    Fits W (directoryBase L m N Q + recordBase L m t N Q + valueBase L m t N Q + AA + BB +
      20 * ((m - t + 1) * 10 ^ L) + 20 * 10 ^ L + 30) :=
  hfit.of_le (by wram_omega [Nat.le_mul_of_pos_left (10 ^ L) (by omega : 0 < L + 1)])

/-- Original admission covers the sparse batch and every one-past-end cursor. -/
theorem batch_fits {W L m t N Q AA BB C n : ℕ} (hfit : Fits W (wordBudget L m t N Q))
    (hA : AA ≤ directoryBase L m N Q) (hB : BB ≤ directoryBase L m N Q)
    (hC : C ≤ directoryBase L m N Q) (hn : n ≤ Q) :
    Fits W (BoxBatch.addressBound L t AA BB (directoryBase L m N Q)
      (valueBase L m t N Q) (boxes L m t).card C (resultBase L m t N Q) n) :=
  hfit.of_le (by wram_omega)

/-- The shared encodings precede every protected group and answer word. -/
theorem band_before_grouped (L m N Q : ℕ) :
    BandPreparation.memoryEnd L m N ≤ QueriedProduct.groupedBase L m N Q := by
  wram_omega [(QueriedProduct.producers_le_snapshot L m N Q).1]

/-- Every increment of the actual bounded tile index fits the original input envelope. -/
theorem index_fits {W L m t N Q j : ℕ} (hfit : Fits W (wordBudget L m t N Q))
    (hj : j < numBands L m N ^ 2) : Fits W (j + 1) :=
  allocated_fits hfit (by wram_omega [allocation_order L m t N Q])

end

/-! ### Routing, band production and complete program definitions -/

/-- Locate the final original threshold word using computed matrix dimensions. -/
@[expose] def thresholdLoad : Code .standard 160 :=
  let rows := QueriedProduct.bank BandPreparation.rows
  let columns := QueriedProduct.bank BandPreparation.columns
  ram[
    QueriedProduct.Reg.address ← #4;
    QueriedProduct.Reg.queryCount ← *QueriedProduct.Reg.address;
    QueriedProduct.Reg.address ← rows * columns;
    QueriedProduct.Reg.address ← QueriedProduct.Reg.address + QueriedProduct.Reg.address;
    QueriedProduct.Reg.value ← QueriedProduct.Reg.queryCount + QueriedProduct.Reg.queryCount;
    QueriedProduct.Reg.address ← QueriedProduct.Reg.address + QueriedProduct.Reg.value;
    QueriedProduct.Reg.value ← #5;
    QueriedProduct.Reg.address ← QueriedProduct.Reg.address + QueriedProduct.Reg.value;
    Reg.threshold ← *QueriedProduct.Reg.address ]

/-- Read the ordinary threshold before either producer mutates the original payload. -/
@[expose] def loadThreshold : Code .standard 160 :=
  .seq QueriedProduct.parameters thresholdLoad

/-- Shared actual routing, matrix adaptation and bands from a populated snapshot. -/
@[expose] def frontFromSnapshot (bits : Bool) : Code .standard 160 :=
  .seq QueriedProduct.routingFromSnapshot (.seq (QueriedProduct.prepareMatrices bits)
    (BandPreparation.program.rename QueriedProduct.bank))

/-- Charge all actual routing, matrix adaptation and band construction after the snapshot. -/
@[expose] def snapshotFrontTime (L m N Q : ℕ) : ℕ :=
  QueriedProduct.routingFromSnapshotTime L m N Q + (8 * (2 * (N * D m)) + 10) +
    BandPreparation.timeBound L m N

/-- Actual original-coordinate routing and actual shared band encodings. -/
@[expose] def front (bits : Bool) : Code .standard 160 :=
  .seq loadThreshold (.seq QueriedProduct.prepareRouting
    (.seq (QueriedProduct.prepareMatrices bits)
      (BandPreparation.program.rename QueriedProduct.bank)))

/-- Restore the appended original threshold after the unchanged original-prefix restoration. -/
@[expose] def restoreThreshold : Code .standard 160 := ram[
  QueriedProduct.Reg.address ← QueriedProduct.Reg.inputSize;
  *QueriedProduct.Reg.address ← Reg.threshold ]

/-- Both original-prefix restoration and the additional original threshold store are charged. -/
@[expose] def restoreInput : Code .standard 160 :=
  .seq QueriedProduct.restoreInput restoreThreshold

/-- Complete fixed native product: real routing/encodings, one geometry construction,
all retained-table query batches, original-order reconstruction and input restoration. -/
@[expose] def program (bits : Bool) : Code .standard 160 :=
  .seq (front bits) (.seq prepareGeometry (.seq evaluateTiles
    (.seq QueriedProduct.reconstruct restoreInput)))

/-- Complete shared suffix, including exact occurrence reconstruction and restoration. -/
@[expose] def programFromSnapshot (bits : Bool) : Code .standard 160 :=
  .seq (frontFromSnapshot bits) (.seq prepareGeometry (.seq evaluateTiles
    (.seq QueriedProduct.reconstruct restoreInput)))

/-- Readonly preliminary parameter pass and the nine actual threshold-adapter instructions. -/
@[expose] def thresholdTime (L : ℕ) : ℕ :=
  ((16 * L + 49) + ((6 * L + 16) * 2 ^ L + 16)) + 9

/-- The charged original routing, actual matrix adaptation and shared encoding preparation. -/
@[expose] def frontTime (L m N Q : ℕ) : ℕ :=
  thresholdTime L + QueriedProduct.routingTimeBound L m N Q +
    (8 * (2 * (N * D m)) + 10) + BandPreparation.timeBound L m N

/-! ### Original-input width admission and code bounds -/

/-- Sufficient physical width derived from original dimensions, threshold and entry magnitude. -/
@[expose] def admissionWidth (L m t N Q A : ℕ) : ℕ :=
  Nat.clog 2 (magnitudeBound L A + wordBudget L m t N Q + 1) + 3

/-- Width admission is positive even for zero-size matrices and zero-magnitude entries. -/
theorem admissionWidth_pos (L m t N Q A : ℕ) : 0 < admissionWidth L m t N Q A := by
  unfold admissionWidth
  omega

/-- Original-input logarithmic admission derives all separate scalar and signed budgets. -/
theorem admission_bounds {W L m t N Q A : ℕ}
    (hW : admissionWidth L m t N Q A ≤ W) :
    0 < W - 2 ∧ magnitudeBound L A < 2 ^ ((W - 2) - 1) ∧
      Fits W (wordBudget L m t N Q) := by
  have hs : Nat.clog 2 (magnitudeBound L A + wordBudget L m t N Q + 1) ≤ (W - 2) - 1 := by
    unfold admissionWidth at hW
    omega
  refine ⟨by unfold admissionWidth at hW; omega, ?_, ?_⟩
  · exact fits_of_lt_clog_le
      (by omega : magnitudeBound L A < magnitudeBound L A + wordBudget L m t N Q + 1) hs
  · exact fits_of_lt_clog_le
      (by omega : wordBudget L m t N Q < magnitudeBound L A + wordBudget L m t N Q + 1) (by omega)

/-- Original-input word/support envelope, independent of larger admitted physical widths. -/
@[expose] def wordBound (L m t N Q A : ℕ) : ℕ :=
  16 * (magnitudeBound L A + wordBudget L m t N Q + 1)

/-- Every minimum-admission word is strictly below the same original-input envelope. -/
theorem pow_admissionWidth_lt_wordBound (L m t N Q A : ℕ) :
    2 ^ admissionWidth L m t N Q A < wordBound L m t N Q A := by
  let budget := magnitudeBound L A + wordBudget L m t N Q + 1
  have h : 2 ^ Nat.clog 2 budget < 2 * budget :=
    Nat.pow_clog_lt_mul Nat.one_lt_two (Nat.succ_ne_zero _)
  change 2 ^ (Nat.clog 2 budget + 3) < 16 * budget
  rw [pow_add]
  omega

/-- Complete native code, including halt, has constant size independently of all inputs. -/
theorem program_size_le (bits : Bool) : (program bits).size + 1 ≤ 32768 := by
  cases bits <;> decide +kernel

/-- Neither input mode reads physical width. -/
theorem not_readsWidth (bits : Bool) : ¬(program bits).ReadsWidth := by
  cases bits <;> exact Code.not_readsWidth_of_readsWidthBool rfl

/-! ### Original-input instruction ledger -/

/-- Uniform sparse-batch charge for one original wanted-code occurrence. -/
@[expose] def batchUnit (L m t : ℕ) : ℕ :=
  258 * (L + 1) * (∑ d ∈ Finset.range (t + 1), alpha m d) + 34

/-- Actual retained table, sparse queries, result copying and outer control for one tile. -/
@[expose] def tileCharge {N : ℕ} (L m t : ℕ) (qs : List (Fin N × Fin N)) (j : ℕ) : ℕ :=
  328 * (boxes L m t).card +
    Nat.count (fun i => (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) i = j) qs.length *
      (batchUnit L m t + 7) + 65

/-- Actual frontend, one shared geometry, all tile calls, reconstruction and input restoration.
The final halt is charged separately. Every query occurrence contributes to its own tile. -/
@[expose] def timeBound {N : ℕ} (L m t : ℕ) (qs : List (Fin N × Fin N)) : ℕ :=
  frontTime L m N qs.length + (BoxTable.geometryTime L m t + 17) +
    ((∑ j ∈ Finset.range (numBands L m N ^ 2), tileCharge L m t qs j) + 2) +
    (9 * qs.length + 3) + (7 * QueriedProduct.inputEnd m N qs.length + 12)

/-- Every original occurrence is charged exactly once, even when coordinates repeat. -/
theorem sum_tileCharge {L m N : ℕ} (hm : m ≤ L) (t : ℕ)
    (qs : List (Fin N × Fin N)) :
    (∑ j ∈ Finset.range (numBands L m N ^ 2), tileCharge L m t qs j) =
      numBands L m N ^ 2 * (328 * (boxes L m t).card + 65) +
        qs.length * (batchUnit L m t + 7) := by
  have hkey (i : ℕ) (hi : i < qs.length) :
      (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) i < numBands L m N ^ 2 :=
    Wanted.tileKey_lt hm _ (Wanted.inputPairs_lt qs i hi).1 (Wanted.inputPairs_lt qs i hi).2
  have hcount := CountingSort.sum_count_eq_count_lt
    (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) qs.length (numBands L m N ^ 2)
  rw [Nat.count_of_forall hkey] at hcount
  sum_ring [tileCharge, Finset.sum_add_distrib, ← Finset.sum_mul, hcount, Finset.card_range]

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxProduct
