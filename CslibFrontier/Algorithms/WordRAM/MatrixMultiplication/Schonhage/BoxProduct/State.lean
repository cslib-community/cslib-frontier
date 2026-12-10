/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxProduct.Program
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxProduct.Admission

/-!
# Persistent routed box-product geometry

The high scalar protocol contains only original parameters and actual computed addresses.
The geometry predicate records the four readonly families of directory/descriptor words.
It is independent of the changing per-tile values, query stack and temporary results.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxProduct

open Cslib.WordRAM Cslib.Algorithms.MatrixMultiplication.Schonhage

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

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxProduct
