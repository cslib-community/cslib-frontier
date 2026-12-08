/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxProduct.State
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxProduct.Charges
import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxProduct.Tile
import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Product.Tiles

/-!
# All routed tiles with one shared box geometry

Every actual group span is evaluated against the shared band encodings. The geometry
is never rebuilt by this loop; values, stack and temporary answers are reused. The
charged sum counts each original request occurrence only in its own tile.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxProduct

open Cslib.WordRAM Cslib.Algorithms.MatrixMultiplication.Schonhage
open scoped BigOperators

/-- The fixed native loop evaluates every original wanted occurrence and preserves both
actual routing and shared encoding/geometry readback, with no tile/time oracle. -/
theorem exec_evaluateTiles {w L m t N A : ℕ} (hw : 0 < w) (hm : m ≤ L) (ht : t ≤ m)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (old : ℕ → ℕ) (x : Data 160)
    (hp : QueriedProduct.Parameters L m N qs.length x) (hb : Parameters L m t N qs.length x)
    (hi : x.regs QueriedProduct.Reg.index = 0)
    (hg : QueriedProduct.SavedGroups L m N qs.length old x.mem)
    (he : QueriedProduct.EncodedBands hm X Y x.mem) (hgeom : Geometry L m t N qs.length x.mem)
    (hvalues : ∀ i : Fin qs.length,
      old (Wanted.codeAddress L m N qs.length +
          CountingSort.position (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) qs.length i) =
        (PrunedQuery.queryIndex
          (outStrOfPos (MaskTable.layout hm) (qs.get i).1 (qs.get i).2)).val)
    (hoffsets : ∀ s ≤ numBands L m N ^ 2,
      old (Wanted.offsetAddress L m N qs.length + s) =
        Nat.count (fun k => (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) k < s) qs.length)
    (hX : ∀ i k, |X i k| ≤ (A : ℤ)) (hY : ∀ k i, |Y k i| ≤ (A : ℤ))
    (hmag : magnitudeBound L A < 2 ^ (w - 1))
    (hfit : Fits (w + 2) (wordBudget L m t N qs.length)) :
    ∃ y, ExecWithin (w + 2) evaluateTiles x y
        ((∑ j ∈ Finset.range (numBands L m N ^ 2), tileCharge L m t qs j) + 2) ∧
      QueriedProduct.Parameters L m N qs.length y ∧ Parameters L m t N qs.length y ∧
      QueriedProduct.SavedGroups L m N qs.length old y.mem ∧
      QueriedProduct.EncodedBands hm X Y y.mem ∧ Geometry L m t N qs.length y.mem ∧
      (∀ i : Fin qs.length,
        y.mem (QueriedProduct.groupedBase L m N qs.length +
          CountingSort.position (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) qs.length i) =
            Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ∧
      (∀ p, ¬(QueriedProduct.groupedBase L m N qs.length ≤ p ∧
        p < QueriedProduct.outputBase L m N qs.length) →
        ¬(directoryBase L m N qs.length ≤ p ∧ p < memoryEnd L m t N qs.length) →
          y.mem p = x.mem p) := by
  obtain ⟨y, hr, yp, yg, ye, ⟨yb, ygeom⟩, yans, yfr⟩ := QueriedProduct.exec_evaluateTiles_of_step
    hm X Y qs old x tileStep (tileCharge L m t qs)
    (fun z => Parameters L m t N qs.length z ∧ Geometry L m t N qs.length z.mem)
    (directoryBase L m N qs.length) (memoryEnd L m t N qs.length)
    (allocation_order L m t N qs.length).2.1 hp hi hg he ⟨hb, hgeom⟩ hoffsets
    fun z zp hj zg ze ⟨zb, zgeom⟩ => by
      obtain ⟨y, hr, yp, yb, yi, yg, ye, ygeom, yvalues, yf⟩ :=
        exec_tileStep hw hm ht X Y qs old z zp zb rfl hj zg ze zgeom hvalues hoffsets hX hY hmag
          hfit
      rw [zg.span_length (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) hoffsets hj] at hr
      exact ⟨y, _, hr, by dsimp only [tileCharge]; omega, yp, yi, yg, ye, ⟨yb, ygeom⟩, yvalues, yf⟩
  exact ⟨y, hr, yp, yb, yg, ye, ygeom, yans, yfr⟩

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxProduct
