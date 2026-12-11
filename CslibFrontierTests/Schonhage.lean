/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.BoxesFromLeaves
import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.BoxTradeoffParameters
import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Full
import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Identity
import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Magnitude
import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Pruned

/-!
# Concrete algebraic, box, and thin-product regressions for Schönhage's algorithm

Tests signed cancellation, pruning deduplication and empty-root boundaries, box order and
threshold boundaries, and finite padded thin-product evaluation.
-/

set_option linter.hashCommand false

namespace CslibFrontierTests.Schonhage

open Finset Cslib.Algorithms.MatrixMultiplication.Schonhage

/-! ### Tensor identity and pruning boundaries -/

section IdentityAndPruning

private def left : LeftStr 1 → ℤ := fun u =>
  match u 0 with
  | .x i => ![1, 2, 3] i
  | .p i j => !![4, 5; 6, 7] i j

private def right : RightStr 1 → ℤ := fun v =>
  match v 0 with
  | .y j => ![8, 9, 10] j
  | .q i j => !![11, 12; 13, 14] i j

example : Full.multipliedAt 1 left right ![.P0] = (-6, 27) := by decide
example : Full.result 1 left right ![.z0] = 280 := by decide
example : Full.result 1 left right ![.z 0 0] = 95 ∧ Full.result 1 left right ![.z 0 0] ≠ 1 * 8 := by
  decide
example : coefficient (.x 0) (.y 0) .z0 = 0 ∧ coefficient (.p 0 1) (.q 0 1) .z0 = 1 ∧
    coefficient (.p 0 1) (.q 1 0) .z0 = 0 := by decide

private def outerQuery : Finset (OutStr 1) := {![.z 0 0]}
private def mixedQuery : Finset (OutStr 1) := {![.z 0 0], ![.z0]}

example : Pruned.result 1 (encodingL left) (encodingR right) outerQuery ![.z 0 0] = 95 ∧
    Pruned.result 1 (encodingL left) (encodingR right) outerQuery ![.z0] = 0 := by decide
example : (leaves mixedQuery).card = 10 ∧
    Pruned.totalSize (encodingL left) (encodingR right) mixedQuery = 12 := by decide
example : Pruned.totalSize (encodingL left) (encodingR right) ∅ = 0 ∧
    (Pruned.calls 1 (encodingL left) (encodingR right) ∅).card = 1 := by decide
example : Pruned.result 2 (fun _ => 3) (fun _ => -4) {![.z 1 2, .z0]} ![.z 1 2, .z0] = -120 ∧
    Pruned.totalSize (fun _ : Leaf 2 => 3) (fun _ => -4) {![.z 1 2, .z0]} = 12 := by decide

-- The unqualified visited-leaf equivalence fails at the empty, zero-depth root.
example : Pruned.Visits (fun _ : Leaf 0 => 1) (fun _ => 1) ∅ Fin.elim0 ∧
    Fin.elim0 ∉ leaves (∅ : Finset (OutStr 0)) := by
  exact ⟨(Pruned.visits_iff_root_or_mem_leaves _ _ ∅ Fin.elim0).mpr (.inl rfl), by simp [leaves]⟩

end IdentityAndPruning

/-! ### Finite boxes and threshold boundaries -/

section Boxes

open BoxTradeoff

example : lowest 2 ({-7, 4, 1} : Finset ℤ) = {-7, 1} ∧
    lowest 10 ({-7, 4, 1} : Finset ℤ) = {-7, 1, 4} ∧
    lowest 0 ({-7, 4, 1} : Finset ℤ) = ∅ := by decide

example : IsBox 2 0 (![.star, .term .P0] : Cube 2) ∧ ¬IsBox 2 0 (![.term .P0, .star] : Cube 2) ∧
    ¬IsBox 1 1 (![.star] : Cube 1) ∧ IsBox 1 1 (![.term (.P 0 0)] : Cube 1) ∧
    IsBox 0 0 (Fin.elim0 : Cube 0) := by decide

example : (boxes 0 0 0).card = 1 ∧ (boxes 1 1 0).card = 11 ∧ (boxes 1 1 1).card = 9 := by
  decide +kernel

private def a (u : LeftStr 1) : ℤ :=
  match u 0 with
  | .x i => ![1, 2, -1] i
  | .p i j => !![-3, 2; 0, 5] i j

private def b (v : RightStr 1) : ℤ :=
  match v 0 with
  | .y j => ![3, -2, 1] j
  | .q i j => !![2, -1; 4, 0] i j

-- Omitting the low-order term changes -8 to -4; at threshold 0 a single starred box recovers -8.
example : ∑ τ ∈ lowLeaves 1 1 ![.z0], encodeLeft τ a * encodeRight τ b = -4 ∧
    boxQuery 1 1 a b ![.z0] = -8 ∧ boxQuery 1 0 a b ![.z0] = -8 ∧
    boxValue (encodingL a) (encodingR b) 1 (![.star] : Cube 1) = -8 := by decide +kernel

private def cancelA (u : LeftStr 1) : ℤ :=
  match u 0 with | .x i => ![1, 2, -1] i | .p _ _ => 0
private def cancelB (v : RightStr 1) : ℤ :=
  match v 0 with | .y j => ![3, -2, 1] j | .q _ _ => 0

example : Cube.val cancelA cancelB (![.star] : Cube 1) = 0 ∧
    encodeLeft (![.P0] : Leaf 1) cancelA * encodeRight (![.P0] : Leaf 1) cancelB = -4 := by
  decide +kernel

#guard ninthThreshold 0 = 0
#guard ninthThreshold 1 = 1
#guard ninthThreshold 8 = 1
#guard ninthThreshold 9 = 1
#guard ninthThreshold 10 = 2
#guard ninthThreshold 18 = 2
example : (∑ d ∈ range 2, alpha 9 d) = 82 ∧ (tiles 0 0 1).card = 1 ∧ alpha 0 0 = 1 := by
  decide +kernel

end Boxes

/-! ### Finite thin-product layouts and padding -/

section ThinProduct

private def outerLayout : Layout 1 0 where
  hmL := by decide
  rowIdx := (Equiv.funUnique (Fin 1) (Fin 3)).symm
  colIdx := (Equiv.funUnique (Fin 1) (Fin 3)).symm
  innerIdx := by change Fin 1 ≃ (Fin 0 → Fin 2 × Fin 2); exact Equiv.ofUnique _ _
  table := fun _ => ∅
  table_card := fun _ => rfl
  table_injective := by
    change Function.Injective (fun _ : Fin 1 × Fin 1 => _)
    exact fun _ _ _ => Subsingleton.elim _ _

private def innerLayout : Layout 1 1 where
  hmL := by decide
  rowIdx := by change Fin 1 ≃ (Fin 0 → Fin 3); exact Equiv.ofUnique _ _
  colIdx := by change Fin 1 ≃ (Fin 0 → Fin 3); exact Equiv.ofUnique _ _
  innerIdx := (finProdFinEquiv (m := 2) (n := 2)).symm.trans
    (Equiv.funUnique (Fin 1) (Fin 2 × Fin 2)).symm
  table := fun _ => {0}
  table_card := fun _ => by decide
  table_injective := by
    change Function.Injective (fun _ : Fin 1 × Fin 1 => _)
    exact fun _ _ _ => Subsingleton.elim _ _

private def X : Matrix (Fin 4) (Fin 1) ℤ := !![-3; 2; 0; 5]
private def Y : Matrix (Fin 1) (Fin 4) ℤ := !![2, -1, 4, 0]
private def W : Finset (Fin 4 × Fin 4) := {(0, 1), (3, 2), (2, 3)}
private def A : Matrix (Fin 1) (Fin 4) ℤ := !![-3, 2, 0, 5]
private def B : Matrix (Fin 4) (Fin 1) ℤ := !![2; -1; 4; 0]

example : padN 1 0 4 = 6 ∧ numBands 1 0 4 = 2 ∧ padN 1 0 0 = 0 ∧
    padRows X 4 0 = 0 ∧ padCols Y 0 5 = 0 ∧ padRows X 3 0 = 5 ∧ padCols Y 0 2 = 4 := by
  decide +kernel

example : Pruned.result 1 (encodingL (bandArrayL outerLayout X 0))
      (encodingR (bandArrayR outerLayout Y 0)) (wantedStrings outerLayout W 0 0)
      (outStrOfPos outerLayout 0 1) = 3 ∧
    Pruned.result 1 (encodingL (bandArrayL outerLayout X 1))
      (encodingR (bandArrayR outerLayout Y 0)) (wantedStrings outerLayout W 1 0)
      (outStrOfPos outerLayout 3 2) = 20 ∧
    wantedStrings outerLayout W 1 1 = ∅ := by decide +kernel

private def mixedX (_Q : Finset (Fin 2)) : LeftMat 2 1 :=
  fun _ π => A 0 (finProdFinEquiv (π 0))
private def mixedY (_Q : Finset (Fin 2)) : RightMat 2 1 :=
  fun π _ => B (finProdFinEquiv (π 0)) 0

example : Pruned.result 2 (encodingL (arrayL 1 mixedX)) (encodingR (arrayR 1 mixedY))
      {![.z0, .z 0 0]} ![.z0, .z 0 0] = -8 ∧
    Pruned.result 1 (encodingL (bandArrayL innerLayout A 0))
      (encodingR (bandArrayR innerLayout B 0))
      (wantedStrings innerLayout ({(0, 0)} : Finset (Fin 1 × Fin 1)) 0 0)
      (outStrOfPos innerLayout 0 0) = -8 := by decide +kernel

end ThinProduct

end CslibFrontierTests.Schonhage
