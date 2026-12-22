/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionSize
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftIterationTape

/-!
# Flattening all private choices of an iteration

At each depth the two arrays of the first block precede the corresponding
arrays of the remaining blocks. The numbering works before any admission
check, so malformed inputs also have a unique structured interpretation.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

variable {K D : Type} [Fintype D] (T : BlockTables K D) (e : D ≃ Fin (Fintype.card D))

/-- Flatten the shrinking rows and refresh indices separately, in execution order. -/
def selectionTapeEquiv (r : ℕ) : (depth n : ℕ) → T.IterationTape r depth n ≃
    (Fin (guessSize T r depth n) → ℕ) × (Fin (indexSize T r depth n) → ℕ)
  | 0, _ =>
    { toFun := fun _ => (Fin.elim0, Fin.elim0)
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun _ => Prod.ext (funext fun x => x.elim0) (funext fun x => x.elim0) }
  | k + 1, n =>
    let s := T.inputLanes r k
    have size : beforeRefresh T.degrees n * 2 ^ s * (2 ^ T.port * Fintype.card D) =
        T.nextBases n * 2 ^ s * Fintype.card D := by
      unfold BlockTables.nextBases
      ac_rfl
    let head := (blockTapeEquiv T e s n).trans
      ((Equiv.refl _).prodCongr (Equiv.arrowCongr (finCongr size) (Equiv.refl ℕ)))
    let tail := selectionTapeEquiv r k (T.nextBases n)
    (head.prodCongr tail).trans ((Equiv.prodProdProdComm ..).trans
      ((Fin.appendEquiv ..).prodCongr (Fin.appendEquiv ..)))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
