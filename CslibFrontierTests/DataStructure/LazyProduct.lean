import CslibFrontier.DataStructure.RangeAggregate.LazyProduct
import Mathlib.GroupTheory.Perm.Fin

open Cslib.DataStructure.RangeAggregate

-- The commutation hypothesis is necessary, even for segments of length two.
example : ¬ Compatible (fun x : Equiv.Perm (Fin 3) => Equiv.swap 0 1 * x) := by
  intro h
  have hc := (leftMul_compatible_iff (Equiv.swap (0 : Fin 3) 1)).mp h (Equiv.swap 1 2)
  exact (by decide : ¬ Commute (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2)) hc

-- Constant updates remain compatible in a noncommutative group.
example (c : Equiv.Perm (Fin 3)) : Compatible (fun _ : Equiv.Perm (Fin 3) => c) := by
  rw [compatible_iff_pairs]
  intro x y
  rfl
