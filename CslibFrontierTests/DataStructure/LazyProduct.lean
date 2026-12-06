import CslibFrontier.DataStructure.RangeAggregate.LazyProduct
import Mathlib.GroupTheory.Perm.Fin

open Cslib.DataStructure.RangeAggregate

-- The commutation hypothesis is necessary, even for segments of length two.
example : ¬ Compatible (fun x : Equiv.Perm (Fin 3) => Equiv.swap 0 1 * x) := by
  intro h
  have hc := (leftMul_compatible_iff (Equiv.swap (0 : Fin 3) 1)).mp h (Equiv.swap 1 2)
  have hne : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠
      Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
  exact hne hc.eq

-- Constant updates remain compatible in a noncommutative group.
example (c : Equiv.Perm (Fin 3)) : Compatible (fun _ : Equiv.Perm (Fin 3) => c) := by
  rw [compatible_iff_pairs]
  intro x y
  rfl

-- The pair criterion works for a monoid with noninvertible elements.
example : Compatible (fun x : ℕ => 3 * x) := by
  rw [compatible_iff_pairs]
  intro x y
  simp only [mul_one]
  ac_rfl

-- Left cancellation is sufficient; a group structure is not needed.
example {M : Type*} [LeftCancelMonoid M] (c : M) (hc : ∀ x, Commute c x) :
    Compatible (fun x : M => c * x) :=
  (leftMul_compatible_iff c).mpr hc
