/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

import CslibFrontier.Foundations.Data.BitString.DeltaMatroid.Operations
import CslibFrontier.Logics.Propositional.CSP.Table.DeltaMatroid

/-! # Delta-matroid edge cases, composition incompatibility, and guarded table contraction -/

namespace CslibFrontierTests.DeltaMatroid

open Cslib Cslib.BitString Cslib.Logic.PL.CSP Finset

example : ¬ IsEvenDeltaMatroid (Set.univ : Set (Fin 1 → Bool)) := by
  intro h
  have hp := h.parity_eq (x := fun _ => false) (y := fun _ => true)
    (Set.mem_univ _) (Set.mem_univ _)
  revert hp
  decide

example : ¬ IsDeltaMatroid ({![false, false, false], ![true, true, true]} :
    Set (Fin 3 → Bool)) := by
  intro h
  have he := h.exchange (x := ![false, false, false]) (y := ![true, true, true])
    (by simp) (by simp) (i := 0) (by decide)
  revert he
  decide

-- Exactly one true coordinate is an even delta-matroid on `Fin 3`, but empty (not one) on `Fin 0`.
example : IsEvenDeltaMatroid {x : Fin 3 → Bool | ∃! i, x i = true} := by
  constructor
  · constructor <;> simp only [Set.Nonempty, Set.mem_ofPred_eq, ExistsUnique] <;> decide
  · simp only [Set.mem_ofPred_eq, ExistsUnique]
    decide

example : ¬ IsEvenDeltaMatroid {x : Fin 0 → Bool | ∃! i, x i = true} := by
  intro h
  obtain ⟨x, i, _⟩ := h.isDeltaMatroid.nonempty
  exact Fin.elim0 i

example : parityOn univ (flipOn {0} (![false, false, false] : Fin 3 → Bool)) = true ∧
    parityOn univ (flipOn {0, 1} (![false, false, false] : Fin 3 → Bool)) = false := by
  decide

-- Nonempty inputs can be incompatible under `comp`, yielding `∅`.
example : comp ({fun _ : Unit ⊕ Unit => false} : Set ((Unit ⊕ Unit) → Bool))
    ({fun _ : Unit ⊕ Unit => true} : Set ((Unit ⊕ Unit) → Bool)) = ∅ := by
  ext x
  constructor
  · rintro ⟨z, hz, hw⟩
    have hzero := congrFun (Set.mem_singleton_iff.mp hz) (.inr ())
    have hone := congrFun (Set.mem_singleton_iff.mp hw) (.inl ())
    simp_all
  · simp

-- Star boundary membership and non-membership.
example : (fun _ : Empty ⊕ Unit => false) ∈ star Empty :=
  mem_star_iff.mpr (Or.inl ⟨fun i => i.elim, rfl⟩)

example : (Sum.elim (fun _ : Unit => true) (fun _ : Unit => true)) ∈ star Unit :=
  mem_star_iff.mpr (Or.inr ⟨(), fun j => by cases j; rfl, rfl⟩)

example : (Sum.elim (fun _ : Unit => false) (fun _ : Unit => true)) ∉ star Unit := by
  rw [mem_star_iff]
  simp

-- Concrete guarded `Table.contract` outputs and invalid-argument rejections.
example : Table.contract (Table.exactlyOne [0, 1, 2]) [true, false, false] [0, 2] =
    ⟨2, [[false, false], [true, true]]⟩ := rfl

example : Table.contract (Table.exactlyOne [0, 1, 2, 3]) [true, false, false, false] [2, 0] =
    ⟨3, [[false, false, false], [true, false, true], [false, true, true]]⟩ := rfl

example : (Table.contract (Table.exactlyOne [0]) [true] []).sem [true, false] = true := by
  decide

example : (Table.exactlyOne [0, 1]).canContract [true, false] [0, 0] = false := by decide
example : Table.contract (Table.exactlyOne [0, 1]) [true, false] [2] = ⟨0, []⟩ := rfl
example : Table.contract (Table.exactlyOne [0, 1]) [false, false] [0] = ⟨0, []⟩ := rfl
example : (Table.exactlyOne ([] : List Nat)).canContract [] [] = false := by decide

end CslibFrontierTests.DeltaMatroid
