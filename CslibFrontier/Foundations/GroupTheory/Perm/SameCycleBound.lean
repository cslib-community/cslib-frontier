/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib GroupTheory/Perm/Cycle/Basic)

public import CslibFrontier.Init
public import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# Bounded iteration characterization of `Equiv.Perm.SameCycle`

On a finite type `α`, two elements lie in the same cycle of a permutation `f : Equiv.Perm α` iff
one is reached from the other in strictly fewer than `Fintype.card α` iterates. This proof is
relocated from
`CslibFrontier/Computability/Complexity/Problems/Graph/RotationSystem/Certificate.lean`
so rotation-system clients can reuse it through an ordinary private import without expanding that
hub module's public surface.
-/

public section

namespace Equiv.Perm

/-- Two elements of a finite type lie in the same cycle of a permutation iff one is reached
from the other in strictly fewer than `Fintype.card α` iterates. -/
theorem sameCycle_iff_bounded {α : Type*} [Fintype α]
    (f : Equiv.Perm α) (d e : α) :
    f.SameCycle d e ↔ ∃ k < Fintype.card α, f^[k] d = e := by
  classical
  refine ⟨fun h => ?_, fun ⟨k, _, he⟩ =>
    ⟨(k : ℤ), by simpa only [zpow_natCast, Equiv.Perm.iterate_eq_pow] using he⟩⟩
  by_cases hd : d ∈ f.support
  · obtain ⟨k, hk, he⟩ := h.exists_pow_eq_of_mem_support hd
    exact ⟨k, hk.trans_le (Finset.card_le_univ _), by
      simpa only [Equiv.Perm.iterate_eq_pow] using he⟩
  · exact ⟨0, Fintype.card_pos_iff.mpr ⟨d⟩, h.eq_of_left (Equiv.Perm.notMem_support.mp hd)⟩

end Equiv.Perm
