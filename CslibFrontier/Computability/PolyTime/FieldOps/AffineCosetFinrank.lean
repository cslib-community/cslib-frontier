/-
Copyright (c) 2027 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.FieldOps.AffineCoset
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel

/-!
# Direction-subspace `finrank` monotonicity for `AffineCoset`

Kept separate from `CslibFrontier.Computability.PolyTime.FieldOps.AffineCoset` so importers of
`AffineCoset` do not pay for a `public import` of `Mathlib.LinearAlgebra.Dimension.Finrank`.

## Main results

* `Cslib.FieldOps.affineCoset_finrank_le_of_subset`: inclusion of nonempty `AffineCoset`s over any
  field `F` implies direction-subspace `finrank` monotonicity, and equal `finrank` forces equality
  of the two cosets.
-/

public section

namespace Cslib.FieldOps

/-- An inclusion of `AffineCoset`s over a field `F` implies direction-subspace `finrank`
monotonicity, and equality of `finrank` forces equality of the two affine cosets. -/
theorem affineCoset_finrank_le_of_subset {α : Type} {F : Type*} [Field F]
    {ops : FieldOps α} {toField : α → F} {cols : ℕ} {cos' cos : AffineCoset α}
    (hsub : cos'.toSet ops toField cols ⊆ cos.toSet ops toField cols) :
    let dec := decodeVec ops toField cols
    let sp' := Submodule.span F (Set.range fun i : Fin cols => dec (cos'.basis.getD i.val []))
    let sp := Submodule.span F (Set.range fun i : Fin cols => dec (cos.basis.getD i.val []))
    Module.finrank F sp' ≤ Module.finrank F sp ∧
      (Module.finrank F sp' = Module.finrank F sp →
        cos'.toSet ops toField cols = cos.toSet ops toField cols) := by
  intro dec sp' sp
  have ho' : dec cos'.origin ∈ cos'.toSet ops toField cols :=
    ⟨0, by simp only [dec, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]⟩
  obtain ⟨a₀, ha₀⟩ := hsub ho'
  have hle : sp' ≤ sp := Submodule.span_le.mpr <| by
    rintro _ ⟨i, rfl⟩
    have hi' : dec cos'.origin + dec (cos'.basis.getD i.val []) ∈
        cos'.toSet ops toField cols :=
      ⟨Pi.single i 1, by
        simp only [dec]
        rw [Fintype.sum_eq_single i (fun j hj => by simp only [Pi.single_eq_of_ne hj, zero_smul]),
          Pi.single_eq_same, one_smul]⟩
    obtain ⟨aᵢ, haᵢ⟩ := hsub hi'
    have hdiff : dec (cos'.basis.getD i.val []) =
        (∑ j : Fin cols, aᵢ j • dec (cos.basis.getD j.val [])) -
          ∑ j : Fin cols, a₀ j • dec (cos.basis.getD j.val []) := by
      have := congrArg (· - dec cos'.origin) haᵢ
      rw [add_sub_cancel_left] at this
      rw [this, ha₀]
      abel
    dsimp only
    rw [hdiff]
    exact Submodule.sub_mem _
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  refine ⟨Submodule.finrank_mono hle, fun heq => Set.Subset.antisymm hsub ?_⟩
  have hsp : sp' = sp := Submodule.eq_of_le_of_finrank_eq hle heq
  rintro _ ⟨a, rfl⟩
  have hmem : (∑ j : Fin cols, a j • dec (cos.basis.getD j.val [])) -
      ∑ j : Fin cols, a₀ j • dec (cos.basis.getD j.val []) ∈ sp' :=
    hsp.symm ▸ Submodule.sub_mem _
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hmem
  refine ⟨c, ?_⟩
  dsimp only [dec] at ha₀ hc
  rw [ha₀, hc]
  abel

private example {α : Type} {F : Type*} [Field F] (ops : FieldOps α) (toField : α → F)
    (cos : AffineCoset α) :
    let dec := decodeVec ops toField 0
    let sp := Submodule.span F (Set.range fun i : Fin 0 => dec (cos.basis.getD i.val []))
    Module.finrank F sp ≤ Module.finrank F sp ∧
      (Module.finrank F sp = Module.finrank F sp →
        cos.toSet ops toField 0 = cos.toSet ops toField 0) :=
  affineCoset_finrank_le_of_subset Set.Subset.rfl

end Cslib.FieldOps
