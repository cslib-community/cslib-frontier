/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Models
import CslibFrontier.Foundations.Data.BitString.Agree
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Signed weight of model counts for narrow clauses

Only the free coordinates used by some forbidden pattern affect membership in a slice.
Projecting to these coordinates divides its size by a power of two. Rounding to a
multiple of four takes at most one signed power of two for each pair of remaining bits.

## Main results

* `signedWeight_slice_le_of_narrow` bounds the signed weight of the model count when each
  clause fixes at most as many free coordinates as there are clauses.
-/

namespace Cslib.BitString.SubcubePartition

open Finset PartialAssignment

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : PartialAssignment ι}
  {P : Finset (PartialAssignment ι)}

/-- Every assignment in the projection has one completion per word on the unused bits. -/
private theorem card_slice_eq_mul_pow {U : Finset ι} (hU : ∀ c ∈ P, d.free \ c.free ⊆ U) :
    (slice d P).card =
      ((slice d P).image (U.restrict (π := fun _ => Bool))).card * 2 ^ (d.free \ U).card := by
  let f := U.restrict (π := fun _ => Bool)
  have hf (z : U → Bool) (hz : z ∈ (slice d P).image f) :
      ((slice d P).filter fun y => f y = z).card = 2 ^ (d.free \ U).card := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨hp, hd⟩ := mem_slice.mp hx
    rw [← card_filter_forall_notMem_eq (d.free \ U) x]
    apply congrArg card
    ext y
    simp only [mem_filter, mem_slice, mem_univ, true_and]
    constructor
    · rintro ⟨⟨-, hd'⟩, he⟩ i hi
      by_cases hu : i ∈ U
      · exact congrFun he ⟨i, hu⟩
      have h : i ∉ d.free := fun h => hi (mem_sdiff.mpr ⟨h, hu⟩)
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (mt mem_free.mpr h)
      exact (hd' i b hb).trans (hd i b hb).symm
    · intro he
      refine ⟨⟨mem_models.mpr ?_, ?_⟩, ?_⟩
      · intro c hc hy
        apply mem_models.mp hp c hc
        intro i b hi
        have h : i ∉ d.free \ U := by
          intro h
          obtain ⟨hd, hu⟩ := mem_sdiff.mp h
          exact hu (hU c hc (mem_sdiff.mpr ⟨hd, by simp [hi]⟩))
        exact (he i h).symm.trans (hy i b hi)
      · exact fun i b hi => (he i (by simp [hi])).trans (hd i b hi)
      · exact funext fun i => he i (by simp [i.property])
  rw [card_eq_sum_card_image f, sum_congr rfl hf, sum_const, Nat.nsmul_eq_mul]

/-- If each of the `r` forbidden cells fixes at most `r` free coordinates of `d`,
the number of models in the slice is a sum of at most `r² / 2 + 1` signed powers of two. -/
public theorem signedWeight_slice_le_of_narrow (h : ∀ c ∈ P, sliceWidth d c ≤ P.card) :
    Nat.signedWeight (slice d P).card ≤ P.card ^ 2 / 2 + 1 := by
  let U := P.biUnion fun c => d.free \ c.free
  have hu : U.card ≤ P.card ^ 2 := by
    rw [sq]
    exact card_biUnion_le_card_mul P (fun c => d.free \ c.free) _ h
  have hU : ∀ c ∈ P, d.free \ c.free ⊆ U :=
    fun _ hc => subset_biUnion_of_mem (fun a => d.free \ a.free) hc
  rw [card_slice_eq_mul_pow hU]
  apply Nat.signedWeight_shift_le
  refine (card_le_univ _).trans ?_
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  exact Nat.pow_le_pow_right (by decide) hu

end Cslib.BitString.SubcubePartition
