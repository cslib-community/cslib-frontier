/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.Mobius
public import CslibFrontier.Probability.NonShannon
import CslibFrontier.Foundations.BooleanAnalysis.SubsetZeta

/-!
# Signed atoms for information diagrams

Each nonempty subset of indices denotes one region of the diagram. An atom
belongs to exactly the sets named by its indices. Its weight may be negative.
Summing the weights over any collection of regions defines a finitely additive
signed measure. The empty index set is outside the union and has weight zero.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, pp. 46–47, Remark 3.1.
-/

public section

namespace Cslib.Probability.PMF

open Finset Cslib.BitString

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The value of a union is the total weight of the atoms meeting its index set. -/
@[expose] def muToVec (μ : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ A ∈ univ.filter (fun A : Finset ι => (A ∩ S).Nonempty), μ A

/-- Signed weight of an information atom obtained by Möbius inversion. -/
@[expose] def iAtom (h : Finset ι → ℝ) (A : Finset ι) : ℝ :=
  subsetMobius (fun T => h univ - h (univ \ T)) A

private theorem muToVec_eq_sub (μ : Finset ι → ℝ) (S : Finset ι) :
    muToVec μ S = subsetZeta μ univ - subsetZeta μ (univ \ S) := by
  have he : univ.filter (fun A : Finset ι => ¬ (A ∩ S).Nonempty) = (univ \ S).powerset := by
    ext A
    simp only [mem_filter, mem_univ, true_and, mem_powerset, Finset.Nonempty, mem_inter,
      Finset.subset_iff, mem_sdiff]
    grind
  rw [eq_sub_iff_add_eq, muToVec, subsetZeta, subsetZeta, ← he, sum_filter_add_sum_filter_not,
    powerset_univ]

private theorem muToVec_iAtom_apply (h : Finset ι → ℝ) (S : Finset ι) :
    muToVec (iAtom h) S = h S - h ∅ := by
  rw [muToVec_eq_sub]
  unfold iAtom
  rw [subsetZeta_subsetMobius]
  simp

/-- Every normalized set function is the union function of its signed atoms. -/
theorem muToVec_iAtom (h : Finset ι → ℝ) (h0 : h ∅ = 0) : muToVec (iAtom h) = h := by
  funext S
  rw [muToVec_iAtom_apply, h0, sub_zero]

/-- Uniqueness of all the region weights when the outside region has weight zero. -/
theorem iAtom_muToVec (μ : Finset ι → ℝ) (h0 : μ ∅ = 0) : iAtom (muToVec μ) = μ := by
  have he : (fun T => muToVec μ univ - muToVec μ (univ \ T)) = subsetZeta μ := by
    funext T
    rw [muToVec_eq_sub, muToVec_eq_sub]
    simp [subsetZeta, h0]
  unfold iAtom
  rw [he, subsetMobius_subsetZeta]

/-- No mass is assigned to the area outside the diagram. -/
@[simp] theorem iAtom_empty (h : Finset ι → ℝ) : iAtom h ∅ = 0 := by
  simp [iAtom, subsetMobius]

/-- Conditional information is the intersection of the two unions with the
conditioning union removed (3.7). Setting both arguments equal yields the
conditional entropy region (3.6). A constant offset in the union values cancels. -/
theorem vecCondMutualInfo_eq_sum_iAtom (h : Finset ι → ℝ) (A B C : Finset ι) :
    vecCondMutualInfo h A B C =
      ∑ T ∈ univ.filter (fun T : Finset ι =>
        (T ∩ A).Nonempty ∧ (T ∩ B).Nonempty ∧ ¬ (T ∩ C).Nonempty), iAtom h T := by
  have hu (S T : Finset ι) : (S ∪ T).Nonempty ↔ S.Nonempty ∨ T.Nonempty := by
    simp only [Finset.Nonempty, mem_union, exists_or]
  trans vecCondMutualInfo (muToVec (iAtom h)) A B C
  · simp only [vecCondMutualInfo, muToVec_iAtom_apply]
    ring
  simp only [vecCondMutualInfo, muToVec, sum_filter, ← sum_add_distrib,
    ← sum_sub_distrib, inter_union_distrib_left, hu]
  exact sum_congr rfl fun T _ => by split_ifs <;> grind

/-- Three-way interaction information (3.5) is the signed weight of the
triple intersection. -/
theorem interactionInfo_eq_sum_iAtom {h : Finset ι → ℝ} (h0 : h ∅ = 0) (A B C : Finset ι) :
    h A + h B + h C - h (A ∪ B) - h (B ∪ C) - h (A ∪ C) + h (A ∪ B ∪ C) =
      ∑ T ∈ univ.filter (fun T : Finset ι =>
        (T ∩ A).Nonempty ∧ (T ∩ B).Nonempty ∧ (T ∩ C).Nonempty), iAtom h T := by
  have he := vecCondMutualInfo_eq_sum_iAtom h A B ∅
  simp only [union_empty, h0, vecCondMutualInfo, sub_zero, inter_empty, Finset.not_nonempty_empty,
    not_false_eq_true, and_true] at he
  have hs := vecCondMutualInfo_eq_sum_iAtom h A B C
  have hp := sum_filter_add_sum_filter_not
    (univ.filter fun T : Finset ι => (T ∩ A).Nonempty ∧ (T ∩ B).Nonempty)
    (fun T => (T ∩ C).Nonempty) (iAtom h)
  simp only [filter_filter, and_assoc] at hp
  unfold vecCondMutualInfo at hs
  linarith only [he, hs, hp]

end Cslib.Probability.PMF
