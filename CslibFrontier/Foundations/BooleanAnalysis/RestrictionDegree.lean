/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import Mathlib.Data.Finset.Piecewise
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import CslibFrontier.Foundations.BooleanAnalysis.Influence
import CslibFrontier.Foundations.BooleanAnalysis.MaximalSupport
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization

/-!
# Degree left after extracting a Fourier coefficient

Split the input into free and fixed coordinates. A Fourier coefficient on the free coordinates
is itself a function of the fixed ones. The order of the coefficient and the degree of that
function sum to at most the original degree whenever the coefficient occurs. The maximal
support lemma then gives a block of fixed coordinates on which the coefficient can be made
nonzero regardless of the other fixed bits.

## Main results

* `Cslib.BitString.piecewise_mem_lowDegree` restricts an arbitrary ring-valued polynomial.
* `Cslib.BitString.exists_mem_fourierCoeff_ne_zero_iff` characterizes relevant coordinates.
* `Cslib.BitString.fourierCoeff_eq_zero_of_update_eq` vanishes on supports with an ignored bit.
* `Cslib.BitString.fourierCoeff_piecewise_mem_lowDegree` bounds the degree in the fixed bits.
* `Cslib.BitString.exists_face_fourierCoeff_ne_zero` gives the corresponding block.
-/

public section

namespace Cslib.BitString

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- Fixing any set of coordinates preserves the degree bound. -/
theorem piecewise_mem_lowDegree {R : Type*} [CommRing R] {f : (ι → Bool) → R} {d : ℕ}
    (hf : f ∈ lowDegree R ι d) (P : Finset ι) (z : ι → Bool) :
    (fun y => f (P.piecewise z y)) ∈ lowDegree R ι d := by
  refine comp_mem_lowDegree (φ := fun y => P.piecewise z y) (fun i => ?_) hf
  by_cases hi : i ∈ P
  · simpa [hi] using const_mem_lowDegree (R := R) (ι := ι) 1 (bitVal R (z i))
  · simpa [hi] using bitVal_mem_lowDegree (R := R) i

variable [Fintype ι]

/-- Flipping a bit changes the function somewhere exactly when it occurs in a nonzero
Fourier support. -/
theorem exists_mem_fourierCoeff_ne_zero_iff (f : (ι → Bool) → ℝ) (i : ι) :
    (∃ S : Finset ι, i ∈ S ∧ fourierCoeff f S ≠ 0) ↔
      ∃ x, f (Function.update x i (!x i)) ≠ f x := by
  constructor
  · rintro ⟨S, hi, hS⟩
    by_contra! h
    have he : derivative i f = 0 := by
      funext x
      rw [derivative, (apply_update_false_eq_apply_update_true_iff f i x).2 (h x)]
      simp
    have hc := fourierCoeff_derivative i f (S.erase i)
    simp only [he, ite_eq_right (notMem_erase _ _), insert_erase hi] at hc
    exact hS (hc.symm.trans (by simp [fourierCoeff]))
  · rintro ⟨x, hx⟩
    have hd : derivative i f x ≠ 0 := by
      rw [ne_eq, ← apply_update_false_eq_apply_update_true_iff] at hx
      exact div_ne_zero (sub_ne_zero.2 hx) (by norm_num)
    rw [derivative_eq_sum] at hd
    obtain ⟨S, hi, hs⟩ := exists_ne_zero_of_sum_ne_zero hd
    exact ⟨S, (mem_filter.1 hi).2, left_ne_zero_of_mul hs⟩

/-- If `f` ignores coordinate `i`, then its Fourier coefficient on any set containing `i` is `0`. -/
theorem fourierCoeff_eq_zero_of_update_eq {f : (ι → Bool) → ℝ} {i : ι}
    (hf : ∀ x c, f (Function.update x i c) = f x) {S : Finset ι} (hi : i ∈ S) :
    fourierCoeff f S = 0 := by
  by_contra h
  obtain ⟨x, hx⟩ := (exists_mem_fourierCoeff_ne_zero_iff f i).mp ⟨S, hi, h⟩
  exact hx (hf x _)

/-- As a function of the fixed bits, a coefficient on `S` has degree at most `d - #S`. -/
theorem fourierCoeff_piecewise_mem_lowDegree {f : (ι → Bool) → ℝ} {d : ℕ}
    (hf : f ∈ lowDegree ℝ ι d) (L S : Finset ι) :
    (fun z => fourierCoeff (fun y => f (L.piecewise y z)) S) ∈ lowDegree ℝ ι (d - #S) := by
  have he : (fun z => fourierCoeff (fun y => f (L.piecewise y z)) S) =
      ∑ U with U ∩ L = S, fourierCoeff f U • chi ℝ (U \ L) := by
    funext z
    rw [fourierCoeff_piecewise, Finset.sum_apply z _ (fun U => fourierCoeff f U • chi ℝ (U \ L))]
    rfl
  rw [he]
  apply Submodule.sum_mem
  intro U hU
  by_cases hu : d < #U
  · rw [fourierCoeff_eq_zero_of_mem_lowDegree hf hu, zero_smul]
    exact Submodule.zero_mem _
  have hc := card_sdiff_add_card_inter U L
  rw [(mem_filter.mp hU).2] at hc
  exact Submodule.smul_mem _ _ (lowDegree_mono (by omega : #(U \ L) ≤ d - #S)
    (chi_mem_lowDegree _))

/-- A nonzero coefficient of a restriction can be kept nonzero on every parallel face
by freeing at most the remaining degree many fixed bits. -/
theorem exists_face_fourierCoeff_ne_zero {f : (ι → Bool) → ℝ} {d : ℕ}
    (hf : f ∈ lowDegree ℝ ι d) {L S : Finset ι} {z : ι → Bool}
    (h : fourierCoeff (fun y => f (L.piecewise y z)) S ≠ 0) :
    ∃ T : Finset ι, Disjoint T L ∧ #T + #S ≤ d ∧ ∀ x : ι → Bool,
      ∃ w, (∀ i, i ∉ T → w i = x i) ∧ fourierCoeff (fun y => f (L.piecewise y w)) S ≠ 0 := by
  have hs : #S ≤ d := by
    rw [fourierCoeff_piecewise] at h
    obtain ⟨U, hU, hu⟩ := exists_ne_zero_of_sum_ne_zero h
    rw [← (mem_filter.mp hU).2]
    exact (card_le_card inter_subset_left).trans
      (le_of_not_gt fun he => left_ne_zero_of_mul hu (fourierCoeff_eq_zero_of_mem_lowDegree hf he))
  let g := fun x => fourierCoeff (fun y => f (L.piecewise y x)) S
  have hz : g z ≠ 0 := h
  rw [← sum_fourierCoeff_mul_chi g z] at hz
  obtain ⟨V, -, hv⟩ := exists_ne_zero_of_sum_ne_zero hz
  let A : Finset (Finset ι) := {U | fourierCoeff g U ≠ 0}
  have hm (U) : U ∈ A ↔ fourierCoeff g U ≠ 0 := by simp [A]
  obtain ⟨T, ht, hmax⟩ := A.exists_max_image card ⟨V, (hm V).mpr (left_ne_zero_of_mul hv)⟩
  have hdis : Disjoint T L := disjoint_left.mpr fun i hiT hiL => (hm T).mp ht <|
    fourierCoeff_eq_zero_of_update_eq (fun x c => congrArg (fourierCoeff · S) <| funext fun y =>
      congrArg f <| L.piecewise_congr (fun _ _ => rfl) fun j hj =>
        Function.update_of_ne (ne_of_mem_of_not_mem hiL hj).symm c x) hiT
  have hd : #T ≤ d - #S := le_of_not_gt fun he => (hm T).mp ht
    (fourierCoeff_eq_zero_of_mem_lowDegree (fourierCoeff_piecewise_mem_lowDegree hf L S) he)
  exact ⟨T, hdis, by omega, exists_ne_zero_on_face_of_fourierCoeff_maximal T g ((hm T).mp ht)
    fun U hU => by_contra fun hn => (card_lt_card hU).not_ge (hmax U ((hm U).mpr hn))⟩

end Cslib.BitString
