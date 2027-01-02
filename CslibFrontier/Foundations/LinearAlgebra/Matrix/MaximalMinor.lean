/-
Copyright (c) 2026 Sam McGuire, Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Nonzero maximal minors

A matrix over a field has full row rank exactly when some square submatrix on all the rows has a
nonzero determinant. Over a domain, independent rows still give such a submatrix.

## Main results

* `Cslib.ForMathlib.Matrix.rank_eq_card_iff_exists_det_ne_zero`: the criterion over a field.
* `Cslib.ForMathlib.Matrix.exists_det_ne_zero_of_linearIndependent`: the minor over a domain.
-/

public section

open Matrix

namespace Cslib.ForMathlib.Matrix

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Finite ι]

/-- Full row rank over a field is a nonzero minor on all the rows. -/
theorem rank_eq_card_iff_exists_det_ne_zero {F : Type*} [Field F] (G : Matrix κ ι F) :
    G.rank = Fintype.card κ ↔ ∃ f : κ → ι, (G.submatrix id f).det ≠ 0 := by
  let := Fintype.ofFinite ι
  constructor
  · intro hG
    obtain ⟨r, c, hr, _, hdet⟩ := G.exists_submatrix_det_ne_zero
    let e := Equiv.ofBijective r ⟨hr, hr.surjective_of_finite
      (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hG]))⟩
    refine ⟨c ∘ e.symm, ?_⟩
    rw [← det_submatrix_equiv_self e.symm, submatrix_submatrix] at hdet
    rwa [show r ∘ e.symm = id from e.self_comp_symm] at hdet
  · rintro ⟨f, hf⟩
    exact le_antisymm G.rank_le_card_height
      ((rank_of_det_ne_zero hf).symm.trans_le (G.rank_submatrix_le_of_finite_width id f))

/-- Independent rows over a domain have a nonzero minor on all the rows. -/
theorem exists_det_ne_zero_of_linearIndependent {R : Type*} [CommRing R] [IsDomain R]
    {G : Matrix κ ι R} (hG : LinearIndependent R G.row) :
    ∃ f : κ → ι, (G.submatrix id f).det ≠ 0 := by
  let K := FractionRing R
  have h : LinearIndependent K (G.map (algebraMap R K)).row :=
    (linearIndependent_algebraMap_comp_iff (S := K) (v := G.row)).mpr hG
  have hr : (G.map (algebraMap R K)).rank = Fintype.card κ := by
    have := linearIndependent_iff_card_eq_finrank_span.mp h
    rw [Set.finrank, finrank_span_range_row] at this
    exact this.symm
  obtain ⟨f, hf⟩ := (rank_eq_card_iff_exists_det_ne_zero _).mp hr
  refine ⟨f, fun h0 => hf ?_⟩
  change ((algebraMap R K).mapMatrix (G.submatrix id f)).det = 0
  rw [← RingHom.map_det, h0, map_zero]

end Cslib.ForMathlib.Matrix
