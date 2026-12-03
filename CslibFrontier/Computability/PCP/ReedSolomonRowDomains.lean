/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.FieldTheory.Finite.LinearizedPolynomial
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Interval.Finset.Fin

/-!
# Row and column domains for additive Reed–Solomon recursion

Split the evaluation space into the span of a family `b` and a disjoint subspace `V`.
Use the subspace polynomial of `b` for the vertical coordinate. Every row contains a
common subspace `W` extending the span of `b`, with one extra direction chosen from
the row label or a fixed fallback. This is a parameterized domain step of
[BenSassonSudan2008], §6.2, equation (6.3) and Proposition 6.6. The basis-split
instantiation below uses the prefix, suffix and fallback of equation (6.2). The
recursive verifier is tracked in #8457.
-/

public section

namespace Cslib.PCP

open Module Polynomial

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

/-- Enlarge the common row subspace by one direction, using a fixed direction when the label
is already in the common subspace. -/
@[expose] noncomputable def reedSolomonRowSpace (W : Submodule (ZMod 2) F) (fallback label : F) :
    Submodule (ZMod 2) F :=
  open Classical in W ⊔ Submodule.span (ZMod 2) {if label ∈ W then fallback else label}

/-- The enlarged row gains one dimension whenever the fallback lies outside the common
row subspace. -/
theorem finrank_reedSolomonRowSpace [FiniteDimensional (ZMod 2) F]
    (W : Submodule (ZMod 2) F) (fallback label : F) (hfallback : fallback ∉ W) :
    finrank (ZMod 2) (reedSolomonRowSpace W fallback label) = finrank (ZMod 2) W + 1 := by
  classical
  unfold reedSolomonRowSpace
  apply Submodule.finrank_sup_span_singleton
  split_ifs with hm
  · exact hfallback
  · exact hm

/-- The enlarged rows contain the graph of the subspace polynomial on the original evaluation
space. The images of distinct labels in `V` are distinct row addresses. Each such row is its
enlarged subspace, and each column at a point of `W` contains exactly the image subspace
of `V`. -/
theorem reedSolomon_row_column_domains {m : ℕ}
    (b : Fin m → F) (V W : Submodule (ZMod 2) F) (fallback : F)
    (hW : Submodule.span (ZMod 2) (Set.range b) ≤ W)
    (hdisjoint : Disjoint (Submodule.span (ZMod 2) (Set.range b)) V) :
    let U := Submodule.span (ZMod 2) (Set.range b)
    let q := subspacePoly b
    let domain : Set (F × F) :=
      {p | ∃ label ∈ V, p.1 ∈ reedSolomonRowSpace W fallback label ∧ p.2 = q.eval label}
    Set.InjOn q.eval V ∧
      (∀ z ∈ U ⊔ V, (z, q.eval z) ∈ domain) ∧
      (∀ label ∈ V, {x | (x, q.eval label) ∈ domain} =
        (reedSolomonRowSpace W fallback label : Set F)) ∧
      (∀ x ∈ W, {y | (x, y) ∈ domain} =
        (V.map (isLinearized_subspacePoly b).toLinearMap : Set F)) := by
  classical
  dsimp only
  let φ := (isLinearized_subspacePoly b).toLinearMap
  have hker : LinearMap.ker φ = Submodule.span (ZMod 2) (Set.range b) := by
    ext z
    exact eval_subspacePoly_eq_zero_iff b z
  have hinj : Set.InjOn φ V :=
    LinearMap.disjoint_ker_iff_injOn.mp (hker ▸ hdisjoint.symm)
  have hkeep (label : F) : W ≤ reedSolomonRowSpace W fallback label := le_sup_left
  have hlabel (label : F) : label ∈ reedSolomonRowSpace W fallback label := by
    by_cases hm : label ∈ W
    · exact hkeep _ hm
    · unfold reedSolomonRowSpace
      rw [ite_eq_right hm]
      exact Submodule.mem_sup_right (Submodule.subset_span rfl)
  refine ⟨hinj, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨u, hu, label, hlabelV, rfl⟩ := Submodule.mem_sup.mp hz
    have hu0 : φ u = 0 := LinearMap.mem_ker.mp (hker ▸ hu)
    refine ⟨label, hlabelV, add_mem (hkeep _ (hW hu)) (hlabel _), ?_⟩
    change φ (u + label) = φ label
    rw [map_add, hu0, zero_add]
  · intro label hl
    ext x
    constructor
    · rintro ⟨other, ho, hx, he⟩
      have heq : label = other := hinj hl ho he
      subst other
      exact hx
    · intro hx
      exact ⟨label, hl, hx, rfl⟩
  · intro x hx
    ext y
    constructor
    · rintro ⟨label, hl, -, rfl⟩
      exact ⟨label, hl, rfl⟩
    · rintro ⟨label, hl, rfl⟩
      exact ⟨label, hl, hkeep _ hx, rfl⟩

private theorem finrank_span_basis_indices {k : ℕ} {v : Fin k → F}
    (hv : LinearIndependent (ZMod 2) v) (s : Finset (Fin k)) :
    finrank (ZMod 2) (Submodule.span (ZMod 2) (v '' (s : Set (Fin k)))) = s.card := by
  rw [Set.image_eq_range]
  change finrank (ZMod 2) (Submodule.span (ZMod 2)
    (Set.range (v ∘ (Subtype.val : s → Fin k)))) = _
  rw [finrank_span_eq_card (hv.comp _ Subtype.val_injective), Fintype.card_coe]

/-- Instantiate the additive Reed–Solomon domains from an ordered basis of the input
evaluation space. Each row has dimension `k / 2 + 3` and the common columns have dimension
`k - k / 2`. This is the basis-split step of [BenSassonSudan2008], §6.2, equations
(6.2)–(6.3) and Proposition 6.6. -/
theorem reedSolomon_row_column_domains_of_basis [FiniteDimensional (ZMod 2) F] {k : ℕ}
    (v : Fin k → F) (hv : LinearIndependent (ZMod 2) v) (hk : 7 ≤ k) :
    let cut : Fin k := ⟨k / 2, by omega⟩
    let extra : Fin k := ⟨k / 2 + 2, by omega⟩
    let b : Fin (k / 2) → F := fun j => v (Fin.castLE (by omega) j)
    let V := Submodule.span (ZMod 2) (v '' (Finset.Ici cut : Set (Fin k)))
    let W := Submodule.span (ZMod 2) (v '' (Finset.Iio extra : Set (Fin k)))
    let q := subspacePoly b
    let rows := reedSolomonRowSpace W (v extra)
    let columns := V.map (isLinearized_subspacePoly b).toLinearMap
    let domain : Set (F × F) :=
      {p | ∃ label ∈ V, p.1 ∈ rows label ∧ p.2 = q.eval label}
    Set.InjOn q.eval V ∧
      (∀ z ∈ Submodule.span (ZMod 2) (Set.range v), (z, q.eval z) ∈ domain) ∧
      (∀ label ∈ V, {x | (x, q.eval label) ∈ domain} = (rows label : Set F)) ∧
      (∀ x ∈ W, {y | (x, y) ∈ domain} = (columns : Set F)) ∧
      (∀ label, finrank (ZMod 2) (rows label) = k / 2 + 3) ∧
      finrank (ZMod 2) columns = k - k / 2 := by
  dsimp only
  let cut : Fin k := ⟨k / 2, by omega⟩
  let extra : Fin k := ⟨k / 2 + 2, by omega⟩
  let b : Fin (k / 2) → F := fun j => v (Fin.castLE (by omega) j)
  let V := Submodule.span (ZMod 2) (v '' (Finset.Ici cut : Set (Fin k)))
  let W := Submodule.span (ZMod 2) (v '' (Finset.Iio extra : Set (Fin k)))
  have hb : Set.range b = v '' (Finset.Iio cut : Set (Fin k)) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨Fin.castLE (by omega) j, Finset.mem_Iio.mpr j.isLt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      have hj' : j < cut := Finset.mem_Iio.mp hj
      exact ⟨⟨j.val, hj'⟩, rfl⟩
  have hW : Submodule.span (ZMod 2) (Set.range b) ≤ W := by
    rw [hb]
    exact Submodule.span_mono (Set.image_mono fun j hj =>
      Finset.mem_Iio.mpr (lt_trans (Finset.mem_Iio.mp hj) (by change k / 2 < k / 2 + 2; omega)))
  have hdisjoint : Disjoint (Submodule.span (ZMod 2) (Set.range b)) V := by
    rw [hb]
    exact hv.disjoint_span_image (Set.disjoint_left.mpr fun _ ha htail =>
      (not_lt_of_ge (Finset.mem_Ici.mp htail)) (Finset.mem_Iio.mp ha))
  have hfallback : v extra ∉ W :=
    hv.notMem_span_image (fun h => (lt_irrefl extra) (Finset.mem_Iio.mp h))
  have hspan : Submodule.span (ZMod 2) (Set.range b) ⊔ V =
      Submodule.span (ZMod 2) (Set.range v) := by
    change _ ⊔ Submodule.span _ (v '' (Finset.Ici cut : Set (Fin k))) = _
    have hunion : (Finset.Iio cut : Set (Fin k)) ∪ (Finset.Ici cut : Set (Fin k)) =
        Set.univ := by
      ext j
      simp only [Set.mem_union, Finset.mem_coe, Finset.mem_Iio, Finset.mem_Ici, Set.mem_univ,
        iff_true]
      exact lt_or_ge j cut
    rw [hb, ← Submodule.span_union, ← Set.image_union, hunion, Set.image_univ]
  obtain ⟨hinj, hgraph, hrows, hcols⟩ :=
    reedSolomon_row_column_domains b V W (v extra) hW hdisjoint
  refine ⟨hinj, hspan ▸ hgraph, hrows, hcols, fun label => ?_, ?_⟩
  · rw [finrank_reedSolomonRowSpace W (v extra) label hfallback]
    rw [finrank_span_basis_indices hv, Fin.card_Iio]
  · let φ := (isLinearized_subspacePoly b).toLinearMap
    have hrestr : Function.Injective (φ.domRestrict V) := fun x y h =>
      Subtype.ext (hinj x.property y.property h)
    change finrank (ZMod 2) (V.map φ) = _
    rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hrestr]
    change finrank (ZMod 2) V = _
    rw [finrank_span_basis_indices hv, Fin.card_Ici]

end Cslib.PCP
