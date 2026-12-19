/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.TwoCases.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Exact
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierCone
public import Mathlib.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Curvature.SpectralConvexity
import CslibFrontier.Foundations.Geometry.BehrendFreeMeanWidth
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.CommonLabel
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.ConvexHull
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Triangle

/-!
# Planar Euclidean spectral prices, triangle half-perimeter law, and matched-label copying

This module equips the Euclidean plane `Plane := EuclideanSpace ℝ (Fin 2)` with its canonical
metric cone `planeSiteCone` and derives the three planar geometric laws needed for batched Fourier
lower bounds directly on canonical `Cslib.PartyTensor.SpectralSpace`:

1. **Homogeneous convex spectral plane from `TwoCases.FlatCase`:**
   `exists_spectralPlane_of_flatCase` produces a `SpectralSpace K Plane` whose tensor prices are
   positively `1`-homogeneous, jointly convex, sublinear (`price_add_le_of_homogeneous_convex`),
   and translation-invariant (`price_add_const_of_homogeneous_convex`).
2. **Exact triangle half-perimeter law:**
   Over any infinite field `K`, symmetrizing `S.delta` produces a
   `Cslib.Geometry.SymmetricSubmodularWidth Plane`; combining
   `SymmetricSubmodularWidth.apply_triangle` with `SpectralSpace.two_mul_delta_le_perimeter`
   forces `S.delta {a, b, c} = (dist a b + dist b c + dist c a) / 2`
   (`delta_triangle_eq_half_perimeter`).
3. **General matched-label copying law:**
   Over any infinite field `K` and any spectral space `S : SpectralSpace K X`, tensor-powering
   `PricedSpace.price_copyCommonLabel_le` proves that copying a label matched on legs `a` and `b`
   to leg `c` (`appendLabel`) increases price by at most
   `((dist (z a) (z c) + dist (z b) (z c) - dist (z a) (z b)) / 2) * Real.log q`
   (`price_appendLabel_le`), and costs `0` when `z c` is the midpoint of opposite sites
   (`price_appendLabel_midpoint_le`).

## Main definitions

* `Cslib.Circuits.Plane`: the Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
* `Cslib.Circuits.planeSiteCone`: canonical dilation/geodesic cone on `Plane`.
* `Cslib.Circuits.appendLabel`: append a computed `Fin q`-valued label to one leg of a
  `PartyTensor`.

## Main results

* `Cslib.Circuits.exists_spectralPlane_of_flatCase`: `TwoCases.FlatCase K` yields a homogeneous,
  jointly convex `SpectralSpace K Plane`.
* `Cslib.Circuits.price_add_le_of_homogeneous_convex`,
  `Cslib.Circuits.price_add_const_of_homogeneous_convex`: sublinearity and translation invariance.
* `Cslib.Circuits.delta_triangle_eq_half_perimeter`, `Cslib.Circuits.price_unit_triangle`: exact
  Euclidean triangle half-perimeter formula for `S.delta` and `unit K (Fin 3) q`.
* `Cslib.Circuits.price_appendLabel_le`, `Cslib.Circuits.price_appendLabel_midpoint_le`: general
  matched-label copying inequality and zero-cost midpoint copying.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*][OpenAI2026EuclideanSpectrum]
* [OpenAI, *The Logarithmic Exponent of Finite Fourier Transforms*][OpenAI2026FiniteFourier],
  Section 2
-/

public section

namespace Cslib.Circuits

open Finset Cslib.PartyTensor
open scoped Pointwise

/-- The Euclidean plane `ℝ²` used for planar spectral placements. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Canonical dilation and affine-segment `SiteCone` structure on `Plane`. -/
@[expose] noncomputable def planeSiteCone : SubspaceExpr.SiteCone Plane where
  tip := 0
  dil c x := c • x
  dil_one x := one_smul ℝ x
  dil_zero x := zero_smul ℝ x
  dil_mul c c' x := smul_smul c c' x
  continuous_dil x := continuous_id.smul continuous_const
  geo x y t := (1 - t) • x + t • y
  geo_self x t := by module
  geo_tip y t := by simp

private theorem isPointAt_plane (x y : Plane) (t : ℝ) :
    CAT0.IsPointAt x y t ((1 - t) • x + t • y) := by
  intro z
  have hz : z - ((1 - t) • x + t • y) = (1 - t) • (z - x) + t • (z - y) := by module
  have hxy : x - y = (z - y) - (z - x) := by abel
  have h1 := norm_add_sq_real ((1 - t) • (z - x)) (t • (z - y))
  have h2 := norm_sub_sq_real (z - y) (z - x)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, sq_abs, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at h1
  rw [real_inner_comm (z - x) (z - y)] at h2
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm, hz, hxy, h1, h2]
  exact le_of_eq (by ring)

/-- Under `TwoCases.FlatCase K`, the Euclidean plane admits a `SpectralSpace K Plane` whose
tensor prices are positively `1`-homogeneous and jointly convex. -/
theorem exists_spectralPlane_of_flatCase {K : Type} [Field K]
    (hflat : Arithmetic.Separation.TwoCases.FlatCase K) :
    ∃ S : SpectralSpace K Plane,
      S.HasHomogeneousPrice planeSiteCone ∧ S.HasConvexPrice planeSiteCone := by
  have hisPrice : IsPrice K (dist : Plane → Plane → ℝ) :=
    isPrice_of_finset fun A => hflat 2 A (fun x => x.val)
  refine SpectralSpace.exists_homogeneous_convex_of_isPrice planeSiteCone hisPrice
    (fun c hc x y => ?_) (fun x y t _ => isPointAt_plane x y t)
  simp only [planeSiteCone, dist_smul₀, Real.norm_of_nonneg hc.le]

section SublinearityAndTranslation

variable {K : Type*} [Field K] (S : SpectralSpace K Plane)

/-- Homogeneous and jointly convex tensor prices on `Plane` are sublinear in the site placement. -/
theorem price_add_le_of_homogeneous_convex
    (hhom : S.HasHomogeneousPrice planeSiteCone) (hconv : S.HasConvexPrice planeSiteCone)
    {I : Type} [Fintype I] [DecidableEq I] (x y : I → Plane) (t : PartyTensor K I)
    {v : ∀ i, t.Index i} (hv : t.entry v ≠ 0) :
    S.toPricedSpace.price (fun i => x i + y i) t ≤
      S.toPricedSpace.price x t + S.toPricedSpace.price y t := by
  have hhalf : (fun i => x i + y i) =
      fun i => planeSiteCone.dil 2 (planeSiteCone.geo (x i) (y i) (1 / 2)) := by
    funext i
    simp only [planeSiteCone]
    module
  rw [hhalf, hhom _ t v hv 2 (by norm_num)]
  have hc := hconv x y t v hv (1 / 2) (by norm_num) (by norm_num)
  linarith

/-- Homogeneous and jointly convex tensor prices on `Plane` are invariant under translating all
sites by a common vector `w`. -/
theorem price_add_const_of_homogeneous_convex
    (hhom : S.HasHomogeneousPrice planeSiteCone) (hconv : S.HasConvexPrice planeSiteCone)
    {I : Type} [Fintype I] [DecidableEq I] (x : I → Plane) (w : Plane) (t : PartyTensor K I)
    {v : ∀ i, t.Index i} (hv : t.entry v ≠ 0) :
    S.toPricedSpace.price (fun i => x i + w) t = S.toPricedSpace.price x t := by
  have h1 := price_add_le_of_homogeneous_convex S hhom hconv x (fun _ => w) t hv
  rw [S.toPricedSpace.price_const w hv, add_zero] at h1
  have h2 := price_add_le_of_homogeneous_convex S hhom hconv (fun i => x i + w) (fun _ => -w) t hv
  simp only [add_neg_cancel_right, S.toPricedSpace.price_const (-w) hv, add_zero] at h2
  exact le_antisymm h1 h2

end SublinearityAndTranslation

section TriangleHalfPerimeter

variable {K : Type*} [Field K] (S : SpectralSpace K Plane)

private theorem image_equivFin_symm (A : Finset Plane) :
    (univ : Finset (Fin A.card)).image (fun i => (A.equivFin.symm i).val) = A := by
  ext x
  simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => hi ▸ (A.equivFin.symm i).property,
    fun hx => ⟨A.equivFin ⟨x, hx⟩, by simp⟩⟩

private theorem delta_translate_of_homogeneous_convex
    (hhom : S.HasHomogeneousPrice planeSiteCone) (hconv : S.HasConvexPrice planeSiteCone)
    (A : Finset Plane) (w : Plane) :
    S.delta (A.image (· + w)) = S.delta A := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [S.delta_empty]
  let z : Fin A.card → Plane := fun i => (A.equivFin.symm i).val
  have hne : (unit K (Fin A.card) 2).entry (fun _ => (0 : Fin 2)) ≠ 0 := by simp [unit_entry]
  have h := price_add_const_of_homogeneous_convex S hhom hconv z w (unit K (Fin A.card) 2) hne
  rw [S.price_unit_two, S.price_unit_two] at h
  have himg1 : univ.image (fun i => z i + w) = A.image (· + w) := by
    change univ.image ((· + w) ∘ z) = A.image (· + w)
    rw [← image_image, image_equivFin_symm A]
  rw [himg1, image_equivFin_symm A] at h
  exact mul_right_cancel₀ (Real.log_pos one_lt_two).ne' h

private theorem delta_smul_pos_of_homogeneous
    (hhom : S.HasHomogeneousPrice planeSiteCone)
    (A : Finset Plane) {c : ℝ} (hc : 0 < c) :
    S.delta (A.image (c • ·)) = c * S.delta A := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [S.delta_empty]
  let z : Fin A.card → Plane := fun i => (A.equivFin.symm i).val
  have hne : (unit K (Fin A.card) 2).entry (fun _ => (0 : Fin 2)) ≠ 0 := by simp [unit_entry]
  have h := hhom z (unit K (Fin A.card) 2) (fun _ => (0 : Fin 2)) hne c hc
  rw [S.price_unit_two, S.price_unit_two] at h
  have himg1 : univ.image (fun i => c • z i) = A.image (c • ·) := by
    change univ.image ((c • ·) ∘ z) = A.image (c • ·)
    rw [← image_image, image_equivFin_symm A]
  simp only [planeSiteCone] at h
  rw [himg1, image_equivFin_symm A, ← mul_assoc] at h
  exact mul_right_cancel₀ (Real.log_pos one_lt_two).ne' h

private theorem delta_add_le_of_homogeneous_convex
    (hhom : S.HasHomogeneousPrice planeSiteCone) (hconv : S.HasConvexPrice planeSiteCone)
    {A B : Finset Plane} (hA : A.Nonempty) (hB : B.Nonempty) :
    S.delta (A + B) ≤ S.delta A + S.delta B := by
  let z₁ : Fin A.card × Fin B.card → Plane := fun p => (A.equivFin.symm p.fst).val
  let z₂ : Fin A.card × Fin B.card → Plane := fun p => (B.equivFin.symm p.snd).val
  have hne : (unit K (Fin A.card × Fin B.card) 2).entry (fun _ => (0 : Fin 2)) ≠ 0 := by
    simp [unit_entry]
  have h := price_add_le_of_homogeneous_convex S hhom hconv z₁ z₂
    (unit K (Fin A.card × Fin B.card) 2) hne
  rw [S.price_unit_two, S.price_unit_two, S.price_unit_two] at h
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hB
  have himg1 : univ.image z₁ = A := by
    ext x
    simp only [mem_image, mem_univ, true_and, Prod.exists, z₁]
    exact ⟨fun ⟨i, _, hi⟩ => hi ▸ (A.equivFin.symm i).property,
      fun hx => ⟨A.equivFin ⟨x, hx⟩, B.equivFin ⟨b₀, hb₀⟩, by simp⟩⟩
  have himg2 : univ.image z₂ = B := by
    ext x
    simp only [mem_image, mem_univ, true_and, Prod.exists, z₂]
    exact ⟨fun ⟨_, j, hj⟩ => hj ▸ (B.equivFin.symm j).property,
      fun hx => ⟨A.equivFin ⟨a₀, ha₀⟩, B.equivFin ⟨x, hx⟩, by simp⟩⟩
  have himg12 : univ.image (fun p => z₁ p + z₂ p) = A + B := by
    ext x
    simp only [mem_image, mem_univ, true_and, Prod.exists, mem_add, z₁, z₂]
    constructor
    · rintro ⟨i, j, rfl⟩
      exact ⟨(A.equivFin.symm i).val, (A.equivFin.symm i).property,
        (B.equivFin.symm j).val, (B.equivFin.symm j).property, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨A.equivFin ⟨a, ha⟩, B.equivFin ⟨b, hb⟩, by simp⟩
  rw [himg12, himg1, himg2, ← add_mul] at h
  exact (mul_le_mul_iff_left₀ (Real.log_pos one_lt_two)).mp h

private theorem delta_mono_convexHull_of_infinite [Infinite K]
    {T A : Finset Plane} (hsub : (↑T : Set Plane) ⊆ convexHull ℝ (↑A : Set Plane)) :
    S.delta T ≤ S.delta A := by
  have hunion : ∀ U : Finset Plane, (↑U : Set Plane) ⊆ convexHull ℝ (↑A : Set Plane) →
      S.delta (A ∪ U) = S.delta A := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro _; simp
    | insert x U hx ih =>
      intro hU
      have hU' : (↑U : Set Plane) ⊆ convexHull ℝ (↑A : Set Plane) :=
        (coe_subset.mpr (subset_insert x U)).trans hU
      have hx_mem : x ∈ convexHull ℝ (↑(A ∪ U) : Set Plane) :=
        convexHull_mono (coe_subset.mpr subset_union_left) (hU (mem_coe.mpr (mem_insert_self x U)))
      have hfree := S.delta_insert_eq_of_mem_convexHull (E := Plane) convex_univ id
        (fun _ _ _ _ => rfl) (V := A ∪ U) (Set.subset_univ _) hx_mem
      simp only [id_eq, image_id] at hfree
      rw [union_insert, hfree, ih hU']
  exact (S.delta_mono subset_union_right).trans_eq (hunion T hsub)

private theorem image_neg_translate (A : Finset Plane) (v : Plane) :
    (A.image (· + v)).image (- ·) = (A.image (- ·)).image (· + (-v)) := by
  ext x; simp only [mem_image]; constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨-a, ⟨a, ha, rfl⟩, by abel⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a + v, ⟨a, ha, rfl⟩, by abel⟩

private theorem image_neg_involutive (A : Finset Plane) : (A.image (- ·)).image (- ·) = A := by
  ext x; simp only [mem_image]; constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; simpa using ha
  · intro hx; exact ⟨-x, ⟨x, hx, rfl⟩, neg_neg x⟩

private theorem image_neg_smul (A : Finset Plane) (c : ℝ) :
    (A.image (c • ·)).image (- ·) = (A.image (- ·)).image (c • ·) := by
  ext x; simp only [mem_image]; constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨-a, ⟨a, ha, rfl⟩, by rw [smul_neg]⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨c • a, ⟨a, ha, rfl⟩, by rw [smul_neg]⟩

private theorem image_neg_add (A B : Finset Plane) :
    (A + B).image (- ·) = A.image (- ·) + B.image (- ·) := by
  ext x; simp only [mem_image, mem_add]; constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨-a, ⟨a, ha, rfl⟩, -b, ⟨b, hb, rfl⟩, by abel⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by abel⟩

private theorem subset_convexHull_neg {T A : Finset Plane}
    (hsub : (↑T : Set Plane) ⊆ convexHull ℝ (↑A : Set Plane)) :
    (↑(T.image (- ·)) : Set Plane) ⊆ convexHull ℝ (↑(A.image (- ·)) : Set Plane) := by
  rw [coe_image, coe_image]
  have himg := (-LinearMap.id (R := ℝ) (M := Plane)).image_convexHull (↑A : Set Plane)
  change (- · : Plane → Plane) '' convexHull ℝ (↑A : Set Plane) =
    convexHull ℝ ((- · : Plane → Plane) '' (↑A : Set Plane)) at himg
  rw [← himg]
  exact Set.image_mono hsub

private noncomputable def symmetrizedWidth [Infinite K]
    (hhom : S.HasHomogeneousPrice planeSiteCone) (hconv : S.HasConvexPrice planeSiteCone) :
    Cslib.Geometry.SymmetricSubmodularWidth Plane where
  toFun A := (S.delta A + S.delta (A.image (- ·))) / 2
  map_translate A v := by
    rw [delta_translate_of_homogeneous_convex S hhom hconv A v, image_neg_translate,
      delta_translate_of_homogeneous_convex S hhom hconv _ (-v)]
  map_neg A := by rw [image_neg_involutive, add_comm]
  map_smul_pos A c hc := by
    rw [delta_smul_pos_of_homogeneous S hhom A hc, image_neg_smul,
      delta_smul_pos_of_homogeneous S hhom _ hc]; ring
  mono_convexHull T A _ hsub := by
    have h1 := delta_mono_convexHull_of_infinite S hsub
    have h2 := delta_mono_convexHull_of_infinite S (subset_convexHull_neg hsub)
    linarith
  add_le A B hA hB := by
    have h1 := delta_add_le_of_homogeneous_convex S hhom hconv hA hB
    have h2 := delta_add_le_of_homogeneous_convex S hhom hconv (hA.image (- ·)) (hB.image (- ·))
    rw [image_neg_add]; linarith
  map_pair u v := by
    rw [show ({u, v} : Finset Plane).image (- ·) = {-u, -v} by simp,
      S.delta_pair, S.delta_pair, dist_neg_neg]; ring
  submodular_inter A B hinter := by
    have h1 := S.delta_submod_of_infinite hinter
    have hinterEq : (A ∩ B).image (- ·) = A.image (- ·) ∩ B.image (- ·) :=
      image_inter _ _ neg_injective
    have h2 := S.delta_submod_of_infinite (hinterEq ▸ hinter.image (- ·))
    rw [image_union, hinterEq]; linarith

private theorem image_fin3 {X : Type*} [DecidableEq X] (a b c : X) :
    (univ : Finset (Fin 3)).image ![a, b, c] = {a, b, c} := by
  rw [show (univ : Finset (Fin 3)) = {0, 1, 2} by decide]
  simp

/-- **Exact triangle half-perimeter law:** on any homogeneous, jointly convex spectral plane over
an infinite field, `S.delta {a, b, c} = (dist a b + dist b c + dist c a) / 2`. -/
theorem delta_triangle_eq_half_perimeter [Infinite K]
    (hhom : S.HasHomogeneousPrice planeSiteCone) (hconv : S.HasConvexPrice planeSiteCone)
    (a b c : Plane) :
    S.delta {a, b, c} = (dist a b + dist b c + dist c a) / 2 := by
  have hsym := (symmetrizedWidth S hhom hconv).apply_triangle a b c
  change (S.delta {a, b, c} + S.delta (({a, b, c} : Finset Plane).image (- ·))) / 2 =
    (dist a b + dist b c + dist c a) / 2 at hsym
  have hneg : ({a, b, c} : Finset Plane).image (- ·) = {-a, -b, -c} := by simp
  rw [hneg] at hsym
  have hub1 := S.two_mul_delta_le_perimeter ![a, b, c]
  have hub2 := S.two_mul_delta_le_perimeter ![-a, -b, -c]
  rw [image_fin3] at hub1 hub2
  change 2 * S.delta {a, b, c} ≤ dist a c + dist a b + dist b c at hub1
  change 2 * S.delta {-a, -b, -c} ≤ dist (-a) (-c) + dist (-a) (-b) + dist (-b) (-c) at hub2
  rw [dist_neg_neg, dist_neg_neg, dist_neg_neg, dist_comm a c] at hub2
  rw [dist_comm a c] at hub1
  linarith

/-- On a homogeneous, jointly convex spectral plane over an infinite field, a `q`-valued 3-site
diagonal at `![a, b, c]` has exact price `((dist a b + dist b c + dist c a) / 2) * Real.log q`. -/
theorem price_unit_triangle [Infinite K]
    (hhom : S.HasHomogeneousPrice planeSiteCone) (hconv : S.HasConvexPrice planeSiteCone)
    (a b c : Plane) {q : ℕ} (hq : 1 ≤ q) :
    S.toPricedSpace.price ![a, b, c] (unit K (Fin 3) q) =
      ((dist a b + dist b c + dist c a) / 2) * Real.log q := by
  change S.delta (univ.image ![a, b, c]) * Real.log (S.point ![a, b, c] (unit K (Fin 3) q)) = _
  rw [S.delta_mul_log_unit ![a, b, c] q hq, image_fin3,
    delta_triangle_eq_half_perimeter S hhom hconv a b c]

end TriangleHalfPerimeter

section LabelCopying

/-- Append a `Fin q`-valued label determined by `f` onto leg `c` of a `PartyTensor`, leaving all
other legs with a trivial `Fin 1` factor. -/
@[expose] def appendLabel {K : Type*} [Zero K] {I : Type} [DecidableEq I]
    (t : PartyTensor K I) (c : I) (q : ℕ) (f : (∀ i, t.Index i) → Fin q) : PartyTensor K I where
  Index i := t.Index i × Fin (if i = c then q else 1)
  entry x :=
    if Fin.cast (ite_eq_left rfl) (x c).snd = f (fun i => (x i).fst) then
      t.entry (fun i => (x i).fst)
    else 0

private def freePairTensor (K : Type*) [One K] (I : Type) (Q : ℕ) : PartyTensor K I where
  Index _ := Fin Q × Fin Q
  entry _ := 1

/-- Appending a leg-`a` label onto leg `c` is a restriction of `t * wire K q a c`. -/
theorem appendLabel_le_mul_wire {K : Type*} [CommSemiring K] {I : Type}
    [Fintype I] [DecidableEq I] (t : PartyTensor K I) (a c : I) (q : ℕ)
    (hA : t.Index a → Fin q) :
    appendLabel t c q (fun x => hA (x a)) ≤ t * wire K q a c := by
  let wMap (i : I) (u : (appendLabel t c q fun x => hA (x a)).Index i) :
      (wire K q a c).Index i := fun j =>
    match j with
    | ⟨0, hj⟩ => hA ((show a = i from hj).symm ▸ u.fst)
    | ⟨1, hj⟩ => Fin.cast (ite_eq_left (show c = i from hj).symm) u.snd
  refine le_of_entry_eq (fun i u => (u.fst, wMap i u)) fun u => ?_
  rw [mul_entry]
  simp only [appendLabel, wire, push, unit]
  have h0 : wMap a (u a) ⟨0, rfl⟩ = hA (u a).fst := rfl
  have h1 : wMap c (u c) ⟨1, rfl⟩ = Fin.cast (ite_eq_left rfl) (u c).snd := rfl
  by_cases he : Fin.cast (ite_eq_left rfl) (u c).snd = hA (u a).fst
  · rw [ite_eq_left he, ite_eq_left (fun i j => by
      fin_cases i <;> fin_cases j <;> simp [h0, h1, he]), mul_one]
  · rw [ite_eq_right he, ite_eq_right (fun hall => he (h1.symm.trans ((hall 1 0).trans h0))),
      mul_zero]

private theorem prod_ite_mul_ite {K : Type*} [CommSemiring K] {m : ℕ}
    (v : Fin m → K) (p q : Fin m → Prop) {dp : ∀ k, Decidable (p k)}
    {w₁ w₂ : Prop} {dw₁ : Decidable w₁} {dw : Decidable ((∀ k, q k) ∧ w₂)}
    (h : ∀ k, v k ≠ 0 → (p k ↔ q k)) (hw : w₁ ↔ w₂) :
    (∏ k : Fin m, @ite K (p k) (dp k) (v k) 0) * (@ite K w₁ dw₁ 1 0) =
      @ite K ((∀ k, q k) ∧ w₂) dw (∏ k, v k) 0 := by
  classical
  by_cases hw₂ : w₂
  · rw [ite_eq_left (hw.mpr hw₂), mul_one]
    by_cases hq : ∀ k, q k
    · rw [ite_eq_left ⟨hq, hw₂⟩]
      exact Finset.prod_congr rfl fun k _ => if hv : v k = 0 then by rw [hv, ite_self]
        else ite_eq_left ((h k hv).mpr (hq k))
    · rw [ite_eq_right fun hall => hq hall.left]
      by_cases hnz : ∀ k, v k ≠ 0
      · obtain ⟨k, hk⟩ := not_forall.mp fun hp => hq fun k => (h k (hnz k)).mp (hp k)
        exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)
      · obtain ⟨k, hk⟩ := not_forall.mp hnz
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [not_not.mp hk, ite_self])
  · rw [ite_eq_right fun h1 => hw₂ (hw.mp h1), mul_zero, ite_eq_right fun hall => hw₂ hall.right]

private theorem exists_appendLabel_entry_ne_zero {K : Type*} [CommSemiring K] {I : Type}
    [DecidableEq I] (t : PartyTensor K I) {y : ∀ i, t.Index i} (hy : t.entry y ≠ 0)
    (c : I) (q : ℕ) (f : (∀ i, t.Index i) → Fin q) :
    ∃ yApp : ∀ i, (appendLabel t c q f).Index i, (appendLabel t c q f).entry yApp ≠ 0 :=
  ⟨fun i => (y i, if hi : i = c then Fin.cast (ite_eq_left hi).symm (f y) else ⟨0, by simp [hi]⟩),
    by simpa [appendLabel, dite_eq_left rfl] using hy⟩

private theorem appendLabel_pow_mul_wire_le {K : Type*} [CommSemiring K] {I : Type}
    [Fintype I] [DecidableEq I] (t : PartyTensor K I) {a b : I} (hab : a ≠ b) (c : I)
    {q m : ℕ} (hq : 0 < q) (hA : t.Index a → Fin q) (hB : t.Index b → Fin q)
    (hmatch : ∀ x, t.entry x ≠ 0 → hA (x a) = hB (x b)) :
    let Q := q ^ m
    let eQ : (Fin m → Fin q) ≃ Fin Q := (Fintype.equivFin (Fin m → Fin q)).trans
      (finCongr (by simp [Q]))
    let s : PartyTensor K I := t ^ m * freePairTensor K I Q
    let keep : (∀ i, s.Index i) → Prop := fun x =>
      (x c).snd.snd = eQ (fun k => hB ((x b).fst k)) ∧ (x a).snd.fst = (x b).snd.fst
    (appendLabel t c q fun x => hA (x a)) ^ m * wire K Q a b ≤
      s.withEntry fun x => open Classical in if keep x then s.entry x else 0 := by
  classical
  intro Q eQ s keep
  have hQ : 0 < Q := Nat.pow_pos hq
  let wVal (i : I) (w : (wire K Q a b).Index i) : Fin Q :=
    if ha : a = i then w ⟨0, ha⟩ else if hb : b = i then w ⟨1, hb⟩ else ⟨0, hQ⟩
  let mapIdx (i : I) (u : ((appendLabel t c q fun x => hA (x a)) ^ m * wire K Q a b).Index i) :
      s.Index i :=
    (fun k => (u.fst k).fst,
      (wVal i u.snd,
        if hi : i = c then eQ (fun k => Fin.cast (ite_eq_left hi) (u.fst k).snd) else ⟨0, hQ⟩))
  refine le_of_entry_eq mapIdx fun u => ?_
  rw [mul_entry, withEntry_entry, mul_entry]
  simp only [wire, push, unit, freePairTensor, s, keep, mapIdx, ↓reduceDIte, mul_one,
    eQ.apply_eq_iff_eq, funext_iff]
  have hwa : wVal a (u a).snd = (u a).snd ⟨0, rfl⟩ := by simp [wVal]; rfl
  have hwb : wVal b (u b).snd = (u b).snd ⟨1, rfl⟩ := by simp [wVal, hab]; rfl
  have hpowL : ((appendLabel t c q fun x => hA (x a)) ^ m).entry (fun p => (u p).fst) =
      ∏ k : Fin m, if Fin.cast (ite_eq_left rfl) ((u c).fst k).snd = hA ((u a).fst k).fst
        then t.entry (fun i => ((u i).fst k).fst) else 0 := rfl
  have hpowR : (t ^ m).entry (fun p k => ((u p).fst k).fst) =
      ∏ k : Fin m, t.entry (fun i => ((u i).fst k).fst) := rfl
  rw [hpowL, hpowR, hwa, hwb]
  exact prod_ite_mul_ite (fun k => t.entry (fun i => ((u i).fst k).fst)) _ _
    (fun k hk => by rw [hmatch _ hk])
    ⟨fun hall => hall 0 1, fun h01 i j => by fin_cases i <;> fin_cases j <;> simp [h01] <;> rfl⟩

/-- Finite tensor-power bound behind matched-label copying: copying a matched `Fin q`-valued label
from distinct legs `a ≠ b` onto `c` across `m` tensor copies satisfies the asymptotic copying
inequality up to an additive `S.delta {z a, z b, z c} * Real.log 4` overhead. -/
theorem price_appendLabel_pow_le {K X : Type*} [Field K] [Infinite K]
    [PseudoMetricSpace X] [DecidableEq X] (S : SpectralSpace K X)
    {I : Type} [Fintype I] [DecidableEq I]
    (t : PartyTensor K I) {y : ∀ i, t.Index i} (hy : t.entry y ≠ 0)
    (z : I → X) {a b : I} (hab : a ≠ b) (c : I) {q m : ℕ} (hq : 0 < q)
    (hA : t.Index a → Fin q) (hB : t.Index b → Fin q)
    (hmatch : ∀ x, t.entry x ≠ 0 → hA (x a) = hB (x b)) :
    (m : ℝ) * S.toPricedSpace.price z (appendLabel t c q fun x => hA (x a)) +
      (m : ℝ) * (dist (z a) (z b) * Real.log q) ≤
    (m : ℝ) * S.toPricedSpace.price z t +
      S.delta {z a, z b, z c} * (Real.log 4 + (m : ℝ) * Real.log q) := by
  classical
  let Q := q ^ m
  have hQ : 0 < Q := Nat.pow_pos hq
  let eQ : (Fin m → Fin q) ≃ Fin Q := (Fintype.equivFin (Fin m → Fin q)).trans
    (finCongr (by simp [Q]))
  let s : PartyTensor K I := t ^ m * freePairTensor K I Q
  let π : Unit ⊕ Bool → I := Sum.elim (fun _ => a) (fun f => if f then c else b)
  let keep : (∀ i, s.Index i) → Prop := fun x =>
    (x c).snd.snd = eQ (fun k => hB ((x b).fst k)) ∧ (x a).snd.fst = (x b).snd.fst
  have hcopy := S.toPricedSpace.price_copyCommonLabel_le z s π
    (fun _ u => eQ (fun k => hA (u.fst k))) (fun _ u => u.snd.fst)
    (fun u => eQ (fun k => hB (u.fst k))) (fun u => u.snd.fst) (fun u => u.snd.snd)
    (fun x hx _ => congrArg eQ <| funext fun k =>
      hmatch _ (fun hz => left_ne_zero_of_mul hx (Finset.prod_eq_zero (Finset.mem_univ k) hz)))
    keep (fun x => by simp [keep, π])
  obtain ⟨yApp, hyApp⟩ := exists_appendLabel_entry_ne_zero t hy c q fun x => hA (x a)
  have hyAppPow : ((appendLabel t c q fun x => hA (x a)) ^ m).entry (fun i _ => yApp i) ≠ 0 :=
    (Finset.prod_ne_zero_iff (s := (Finset.univ : Finset (Fin m)))).mpr fun _ _ => hyApp
  have hyW : (wire K Q a b).entry (fun _ _ => ⟨0, hQ⟩) ≠ 0 := by simp [wire, push, unit]
  have hyLHS : ((appendLabel t c q fun x => hA (x a)) ^ m * wire K Q a b).entry
      (fun i => (fun _ => yApp i, fun _ => ⟨0, hQ⟩)) ≠ 0 := mul_ne_zero hyAppPow hyW
  have hL := (S.toPricedSpace.price_le_of_le z
    (appendLabel_pow_mul_wire_le (m := m) t hab c hq hA hB hmatch) hyLHS).trans hcopy
  rw [S.toPricedSpace.price_mul z hyAppPow hyW, S.toPricedSpace.price_pow,
    S.toPricedSpace_hasExactWirePrices.price_wire z a b hQ] at hL
  let N := 2 * (Fintype.card Unit + 1) * (Q - 1) + 1
  have hN : 0 < N := Nat.zero_lt_succ _
  have hsNe : s.entry (fun i => (fun _ => y i, (⟨0, hQ⟩, ⟨0, hQ⟩))) ≠ 0 :=
    mul_ne_zero ((Finset.prod_ne_zero_iff (s := (Finset.univ : Finset (Fin m)))).mpr fun _ _ => hy)
      one_ne_zero
  have hunitNe : (unit K (Unit ⊕ Bool) N).entry (fun _ => ⟨0, hN⟩) ≠ 0 := by simp [unit_entry]
  rw [S.toPricedSpace.price_mul z hsNe (push_entry_ne_zero π hunitNe),
    S.toPricedSpace.price_push] at hL
  have hunitPrice : S.toPricedSpace.price (z ∘ π) (unit K (Unit ⊕ Bool) N) =
      S.delta {z a, z b, z c} * Real.log N := by
    have himg : univ.image (z ∘ π) = {z a, z b, z c} := by
      ext w
      simp only [mem_image, mem_univ, true_and, Sum.exists, Bool.exists_bool, Function.comp_apply,
        π, mem_insert, mem_singleton]
      tauto
    change S.delta (univ.image (z ∘ π)) * Real.log (S.point (z ∘ π) (unit K (Unit ⊕ Bool) N)) = _
    rw [S.delta_mul_log_unit (z ∘ π) N hN, himg]
  have hsLe : S.toPricedSpace.price z s ≤ (m : ℝ) * S.toPricedSpace.price z t :=
    (S.toPricedSpace.price_le_of_le z
      (le_of_entry_eq (s := s) (t := t ^ m) (fun _ u => u.fst) (fun _ => mul_one _))
      hsNe).trans_eq (S.toPricedSpace.price_pow z t m)
  have hlogN : Real.log (N : ℝ) ≤ Real.log 4 + (m : ℝ) * Real.log q := by
    have hNle : (N : ℝ) ≤ 4 * (Q : ℝ) := by
      exact_mod_cast (by simp only [N, Fintype.card_unit]; omega : N ≤ 4 * Q)
    calc Real.log (N : ℝ) ≤ Real.log (4 * (Q : ℝ)) := Real.log_le_log (by exact_mod_cast hN) hNle
      _ = Real.log 4 + (m : ℝ) * Real.log q := by
        rw [Real.log_mul (by norm_num) (by exact_mod_cast hQ.ne'), Nat.cast_pow, Real.log_pow]
  have hmulLog := mul_le_mul_of_nonneg_left hlogN (S.delta_nonneg {z a, z b, z c})
  rw [hunitPrice, show Real.log (Q : ℝ) = (m : ℝ) * Real.log q by simp [Q]] at hL
  linarith

/-- **Matched-label copying inequality (`geo:copy`):** over any infinite field `K` and any
`SpectralSpace K X`, if legs `a` and `b` carry a matched `Fin q`-valued label on the support of
a nonzero tensor `t`, appending a copy of that label onto leg `c` raises the price by at most
`((dist (z a) (z c) + dist (z b) (z c) - dist (z a) (z b)) / 2) * Real.log q`. -/
theorem price_appendLabel_le {K X : Type*} [Field K] [Infinite K]
    [PseudoMetricSpace X] [DecidableEq X] (S : SpectralSpace K X)
    {I : Type} [Fintype I] [DecidableEq I]
    (t : PartyTensor K I) (hne : ∃ y, t.entry y ≠ 0) (z : I → X) (a b c : I) {q : ℕ} (hq : 0 < q)
    (hA : t.Index a → Fin q) (hB : t.Index b → Fin q)
    (hmatch : ∀ x, t.entry x ≠ 0 → hA (x a) = hB (x b)) :
    S.toPricedSpace.price z (appendLabel t c q fun x => hA (x a)) ≤
      S.toPricedSpace.price z t +
        ((dist (z a) (z c) + dist (z b) (z c) - dist (z a) (z b)) / 2) * Real.log q := by
  obtain ⟨y, hy⟩ := hne
  by_cases hab : a = b
  · subst hab
    obtain ⟨_, hyA⟩ := exists_appendLabel_entry_ne_zero t hy c q fun x => hA (x a)
    have hyW : (wire K q a c).entry (fun _ _ => ⟨0, hq⟩) ≠ 0 := by simp [wire, push, unit]
    have h := S.toPricedSpace.price_le_of_le z (appendLabel_le_mul_wire t a c q hA) hyA
    rw [S.toPricedSpace.price_mul z hy hyW,
      S.toPricedSpace_hasExactWirePrices.price_wire z a c hq] at h
    simpa only [dist_self, sub_zero, add_self_div_two] using h
  have hdelta : S.delta {z a, z b, z c} ≤
      (dist (z a) (z b) + dist (z b) (z c) + dist (z a) (z c)) / 2 := by
    have ht := S.two_mul_delta_le_perimeter ![z a, z b, z c]
    rw [image_fin3] at ht
    change 2 * S.delta {z a, z b, z c} ≤ dist (z a) (z c) + dist (z a) (z b) + dist (z b) (z c)
      at ht
    linarith
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  suffices hstep : S.toPricedSpace.price z (appendLabel t c q fun x => hA (x a)) ≤
      S.toPricedSpace.price z t + (S.delta {z a, z b, z c} - dist (z a) (z b)) * Real.log q by
    have hle := mul_le_mul_of_nonneg_right (show S.delta {z a, z b, z c} - dist (z a) (z b) ≤
      (dist (z a) (z c) + dist (z b) (z c) - dist (z a) (z b)) / 2 by linarith) hlogq
    linarith
  by_contra! hlt
  set E := S.toPricedSpace.price z (appendLabel t c q fun x => hA (x a)) -
    S.toPricedSpace.price z t - (S.delta {z a, z b, z c} - dist (z a) (z b)) * Real.log q
  have hE : 0 < E := by dsimp [E]; linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (S.delta {z a, z b, z c} * Real.log 4 / E)
  have hmC : S.delta {z a, z b, z c} * Real.log 4 < (m : ℝ) * E := (div_lt_iff₀ hE).mp hm
  have hpow := price_appendLabel_pow_le S t hy z hab c hq hA hB hmatch (m := m)
  dsimp only [E] at hmC
  linarith

/-- Copying a matched label to the origin from two opposite points in `Plane` has zero extra
price. -/
theorem price_appendLabel_midpoint_le {K : Type*} [Field K] [Infinite K]
    (S : SpectralSpace K Plane) {I : Type} [Fintype I] [DecidableEq I]
    (t : PartyTensor K I) (hne : ∃ y, t.entry y ≠ 0) (z : I → Plane) (a b c : I) {q : ℕ}
    (hq : 0 < q) (hA : t.Index a → Fin q) (hB : t.Index b → Fin q)
    (hmatch : ∀ x, t.entry x ≠ 0 → hA (x a) = hB (x b))
    (hopp : z b = -z a) (horig : z c = 0) :
    S.toPricedSpace.price z (appendLabel t c q fun x => hA (x a)) ≤
      S.toPricedSpace.price z t := by
  have h := price_appendLabel_le S t hne z a b c hq hA hB hmatch
  have hd : dist (z a) (-z a) = 2 * ‖z a‖ := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ (z a), norm_smul]
    norm_num
  simpa only [hopp, horig, dist_zero_right, norm_neg, hd, ← two_mul, sub_self, zero_div,
    zero_mul, add_zero] using h

end LabelCopying

end Cslib.Circuits
