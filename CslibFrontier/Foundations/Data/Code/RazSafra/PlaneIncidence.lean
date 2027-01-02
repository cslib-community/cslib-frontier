/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.RazSafra.Hyperplane
public import CslibFrontier.Foundations.Data.Code.RazSafra.ThreeDim
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affine flat lifting, 3D cube-vs-plane soundness, and plane–hyperplane incidence

Formalizes intermediate affine-flat lifting, hyperplane restrictions of plane tables, 3D
cube-vs-plane soundness inside `F ^ m`, and the exact plane–hyperplane counting and mixing
identities used as intermediate infrastructure for the arbitrary-dimension Raz–Safra low-degree
test (intermediate arguments adapted from R. Raz and S. Safra, Proc. 29th ACM STOC 1997,
pp. 475–484, DOI 10.1145/258533.258641; D. Moshkovitz and R. Raz, J. ACM 57(5), Art. 29, 2010,
DOI 10.1145/1754399.1754402; ECCC TR08-071, Section 3.3 p. 19, Section 10.1 Theorem 18 p. 72
noting Raz–Safra [30], and Appendix B Theorem 21 pp. 134–135).

## Main definitions

* `Cslib.Code.RazSafra.AffineHyperplane.mapFlat`, `Cslib.Code.RazSafra.AffineHyperplane.mapPlane`:
  lifting geometric affine flats and planes into a hyperplane.
* `Cslib.Code.RazSafra.PlaneTable.restrictHyperplane`: restricting a plane table to a hyperplane.
* `Cslib.Code.RazSafra.AffineCube`: geometric 3-dimensional affine cube in `F ^ m`.

## Main results

* `Cslib.Code.RazSafra.threeDim_cubeVsPlane_soundness`: 3D cube-vs-plane soundness on any
  geometric 3D cube in `F ^ m`.
* `Cslib.Code.RazSafra.card_hyperplanes_containing_plane_mul`,
  `Cslib.Code.RazSafra.card_planes_mul_hyp_eq`, `Cslib.Code.RazSafra.card_planes_through_point_mul`:
  exact plane–hyperplane and point–plane incidence identities.
* `Cslib.Code.RazSafra.card_planes_eqOn_le`,
  `Cslib.Code.RazSafra.card_planes_in_inter_agree_mul_le`: Schwartz–Zippel bounds on planes.
* `Cslib.Code.RazSafra.planeHyperplane_ratio_le`, `Cslib.Code.RazSafra.planeHyperplane_mixing`:
  log-concavity of plane counts and plane–hyperplane expander mixing.

## References

* R. Raz and S. Safra, *A Sub-Constant Error-Probability Low-Degree Test, and a Sub-Constant
  Error-Probability PCP Characterization of NP*, Proc. 29th ACM STOC (1997), pp. 475–484,
  DOI 10.1145/258533.258641.
* D. Moshkovitz and R. Raz, *Two-Query PCP with Subconstant Error*, J. ACM 57(5), Art. 29 (2010),
  DOI 10.1145/1754399.1754402; ECCC Report TR08-071 (2008), Section 3.3 (p. 19), Section 10.1
  Theorem 18 (p. 72, noting Raz–Safra [30]), and Appendix B Theorem 21 (pp. 134–135).
* Directly imports `CslibFrontier/Foundations/Data/Code/RazSafra/Hyperplane.lean` (Samuel
  Schlesinger), `CslibFrontier/Foundations/Data/Code/RazSafra/ThreeDim.lean` (Samuel Schlesinger),
  and `CslibFrontier/Init.lean` (Samuel Schlesinger).
-/

public section

namespace Cslib.Code.RazSafra

open Finset Cslib.Code Cslib.LinearAlgebra
open scoped BigOperators Matrix

/-! ### Affine flat lifting, hyperplane restrictions, and 3D cube-vs-plane soundness -/

section FlatLifting

variable {F : Type*} [Field F] {m n k d : ℕ}

/-- Push a parameterized `k`-flat forward along an affine map `x ↦ c + L x`. -/
private def AffineFlatParam.mapAffine (p : AffineFlatParam F m k) (c : Fin n → F)
    (L : (Fin m → F) →ₗ[F] (Fin n → F)) : AffineFlatParam F n k where
  origin := c + L p.origin
  dirs j := L (p.dirs j)

private theorem AffineFlatParam.evalVec_mapAffine (p : AffineFlatParam F m k) (c : Fin n → F)
    (L : (Fin m → F) →ₗ[F] (Fin n → F)) (u : Fin k → F) :
    (p.mapAffine c L).evalVec u = c + L (p.evalVec u) := by
  simp [AffineFlatParam.mapAffine, AffineFlatParam.evalVec_apply, map_add, map_sum, map_smul,
    add_assoc]

private theorem AffineFlatParam.isNonDegenerate_mapAffine {p : AffineFlatParam F m k}
    (hp : p.IsNonDegenerate) (c : Fin n → F) {L : (Fin m → F) →ₗ[F] (Fin n → F)}
    (hL : Function.Injective L) : (p.mapAffine c L).IsNonDegenerate := by
  rw [AffineFlatParam.isNonDegenerate_iff] at hp ⊢
  intro a ha
  have h0 : L (∑ j : Fin k, a j • p.dirs j) = 0 := by
    simpa [AffineFlatParam.mapAffine, map_sum, map_smul] using ha
  exact hp a (hL (h0.trans (map_zero L).symm))

variable [Fintype F] [DecidableEq F]

private theorem AffineFlatParam.points_mapAffine (p : AffineFlatParam F m k) (c : Fin n → F)
    (L : (Fin m → F) →ₗ[F] (Fin n → F)) :
    (p.mapAffine c L).points = p.points.image (fun x => c + L x) := by
  ext y
  simp only [AffineFlatParam.mem_points, mem_image]
  exact ⟨fun ⟨u, hu⟩ => ⟨p.evalVec u, ⟨u, rfl⟩, by rwa [← p.evalVec_mapAffine c L u]⟩,
    fun ⟨_, ⟨u, rfl⟩, hy⟩ => ⟨u, by rwa [p.evalVec_mapAffine]⟩⟩

/-- Lift a geometric `k`-flat inside `F ^ m` to a geometric `k`-flat inside `H ⊆ F ^ (m + 1)`. -/
noncomputable def AffineHyperplane.mapFlat (H : AffineHyperplane F (m + 1))
    (P : AffineFlat F m k) : AffineFlat F (m + 1) k where
  points := P.points.image H.embed
  exists_param := by
    obtain ⟨p, hp, hpts⟩ := P.exists_param
    have hinj : Function.Injective H.dirMap := fun u v huv => by
      have := congrArg H.projMap huv; simpa using this
    refine ⟨p.mapAffine (Pi.single H.pivot H.offset) H.dirMap,
      p.isNonDegenerate_mapAffine hp _ hinj, ?_⟩
    rw [p.points_mapAffine, hpts]
    exact Finset.image_congr fun _ _ => (H.embed_eq _).symm

/-- Lift an affine plane in `F ^ m` into a hyperplane `H` of `F ^ (m + 1)`. -/
noncomputable abbrev AffineHyperplane.mapPlane (H : AffineHyperplane F (m + 1))
    (P : AffinePlane F m) : AffinePlane F (m + 1) := H.mapFlat P

/-- Point set of `H.mapFlat P`. -/
@[simp, scoped grind =]
theorem AffineHyperplane.mapFlat_points (H : AffineHyperplane F (m + 1))
    (P : AffineFlat F m k) : (H.mapFlat P).points = P.points.image H.embed := by rfl

/-- Every lifted flat `H.mapFlat P` lies inside `H.points`. -/
@[scoped grind .]
theorem AffineHyperplane.mapFlat_points_subset (H : AffineHyperplane F (m + 1))
    (P : AffineFlat F m k) : (H.mapFlat P).points ⊆ H.points := fun x hx => by
  obtain ⟨u, _, rfl⟩ := mem_image.mp hx; exact H.embed_mem_points u

/-- `H.mapFlat` is injective on geometric `k`-flats. -/
theorem AffineHyperplane.mapFlat_injective (H : AffineHyperplane F (m + 1)) :
    Function.Injective (H.mapFlat (k := k)) := fun P₁ P₂ heq => by
  have hpts : P₁.points.image H.embed = P₂.points.image H.embed :=
    congrArg AffineFlat.points heq
  refine AffineFlat.ext (Finset.ext fun u => ?_)
  have h1 : H.embed u ∈ P₁.points.image H.embed ↔ H.embed u ∈ P₂.points.image H.embed := by
    rw [hpts]
  have hinj : Function.Injective H.embed := fun a b hab => by
    have := congrArg H.projMap hab; simpa using this
  simpa [mem_image, hinj.eq_iff] using h1

/-- Every geometric `k`-flat `Q` contained in `H.points` is of the form `H.mapFlat P`. -/
theorem AffineHyperplane.exists_mapFlat_of_points_subset (H : AffineHyperplane F (m + 1))
    {Q : AffineFlat F (m + 1) k} (hsub : Q.points ⊆ H.points) :
    ∃ P : AffineFlat F m k, H.mapFlat P = Q := by
  obtain ⟨q, hq, hqpts⟩ := Q.exists_param
  let p : AffineFlatParam F m k := ⟨H.projMap q.origin, fun j => H.projMap (q.dirs j)⟩
  have hq_mem (u : Fin k → F) : q.evalVec u ∈ H.points :=
    hsub (hqpts ▸ AffineFlatParam.mem_points.mpr ⟨u, rfl⟩)
  have hrec (u : Fin k → F) : H.embed (p.evalVec u) = q.evalVec u := by
    have hp : p.evalVec u = H.projMap (q.evalVec u) := by
      simp [p, AffineFlatParam.evalVec_apply, map_add, map_sum, map_smul]
    rw [hp, H.embed_projMap (AffineHyperplane.mem_points.mp (hq_mem u))]
  have hp_nd : p.IsNonDegenerate := by
    rw [AffineFlatParam.isNonDegenerate_iff] at hq ⊢
    intro c hc; apply hq c
    have h0 : H.dirMap (∑ j : Fin k, c j • p.dirs j) = 0 := by rw [hc, map_zero]
    have hdir : H.dirMap (∑ j : Fin k, c j • p.dirs j) = ∑ j : Fin k, c j • q.dirs j := by
      have h1 := hrec c; have h2 := hrec 0
      rw [AffineFlatParam.evalVec_apply, AffineFlatParam.evalVec_apply] at h1 h2
      simp only [Pi.zero_apply, zero_smul, sum_const_zero, add_zero] at h2
      rw [AffineHyperplane.embed_eq] at h1 h2
      have hsub_eq := congrArg (fun v => v - (Pi.single H.pivot H.offset + H.dirMap p.origin)) h1
      rw [← h2] at hsub_eq
      simpa [map_add, add_assoc] using hsub_eq
    exact hdir.symm.trans h0
  refine ⟨⟨p.points, ⟨p, hp_nd, rfl⟩⟩, AffineFlat.ext ?_⟩
  ext x; simp only [AffineHyperplane.mapFlat_points, mem_image, AffineFlatParam.mem_points, ← hqpts]
  exact ⟨fun ⟨_, ⟨u, rfl⟩, hx⟩ => ⟨u, by rw [← hx, hrec u]⟩,
    fun ⟨u, hu⟩ => ⟨p.evalVec u, ⟨u, rfl⟩, (hrec u).trans hu⟩⟩

/-- Canonical bijection between planes in `F ^ m` and planes in `F ^ (m + 1)` contained in `H`. -/
private noncomputable def AffineHyperplane.mapPlaneEquiv (H : AffineHyperplane F (m + 1)) :
    AffinePlane F m ≃ {Q : AffinePlane F (m + 1) // Q.points ⊆ H.points} :=
  Equiv.ofBijective (fun P => ⟨H.mapPlane P, H.mapFlat_points_subset P⟩)
    ⟨fun _ _ h => H.mapFlat_injective (congrArg Subtype.val h), fun ⟨Q, hQ⟩ => by
      obtain ⟨P, rfl⟩ := H.exists_mapFlat_of_points_subset hQ
      exact ⟨P, rfl⟩⟩

/-- Pulling back a degree-`≤ d` function on `H.mapFlat P` along `H.embed` preserves degree `≤ d`. -/
private theorem isDegLeOnFlat_mapFlat (H : AffineHyperplane F (m + 1)) {P : AffineFlat F m k}
    {h : (Fin (m + 1) → F) → F} (hd : IsDegLeOnFlat (H.mapFlat P) d h) :
    IsDegLeOnFlat P d (fun u => h (H.embed u)) := by
  obtain ⟨q, hq, hqpts, hrm⟩ := (isDegLeOnFlat_iff _ _ _).mp hd
  let p : AffineFlatParam F m k := ⟨H.projMap q.origin, fun j => H.projMap (q.dirs j)⟩
  have hq_mem (u : Fin k → F) : q.evalVec u ∈ H.points :=
    H.mapFlat_points_subset P (hqpts ▸ AffineFlatParam.mem_points.mpr ⟨u, rfl⟩)
  have hrec (u : Fin k → F) : H.embed (p.evalVec u) = q.evalVec u := by
    have hp : p.evalVec u = H.projMap (q.evalVec u) := by
      simp [p, AffineFlatParam.evalVec_apply, map_add, map_sum, map_smul]
    rw [hp, H.embed_projMap (AffineHyperplane.mem_points.mp (hq_mem u))]
  have hp_nd : p.IsNonDegenerate := by
    rw [AffineFlatParam.isNonDegenerate_iff] at hq ⊢
    intro c hc; apply hq c
    have h1 := hrec c; have h2 := hrec 0
    rw [AffineFlatParam.evalVec_apply, AffineFlatParam.evalVec_apply] at h1 h2
    simp only [Pi.zero_apply, zero_smul, sum_const_zero, add_zero] at h2
    rw [hc, add_zero] at h1
    have hqeq : q.origin + ∑ j : Fin k, c j • q.dirs j = q.origin + 0 := by
      rw [add_zero]; exact h1.symm.trans h2
    exact add_left_cancel hqeq
  have hp_pts : p.points = P.points := by
    ext x; simp only [AffineFlatParam.mem_points]
    have hx : H.embed x ∈ P.points.image H.embed ↔ x ∈ P.points := by
      simp [mem_image, H.embed_injective.eq_iff]
    rw [← hx, ← AffineHyperplane.mapFlat_points, ← hqpts, AffineFlatParam.mem_points]
    exact ⟨fun ⟨u, hu⟩ => ⟨u, by rw [← hrec u, hu]⟩,
      fun ⟨u, hu⟩ => ⟨u, by have := congrArg H.projMap ((hrec u).trans hu); simpa using this⟩⟩
  exact (isDegLeOnFlat_iff _ _ _).mpr ⟨p, hp_nd, hp_pts, by simpa only [hrec] using hrm⟩

/-- Restrict a plane table in `F ^ (m + 1)` to a hyperplane `H`, producing a `PlaneTable F m d`. -/
noncomputable def PlaneTable.restrictHyperplane (T : PlaneTable F (m + 1) d)
    (H : AffineHyperplane F (m + 1)) : PlaneTable F m d where
  eval P u := T.eval (H.mapPlane P) (H.embed u)
  isDegLe P := isDegLeOnFlat_mapFlat H (T.isDegLe (H.mapPlane P))

/-- Defining equation for `PlaneTable.restrictHyperplane`. -/
@[simp, scoped grind =]
theorem PlaneTable.restrictHyperplane_eval (T : PlaneTable F (m + 1) d)
    (H : AffineHyperplane F (m + 1)) (P : AffinePlane F m) (u : Fin m → F) :
    (T.restrictHyperplane H).eval P u = T.eval (H.mapPlane P) (H.embed u) := by rfl

/-- Agreement with `g ∘ H.embed` in `T.restrictHyperplane H` is equivalent to agreement with `g`
on `H.mapPlane P`. -/
theorem PlaneTable.agreesWith_restrictHyperplane_iff (T : PlaneTable F (m + 1) d)
    (H : AffineHyperplane F (m + 1)) (P : AffinePlane F m) (g : (Fin (m + 1) → F) → F) :
    (T.restrictHyperplane H).AgreesWith P (fun u => g (H.embed u)) ↔
      T.AgreesWith (H.mapPlane P) g := by
  simp only [PlaneTable.agreesWith_iff, AffineHyperplane.mapFlat_points, mem_image,
    PlaneTable.restrictHyperplane_eval]
  exact ⟨fun h x ⟨u, hu, hx⟩ => hx ▸ h u hu, fun h u hu => h _ ⟨u, hu, rfl⟩⟩

/-- Consistency of `P₁, P₂` in `T.restrictHyperplane H` is equivalent to consistency of
`H.mapPlane P₁, H.mapPlane P₂` in `T`. -/
theorem PlaneTable.consistent_restrictHyperplane_iff (T : PlaneTable F (m + 1) d)
    (H : AffineHyperplane F (m + 1)) (P₁ P₂ : AffinePlane F m) :
    (T.restrictHyperplane H).Consistent P₁ P₂ ↔
      T.Consistent (H.mapPlane P₁) (H.mapPlane P₂) := by
  simp only [PlaneTable.consistent_iff, AffineHyperplane.mapFlat_points,
    ← image_inter _ _ H.embed_injective, mem_image, PlaneTable.restrictHyperplane_eval]
  exact ⟨fun h x ⟨u, hu, hx⟩ => hx ▸ h u hu, fun h u hu => h _ ⟨u, hu, rfl⟩⟩

/-- Geometric 3-dimensional affine cube in `F ^ m`. -/
abbrev AffineCube (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m : ℕ) := AffineFlat F m 3

private noncomputable def cubeMapPlane (c : AffineFlatParam F m 3) (hc : c.IsNonDegenerate)
    (P : AffinePlane F 3) : AffinePlane F m where
  points := P.points.image c.evalVec
  exists_param := by
    obtain ⟨p, hp, hpts⟩ := P.exists_param
    have hinj : Function.Injective c.dirMap := fun u v huv => c.evalVec_injective hc <| by
      simpa only [AffineFlatParam.evalVec_apply, ← AffineFlatParam.dirMap_apply] using
        congrArg (c.origin + ·) huv
    refine ⟨p.mapAffine c.origin c.dirMap, p.isNonDegenerate_mapAffine hp _ hinj, ?_⟩
    rw [p.points_mapAffine, hpts]
    exact Finset.image_congr fun u _ => by
      simp only [AffineFlatParam.evalVec_apply, AffineFlatParam.dirMap_apply]

private theorem exists_cube_param_lift (c : AffineFlatParam F m 3)
    {q : PlaneParam F m} (hq : q.IsNonDegenerate) (hsub : q.points ⊆ c.points) :
    ∃ p : PlaneParam F 3, p.IsNonDegenerate ∧
      ∀ w : Fin 2 → F, c.evalVec (p.evalVec w) = q.evalVec w := by
  have hq_mem (w : Fin 2 → F) : ∃ u : Fin 3 → F, c.evalVec u = q.evalVec w :=
    AffineFlatParam.mem_points.mp (hsub (AffineFlatParam.mem_points.mpr ⟨w, rfl⟩))
  let lift (w : Fin 2 → F) := (hq_mem w).choose
  have hlift (w : Fin 2 → F) : c.evalVec (lift w) = q.evalVec w := (hq_mem w).choose_spec
  let p : PlaneParam F 3 := ⟨lift 0, fun j => lift (Pi.single j 1) - lift 0⟩
  have h0 : c.origin + c.dirMap (lift 0) = q.origin := by
    simpa [AffineFlatParam.evalVec_apply, AffineFlatParam.dirMap_apply] using hlift 0
  have hdir (j : Fin 2) : c.dirMap (p.dirs j) = q.dirs j := by
    have h1 : c.origin + c.dirMap (lift (Pi.single j 1)) = q.origin + q.dirs j := by
      simpa [AffineFlatParam.evalVec_apply, AffineFlatParam.dirMap_apply] using
        hlift (Pi.single j 1)
    rw [map_sub]
    exact add_left_cancel (by rw [← add_sub_assoc, h1, ← h0]; abel)
  have hp_ev (w : Fin 2 → F) : c.evalVec (p.evalVec w) = q.evalVec w := by
    simp only [AffineFlatParam.evalVec_apply, ← AffineFlatParam.dirMap_apply, p,
      map_add, map_sum, map_smul, hdir, ← add_assoc, h0]
  refine ⟨p, (AffineFlatParam.isNonDegenerate_iff _).mpr fun a ha => ?_, hp_ev⟩
  refine (AffineFlatParam.isNonDegenerate_iff _).mp hq a ?_
  have := congrArg c.dirMap ha
  simpa only [map_sum, map_smul, hdir, map_zero] using this

private noncomputable def restrictCubeParam (T : PlaneTable F m d)
    (c : AffineFlatParam F m 3) (hc : c.IsNonDegenerate) : PlaneTable F 3 d where
  eval P u := T.eval (cubeMapPlane c hc P) (c.evalVec u)
  isDegLe P := by
    obtain ⟨q, hq, hqpts, hrm⟩ :=
      (isDegLeOnFlat_iff _ _ _).mp (T.isDegLe (cubeMapPlane c hc P))
    obtain ⟨p, hp_nd, hp_ev⟩ := exists_cube_param_lift c hq fun x hx => by
      obtain ⟨u, _, hu⟩ := mem_image.mp (hqpts ▸ hx)
      exact AffineFlatParam.mem_points.mpr ⟨u, hu⟩
    refine (isDegLeOnFlat_iff _ _ _).mpr ⟨p, hp_nd, ?_, by simpa only [hp_ev] using hrm⟩
    ext u
    rw [AffineFlatParam.mem_points, ← (show c.evalVec u ∈ P.points.image c.evalVec ↔ u ∈ P.points
      by simp only [mem_image, (c.evalVec_injective hc).eq_iff, exists_eq_right]),
      show P.points.image c.evalVec = q.points from hqpts.symm, AffineFlatParam.mem_points]
    exact ⟨fun ⟨w, hw⟩ => ⟨w, by rw [← hp_ev w, hw]⟩,
      fun ⟨w, hw⟩ => ⟨w, c.evalVec_injective hc ((hp_ev w).trans hw)⟩⟩

private theorem cubeMapPlane_bijective (c : AffineFlatParam F m 3) (hc : c.IsNonDegenerate) :
    Function.Injective (cubeMapPlane c hc) ∧
      ∀ Q : AffinePlane F m, Q.points ⊆ c.points →
        ∃ P : AffinePlane F 3, cubeMapPlane c hc P = Q := by
  refine ⟨fun P₁ P₂ heq => AffineFlat.ext (Finset.ext fun u => ?_), fun Q hQ => ?_⟩
  · have h1 := iff_of_eq (congrArg (c.evalVec u ∈ ·) (congrArg AffineFlat.points heq))
    simpa only [cubeMapPlane, mem_image, (c.evalVec_injective hc).eq_iff, exists_eq_right] using h1
  · obtain ⟨q, hq, hqpts⟩ := Q.exists_param
    obtain ⟨p, hp_nd, hp_ev⟩ := exists_cube_param_lift c hq (hqpts ▸ hQ)
    refine ⟨⟨p.points, ⟨p, hp_nd, rfl⟩⟩, AffineFlat.ext (Finset.ext fun x => ?_)⟩
    simp only [cubeMapPlane, mem_image, AffineFlatParam.mem_points, ← hqpts]
    exact ⟨fun ⟨_, ⟨w, rfl⟩, hx⟩ => ⟨w, (hp_ev w).symm.trans hx⟩,
      fun ⟨w, hw⟩ => ⟨p.evalVec w, ⟨w, rfl⟩, (hp_ev w).trans hw⟩⟩

/-- **3D cube-vs-plane soundness** on any geometric 3D cube `C : AffineCube F m` in `F ^ m`:
there exists a degree-`≤ d` function `g` on `C` explaining point-plane agreement inside `C` up to
`5 * ((d + 1) / |F|) ^ (1 / 4) * N_3 * q ^ 2`. -/
theorem threeDim_cubeVsPlane_soundness (T : PlaneTable F m d) (f : (Fin m → F) → F)
    (C : AffineCube F m) :
    ∃ g : (Fin m → F) → F, IsDegLeOnFlat C d g ∧
      ((∑ P ∈ univ.filter (fun P : AffinePlane F m => P.points ⊆ C.points),
          #{x ∈ P.points | T.eval P x = f x} : ℕ) : ℝ) ≤
        (#{P : AffinePlane F m | P.points ⊆ C.points ∧ T.AgreesWith P g} : ℝ) *
          (Fintype.card F : ℝ) ^ 2 +
        5 * Real.sqrt (Real.sqrt ((d + 1 : ℝ) / (Fintype.card F : ℝ))) *
          (Fintype.card (AffinePlane F 3) : ℝ) * (Fintype.card F : ℝ) ^ 2 := by
  classical
  obtain ⟨c, hc, hcpts⟩ := C.exists_param
  obtain ⟨hinj, hsurj⟩ := cubeMapPlane_bijective c hc
  let Tc := restrictCubeParam T c hc
  obtain ⟨g3, hg3_rm, hg3_bound⟩ :=
    threeDim_pointVsPlane_soundness Tc (fun u => f (c.evalVec u))
  let g : (Fin m → F) → F := Function.extend c.evalVec g3 (fun _ => 0)
  have hg_ev (u : Fin 3 → F) : g (c.evalVec u) = g3 u :=
    (c.evalVec_injective hc).extend_apply g3 (fun _ => 0) u
  have hmap_sub (P : AffinePlane F 3) : (cubeMapPlane c hc P).points ⊆ C.points := fun x hx => by
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    exact hcpts ▸ AffineFlatParam.mem_points.mpr ⟨u, rfl⟩
  have hsum_eq : (∑ P ∈ univ.filter (fun P : AffinePlane F m => P.points ⊆ C.points),
      #{x ∈ P.points | T.eval P x = f x}) =
      ∑ P : AffinePlane F 3, #{u ∈ P.points | Tc.eval P u = f (c.evalVec u)} :=
    (Finset.sum_bij (fun P _ => cubeMapPlane c hc P)
      (fun P _ => mem_filter.mpr ⟨mem_univ _, hmap_sub P⟩) (fun _ _ _ _ h => hinj h)
      (fun Q hQ => by
        obtain ⟨P, rfl⟩ := hsurj Q (hcpts ▸ (mem_filter.mp hQ).2)
        exact ⟨P, mem_univ _, rfl⟩)
      (fun P _ => by
        refine card_bij (fun u _ => c.evalVec u) (fun u hu => ?_)
          (fun _ _ _ _ h => c.evalVec_injective hc h) (fun x hx => ?_)
        · simp only [mem_filter] at hu ⊢
          exact ⟨mem_image.mpr ⟨u, hu.1, rfl⟩, hu.2⟩
        · simp only [mem_filter] at hx ⊢
          obtain ⟨u, hu, rfl⟩ := mem_image.mp hx.1
          exact ⟨u, ⟨hu, hx.2⟩, rfl⟩)).symm
  have hag_eq : #{P : AffinePlane F m | P.points ⊆ C.points ∧ T.AgreesWith P g} =
      #{P : AffinePlane F 3 | Tc.AgreesWith P g3} :=
    (card_bij (fun P _ => cubeMapPlane c hc P)
      (fun P hP => mem_filter.mpr ⟨mem_univ _, hmap_sub P, (PlaneTable.agreesWith_iff ..).mpr
        fun x hx => by
          obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
          rw [hg_ev u]
          exact (PlaneTable.agreesWith_iff ..).mp (mem_filter.mp hP).2 u hu⟩)
      (fun _ _ _ _ h => hinj h)
      (fun Q hQ => by
        obtain ⟨P, rfl⟩ := hsurj Q (hcpts ▸ (mem_filter.mp hQ).2.1)
        refine ⟨P, mem_filter.mpr ⟨mem_univ _, (PlaneTable.agreesWith_iff ..).mpr fun u hu => ?_⟩,
          rfl⟩
        simpa only [Tc, restrictCubeParam, hg_ev u] using
          (PlaneTable.agreesWith_iff ..).mp (mem_filter.mp hQ).2.2
            (c.evalVec u) (mem_image.mpr ⟨u, hu, rfl⟩))).symm
  exact ⟨g, (isDegLeOnFlat_iff _ _ _).mpr ⟨c, hc, hcpts, by simpa only [hg_ev] using hg3_rm⟩,
    by rw [hsum_eq, hag_eq]; exact hg3_bound⟩

end FlatLifting

/-! ### Plane–hyperplane counting, Schwartz–Zippel on planes, and mixing -/

section PlaneIncidence

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k m d : ℕ}

/-- Every space `F ^ (m + 2)` contains at least one affine plane. -/
theorem card_planes_pos (m : ℕ) : 0 < Fintype.card (AffinePlane F (m + 2)) := by
  let p : PlaneParam F (m + 2) := ⟨0, fun j => Pi.single ⟨j.val, by omega⟩ 1⟩
  have hp : p.IsNonDegenerate := by
    rw [AffineFlatParam.isNonDegenerate_iff]
    intro c hc; ext j; have hj := congrFun hc ⟨j.val, by omega⟩
    fin_cases j
    · simpa [p, Fin.sum_univ_two, Pi.single_apply] using hj
    · simpa [p, Fin.sum_univ_two, Pi.single_apply] using hj
  exact Fintype.card_pos_iff.mpr ⟨⟨p.points, ⟨p, hp, rfl⟩⟩⟩

/-- In `F ^ 2`, there is a unique affine plane (the whole space). -/
theorem card_plane_two_eq_one : Fintype.card (AffinePlane F 2) = 1 := by
  obtain ⟨P₀⟩ := Fintype.card_pos_iff.mp (card_planes_pos (F := F) 0)
  have huniq (P : AffinePlane F 2) : P = P₀ := by
    have hcard (Q : AffinePlane F 2) : Q.points = univ :=
      Finset.eq_univ_of_card Q.points (by simp [Q.card_points])
    exact AffineFlat.ext ((hcard P).trans (hcard P₀).symm)
  exact Fintype.card_eq_one_iff.mpr ⟨P₀, huniq⟩

/-- Characterization of hyperplanes containing a parameterized plane `p` in terms of `p.origin`
and orthogonality to `p.dirs 0` and `p.dirs 1`. -/
theorem plane_subset_hyperplane_iff_normal_mem {p : PlaneParam F m} {P : AffinePlane F m}
    (hpts : p.points = P.points) (h0 : p.dirs 0 ≠ 0) (h1 : p.dirs 1 ≠ 0)
    (H : AffineHyperplane F m) :
    P.points ⊆ H.points ↔ H.normal ⬝ᵥ p.origin = H.offset ∧
      H.normal ∈ (AffineHyperplane.ofEq h0 0).points ∩ (AffineHyperplane.ofEq h1 0).points := by
  rw [← hpts]; constructor
  · intro hsub
    have hm (u : Fin 2 → F) : H.normal ⬝ᵥ p.evalVec u = H.offset :=
      AffineHyperplane.mem_points.mp (hsub (AffineFlatParam.mem_points.mpr ⟨u, rfl⟩))
    have horg : H.normal ⬝ᵥ p.origin = H.offset := by
      simpa [AffineFlatParam.evalVec_apply, Fin.sum_univ_two] using hm 0
    have hd0 : H.normal ⬝ᵥ p.dirs 0 = 0 := by
      have := hm ![1, 0]
      simp only [AffineFlatParam.evalVec_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_smul, zero_smul, add_zero, dotProduct_add, horg] at this
      exact add_left_cancel (this.trans (add_zero _).symm)
    have hd1 : H.normal ⬝ᵥ p.dirs 1 = 0 := by
      have := hm ![0, 1]
      simp only [AffineFlatParam.evalVec_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, zero_smul, one_smul, zero_add, dotProduct_add, horg] at this
      exact add_left_cancel (this.trans (add_zero _).symm)
    exact ⟨horg, mem_inter.mpr ⟨(AffineHyperplane.mem_points_ofEq h0 0 _).mpr
      (dotProduct_comm H.normal (p.dirs 0) ▸ hd0), (AffineHyperplane.mem_points_ofEq h1 0 _).mpr
      (dotProduct_comm H.normal (p.dirs 1) ▸ hd1)⟩⟩
  · rintro ⟨horg, hmem⟩ x hx
    obtain ⟨u, rfl⟩ := AffineFlatParam.mem_points.mp hx
    have hd0 : H.normal ⬝ᵥ p.dirs 0 = 0 :=
      dotProduct_comm (p.dirs 0) H.normal ▸ (AffineHyperplane.mem_points_ofEq h0 0 _).mp
        (mem_inter.mp hmem).1
    have hd1 : H.normal ⬝ᵥ p.dirs 1 = 0 :=
      dotProduct_comm (p.dirs 1) H.normal ▸ (AffineHyperplane.mem_points_ofEq h1 0 _).mp
        (mem_inter.mp hmem).2
    rw [AffineHyperplane.mem_points, AffineFlatParam.evalVec_apply, Fin.sum_univ_two]
    simp [dotProduct_add, dotProduct_smul, horg, hd0, hd1]

/-- Counting hyperplanes whose offset is fixed by `x₀` and whose normal lies in a scalar-closed
cone `S` containing `0`: `#H * (|F| - 1) = #S - 1`. -/
theorem card_hyperplanes_normal_cone_mul (x₀ : Fin m → F) (S : Finset (Fin m → F))
    (h0 : (0 : Fin m → F) ∈ S) (hsmul : ∀ c : F, ∀ v ∈ S, c • v ∈ S)
    (P : AffineHyperplane F m → Prop) [DecidablePred P]
    (hP : ∀ H : AffineHyperplane F m, P H ↔ H.normal ⬝ᵥ x₀ = H.offset ∧ H.normal ∈ S) :
    #{H : AffineHyperplane F m | P H} * (Fintype.card F - 1) = #S - 1 := by
  have hbij : #((univ.filter P) ×ˢ ((univ : Finset F).erase 0)) = #(S.erase 0) :=
    card_bij (fun x _ => x.2 • x.1.normal)
      (fun ⟨H, c⟩ hHc => by
        simp only [mem_product, mem_filter, mem_univ, true_and, mem_erase, ne_eq,
          and_true] at hHc ⊢
        exact ⟨smul_ne_zero hHc.2 H.normal_ne_zero, hsmul c H.normal ((hP H).mp hHc.1).2⟩)
      (fun ⟨H₁', c₁⟩ h₁ ⟨H₂', c₂⟩ h₂ heq => by
        simp only [mem_product, mem_filter, mem_univ, true_and, mem_erase, ne_eq, and_true] at h₁ h₂
        have hc : c₁ = c₂ := by
          have := congrArg firstNonzero heq
          rwa [firstNonzero_smul, firstNonzero_smul, H₁'.firstNonzero_normal,
            H₂'.firstNonzero_normal, mul_one, mul_one] at this
        subst hc
        have hn : H₁'.normal = H₂'.normal := smul_right_injective _ h₁.2 heq
        have ho₁ := ((hP H₁').mp h₁.1).1; have ho₂ := ((hP H₂').mp h₂.1).1
        exact Prod.ext (AffineHyperplane.ext hn (ho₁.symm.trans (hn ▸ ho₂))) rfl)
      (fun v hv => by
        simp only [mem_erase] at hv
        let H := AffineHyperplane.ofEq hv.1 (v ⬝ᵥ x₀)
        refine ⟨(H, firstNonzero v), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩,
          mem_erase.mpr ⟨firstNonzero_eq_zero_iff.not.mpr hv.1, mem_univ _⟩⟩, ?_⟩
        · rw [hP]; refine ⟨by simp [H, normalizeVec_apply, smul_dotProduct, smul_eq_mul], ?_⟩
          simpa [H, normalizeVec_apply] using hsmul (firstNonzero v)⁻¹ v hv.2
        · simp only [H, AffineHyperplane.ofEq_normal, normalizeVec_apply]
          exact firstNonzero_smul_inv_smul)
  rw [card_product, card_erase_of_mem (mem_univ 0), card_univ, card_erase_of_mem h0] at hbij
  exact hbij

omit [Fintype F] in
/-- If `p : PlaneParam F m` is non-degenerate, its two direction vectors induce distinct
normalized linear-hyperplane normals. -/
theorem ofEq_normal_ne_of_nonDegenerate {p : PlaneParam F m} (hp : p.IsNonDegenerate)
    (h0 : p.dirs 0 ≠ 0) (h1 : p.dirs 1 ≠ 0) :
    (AffineHyperplane.ofEq h0 0).normal ≠ (AffineHyperplane.ofEq h1 0).normal := fun heq => by
  rw [AffineFlatParam.isNonDegenerate_iff] at hp
  have hnorm : normalizeVec (p.dirs 0) = normalizeVec (p.dirs 1) := by simpa using heq
  set c := firstNonzero (p.dirs 1) * (firstNonzero (p.dirs 0))⁻¹
  have hsc : p.dirs 1 = c • p.dirs 0 := by
    calc p.dirs 1 = firstNonzero (p.dirs 1) • normalizeVec (p.dirs 1) := by
          rw [normalizeVec_apply]; exact firstNonzero_smul_inv_smul.symm
      _ = firstNonzero (p.dirs 1) • normalizeVec (p.dirs 0) := by rw [hnorm]
      _ = c • p.dirs 0 := by rw [normalizeVec_apply, smul_smul]
  exact neg_ne_zero.mpr (one_ne_zero (α := F))
    (congrFun (hp ![c, -1] (by simp [Fin.sum_univ_two, hsc])) 1)

/-- Exact count of hyperplanes in `F ^ (k + 3)` containing a given affine plane `P`. -/
theorem card_hyperplanes_containing_plane_mul (P : AffinePlane F (k + 3)) :
    #{H : AffineHyperplane F (k + 3) | P.points ⊆ H.points} * (Fintype.card F - 1) =
      Fintype.card F ^ (k + 1) - 1 := by
  obtain ⟨p, hp, hpts⟩ := P.exists_param
  have hp' := (AffineFlatParam.isNonDegenerate_iff p).mp hp
  have h0 : p.dirs 0 ≠ 0 := fun h =>
    one_ne_zero (α := F) (congrFun (hp' ![1, 0] (by simp [Fin.sum_univ_two, h])) 0)
  have h1 : p.dirs 1 ≠ 0 := fun h =>
    one_ne_zero (α := F) (congrFun (hp' ![0, 1] (by simp [Fin.sum_univ_two, h])) 1)
  let H₀ := AffineHyperplane.ofEq h0 0; let H₁ := AffineHyperplane.ofEq h1 0
  have hne : H₀.normal ≠ H₁.normal := ofEq_normal_ne_of_nonDegenerate hp h0 h1
  have h0_mem : (0 : Fin (k + 3) → F) ∈ H₀.points ∩ H₁.points :=
    mem_inter.mpr ⟨(AffineHyperplane.mem_points_ofEq h0 0 _).mpr (by simp),
      (AffineHyperplane.mem_points_ofEq h1 0 _).mpr (by simp)⟩
  have hsmul (c : F) (v : Fin (k + 3) → F) (hv : v ∈ H₀.points ∩ H₁.points) :
      c • v ∈ H₀.points ∩ H₁.points := by
    rw [mem_inter, AffineHyperplane.mem_points_ofEq, AffineHyperplane.mem_points_ofEq] at hv ⊢
    rw [dotProduct_smul, dotProduct_smul, hv.1, hv.2]; exact ⟨smul_zero _, smul_zero _⟩
  rw [card_hyperplanes_normal_cone_mul p.origin (H₀.points ∩ H₁.points) h0_mem hsmul _
      (plane_subset_hyperplane_iff_normal_mem hpts h0 h1),
    H₀.card_inter_of_normal_ne hne]

/-- Double-counting identity averaging any plane weight `w : AffinePlane F (k + 4) → ℕ` over all
hyperplanes `H` in `F ^ (k + 4)`. -/
theorem sum_planes_over_hyperplanes (w : AffinePlane F (k + 4) → ℕ) :
    (∑ Q : AffinePlane F (k + 4), w Q) * (Fintype.card F ^ (k + 2) - 1) =
      (∑ H : AffineHyperplane F (k + 4), ∑ P : AffinePlane F (k + 3), w (H.mapPlane P)) *
        (Fintype.card F - 1) := by
  have hH (H : AffineHyperplane F (k + 4)) :
      ∑ P : AffinePlane F (k + 3), w (H.mapPlane P) =
        ∑ Q ∈ univ.filter (fun Q : AffinePlane F (k + 4) => Q.points ⊆ H.points), w Q :=
    Finset.sum_bij (fun P _ => H.mapPlane P)
      (fun P _ => mem_filter.mpr ⟨mem_univ _, H.mapFlat_points_subset P⟩)
      (fun _ _ _ _ heq => H.mapFlat_injective heq)
      (fun Q hQ => by
        obtain ⟨P, rfl⟩ := H.exists_mapFlat_of_points_subset (mem_filter.mp hQ).2
        exact ⟨P, mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hsw : ∑ H : AffineHyperplane F (k + 4),
      ∑ Q ∈ univ.filter (fun Q : AffinePlane F (k + 4) => Q.points ⊆ H.points), w Q =
      ∑ Q : AffinePlane F (k + 4),
        #{H : AffineHyperplane F (k + 4) | Q.points ⊆ H.points} * w Q := by
    simp only [sum_filter]
    rw [sum_comm]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul]
  simp_rw [hH, hsw, sum_mul]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [mul_right_comm _ (w Q), card_hyperplanes_containing_plane_mul Q, mul_comm]

/-- Exact recursion between plane counts in dimensions `k + 3` and `k + 4`. -/
theorem card_planes_mul_hyp_eq (k : ℕ) :
    Fintype.card (AffinePlane F (k + 4)) * (Fintype.card F ^ (k + 2) - 1) =
      Fintype.card F * (Fintype.card F ^ (k + 4) - 1) * Fintype.card (AffinePlane F (k + 3)) := by
  have h1 := sum_planes_over_hyperplanes (F := F) (k := k) (fun _ => 1)
  simp only [sum_const, card_univ, smul_eq_mul, mul_one] at h1
  rw [h1, mul_right_comm, card_affineHyperplane_mul]

/-- Rescale a hyperplane-averaged bound on any plane weight `w : AffinePlane F (k + 4) → ℕ`
back to a global bound over `AffinePlane F (k + 4)`. -/
theorem sum_planes_le_of_sum_hyperplanes_le (w : AffinePlane F (k + 4) → ℕ) {c : ℝ}
    (hsum : ((∑ H : AffineHyperplane F (k + 4),
        ∑ P : AffinePlane F (k + 3), w (H.mapPlane P) : ℕ) : ℝ) ≤
      c * ((Fintype.card (AffineHyperplane F (k + 4)) : ℝ) *
        (Fintype.card (AffinePlane F (k + 3)) : ℝ))) :
    ((∑ Q : AffinePlane F (k + 4), w Q : ℕ) : ℝ) ≤
      c * (Fintype.card (AffinePlane F (k + 4)) : ℝ) := by
  set q := Fintype.card F
  have hq1 : 1 < q := Fintype.one_lt_card
  have hdc_r : ((∑ Q : AffinePlane F (k + 4), w Q : ℕ) : ℝ) * ((q ^ (k + 2) - 1 : ℕ) : ℝ) =
      ((∑ H : AffineHyperplane F (k + 4),
        ∑ P : AffinePlane F (k + 3), w (H.mapPlane P) : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ) := by
    exact_mod_cast sum_planes_over_hyperplanes w
  have hP_rel : (Fintype.card (AffinePlane F (k + 4)) : ℝ) * ((q ^ (k + 2) - 1 : ℕ) : ℝ) =
      ((Fintype.card (AffineHyperplane F (k + 4)) : ℝ) *
        (Fintype.card (AffinePlane F (k + 3)) : ℝ)) * ((q - 1 : ℕ) : ℝ) := by
    have hnat : Fintype.card (AffinePlane F (k + 4)) * (q ^ (k + 2) - 1) =
        (Fintype.card (AffineHyperplane F (k + 4)) * Fintype.card (AffinePlane F (k + 3))) *
          (q - 1) := by
      rw [card_planes_mul_hyp_eq k, ← card_affineHyperplane_mul]
      ring
    exact_mod_cast hnat
  have hpos_m : (0 : ℝ) < ((q ^ (k + 2) - 1 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt (one_lt_pow₀ hq1 (by omega)))
  rw [← mul_le_mul_iff_left₀ hpos_m]
  calc ((∑ Q : AffinePlane F (k + 4), w Q : ℕ) : ℝ) * ((q ^ (k + 2) - 1 : ℕ) : ℝ)
      = _ := hdc_r
    _ ≤ c * ((Fintype.card (AffineHyperplane F (k + 4)) : ℝ) *
          (Fintype.card (AffinePlane F (k + 3)) : ℝ)) * ((q - 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg _)
    _ = c * (Fintype.card (AffinePlane F (k + 4)) : ℝ) * ((q ^ (k + 2) - 1 : ℕ) : ℝ) := by
        rw [mul_assoc, ← hP_rel, mul_assoc]

/-- Lower bound `|F| * P_{k + 4} ≤ N_{k + 4} * P_{k + 3}`. -/
theorem card_mul_planes_le (k : ℕ) :
    Fintype.card F * Fintype.card (AffinePlane F (k + 4)) ≤
      Fintype.card (AffineHyperplane F (k + 4)) * Fintype.card (AffinePlane F (k + 3)) := by
  set q := Fintype.card F
  have hq1 : 1 < q := Fintype.one_lt_card
  have hq2 : q * (q - 1) ≤ q ^ (k + 2) - 1 := by
    have hpow : q ^ 2 ≤ q ^ (k + 2) := Nat.pow_le_pow_right Fintype.card_pos (Nat.le_add_left 2 k)
    zify [hq1.le, one_le_pow₀ hq1.le] at hpow ⊢
    nlinarith
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.sub_pos_of_lt hq1)
  calc (q * Fintype.card (AffinePlane F (k + 4))) * (q - 1)
      = Fintype.card (AffinePlane F (k + 4)) * (q * (q - 1)) := by ring
    _ ≤ Fintype.card (AffinePlane F (k + 4)) * (q ^ (k + 2) - 1) := Nat.mul_le_mul_left _ hq2
    _ = q * (q ^ (k + 4) - 1) * Fintype.card (AffinePlane F (k + 3)) := card_planes_mul_hyp_eq k
    _ = (Fintype.card (AffineHyperplane F (k + 4)) * Fintype.card (AffinePlane F (k + 3))) *
          (q - 1) := by rw [← card_affineHyperplane_mul]; ring

/-- Number of affine planes in `F ^ (m + 2)` passing through a given point `x`. -/
theorem card_planes_through_point_mul (x : Fin (m + 2) → F) :
    #{P : AffinePlane F (m + 2) | x ∈ P.points} * Fintype.card F ^ m =
      Fintype.card (AffinePlane F (m + 2)) := by
  set q := Fintype.card F
  have hconst (y : Fin (m + 2) → F) :
      #{P : AffinePlane F (m + 2) | y ∈ P.points} =
        #{P : AffinePlane F (m + 2) | x ∈ P.points} := by
    let shift (v : Fin (m + 2) → F) (P : AffinePlane F (m + 2)) : AffinePlane F (m + 2) :=
      ⟨P.points.image (fun z => v + z), by
        obtain ⟨p, hp, hpts⟩ := P.exists_param
        exact ⟨p.mapAffine v LinearMap.id, p.isNonDegenerate_mapAffine hp v Function.injective_id,
          by rw [p.points_mapAffine, hpts]; rfl⟩⟩
    have hshift_inv (v w : Fin (m + 2) → F) (hvw : v + w = 0) (P : AffinePlane F (m + 2)) :
        shift v (shift w P) = P := AffineFlat.ext <| by
      ext z
      simp only [shift, mem_image]
      exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, hz⟩ => by
          rw [← add_assoc, hvw, zero_add] at hz
          exact hz ▸ hu,
        fun hz => ⟨w + z, ⟨z, hz, rfl⟩, by rw [← add_assoc, hvw, zero_add]⟩⟩
    refine card_nbij' (shift (x - y)) (shift (y - x))
      (fun P hP => by
        simp only [mem_coe, mem_filter, mem_univ, true_and, shift, mem_image] at hP ⊢
        exact ⟨y, hP, sub_add_cancel x y⟩)
      (fun P hP => by
        simp only [mem_coe, mem_filter, mem_univ, true_and, shift, mem_image] at hP ⊢
        exact ⟨x, hP, sub_add_cancel y x⟩)
      (fun P _ => hshift_inv (y - x) (x - y) (by abel) P)
      (fun P _ => hshift_inv (x - y) (y - x) (by abel) P)
  have hdc : ∑ P : AffinePlane F (m + 2), #P.points =
      ∑ y : Fin (m + 2) → F, #{P : AffinePlane F (m + 2) | y ∈ P.points} := by
    calc ∑ P : AffinePlane F (m + 2), #P.points
        = ∑ P : AffinePlane F (m + 2), ∑ y : Fin (m + 2) → F, if y ∈ P.points then 1 else 0 :=
          Finset.sum_congr rfl fun P _ => by
            rw [← card_filter]
            refine congrArg card ?_
            ext y
            simp
      _ = ∑ y : Fin (m + 2) → F, #{P : AffinePlane F (m + 2) | y ∈ P.points} := by
          rw [sum_comm]
          simp only [card_filter]
  simp only [AffineFlat.card_points, sum_const, card_univ, smul_eq_mul, hconst,
    Fintype.card_fun, Fintype.card_fin] at hdc
  refine Nat.eq_of_mul_eq_mul_right (pow_pos (Fintype.card_pos (α := F)) 2) ?_
  calc (#{P : AffinePlane F (m + 2) | x ∈ P.points} * q ^ m) * q ^ 2
      = q ^ (m + 2) * #{P : AffinePlane F (m + 2) | x ∈ P.points} := by
          rw [pow_add]
          ring
    _ = Fintype.card (AffinePlane F (m + 2)) * q ^ 2 := hdc.symm

/-- Two distinct codewords in `reedMuller F (m + 2) d` agree on at most `(d / |F|) * P_{m + 2}`
affine planes. -/
theorem card_planes_eqOn_le {g₁ g₂ : (Fin (m + 2) → F) → F}
    (hg₁ : g₁ ∈ reedMuller F (m + 2) d) (hg₂ : g₂ ∈ reedMuller F (m + 2) d) (hne : g₁ ≠ g₂) :
    Fintype.card F * #{P : AffinePlane F (m + 2) | ∀ x ∈ P.points, g₁ x = g₂ x} ≤
      d * Fintype.card (AffinePlane F (m + 2)) := by
  set q := Fintype.card F
  let S := univ.filter fun P : AffinePlane F (m + 2) => ∀ x ∈ P.points, g₁ x = g₂ x
  let A := univ.filter fun x : Fin (m + 2) → F => g₁ x = g₂ x
  have hdc : #S * q ^ 2 * q ^ m ≤ #A * Fintype.card (AffinePlane F (m + 2)) := by
    have h1 : #S * q ^ 2 = ∑ x ∈ A, #{P ∈ S | x ∈ P.points} := by
      calc #S * q ^ 2 = ∑ P ∈ S, #(A ∩ P.points) := by
            rw [← smul_eq_mul, ← sum_const]
            refine Finset.sum_congr rfl fun P hP => ?_
            rw [inter_eq_right.mpr fun x hx =>
              mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hP).2 x hx⟩, P.card_points]
        _ = ∑ P ∈ S, ∑ x ∈ A, if x ∈ P.points then 1 else 0 := Finset.sum_congr rfl fun P _ => by
            rw [← card_filter]; exact congrArg card (by ext x; simp)
        _ = ∑ x ∈ A, #{P ∈ S | x ∈ P.points} := by rw [sum_comm]; simp only [card_filter]
    rw [h1, sum_mul]
    refine (Finset.sum_le_sum fun x _ => (Nat.mul_le_mul_right (q ^ m)
      (card_le_card fun P hP => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hP).2⟩)).trans
      (card_planes_through_point_mul x).le).trans (by rw [sum_const, smul_eq_mul])
  have hA : #A ≤ d * q ^ (m + 1) := card_reedMuller_eq_le (n := m + 1) hg₁ hg₂ hne
  have hmul : (q * #S) * q ^ (m + 1) ≤
      (d * Fintype.card (AffinePlane F (m + 2))) * q ^ (m + 1) := by
    calc (q * #S) * q ^ (m + 1) = #S * q ^ 2 * q ^ m := by rw [pow_succ, pow_two]; ring
      _ ≤ #A * Fintype.card (AffinePlane F (m + 2)) := hdc
      _ ≤ (d * q ^ (m + 1)) * Fintype.card (AffinePlane F (m + 2)) := Nat.mul_le_mul_right _ hA
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos Fintype.card_pos _)

private theorem card_planes_in_interHyperplane_eq {H₁ H₂ : AffineHyperplane F (k + 4)}
    (hne : H₁.normal ≠ H₂.normal) :
    #{Q : AffinePlane F (k + 4) | Q.points ⊆ H₁.points ∩ H₂.points} =
      Fintype.card (AffinePlane F (k + 2)) := by
  let K := H₁.interHyperplane hne
  symm; rw [← card_univ]
  refine card_bij (fun R _ => H₁.mapPlane (K.mapPlane R)) (fun R _ => ?_)
    (fun R₁ _ R₂ _ heq => K.mapFlat_injective (H₁.mapFlat_injective heq)) (fun Q hQ => ?_)
  · simp only [mem_filter, mem_univ, true_and]
    intro x hx; obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    exact mem_inter.mpr ⟨H₁.embed_mem_points u,
      (H₁.embed_mem_iff_mem_interHyperplane hne u).mpr (K.mapFlat_points_subset R hu)⟩
  · have hQsub := (mem_filter.mp hQ).2
    obtain ⟨P, rfl⟩ := H₁.exists_mapFlat_of_points_subset (hQsub.trans inter_subset_left)
    have hPsub : P.points ⊆ K.points := fun u hu =>
      (H₁.embed_mem_iff_mem_interHyperplane hne u).mp
        ((hQsub.trans inter_subset_right) (mem_image.mpr ⟨u, hu, rfl⟩))
    obtain ⟨R, rfl⟩ := K.exists_mapFlat_of_points_subset hPsub
    exact ⟨R, mem_univ _, rfl⟩

private theorem card_planes_agree_in_interHyperplane_le {H₁ H₂ : AffineHyperplane F (k + 4)}
    (hne : H₁.normal ≠ H₂.normal) {h₁ h₂ : (Fin (k + 4) → F) → F}
    (hd₁ : IsDegLeOnHyperplane H₁ d h₁) (hd₂ : IsDegLeOnHyperplane H₂ d h₂)
    (hdis : ∃ x ∈ H₁.points ∩ H₂.points, h₁ x ≠ h₂ x) :
    Fintype.card F * #{Q : AffinePlane F (k + 4) |
        Q.points ⊆ H₁.points ∩ H₂.points ∧ ∀ x ∈ Q.points, h₁ x = h₂ x} ≤
      d * Fintype.card (AffinePlane F (k + 2)) := by
  let K := H₁.interHyperplane hne
  let g₁ (u : Fin (k + 2) → F) : F := h₁ (H₁.embed (K.embed u))
  let g₂ (u : Fin (k + 2) → F) : F := h₂ (H₁.embed (K.embed u))
  obtain ⟨x₀, hx₀, hx₀_ne⟩ := hdis
  have hne_g : g₁ ≠ g₂ := fun heq => hx₀_ne (by
    simpa only [g₁, g₂, K, H₁.embed_interHyperplane_projMap hne hx₀] using
      congrFun heq (K.projMap (H₁.projMap x₀)))
  have hbij : #{Q : AffinePlane F (k + 4) |
        Q.points ⊆ H₁.points ∩ H₂.points ∧ ∀ x ∈ Q.points, h₁ x = h₂ x} =
      #{R : AffinePlane F (k + 2) | ∀ u ∈ R.points, g₁ u = g₂ u} := by
    symm
    refine card_bij (fun R _ => H₁.mapPlane (K.mapPlane R)) (fun R hR => ?_)
      (fun R₁ _ R₂ _ heq => K.mapFlat_injective (H₁.mapFlat_injective heq)) (fun Q hQ => ?_)
    · simp only [mem_filter, mem_univ, true_and] at hR ⊢
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
        exact mem_inter.mpr ⟨H₁.embed_mem_points u,
          (H₁.embed_mem_iff_mem_interHyperplane hne u).mpr (K.mapFlat_points_subset R hu)⟩
      · obtain ⟨v, hv, rfl⟩ := mem_image.mp hx; obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
        exact hR u hu
    · rcases (mem_filter.mp hQ).2 with ⟨hQsub, hQag⟩
      obtain ⟨P, rfl⟩ := H₁.exists_mapFlat_of_points_subset (hQsub.trans inter_subset_left)
      have hPsub : P.points ⊆ K.points := fun u hu =>
        (H₁.embed_mem_iff_mem_interHyperplane hne u).mp
          ((hQsub.trans inter_subset_right) (mem_image.mpr ⟨u, hu, rfl⟩))
      obtain ⟨R, rfl⟩ := K.exists_mapFlat_of_points_subset hPsub
      refine ⟨R, mem_filter.mpr ⟨mem_univ _, fun u hu => hQag _
        (mem_image.mpr ⟨K.embed u, mem_image.mpr ⟨u, hu, rfl⟩, rfl⟩)⟩, rfl⟩
  rw [hbij]
  exact card_planes_eqOn_le (reedMuller_on_interHyperplane hne hd₁)
    (reedMuller_on_interHyperplane_right hne hd₂) hne_g

/-- Unified all-pairs bound on common planes in `H₁ ∩ H₂` where degree-`≤ d` hyperplane functions
`h₁, h₂` agree: at most `P_{k+3}` if `H₁ = H₂`, `P_{k+2}` if `h₁ = h₂` on `H₁ ∩ H₂`, and
`(d / |F|) * P_{k+2}` otherwise. -/
theorem card_planes_in_inter_agree_mul_le
    {h₁ h₂ : (Fin (k + 4) → F) → F} {H₁ H₂ : AffineHyperplane F (k + 4)}
    (hd₁ : IsDegLeOnHyperplane H₁ d h₁) (hd₂ : IsDegLeOnHyperplane H₂ d h₂) :
    #{Q : AffinePlane F (k + 4) | Q.points ⊆ H₁.points ∩ H₂.points ∧
        ∀ x ∈ Q.points, h₁ x = h₂ x} * Fintype.card F ≤
      (if H₁ = H₂ then Fintype.card (AffinePlane F (k + 3)) * Fintype.card F else 0) +
      (if ∀ x ∈ H₁.points ∩ H₂.points, h₁ x = h₂ x then
        Fintype.card (AffinePlane F (k + 2)) * Fintype.card F else 0) +
      d * Fintype.card (AffinePlane F (k + 2)) := by
  classical
  by_cases heq : H₁ = H₂
  · subst heq
    simp only [inter_self, ite_true]
    exact (Nat.mul_le_mul_right _ ((card_le_card fun Q hQ => mem_filter.mpr
      ⟨mem_univ _, (mem_filter.mp hQ).2.1⟩).trans ((Fintype.card_subtype
      fun Q : AffinePlane F (k + 4) => Q.points ⊆ H₁.points).symm ▸
      (Fintype.card_congr H₁.mapPlaneEquiv).symm.le))).trans (by omega)
  · simp only [heq, ite_false, zero_add]
    by_cases hn : H₁.normal = H₂.normal
    · rw [Finset.disjoint_iff_inter_eq_empty.mp (H₁.disjoint_of_normal_eq hn heq),
        show (univ.filter fun Q : AffinePlane F (k + 4) => Q.points ⊆ ∅ ∧
            ∀ x ∈ Q.points, h₁ x = h₂ x) = ∅ from eq_empty_iff_forall_notMem.mpr fun Q hQ =>
          (pow_pos (Fintype.card_pos (α := F)) 2).ne'
            (Q.card_points.symm.trans (card_eq_zero.mpr (subset_empty.mp (mem_filter.mp hQ).2.1)))]
      simp
    · by_cases hcon : ∀ x ∈ H₁.points ∩ H₂.points, h₁ x = h₂ x
      · rw [ite_eq_left_iff.mpr fun h => (h hcon).elim]
        exact (Nat.mul_le_mul_right _ ((card_le_card fun Q hQ => mem_filter.mpr
          ⟨mem_univ _, (mem_filter.mp hQ).2.1⟩).trans
          (card_planes_in_interHyperplane_eq hn).le)).trans (Nat.le_add_right _ _)
      · rw [ite_eq_right_iff.mpr fun h => (hcon h).elim, zero_add, mul_comm]
        exact card_planes_agree_in_interHyperplane_le hn hd₁ hd₂ (by
          push Not at hcon
          exact hcon)

private theorem planeHyperplane_ratio_zero :
    Fintype.card (AffinePlane F 4) ≤ Fintype.card (AffinePlane F 3) ^ 2 := by
  set q := Fintype.card F
  have hq1 : 1 < q := Fintype.one_lt_card
  have hP3 : Fintype.card (AffinePlane F 3) * (q - 1) = q * (q ^ 3 - 1) := by
    rw [Fintype.card_congr affinePlaneThreeEquivHyperplane, card_affineHyperplane_mul]
  have hP4 := card_planes_mul_hyp_eq (F := F) 0
  have hmul : Fintype.card (AffinePlane F 4) * ((q ^ 2 - 1) * (q - 1)) ≤
      Fintype.card (AffinePlane F 3) ^ 2 * ((q ^ 2 - 1) * (q - 1)) := by
    have h1 : Fintype.card (AffinePlane F 4) * ((q ^ 2 - 1) * (q - 1)) =
        q * (q ^ 4 - 1) * (q - 1) * Fintype.card (AffinePlane F 3) := by
      calc _ = Fintype.card (AffinePlane F 4) * (q ^ 2 - 1) * (q - 1) := by ring
        _ = q * (q ^ 4 - 1) * Fintype.card (AffinePlane F 3) * (q - 1) := by rw [hP4]
        _ = _ := by ring
    have h2 : Fintype.card (AffinePlane F 3) ^ 2 * ((q ^ 2 - 1) * (q - 1)) =
        q * (q ^ 3 - 1) * (q ^ 2 - 1) * Fintype.card (AffinePlane F 3) := by
      calc _ = (Fintype.card (AffinePlane F 3) * (q - 1)) * (q ^ 2 - 1) *
            Fintype.card (AffinePlane F 3) := by ring
        _ = _ := by rw [hP3]
    rw [h1, h2]
    refine Nat.mul_le_mul_right _ ?_
    zify [hq1.le, one_le_pow₀ hq1.le]
    nlinarith [mul_nonneg (sq_nonneg (q : ℤ)) (show (0 : ℤ) ≤ (q : ℤ) ^ 2 - 1 by nlinarith)]
  exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos
    (Nat.sub_pos_of_lt (one_lt_pow₀ hq1 (by norm_num))) (Nat.sub_pos_of_lt hq1))

/-- Log-concavity of plane counts: `P_{k + 2} * P_{k + 4} ≤ P_{k + 3} ^ 2`. -/
theorem planeHyperplane_ratio_le (k : ℕ) :
    Fintype.card (AffinePlane F (k + 2)) * Fintype.card (AffinePlane F (k + 4)) ≤
      Fintype.card (AffinePlane F (k + 3)) ^ 2 := by
  set q := Fintype.card F
  have hq1 : 1 < q := Fintype.one_lt_card
  cases k with
  | zero =>
    rw [card_plane_two_eq_one, one_mul]
    exact planeHyperplane_ratio_zero
  | succ j =>
    have h4 := card_planes_mul_hyp_eq (F := F) (j + 1)
    have h3 := card_planes_mul_hyp_eq (F := F) j
    have hpos : 0 < q * (q ^ (j + 4) - 1) * (q ^ (j + 3) - 1) :=
      Nat.mul_pos (Nat.mul_pos Fintype.card_pos (Nat.sub_pos_of_lt (one_lt_pow₀ hq1 (by omega))))
        (Nat.sub_pos_of_lt (one_lt_pow₀ hq1 (by omega)))
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    have hlhs : Fintype.card (AffinePlane F (j + 3)) * Fintype.card (AffinePlane F (j + 5)) *
        (q * (q ^ (j + 4) - 1) * (q ^ (j + 3) - 1)) =
        q * (q ^ (j + 2) - 1) * (q ^ (j + 5) - 1) * Fintype.card (AffinePlane F (j + 4)) ^ 2 := by
      calc _ = (q * (q ^ (j + 4) - 1) * Fintype.card (AffinePlane F (j + 3))) *
            (Fintype.card (AffinePlane F (j + 5)) * (q ^ (j + 3) - 1)) := by ring
        _ = (Fintype.card (AffinePlane F (j + 4)) * (q ^ (j + 2) - 1)) *
            (q * (q ^ (j + 5) - 1) * Fintype.card (AffinePlane F (j + 4))) := by rw [← h3, h4]
        _ = _ := by ring
    have hrhs : Fintype.card (AffinePlane F (j + 4)) ^ 2 *
        (q * (q ^ (j + 4) - 1) * (q ^ (j + 3) - 1)) =
        q * (q ^ (j + 3) - 1) * (q ^ (j + 4) - 1) * Fintype.card (AffinePlane F (j + 4)) ^ 2 := by
      ring
    rw [hlhs, hrhs]
    refine Nat.mul_le_mul_right _ ?_
    have hpow : q ^ (j + 2) * q ^ (j + 5) = q ^ (j + 3) * q ^ (j + 4) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have hsum : q ^ (j + 3) + q ^ (j + 4) ≤ q ^ (j + 2) + q ^ (j + 5) := by
      zify [hq1.le]
      have hp3 : (q : ℤ) ^ (j + 3) = (q : ℤ) ^ (j + 2) * q := pow_succ _ _
      have hp4 : (q : ℤ) ^ (j + 4) = (q : ℤ) ^ (j + 2) * q ^ 2 := by rw [← pow_add]
      have hp5 : (q : ℤ) ^ (j + 5) = (q : ℤ) ^ (j + 2) * q ^ 3 := by rw [← pow_add]
      rw [hp3, hp4, hp5]
      have hfac : (q : ℤ) ^ (j + 2) + (q : ℤ) ^ (j + 2) * q ^ 3 -
          ((q : ℤ) ^ (j + 2) * q + (q : ℤ) ^ (j + 2) * q ^ 2) =
          (q : ℤ) ^ (j + 2) * ((q : ℤ) - 1) * ((q : ℤ) ^ 2 - 1) := by ring
      have hnn : (0 : ℤ) ≤ (q : ℤ) ^ (j + 2) * ((q : ℤ) - 1) * ((q : ℤ) ^ 2 - 1) :=
        mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by nlinarith)
      linarith
    zify [hq1.le, one_le_pow₀ hq1.le] at hpow hsum ⊢
    nlinarith [show (0 : ℤ) ≤ q by linarith]

private theorem sum_plane_deg_sq_le (S : Finset (AffineHyperplane F (k + 4))) :
    ∑ P : AffinePlane F (k + 4), #{H ∈ S | P.points ⊆ H.points} ^ 2 ≤
      #S * Fintype.card (AffinePlane F (k + 3)) +
        #S ^ 2 * Fintype.card (AffinePlane F (k + 2)) := by
  have hsq : ∑ P : AffinePlane F (k + 4), #{H ∈ S | P.points ⊆ H.points} ^ 2 =
      ∑ H₁ ∈ S, ∑ H₂ ∈ S, #{P : AffinePlane F (k + 4) | P.points ⊆ H₁.points ∩ H₂.points} := by
    simp_rw [sq, card_filter, sum_mul, mul_sum, ite_mul, one_mul, zero_mul]
    rw [sum_comm]
    refine Finset.sum_congr rfl fun H₁ _ => ?_
    rw [sum_comm]
    exact Finset.sum_congr rfl fun H₂ _ => by
      simp only [← ite_and, ← card_filter, subset_inter_iff]
  rw [hsq]
  have hpair (H₁ H₂ : AffineHyperplane F (k + 4)) :
      #{P : AffinePlane F (k + 4) | P.points ⊆ H₁.points ∩ H₂.points} ≤
        (if H₁ = H₂ then Fintype.card (AffinePlane F (k + 3)) else 0) +
          Fintype.card (AffinePlane F (k + 2)) := by
    by_cases heq : H₁ = H₂
    · subst heq
      simp only [ite_true, inter_self]
      rw [← Fintype.card_subtype, ← Fintype.card_congr H₁.mapPlaneEquiv]
      exact Nat.le_add_right _ _
    · by_cases hn : H₁.normal = H₂.normal
      · simp only [heq, ite_false, zero_add,
          Finset.disjoint_iff_inter_eq_empty.mp (H₁.disjoint_of_normal_eq hn heq)]
        have h0 : ∀ P : AffinePlane F (k + 4), ¬ P.points ⊆ ∅ := fun P h =>
          (pow_pos Fintype.card_pos 2).ne' (P.card_points ▸ card_eq_zero.mpr (subset_empty.mp h))
        simp [h0]
      · simp only [heq, ite_false, zero_add]
        exact (card_planes_in_interHyperplane_eq hn).le
  refine (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hpair _ _).trans ?_
  simp only [sum_add_distrib, sum_const, smul_eq_mul, sum_ite_eq, sq]
  rw [Finset.sum_congr rfl fun _ h₁ => ite_eq_left_iff.mpr fun h => (h h₁).elim, sum_const,
    smul_eq_mul, mul_assoc]

/-- **Plane-hyperplane mixing.** For any plane set `C ⊆ AffinePlane F (k + 4)` and hyperplane set
`S ⊆ AffineHyperplane F (k + 4)`,
`(e(C, S) * P_{k + 4} - #C * #S * P_{k + 3}) ^ 2 ≤ #C * #S * P_{k + 3} * P_{k + 4} ^ 2`. -/
theorem planeHyperplane_mixing (C : Finset (AffinePlane F (k + 4)))
    (S : Finset (AffineHyperplane F (k + 4))) :
    let P3 := Fintype.card (AffinePlane F (k + 3))
    let P4 := Fintype.card (AffinePlane F (k + 4))
    (((∑ H ∈ S, #{P ∈ C | P.points ⊆ H.points} : ℕ) : ℝ) * (P4 : ℝ) -
        (#C : ℝ) * (#S : ℝ) * (P3 : ℝ)) ^ 2 ≤
      (#C : ℝ) * (#S : ℝ) * (P3 : ℝ) * (P4 : ℝ) ^ 2 := by
  intro P3 P4
  set P2 := Fintype.card (AffinePlane F (k + 2))
  let deg (P : AffinePlane F (k + 4)) : ℕ := #{H ∈ S | P.points ⊆ H.points}
  have hS1 : (∑ P : AffinePlane F (k + 4), (deg P : ℝ)) = (#S : ℝ) * (P3 : ℝ) := by
    exact_mod_cast (show ∑ P : AffinePlane F (k + 4), deg P = #S * P3 by
      simp only [deg, card_filter]
      rw [sum_comm, Finset.sum_congr rfl fun H _ => by
        rw [← card_filter, ← Fintype.card_subtype, ← Fintype.card_congr H.mapPlaneEquiv],
        sum_const, smul_eq_mul])
  have hS2 : (∑ P : AffinePlane F (k + 4), (deg P : ℝ) ^ 2) ≤
      (#S : ℝ) * (P3 : ℝ) + (#S : ℝ) ^ 2 * (P2 : ℝ) := by
    exact_mod_cast sum_plane_deg_sq_le S
  have hratio : (P2 : ℝ) * (P4 : ℝ) ≤ (P3 : ℝ) ^ 2 := by exact_mod_cast planeHyperplane_ratio_le k
  have hvar : ∑ P : AffinePlane F (k + 4), ((deg P : ℝ) * P4 - (#S : ℝ) * P3) ^ 2 ≤
      (#S : ℝ) * (P3 : ℝ) * (P4 : ℝ) ^ 2 := by
    have hcard : (#(univ : Finset (AffinePlane F (k + 4))) : ℝ) = (P4 : ℝ) := by simp [P4]
    have hpt (P : AffinePlane F (k + 4)) : ((deg P : ℝ) * P4 - (#S : ℝ) * P3) ^ 2 =
        (P4 : ℝ) ^ 2 * (deg P : ℝ) ^ 2 - (2 * (P4 : ℝ) * (#S : ℝ) * (P3 : ℝ)) * (deg P : ℝ) +
          ((#S : ℝ) * (P3 : ℝ)) ^ 2 := by ring
    simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hcard, hS1]
    have hm1 := mul_le_mul_of_nonneg_left hS2 (sq_nonneg (P4 : ℝ))
    have hm2 := mul_le_mul_of_nonneg_left hratio
      (show (0 : ℝ) ≤ (#S : ℝ) ^ 2 * (P4 : ℝ) by positivity)
    linarith [show (P4 : ℝ) ^ 2 * ((#S : ℝ) * (P3 : ℝ) + (#S : ℝ) ^ 2 * (P2 : ℝ)) -
        2 * (P4 : ℝ) * (#S : ℝ) * (P3 : ℝ) * ((#S : ℝ) * (P3 : ℝ)) +
        (P4 : ℝ) * ((#S : ℝ) * (P3 : ℝ)) ^ 2 =
        (#S : ℝ) * (P3 : ℝ) * (P4 : ℝ) ^ 2 + (#S : ℝ) ^ 2 * (P4 : ℝ) * ((P2 : ℝ) * (P4 : ℝ) -
          (P3 : ℝ) ^ 2) by ring]
  have hcs : (∑ P ∈ C, ((deg P : ℝ) * P4 - (#S : ℝ) * P3)) ^ 2 ≤
      (#C : ℝ) * ∑ P ∈ C, ((deg P : ℝ) * P4 - (#S : ℝ) * P3) ^ 2 := sq_sum_le_card_mul_sum_sq
  have hlhs : ∑ P ∈ C, ((deg P : ℝ) * P4 - (#S : ℝ) * P3) =
      ((∑ H ∈ S, #{P ∈ C | P.points ⊆ H.points} : ℕ) : ℝ) * P4 - (#C : ℝ) * (#S : ℝ) * P3 := by
    have hdc : ∑ P ∈ C, deg P = ∑ H ∈ S, #{P ∈ C | P.points ⊆ H.points} := by
      simp only [deg, card_filter]
      exact sum_comm
    rw [sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul, ← Nat.cast_sum, hdc]
    ring
  rw [← hlhs]
  have hstep := mul_le_mul_of_nonneg_left
    ((sum_le_univ_sum_of_nonneg (s := C) fun P => sq_nonneg _).trans hvar) (Nat.cast_nonneg (#C))
  linarith [hcs, hstep, show (#C : ℝ) * ((#S : ℝ) * (P3 : ℝ) * (P4 : ℝ) ^ 2) =
    (#C : ℝ) * (#S : ℝ) * (P3 : ℝ) * (P4 : ℝ) ^ 2 by ring]

end PlaneIncidence

end Cslib.Code.RazSafra
