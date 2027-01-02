/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ReedMuller
public import CslibFrontier.Foundations.LinearAlgebra.KernelVector
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.Data.MvPolynomial.AffineLine
import CslibFrontier.Foundations.Data.MvPolynomial.InterpolateLast
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Affine flats, canonical hyperplanes, plane tables, and point–hyperplane mixing

Formalizes the affine-geometry, degree-`≤ d` restriction, and mixing foundations for the
Raz–Safra subconstant-error low-degree test (R. Raz and S. Safra, Proc. 29th ACM STOC 1997,
pp. 475–484, DOI 10.1145/258533.258641; D. Moshkovitz and R. Raz, J. ACM 57(5), Art. 29, 2010,
DOI 10.1145/1754399.1754402; ECCC TR08-071, Section 3.3 p. 19, Section 10.1 Theorem 18 p. 72
noting Raz–Safra [30], and Appendix B Theorem 21 pp. 134–135).

## Main definitions

* `Cslib.Code.RazSafra.AffineFlatParam`, `Cslib.Code.RazSafra.AffineFlat` (specializing to
  `AffinePlane` and `AffineCube`): parameterized and geometric affine `k`-flats in `F ^ m`.
* `Cslib.Code.RazSafra.AffineHyperplane`: canonical normalized affine hyperplanes with linear
  coordinate maps `dirMap`, `projMap`, `embed`, and intersection `interHyperplane`.
* `Cslib.Code.RazSafra.affinePlaneThreeEquivHyperplane`: canonical bijection
  `AffinePlane F 3 ≃ AffineHyperplane F 3`.
* `Cslib.Code.RazSafra.IsDegLeOnHyperplane`, `Cslib.Code.RazSafra.IsDegLeOnFlat`: affine-invariant
  degree-`≤ d` restrictions.
* `Cslib.Code.RazSafra.PlaneTable`: table assigning a degree-`≤ d` function to every affine plane,
  together with `PlaneTable.Consistent` and `PlaneTable.AgreesWith`.

## Main results

* `Cslib.Code.RazSafra.card_affineHyperplane_mul`,
  `Cslib.Code.RazSafra.pow_le_card_affineHyperplane`,
  `Cslib.Code.RazSafra.card_hyperplanes_through_point_mul`: exact and lower-bound hyperplane counts.
* `Cslib.Code.RazSafra.pointHyperplane_mixing`: point–hyperplane expander mixing inequality.
* `Cslib.Code.RazSafra.card_agreeOn_inter_hyperplanes_le`: common-neighbor bound for disagreeing
  degree-`≤ d` functions on two hyperplanes in `F ^ (k + 3)`.

## References

* R. Raz and S. Safra, *A Sub-Constant Error-Probability Low-Degree Test, and a Sub-Constant
  Error-Probability PCP Characterization of NP*, Proc. 29th ACM STOC (1997), pp. 475–484,
  DOI 10.1145/258533.258641.
* D. Moshkovitz and R. Raz, *Two-Query PCP with Subconstant Error*, J. ACM 57(5), Art. 29 (2010),
  DOI 10.1145/1754399.1754402; ECCC Report TR08-071 (2008), Section 3.3 (p. 19), Section 10.1
  Theorem 18 (p. 72, noting Raz–Safra [30]), and Appendix B Theorem 21 (pp. 134–135).
* Directly imports `CslibFrontier/Foundations/Data/Code/ReedMuller.lean` (Samuel Schlesinger,
  Brandon Weeks), `CslibFrontier/Foundations/LinearAlgebra/KernelVector.lean` (Samuel Schlesinger,
  Tim Huber), `CslibFrontier/Foundations/Data/MvPolynomial/AffineLine.lean` (Christian
  Reitwiessner, Erik Demaine, Vincent Liew, Samuel Schlesinger),
  `CslibFrontier/Foundations/Data/MvPolynomial/InterpolateLast.lean` (Christian Reitwiessner,
  Samuel Schlesinger), `CslibFrontier/Tactic/TotalDegree.lean` (Samuel Schlesinger), and
  `CslibFrontier/Init.lean` (Samuel Schlesinger).
-/

public section

namespace Cslib.Code.RazSafra

open Finset MvPolynomial Cslib.Code Cslib.LinearAlgebra
open scoped BigOperators Matrix

/-! ### Parameterized and geometric affine flats, planes, and 3D cubes -/

/-- A parameterized `k`-dimensional affine flat `origin + ∑ j, u j • dirs j` in `F ^ m`. -/
structure AffineFlatParam (F : Type*) (m k : ℕ) where
  /-- Base point of the flat. -/
  origin : Fin m → F
  /-- Spanning direction vectors. -/
  dirs : Fin k → Fin m → F

/-- Parameterized affine 2-plane in `F ^ m`. -/
abbrev PlaneParam (F : Type*) (m : ℕ) := AffineFlatParam F m 2

/-- Parameterized 3D affine cube in `F ^ m`. -/
abbrev CubeParam (F : Type*) (m : ℕ) := AffineFlatParam F m 3

section FlatDefs

variable {F : Type*} [Field F] {m k : ℕ}

/-- Linear spanning map `(Fin k → F) →ₗ[F] (Fin m → F)` of a parameterized flat. -/
def AffineFlatParam.dirMap (p : AffineFlatParam F m k) : (Fin k → F) →ₗ[F] (Fin m → F) where
  toFun u := ∑ j : Fin k, u j • p.dirs j
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← smul_sum, RingHom.id_apply]

/-- Defining equation for `AffineFlatParam.dirMap`. -/
@[simp, scoped grind =]
theorem AffineFlatParam.dirMap_apply (p : AffineFlatParam F m k) (u : Fin k → F) :
    p.dirMap u = ∑ j : Fin k, u j • p.dirs j := by rfl

/-- Evaluation of a parameterized affine flat at `u : Fin k → F`. -/
def AffineFlatParam.evalVec (p : AffineFlatParam F m k) (u : Fin k → F) : Fin m → F :=
  p.origin + p.dirMap u

/-- Defining equation for `AffineFlatParam.evalVec`. -/
@[simp, scoped grind =]
theorem AffineFlatParam.evalVec_apply (p : AffineFlatParam F m k) (u : Fin k → F) :
    p.evalVec u = p.origin + ∑ j : Fin k, u j • p.dirs j := by rfl

/-- A parameterized flat is non-degenerate when its directions are linearly independent. -/
def AffineFlatParam.IsNonDegenerate (p : AffineFlatParam F m k) : Prop :=
  ∀ c : Fin k → F, (∑ j : Fin k, c j • p.dirs j) = 0 → c = 0

/-- Defining equivalence for `AffineFlatParam.IsNonDegenerate`. -/
theorem AffineFlatParam.isNonDegenerate_iff (p : AffineFlatParam F m k) :
    p.IsNonDegenerate ↔ ∀ c : Fin k → F, (∑ j : Fin k, c j • p.dirs j) = 0 → c = 0 := by rfl

/-- Evaluation of a non-degenerate parameterized flat is injective on `Fin k → F`. -/
theorem AffineFlatParam.evalVec_injective {p : AffineFlatParam F m k} (hp : p.IsNonDegenerate) :
    Function.Injective p.evalVec := fun u v huv => by
  have h0 : p.dirMap (u - v) = 0 := by rw [map_sub, sub_eq_zero]; exact add_left_cancel huv
  exact sub_eq_zero.mp (hp (u - v) h0)

variable [Fintype F] [DecidableEq F]

/-- The point set of a parameterized affine flat. -/
def AffineFlatParam.points (p : AffineFlatParam F m k) : Finset (Fin m → F) :=
  (univ : Finset (Fin k → F)).image p.evalVec

/-- Membership characterization for `AffineFlatParam.points`. -/
@[simp, scoped grind =]
theorem AffineFlatParam.mem_points {p : AffineFlatParam F m k} {x : Fin m → F} :
    x ∈ p.points ↔ ∃ u : Fin k → F, p.evalVec u = x := by simp [AffineFlatParam.points]

/-- A non-degenerate `k`-flat contains `|F| ^ k` points. -/
theorem AffineFlatParam.card_points {p : AffineFlatParam F m k} (hp : p.IsNonDegenerate) :
    #p.points = Fintype.card F ^ k := by
  rw [AffineFlatParam.points, card_image_of_injective _ (evalVec_injective hp), card_univ,
    Fintype.card_fun, Fintype.card_fin]

/-- A geometric `k`-dimensional affine flat in `F ^ m`, identified by its point set. -/
@[ext]
structure AffineFlat (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m k : ℕ) where
  /-- The `|F| ^ k` points of the flat. -/
  points : Finset (Fin m → F)
  /-- Witness that `points` is the image of a non-degenerate parameterized `k`-flat. -/
  exists_param : ∃ p : AffineFlatParam F m k, p.IsNonDegenerate ∧ p.points = points

/-- Geometric 2-dimensional affine plane in `F ^ m`. -/
abbrev AffinePlane (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m : ℕ) := AffineFlat F m 2

/-- Geometric 3-dimensional affine cube in `F ^ m`. -/
abbrev AffineCube (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m : ℕ) := AffineFlat F m 3

/-- Every geometric `k`-flat contains `|F| ^ k` points. -/
@[simp, scoped grind =]
theorem AffineFlat.card_points (P : AffineFlat F m k) : #P.points = Fintype.card F ^ k := by
  obtain ⟨p, hp, hpts⟩ := P.exists_param; rw [← hpts, p.card_points hp]

instance : DecidableEq (AffineFlat F m k) := fun P₁ P₂ =>
  decidable_of_iff (P₁.points = P₂.points) AffineFlat.ext_iff.symm

noncomputable instance : Fintype (AffineFlat F m k) := by
  classical
  exact Fintype.ofEquiv
    {s : Finset (Fin m → F) // ∃ p : AffineFlatParam F m k, p.IsNonDegenerate ∧ p.points = s}
    ⟨fun s => ⟨s.val, s.property⟩, fun P => ⟨P.points, P.exists_param⟩, fun _ => rfl, fun _ => rfl⟩

end FlatDefs

/-! ### Canonical normalized affine hyperplanes -/

section HyperplanesBase

variable {F : Type*} [Field F] [DecidableEq F] {m : ℕ}

/-- A canonical affine hyperplane `{x : Fin m → F | normal ⬝ᵥ x = offset}` in `F ^ m`, normalized
so that `firstNonzero normal = 1`. -/
@[ext]
structure AffineHyperplane (F : Type*) [Field F] [DecidableEq F] (m : ℕ) where
  /-- Normal vector normalized to have first nonzero entry `1`. -/
  normal : Fin m → F
  /-- Right-hand side scalar `normal ⬝ᵥ x = offset`. -/
  offset : F
  /-- Normalization condition guaranteeing a unique normal for each hyperplane. -/
  firstNonzero_normal : firstNonzero normal = 1

/-- The normal vector of a hyperplane is nonzero. -/
theorem AffineHyperplane.normal_ne_zero (H : AffineHyperplane F m) : H.normal ≠ 0 := fun h0 =>
  zero_ne_one (by rw [← H.firstNonzero_normal, h0, firstNonzero_eq_zero_iff.mpr rfl])

/-- Normalize a nonzero vector `a` so that its first nonzero entry equals `1`. -/
def normalizeVec (a : Fin m → F) : Fin m → F := (firstNonzero a)⁻¹ • a

/-- Defining equation for `normalizeVec`. -/
@[simp, scoped grind =]
theorem normalizeVec_apply (a : Fin m → F) : normalizeVec a = (firstNonzero a)⁻¹ • a := by rfl

/-- Normalizing a nonzero vector produces a vector with `firstNonzero = 1`. -/
theorem firstNonzero_normalizeVec {a : Fin m → F} (ha : a ≠ 0) :
    firstNonzero (normalizeVec a) = 1 := by
  rw [normalizeVec, firstNonzero_smul, inv_mul_cancel₀ (firstNonzero_eq_zero_iff.not.mpr ha)]

/-- Construct the canonical `AffineHyperplane` for `{x | a ⬝ᵥ x = c}` from any nonzero `a`. -/
def AffineHyperplane.ofEq {a : Fin m → F} (ha : a ≠ 0) (c : F) : AffineHyperplane F m where
  normal := normalizeVec a
  offset := (firstNonzero a)⁻¹ * c
  firstNonzero_normal := firstNonzero_normalizeVec ha

/-- Defining equation for `(AffineHyperplane.ofEq ha c).normal`. -/
@[simp, scoped grind =]
theorem AffineHyperplane.ofEq_normal {a : Fin m → F} (ha : a ≠ 0) (c : F) :
    (AffineHyperplane.ofEq ha c).normal = normalizeVec a := by rfl

/-- Defining equation for `(AffineHyperplane.ofEq ha c).offset`. -/
@[simp, scoped grind =]
theorem AffineHyperplane.ofEq_offset {a : Fin m → F} (ha : a ≠ 0) (c : F) :
    (AffineHyperplane.ofEq ha c).offset = (firstNonzero a)⁻¹ * c := by rfl

instance : DecidableEq (AffineHyperplane F m) := fun H₁ H₂ =>
  decidable_of_iff (H₁.normal = H₂.normal ∧ H₁.offset = H₂.offset)
    ⟨fun ⟨h1, h2⟩ => AffineHyperplane.ext h1 h2, fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- Canonical index of the first nonzero coordinate of `H.normal`. -/
noncomputable def AffineHyperplane.pivot (H : AffineHyperplane F m) : Fin m :=
  (exists_firstFlags_eq_single H.normal_ne_zero).choose

/-- At its pivot coordinate, `H.normal` equals `1`. -/
@[simp, scoped grind =]
theorem AffineHyperplane.normal_pivot (H : AffineHyperplane F m) : H.normal H.pivot = 1 := by
  have hspec := (exists_firstFlags_eq_single H.normal_ne_zero).choose_spec
  have hfn := H.firstNonzero_normal; rw [firstNonzero, hspec.2.2] at hfn
  change H.normal (exists_firstFlags_eq_single H.normal_ne_zero).choose = 1
  simpa [Pi.single_apply] using hfn

/-- Every coordinate strictly before `H.pivot` vanishes in `H.normal`. -/
theorem AffineHyperplane.normal_eq_zero_of_lt_pivot (H : AffineHyperplane F m) {i : Fin m}
    (hi : i < H.pivot) : H.normal i = 0 :=
  (exists_firstFlags_eq_single H.normal_ne_zero).choose_spec.2.1 i hi

/-- Linear direction embedding `(Fin m → F) →ₗ[F] (Fin (m + 1) → F)` into `ker(H.normal)`. -/
noncomputable def AffineHyperplane.dirMap (H : AffineHyperplane F (m + 1)) :
    (Fin m → F) →ₗ[F] (Fin (m + 1) → F) where
  toFun u := H.pivot.insertNth (-∑ j : Fin m, H.normal (H.pivot.succAbove j) * u j) u
  map_add' u v := by
    funext i; refine Fin.succAboveCases H.pivot ?_ (fun _ => by simp) i
    simp only [Pi.add_apply, Fin.insertNth_apply_same, mul_add, sum_add_distrib]; ring
  map_smul' c u := by
    funext i; refine Fin.succAboveCases H.pivot ?_ (fun _ => by simp) i
    simp [mul_left_comm, ← Finset.mul_sum]

/-- Defining equation for `AffineHyperplane.dirMap`. -/
theorem AffineHyperplane.dirMap_apply (H : AffineHyperplane F (m + 1)) (u : Fin m → F) :
    H.dirMap u = H.pivot.insertNth (-∑ j : Fin m, H.normal (H.pivot.succAbove j) * u j) u := by
  rfl

/-- Linear coordinate projection `(Fin (m + 1) → F) →ₗ[F] (Fin m → F)` dropping `H.pivot`. -/
noncomputable def AffineHyperplane.projMap (H : AffineHyperplane F (m + 1)) :
    (Fin (m + 1) → F) →ₗ[F] (Fin m → F) where
  toFun x j := x (H.pivot.succAbove j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Explicit affine coordinate embedding `Fin m → F ↪ Fin (m + 1) → F` onto `H`. -/
noncomputable def AffineHyperplane.embed (H : AffineHyperplane F (m + 1)) (u : Fin m → F) :
    Fin (m + 1) → F := Pi.single H.pivot H.offset + H.dirMap u

/-- Defining equation for `AffineHyperplane.embed`. -/
theorem AffineHyperplane.embed_eq (H : AffineHyperplane F (m + 1)) (u : Fin m → F) :
    H.embed u = Pi.single H.pivot H.offset + H.dirMap u := by rfl

/-- Defining equation for `AffineHyperplane.projMap`. -/
@[simp, scoped grind =]
theorem AffineHyperplane.projMap_apply (H : AffineHyperplane F (m + 1)) (x : Fin (m + 1) → F)
    (j : Fin m) : H.projMap x j = x (H.pivot.succAbove j) := by rfl

/-- `H.projMap` is a left inverse to `H.dirMap`. -/
@[simp, scoped grind =]
theorem AffineHyperplane.projMap_dirMap (H : AffineHyperplane F (m + 1)) (u : Fin m → F) :
    H.projMap (H.dirMap u) = u := by
  funext j; simp [AffineHyperplane.projMap, AffineHyperplane.dirMap]

/-- `H.projMap` is a left inverse to `H.embed`. -/
@[simp, scoped grind =]
theorem AffineHyperplane.projMap_embed (H : AffineHyperplane F (m + 1)) (u : Fin m → F) :
    H.projMap (H.embed u) = u := by
  funext j; simp [AffineHyperplane.embed, AffineHyperplane.projMap, AffineHyperplane.dirMap,
    Fin.succAbove_ne]

/-- The hyperplane embedding `H.embed` is injective. -/
theorem AffineHyperplane.embed_injective (H : AffineHyperplane F (m + 1)) :
    Function.Injective H.embed := fun _ _ h => by simpa using congrArg H.projMap h

/-- Every `H.dirMap u` is orthogonal to `H.normal`. -/
@[simp, scoped grind =]
theorem AffineHyperplane.dotProduct_dirMap (H : AffineHyperplane F (m + 1)) (u : Fin m → F) :
    H.normal ⬝ᵥ H.dirMap u = 0 := by
  rw [dotProduct, Fin.sum_univ_succAbove _ H.pivot]; simp [AffineHyperplane.dirMap]

/-- Every point `H.embed u` satisfies `H.normal ⬝ᵥ x = H.offset`. -/
@[simp, scoped grind =]
theorem AffineHyperplane.dotProduct_embed (H : AffineHyperplane F (m + 1)) (u : Fin m → F) :
    H.normal ⬝ᵥ H.embed u = H.offset := by
  rw [AffineHyperplane.embed, dotProduct_add, dotProduct_single, H.normal_pivot, one_mul,
    H.dotProduct_dirMap, add_zero]

/-- On points satisfying `H.normal ⬝ᵥ x = H.offset`, `H.embed (H.projMap x) = x`. -/
theorem AffineHyperplane.embed_projMap {H : AffineHyperplane F (m + 1)} {x : Fin (m + 1) → F}
    (hx : H.normal ⬝ᵥ x = H.offset) : H.embed (H.projMap x) = x := by
  have hsum : x H.pivot + ∑ j : Fin m, H.normal (H.pivot.succAbove j) * x (H.pivot.succAbove j) =
      H.offset := by
    rw [← hx, dotProduct, Fin.sum_univ_succAbove _ H.pivot, H.normal_pivot, one_mul]
  funext i
  refine Fin.succAboveCases H.pivot ?_ (fun j => by
    simp [AffineHyperplane.embed, AffineHyperplane.dirMap, AffineHyperplane.projMap,
      Fin.succAbove_ne]) i
  simp only [AffineHyperplane.embed, AffineHyperplane.dirMap, AffineHyperplane.projMap,
    LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.single_eq_same, Fin.insertNth_apply_same]
  linear_combination -hsum

/-- On vectors orthogonal to `H.normal`, `H.dirMap (H.projMap x) = x`. -/
theorem AffineHyperplane.dirMap_projMap {H : AffineHyperplane F (m + 1)} {x : Fin (m + 1) → F}
    (hx : H.normal ⬝ᵥ x = 0) : H.dirMap (H.projMap x) = x := by
  simpa [AffineHyperplane.embed_eq, AffineHyperplane.dirMap, AffineHyperplane.projMap,
    AffineHyperplane.pivot] using
    (AffineHyperplane.mk H.normal 0 H.firstNonzero_normal).embed_projMap hx

/-- Pulled-back normal of `H₂` on `H₁` is nonzero when `H₁.normal ≠ H₂.normal`. -/
theorem pullbackNormal_ne_zero {H₁ H₂ : AffineHyperplane F (m + 1)}
    (hne : H₁.normal ≠ H₂.normal) :
    (fun j : Fin m => H₂.normal (H₁.pivot.succAbove j) -
      H₂.normal H₁.pivot * H₁.normal (H₁.pivot.succAbove j)) ≠ 0 := by
  intro h0
  have hscale : H₂.normal = H₂.normal H₁.pivot • H₁.normal := by
    funext i; refine Fin.succAboveCases H₁.pivot (by simp)
      (fun j => by simpa [Pi.smul_apply, smul_eq_mul] using sub_eq_zero.mp (congrFun h0 j)) i
  have hlam : H₂.normal H₁.pivot = 1 := by
    have hfn := H₂.firstNonzero_normal
    rwa [hscale, firstNonzero_smul, H₁.firstNonzero_normal, mul_one] at hfn
  exact hne (by rw [hscale, hlam, one_smul])

/-- Intersection of two non-parallel hyperplanes in `F ^ (m + 1)`, as a hyperplane in `F ^ m`. -/
noncomputable def AffineHyperplane.interHyperplane {H₁ H₂ : AffineHyperplane F (m + 1)}
    (hne : H₁.normal ≠ H₂.normal) : AffineHyperplane F m :=
  AffineHyperplane.ofEq (pullbackNormal_ne_zero hne) (H₂.offset - H₂.normal H₁.pivot * H₁.offset)

/-- Defining equation for `AffineHyperplane.interHyperplane`. -/
theorem AffineHyperplane.interHyperplane_eq {H₁ H₂ : AffineHyperplane F (m + 1)}
    (hne : H₁.normal ≠ H₂.normal) :
    H₁.interHyperplane hne = AffineHyperplane.ofEq (pullbackNormal_ne_zero hne)
      (H₂.offset - H₂.normal H₁.pivot * H₁.offset) := by rfl

/-- Equation characterization of `H₁.interHyperplane hne` on `H₁.embed u`. -/
theorem AffineHyperplane.dotProduct_embed_iff_interHyperplane {H₁ H₂ : AffineHyperplane F (m + 1)}
    (hne : H₁.normal ≠ H₂.normal) (u : Fin m → F) :
    H₂.normal ⬝ᵥ H₁.embed u = H₂.offset ↔
      (H₁.interHyperplane hne).normal ⬝ᵥ u = (H₁.interHyperplane hne).offset := by
  have hfn := firstNonzero_eq_zero_iff.not.mpr (pullbackNormal_ne_zero hne)
  have hrhs : (H₁.interHyperplane hne).normal ⬝ᵥ u = (H₁.interHyperplane hne).offset ↔
      (fun j : Fin m => H₂.normal (H₁.pivot.succAbove j) -
        H₂.normal H₁.pivot * H₁.normal (H₁.pivot.succAbove j)) ⬝ᵥ u =
      H₂.offset - H₂.normal H₁.pivot * H₁.offset := by
    simp only [interHyperplane, ofEq_normal, ofEq_offset, normalizeVec_apply, smul_dotProduct,
      smul_eq_mul]
    exact mul_right_inj' (inv_ne_zero hfn)
  rw [hrhs, dotProduct, dotProduct, Fin.sum_univ_succAbove _ H₁.pivot]
  simp only [AffineHyperplane.embed, AffineHyperplane.dirMap, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Fin.succAbove_ne _ _), zero_add,
    Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, sub_mul, Finset.sum_sub_distrib,
    mul_add, mul_neg]
  have hcomm : ∑ j : Fin m, H₂.normal H₁.pivot * H₁.normal (H₁.pivot.succAbove j) * u j =
      H₂.normal H₁.pivot * ∑ j : Fin m, H₁.normal (H₁.pivot.succAbove j) * u j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [hcomm]; constructor <;> intro h <;> linear_combination h

private noncomputable def AffineHyperplane.toPlaneParam (H : AffineHyperplane F 3) :
    PlaneParam F 3 :=
  { origin := Pi.single H.pivot H.offset, dirs := fun j => H.dirMap (Pi.single j 1) }

private theorem AffineHyperplane.toPlaneParam_evalVec (H : AffineHyperplane F 3) (u : Fin 2 → F) :
    H.toPlaneParam.evalVec u = H.embed u := by
  have hu : u = ∑ j : Fin 2, u j • Pi.single j 1 := by ext i; fin_cases i <;> simp
  rw [AffineHyperplane.embed_eq, AffineFlatParam.evalVec_apply]; conv_rhs => rw [hu]
  simp [AffineHyperplane.toPlaneParam, map_smul]

private theorem AffineHyperplane.toPlaneParam_nonDegenerate (H : AffineHyperplane F 3) :
    H.toPlaneParam.IsNonDegenerate := fun c hc => by
  have h0 : H.projMap (∑ j : Fin 2, c j • H.toPlaneParam.dirs j) = 0 := by rw [hc, map_zero]
  simp only [AffineHyperplane.toPlaneParam, map_sum, map_smul, H.projMap_dirMap] at h0
  ext i; simpa [Fin.sum_univ_two, Pi.single_apply] using congrFun h0 i

end HyperplanesBase

section Cross3

variable {F : Type*} [Field F]

private def cross3 (u v : Fin 3 → F) : Fin 3 → F :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private theorem cross3_ne_zero {p : PlaneParam F 3} (hp : p.IsNonDegenerate) :
    cross3 (p.dirs 0) (p.dirs 1) ≠ 0 := by
  intro h0
  have c0 : p.dirs 0 1 * p.dirs 1 2 = p.dirs 0 2 * p.dirs 1 1 := sub_eq_zero.mp (congrFun h0 0)
  have c1 : p.dirs 0 2 * p.dirs 1 0 = p.dirs 0 0 * p.dirs 1 2 := sub_eq_zero.mp (congrFun h0 1)
  have c2 : p.dirs 0 0 * p.dirs 1 1 = p.dirs 0 1 * p.dirs 1 0 := sub_eq_zero.mp (congrFun h0 2)
  have hne1 : p.dirs 0 ≠ 0 := fun h =>
    one_ne_zero (congrFun (hp ![1, 0] (by simp [Fin.sum_univ_two, h])) 0)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne1
  have hdep : (∑ j : Fin 2, (![p.dirs 1 i, -p.dirs 0 i] j) • p.dirs j) = 0 := by
    ext j; rw [Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, neg_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk]
    · ring
    · linear_combination -c2
    · linear_combination c1
    · linear_combination c2
    · ring
    · linear_combination -c0
    · linear_combination -c1
    · linear_combination c0
    · ring
  exact hi (neg_eq_zero.mp (congrFun (hp _ hdep) 1))

private theorem cross3_dot_left (u v : Fin 3 → F) : cross3 u v ⬝ᵥ u = 0 := by
  simp [cross3, dotProduct, Fin.sum_univ_three]; ring

private theorem cross3_dot_right (u v : Fin 3 → F) : cross3 u v ⬝ᵥ v = 0 := by
  simp [cross3, dotProduct, Fin.sum_univ_three]; ring

end Cross3

section HyperplanesFinite

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

/-- The point set of a canonical affine hyperplane. -/
def AffineHyperplane.points (H : AffineHyperplane F m) : Finset (Fin m → F) :=
  univ.filter fun x => H.normal ⬝ᵥ x = H.offset

/-- Membership in `H.points` is `H.normal ⬝ᵥ x = H.offset`. -/
@[simp, scoped grind =]
theorem AffineHyperplane.mem_points {H : AffineHyperplane F m} {x : Fin m → F} :
    x ∈ H.points ↔ H.normal ⬝ᵥ x = H.offset := by simp [AffineHyperplane.points]

/-- `AffineHyperplane.ofEq` has the exact zero locus of `a ⬝ᵥ x = c`. -/
@[scoped grind =]
theorem AffineHyperplane.mem_points_ofEq {a : Fin m → F} (ha : a ≠ 0) (c : F) (x : Fin m → F) :
    x ∈ (AffineHyperplane.ofEq ha c).points ↔ a ⬝ᵥ x = c := by
  simp only [mem_points, ofEq_normal, ofEq_offset, normalizeVec_apply, smul_dotProduct, smul_eq_mul]
  exact mul_right_inj' (inv_ne_zero (firstNonzero_eq_zero_iff.not.mpr ha))

/-- Every `H.embed u` lies in `H.points`. -/
@[scoped grind .]
theorem AffineHyperplane.embed_mem_points (H : AffineHyperplane F (m + 1)) (u : Fin m → F) :
    H.embed u ∈ H.points := by simp

/-- The point set of `H` is the image of `univ` under `H.embed`. -/
theorem AffineHyperplane.points_eq_image_embed (H : AffineHyperplane F (m + 1)) :
    H.points = univ.image H.embed :=
  Finset.ext fun x => ⟨fun hx => mem_image.mpr ⟨H.projMap x, mem_univ _,
      H.embed_projMap (mem_points.mp hx)⟩,
    fun hx => by
      obtain ⟨u, _, rfl⟩ := mem_image.mp hx
      exact H.embed_mem_points u⟩

/-- Every hyperplane in `F ^ (m + 1)` contains `|F| ^ m` points. -/
@[simp, scoped grind =]
theorem AffineHyperplane.card_points (H : AffineHyperplane F (m + 1)) :
    #H.points = Fintype.card F ^ m := by
  have hcard : #(univ : Finset (Fin m → F)) = Fintype.card F ^ m := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin]
  rw [← hcard]
  exact (card_nbij' H.embed H.projMap (fun u _ => by simp) (fun _ _ => mem_coe.mpr (mem_univ _))
    (fun u _ => H.projMap_embed u)
    (fun x hx => H.embed_projMap (mem_points.mp (mem_coe.mp hx)))).symm

/-- Two distinct parallel hyperplanes are disjoint. -/
theorem AffineHyperplane.disjoint_of_normal_eq {H₁ H₂ : AffineHyperplane F m}
    (hn : H₁.normal = H₂.normal) (hne : H₁ ≠ H₂) : Disjoint H₁.points H₂.points := by
  rw [Finset.disjoint_left]; intro x hx₁ hx₂; rw [mem_points] at hx₁ hx₂
  exact hne (AffineHyperplane.ext hn (hx₁.symm.trans (hn ▸ hx₂)))

/-- A point `H₁.embed u` lies in `H₂` iff `u` lies in `H₁.interHyperplane hne`. -/
@[scoped grind =]
theorem AffineHyperplane.embed_mem_iff_mem_interHyperplane {H₁ H₂ : AffineHyperplane F (m + 1)}
    (hne : H₁.normal ≠ H₂.normal) (u : Fin m → F) :
    H₁.embed u ∈ H₂.points ↔ u ∈ (H₁.interHyperplane hne).points := by
  simpa only [mem_points] using H₁.dotProduct_embed_iff_interHyperplane hne u

/-- Projecting and re-embedding a point of `H₁ ∩ H₂` through `H₁.interHyperplane hne` is the
identity. -/
theorem AffineHyperplane.embed_interHyperplane_projMap {H₁ H₂ : AffineHyperplane F (m + 2)}
    (hne : H₁.normal ≠ H₂.normal) {x : Fin (m + 2) → F} (hx : x ∈ H₁.points ∩ H₂.points) :
    H₁.embed ((H₁.interHyperplane hne).embed ((H₁.interHyperplane hne).projMap (H₁.projMap x))) =
      x := by
  have hx1 : H₁.normal ⬝ᵥ x = H₁.offset := mem_points.mp (mem_inter.mp hx).1
  have hxK : H₁.projMap x ∈ (H₁.interHyperplane hne).points := by
    rw [← H₁.embed_mem_iff_mem_interHyperplane hne, H₁.embed_projMap hx1]
    exact (mem_inter.mp hx).2
  rw [(H₁.interHyperplane hne).embed_projMap (mem_points.mp hxK), H₁.embed_projMap hx1]

/-- The intersection of two non-parallel hyperplanes in `F ^ (m + 2)` has `|F| ^ m` points. -/
theorem AffineHyperplane.card_inter_of_normal_ne {H₁ H₂ : AffineHyperplane F (m + 2)}
    (hne : H₁.normal ≠ H₂.normal) : #(H₁.points ∩ H₂.points) = Fintype.card F ^ m := by
  rw [← (H₁.interHyperplane hne).card_points]; symm
  refine card_nbij' H₁.embed H₁.projMap
    (fun u hu => by
      simp only [mem_coe, mem_inter] at hu ⊢
      exact ⟨H₁.embed_mem_points u, (H₁.embed_mem_iff_mem_interHyperplane hne u).mpr hu⟩)
    (fun x hx => by
      simp only [mem_coe, mem_inter] at hx ⊢
      rw [← H₁.embed_mem_iff_mem_interHyperplane hne, H₁.embed_projMap (mem_points.mp hx.1)]
      exact hx.2)
    (fun u _ => H₁.projMap_embed u)
    (fun x hx => H₁.embed_projMap (mem_points.mp (mem_inter.mp (mem_coe.mp hx)).1))

/-- Two hyperplanes in `F ^ m` have the same point set iff they are equal. -/
theorem AffineHyperplane.points_injective :
    Function.Injective (AffineHyperplane.points (F := F) (m := m)) := by
  intro H₁ H₂ hpts
  match m with
  | 0 => exact (H₁.normal_ne_zero (Subsingleton.elim _ _)).elim
  | 1 =>
    have hn1 (H : AffineHyperplane F 1) : H.normal = ![1] := by
      ext i
      rw [Subsingleton.elim i H.pivot, H.normal_pivot]
      simp [Subsingleton.elim H.pivot 0]
    have hn : H₁.normal = H₂.normal := (hn1 H₁).trans (hn1 H₂).symm
    have hmem : H₁.embed 0 ∈ H₂.points := hpts ▸ H₁.embed_mem_points 0
    rw [mem_points, ← hn, H₁.dotProduct_embed] at hmem
    exact AffineHyperplane.ext hn hmem
  | k + 2 =>
    have hn : H₁.normal = H₂.normal := by
      by_contra hne
      have hcard := H₁.card_inter_of_normal_ne hne
      rw [hpts, inter_self, H₂.card_points] at hcard
      exact (Nat.pow_lt_pow_right Fintype.one_lt_card (Nat.lt_succ_self k)).ne' hcard
    have hoff : H₁.offset = H₂.offset := by
      have hmem : H₁.embed 0 ∈ H₂.points := hpts ▸ H₁.embed_mem_points 0
      rwa [mem_points, ← hn, H₁.dotProduct_embed] at hmem
    exact AffineHyperplane.ext hn hoff

noncomputable instance : Fintype (AffineHyperplane F m) := by
  classical
  exact Fintype.ofEquiv ({a : Fin m → F // firstNonzero a = 1} × F)
    ⟨fun p => ⟨p.1.val, p.2, p.1.property⟩,
      fun H => ⟨⟨H.normal, H.firstNonzero_normal⟩, H.offset⟩, fun _ => rfl, fun _ => rfl⟩

/-- Exact count of normalized nonzero vectors in `F ^ m`. -/
theorem card_normNormals_mul (m : ℕ) :
    #{a : Fin m → F | firstNonzero a = 1} * (Fintype.card F - 1) = Fintype.card F ^ m - 1 := by
  have hbij : #((univ.filter fun a : Fin m → F => firstNonzero a = 1) ×ˢ
      ((univ : Finset F).erase 0)) = #((univ : Finset (Fin m → F)).erase 0) :=
    card_nbij' (fun p => p.2 • p.1) (fun v => (normalizeVec v, firstNonzero v))
      (fun ⟨a, c⟩ hac => by
        simp only [mem_coe, mem_product, mem_filter, mem_univ, true_and, mem_erase, ne_eq,
          and_true] at hac ⊢
        exact smul_ne_zero hac.2 fun h0 =>
          zero_ne_one (by rw [← hac.1, h0, firstNonzero_eq_zero_iff.mpr rfl]))
      (fun v hv => by
        simp only [mem_coe, mem_erase, mem_univ, and_true, mem_product, mem_filter, true_and]
          at hv ⊢
        exact ⟨firstNonzero_normalizeVec hv, firstNonzero_eq_zero_iff.not.mpr hv⟩)
      (fun ⟨a, c⟩ hac => by
        simp only [mem_coe, mem_product, mem_filter, mem_univ, true_and, mem_erase, ne_eq,
          and_true] at hac
        ext <;> simp [normalizeVec, firstNonzero_smul, hac.1, hac.2])
      (fun _ _ => firstNonzero_smul_inv_smul)
  rwa [card_product, card_erase_of_mem (mem_univ 0), card_erase_of_mem (mem_univ 0),
    card_univ, card_univ, Fintype.card_fun, Fintype.card_fin] at hbij

/-- Canonical affine hyperplanes biject with normalized normals paired with offsets. -/
theorem card_affineHyperplane_eq_card_normNormals_mul (m : ℕ) :
    Fintype.card (AffineHyperplane F m) =
      #{a : Fin m → F | firstNonzero a = 1} * Fintype.card F := by
  have hcard := Fintype.card_congr
    (show AffineHyperplane F m ≃ {a : Fin m → F // firstNonzero a = 1} × F from
      ⟨fun H => ⟨⟨H.normal, H.firstNonzero_normal⟩, H.offset⟩,
        fun p => ⟨p.1.val, p.2, p.1.property⟩, fun _ => rfl, fun _ => rfl⟩)
  rw [hcard, Fintype.card_prod, Fintype.card_subtype]

/-- Exact count of canonical affine hyperplanes in `F ^ m`. -/
theorem card_affineHyperplane_mul (m : ℕ) :
    Fintype.card (AffineHyperplane F m) * (Fintype.card F - 1) =
      Fintype.card F * (Fintype.card F ^ m - 1) := by
  rw [card_affineHyperplane_eq_card_normNormals_mul, mul_right_comm, card_normNormals_mul, mul_comm]

/-- In dimension `m + 1`, the number of affine hyperplanes is at least `|F| ^ (m + 1)`. -/
theorem pow_le_card_affineHyperplane (m : ℕ) :
    Fintype.card F ^ (m + 1) ≤ Fintype.card (AffineHyperplane F (m + 1)) := by
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have h1 : 1 ≤ Fintype.card F ^ (m + 1) := one_le_pow₀ hq1.le
  have hmul : Fintype.card F ^ (m + 1) * (Fintype.card F - 1) ≤
      Fintype.card (AffineHyperplane F (m + 1)) * (Fintype.card F - 1) := by
    rw [card_affineHyperplane_mul]; set q := Fintype.card F
    zify [hq1.le, h1]
    have hqm : (1 : ℤ) ≤ (q : ℤ) ^ m := one_le_pow₀ (by linarith)
    nlinarith [show (q : ℤ) ^ (m + 1) = (q : ℤ) ^ m * q from pow_succ _ _]
  exact Nat.le_of_mul_le_mul_right hmul (Nat.sub_pos_of_lt hq1)

/-- Every space `F ^ (m + 1)` contains at least one canonical affine hyperplane. -/
theorem card_affineHyperplane_pos (m : ℕ) : 0 < Fintype.card (AffineHyperplane F (m + 1)) :=
  (pow_pos Fintype.card_pos _).trans_le (pow_le_card_affineHyperplane m)

/-- Exactly `|F|` canonical affine hyperplanes share a given normalized normal vector `a`. -/
theorem card_hyperplanes_normal_eq {a : Fin m → F} (ha : firstNonzero a = 1) :
    #{H : AffineHyperplane F m | H.normal = a} = Fintype.card F := by
  rw [← card_univ (α := F)]
  exact card_bij (fun H _ => H.offset) (fun _ _ => mem_univ _)
    (fun A hA B hB ho => AffineHyperplane.ext
      ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm) ho)
    (fun c _ => ⟨⟨a, c, ha⟩, by simp, rfl⟩)

/-- At most `|F|` hyperplanes in any family `S` share a given normal vector `a`. -/
theorem card_filter_normal_eq_le (S : Finset (AffineHyperplane F m)) (a : Fin m → F) :
    #{H ∈ S | H.normal = a} ≤ Fintype.card F := by
  by_cases ha : firstNonzero a = 1
  · exact (card_le_card fun H hH => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hH).2⟩).trans_eq
      (card_hyperplanes_normal_eq ha)
  · suffices S.filter (fun H => H.normal = a) = ∅ by simp [this]
    exact filter_eq_empty_iff.mpr fun H _ h => ha (h ▸ H.firstNonzero_normal)

/-- Number of affine hyperplanes in `F ^ m` containing a given point `x`. -/
theorem card_hyperplanes_through_point_mul (x : Fin m → F) :
    #{H : AffineHyperplane F m | x ∈ H.points} * (Fintype.card F - 1) = Fintype.card F ^ m - 1 := by
  have heq : #{H : AffineHyperplane F m | x ∈ H.points} =
      #{a : Fin m → F | firstNonzero a = 1} :=
    card_bij (fun H _ => H.normal) (fun H _ => by simp [H.firstNonzero_normal])
      (fun H₁ h₁ H₂ h₂ hn => AffineHyperplane.ext hn
        ((AffineHyperplane.mem_points.mp (mem_filter.mp h₁).2).symm.trans
          (hn ▸ AffineHyperplane.mem_points.mp (mem_filter.mp h₂).2)))
      (fun a ha => ⟨⟨a, a ⬝ᵥ x, (mem_filter.mp ha).2⟩, by simp, rfl⟩)
  rw [heq, card_normNormals_mul]

/-- Double-counting identity between a point set `A` and a hyperplane family `S`. -/
theorem sum_card_inter_hyperplane (A : Finset (Fin m → F)) (S : Finset (AffineHyperplane F m)) :
    ∑ H ∈ S, #(A ∩ H.points) = ∑ x ∈ A, #{H ∈ S | x ∈ H.points} := by
  calc ∑ H ∈ S, #(A ∩ H.points)
      = ∑ H ∈ S, ∑ x ∈ A, if x ∈ H.points then 1 else 0 :=
        Finset.sum_congr rfl fun H _ => by
          rw [← card_filter]
          exact congrArg card (Finset.ext fun x => by simp)
    _ = ∑ x ∈ A, #{H ∈ S | x ∈ H.points} := by
        rw [sum_comm]
        exact Finset.sum_congr rfl fun _ _ => (card_filter _ _).symm

/-- Distinct hyperplanes through a point have distinct normals, so
`∑ H ∈ S, #(A ∩ H.points) ≤ #A * #(S.image AffineHyperplane.normal)`. -/
theorem sum_card_inter_hyperplane_le_mul_card_normals (A : Finset (Fin m → F))
    (S : Finset (AffineHyperplane F m)) :
    ∑ H ∈ S, #(A ∩ H.points) ≤ #A * #(S.image AffineHyperplane.normal) := by
  rw [sum_card_inter_hyperplane]
  refine (Finset.sum_le_sum fun x _ => card_le_card_of_injOn AffineHyperplane.normal
    (fun H hH => mem_coe.mpr (mem_image.mpr ⟨H, (mem_filter.mp hH).1, rfl⟩))
    (fun H₁ h₁ H₂ h₂ hn => AffineHyperplane.ext hn
      ((AffineHyperplane.mem_points.mp (mem_filter.mp (mem_coe.mp h₁)).2).symm.trans
        (hn ▸ AffineHyperplane.mem_points.mp (mem_filter.mp (mem_coe.mp h₂)).2)))).trans
    (by rw [sum_const, smul_eq_mul])

/-- `AffineHyperplane.points` for `H : AffineHyperplane F 3` is an `AffinePlane F 3`. -/
noncomputable def AffineHyperplane.toPlane (H : AffineHyperplane F 3) : AffinePlane F 3 where
  points := H.points
  exists_param := ⟨H.toPlaneParam, H.toPlaneParam_nonDegenerate, by
    ext x; simp only [AffineFlatParam.mem_points, mem_points, H.toPlaneParam_evalVec]
    exact ⟨fun ⟨u, hu⟩ => hu ▸ H.dotProduct_embed u,
      fun hx => ⟨H.projMap x, H.embed_projMap hx⟩⟩⟩

/-- `AffineHyperplane.toPlane` preserves the underlying point set. -/
@[simp, scoped grind =]
theorem AffineHyperplane.toPlane_points (H : AffineHyperplane F 3) :
    H.toPlane.points = H.points := by rfl

/-- Canonical bijection between geometric planes and canonical hyperplanes in `F ^ 3`. -/
noncomputable def affinePlaneThreeEquivHyperplane : AffinePlane F 3 ≃ AffineHyperplane F 3 :=
  (Equiv.ofBijective (AffineHyperplane.toPlane (F := F))
    ⟨fun _ _ h => AffineHyperplane.points_injective (congrArg AffineFlat.points h), fun P => by
      obtain ⟨p, hp, hpts⟩ := P.exists_param
      let H := AffineHyperplane.ofEq (cross3_ne_zero hp)
        (cross3 (p.dirs 0) (p.dirs 1) ⬝ᵥ p.origin)
      refine ⟨H, AffineFlat.ext ?_⟩
      rw [AffineHyperplane.toPlane_points, ← hpts]; symm
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_)
        (by rw [H.card_points, p.card_points hp])
      obtain ⟨u, rfl⟩ := AffineFlatParam.mem_points.mp hx
      rw [AffineHyperplane.mem_points_ofEq]
      simp [AffineFlatParam.evalVec_apply, Fin.sum_univ_two, dotProduct_add, dotProduct_smul,
        cross3_dot_left, cross3_dot_right]⟩).symm

/-- The inverse of `affinePlaneThreeEquivHyperplane` is `AffineHyperplane.toPlane`. -/
@[simp, scoped grind =]
theorem affinePlaneThreeEquivHyperplane_symm_apply (H : AffineHyperplane F 3) :
    affinePlaneThreeEquivHyperplane.symm H = H.toPlane := by rfl

/-- `affinePlaneThreeEquivHyperplane` preserves the point set. -/
@[simp, scoped grind =]
theorem affinePlaneThreeEquivHyperplane_points (P : AffinePlane F 3) :
    (affinePlaneThreeEquivHyperplane P).points = P.points := by
  have h := affinePlaneThreeEquivHyperplane.symm_apply_apply P
  rw [affinePlaneThreeEquivHyperplane_symm_apply] at h
  exact congrArg AffineFlat.points h

/-- Converting `affinePlaneThreeEquivHyperplane P` back via `.toPlane` recovers `P`. -/
@[simp, scoped grind =]
theorem affinePlaneThreeEquivHyperplane_toPlane (P : AffinePlane F 3) :
    (affinePlaneThreeEquivHyperplane P).toPlane = P := by
  rw [← affinePlaneThreeEquivHyperplane_symm_apply, Equiv.symm_apply_apply]

/-- Converting `H.toPlane` via `affinePlaneThreeEquivHyperplane` recovers `H`. -/
@[simp, scoped grind =]
theorem affinePlaneThreeEquivHyperplane_toPlane_inv (H : AffineHyperplane F 3) :
    affinePlaneThreeEquivHyperplane H.toPlane = H := by
  rw [← affinePlaneThreeEquivHyperplane_symm_apply, Equiv.apply_symm_apply]

end HyperplanesFinite

/-! ### Degree-`≤ d` restrictions, plane tables, mixing, and common neighbors -/

section DegreeAffine

variable {F : Type*} [Field F] {m k d : ℕ}

private theorem eval_aeval_eq (u : Fin k → F) (g : Fin m → MvPolynomial (Fin k) F)
    (P : MvPolynomial (Fin m) F) : eval u (aeval g P) = eval (fun i => eval u (g i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

/-- Pulling back a Reed–Muller codeword along an affine map `u ↦ c + L u` preserves degree `≤ d`. -/
theorem reedMuller_comp_linearMap {f : (Fin m → F) → F} (hf : f ∈ reedMuller F m d)
    (c : Fin m → F) (L : (Fin k → F) →ₗ[F] (Fin m → F)) :
    (fun u : Fin k → F => f (c + L u)) ∈ reedMuller F k d := by
  obtain ⟨P, hP, rfl⟩ := mem_reedMuller.mp hf
  let g : Fin m → MvPolynomial (Fin k) F :=
    fun i => C (c i) + ∑ j : Fin k, C (L (Pi.single j 1) i) * X j
  have hg (i : Fin m) : (g i).totalDegree ≤ 1 := by
    dsimp only [g]
    total_degree
  refine mem_reedMuller.mpr ⟨aeval g P,
    (Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le hg P).trans hP, ?_⟩
  funext u
  rw [eval_aeval_eq]
  have harg : (fun i => eval u (g i)) = c + L u := by
    funext i
    have hLu : L u = ∑ j : Fin k, u j • L (Pi.single j 1) := by
      conv_lhs => rw [← Finset.univ_sum_single u]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [← map_smul]
        congr 1
        ext r
        simp [Pi.single_apply]
    simp [g, hLu, map_add, map_sum, mul_comm]
  rw [harg]

/-- Two distinct codewords in `reedMuller F (n + 1) d` agree on at most `d * |F| ^ n` points. -/
theorem card_reedMuller_eq_le [Fintype F] [DecidableEq F] {n : ℕ} {g₁ g₂ : (Fin (n + 1) → F) → F}
    (hg₁ : g₁ ∈ reedMuller F (n + 1) d) (hg₂ : g₂ ∈ reedMuller F (n + 1) d) (hne : g₁ ≠ g₂) :
    #{u : Fin (n + 1) → F | g₁ u = g₂ u} ≤ d * Fintype.card F ^ n := by
  set q := Fintype.card F
  have hsz : (q - d) * q ^ (n + 1) ≤ q * hammingDist g₁ g₂ :=
    card_sub_mul_pow_le_mul_hammingDist_of_mem_reedMuller hg₁ hg₂ hne
  have hsum : #{u : Fin (n + 1) → F | g₁ u = g₂ u} + hammingDist g₁ g₂ = q ^ (n + 1) := by
    rw [hammingDist, card_filter_add_card_filter_not, card_univ, Fintype.card_fun, Fintype.card_fin]
  have hmul : q * #{u : Fin (n + 1) → F | g₁ u = g₂ u} ≤ d * q ^ (n + 1) := by
    have h1 := congrArg (q * ·) hsum; rw [mul_add] at h1
    by_cases hdq : d ≤ q
    · rw [Nat.sub_mul] at hsz; omega
    · exact (Nat.mul_le_mul_left q (by omega)).trans
        (Nat.mul_le_mul_right _ (Nat.le_of_not_le hdq))
  exact Nat.le_of_mul_le_mul_left (hmul.trans_eq (by rw [pow_succ]; ring)) Fintype.card_pos

/-- A function `h : (Fin (m + 1) → F) → F` has degree `≤ d` on `H` if `h ∘ H.embed ∈ reedMuller`. -/
def IsDegLeOnHyperplane [DecidableEq F] (H : AffineHyperplane F (m + 1)) (d : ℕ)
    (h : (Fin (m + 1) → F) → F) : Prop :=
  (fun u => h (H.embed u)) ∈ reedMuller F m d

/-- Defining equivalence for `IsDegLeOnHyperplane`. -/
@[simp, scoped grind =]
theorem isDegLeOnHyperplane_iff [DecidableEq F] (H : AffineHyperplane F (m + 1)) (d : ℕ)
    (h : (Fin (m + 1) → F) → F) :
    IsDegLeOnHyperplane H d h ↔ (fun u => h (H.embed u)) ∈ reedMuller F m d := by rfl

/-- Any global Reed–Muller codeword has degree `≤ d` on every hyperplane. -/
theorem isDegLeOnHyperplane_of_mem_reedMuller [DecidableEq F] {g : (Fin (m + 1) → F) → F}
    (hg : g ∈ reedMuller F (m + 1) d) (H : AffineHyperplane F (m + 1)) :
    IsDegLeOnHyperplane H d g :=
  reedMuller_comp_linearMap hg (Pi.single H.pivot H.offset) H.dirMap

/-- Pulling back a degree-`≤ d` function on `H₁` to `H₁ ∩ H₂` has degree `≤ d`. -/
theorem reedMuller_on_interHyperplane [DecidableEq F] {H₁ H₂ : AffineHyperplane F (m + 2)}
    (hne : H₁.normal ≠ H₂.normal) {h : (Fin (m + 2) → F) → F}
    (hd : IsDegLeOnHyperplane H₁ d h) :
    (fun u : Fin m → F => h (H₁.embed ((H₁.interHyperplane hne).embed u))) ∈ reedMuller F m d :=
  reedMuller_comp_linearMap hd _ (H₁.interHyperplane hne).dirMap

/-- Pulling back a degree-`≤ d` function on `H` along any affine map `u ↦ x₀ + L u` landing in
`H` gives a Reed–Muller codeword of degree `≤ d`. -/
theorem reedMuller_comp_affine_of_isDegLeOnHyperplane [DecidableEq F] {n : ℕ}
    {H : AffineHyperplane F (m + 1)} {h : (Fin (m + 1) → F) → F}
    (hd : IsDegLeOnHyperplane H d h) (x₀ : Fin (m + 1) → F)
    (L : (Fin n → F) →ₗ[F] (Fin (m + 1) → F))
    (hx₀ : H.normal ⬝ᵥ x₀ = H.offset) (hL : ∀ u, H.normal ⬝ᵥ L u = 0) :
    (fun u => h (x₀ + L u)) ∈ reedMuller F n d := by
  have heq : (fun u => h (x₀ + L u)) =
      (fun u => h (H.embed (H.projMap x₀ + (H.projMap.comp L) u))) := funext fun u => by
    rw [show H.projMap x₀ + (H.projMap.comp L) u = H.projMap (x₀ + L u) by simp [map_add],
      H.embed_projMap (by rw [dotProduct_add, hx₀, hL u, add_zero])]
  exact heq ▸ reedMuller_comp_linearMap hd (H.projMap x₀) (H.projMap.comp L)

/-- Pulling back a degree-`≤ d` function on `H₂` to `H₁ ∩ H₂` has degree `≤ d`. -/
theorem reedMuller_on_interHyperplane_right [DecidableEq F]
    {H₁ H₂ : AffineHyperplane F (m + 2)} (hne : H₁.normal ≠ H₂.normal)
    {h : (Fin (m + 2) → F) → F} (hd : IsDegLeOnHyperplane H₂ d h) :
    (fun u : Fin m → F => h (H₁.embed ((H₁.interHyperplane hne).embed u))) ∈ reedMuller F m d := by
  let K := H₁.interHyperplane hne
  have hx₀ := (H₁.dotProduct_embed_iff_interHyperplane hne (K.embed 0)).mpr (K.dotProduct_embed 0)
  have hL (u : Fin m → F) : H₂.normal ⬝ᵥ (H₁.dirMap.comp K.dirMap) u = 0 := by
    have h1 := (H₁.dotProduct_embed_iff_interHyperplane hne (K.embed u)).mpr (K.dotProduct_embed u)
    simp only [AffineHyperplane.embed_eq, map_zero, add_zero, map_add, dotProduct_add] at h1 hx₀ ⊢
    linear_combination h1 - hx₀
  simpa only [AffineHyperplane.embed_eq, map_zero, add_zero, map_add, LinearMap.comp_apply,
    add_assoc] using reedMuller_comp_affine_of_isDegLeOnHyperplane hd (H₁.embed (K.embed 0))
      (H₁.dirMap.comp K.dirMap) hx₀ hL

/-- Restricting a degree-`≤ d` function on `H` to an affine line `x₀ + t • v ⊆ H` gives a
univariate polynomial of degree `≤ d`. -/
theorem exists_poly_on_hyperplane_line [DecidableEq F] {H : AffineHyperplane F (m + 1)}
    {h : (Fin (m + 1) → F) → F} (hd : IsDegLeOnHyperplane H d h)
    {x₀ v : Fin (m + 1) → F} (hx₀ : H.normal ⬝ᵥ x₀ = H.offset) (hv : H.normal ⬝ᵥ v = 0) :
    ∃ R : Polynomial F, R.natDegree ≤ d ∧ ∀ t : F, h (x₀ + t • v) = R.eval t := by
  let L1 : (Fin 1 → F) →ₗ[F] (Fin (m + 1) → F) :=
    { toFun := fun s => s 0 • v
      map_add' := fun _ _ => by simp [add_smul]
      map_smul' := fun _ _ => by simp [smul_smul] }
  obtain ⟨Q1, hQ1_deg, hQ1_ev⟩ := mem_reedMuller.mp (reedMuller_comp_affine_of_isDegLeOnHyperplane
    hd x₀ L1 hx₀ fun s => by simp [L1, dotProduct_smul, hv])
  refine ⟨MvPolynomial.evalPrefix Fin.elim0 Q1,
    (MvPolynomial.natDegree_evalPrefix_le _ Q1).trans ((degreeOf_le_totalDegree _ _).trans hQ1_deg),
    fun t => ?_⟩
  have harg : Fin.snoc (Fin.elim0 : Fin 0 → F) t = fun _ : Fin 1 => t :=
    funext fun i => by fin_cases i; rfl
  rw [MvPolynomial.eval_evalPrefix, MvPolynomial.eval_specializeLast, harg, congrFun hQ1_ev _]
  rfl

end DegreeAffine

section DegreeAndTables

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m k d : ℕ}

/-- A function `h : (Fin m → F) → F` has degree `≤ d` on a geometric `k`-flat `P`. -/
def IsDegLeOnFlat (P : AffineFlat F m k) (d : ℕ) (h : (Fin m → F) → F) : Prop :=
  ∃ p : AffineFlatParam F m k, p.IsNonDegenerate ∧ p.points = P.points ∧
    (fun u => h (p.evalVec u)) ∈ reedMuller F k d

/-- Defining equivalence for `IsDegLeOnFlat`. -/
theorem isDegLeOnFlat_iff (P : AffineFlat F m k) (d : ℕ) (h : (Fin m → F) → F) :
    IsDegLeOnFlat P d h ↔
      ∃ p : AffineFlatParam F m k, p.IsNonDegenerate ∧ p.points = P.points ∧
        (fun u => h (p.evalVec u)) ∈ reedMuller F k d := by rfl

/-- Any global Reed–Muller codeword has degree `≤ d` on every geometric `k`-flat. -/
theorem isDegLeOnFlat_of_mem_reedMuller {g : (Fin m → F) → F} (hg : g ∈ reedMuller F m d)
    (P : AffineFlat F m k) : IsDegLeOnFlat P d g := by
  obtain ⟨p, hp, hpts⟩ := P.exists_param
  exact ⟨p, hp, hpts, reedMuller_comp_linearMap hg p.origin p.dirMap⟩

/-- If two functions agree on `H.points`, they have the same `IsDegLeOnHyperplane` status. -/
theorem isDegLeOnHyperplane_congr {H : AffineHyperplane F (m + 1)} {h₁ h₂ : (Fin (m + 1) → F) → F}
    (h : ∀ x ∈ H.points, h₁ x = h₂ x) :
    IsDegLeOnHyperplane H d h₁ ↔ IsDegLeOnHyperplane H d h₂ := by
  simp only [isDegLeOnHyperplane_iff]
  rw [show (fun u => h₁ (H.embed u)) = (fun u => h₂ (H.embed u)) from
    funext fun u => h _ (H.embed_mem_points u)]

/-- In `F ^ 3`, `IsDegLeOnFlat` on `H.toPlane` is equivalent to `IsDegLeOnHyperplane` on `H`. -/
theorem isDegLeOnFlat_toPlane_iff (H : AffineHyperplane F 3) (d : ℕ) (h : (Fin 3 → F) → F) :
    IsDegLeOnFlat H.toPlane d h ↔ IsDegLeOnHyperplane H d h := by
  constructor
  · rintro ⟨p, hp, hpts, hrm⟩
    let L : (Fin 2 → F) →ₗ[F] (Fin 2 → F) := H.projMap.comp p.dirMap
    have hproj_ev (u : Fin 2 → F) : H.projMap (p.evalVec u) = H.projMap p.origin + L u := by
      simp [L, AffineFlatParam.evalVec, map_add]
    have hmem (u : Fin 2 → F) : p.evalVec u ∈ H.points :=
      AffineHyperplane.toPlane_points H ▸ hpts ▸ AffineFlatParam.mem_points.mpr ⟨u, rfl⟩
    have hLinj : Function.Injective L := fun u v huv => p.evalVec_injective hp <| by
      rw [← H.embed_projMap (AffineHyperplane.mem_points.mp (hmem u)),
        ← H.embed_projMap (AffineHyperplane.mem_points.mp (hmem v)), hproj_ev, hproj_ev, huv]
    let e : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F) :=
      LinearEquiv.ofBijective L ((Fintype.bijective_iff_injective_and_card L).mpr ⟨hLinj, rfl⟩)
    have hcomp (w : Fin 2 → F) : H.embed w = p.evalVec (e.symm (w - H.projMap p.origin)) := by
      rw [← H.embed_projMap (AffineHyperplane.mem_points.mp (hmem _)), hproj_ev]
      change H.embed w = H.embed (H.projMap p.origin + e (e.symm (w - H.projMap p.origin)))
      rw [e.apply_symm_apply, add_sub_cancel]
    have heq : (fun w => h (H.embed w)) =
        (fun w => h (p.evalVec (e.symm (-H.projMap p.origin) + e.symm.toLinearMap w))) :=
      funext fun w => by rw [hcomp, sub_eq_neg_add, map_add]; rfl
    rw [isDegLeOnHyperplane_iff, heq]; exact reedMuller_comp_linearMap hrm _ e.symm.toLinearMap
  · intro hrm
    refine ⟨H.toPlaneParam, H.toPlaneParam_nonDegenerate, ?_,
      by rw [isDegLeOnHyperplane_iff] at hrm; simpa only [H.toPlaneParam_evalVec] using hrm⟩
    ext x; simp only [AffineFlatParam.mem_points, AffineHyperplane.toPlane_points,
      AffineHyperplane.mem_points, H.toPlaneParam_evalVec]
    exact ⟨fun ⟨u, hu⟩ => hu ▸ H.dotProduct_embed u, fun hx => ⟨H.projMap x, H.embed_projMap hx⟩⟩

/-- A plane table assigning a degree-`≤ d` function to every affine plane in `F ^ m`. -/
structure PlaneTable (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m d : ℕ) where
  /-- Function assigned to each affine plane. -/
  eval : AffinePlane F m → (Fin m → F) → F
  /-- Each plane entry has total degree at most `d`. -/
  isDegLe : ∀ P, IsDegLeOnFlat P d (eval P)

/-- Two plane entries are consistent if they agree on every point of `P₁ ∩ P₂`. -/
def PlaneTable.Consistent (T : PlaneTable F m d) (P₁ P₂ : AffinePlane F m) : Prop :=
  ∀ x ∈ P₁.points ∩ P₂.points, T.eval P₁ x = T.eval P₂ x

/-- Defining equivalence for `PlaneTable.Consistent`. -/
@[simp, scoped grind =]
theorem PlaneTable.consistent_iff (T : PlaneTable F m d) (P₁ P₂ : AffinePlane F m) :
    T.Consistent P₁ P₂ ↔ ∀ x ∈ P₁.points ∩ P₂.points, T.eval P₁ x = T.eval P₂ x := by rfl

instance (T : PlaneTable F m d) (P₁ P₂ : AffinePlane F m) : Decidable (T.Consistent P₁ P₂) :=
  decidable_of_iff _ (T.consistent_iff P₁ P₂).symm

/-- `T.eval P` agrees with a global function `g` on every point of `P`. -/
def PlaneTable.AgreesWith (T : PlaneTable F m d) (P : AffinePlane F m) (g : (Fin m → F) → F) :
    Prop :=
  ∀ x ∈ P.points, T.eval P x = g x

/-- Defining equivalence for `PlaneTable.AgreesWith`. -/
@[simp, scoped grind =]
theorem PlaneTable.agreesWith_iff (T : PlaneTable F m d) (P : AffinePlane F m)
    (g : (Fin m → F) → F) : T.AgreesWith P g ↔ ∀ x ∈ P.points, T.eval P x = g x := by rfl

instance (T : PlaneTable F m d) (P : AffinePlane F m) (g : (Fin m → F) → F) :
    Decidable (T.AgreesWith P g) :=
  decidable_of_iff _ (T.agreesWith_iff P g).symm

/-! ### Point-hyperplane mixing and common-neighbor bound -/

/-- Second moment of point degrees in a hyperplane family `S ⊆ AffineHyperplane F (m + 2)`. -/
private theorem sum_hyperplane_deg_sq_le (S : Finset (AffineHyperplane F (m + 2))) :
    ∑ x : Fin (m + 2) → F, #{H ∈ S | x ∈ H.points} ^ 2 ≤
      #S * Fintype.card F ^ (m + 1) + #S ^ 2 * Fintype.card F ^ m := by
  set q := Fintype.card F
  have hsq : ∑ x : Fin (m + 2) → F, #{H ∈ S | x ∈ H.points} ^ 2 =
      ∑ H₁ ∈ S, ∑ H₂ ∈ S, #(H₁.points ∩ H₂.points) := by
    calc ∑ x : Fin (m + 2) → F, #{H ∈ S | x ∈ H.points} ^ 2
        = ∑ x : Fin (m + 2) → F, ∑ H₁ ∈ S, ∑ H₂ ∈ S,
            if x ∈ H₁.points ∧ x ∈ H₂.points then 1 else 0 :=
          Finset.sum_congr rfl fun x _ => by
            simp only [sq, card_filter, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
            split_ifs <;> simp_all
      _ = ∑ H₁ ∈ S, ∑ H₂ ∈ S, ∑ x : Fin (m + 2) → F,
            if x ∈ H₁.points ∧ x ∈ H₂.points then 1 else 0 := by
          rw [sum_comm]
          exact Finset.sum_congr rfl fun _ _ => sum_comm
      _ = ∑ H₁ ∈ S, ∑ H₂ ∈ S, #(H₁.points ∩ H₂.points) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
            rw [← card_filter]
            exact congrArg card (Finset.ext fun x => by simp)
  rw [hsq]
  have hpair (H₁ H₂ : AffineHyperplane F (m + 2)) :
      #(H₁.points ∩ H₂.points) ≤ (if H₁ = H₂ then q ^ (m + 1) else 0) + q ^ m := by
    by_cases heq : H₁ = H₂
    · subst heq
      simp [q]
    · by_cases hn : H₁.normal = H₂.normal
      · simp [heq, Finset.disjoint_iff_inter_eq_empty.mp (H₁.disjoint_of_normal_eq hn heq)]
      · simp [heq, H₁.card_inter_of_normal_ne hn, q]
  refine (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hpair _ _).trans ?_
  simp only [sum_add_distrib, sum_const, smul_eq_mul, sum_ite_eq, sq]
  rw [Finset.sum_congr rfl (fun H₁ h₁ => by simp [h₁] :
    ∀ H₁ ∈ S, (if H₁ ∈ S then q ^ (m + 1) else 0) = q ^ (m + 1)), sum_const, smul_eq_mul]
  ring_nf
  exact le_refl _

/-- **Point-hyperplane mixing.** For any `A ⊆ F ^ (m + 2)` and hyperplane set `S`,
`(e(A, S) * q - #A * #S) ^ 2 ≤ #A * #S * q ^ (m + 3)`. -/
theorem pointHyperplane_mixing (A : Finset (Fin (m + 2) → F))
    (S : Finset (AffineHyperplane F (m + 2))) :
    (((∑ H ∈ S, #(A ∩ H.points) : ℕ) : ℝ) * (Fintype.card F : ℝ) -
        (#A : ℝ) * (#S : ℝ)) ^ 2 ≤
      (#A : ℝ) * (#S : ℝ) * (Fintype.card F : ℝ) ^ (m + 3) := by
  set q : ℕ := Fintype.card F
  let deg (x : Fin (m + 2) → F) : ℕ := #{H ∈ S | x ∈ H.points}
  have hS1 : (∑ x : Fin (m + 2) → F, (deg x : ℝ)) = (#S : ℝ) * (q : ℝ) ^ (m + 1) := by
    exact_mod_cast (show ∑ x : Fin (m + 2) → F, deg x = #S * q ^ (m + 1) by
      rw [← sum_card_inter_hyperplane univ S]
      simp [q])
  have hS2 : (∑ x : Fin (m + 2) → F, (deg x : ℝ) ^ 2) ≤
      (#S : ℝ) * (q : ℝ) ^ (m + 1) + (#S : ℝ) ^ 2 * (q : ℝ) ^ m := by
    exact_mod_cast sum_hyperplane_deg_sq_le S
  have hvar : ∑ x : Fin (m + 2) → F, ((deg x : ℝ) * q - #S) ^ 2 ≤ (#S : ℝ) * (q : ℝ) ^ (m + 3) := by
    have hcard : (#(univ : Finset (Fin (m + 2) → F)) : ℝ) = (q : ℝ) ^ (m + 2) := by
      rw [card_univ, Fintype.card_fun, Fintype.card_fin]
      push_cast
      rfl
    have hpt (x : Fin (m + 2) → F) : ((deg x : ℝ) * q - #S) ^ 2 =
        (q : ℝ) ^ 2 * (deg x : ℝ) ^ 2 - (2 * (q : ℝ) * (#S : ℝ)) * (deg x : ℝ) + (#S : ℝ) ^ 2 := by
      ring
    simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hcard, hS1]
    nlinarith [mul_le_mul_of_nonneg_left hS2 (sq_nonneg (q : ℝ)),
      show (q : ℝ) ^ 2 * ((#S : ℝ) * (q : ℝ) ^ (m + 1) + (#S : ℝ) ^ 2 * (q : ℝ) ^ m) -
        2 * (q : ℝ) * (#S : ℝ) * ((#S : ℝ) * (q : ℝ) ^ (m + 1)) +
        (q : ℝ) ^ (m + 2) * (#S : ℝ) ^ 2 = (#S : ℝ) * (q : ℝ) ^ (m + 3) by ring]
  have hcs : (∑ x ∈ A, ((deg x : ℝ) * q - #S)) ^ 2 ≤
      (#A : ℝ) * ∑ x ∈ A, ((deg x : ℝ) * q - #S) ^ 2 := sq_sum_le_card_mul_sum_sq
  have hlhs : ∑ x ∈ A, ((deg x : ℝ) * q - #S) =
      ((∑ H ∈ S, #(A ∩ H.points) : ℕ) : ℝ) * q - (#A : ℝ) * (#S : ℝ) := by
    rw [sum_card_inter_hyperplane A S, sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul]
    push_cast
    rfl
  rw [← hlhs]
  have hstep := mul_le_mul_of_nonneg_left
    ((sum_le_univ_sum_of_nonneg (s := A) fun x => sq_nonneg ((deg x : ℝ) * q - #S)).trans hvar)
    (Nat.cast_nonneg (#A))
  linarith [hcs, hstep, show (#A : ℝ) * ((#S : ℝ) * (q : ℝ) ^ (m + 3)) =
    (#A : ℝ) * (#S : ℝ) * (q : ℝ) ^ (m + 3) by ring]

/-- **Point-hyperplane concentration bound.** If `A ⊆ F ^ (m + 2)` has `#A < θ * |F| ^ (m + 2)` and
every `H ∈ S` satisfies `#(A ∩ H.points) ≥ (θ + Δ) * |F| ^ (m + 1)` (`Δ ≥ 0`), then
`Δ ^ 2 * #S < |F|`. -/
theorem card_hyperplanes_point_exceed_lt (A : Finset (Fin (m + 2) → F))
    (S : Finset (AffineHyperplane F (m + 2))) {θ Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hA_lt : (#A : ℝ) < θ * (Fintype.card F : ℝ) ^ (m + 2))
    (hH_ge : ∀ H ∈ S, (θ + Δ) * (Fintype.card F : ℝ) ^ (m + 1) ≤ (#(A ∩ H.points) : ℝ)) :
    Δ ^ 2 * (#S : ℝ) < (Fintype.card F : ℝ) := by
  set q : ℕ := Fintype.card F
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
  rcases hΔ.eq_or_lt with rfl | hΔ_pos
  · simpa using hq_pos
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simpa using hq_pos
  have hS_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr hS.card_pos
  have hsum : (θ + Δ) * (q : ℝ) ^ (m + 1) * (#S : ℝ) ≤
      ((∑ H ∈ S, #(A ∩ H.points) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    exact (show _ = ∑ _H ∈ S, (θ + Δ) * (q : ℝ) ^ (m + 1) by
      rw [sum_const, nsmul_eq_mul]
      ring).trans_le (Finset.sum_le_sum hH_ge)
  have hdiff : Δ * (q : ℝ) ^ (m + 2) * (#S : ℝ) <
      ((∑ H ∈ S, #(A ∩ H.points) : ℕ) : ℝ) * q - (#A : ℝ) * (#S : ℝ) := by
    have : (θ + Δ) * (q : ℝ) ^ (m + 1) * (#S : ℝ) * q =
        θ * (q : ℝ) ^ (m + 2) * (#S : ℝ) + Δ * (q : ℝ) ^ (m + 2) * (#S : ℝ) := by
      rw [pow_succ (q : ℝ) (m + 1)]
      ring
    nlinarith [mul_le_mul_of_nonneg_right hsum hq_pos.le, mul_lt_mul_of_pos_right hA_lt hS_pos]
  have hA_le : (#A : ℝ) ≤ (q : ℝ) ^ (m + 2) := by
    exact_mod_cast (card_le_univ A).trans (by simp [q])
  have hmix := (pointHyperplane_mixing A S).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hA_le hS_pos.le) (by positivity))
  refine lt_of_mul_lt_mul_left ?_ (show (0 : ℝ) ≤ ((q : ℝ) ^ (m + 2)) ^ 2 * (#S : ℝ) by positivity)
  have hpow : ((q : ℝ) ^ (m + 2)) ^ 2 * (#S : ℝ) * q =
      (q : ℝ) ^ (m + 2) * (#S : ℝ) * (q : ℝ) ^ (m + 3) := by
    rw [sq, pow_succ (q : ℝ) (m + 2)]
    ring
  nlinarith [show (0 : ℝ) < Δ * (q : ℝ) ^ (m + 2) * (#S : ℝ) by positivity]

private theorem card_normNormals_in_span_le (a₁ a₂ : Fin m → F) :
    #{a : Fin m → F | firstNonzero a = 1 ∧ ∃ α β : F, a = α • a₁ + β • a₂} ≤
      Fintype.card F + 1 := by
  refine (card_le_card (t := insert (normalizeVec a₁)
    (univ.image fun t : F => normalizeVec (t • a₁ + a₂))) fun a ha => ?_).trans ?_
  · rcases (mem_filter.mp ha).2 with ⟨hfn, α, β, rfl⟩
    by_cases hβ : β = 0
    · subst hβ
      simp only [zero_smul, add_zero, firstNonzero_smul] at hfn ⊢
      rw [normalizeVec, eq_inv_of_mul_eq_one_left hfn]
      exact mem_insert_self _ _
    · refine mem_insert_of_mem (mem_image.mpr ⟨β⁻¹ * α, mem_univ _, ?_⟩)
      rw [show (β⁻¹ * α) • a₁ + a₂ = β⁻¹ • (α • a₁ + β • a₂) by
        simp [smul_add, smul_smul, inv_mul_cancel₀ hβ],
        normalizeVec, firstNonzero_smul, hfn, mul_one, inv_inv, smul_inv_smul₀ hβ]
  · exact (card_insert_le _ _).trans
      (Nat.add_le_add_right (card_image_le.trans (card_univ (α := F)).le) 1)

/-- Three hyperplanes with `H₃.normal ∉ span(H₁.normal, H₂.normal)` meet in `|F| ^ k` points. -/
theorem card_inter_three_hyperplanes {k : ℕ} {H₁ H₂ H₃ : AffineHyperplane F (k + 3)}
    (hne : H₁.normal ≠ H₂.normal)
    (hnd : ¬ ∃ α β : F, H₃.normal = α • H₁.normal + β • H₂.normal) :
    #(H₁.points ∩ H₂.points ∩ H₃.points) = Fintype.card F ^ k := by
  have hne13 : H₁.normal ≠ H₃.normal := fun h => hnd ⟨1, 0, by simp [h]⟩
  let K := H₁.interHyperplane hne
  let H₃₁ := H₁.interHyperplane hne13
  have hneK : K.normal ≠ H₃₁.normal := fun heq => by
    apply hnd
    let p₂ j :=
      H₂.normal (H₁.pivot.succAbove j) - H₂.normal H₁.pivot * H₁.normal (H₁.pivot.succAbove j)
    let p₃ j :=
      H₃.normal (H₁.pivot.succAbove j) - H₃.normal H₁.pivot * H₁.normal (H₁.pivot.succAbove j)
    have hp₃ : p₃ = (firstNonzero p₃ * (firstNonzero p₂)⁻¹) • p₂ := by
      have hnorm : normalizeVec p₂ = normalizeVec p₃ := heq
      calc p₃ = firstNonzero p₃ • normalizeVec p₃ := firstNonzero_smul_inv_smul.symm
        _ = firstNonzero p₃ • normalizeVec p₂ := by rw [hnorm]
        _ = (firstNonzero p₃ * (firstNonzero p₂)⁻¹) • p₂ := by simp [normalizeVec, smul_smul]
    set c := firstNonzero p₃ * (firstNonzero p₂)⁻¹
    refine ⟨H₃.normal H₁.pivot - c * H₂.normal H₁.pivot, c, ?_⟩
    funext i
    refine Fin.succAboveCases H₁.pivot (by simp [H₁.normal_pivot]) (fun j => ?_) i
    have hj := congrFun hp₃ j
    simp only [p₂, p₃, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hj ⊢
    linear_combination hj
  rw [← K.card_inter_of_normal_ne hneK]
  refine card_nbij' H₁.projMap H₁.embed
    (fun x hx => by
      simp only [mem_coe, mem_inter] at hx ⊢
      exact ⟨(H₁.embed_mem_iff_mem_interHyperplane hne _).mp
        ((H₁.embed_projMap (AffineHyperplane.mem_points.mp hx.1.1)).symm ▸ hx.1.2),
        (H₁.embed_mem_iff_mem_interHyperplane hne13 _).mp
        ((H₁.embed_projMap (AffineHyperplane.mem_points.mp hx.1.1)).symm ▸ hx.2)⟩)
    (fun u hu => by
      simp only [mem_coe, mem_inter] at hu ⊢
      exact ⟨⟨H₁.embed_mem_points u, (H₁.embed_mem_iff_mem_interHyperplane hne u).mpr hu.1⟩,
        (H₁.embed_mem_iff_mem_interHyperplane hne13 u).mpr hu.2⟩)
    (fun x hx => H₁.embed_projMap (AffineHyperplane.mem_points.mp
      (mem_inter.mp (mem_inter.mp (mem_coe.mp hx)).1).1))
    (fun u _ => H₁.projMap_embed u)

/-- Two degree-`≤ d` functions disagreeing on `H₁ ∩ H₂` agree on at most `d * |F| ^ k` points. -/
theorem card_agree_on_interHyperplane_le {k d : ℕ} {H₁ H₂ : AffineHyperplane F (k + 3)}
    (hne : H₁.normal ≠ H₂.normal) {h₁ h₂ : (Fin (k + 3) → F) → F}
    (hd₁ : IsDegLeOnHyperplane H₁ d h₁) (hd₂ : IsDegLeOnHyperplane H₂ d h₂)
    (hdis : ∃ x ∈ H₁.points ∩ H₂.points, h₁ x ≠ h₂ x) :
    #{x ∈ H₁.points ∩ H₂.points | h₁ x = h₂ x} ≤ d * Fintype.card F ^ k := by
  let K := H₁.interHyperplane hne
  let g₁ (u : Fin (k + 1) → F) : F := h₁ (H₁.embed (K.embed u))
  let g₂ (u : Fin (k + 1) → F) : F := h₂ (H₁.embed (K.embed u))
  have hbij : #{x ∈ H₁.points ∩ H₂.points | h₁ x = h₂ x} =
      #{u : Fin (k + 1) → F | g₁ u = g₂ u} :=
    (card_nbij' (fun u => H₁.embed (K.embed u)) (fun x => K.projMap (H₁.projMap x))
      (fun u hu => by
        simp only [mem_coe, mem_filter, mem_inter, mem_univ, true_and] at hu ⊢
        exact ⟨⟨H₁.embed_mem_points _, (H₁.embed_mem_iff_mem_interHyperplane hne _).mpr
          (K.embed_mem_points u)⟩, hu⟩)
      (fun x hx => by
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hx ⊢
        simpa only [g₁, g₂, K, H₁.embed_interHyperplane_projMap hne hx.1] using hx.2)
      (fun _ _ => by simp)
      (fun x hx => H₁.embed_interHyperplane_projMap hne (mem_filter.mp (mem_coe.mp hx)).1)).symm
  obtain ⟨x₀, hx₀, hx₀_ne⟩ := hdis
  have hne_g : g₁ ≠ g₂ := fun heq => hx₀_ne (by
    simpa only [g₁, g₂, K, H₁.embed_interHyperplane_projMap hne hx₀] using
      congrFun heq (K.projMap (H₁.projMap x₀)))
  rw [hbij]
  exact card_reedMuller_eq_le (reedMuller_on_interHyperplane hne hd₁)
    (reedMuller_on_interHyperplane_right hne hd₂) hne_g

private theorem card_le_mul_card_normNormals_of_card_inter_ge {r d : ℕ}
    {A : Finset (Fin m → F)} {S : Finset (AffineHyperplane F m)}
    (hA : #A ≤ d * Fintype.card F ^ r)
    (hS : ∀ H ∈ S, Fintype.card F ^ r ≤ #(A ∩ H.points)) :
    #S ≤ d * #{a : Fin m → F | firstNonzero a = 1} := by
  have himg : #(S.image AffineHyperplane.normal) ≤ #{a : Fin m → F | firstNonzero a = 1} :=
    card_le_card fun a ha => by
      obtain ⟨H, _, rfl⟩ := mem_image.mp ha
      exact mem_filter.mpr ⟨mem_univ _, H.firstNonzero_normal⟩
  have h1 : #S * Fintype.card F ^ r ≤ #A * #{a : Fin m → F | firstNonzero a = 1} :=
    ((by rw [← smul_eq_mul, ← sum_const] : #S * Fintype.card F ^ r = _).trans_le
      (Finset.sum_le_sum hS)).trans ((sum_card_inter_hyperplane_le_mul_card_normals A S).trans
        (Nat.mul_le_mul_left #A himg))
  exact Nat.le_of_mul_le_mul_right (h1.trans (by
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ hA)) (pow_pos Fintype.card_pos r)

private theorem card_hyperplanes_avoiding_point_in_span_le (a₁ a₂ x₀ : Fin m → F) :
    #{H : AffineHyperplane F m |
        x₀ ∉ H.points ∧ ∃ α β : F, H.normal = α • a₁ + β • a₂} ≤
      (Fintype.card F + 1) * (Fintype.card F - 1) := by
  classical
  have hcard : #{H : AffineHyperplane F m |
        x₀ ∉ H.points ∧ ∃ α β : F, H.normal = α • a₁ + β • a₂} ≤
      #((univ.filter fun a : Fin m → F =>
          firstNonzero a = 1 ∧ ∃ α β : F, a = α • a₁ + β • a₂) ×ˢ
        ((univ : Finset F).erase 0)) :=
    card_le_card_of_injOn (fun H => (H.normal, H.offset - H.normal ⬝ᵥ x₀))
      (fun H hH => by
        rcases (mem_filter.mp hH).2 with ⟨hnot, hD⟩
        have hoff : H.offset - H.normal ⬝ᵥ x₀ ≠ 0 :=
          fun h0 => hnot (AffineHyperplane.mem_points.mpr (sub_eq_zero.mp h0).symm)
        exact mem_coe.mpr (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, H.firstNonzero_normal,
          hD⟩, mem_erase.mpr ⟨hoff, mem_univ _⟩⟩))
      (fun A _ B _ heq => by
        rcases Prod.mk.inj heq with ⟨hn, ho⟩
        exact AffineHyperplane.ext hn (sub_left_inj.mp (hn ▸ ho)))
  rw [card_product, card_erase_of_mem (mem_univ _), card_univ] at hcard
  exact hcard.trans (Nat.mul_le_mul_right _ (card_normNormals_in_span_le a₁ a₂))

/-- **Common-neighbor bound.** If two hyperplanes `H₁, H₂` in `F ^ (k + 3)` carry degree-`≤ d`
functions `h₁, h₂` disagreeing on `H₁ ∩ H₂`, then at most a `(d + 1) / |F|` fraction of hyperplanes
`H₃` satisfy `h₁ = h₂` throughout `H₁ ∩ H₂ ∩ H₃`. -/
theorem card_agreeOn_inter_hyperplanes_le {k d : ℕ}
    {H₁ H₂ : AffineHyperplane F (k + 3)} {h₁ h₂ : (Fin (k + 3) → F) → F}
    (hd₁ : IsDegLeOnHyperplane H₁ d h₁) (hd₂ : IsDegLeOnHyperplane H₂ d h₂)
    (hdis : ∃ x ∈ H₁.points ∩ H₂.points, h₁ x ≠ h₂ x) :
    Fintype.card F *
        #{H₃ : AffineHyperplane F (k + 3) |
          ∀ x ∈ H₁.points ∩ H₂.points ∩ H₃.points, h₁ x = h₂ x} ≤
      (d + 1) * Fintype.card (AffineHyperplane F (k + 3)) := by
  classical
  set q : ℕ := Fintype.card F
  have hq1 : 1 < q := Fintype.one_lt_card
  let Norms := univ.filter fun a : Fin (k + 3) → F => firstNonzero a = 1
  let Good := univ.filter fun H₃ : AffineHyperplane F (k + 3) =>
    ∀ x ∈ H₁.points ∩ H₂.points ∩ H₃.points, h₁ x = h₂ x
  suffices hGood : #Good ≤ (d + 1) * #Norms by
    rw [card_affineHyperplane_eq_card_normNormals_mul, ← mul_assoc, mul_comm _ q]
    exact Nat.mul_le_mul_left q hGood
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hdis
  have hD : (q + 1) * (q - 1) ≤ #Norms := Nat.le_of_mul_le_mul_right
    (((show (q + 1) * (q - 1) * (q - 1) ≤ q ^ 3 - 1 by
        zify [hq1.le, one_le_pow₀ hq1.le]
        nlinarith).trans (Nat.sub_le_sub_right
      (Nat.pow_le_pow_right Fintype.card_pos (Nat.le_add_left 3 k)) 1)).trans_eq
      (card_normNormals_mul (k + 3)).symm) (Nat.sub_pos_of_lt hq1)
  by_cases hne : H₁.normal ≠ H₂.normal
  · let Dep (a : Fin (k + 3) → F) : Prop := ∃ α β : F, a = α • H₁.normal + β • H₂.normal
    have hdep_le : #{H₃ ∈ Good | Dep H₃.normal} ≤ (q + 1) * (q - 1) :=
      (card_le_card fun H₃ hH₃ => mem_filter.mpr ⟨mem_univ _, fun hx₀ => hx₀_ne
        ((mem_filter.mp (mem_filter.mp hH₃).1).2 x₀ (mem_inter.mpr ⟨hx₀_mem, hx₀⟩)),
        (mem_filter.mp hH₃).2⟩).trans (card_hyperplanes_avoiding_point_in_span_le _ _ x₀)
    have htr_le : #{H₃ ∈ Good | ¬ Dep H₃.normal} ≤ d * #Norms :=
      card_le_mul_card_normNormals_of_card_inter_ge (A := (H₁.points ∩ H₂.points).filter fun x =>
          h₁ x = h₂ x) (card_agree_on_interHyperplane_le hne hd₁ hd₂ ⟨x₀, hx₀_mem, hx₀_ne⟩)
        fun H₃ hH₃ => (card_inter_three_hyperplanes hne (mem_filter.mp hH₃).2).symm.trans_le <|
          card_le_card fun x hx => mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_inter.mp hx).1,
            (mem_filter.mp (mem_filter.mp hH₃).1).2 x hx⟩, (mem_inter.mp hx).2⟩
    have hpart := card_filter_add_card_filter_not (s := Good) (p := fun H₃ => Dep H₃.normal)
    linarith
  · push Not at hne
    have heq : H₁ = H₂ := by_contra fun hne' => Finset.disjoint_left.mp
      (H₁.disjoint_of_normal_eq hne hne') (mem_inter.mp hx₀_mem).1 (mem_inter.mp hx₀_mem).2
    subst heq
    have hpar_le : #{H₃ ∈ Good | H₃.normal = H₁.normal} ≤ q := card_filter_normal_eq_le Good _
    have hqN : q ≤ #Norms := (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hq1)).trans
      ((Nat.mul_le_mul_right _ (Nat.le_succ q)).trans hD)
    let A := H₁.points.filter fun x => h₁ x = h₂ x
    have hA_le : #A ≤ d * q ^ (k + 1) := by
      rw [show #A = #{u : Fin (k + 2) → F | h₁ (H₁.embed u) = h₂ (H₁.embed u)} by
        dsimp only [A]
        rw [H₁.points_eq_image_embed, filter_image, card_image_of_injective _ H₁.embed_injective]]
      exact card_reedMuller_eq_le hd₁ hd₂ fun h => hx₀_ne <| by
        simpa [H₁.embed_projMap (AffineHyperplane.mem_points.mp (mem_inter.mp hx₀_mem).1)] using
          congrFun h (H₁.projMap x₀)
    have htr_le : #{H₃ ∈ Good | H₃.normal ≠ H₁.normal} ≤ d * #Norms :=
      card_le_mul_card_normNormals_of_card_inter_ge hA_le fun H₃ hH₃ =>
        (H₁.card_inter_of_normal_ne (mem_filter.mp hH₃).2.symm).symm.trans_le <|
          card_le_card fun x hx => mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_inter.mp hx).1,
            (mem_filter.mp (mem_filter.mp hH₃).1).2 x (by simpa using hx)⟩, (mem_inter.mp hx).2⟩
    have hpart := card_filter_add_card_filter_not (s := Good) (p := fun H₃ => H₃.normal = H₁.normal)
    linarith

end DegreeAndTables

end Cslib.Code.RazSafra
