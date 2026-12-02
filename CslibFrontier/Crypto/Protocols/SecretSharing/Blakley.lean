/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Privacy
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Sources
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Linear
public import CslibFrontier.Probability.Uniform
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Fixed-Normal Affine Variant of Blakley's Geometric Secret Sharing

This module formalizes the **fixed-normal affine-hyperplane variant** of Blakley's geometric
`(t + 1, n)` threshold secret-sharing idea (inspired by G. R. Blakley, *Safeguarding cryptographic
keys*, AFIPS National Computer Conference, 1979, pp. 313–317) over a field `F`. A secret `s : F`
is embedded in coordinate `0` of a point `Fin.cons s r : Fin (t + 1) → F` with `t` random tail
coordinates `r : Fin t → F`, and each party receives the affine hyperplane offset determined by a
fixed public normal vector.

## Scope and source mapping

This is **not** a verbatim formalization of Blakley's 1979 vector/projective-subspace scheme (in
which a secret is encoded as a one-dimensional subspace and shares are randomly sampled larger
subspaces containing it). The exact differences in this module are:

* **Fixed public normals (`BlakleyParams`):** the hyperplane normal vectors
  `params.normal : Fin n → Fin (t + 1) → F` are fixed parameters shared across deals rather than
  sampled freshly as subspaces per sharing.
* **Encoded and reconstructed object:** the secret is a field element `s : F` placed in coordinate
  `0` of `blakleyMkPoint s r = Fin.cons s r : Fin (t + 1) → F` (reconstruction recovers `s` via the
  unique intersection point of `t + 1` affine hyperplanes), rather than a 1D subspace.
* **Shares:** party `i` receives the scalar affine offset
  `dotProduct (params.normal i) (blakleyMkPoint s r) : F`, specifying the affine hyperplane
  `{p | dotProduct (params.normal i) p = share i}` passing through `Fin.cons s r`.
* **Privacy guarantee:** exact `t`-threshold privacy (`blakley_viewDist_eq_uniform`,
  `blakley_viewDist_eq`) relies on uniform (or translation-invariant) tail coordinates
  `r : Fin t → F` together with the explicit tail-rank condition `params.tail_linearIndependent`
  (every `≤ t` truncated tail normals are linearly independent in `Fin t → F`). Unique recovery
  relies on `params.det_isUnit` (every `t + 1` normals have unit determinant).
* **Citation note:** the 1979 proceedings paper (pp. 313–317) was not inspected directly in a local
  PDF while authoring this module, so this documentation records the relationship at the level of
  the published scheme's subspace formulation vs. the fixed-normal affine variant proved here.

## Construction

Given party normal vectors `normal : Fin n → Fin (t + 1) → F` and a secret `s : F` with
randomness `r : Fin t → F`:

* `blakleyMkPoint s r : Fin (t + 1) → F` forms the point `Fin.cons s r` (`0 ↦ s`,
  `j.succ ↦ r j`).
* `blakleyShare params r s i` gives party `i` the affine hyperplane constant
  `dotProduct (params.normal i) (blakleyMkPoint s r)`.
* `BlakleyParams F t n` packages the two standard general-position requirements:
  1. **Reconstruction (`det_isUnit`):** any `t + 1` party normals form an invertible
     `(t + 1) × (t + 1)` matrix (`IsUnit (blakleySubmatrix normal S hS).det`), so their
     hyperplanes intersect at the unique point `blakleyMkPoint s r` (`blakleyPoint_unique`,
     `blakleyReconstructOn_share_eq`, `blakleyReconstruct_share_eq`).
  2. **Secrecy / target avoidance (`tail_linearIndependent`):** for any `T` with `T.card ≤ t`, the
     truncated tail normals `fun i : T => Fin.tail (normal i.val)` are linearly independent in
     `Fin t → F` — equivalently (`linearIndependent_tail_iff_cons_e0`), the unit secret vector
     `e₀ = Pi.single 0 1` together with `{normal i : i ∈ T}` is linearly independent.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.blakleySubmatrix`,
  `Cslib.Crypto.Protocols.SecretSharing.blakleyTailSubmatrix`: square normal submatrices.
* `Cslib.Crypto.Protocols.SecretSharing.BlakleyParams`: general-position parameter bundle.
* `Cslib.Crypto.Protocols.SecretSharing.blakleyMkPoint`,
  `Cslib.Crypto.Protocols.SecretSharing.blakleyShare`,
  `Cslib.Crypto.Protocols.SecretSharing.blakleyReconstructOn`,
  `Cslib.Crypto.Protocols.SecretSharing.blakleyReconstruct`: geometric sharing and matrix-inverse
  reconstruction.
* `Cslib.Crypto.Protocols.SecretSharing.blakleyAccessStructure`,
  `Cslib.Crypto.Protocols.SecretSharing.blakleyAccessScheme`,
  `Cslib.Crypto.Protocols.SecretSharing.blakleyUniformAccessScheme`: threshold `AccessScheme`
  instantiations reusing `AccessStructure.Basic` and `AccessStructure.Privacy`.
* `Cslib.Crypto.Protocols.SecretSharing.blakleyMSP`: `MonotoneSpanProgram` embedding.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.linearIndependent_tail_iff_cons_e0`: tail linear
  independence equals linear independence of `{e₀} ∪ {normal i : i ∈ T}`.
* `Cslib.Crypto.Protocols.SecretSharing.blakleyTailLinearIndependent_of_card_eq`: convenience
  criterion lifting `t`-subset determinant invertibility to all coalitions of size `≤ t`.
* `Cslib.Crypto.Protocols.SecretSharing.blakleyReconstruct_share_eq`,
  `Cslib.Crypto.Protocols.SecretSharing.blakleyPoint_unique`: exact matrix-inverse reconstruction
  and geometric hyperplane intersection uniqueness.
* `Cslib.Crypto.Protocols.SecretSharing.blakleyShare_add`,
  `Cslib.Crypto.Protocols.SecretSharing.blakleyShare_smul`: additive and scalar homomorphisms.
* `Cslib.Crypto.Protocols.SecretSharing.blakley_viewDist_eq_uniform`,
  `Cslib.Crypto.Protocols.SecretSharing.blakley_viewDist_eq`: exact `t`-threshold privacy
  (uniform marginal views over finite fields and secret-independence for any translation-invariant
  key source).
* `Cslib.Crypto.Protocols.SecretSharing.blakleyMSP_accessStructure`: the embedded MSP recognizes
  `AccessStructure.threshold (Fin n) (t + 1)`.

## References

* G. R. Blakley, *Safeguarding cryptographic keys*, Proceedings of the 1979 AFIPS National
  Computer Conference, pp. 313–317, 1979.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib.Circuits Cslib.Probability Cslib.Probability.PMF
open scoped Matrix

section Blakley

variable {F : Type*} [Field F] {t n : ℕ}

/-- Square `(t + 1) × (t + 1)` matrix formed by the normal vectors of an ordered `(t + 1)`-party
coalition `S`. -/
@[expose] def blakleySubmatrix (normal : Fin n → Fin (t + 1) → F)
    (S : Finset (Fin n)) (hS : S.card = t + 1) : Matrix (Fin (t + 1)) (Fin (t + 1)) F :=
  fun j => normal (S.orderIsoOfFin hS j).val

/-- Square `t × t` matrix formed by the `Fin.tail` normal vectors of an ordered `t`-party
coalition `T`. -/
@[expose] def blakleyTailSubmatrix (normal : Fin n → Fin (t + 1) → F)
    (T : Finset (Fin n)) (hT : T.card = t) : Matrix (Fin t) (Fin t) F :=
  fun j => Fin.tail (normal (T.orderIsoOfFin hT j).val)

/-- Parameters for a `(t + 1, n)` Blakley geometric hyperplane secret-sharing scheme over field
`F`. Every `(t + 1)`-subset of normals defines an invertible `(t + 1) × (t + 1)` intersection
system, and every `≤ t`-subset has linearly independent `Fin.tail` normals (avoiding the secret
coordinate axis `e₀`). -/
structure BlakleyParams (F : Type*) [Field F] (t n : ℕ) where
  /-- Hyperplane normal vector `normal i : Fin (t + 1) → F` for each party `i : Fin n`. -/
  normal : Fin n → Fin (t + 1) → F
  /-- Every `(t + 1)`-coalition's normal submatrix is invertible. -/
  det_isUnit : ∀ S : Finset (Fin n), ∀ hS : S.card = t + 1,
    IsUnit (blakleySubmatrix normal S hS).det
  /-- Every `≤ t`-coalition has linearly independent `Fin.tail` normal vectors. -/
  tail_linearIndependent : ∀ T : Finset (Fin n), T.card ≤ t →
    LinearIndependent F (fun i : ↥T => Fin.tail (normal i.val))

private theorem linearIndependent_row_of_det_isUnit {m : ℕ} (M : Matrix (Fin m) (Fin m) F)
    (hdet : IsUnit M.det) : LinearIndependent F M.row := by
  rw [Fintype.linearIndependent_iff]
  intro w hw
  have hvec : w ᵥ* M = 0 := by
    ext j
    simpa [Matrix.vecMul_eq_sum] using congrFun hw j
  have hw0 : w = 0 := by
    calc w = w ᵥ* 1 := by simp
      _ = w ᵥ* (M * M⁻¹) := by rw [Matrix.mul_nonsing_inv M hdet]
      _ = (w ᵥ* M) ᵥ* M⁻¹ := by rw [Matrix.vecMul_vecMul]
      _ = 0 := by rw [hvec, Matrix.zero_vecMul]
  intro i
  exact congrFun hw0 i

/-- If `t ≤ n` and every `t`-element subset of `normal` has invertible `blakleyTailSubmatrix`,
then every coalition `T` with `T.card ≤ t` has linearly independent `Fin.tail` normal vectors. -/
theorem blakleyTailLinearIndependent_of_card_eq {normal : Fin n → Fin (t + 1) → F} (ht : t ≤ n)
    (hdet : ∀ T : Finset (Fin n), ∀ hT : T.card = t,
      IsUnit (blakleyTailSubmatrix normal T hT).det)
    (T : Finset (Fin n)) (hle : T.card ≤ t) :
    LinearIndependent F (fun i : ↥T => Fin.tail (normal i.val)) := by
  have ht_univ : t ≤ (Finset.univ : Finset (Fin n)).card := by simpa using ht
  obtain ⟨T', hsub, -, hT'⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ T) hle ht_univ
  have hrow : LinearIndependent F (blakleyTailSubmatrix normal T' hT').row :=
    linearIndependent_row_of_det_isUnit _ (hdet T' hT')
  let e : ↥T' ≃ Fin t := (T'.orderIsoOfFin hT').symm.toEquiv
  have hT'lin : LinearIndependent F (fun i : ↥T' => Fin.tail (normal i.val)) := by
    convert hrow.comp e e.injective with i
    exact congrArg (fun x => Fin.tail (normal x.val))
      ((T'.orderIsoOfFin hT').apply_symm_apply i).symm
  exact hT'lin.comp (fun i : ↥T => (⟨i.val, hsub i.property⟩ : ↥T'))
    fun a b hab => Subtype.ext (congrArg (Subtype.val : ↥T' → Fin n) hab)

/-- Tail linear independence of `{normal i : i ∈ T}` is equivalent to linear independence of the
extended family `{e₀} ∪ {normal i : i ∈ T}` in `Fin (t + 1) → F`. -/
theorem linearIndependent_tail_iff_cons_e0 (normal : Fin n → Fin (t + 1) → F)
    (T : Finset (Fin n)) :
    LinearIndependent F (fun i : ↥T => Fin.tail (normal i.val)) ↔
      LinearIndependent F
        (Option.elim · (Pi.single (0 : Fin (t + 1)) (1 : F)) (fun i : ↥T => normal i.val)) := by
  rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  constructor
  · intro htail c hc x
    rw [Fintype.sum_option] at hc
    have htail_sum :
        ∑ i : ↥T, c (some i) • Fin.tail (normal i.val) = 0 := by
      ext j
      have hj := congrFun hc j.succ
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Option.elim_none, Option.elim_some, Pi.single_eq_of_ne (Fin.succ_ne_zero j), mul_zero,
        zero_add] at hj
      simpa [Fin.tail] using hj
    have hsome : ∀ i : ↥T, c (some i) = 0 := htail _ htail_sum
    have hzero : c none = 0 := by
      have h0 := congrFun hc 0
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Option.elim_none, Option.elim_some, Pi.single_eq_same, mul_one, hsome, zero_mul,
        Finset.sum_const_zero, add_zero] at h0
      exact h0
    cases x with
    | none => exact hzero
    | some i => exact hsome i
  · intro hext c hc i
    let d : Option ↥T → F := fun x => Option.elim x (-∑ j : ↥T, c j * normal j.val 0) c
    have hd :
        ∑ x : Option ↥T, d x •
            Option.elim x (Pi.single (0 : Fin (t + 1)) (1 : F)) (fun j : ↥T => normal j.val) =
          0 := by
      rw [Fintype.sum_option]
      ext k
      induction k using Fin.cases with
      | zero =>
        simp only [d, Option.elim_none, Option.elim_some, Finset.sum_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, Pi.zero_apply, neg_add_cancel]
      | succ j =>
        have hj := congrFun hc j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.tail, Pi.zero_apply] at hj
        simp only [d, Option.elim_none, Option.elim_some, Finset.sum_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (Fin.succ_ne_zero j), mul_zero, zero_add,
          Pi.zero_apply, hj]
    exact hext d hd (some i)

/-- Secret-carrying point `Fin.cons s r : Fin (t + 1) → F` in `(t + 1)`-space: coordinate `0`
is the secret `s` and coordinates `1, …, t` hold randomness `r`. -/
@[expose] def blakleyMkPoint (s : F) (r : Fin t → F) : Fin (t + 1) → F :=
  Fin.cons s r

omit [Field F] in
@[simp]
theorem blakleyMkPoint_zero (s : F) (r : Fin t → F) : blakleyMkPoint s r 0 = s :=
  rfl

omit [Field F] in
@[simp]
theorem blakleyMkPoint_succ (s : F) (r : Fin t → F) (j : Fin t) :
    blakleyMkPoint s r j.succ = r j :=
  rfl

/-- Blakley hyperplane share of party `i` for secret `s` and random vector `r`: the inner product
`dotProduct (params.normal i) (blakleyMkPoint s r)`. -/
@[expose] def blakleyShare (params : BlakleyParams F t n) (r : Fin t → F) (s : F)
    (i : Fin n) : F :=
  dotProduct (params.normal i) (blakleyMkPoint s r)

/-- Additive homomorphism of Blakley sharing in both randomness and secret. -/
theorem blakleyShare_add (params : BlakleyParams F t n) (r₁ r₂ : Fin t → F) (s₁ s₂ : F)
    (i : Fin n) :
    blakleyShare params (r₁ + r₂) (s₁ + s₂) i =
      blakleyShare params r₁ s₁ i + blakleyShare params r₂ s₂ i := by
  have hpt : blakleyMkPoint (s₁ + s₂) (r₁ + r₂) =
      blakleyMkPoint s₁ r₁ + blakleyMkPoint s₂ r₂ := by
    ext j
    induction j using Fin.cases with
    | zero => rfl
    | succ k => rfl
  simp only [blakleyShare, hpt, dotProduct_add]

/-- Scalar-multiplication homomorphism of Blakley sharing. -/
theorem blakleyShare_smul (params : BlakleyParams F t n) (c : F) (r : Fin t → F) (s : F)
    (i : Fin n) :
    blakleyShare params (c • r) (c * s) i = c * blakleyShare params r s i := by
  have hpt : blakleyMkPoint (c * s) (c • r) = c • blakleyMkPoint s r := by
    ext j
    induction j using Fin.cases with
    | zero => simp [blakleyMkPoint]
    | succ k => simp [blakleyMkPoint]
  simp only [blakleyShare, hpt, dotProduct_smul, smul_eq_mul]

/-- Zero secret with zero randomness produces zero shares. -/
@[simp]
theorem blakleyShare_zero (params : BlakleyParams F t n) (i : Fin n) :
    blakleyShare params 0 0 i = 0 := by
  have hpt : blakleyMkPoint (0 : F) (0 : Fin t → F) = 0 := by
    ext j
    induction j using Fin.cases <;> rfl
  simp only [blakleyShare, hpt, dotProduct_zero]

/-- Point reconstruction on an exact `(t + 1)`-party coalition `S` by matrix inversion. -/
@[expose] noncomputable def blakleyReconstructPointOn (params : BlakleyParams F t n)
    (S : Finset (Fin n)) (hS : S.card = t + 1) (shares : ↥S → F) : Fin (t + 1) → F :=
  (blakleySubmatrix params.normal S hS)⁻¹ *ᵥ fun j => shares (S.orderIsoOfFin hS j)

/-- Secret reconstruction from an exact `(t + 1)`-party coalition `S` via coordinate `0` of the
unique hyperplane intersection point. -/
@[expose] noncomputable def blakleyReconstructOn (params : BlakleyParams F t n)
    (S : Finset (Fin n)) (hS : S.card = t + 1) (shares : ↥S → F) : F :=
  blakleyReconstructPointOn params S hS shares 0

/-- Geometric hyperplane intersection uniqueness: any point `p` satisfying the hyperplane equations
`dotProduct (params.normal i) p = blakleyShare params r s i` for all `i ∈ S` (`S.card = t + 1`)
must equal `blakleyMkPoint s r`. -/
theorem blakleyPoint_unique (params : BlakleyParams F t n) {S : Finset (Fin n)}
    (hS : S.card = t + 1) (r : Fin t → F) (s : F) {p : Fin (t + 1) → F}
    (hp : ∀ i ∈ S, dotProduct (params.normal i) p = blakleyShare params r s i) :
    p = blakleyMkPoint s r := by
  let M := blakleySubmatrix params.normal S hS
  have hmul : M *ᵥ p = M *ᵥ blakleyMkPoint s r := by
    ext j
    exact hp (S.orderIsoOfFin hS j).val (S.orderIsoOfFin hS j).property
  calc p = 1 *ᵥ p := by simp
    _ = (M⁻¹ * M) *ᵥ p := by rw [Matrix.nonsing_inv_mul M (params.det_isUnit S hS)]
    _ = M⁻¹ *ᵥ (M *ᵥ p) := by rw [Matrix.mulVec_mulVec]
    _ = M⁻¹ *ᵥ (M *ᵥ blakleyMkPoint s r) := by rw [hmul]
    _ = (M⁻¹ * M) *ᵥ blakleyMkPoint s r := by rw [← Matrix.mulVec_mulVec]
    _ = 1 *ᵥ blakleyMkPoint s r := by rw [Matrix.nonsing_inv_mul M (params.det_isUnit S hS)]
    _ = blakleyMkPoint s r := by simp

/-- Exact point recovery on any `(t + 1)`-party coalition. -/
theorem blakleyReconstructPointOn_share_eq (params : BlakleyParams F t n)
    (S : Finset (Fin n)) (hS : S.card = t + 1) (r : Fin t → F) (s : F) :
    blakleyReconstructPointOn params S hS (fun i => blakleyShare params r s i.val) =
      blakleyMkPoint s r := by
  let M := blakleySubmatrix params.normal S hS
  have hvec : (fun j => blakleyShare params r s (S.orderIsoOfFin hS j).val) =
      M *ᵥ blakleyMkPoint s r :=
    rfl
  change M⁻¹ *ᵥ (fun j => blakleyShare params r s (S.orderIsoOfFin hS j).val) = blakleyMkPoint s r
  rw [hvec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (params.det_isUnit S hS),
    Matrix.one_mulVec]

/-- Exact secret reconstruction on any `(t + 1)`-party coalition `S`. -/
theorem blakleyReconstructOn_share_eq (params : BlakleyParams F t n)
    (S : Finset (Fin n)) (hS : S.card = t + 1) (r : Fin t → F) (s : F) :
    blakleyReconstructOn params S hS (fun i => blakleyShare params r s i.val) = s := by
  simp only [blakleyReconstructOn, blakleyReconstructPointOn_share_eq, blakleyMkPoint_zero]

/-- Secret reconstruction from any coalition `S` with `t + 1 ≤ S.card`, restricting to a chosen
`(t + 1)`-element sub-coalition and returning `0` on smaller coalitions. -/
@[expose] noncomputable def blakleyReconstruct (params : BlakleyParams F t n)
    (S : Finset (Fin n)) (shares : ↥S → F) : F :=
  open Classical in
  if h : t + 1 ≤ S.card then
    let ex := Finset.exists_subset_card_eq h
    let S₀ := ex.choose
    blakleyReconstructOn params S₀ ex.choose_spec.right
      fun i => shares ⟨i.val, ex.choose_spec.left i.property⟩
  else
    0

/-- Any coalition of size at least `t + 1` reconstructs the exact secret. -/
theorem blakleyReconstruct_share_eq (params : BlakleyParams F t n)
    {S : Finset (Fin n)} (hS : t + 1 ≤ S.card) (r : Fin t → F) (s : F) :
    blakleyReconstruct params S (fun i => blakleyShare params r s i.val) = s := by
  classical
  simp only [blakleyReconstruct, hS, ↓reduceDIte]
  exact blakleyReconstructOn_share_eq params _ _ r s

/-- The `(t + 1)`-threshold access structure on `Fin n`. -/
@[expose] def blakleyAccessStructure (t n : ℕ) : AccessStructure (Fin n) :=
  AccessStructure.threshold (Fin n) (t + 1)

@[simp]
theorem blakleyAccessStructure_authorized_iff (t n : ℕ) (S : Finset (Fin n)) :
    (blakleyAccessStructure t n).authorized S ↔ t + 1 ≤ S.card :=
  Iff.rfl

private def blakleyShareZeroRestrictHom (params : BlakleyParams F t n) (T : Finset (Fin n)) :
    (Fin t → F) →+ (↥T → F) where
  toFun r i := blakleyShare params r 0 i.val
  map_zero' := by ext i; exact blakleyShare_zero params i.val
  map_add' r₁ r₂ := by
    ext i
    simpa using blakleyShare_add params r₁ r₂ 0 0 i.val

private theorem blakleyShareZeroRestrictHom_apply (params : BlakleyParams F t n)
    (T : Finset (Fin n)) (r : Fin t → F) (i : ↥T) :
    blakleyShareZeroRestrictHom params T r i = dotProduct (Fin.tail (params.normal i.val)) r := by
  simp only [blakleyShareZeroRestrictHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, blakleyShare,
    dotProduct, Fin.sum_univ_succ, blakleyMkPoint_zero, mul_zero, zero_add]
  rfl

private theorem blakleyShareZeroRestrictHom_surjective (params : BlakleyParams F t n)
    (T : Finset (Fin n)) (hT : T.card ≤ t) :
    Function.Surjective (blakleyShareZeroRestrictHom params T) := by
  let A : Matrix ↥T (Fin t) F := fun i => Fin.tail (params.normal i.val)
  have hrow : LinearIndependent F A.row := params.tail_linearIndependent T hT
  intro σ
  obtain ⟨r, hr⟩ := hrow.mulVec_surjective σ
  refine ⟨r, ?_⟩
  ext i
  rw [blakleyShareZeroRestrictHom_apply]
  exact congrFun hr i

private theorem blakleyShare_decompose (params : BlakleyParams F t n)
    (r : Fin t → F) (s : F) (i : Fin n) :
    blakleyShare params r s i = blakleyShare params 0 s i + blakleyShare params r 0 i := by
  have h := blakleyShare_add params 0 r s 0 i
  rwa [zero_add, add_zero] at h

/-- **Exact `t`-threshold marginal uniformity**: over a finite field `F`, under uniform randomness
`r : Fin t → F`, the joint share distribution of any coalition `T` with `T.card ≤ t` is uniform
over `↥T → F` and independent of the secret `s`. -/
theorem blakley_viewDist_eq_uniform [Fintype F] (params : BlakleyParams F t n)
    (T : Finset (Fin n)) (hT : T.card ≤ t) (s : F) :
    AccessStructure.viewDistOf (PMF.uniformOfFintype (Fin t → F))
        (blakleyShare params) T s =
      PMF.uniformOfFintype (↥T → F) := by
  have hshift :
      (fun r : Fin t → F => fun i : ↥T => blakleyShare params r s i.val) =
        (Equiv.addLeft (fun i : ↥T => blakleyShare params 0 s i.val)) ∘
          blakleyShareZeroRestrictHom params T := by
    ext r i
    exact blakleyShare_decompose params r s i.val
  change (PMF.uniformOfFintype (Fin t → F)).map
      (fun r : Fin t → F => fun i : ↥T => blakleyShare params r s i.val) = _
  rw [hshift, ← PMF.map_comp,
    Cslib.Probability.PMF.uniformOfFintype_map_addHom (blakleyShareZeroRestrictHom params T)
      (blakleyShareZeroRestrictHom_surjective params T hT),
    PMF.uniformOfFintype_map_equiv]

/-- For any translation-invariant key source `Q`, any coalition `T` with `T.card ≤ t` has identical
view distributions across arbitrary secrets `s₀, s₁ : F`. -/
theorem blakley_viewDist_eq (params : BlakleyParams F t n)
    {Q : PMF (Fin t → F)} (hQ : Q ∈ SourceClass.translationInvariant (Fin t → F))
    {T : Finset (Fin n)} (hT : ¬ (blakleyAccessStructure t n).authorized T)
    (s₀ s₁ : F) :
    AccessStructure.viewDistOf Q (blakleyShare params) T s₀ =
      AccessStructure.viewDistOf Q (blakleyShare params) T s₁ := by
  have hle : T.card ≤ t := Nat.lt_succ_iff.mp (not_le.mp hT)
  let diff : ↥T → F := fun i => blakleyShare params 0 (s₀ - s₁) i.val
  obtain ⟨δ, hδ⟩ := blakleyShareZeroRestrictHom_surjective params T hle diff
  refine AccessStructure.viewDistOf_eq_of_map_add_eq (hQ δ) fun r => ?_
  ext i
  have h1 := blakleyShare_decompose params r s₀ i.val
  have h2 := blakleyShare_decompose params (r + δ) s₁ i.val
  have hδi : blakleyShare params δ 0 i.val = blakleyShare params 0 (s₀ - s₁) i.val := congrFun hδ i
  have hrδ : blakleyShare params (r + δ) 0 i.val =
      blakleyShare params r 0 i.val + blakleyShare params δ 0 i.val := by
    simpa using blakleyShare_add params r δ 0 0 i.val
  have hs0 : blakleyShare params 0 s₀ i.val =
      blakleyShare params 0 s₁ i.val + blakleyShare params 0 (s₀ - s₁) i.val := by
    have ha := blakleyShare_add params 0 0 s₁ (s₀ - s₁) i.val
    rw [add_zero, add_sub_cancel] at ha
    exact ha
  rw [h1, h2, hrδ, hδi, hs0]
  ring

/-- Universal correctness predicate for Blakley secret sharing. -/
theorem blakley_perfectlyCorrect (params : BlakleyParams F t n) :
    PerfectlyCorrect (blakleyAccessStructure t n)
      (blakleyShare params) (blakleyReconstruct params) :=
  fun r s _ hS => blakleyReconstruct_share_eq params hS r s

/-- View-indistinguishability privacy of Blakley secret sharing over translation-invariant key
sources. -/
theorem blakley_viewIndist (params : BlakleyParams F t n) :
    ViewIndist (blakleyAccessStructure t n)
      (SourceClass.translationInvariant (Fin t → F)) (blakleyShare params) :=
  fun _ hQ _ hT s₀ s₁ => blakley_viewDist_eq params hQ hT s₀ s₁

/-- `AccessScheme` instantiation for `(t + 1, n)` Blakley secret sharing relative to
translation-invariant key sources. -/
@[expose] noncomputable def blakleyAccessScheme (params : BlakleyParams F t n) :
    AccessScheme F (Fin t → F) (Fin n) (fun _ => F) where
  access := blakleyAccessStructure t n
  sources := SourceClass.translationInvariant (Fin t → F)
  share := blakleyShare params
  reconstruct := blakleyReconstruct params
  correct := blakley_perfectlyCorrect params
  view_indist := blakley_viewIndist params

/-- Finite-field `AccessScheme` instantiation for `(t + 1, n)` Blakley secret sharing over uniform
randomness `Fin t → F`. -/
@[expose] noncomputable def blakleyUniformAccessScheme [Fintype F]
    (params : BlakleyParams F t n) :
    AccessScheme F (Fin t → F) (Fin n) (fun _ => F) where
  access := blakleyAccessStructure t n
  sources := {PMF.uniformOfFintype (Fin t → F)}
  share := blakleyShare params
  reconstruct := blakleyReconstruct params
  correct := blakley_perfectlyCorrect params
  view_indist P hP T hT s₀ s₁ := by
    rw [Set.mem_singleton_iff.mp hP]
    exact blakley_viewDist_eq params
      (SourceClass.uniformOfFintype_mem_translationInvariant (Fin t → F)) hT s₀ s₁

/-- Vanishing mutual information between secret and any unauthorized coalition's view under uniform
Blakley randomness. -/
theorem blakleyUniform_mutualInfo_eq_zero [Fintype F]
    (params : BlakleyParams F t n) (prior : PMF F) {T : Finset (Fin n)}
    (hT : T.card ≤ t) :
    mutualInfo (jointSecretView (PMF.uniformOfFintype (Fin t → F))
      (blakleyShare params) T prior) = 0 := by
  classical
  exact AccessScheme.mutualInfo_view_eq_zero (blakleyUniformAccessScheme params)
    (Set.mem_singleton _)
    (by simpa [blakleyUniformAccessScheme] using Nat.not_le_of_gt (Nat.lt_succ_of_le hT))
    prior

/-- Monotone span program realizing `params : BlakleyParams F t n` with `1` row per party. -/
@[expose] def blakleyMSP (params : BlakleyParams F t n) : MonotoneSpanProgram F (Fin n) where
  tailDim := t
  rowDim _ := 1
  matrix i _ := params.normal i

/-- Sharing under `blakleyMSP` coincides with `blakleyShare`. -/
theorem linearShare_blakleyMSP (params : BlakleyParams F t n) (r : Fin t → F) (s : F)
    (i : Fin n) :
    linearShare (blakleyMSP params) r s i ⟨0, Nat.zero_lt_one⟩ = blakleyShare params r s i :=
  rfl

private theorem blakley_sum_univ_one {M : Type*} [AddCommMonoid M]
    (params : BlakleyParams F t n) (i : Fin n) (f : Fin ((blakleyMSP params).rowDim i) → M) :
    ∑ x, f x = f ⟨0, Nat.zero_lt_one⟩ := by
  refine Finset.sum_eq_single (Fin.mk 0 Nat.zero_lt_one) (fun x _ hx => ?_) (fun hnot => ?_)
  · exact absurd (Fin.ext (by
      have hlt : x.val < 1 := x.isLt
      omega)) hx
  · exact absurd (Finset.mem_univ _) hnot

private theorem blakleyMSP_vecMul (params : BlakleyParams F t n) {i : Fin n}
    (w : Fin ((blakleyMSP params).rowDim i) → F) :
    w ᵥ* (blakleyMSP params).matrix i = w ⟨0, Nat.zero_lt_one⟩ • params.normal i := by
  rw [Matrix.vecMul_eq_sum, blakley_sum_univ_one]
  rfl

/-- `blakleyMSP params` accepts a coalition `S` iff `t + 1 ≤ S.card`. -/
theorem blakleyMSP_accepts_iff (params : BlakleyParams F t n) (S : Finset (Fin n)) :
    (blakleyMSP params).Accepts S ↔ t + 1 ≤ S.card := by
  classical
  rw [MonotoneSpanProgram.accepts_iff_exists_vecMul]
  constructor
  · rintro ⟨w, hw⟩
    by_contra hlt
    have hle : S.card ≤ t := Nat.lt_succ_iff.mp (not_le.mp hlt)
    have hw' : (∑ i : ↥S, w i ⟨0, Nat.zero_lt_one⟩ • params.normal i.val) =
        Pi.single (M := fun _ => F) (0 : Fin (t + 1)) (1 : F) := by
      have hw0 := hw
      simp only [blakleyMSP_vecMul, MonotoneSpanProgram.target] at hw0
      exact hw0
    have htail_sum : ∑ i : ↥S, w i ⟨0, Nat.zero_lt_one⟩ • Fin.tail (params.normal i.val) = 0 := by
      ext j
      have hj := congrFun hw' j.succ
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne (Fin.succ_ne_zero j)] at hj
      simpa [Fin.tail] using hj
    have hw0 : ∀ i : ↥S, w i ⟨0, Nat.zero_lt_one⟩ = 0 :=
      (Fintype.linearIndependent_iff.mp (params.tail_linearIndependent S hle)) _ htail_sum
    have h0 := congrFun hw' 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hw0, zero_mul,
      Finset.sum_const_zero, Pi.single_eq_same] at h0
    exact zero_ne_one h0
  · intro hS
    obtain ⟨S₀, hsub, hS₀⟩ := Finset.exists_subset_card_eq hS
    let M := blakleySubmatrix params.normal S₀ hS₀
    have hdet : IsUnit M.det := params.det_isUnit S₀ hS₀
    let v : Fin (t + 1) → F := Mᵀ⁻¹ *ᵥ Pi.single 0 (1 : F)
    have hv : v ᵥ* M = Pi.single 0 (1 : F) := by
      rw [← Matrix.mulVec_transpose,
        show Mᵀ *ᵥ v = Mᵀ *ᵥ (Mᵀ⁻¹ *ᵥ Pi.single 0 (1 : F)) from rfl,
        Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv Mᵀ (by simpa [Matrix.det_transpose] using hdet),
        Matrix.one_mulVec]
    let g : Fin n → Fin (t + 1) → F := fun i =>
      if hi : i ∈ S₀ then v ((S₀.orderIsoOfFin hS₀).symm ⟨i, hi⟩) • params.normal i else 0
    let w : (i : ↥S) → Fin ((blakleyMSP params).rowDim i.val) → F := fun i _ =>
      if hi : i.val ∈ S₀ then v ((S₀.orderIsoOfFin hS₀).symm ⟨i.val, hi⟩) else 0
    refine ⟨w, ?_⟩
    have hcoe : (∑ i : ↥S, w i ᵥ* (blakleyMSP params).matrix i.val) = ∑ i : ↥S, g i.val := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [blakleyMSP_vecMul]
      change (w i ⟨0, Nat.zero_lt_one⟩) • params.normal i.val = g i.val
      dsimp only [w, g]
      split_ifs
      · rfl
      · exact zero_smul F _
    rw [hcoe, Finset.sum_coe_sort S g, ← Finset.sum_subset hsub (fun i _ hni => by simp [g, hni]),
      ← Finset.sum_coe_sort S₀ g]
    have hg₀ :
        (∑ i : ↥S₀, g i.val) =
          ∑ i : ↥S₀, v ((S₀.orderIsoOfFin hS₀).symm i) • params.normal i.val := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [g, i.property]
    rw [hg₀, ← (S₀.orderIsoOfFin hS₀).toEquiv.sum_comp]
    have hsimp :
        (∑ i : Fin (t + 1),
            v ((S₀.orderIsoOfFin hS₀).symm ((S₀.orderIsoOfFin hS₀).toEquiv i)) •
              params.normal ((S₀.orderIsoOfFin hS₀).toEquiv i).val) =
          ∑ j : Fin (t + 1), v j • params.normal (S₀.orderIsoOfFin hS₀ j).val := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [OrderIso.coe_toEquiv]
      rw [OrderIso.symm_apply_apply]
    have htarg :
        (blakleyMSP params).target = Pi.single (M := fun _ => F) (0 : Fin (t + 1)) (1 : F) :=
      rfl
    rw [hsimp, htarg]
    ext k
    have hvk := congrFun hv k
    simpa [M, blakleySubmatrix, Matrix.vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using hvk

/-- The monotone span program `blakleyMSP params` recognizes `blakleyAccessStructure t n`. -/
theorem blakleyMSP_accessStructure (params : BlakleyParams F t n) :
    (blakleyMSP params).accessStructure = blakleyAccessStructure t n := by
  ext S
  exact blakleyMSP_accepts_iff params S

end Blakley

end Cslib.Crypto.Protocols.SecretSharing
