/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Sources
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Linear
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

## Scope

This is **not** a verbatim formalization of Blakley's 1979 vector/projective-subspace scheme (in
which a secret is represented by a point in a hyperplane intersection / 1D subspace and shares are
randomly sampled subspaces containing it, p. 314). The exact differences in this module are:

* **Fixed public normals (`BlakleyParams`):** the hyperplane normal vectors
  `params.normal : Fin n → Fin (t + 1) → F` are fixed parameters shared across deals rather than
  sampled freshly as subspaces per sharing.
* **Encoded and reconstructed object:** the secret is a field element `s : F` placed in coordinate
  `0` of `Fin.cons s r : Fin (t + 1) → F` (reconstruction recovers `s` via the unique intersection
  point of `t + 1` affine hyperplanes), rather than a 1D subspace.
* **Shares:** party `i` receives the scalar affine offset
  `dotProduct (params.normal i) (Fin.cons s r) : F`, specifying the affine hyperplane
  `{p | dotProduct (params.normal i) p = share i}` passing through `Fin.cons s r`.
* **Privacy guarantee & infinite-field vacuity:** exact `t`-threshold privacy
  (`blakley_viewDist_eq_uniform`, `blakley_viewDist_eq`) relies on uniform (or
  translation-invariant) tail coordinates `r : Fin t → F` together with
  `params.tail_linearIndependent` (every `≤ t` truncated tail normals are linearly independent in
  `Fin t → F`). Unique recovery relies on `params.det_isUnit` (every `t + 1` normals have unit
  determinant). Note that when `F` is infinite and `t ≥ 1`, no translation-invariant `PMF` on
  `Fin t → F` exists (`SourceClass.translationInvariant (Fin t → F) = ∅`), so
  `blakleyAccessScheme` and `blakley_viewDist_eq` hold vacuously for privacy over infinite fields
  while correctness still holds universally; use `blakleyUniformAccessScheme` and
  `blakley_viewDist_eq_uniform` over finite fields.

## Construction

Given party normal vectors `normal : Fin n → Fin (t + 1) → F` and a secret `s : F` with
randomness `r : Fin t → F`:

* `blakleyShare params r s i` gives party `i` the affine hyperplane constant
  `dotProduct (params.normal i) (Fin.cons s r)`.
* `BlakleyParams F t n` packages the two standard general-position requirements:
  1. **Reconstruction (`det_isUnit`):** any `t + 1` party normals form an invertible
     `(t + 1) × (t + 1)` matrix (`IsUnit (blakleySubmatrix normal S hS).det`), so their
     hyperplanes intersect at the unique point `Fin.cons s r` (`blakleyPoint_unique`,
     `blakleyReconstructPointOn_share_eq`, `blakleyReconstruct_share_eq`).
  2. **Secrecy / target avoidance (`tail_linearIndependent`):** for any `T` with `T.card ≤ t`, the
     truncated tail normals `fun i : T => Fin.tail (normal i.val)` are linearly independent in
     `Fin t → F` — equivalently (`linearIndependent_tail_iff_cons_e0`), the unit secret vector
     `e₀ = Pi.single 0 1` together with `{normal i : i ∈ T}` is linearly independent.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.blakleySubmatrix`,
  `Cslib.Crypto.Protocols.SecretSharing.blakleyTailSubmatrix`: square normal submatrices.
* `Cslib.Crypto.Protocols.SecretSharing.BlakleyParams`: general-position parameter bundle.
* `Cslib.Crypto.Protocols.SecretSharing.blakleyShare`,
  `Cslib.Crypto.Protocols.SecretSharing.blakleyReconstructPointOn`,
  `Cslib.Crypto.Protocols.SecretSharing.blakleyReconstruct`: geometric sharing and matrix-inverse
  point and secret reconstruction.
* `Cslib.Crypto.Protocols.SecretSharing.blakleyAccessScheme`,
  `Cslib.Crypto.Protocols.SecretSharing.blakleyUniformAccessScheme`: threshold `AccessScheme`
  instantiations over `AccessStructure.threshold (Fin n) (t + 1)`.
* `Cslib.Crypto.Protocols.SecretSharing.blakleyMSP`: `MonotoneSpanProgram` embedding.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.blakleyTailLinearIndependent_of_card_eq`: convenience
  criterion lifting `t`-subset determinant invertibility to all coalitions of size `≤ t`.
* `Cslib.Crypto.Protocols.SecretSharing.linearIndependent_tail_iff_cons_e0`: tail linear
  independence equals linear independence of `{e₀} ∪ {normal i : i ∈ T}`.
* `Cslib.Crypto.Protocols.SecretSharing.blakleyPoint_unique`,
  `Cslib.Crypto.Protocols.SecretSharing.blakleyReconstructPointOn_share_eq`,
  `Cslib.Crypto.Protocols.SecretSharing.blakleyReconstruct_share_eq`: geometric hyperplane
  intersection uniqueness and exact matrix-inverse point and secret reconstruction.
* `Cslib.Crypto.Protocols.SecretSharing.blakleyShare_add`,
  `Cslib.Crypto.Protocols.SecretSharing.blakleyShare_smul`,
  `Cslib.Crypto.Protocols.SecretSharing.blakleyShare_zero`: additive, scalar, and zero
  homomorphisms.
* `Cslib.Crypto.Protocols.SecretSharing.blakley_viewDist_eq_uniform`,
  `Cslib.Crypto.Protocols.SecretSharing.blakley_viewDist_eq`: exact `t`-threshold privacy
  (uniform marginal views over finite fields and secret-independence for any translation-invariant
  key source, vacuously empty when `F` is infinite and `t ≥ 1`).
* `Cslib.Crypto.Protocols.SecretSharing.linearShare_blakleyMSP`,
  `Cslib.Crypto.Protocols.SecretSharing.blakleyMSP_accepts_iff`,
  `Cslib.Crypto.Protocols.SecretSharing.blakleyMSP_accessStructure`: sharing coincidence and
  recognition of `AccessStructure.threshold (Fin n) (t + 1)` by `blakleyMSP params`.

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
    Matrix.linearIndependent_row_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (hdet T' hT'))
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

/-- Blakley hyperplane share of party `i` for secret `s` and random vector `r`: the inner product
`dotProduct (params.normal i) (Fin.cons s r)`. -/
@[expose] def blakleyShare (params : BlakleyParams F t n) (r : Fin t → F) (s : F)
    (i : Fin n) : F :=
  dotProduct (params.normal i) (Fin.cons s r)

/-- Additive homomorphism of Blakley sharing in both randomness and secret. -/
theorem blakleyShare_add (params : BlakleyParams F t n) (r₁ r₂ : Fin t → F) (s₁ s₂ : F)
    (i : Fin n) :
    blakleyShare params (r₁ + r₂) (s₁ + s₂) i =
      blakleyShare params r₁ s₁ i + blakleyShare params r₂ s₂ i := by
  change dotProduct (params.normal i) (Matrix.vecCons (s₁ + s₂) (r₁ + r₂)) = _
  rw [← Matrix.cons_add_cons, dotProduct_add]
  rfl

/-- Scalar-multiplication homomorphism of Blakley sharing. -/
theorem blakleyShare_smul (params : BlakleyParams F t n) (c : F) (r : Fin t → F) (s : F)
    (i : Fin n) :
    blakleyShare params (c • r) (c * s) i = c * blakleyShare params r s i := by
  change dotProduct (params.normal i) (Matrix.vecCons (c • s) (c • r)) = _
  rw [← Matrix.smul_cons, dotProduct_smul, smul_eq_mul]
  rfl

/-- Zero secret with zero randomness produces zero shares. -/
@[simp]
theorem blakleyShare_zero (params : BlakleyParams F t n) (i : Fin n) :
    blakleyShare params 0 0 i = 0 := by
  simpa using blakleyShare_smul params 0 0 0 i

/-- Point reconstruction on an exact `(t + 1)`-party coalition `S` by matrix inversion. -/
@[expose] noncomputable def blakleyReconstructPointOn (params : BlakleyParams F t n)
    (S : Finset (Fin n)) (hS : S.card = t + 1) (shares : ↥S → F) : Fin (t + 1) → F :=
  (blakleySubmatrix params.normal S hS)⁻¹ *ᵥ fun j => shares (S.orderIsoOfFin hS j)

/-- Geometric hyperplane intersection uniqueness: any point `p` satisfying the hyperplane equations
`dotProduct (params.normal i) p = blakleyShare params r s i` for all `i ∈ S` (`S.card = t + 1`)
must equal `Fin.cons s r`. -/
theorem blakleyPoint_unique (params : BlakleyParams F t n) {S : Finset (Fin n)}
    (hS : S.card = t + 1) (r : Fin t → F) (s : F) {p : Fin (t + 1) → F}
    (hp : ∀ i ∈ S, dotProduct (params.normal i) p = blakleyShare params r s i) :
    p = Fin.cons s r := by
  let M := blakleySubmatrix params.normal S hS
  have hmul : M *ᵥ p = M *ᵥ Fin.cons s r := by
    ext j
    exact hp (S.orderIsoOfFin hS j).val (S.orderIsoOfFin hS j).property
  exact (Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det M).mpr (params.det_isUnit S hS))) hmul

/-- Exact point recovery on any `(t + 1)`-party coalition. -/
theorem blakleyReconstructPointOn_share_eq (params : BlakleyParams F t n)
    (S : Finset (Fin n)) (hS : S.card = t + 1) (r : Fin t → F) (s : F) :
    blakleyReconstructPointOn params S hS (fun i => blakleyShare params r s i.val) =
      Fin.cons s r := by
  let M := blakleySubmatrix params.normal S hS
  have hvec : (fun j => blakleyShare params r s (S.orderIsoOfFin hS j).val) =
      M *ᵥ Fin.cons s r :=
    rfl
  change M⁻¹ *ᵥ (fun j => blakleyShare params r s (S.orderIsoOfFin hS j).val) = Fin.cons s r
  rw [hvec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (params.det_isUnit S hS),
    Matrix.one_mulVec]

/-- Secret reconstruction from any coalition `S` with `t + 1 ≤ S.card`, restricting to a chosen
`(t + 1)`-element sub-coalition and returning `0` on smaller coalitions. -/
@[expose] noncomputable def blakleyReconstruct (params : BlakleyParams F t n)
    (S : Finset (Fin n)) (shares : ↥S → F) : F :=
  open Classical in
  if h : t + 1 ≤ S.card then
    let ex := Finset.exists_subset_card_eq h
    blakleyReconstructPointOn params ex.choose ex.choose_spec.right
      (fun i => shares ⟨i.val, ex.choose_spec.left i.property⟩) 0
  else
    0

/-- Any coalition of size at least `t + 1` reconstructs the exact secret. -/
theorem blakleyReconstruct_share_eq (params : BlakleyParams F t n)
    {S : Finset (Fin n)} (hS : t + 1 ≤ S.card) (r : Fin t → F) (s : F) :
    blakleyReconstruct params S (fun i => blakleyShare params r s i.val) = s := by
  classical
  simp only [blakleyReconstruct, hS, ↓reduceDIte]
  exact congrFun (blakleyReconstructPointOn_share_eq params _ _ r s) 0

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
    dotProduct, Fin.sum_univ_succ, Fin.cons_zero, mul_zero, zero_add]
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

/-- For any translation-invariant key source `Q`, any unauthorized coalition `T` (`T.card ≤ t`)
has identical view distributions across arbitrary secrets `s₀, s₁ : F`.

When `F` is infinite and `t ≥ 1`, `SourceClass.translationInvariant (Fin t → F) = ∅`, so this
statement holds vacuously over infinite fields; see `blakley_viewDist_eq_uniform` over finite
fields. -/
theorem blakley_viewDist_eq (params : BlakleyParams F t n)
    {Q : PMF (Fin t → F)} (hQ : Q ∈ SourceClass.translationInvariant (Fin t → F))
    {T : Finset (Fin n)} (hT : ¬ (AccessStructure.threshold (Fin n) (t + 1)).authorized T)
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

/-- `AccessScheme` instantiation for `(t + 1, n)` Blakley secret sharing relative to
translation-invariant key sources.

Over an infinite field `F` with `t ≥ 1`, `SourceClass.translationInvariant (Fin t → F) = ∅`, so
privacy is vacuous while correctness holds universally; use `blakleyUniformAccessScheme` over
finite fields. -/
@[expose] noncomputable def blakleyAccessScheme (params : BlakleyParams F t n) :
    AccessScheme F (Fin t → F) (Fin n) (fun _ => F) where
  access := AccessStructure.threshold (Fin n) (t + 1)
  sources := SourceClass.translationInvariant (Fin t → F)
  share := blakleyShare params
  reconstruct := blakleyReconstruct params
  correct r s _ hS := blakleyReconstruct_share_eq params hS r s
  view_indist _ hQ _ hT s₀ s₁ := blakley_viewDist_eq params hQ hT s₀ s₁

/-- Finite-field `AccessScheme` instantiation for `(t + 1, n)` Blakley secret sharing over uniform
randomness `Fin t → F`. -/
@[expose] noncomputable def blakleyUniformAccessScheme [Fintype F]
    (params : BlakleyParams F t n) :
    AccessScheme F (Fin t → F) (Fin n) (fun _ => F) :=
  (blakleyAccessScheme params).monoSources
    (Set.singleton_subset_iff.mpr (SourceClass.uniformOfFintype_mem_translationInvariant _))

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

/-- `blakleyMSP params` accepts a coalition `S` iff `t + 1 ≤ S.card`. -/
theorem blakleyMSP_accepts_iff (params : BlakleyParams F t n) (S : Finset (Fin n)) :
    (blakleyMSP params).Accepts S ↔ t + 1 ≤ S.card := by
  classical
  constructor
  · intro hacc
    rw [MonotoneSpanProgram.accepts_iff_exists_vecMul] at hacc
    change ∃ w : (i : ↥S) → Fin 1 → F,
      (∑ i : ↥S, w i ᵥ* Matrix.of (fun _ : Fin 1 => params.normal i.val)) = Pi.single 0 1 at hacc
    obtain ⟨w, hw⟩ := hacc
    simp only [Matrix.vecMul_eq_sum, Fin.sum_univ_one] at hw
    by_contra hlt
    have htail : ∑ i : ↥S, w i 0 • Fin.tail (params.normal i.val) = 0 := by
      ext j
      simpa [Fin.tail, Pi.single_eq_of_ne (Fin.succ_ne_zero j)] using congrFun hw j.succ
    have hw0 : ∀ i : ↥S, w i 0 = 0 :=
      (Fintype.linearIndependent_iff.mp
        (params.tail_linearIndependent S (Nat.lt_succ_iff.mp (not_le.mp hlt)))) _ htail
    exact (zero_ne_one : (0 : F) ≠ 1) (by simpa [hw0] using congrFun hw (0 : Fin (t + 1)))
  · intro hS
    obtain ⟨S₀, hsub, hS₀⟩ := Finset.exists_subset_card_eq hS
    refine (blakleyMSP params).accepts_mono hsub ?_
    rw [MonotoneSpanProgram.accepts_iff_exists_vecMul]
    change ∃ w : (i : ↥S₀) → Fin 1 → F,
      (∑ i : ↥S₀, w i ᵥ* Matrix.of (fun _ : Fin 1 => params.normal i.val)) = Pi.single 0 1
    let M := blakleySubmatrix params.normal S₀ hS₀
    have hinv : M⁻¹.row 0 ᵥ* M = Pi.single 0 1 := by
      rw [← Matrix.row_mul_eq_vecMul_row, Matrix.nonsing_inv_mul M (params.det_isUnit S₀ hS₀)]
      ext k
      exact Matrix.one_eq_pi_single
    refine ⟨fun i _ => M⁻¹ 0 ((S₀.orderIsoOfFin hS₀).symm i), ?_⟩
    simp only [Matrix.vecMul_eq_sum, Fin.sum_univ_one]
    rw [← hinv, Matrix.vecMul_eq_sum, ← (S₀.orderIsoOfFin hS₀).toEquiv.sum_comp]
    simp only [OrderIso.coe_toEquiv, OrderIso.symm_apply_apply]
    rfl

/-- The monotone span program `blakleyMSP params` recognizes
`AccessStructure.threshold (Fin n) (t + 1)`. -/
theorem blakleyMSP_accessStructure (params : BlakleyParams F t n) :
    (blakleyMSP params).accessStructure = AccessStructure.threshold (Fin n) (t + 1) := by
  ext S
  exact blakleyMSP_accepts_iff params S

end Blakley

end Cslib.Crypto.Protocols.SecretSharing
