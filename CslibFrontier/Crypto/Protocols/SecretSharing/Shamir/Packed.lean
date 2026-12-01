/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Packed Shamir Secret Sharing (Franklin–Yung Ramp Scheme)

This module formalizes Franklin–Yung (1992) packed Shamir secret sharing over a field `F`,
generalizing Shamir's threshold scheme ([Shamir1979]) to share a vector `secrets : SecretIdx → F` of
`ℓ = |SecretIdx|` secrets in a single degree-`d` polynomial with privacy threshold `t` and
reconstruction threshold `d + 1` (`t + ℓ ≤ d + 1`, `d < |Party|`).

1. **Packed Polynomial Construction & SIMD Reconstruction:**
   - Given disjoint injective evaluation maps `params.secretPoint : SecretIdx → F` and
     `params.partyPoint : Party → F`, `packPoly params r secrets` adds the Lagrange interpolant
     `packBasePoly params secrets` (matching `secrets` at `params.secretPoint`) to
     `vanishSecrets params * tailPolynomial params.paddingDim r`, where
     `params.paddingDim = params.degree + 1 - |SecretIdx|` (`≥ params.privacyThreshold`).
   - Every polynomial `packPoly params r secrets` has degree at most `params.degree` and evaluates
     to `secrets j` at `params.secretPoint j`.
   - From any coalition `S : Finset Party` of size at least `params.degree + 1`, `packReconstruct`
     recovers the entire vector `secrets` via Lagrange interpolation
     (`packReconstruct_packShare_eq`).
   - Taking `SecretIdx = Unit` with `secretPoint () = 0` and `degree = privacyThreshold` recovers
     standard `Shamir.share` (`packShare_ofShamirParams`).

2. **SIMD Additive & Multiplicative Homomorphisms:**
   - `packPoly`, `packShare`, and `packReconstruct` are `F`-linear in both secrets and randomness
     (`packShare_add`, `packShare_smul`, `packReconstruct_add_packShare`).
   - Multiplying two degree-`≤ d` sharing polynomials yields a polynomial of degree at most `2 * d`
     whose values at `secretPoint j` equal the coordinatewise Hadamard product `s₁ j * s₂ j`
     (`eval_packPoly_mul_secretPoint`, `degree_packPoly_mul_lt`), so any coalition `S` with
     `2 * params.degree + 1 ≤ S.card` reconstructs `fun j => s₁ j * s₂ j`
     (`packReconstruct_mul_packShare_eq`).

3. **Exact `t`-Threshold Privacy & Ramp-Gap Non-Uniformity:**
   - For every coalition `T` with `T.card ≤ params.privacyThreshold`, `packInterpRandomness`
     interpolates a padding vector matching arbitrary target shares `σ : T → F`
     (`packShare_packInterpRandomness`), making the zero-secret restriction homomorphism
     `packZeroRestrictHom params T` surjective.
   - Over a finite field `F`, uniform sampling of `PackedRandomness params` induces the exact
     uniform distribution on `T → F`, independent of `secrets`
     (`uniformOfFintype_map_restrict_packShare`, `viewDist_packShare_eq`).
   - At the tight ramp-parameter choice `t + ℓ = d + 1` over a finite field (`1 < |F|`), any larger
     coalition `U` with `t < U.card` receives a non-uniform joint distribution
     (`packShare_not_uniform_of_threshold_lt`), and mixed interpolation over `SecretIdx ⊕ Party`
     exposes a fixed linear relation on secrets and shares
     (`eval_secretPoint_eq_sum_eval_basis_mixed`).

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.Shamir.PackedParams`: ramp parameters with disjoint
  injective secret and party evaluation points.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.PackedRandomness`: tail padding coefficients of
  dimension `params.degree + 1 - Fintype.card SecretIdx`.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.packPoly`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.packShare`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.packReconstruct`: packed polynomial, party share,
  and SIMD vector reconstruction.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.packInterpRandomness`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.packZeroRestrictHom`: Lagrange share interpolation
  and zero-secret restriction homomorphism for `T.card ≤ params.privacyThreshold`.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.Shamir.eval_packPoly_secretPoint`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.degree_packPoly_lt`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.packReconstruct_packShare_eq`: correctness and SIMD
  reconstruction from any `params.degree + 1` parties.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.packReconstruct_add_packShare`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.packReconstruct_mul_packShare_eq`: SIMD additive and
  Hadamard-multiplicative homomorphism.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.uniformOfFintype_map_restrict_packShare`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.viewDist_packShare_eq`: exact `t`-threshold
  information-theoretic privacy.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.packShare_not_uniform_of_threshold_lt`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.eval_secretPoint_eq_sum_eval_basis_mixed`:
  ramp-gap non-uniformity and mixed linear relation beyond `params.privacyThreshold`.

## References

* [A. Shamir, *How to Share a Secret*][Shamir1979].
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.Shamir

open Cslib.Probability Finset

section Params

/-- Parameters for packed Shamir secret sharing of `Fintype.card SecretIdx` secrets across
`Fintype.card Party` parties, with privacy threshold `privacyThreshold` and sharing polynomial
degree bound `degree`. -/
structure PackedParams (F : Type*) [Zero F] (SecretIdx Party : Type*)
    [Fintype SecretIdx] [Fintype Party] where
  /-- Privacy threshold `t`: any coalition of at most `t` parties learns nothing. -/
  privacyThreshold : ℕ
  /-- Sharing polynomial degree bound `d`: any `d + 1` parties reconstruct all secrets. -/
  degree : ℕ
  /-- Ramp dimension bound `t + ℓ ≤ d + 1`, leaving at least `t` padding degrees of freedom. -/
  privacyThreshold_add_card_le : privacyThreshold + Fintype.card SecretIdx ≤ degree + 1
  /-- Standard availability condition `d < |Party|` so all parties together can reconstruct. -/
  degree_lt_card : degree < Fintype.card Party
  /-- Public evaluation point assigned to each packed secret coordinate. -/
  secretPoint : SecretIdx → F
  /-- Distinct secret coordinates receive distinct evaluation points. -/
  secretPoint_injective : Function.Injective secretPoint
  /-- Public evaluation point assigned to each party. -/
  partyPoint : Party → F
  /-- Distinct parties receive distinct evaluation points. -/
  partyPoint_injective : Function.Injective partyPoint
  /-- Secret evaluation points and party evaluation points are disjoint. -/
  disjoint_points : ∀ j i, secretPoint j ≠ partyPoint i

namespace PackedParams

variable {F SecretIdx Party : Type*} [Zero F] [Fintype SecretIdx] [Fintype Party]

/-- Number of random padding degrees of freedom: `params.degree + 1 - Fintype.card SecretIdx`. -/
@[expose] def paddingDim (params : PackedParams F SecretIdx Party) : ℕ :=
  params.degree + 1 - Fintype.card SecretIdx

theorem card_secretIdx_le_degree_succ (params : PackedParams F SecretIdx Party) :
    Fintype.card SecretIdx ≤ params.degree + 1 :=
  le_trans (Nat.le_add_left _ _) params.privacyThreshold_add_card_le

theorem privacyThreshold_le_paddingDim (params : PackedParams F SecretIdx Party) :
    params.privacyThreshold ≤ params.paddingDim := by
  have h := params.privacyThreshold_add_card_le
  dsimp [paddingDim]
  omega

/-- Combined evaluation point map on `SecretIdx ⊕ Party`. -/
@[expose] def allPoint (params : PackedParams F SecretIdx Party) : SecretIdx ⊕ Party → F :=
  Sum.elim params.secretPoint params.partyPoint

@[simp] theorem allPoint_inl (params : PackedParams F SecretIdx Party) (j : SecretIdx) :
    params.allPoint (Sum.inl j) = params.secretPoint j := rfl

@[simp] theorem allPoint_inr (params : PackedParams F SecretIdx Party) (i : Party) :
    params.allPoint (Sum.inr i) = params.partyPoint i := rfl

theorem allPoint_injective (params : PackedParams F SecretIdx Party) :
    Function.Injective params.allPoint := by
  rintro (j₁ | i₁) (j₂ | i₂) h
  · exact congrArg Sum.inl (params.secretPoint_injective h)
  · exact absurd h (params.disjoint_points j₁ i₂)
  · exact absurd h.symm (params.disjoint_points j₂ i₁)
  · exact congrArg Sum.inr (params.partyPoint_injective h)

/-- Embed standard Shamir parameters into packed parameters with a single secret (`Unit`)
evaluated at `0`. -/
@[expose] def ofShamirParams (params : Params F Party) : PackedParams F Unit Party where
  privacyThreshold := params.threshold
  degree := params.threshold
  privacyThreshold_add_card_le := by simp
  degree_lt_card := params.threshold_lt_card
  secretPoint _ := 0
  secretPoint_injective := fun _ _ _ => rfl
  partyPoint := params.point
  partyPoint_injective := params.point_injective
  disjoint_points _ i h := (params.point_nonzero i) h.symm

end PackedParams

/-- Padding coefficient vector in `Fin params.paddingDim → F`. -/
abbrev PackedRandomness {F SecretIdx Party : Type*} [Zero F] [Fintype SecretIdx] [Fintype Party]
    (params : PackedParams F SecretIdx Party) :=
  Fin params.paddingDim → F

end Params

section Sharing

variable {F SecretIdx Party : Type*} [Field F] [Fintype SecretIdx] [Fintype Party]

/-- Base Lagrange interpolant matching `secrets` at `params.secretPoint`. -/
@[expose] noncomputable def packBasePoly (params : PackedParams F SecretIdx Party)
    (secrets : SecretIdx → F) : _root_.Polynomial F :=
  open scoped Classical in
  _root_.Lagrange.interpolate Finset.univ params.secretPoint secrets

@[simp] theorem packBasePoly_eval (params : PackedParams F SecretIdx Party)
    (secrets : SecretIdx → F) (j : SecretIdx) :
    (packBasePoly params secrets).eval (params.secretPoint j) = secrets j := by
  classical
  simpa [packBasePoly] using
    (_root_.Lagrange.eval_interpolate_at_node
      (s := Finset.univ)
      (v := params.secretPoint)
      (r := secrets)
      params.secretPoint_injective.injOn
      (Finset.mem_univ j))

theorem packBasePoly_degree_lt (params : PackedParams F SecretIdx Party)
    (secrets : SecretIdx → F) :
    (packBasePoly params secrets).degree < Fintype.card SecretIdx := by
  classical
  simpa [packBasePoly] using
    (_root_.Lagrange.degree_interpolate_lt
      (s := Finset.univ)
      (v := params.secretPoint)
      (r := secrets)
      params.secretPoint_injective.injOn)

@[simp] theorem packBasePoly_zero (params : PackedParams F SecretIdx Party) :
    packBasePoly params 0 = 0 := by
  classical
  simp [packBasePoly, _root_.Lagrange.interpolate_apply]

theorem packBasePoly_add (params : PackedParams F SecretIdx Party)
    (s₁ s₂ : SecretIdx → F) :
    packBasePoly params (s₁ + s₂) = packBasePoly params s₁ + packBasePoly params s₂ := by
  classical
  simp only [packBasePoly, _root_.Lagrange.interpolate_apply, map_add]

theorem packBasePoly_smul (params : PackedParams F SecretIdx Party) (c : F)
    (secrets : SecretIdx → F) :
    packBasePoly params (c • secrets) = c • packBasePoly params secrets := by
  classical
  simp only [packBasePoly, _root_.Lagrange.interpolate_apply, Pi.smul_apply, smul_eq_mul, map_mul,
    _root_.Polynomial.smul_eq_C_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem packBasePoly_sum {ι : Type*} (S : Finset ι) (params : PackedParams F SecretIdx Party)
    (s : ι → SecretIdx → F) :
    packBasePoly params (∑ k ∈ S, s k) = ∑ k ∈ S, packBasePoly params (s k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih =>
    rw [Finset.sum_insert hnot, packBasePoly_add, ih, Finset.sum_insert hnot]

/-- Monic vanishing polynomial `∏ j, (X - C (params.secretPoint j))` over the secret evaluation
points. -/
@[expose] noncomputable def vanishSecrets (params : PackedParams F SecretIdx Party) :
    _root_.Polynomial F :=
  ∏ j : SecretIdx, (_root_.Polynomial.X - _root_.Polynomial.C (params.secretPoint j))

@[simp] theorem vanishSecrets_eval_secretPoint (params : PackedParams F SecretIdx Party)
    (j : SecretIdx) :
    (vanishSecrets params).eval (params.secretPoint j) = 0 := by
  rw [vanishSecrets, _root_.Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

theorem vanishSecrets_eval_partyPoint_ne_zero (params : PackedParams F SecretIdx Party)
    (i : Party) :
    (vanishSecrets params).eval (params.partyPoint i) ≠ 0 := by
  rw [vanishSecrets, _root_.Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro j _
  simp only [_root_.Polynomial.eval_sub, _root_.Polynomial.eval_X, _root_.Polynomial.eval_C]
  exact sub_ne_zero.mpr (params.disjoint_points j i).symm

theorem vanishSecrets_ne_zero (params : PackedParams F SecretIdx Party) :
    vanishSecrets params ≠ 0 := by
  rw [vanishSecrets, Finset.prod_ne_zero_iff]
  intro j _
  exact _root_.Polynomial.X_sub_C_ne_zero (params.secretPoint j)

theorem vanishSecrets_natDegree (params : PackedParams F SecretIdx Party) :
    (vanishSecrets params).natDegree = Fintype.card SecretIdx := by
  rw [vanishSecrets,
    _root_.Polynomial.natDegree_prod _ _
      (fun j _ => _root_.Polynomial.X_sub_C_ne_zero (params.secretPoint j))]
  simp

/-- Packed Shamir sharing polynomial of degree at most `params.degree` encoding `secrets` at
`params.secretPoint` using padding randomness `r`. -/
@[expose] noncomputable def packPoly (params : PackedParams F SecretIdx Party)
    (r : PackedRandomness params) (secrets : SecretIdx → F) : _root_.Polynomial F :=
  packBasePoly params secrets +
    vanishSecrets params * Polynomial.tailPolynomial params.paddingDim r

@[simp] theorem eval_packPoly_secretPoint (params : PackedParams F SecretIdx Party)
    (r : PackedRandomness params) (secrets : SecretIdx → F) (j : SecretIdx) :
    (packPoly params r secrets).eval (params.secretPoint j) = secrets j := by
  simp [packPoly]

theorem degree_packPoly_lt (params : PackedParams F SecretIdx Party)
    (r : PackedRandomness params) (secrets : SecretIdx → F) :
    (packPoly params r secrets).degree < ((params.degree + 1 : ℕ) : WithBot ℕ) := by
  have hbase : (packBasePoly params secrets).degree < ((params.degree + 1 : ℕ) : WithBot ℕ) :=
    (packBasePoly_degree_lt params secrets).trans_le
      (by exact_mod_cast params.card_secretIdx_le_degree_succ)
  have htailDeg :
      (vanishSecrets params * Polynomial.tailPolynomial params.paddingDim r).degree <
        ((params.degree + 1 : ℕ) : WithBot ℕ) := by
    by_cases htail : Polynomial.tailPolynomial (F := F) params.paddingDim r = 0
    · rw [htail, mul_zero, _root_.Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · have hmulNe :
          vanishSecrets params * Polynomial.tailPolynomial params.paddingDim r ≠ 0 :=
        mul_ne_zero (vanishSecrets_ne_zero params) htail
      rw [_root_.Polynomial.degree_eq_natDegree hmulNe]
      have htailLt :
          (Polynomial.tailPolynomial (F := F) params.paddingDim r).natDegree <
            params.paddingDim := by
        have hd := Polynomial.tailPolynomial_degree_lt (F := F) params.paddingDim r
        rw [_root_.Polynomial.degree_eq_natDegree htail] at hd
        exact Nat.cast_lt.mp hd
      refine Nat.cast_lt.mpr ((_root_.Polynomial.natDegree_mul_le).trans_lt ?_)
      rw [vanishSecrets_natDegree]
      have hcard := params.card_secretIdx_le_degree_succ
      dsimp [PackedParams.paddingDim] at htailLt ⊢
      omega
  exact (_root_.Polynomial.degree_add_le _ _).trans_lt (max_lt hbase htailDeg)

theorem natDegree_packPoly_le (params : PackedParams F SecretIdx Party)
    (r : PackedRandomness params) (secrets : SecretIdx → F) :
    (packPoly params r secrets).natDegree ≤ params.degree := by
  by_cases h0 : packPoly params r secrets = 0
  · simp [h0]
  · have hd := degree_packPoly_lt params r secrets
    rw [_root_.Polynomial.degree_eq_natDegree h0] at hd
    exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hd)

/-- Packed Shamir share held by party `i`. -/
@[expose] noncomputable def packShare (params : PackedParams F SecretIdx Party)
    (r : PackedRandomness params) (secrets : SecretIdx → F) (i : Party) : F :=
  (packPoly params r secrets).eval (params.partyPoint i)

theorem packPoly_ofShamirParams (params : Params F Party)
    (r : PackedRandomness (PackedParams.ofShamirParams params)) (s : Unit → F) :
    packPoly (PackedParams.ofShamirParams params) r s =
      Polynomial.sharingPolynomial (s ()) (Polynomial.tailPolynomial params.threshold r) := by
  have hbase :
      packBasePoly (PackedParams.ofShamirParams params) s = _root_.Polynomial.C (s ()) := by
    classical
    simp [packBasePoly, _root_.Lagrange.interpolate_apply, _root_.Lagrange.basis,
      PackedParams.ofShamirParams]
  have hvan : vanishSecrets (PackedParams.ofShamirParams params) = _root_.Polynomial.X := by
    simp [vanishSecrets, PackedParams.ofShamirParams]
  rw [packPoly, hbase, hvan, Polynomial.sharingPolynomial]
  rfl

/-- Standard `Shamir.share` coincides with `packShare` at `PackedParams.ofShamirParams`. -/
theorem packShare_ofShamirParams (params : Params F Party)
    (r : PackedRandomness (PackedParams.ofShamirParams params)) (s : Unit → F) (i : Party) :
    packShare (PackedParams.ofShamirParams params) r s i =
      share params r (s ()) i := by
  rw [packShare, packPoly_ofShamirParams]
  rfl

/-- Reconstruct all `SecretIdx` secrets in SIMD from a coalition `S`'s shares `σ : S → F` by
evaluating the Lagrange interpolant at `params.secretPoint`. -/
noncomputable def packReconstruct (params : PackedParams F SecretIdx Party)
    (S : Finset Party) (σ : S → F) (j : SecretIdx) : F :=
  open scoped Classical in
  (_root_.Lagrange.interpolate S.attach (fun i : S => params.partyPoint i) σ).eval
    (params.secretPoint j)

private theorem partyPoint_injOn_attach (params : PackedParams F SecretIdx Party)
    (S : Finset Party) :
    Set.InjOn (fun i : S => params.partyPoint i) (S.attach : Finset S) := by
  intro i _ j _ hij
  exact Subtype.ext (params.partyPoint_injective hij)

/-- Reconstructing values of any polynomial of degree `< S.card` recovers its evaluations at
`params.secretPoint`. -/
theorem packReconstruct_eq_eval_of_degree_lt (params : PackedParams F SecretIdx Party)
    (S : Finset Party) {p : _root_.Polynomial F} (hp : p.degree < S.card) (j : SecretIdx) :
    packReconstruct params S (fun i => p.eval (params.partyPoint i)) j =
      p.eval (params.secretPoint j) := by
  classical
  have hdeg : p.degree < #(S.attach : Finset S) := by simpa using hp
  rw [packReconstruct, ← _root_.Lagrange.eq_interpolate (partyPoint_injOn_attach params S) hdeg]

/-- **SIMD Packed Reconstruction**: any coalition `S` of size at least `params.degree + 1`
reconstructs every secret coordinate `j` from its shares. -/
theorem packReconstruct_packShare_eq (params : PackedParams F SecretIdx Party)
    (r : PackedRandomness params) (secrets : SecretIdx → F)
    {S : Finset Party} (hS : params.degree + 1 ≤ S.card) :
    packReconstruct params S (fun i => packShare params r secrets i) = secrets := by
  ext j
  have hdeg : (packPoly params r secrets).degree < S.card :=
    (degree_packPoly_lt params r secrets).trans_le (by exact_mod_cast hS)
  exact (packReconstruct_eq_eval_of_degree_lt params S hdeg j).trans
    (eval_packPoly_secretPoint params r secrets j)

/-- The full party set `Finset.univ` always reconstructs all packed secrets. -/
theorem packReconstruct_univ_packShare_eq (params : PackedParams F SecretIdx Party)
    (r : PackedRandomness params) (secrets : SecretIdx → F) :
    packReconstruct params Finset.univ (fun i => packShare params r secrets i) = secrets :=
  packReconstruct_packShare_eq params r secrets (by
    rw [Finset.card_univ]
    exact Nat.succ_le_of_lt params.degree_lt_card)

end Sharing

section Homomorphism

variable {F SecretIdx Party : Type*} [Field F] [Fintype SecretIdx] [Fintype Party]

@[simp] theorem packPoly_zero (params : PackedParams F SecretIdx Party) :
    packPoly params 0 0 = 0 := by
  simp [packPoly]

theorem packPoly_add (params : PackedParams F SecretIdx Party)
    (r₁ r₂ : PackedRandomness params) (s₁ s₂ : SecretIdx → F) :
    packPoly params (r₁ + r₂) (s₁ + s₂) =
      packPoly params r₁ s₁ + packPoly params r₂ s₂ := by
  simp only [packPoly, packBasePoly_add, Polynomial.tailPolynomial_add, mul_add]
  ring

theorem packPoly_smul (params : PackedParams F SecretIdx Party) (c : F)
    (r : PackedRandomness params) (secrets : SecretIdx → F) :
    packPoly params (c • r) (c • secrets) = c • packPoly params r secrets := by
  simp only [packPoly, packBasePoly_smul, Polynomial.tailPolynomial_smul, smul_add,
    mul_smul_comm]

theorem packPoly_sum {ι : Type*} (S : Finset ι) (params : PackedParams F SecretIdx Party)
    (r : ι → PackedRandomness params) (s : ι → SecretIdx → F) :
    packPoly params (∑ k ∈ S, r k) (∑ k ∈ S, s k) = ∑ k ∈ S, packPoly params (r k) (s k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih =>
    rw [Finset.sum_insert hnot, Finset.sum_insert hnot, packPoly_add, ih, Finset.sum_insert hnot]

@[simp] theorem packShare_zero (params : PackedParams F SecretIdx Party) (i : Party) :
    packShare params 0 0 i = 0 := by
  simp [packShare]

theorem packShare_add (params : PackedParams F SecretIdx Party)
    (r₁ r₂ : PackedRandomness params) (s₁ s₂ : SecretIdx → F) (i : Party) :
    packShare params (r₁ + r₂) (s₁ + s₂) i =
      packShare params r₁ s₁ i + packShare params r₂ s₂ i := by
  simp [packShare, packPoly_add]

theorem packShare_smul (params : PackedParams F SecretIdx Party) (c : F)
    (r : PackedRandomness params) (secrets : SecretIdx → F) (i : Party) :
    packShare params (c • r) (c • secrets) i = c * packShare params r secrets i := by
  simp [packShare, packPoly_smul]

theorem packShare_sum {ι : Type*} (S : Finset ι) (params : PackedParams F SecretIdx Party)
    (r : ι → PackedRandomness params) (s : ι → SecretIdx → F) (i : Party) :
    packShare params (∑ k ∈ S, r k) (∑ k ∈ S, s k) i =
      ∑ k ∈ S, packShare params (r k) (s k) i := by
  simp [packShare, packPoly_sum, _root_.Polynomial.eval_finsetSum]

@[simp] theorem packReconstruct_zero (params : PackedParams F SecretIdx Party)
    (S : Finset Party) :
    packReconstruct params S (0 : S → F) = 0 := by
  classical
  ext j
  simp [packReconstruct, _root_.Lagrange.interpolate_apply]

theorem packReconstruct_add (params : PackedParams F SecretIdx Party)
    (S : Finset Party) (σ₁ σ₂ : S → F) :
    packReconstruct params S (σ₁ + σ₂) =
      packReconstruct params S σ₁ + packReconstruct params S σ₂ := by
  classical
  ext j
  simp [packReconstruct, _root_.Lagrange.interpolate_apply, add_mul, Finset.sum_add_distrib]

theorem packReconstruct_smul (params : PackedParams F SecretIdx Party)
    (S : Finset Party) (c : F) (σ : S → F) :
    packReconstruct params S (c • σ) = c • packReconstruct params S σ := by
  classical
  ext j
  simp only [packReconstruct, _root_.Lagrange.interpolate_apply, _root_.Polynomial.eval_finsetSum,
    _root_.Polynomial.eval_mul, _root_.Polynomial.eval_C, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem packReconstruct_sum {ι : Type*} (T : Finset ι)
    (params : PackedParams F SecretIdx Party) (S : Finset Party) (σ : ι → S → F) :
    packReconstruct params S (∑ k ∈ T, σ k) =
      ∑ k ∈ T, packReconstruct params S (σ k) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih =>
    rw [Finset.sum_insert hnot, packReconstruct_add, ih, Finset.sum_insert hnot]

/-- Reconstructing pointwise sums of packed shares recovers `s₁ + s₂`. -/
theorem packReconstruct_add_packShare (params : PackedParams F SecretIdx Party)
    (r₁ r₂ : PackedRandomness params) (s₁ s₂ : SecretIdx → F)
    {S : Finset Party} (hS : params.degree + 1 ≤ S.card) :
    packReconstruct params S
        (fun i => packShare params r₁ s₁ i + packShare params r₂ s₂ i) =
      s₁ + s₂ := by
  have hcongr :
      (fun i : S => packShare params r₁ s₁ i + packShare params r₂ s₂ i) =
        fun i : S => packShare params (r₁ + r₂) (s₁ + s₂) i := by
    ext i
    exact (packShare_add params r₁ r₂ s₁ s₂ i).symm
  rw [hcongr]
  exact packReconstruct_packShare_eq params (r₁ + r₂) (s₁ + s₂) hS

/-- The product of two packed sharing polynomials evaluates to the Hadamard product `s₁ j * s₂ j`
at `params.secretPoint j`. -/
theorem eval_packPoly_mul_secretPoint (params : PackedParams F SecretIdx Party)
    (r₁ r₂ : PackedRandomness params) (s₁ s₂ : SecretIdx → F) (j : SecretIdx) :
    (packPoly params r₁ s₁ * packPoly params r₂ s₂).eval (params.secretPoint j) =
      s₁ j * s₂ j := by
  simp [_root_.Polynomial.eval_mul]

/-- The product of two packed sharing polynomials evaluates to the pointwise share product at each
party's evaluation point `params.partyPoint i`. -/
theorem eval_packPoly_mul_partyPoint (params : PackedParams F SecretIdx Party)
    (r₁ r₂ : PackedRandomness params) (s₁ s₂ : SecretIdx → F) (i : Party) :
    (packPoly params r₁ s₁ * packPoly params r₂ s₂).eval (params.partyPoint i) =
      packShare params r₁ s₁ i * packShare params r₂ s₂ i := by
  simp [packShare, _root_.Polynomial.eval_mul]

/-- The product of two packed sharing polynomials has degree `< 2 * params.degree + 1`. -/
theorem degree_packPoly_mul_lt (params : PackedParams F SecretIdx Party)
    (r₁ r₂ : PackedRandomness params) (s₁ s₂ : SecretIdx → F) :
    (packPoly params r₁ s₁ * packPoly params r₂ s₂).degree <
      ((2 * params.degree + 1 : ℕ) : WithBot ℕ) := by
  by_cases h0 : packPoly params r₁ s₁ * packPoly params r₂ s₂ = 0
  · rw [h0, _root_.Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · rw [_root_.Polynomial.degree_eq_natDegree h0]
    refine Nat.cast_lt.mpr ((_root_.Polynomial.natDegree_mul_le).trans_lt ?_)
    have h1 := natDegree_packPoly_le params r₁ s₁
    have h2 := natDegree_packPoly_le params r₂ s₂
    omega

/-- **SIMD Multiplicative (Hadamard) Homomorphism**: any coalition `S` with
`2 * params.degree + 1 ≤ S.card` reconstructs the coordinatewise product `fun j => s₁ j * s₂ j`
from pointwise share products. -/
theorem packReconstruct_mul_packShare_eq (params : PackedParams F SecretIdx Party)
    (r₁ r₂ : PackedRandomness params) (s₁ s₂ : SecretIdx → F)
    {S : Finset Party} (hS : 2 * params.degree + 1 ≤ S.card) :
    packReconstruct params S
        (fun i => packShare params r₁ s₁ i * packShare params r₂ s₂ i) =
      fun j => s₁ j * s₂ j := by
  ext j
  have hcongr :
      (fun i : S => packShare params r₁ s₁ i * packShare params r₂ s₂ i) =
        fun i : S =>
          (packPoly params r₁ s₁ * packPoly params r₂ s₂).eval (params.partyPoint i) := by
    ext i
    exact (eval_packPoly_mul_partyPoint params r₁ r₂ s₁ s₂ i).symm
  rw [hcongr]
  have hdeg : (packPoly params r₁ s₁ * packPoly params r₂ s₂).degree < S.card :=
    (degree_packPoly_mul_lt params r₁ r₂ s₁ s₂).trans_le (by exact_mod_cast hS)
  exact (packReconstruct_eq_eval_of_degree_lt params S hdeg j).trans
    (eval_packPoly_mul_secretPoint params r₁ r₂ s₁ s₂ j)

/-- When `2 * params.degree < Fintype.card Party`, reconstructing pointwise share products over all
parties recovers `fun j => s₁ j * s₂ j`. -/
theorem packReconstruct_univ_mul_packShare_eq (params : PackedParams F SecretIdx Party)
    (h2d : 2 * params.degree < Fintype.card Party)
    (r₁ r₂ : PackedRandomness params) (s₁ s₂ : SecretIdx → F) :
    packReconstruct params Finset.univ
        (fun i => packShare params r₁ s₁ i * packShare params r₂ s₂ i) =
      fun j => s₁ j * s₂ j :=
  packReconstruct_mul_packShare_eq params r₁ r₂ s₁ s₂ (by
    rw [Finset.card_univ]
    exact Nat.succ_le_of_lt h2d)

end Homomorphism

section Privacy

variable {F SecretIdx Party : Type*} [Field F] [Fintype SecretIdx] [Fintype Party]

private noncomputable def packInterpTailPolynomial (params : PackedParams F SecretIdx Party)
    (T : Finset Party) (secrets : SecretIdx → F) (σ : T → F) : _root_.Polynomial F :=
  open scoped Classical in
  _root_.Lagrange.interpolate T.attach (fun i : T => params.partyPoint i)
    (fun i : T =>
      (σ i - (packBasePoly params secrets).eval (params.partyPoint i)) /
        (vanishSecrets params).eval (params.partyPoint i))

private theorem packInterpTailPolynomial_eval (params : PackedParams F SecretIdx Party)
    (T : Finset Party) (secrets : SecretIdx → F) (σ : T → F) (i : T) :
    (packInterpTailPolynomial params T secrets σ).eval (params.partyPoint i) =
      (σ i - (packBasePoly params secrets).eval (params.partyPoint i)) /
        (vanishSecrets params).eval (params.partyPoint i) := by
  classical
  simpa [packInterpTailPolynomial] using
    (_root_.Lagrange.eval_interpolate_at_node
      (s := T.attach)
      (v := fun j : T => params.partyPoint j)
      (r := fun j : T =>
        (σ j - (packBasePoly params secrets).eval (params.partyPoint j)) /
          (vanishSecrets params).eval (params.partyPoint j))
      (partyPoint_injOn_attach params T)
      (Finset.mem_attach T i))

private theorem packInterpTailPolynomial_degree_lt (params : PackedParams F SecretIdx Party)
    (T : Finset Party) (hT : T.card ≤ params.privacyThreshold)
    (secrets : SecretIdx → F) (σ : T → F) :
    (packInterpTailPolynomial params T secrets σ).degree < params.paddingDim := by
  classical
  refine lt_of_lt_of_le
    (_root_.Lagrange.degree_interpolate_lt
      (s := T.attach)
      (v := fun i : T => params.partyPoint i)
      (r := fun i : T =>
        (σ i - (packBasePoly params secrets).eval (params.partyPoint i)) /
          (vanishSecrets params).eval (params.partyPoint i))
      (partyPoint_injOn_attach params T))
    ?_
  simpa using le_trans hT params.privacyThreshold_le_paddingDim

/-- Padding coefficient vector in `PackedRandomness params` matching target coalition shares
`σ : T → F` for any coalition `T` of size at most `params.privacyThreshold`. -/
noncomputable def packInterpRandomness (params : PackedParams F SecretIdx Party)
    (T : Finset Party) (hT : T.card ≤ params.privacyThreshold)
    (secrets : SecretIdx → F) (σ : T → F) : PackedRandomness params :=
  _root_.Polynomial.degreeLTEquiv F params.paddingDim
    ⟨packInterpTailPolynomial params T secrets σ,
      _root_.Polynomial.mem_degreeLT.mpr
        (packInterpTailPolynomial_degree_lt params T hT secrets σ)⟩

private theorem tailPolynomial_packInterpRandomness (params : PackedParams F SecretIdx Party)
    (T : Finset Party) (hT : T.card ≤ params.privacyThreshold)
    (secrets : SecretIdx → F) (σ : T → F) :
    Polynomial.tailPolynomial params.paddingDim
        (packInterpRandomness params T hT secrets σ) =
      packInterpTailPolynomial params T secrets σ := by
  simp [packInterpRandomness, Polynomial.tailPolynomial]

/-- Sharing `secrets` with `packInterpRandomness params T hT secrets σ` produces `σ i` at every
party `i : T`. -/
@[simp] theorem packShare_packInterpRandomness (params : PackedParams F SecretIdx Party)
    (T : Finset Party) (hT : T.card ≤ params.privacyThreshold)
    (secrets : SecretIdx → F) (σ : T → F) (i : T) :
    packShare params (packInterpRandomness params T hT secrets σ) secrets i = σ i := by
  rw [packShare, packPoly, _root_.Polynomial.eval_add, _root_.Polynomial.eval_mul,
    tailPolynomial_packInterpRandomness, packInterpTailPolynomial_eval]
  have hnz := vanishSecrets_eval_partyPoint_ne_zero params i
  field_simp [hnz]
  ring

/-- Additive group homomorphism restricting a zero-secret packed sharing to coalition `T`. -/
noncomputable def packZeroRestrictHom (params : PackedParams F SecretIdx Party)
    (T : Finset Party) : PackedRandomness params →+ (T → F) where
  toFun r i := packShare params r 0 i
  map_zero' := by ext i; exact packShare_zero params i
  map_add' r₁ r₂ := by
    ext i
    simpa using packShare_add params r₁ r₂ 0 0 i

/-- For any coalition `T` with `T.card ≤ params.privacyThreshold`, `packZeroRestrictHom params T`
is surjective. -/
theorem packZeroRestrictHom_surjective (params : PackedParams F SecretIdx Party)
    (T : Finset Party) (hT : T.card ≤ params.privacyThreshold) :
    Function.Surjective (packZeroRestrictHom params T) := by
  intro σ
  refine ⟨packInterpRandomness params T hT 0 σ, ?_⟩
  ext i
  exact packShare_packInterpRandomness params T hT 0 σ i

/-- **Exact `t`-Threshold Privacy**: over a finite field `F`, for any coalition `T` of size at
most `params.privacyThreshold` and any secret vector `secrets : SecretIdx → F`, the joint
distribution of `T`'s shares under uniform `PackedRandomness params` is uniform on `T → F`. -/
theorem uniformOfFintype_map_restrict_packShare [Fintype F] [DecidableEq Party]
    (params : PackedParams F SecretIdx Party) (T : Finset Party)
    (hT : T.card ≤ params.privacyThreshold) (secrets : SecretIdx → F) :
    (PMF.uniformOfFintype (PackedRandomness params)).map
        (fun r (i : T) => packShare params r secrets i) =
      PMF.uniformOfFintype (T → F) := by
  have hshift :
      (fun r (i : T) => packShare params r secrets i) =
        (Equiv.addLeft (fun i : T => packShare params 0 secrets i)) ∘
          packZeroRestrictHom params T := by
    ext r i
    have hadd := packShare_add params 0 r secrets 0 i
    rw [zero_add, add_zero] at hadd
    exact hadd
  rw [hshift, ← PMF.map_comp,
    Cslib.Probability.PMF.uniformOfFintype_map_addHom (packZeroRestrictHom params T)
      (packZeroRestrictHom_surjective params T hT),
    PMF.uniformOfFintype_map_equiv]

/-- Any two secret vectors induce identical share distributions on every coalition `T` with
`T.card ≤ params.privacyThreshold`. -/
theorem viewDist_packShare_eq [Fintype F] (params : PackedParams F SecretIdx Party)
    (T : Finset Party) (hT : T.card ≤ params.privacyThreshold) (s₀ s₁ : SecretIdx → F) :
    viewDistOf (PMF.uniformOfFintype (PackedRandomness params)) (packShare params) T s₀ =
      viewDistOf (PMF.uniformOfFintype (PackedRandomness params)) (packShare params) T s₁ := by
  classical
  unfold viewDistOf
  rw [uniformOfFintype_map_restrict_packShare params T hT s₀,
    uniformOfFintype_map_restrict_packShare params T hT s₁]

/-- **Ramp-Gap Non-Uniformity**: at the tight ramp choice `t + ℓ = d + 1` over a finite field
with `1 < Fintype.card F`, no coalition `U` with `params.privacyThreshold < U.card` receives a
uniform share distribution on `U → F`. -/
theorem packShare_not_uniform_of_threshold_lt [Fintype F]
    [DecidableEq Party]
    (params : PackedParams F SecretIdx Party)
    (htight : params.privacyThreshold + Fintype.card SecretIdx = params.degree + 1)
    (hF : 1 < Fintype.card F) (U : Finset Party)
    (hU : params.privacyThreshold < U.card) (secrets : SecretIdx → F) :
    (PMF.uniformOfFintype (PackedRandomness params)).map
        (fun r (i : U) => packShare params r secrets i) ≠
      PMF.uniformOfFintype (U → F) := by
  classical
  intro heq
  let f : PackedRandomness params → U → F := fun r i => packShare params r secrets i
  have hmem :
      ∀ y : U → F, y ∈ ((PMF.uniformOfFintype (PackedRandomness params)).map f).support :=
    fun y => by rw [heq]; exact PMF.mem_support_uniformOfFintype y
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨r, _, hr⟩ := (PMF.mem_support_map_iff f _ y).mp (hmem y)
    exact ⟨r, hr⟩
  have hle : Fintype.card (U → F) ≤ Fintype.card (PackedRandomness params) :=
    Fintype.card_le_of_surjective f hsurj
  have hpad : params.paddingDim = params.privacyThreshold := by
    dsimp [PackedParams.paddingDim]
    omega
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hpad] at hle
  exact (Nat.pow_lt_pow_right hF hU).not_ge hle

/-- **Mixed Secret–Party Linear Relation**: for any subsets `S_sec ⊆ SecretIdx` and `S_pty ⊆ Party`
whose combined size is at least `params.degree + 1`, the packed polynomial's evaluation at any
point `x : F` (in particular at a secret point `params.secretPoint j₀` or another party point) is a
fixed linear combination of `{secrets j : j ∈ S_sec}` and `{packShare params r secrets i : i ∈
S_pty}`. -/
theorem eval_packPoly_eq_sum_eval_basis_mixed [DecidableEq SecretIdx] [DecidableEq Party]
    (params : PackedParams F SecretIdx Party)
    (S_sec : Finset SecretIdx) (S_pty : Finset Party)
    (hS : params.degree + 1 ≤ S_sec.card + S_pty.card)
    (r : PackedRandomness params) (secrets : SecretIdx → F) (x : F) :
    (packPoly params r secrets).eval x =
      ∑ j ∈ S_sec,
        (_root_.Lagrange.basis
          (S_sec.map Function.Embedding.inl ∪ S_pty.map Function.Embedding.inr)
          params.allPoint (Sum.inl j)).eval x * secrets j +
      ∑ i ∈ S_pty,
        (_root_.Lagrange.basis
          (S_sec.map Function.Embedding.inl ∪ S_pty.map Function.Embedding.inr)
          params.allPoint (Sum.inr i)).eval x * packShare params r secrets i := by
  classical
  let M : Finset (SecretIdx ⊕ Party) :=
    S_sec.map Function.Embedding.inl ∪ S_pty.map Function.Embedding.inr
  have hdisj :
      Disjoint (S_sec.map Function.Embedding.inl) (S_pty.map Function.Embedding.inr) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rcases Finset.mem_map.mp ha with ⟨j, _, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨i, _, h⟩
    cases h
  have hMcard : params.degree + 1 ≤ M.card := by
    dsimp [M]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    exact hS
  have hdeg : (packPoly params r secrets).degree < M.card :=
    (degree_packPoly_lt params r secrets).trans_le (by exact_mod_cast hMcard)
  have hlin := Lagrange.eval_eq_sum_eval_basis_mul_eval
    (params.allPoint_injective.injOn (s := (M : Set (SecretIdx ⊕ Party)))) hdeg x
  dsimp [M] at hlin
  rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map] at hlin
  simpa [Function.Embedding.inl_apply, Function.Embedding.inr_apply, packShare] using hlin

/-- Specialization of `eval_packPoly_eq_sum_eval_basis_mixed` at `params.secretPoint j₀`, exposing
the exact linear relation between `secrets j₀`, the other secrets, and any coalition `U` with
`params.degree + 1 ≤ (Finset.univ.erase j₀).card + U.card`. -/
theorem eval_secretPoint_eq_sum_eval_basis_mixed [DecidableEq SecretIdx] [DecidableEq Party]
    (params : PackedParams F SecretIdx Party)
    (j₀ : SecretIdx) (U : Finset Party)
    (hU : params.degree + 1 ≤ (Finset.univ.erase j₀).card + U.card)
    (r : PackedRandomness params) (secrets : SecretIdx → F) :
    secrets j₀ =
      ∑ j ∈ Finset.univ.erase j₀,
        (_root_.Lagrange.basis
          ((Finset.univ.erase j₀).map Function.Embedding.inl ∪ U.map Function.Embedding.inr)
          params.allPoint (Sum.inl j)).eval (params.secretPoint j₀) * secrets j +
      ∑ i ∈ U,
        (_root_.Lagrange.basis
          ((Finset.univ.erase j₀).map Function.Embedding.inl ∪ U.map Function.Embedding.inr)
          params.allPoint (Sum.inr i)).eval (params.secretPoint j₀) *
          packShare params r secrets i := by
  simpa only [eval_packPoly_secretPoint] using
    eval_packPoly_eq_sum_eval_basis_mixed params (Finset.univ.erase j₀) U hU r secrets
      (params.secretPoint j₀)

end Privacy

end Cslib.Crypto.Protocols.SecretSharing.Shamir
