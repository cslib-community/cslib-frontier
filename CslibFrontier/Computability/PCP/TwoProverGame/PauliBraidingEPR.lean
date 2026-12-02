/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.PauliBraidingDefect
public import CslibFrontier.Foundations.Quantum.PauliEPR
import CslibFrontier.Computability.PCP.TwoProverGame.Naimark
import CslibFrontier.Foundations.Quantum.Algebra.Expect
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Joint extraction for the Pauli braiding game

After applying both local isometries, consistency of the rounded measurements
and the generator intertwining estimates give agreement of the two ideal Pauli
families. Their paired average projects onto the EPR subspace.

The same isometries compare each player's measured basis observables, averaged
over the dummy as in [Natarajan and Vidick, equation (11)][NatarajanVidick2017]
(arXiv:1610.03574v1, p. 18), with the corresponding ideal observables on the
extracted registers. When returning from the dilation to the original spaces,
a local ancilla projection commutes with the opposite player's rounded
observable. The part in the projection's range is bounded by the rounding
error. The orthogonal part is bounded by the disagreement between the players'
rounded observables. Their squared norms add before the Pauli intertwining
error is included.

## Main results

* `Cslib.PCP.norm_sub_extractedEprProjection_sq_le`: squared norm outside the EPR subspace
  from a pair of local intertwining estimates.
* `Cslib.PCP.exists_pauliBraidingExtraction`: one pair of local isometries controls
  the EPR leakage and the two players' observable errors for arbitrary
  finite-dimensional tensor-product strategies.

## References

* [A. Natarajan and T. Vidick, *A quantum linearity test for robustly verifying
  entanglement*][NatarajanVidick2017]
-/

public section

namespace Cslib.PCP

open Matrix Finset Quantum
open scoped BigOperators Kronecker ComplexOrder InnerProductSpace MatrixOrder
  Matrix.Norms.L2Operator Real

private abbrev BraidingAnswer := (Bool × Bool) ⊕ Bool

private theorem isometry_kronecker {I K L M : Type*} [Fintype L] [Fintype M]
    [DecidableEq I] [DecidableEq K]
    {V : Matrix L I ℂ} {W : Matrix M K ℂ} (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) :
    (V ⊗ₖ W)ᴴ * (V ⊗ₖ W) = 1 := by
  simp only [conjTranspose_kronecker, ← mul_kronecker_mul, hV, hW, one_kronecker_one]

private theorem sub_kronecker {I J K L : Type*} (A B : Matrix I J ℂ) (C : Matrix K L ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C :=
  Matrix.ext fun ⟨_, _⟩ ⟨_, _⟩ => sub_mul ..

private theorem kronecker_sub {I J K L : Type*} (A : Matrix I J ℂ) (B C : Matrix K L ℂ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C :=
  Matrix.ext fun ⟨_, _⟩ ⟨_, _⟩ => mul_sub ..

private theorem squared_disagreement_after_local_isometries
    {I K L M : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]
    (ψ : EuclideanSpace ℂ (I × K)) (hψ : ‖ψ‖ = 1)
    (V : Matrix L I ℂ) (W : Matrix M K ℂ) (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1)
    (A : Matrix I I ℂ) (B : Matrix K K ℂ) (A' : Matrix L L ℂ) (B' : Matrix M M ℂ) :
    let T := V ⊗ₖ W
    let D := (kroneckerOne A' - oneKronecker B') * T
    let DA := V * A - A' * V
    let DB := W * B - B' * W
    let φ := AlgState.vector ψ hψ
    ‖(WithLp.toLp 2 (D *ᵥ ψ.ofLp) : EuclideanSpace ℂ (L × M))‖ ^ 2 ≤
      3 * ((φ (kroneckerOne (DAᴴ * DA))).re +
        φ.norm (kroneckerOne A - oneKronecker B) ^ 2 +
        (φ (oneKronecker (DBᴴ * DB))).re) := by
  intro T D DA DB φ
  let C := kroneckerOne (κ := K) A - oneKronecker (ι := I) B
  have hD : D = T * C + V ⊗ₖ DB - DA ⊗ₖ W := by
    simp only [D, T, C, DA, DB, Matrix.sub_mul, Matrix.mul_sub, sub_kronecker, kronecker_sub,
      kroneckerOne_apply, oneKronecker_apply, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  let applyState (E : Matrix (L × M) (I × K) ℂ) : EuclideanSpace ℂ (L × M) :=
    WithLp.toLp 2 (E *ᵥ ψ.ofLp)
  let u := applyState (DA ⊗ₖ W)
  let v := applyState (T * C)
  let w := applyState (V ⊗ₖ DB)
  have htriangle : ‖v + w - u‖ ^ 2 ≤ 3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
    have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
      ((norm_sub_le (v + w) u).trans (add_le_add_left (norm_add_le v w) ‖u‖))
    nlinarith only [hs, sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖u‖ - ‖w‖), sq_nonneg (‖v‖ - ‖w‖)]
  have hu : ‖u‖ ^ 2 = (φ (kroneckerOne (DAᴴ * DA))).re := by
    rw [norm_toLp_mulVec_sq_eq, AlgState.vector_apply, conjTranspose_kronecker,
      ← mul_kronecker_mul, hW, kroneckerOne_apply]
  have hv : ‖v‖ ^ 2 = φ.norm C ^ 2 := by
    rw [norm_toLp_mulVec_sq_eq, AlgState.norm_sq, AlgState.vector_apply,
      Matrix.star_eq_conjTranspose, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Tᴴ T, isometry_kronecker hV hW, Matrix.one_mul]
  have hw : ‖w‖ ^ 2 = (φ (oneKronecker (DBᴴ * DB))).re := by
    rw [norm_toLp_mulVec_sq_eq, AlgState.vector_apply, conjTranspose_kronecker,
      ← mul_kronecker_mul, hV, oneKronecker_apply]
  rw [hu, hv, hw] at htriangle
  simpa only [hD, u, v, w, applyState, sub_mulVec, add_mulVec, WithLp.toLp_sub,
    WithLp.toLp_add, C] using htriangle

private theorem norm_compressed_action_sub_sq_le
    {I H : Type*} [Fintype I] [Fintype H]
    (ψ : EuclideanSpace ℂ I) (E : Matrix H I ℂ)
    (P A B R : Matrix H H ℂ) (hP : Pᴴ = P) (hPP : P * P = P)
    (hPE : P * E = E) (hPB : Commute P B)
    (A₀ : Matrix I I ℂ) (hA₀ : P * A * E = E * A₀) :
    let ψ' : EuclideanSpace ℂ H := WithLp.toLp 2 (E *ᵥ ψ.ofLp)
    ‖(WithLp.toLp 2 ((E * A₀ - R * E) *ᵥ ψ.ofLp) : EuclideanSpace ℂ H)‖ ^ 2 ≤
      ‖(WithLp.toLp 2 ((A - R) *ᵥ ψ'.ofLp) : EuclideanSpace ℂ H)‖ ^ 2 +
        ‖(WithLp.toLp 2 ((R - B) *ᵥ ψ'.ofLp) : EuclideanSpace ℂ H)‖ ^ 2 := by
  classical
  intro ψ'
  let Q := 1 - P
  have hPQ : P * Q = 0 := by simp [Q, Matrix.mul_sub, hPP]
  have hQ : Qᴴ = Q := by simp [Q, hP]
  have hQQ : Q * Q = Q := by simp [Q, Matrix.sub_mul, Matrix.mul_sub, hPP]
  have hPB' : P * (B * E) = B * E := by
    rw [← Matrix.mul_assoc, hPB.eq, Matrix.mul_assoc, hPE]
  have hPA : P * (A * E) = E * A₀ := by rwa [← Matrix.mul_assoc]
  have hsplit : E * A₀ - R * E = (P * (A - R) - Q * (R - B)) * E := by
    simp only [Q, Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, hPA, hPB']
    abel
  let u : EuclideanSpace ℂ H := WithLp.toLp 2 ((A - R) *ᵥ ψ'.ofLp)
  let v : EuclideanSpace ℂ H := WithLp.toLp 2 ((R - B) *ᵥ ψ'.ofLp)
  let u' : EuclideanSpace ℂ H := WithLp.toLp 2 (P *ᵥ u.ofLp)
  let v' : EuclideanSpace ℂ H := WithLp.toLp 2 (Q *ᵥ v.ofLp)
  have hPc : (1 - Pᴴ * P).PosSemidef := by
    simpa only [hP, hPP, hQ, hQQ] using posSemidef_conjTranspose_mul_self Q
  have hQc : (1 - Qᴴ * Q).PosSemidef := by
    simpa only [hQ, hQQ, Q, sub_sub_cancel, hP, hPP] using posSemidef_conjTranspose_mul_self P
  have horth : inner ℂ u' (-v') = 0 := by
    rw [inner_neg_right, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change -(star (P *ᵥ u.ofLp) ⬝ᵥ (Q *ᵥ v.ofLp)) = 0
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hP, hPQ, zero_mulVec,
      dotProduct_zero, neg_zero]
  have he :
      (WithLp.toLp 2 ((E * A₀ - R * E) *ᵥ ψ.ofLp) : EuclideanSpace ℂ H) = u' - v' := by
    simp only [hsplit, u', v', u, v, ψ', ← mulVec_mulVec, sub_mulVec, WithLp.toLp_sub]
  rw [he, sub_eq_add_neg]
  change ‖u' + -v'‖ ^ 2 ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2
  simp only [pow_two, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u' (-v') horth,
    norm_neg]
  exact add_le_add (mul_self_le_mul_self (norm_nonneg _) (norm_toLp_mulVec_le_of_posSemidef hPc u))
    (mul_self_le_mul_self (norm_nonneg _) (norm_toLp_mulVec_le_of_posSemidef hQc v))

private theorem expect_norm_compressed_action_sub_sq_le
    {I H K F : Type*} [Fintype I] [Fintype H] [DecidableEq H] [Fintype K] [Fintype F]
    (ψ : EuclideanSpace ℂ I) (E : Matrix H I ℂ)
    (D : Matrix K H ℂ) (hD : Dᴴ * D = 1)
    (P : Matrix H H ℂ) (hP : Pᴴ = P) (hPP : P * P = P) (hPE : P * E = E)
    (A B R : F → Matrix H H ℂ) (A₀ : F → Matrix I I ℂ) (C : F → Matrix K K ℂ)
    (hPB : ∀ x, Commute P (B x)) (hA₀ : ∀ x, P * A x * E = E * A₀ x)
    {δ η ξ : ℝ}
    (hψ' : ‖(WithLp.toLp 2 (E *ᵥ ψ.ofLp) : EuclideanSpace ℂ H)‖ = 1)
    (hr : let φ := AlgState.vector (WithLp.toLp 2 (E *ᵥ ψ.ofLp)) hψ'
      (𝔼 x, φ.norm (A x - R x) ^ 2) ≤ δ)
    (hc : let φ := AlgState.vector (WithLp.toLp 2 (E *ᵥ ψ.ofLp)) hψ'
      (𝔼 x, φ.norm (R x - B x) ^ 2) ≤ η)
    (exactIntertwines : Bool)
    (he : exactIntertwines → ∀ x, D * R x = C x * D)
    (hi : ¬exactIntertwines → let φ := AlgState.vector (WithLp.toLp 2 (E *ᵥ ψ.ofLp)) hψ'
      (𝔼 x, let M := D * R x - C x * D
        (φ (Mᴴ * M)).re) ≤ ξ) :
    (𝔼 x, ‖(WithLp.toLp 2 (((D * E) * A₀ x - C x * (D * E)) *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ K)‖ ^ 2) ≤ if exactIntertwines then δ + η else 2 * (δ + η + ξ) := by
  simp only [AlgState.norm_vector] at hr hc
  let before (x : F) : EuclideanSpace ℂ H :=
    WithLp.toLp 2 ((E * A₀ x - R x * E) *ᵥ ψ.ofLp)
  let after (x : F) : EuclideanSpace ℂ K :=
    WithLp.toLp 2 ((D * R x - C x * D) *ᵥ (E *ᵥ ψ.ofLp))
  have hb : (𝔼 x, ‖before x‖ ^ 2) ≤ δ + η :=
    (expect_le_expect fun x _ => norm_compressed_action_sub_sq_le ψ E P (A x) (B x) (R x)
      hP hPP hPE (hPB x) (A₀ x) (hA₀ x)).trans ((expect_add_distrib ..).le.trans (add_le_add hr hc))
  have hsplit (x : F) :
      (WithLp.toLp 2 (((D * E) * A₀ x - C x * (D * E)) *ᵥ ψ.ofLp) : EuclideanSpace ℂ K) =
        WithLp.toLp 2 (D *ᵥ (before x).ofLp) + after x := by
    have hmat : (D * E) * A₀ x - C x * (D * E) =
        D * (E * A₀ x - R x * E) + (D * R x - C x * D) * E := by
      simp only [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
      abel
    simp only [hmat, before, after, add_mulVec, WithLp.toLp_add, ← mulVec_mulVec]
  simp_rw [hsplit]
  split_ifs with hexact
  · have hzero (x : F) : after x = 0 := by simp [after, he hexact x]
    simpa only [hzero, add_zero, norm_toLp_mulVec_of_conjTranspose_mul_self hD] using hb
  · have hi' : (𝔼 x, ‖after x‖ ^ 2) ≤ ξ :=
      (expect_congr rfl fun x _ => norm_toLp_mulVec_sq_eq _ (WithLp.toLp 2 (E *ᵥ ψ.ofLp))).le.trans
        (hi hexact)
    have ht (x : F) : ‖WithLp.toLp 2 (D *ᵥ (before x).ofLp) + after x‖ ^ 2 ≤
        2 * (‖before x‖ ^ 2 + ‖after x‖ ^ 2) := by
      have hs := norm_add_le (WithLp.toLp 2 (D *ᵥ (before x).ofLp) : EuclideanSpace ℂ K) (after x)
      rw [norm_toLp_mulVec_of_conjTranspose_mul_self hD] at hs
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hs 2
      nlinarith only [hsq, sq_nonneg (‖before x‖ - ‖after x‖)]
    refine (expect_le_expect fun x _ => ht x).trans ?_
    rw [← mul_expect, expect_add_distrib]
    linarith only [hb, hi']

private theorem map_average_basisObservable
    {n : ℕ} {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (e : Matrix I I ℂ →ₗ[ℂ] Matrix K K ℂ)
    (M : PauliBraidingQuestion n Bool → Measurement ((Bool × Bool) ⊕ Bool) (Matrix I I ℂ))
    (N : PauliBraidingQuestion n Bool → Measurement ((Bool × Bool) ⊕ Bool) (Matrix K K ℂ))
    (hN : ∀ q a, (N q).effect a = e ((M q).effect a))
    (b : Bool) (x : Fin n → Bool) :
    e (𝔼 d, pauliBraidingBasisObservable M b x d) =
      𝔼 d, pauliBraidingBasisObservable N b x d := by
  classical
  refine (map_expect (e.restrictScalars ℚ≥0)
    (fun d => pauliBraidingBasisObservable M b x d) univ).trans (expect_congr rfl fun d _ => ?_)
  let q := PauliConsistencyQuestion.ofChecked b x d
  let f : (Bool × Bool) ⊕ Bool → Bool := Sum.elim q.braidingCheckedBit fun _ => false
  change e (((M q.toBraidingQuestion).map f).observable) =
    ((N q.toBraidingQuestion).map f).observable
  simp only [Measurement.observable_map, map_sum, map_smul, hN]

private theorem compress_average_basisObservable
    {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (M : PauliBraidingQuestion n Bool → POVM ((Bool × Bool) ⊕ Bool) I)
    (a₀ : (Bool × Bool) ⊕ Bool) (b : Bool) (x : Fin n → Bool) :
    let e := ancillaEmbed (ι := I) a₀
    eᴴ * (𝔼 d, pauliBraidingBasisObservable (fun q => ((M q).dilate a₀).toMeasurement) b x d) *
      e = 𝔼 d, pauliBraidingBasisObservable (fun q => (M q).toMeasurement) b x d := by
  intro e
  let compress := (mulRightLinearMap I ℂ e).comp
    (mulLeftLinearMap (I × ((Bool × Bool) ⊕ Bool)) ℂ eᴴ)
  exact map_average_basisObservable compress _ _
    (fun q a => ((M q).compress_dilate a₀ a).symm) b x

section Game

universe u v

variable {n : ℕ} {I : Type u} {K : Type v} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

/-- Local Pauli intertwining and consistency bound the squared norm outside the
extracted EPR subspace for the tensor product of the two isometries. -/
theorem norm_sub_extractedEprProjection_sq_le
    {J : Type u} {L : Type v} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
    (ψ : EuclideanSpace ℂ (I × K)) (hψ : ‖ψ‖ = 1)
    (P : Bool → (Fin n → Bool) → Matrix I I ℂ)
    (Q : Bool → (Fin n → Bool) → Matrix K K ℂ)
    (V : Matrix ((Fin n → Bool) × J) I ℂ) (W : Matrix ((Fin n → Bool) × L) K ℂ)
    {δ ξ η : ℝ}
    (hA : PauliBraidingLocalCompression
      ((AlgState.vector ψ hψ).comap kroneckerOne (OrderHomClass.mono _)) (P false) (P true) V δ ξ)
    (hB : PauliBraidingLocalCompression
      ((AlgState.vector ψ hψ).comap oneKronecker (OrderHomClass.mono _)) (Q false) (Q true) W δ ξ)
    (hcross : ∀ b, let φ := AlgState.vector ψ hψ
      (𝔼 x, φ.norm (kroneckerOne (P b x) - oneKronecker (Q b x)) ^ 2) ≤ η) :
    let T := V ⊗ₖ W
    let E := extractedEprProjection (Q := Fin n → Bool) (J := J) (K := L)
    ‖(WithLp.toLp 2 (((E - 1) * T) *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ (((Fin n → Bool) × J) × (Fin n → Bool) × L))‖ ^ 2 ≤
      3 * ξ + 2 * η := by
  intro T E
  have hT : Tᴴ * T = 1 := isometry_kronecker hA.isometry hB.isometry
  let ψ' : EuclideanSpace ℂ (((Fin n → Bool) × J) × (Fin n → Bool) × L) :=
    WithLp.toLp 2 (T *ᵥ ψ.ofLp)
  have hψ' : ‖ψ'‖ = 1 := (norm_toLp_mulVec_of_conjTranspose_mul_self hT ψ).trans hψ
  let ρ := AlgState.vector ψ' hψ'
  let e := extractedRegisterEmbedding (Q := Fin n → Bool) (J := J) (K := L)
  let σ := ρ.comap e (OrderHomClass.mono _)
  let I₁ (x : Fin n → Bool) := pauliXPow x ⊗ₖ (1 : Matrix J J ℂ)
  let I₂ (x : Fin n → Bool) := pauliXPow x ⊗ₖ (1 : Matrix L L ℂ)
  let φ := AlgState.vector ψ hψ
  have ht (x : Fin n → Bool) :
      σ.norm (kroneckerOne (pauliXPow x) - oneKronecker (pauliXPow x)) ^ 2 ≤
        3 * ((φ (kroneckerOne ((V * P false x - I₁ x * V)ᴴ * (V * P false x - I₁ x * V)))).re +
          φ.norm (kroneckerOne (P false x) - oneKronecker (Q false x)) ^ 2 +
          (φ (oneKronecker ((W * Q false x - I₂ x * W)ᴴ * (W * Q false x - I₂ x * W)))).re) := by
    simp only [σ, AlgState.norm_comap, map_sub, e, extractedRegisterEmbedding_left,
      extractedRegisterEmbedding_right, ρ, AlgState.norm_vector]
    change ‖(WithLp.toLp 2 ((kroneckerOne (I₁ x) - oneKronecker (I₂ x)) *ᵥ (T *ᵥ ψ.ofLp)) :
      EuclideanSpace ℂ (((Fin n → Bool) × J) × (Fin n → Bool) × L))‖ ^ 2 ≤ _
    rw [mulVec_mulVec]
    exact squared_disagreement_after_local_isometries ψ hψ V W hA.isometry hB.isometry
      (P false x) (Q false x) (I₁ x) (I₂ x)
  have htZ (x : Fin n → Bool) :
      σ.norm (kroneckerOne (pauliZPow x) - oneKronecker (pauliZPow x)) ^ 2 =
      φ.norm (kroneckerOne (P true x) - oneKronecker (Q true x)) ^ 2 := by
    let C := kroneckerOne (P true x) - oneKronecker (Q true x)
    let D := kroneckerOne (pauliZPow x ⊗ₖ (1 : Matrix J J ℂ)) -
      oneKronecker (pauliZPow x ⊗ₖ (1 : Matrix L L ℂ))
    have hDC : D * T = T * C := by
      simp only [D, T, C, Matrix.sub_mul, Matrix.mul_sub, kroneckerOne_apply,
        oneKronecker_apply, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
        ← hA.intertwinesZ x, ← hB.intertwinesZ x]
    simp only [σ, AlgState.norm_comap, map_sub, e, extractedRegisterEmbedding_left,
      extractedRegisterEmbedding_right, ρ, φ, AlgState.norm_vector]
    change ‖(WithLp.toLp 2 (D *ᵥ (T *ᵥ ψ.ofLp)) :
      EuclideanSpace ℂ (((Fin n → Bool) × J) × (Fin n → Bool) × L))‖ ^ 2 = _
    rw [mulVec_mulVec, hDC, ← mulVec_mulVec]
    exact congrArg (· ^ 2) (norm_toLp_mulVec_of_conjTranspose_mul_self hT
      (WithLp.toLp 2 (C *ᵥ ψ.ofLp)))
  have hX := expect_le_expect (s := (univ : Finset (Fin n → Bool))) fun x _ => ht x
  have hZ := expect_le_expect (s := (univ : Finset (Fin n → Bool))) fun x _ => (htZ x).le
  rw [← mul_expect, expect_add_distrib, expect_add_distrib] at hX
  have hA0 : (𝔼 x, (φ (kroneckerOne ((V * P false x - I₁ x * V)ᴴ *
      (V * P false x - I₁ x * V)))).re) ≤ ξ := hA.intertwinesX
  have hB0 : (𝔼 x, (φ (oneKronecker ((W * Q false x - I₂ x * W)ᴴ *
      (W * Q false x - I₂ x * W)))).re) ≤ ξ := hB.intertwinesX
  have hbound : σ.norm (pureState (maxEntangled (Fin n → Bool)) - 1) ^ 2 ≤ 3 * ξ + 2 * η := by
    linarith only [norm_sub_eprProjector_sq_le σ, hX, hZ, hA0, hB0, hcross false, hcross true]
  simp only [σ, AlgState.norm_comap, map_sub, map_one, ρ, AlgState.norm_vector] at hbound
  change ‖(WithLp.toLp 2 ((E - 1) *ᵥ (T *ᵥ ψ.ofLp)) :
      EuclideanSpace ℂ (((Fin n → Bool) × J) × (Fin n → Bool) × L))‖ ^ 2 ≤ _ at hbound
  rwa [mulVec_mulVec] at hbound

variable [Nonempty (Fin n)]

/-- The same pair of isometries certifies the EPR subspace and both players'
basis observables from the verifier, averaged over the dummy string.
All comparisons are made on the original strategy's state. -/
structure PauliBraidingExtraction
    {J : Type u} {L : Type v} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
    (S : QuantumStrategy (PauliBraidingQuestion n Bool) (PauliBraidingQuestion n Bool)
      ((Bool × Bool) ⊕ Bool) ((Bool × Bool) ⊕ Bool) I K)
    (V : Matrix ((Fin n → Bool) × J) I ℂ) (W : Matrix ((Fin n → Bool) × L) K ℂ)
    (ε : ℝ) : Prop where
  /-- Alice's local map has orthonormal columns. -/
  alice_isometry : Vᴴ * V = 1
  /-- Bob's local map has orthonormal columns. -/
  bob_isometry : Wᴴ * W = 1
  /-- The extracted state has little squared norm outside the EPR subspace. -/
  epr : let E := extractedEprProjection (Q := Fin n → Bool) (J := J) (K := L)
    ‖(WithLp.toLp 2 (((E - 1) * (V ⊗ₖ W)) *ᵥ S.state.ofLp) :
      EuclideanSpace ℂ (((Fin n → Bool) × J) × (Fin n → Bool) × L))‖ ^ 2 ≤
      3 * pauliBraidingTwistedCommutationError (3 * ε) +
        2 * pauliBraidingRoundedConsistencyError (3 * ε)
  /-- Alice's dummy-averaged observable acts as the corresponding extracted Pauli. -/
  alice : ∀ b,
    let A (x : Fin n → Bool) := 𝔼 d, pauliBraidingBasisObservable S.toCommuting.alice b x d
    let C (x : Fin n → Bool) := kroneckerOne
      ((cond b (pauliZPow x) (pauliXPow x)) ⊗ₖ (1 : Matrix J J ℂ))
    let T := V ⊗ₖ W
    (𝔼 x, ‖(WithLp.toLp 2 ((T * A x - C x * T) *ᵥ S.state.ofLp) :
      EuclideanSpace ℂ (((Fin n → Bool) × J) × (Fin n → Bool) × L))‖ ^ 2) ≤
      if b then pauliBraidingRoundingError (3 * ε) + pauliBraidingRoundedConsistencyError (3 * ε)
      else 2 * (pauliBraidingRoundingError (3 * ε) + pauliBraidingRoundedConsistencyError (3 * ε) +
        pauliBraidingTwistedCommutationError (3 * ε))
  /-- Bob's dummy-averaged observable acts as the corresponding extracted Pauli. -/
  bob : ∀ b,
    let B (x : Fin n → Bool) := 𝔼 d, pauliBraidingBasisObservable S.toCommuting.bob b x d
    let C (x : Fin n → Bool) := oneKronecker
      ((cond b (pauliZPow x) (pauliXPow x)) ⊗ₖ (1 : Matrix L L ℂ))
    let T := V ⊗ₖ W
    (𝔼 x, ‖(WithLp.toLp 2 ((T * B x - C x * T) *ᵥ S.state.ofLp) :
      EuclideanSpace ℂ (((Fin n → Bool) × J) × (Fin n → Bool) × L))‖ ^ 2) ≤
      if b then pauliBraidingRoundingError (3 * ε) + pauliBraidingRoundedConsistencyError (3 * ε)
      else 2 * (pauliBraidingRoundingError (3 * ε) + pauliBraidingRoundedConsistencyError (3 * ε) +
        pauliBraidingTwistedCommutationError (3 * ε))

omit [Nonempty (Fin n)] in
private theorem expect_norm_extracted_side_sq_le
    {η J' H₀ H₁ H₂ : Type*} [Fintype η] [DecidableEq η] [Fintype J'] [DecidableEq J']
    [Fintype H₀] [DecidableEq H₀] [Fintype H₁] [DecidableEq H₁] [Fintype H₂] [DecidableEq H₂]
    (a₀ : BraidingAnswer) (ψ : EuclideanSpace ℂ H₀) (F : Matrix H₁ H₀ ℂ) (D : Matrix H₂ H₁ ℂ)
    (hD : Dᴴ * D = 1) (hψ' : ‖(WithLp.toLp 2 (F *ᵥ ψ.ofLp) : EuclideanSpace ℂ H₁)‖ = 1)
    (eS : Matrix η η ℂ →⋆ₐ[ℂ] Matrix H₀ H₀ ℂ)
    (eT : Matrix (η × BraidingAnswer) (η × BraidingAnswer) ℂ →⋆ₐ[ℂ] Matrix H₁ H₁ ℂ)
    (eOut : Matrix ((Fin n → Bool) × J') ((Fin n → Bool) × J') ℂ →⋆ₐ[ℂ] Matrix H₂ H₂ ℂ)
    (M₀ : PauliBraidingQuestion n Bool → POVM BraidingAnswer η)
    (MS : PauliBraidingQuestion n Bool → Measurement BraidingAnswer (Matrix H₀ H₀ ℂ))
    (MT : PauliBraidingQuestion n Bool → Measurement BraidingAnswer (Matrix H₁ H₁ ℂ))
    (hMS : ∀ q a, (MS q).effect a = eS ((M₀ q).toMeasurement.effect a))
    (hMT : ∀ q a, (MT q).effect a = eT (((M₀ q).dilate a₀).toMeasurement.effect a))
    (P : Bool → Measurement (Fin n → Bool) (Matrix (η × BraidingAnswer) (η × BraidingAnswer) ℂ))
    (O : (Fin n → Bool) → Matrix H₁ H₁ ℂ) {δ η_err ξ : ℝ} (b : Bool)
    (hComm : ∀ x, Commute (eT (ancillaEmbed a₀ * (ancillaEmbed a₀)ᴴ)) (O x))
    (hEmbed : ∀ X, eT (ancillaEmbed a₀ * (ancillaEmbed a₀)ᴴ * X) * F =
      F * eS ((ancillaEmbed a₀)ᴴ * X * ancillaEmbed a₀))
    (hZ : ∀ x, D * eT ((P true).charObs x) = eOut (pauliZPow x ⊗ₖ (1 : Matrix J' J' ℂ)) * D) :
    let φ := AlgState.vector (WithLp.toLp 2 (F *ᵥ ψ.ofLp)) hψ'
    (𝔼 x, φ.norm ((𝔼 d, pauliBraidingBasisObservable MT b x d) - eT ((P b).charObs x)) ^ 2) ≤ δ →
    (𝔼 x, φ.norm (eT ((P b).charObs x) - O x) ^ 2) ≤ η_err →
    (𝔼 x, let N := D * eT ((P false).charObs x) - eOut (pauliXPow x ⊗ₖ (1 : Matrix J' J' ℂ)) * D
      (φ (Nᴴ * N)).re) ≤ ξ →
    (𝔼 x, ‖(WithLp.toLp 2 (((D * F) * (𝔼 d, pauliBraidingBasisObservable MS b x d) -
        eOut ((cond b (pauliZPow x) (pauliXPow x)) ⊗ₖ (1 : Matrix J' J' ℂ)) * (D * F)) *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ H₂)‖ ^ 2) ≤ if b then δ + η_err else 2 * (δ + η_err + ξ) := by
  intro φ hclose hcross hinterX
  let e := ancillaEmbed (ι := η) a₀
  let G := eT (e * eᴴ)
  have he : eᴴ * e = 1 := conjTranspose_ancillaEmbed_mul a₀
  have hG : Gᴴ = G := by
    rw [← Matrix.star_eq_conjTranspose, ← map_star, Matrix.star_eq_conjTranspose,
      conjTranspose_mul, conjTranspose_conjTranspose]
  have hGG : G * G = G := by
    simp only [G, ← map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc eᴴ e, he, Matrix.one_mul]
  have hGF : G * F = F := by
    simpa only [G, e, Matrix.mul_one, Matrix.one_mul, conjTranspose_ancillaEmbed_mul, map_one]
      using hEmbed 1
  have hcompress (x : Fin n → Bool) :
      G * (𝔼 d, pauliBraidingBasisObservable MT b x d) * F =
        F * (𝔼 d, pauliBraidingBasisObservable MS b x d) := by
    rw [← map_average_basisObservable eT.toLinearMap _ MT hMT b x,
      ← map_average_basisObservable eS.toLinearMap _ MS hMS b x]
    change G * eT _ * F = F * eS _
    rw [← map_mul, hEmbed, compress_average_basisObservable M₀ a₀ b x]
  exact expect_norm_compressed_action_sub_sq_le ψ F D hD G hG hGG hGF
    (fun x => 𝔼 d, pauliBraidingBasisObservable MT b x d) O (fun x => eT ((P b).charObs x))
    (fun x => 𝔼 d, pauliBraidingBasisObservable MS b x d)
    (fun x => eOut ((cond b (pauliZPow x) (pauliXPow x)) ⊗ₖ (1 : Matrix J' J' ℂ)))
    hComm hcompress hψ' hclose hcross b
    (fun hb x => by subst hb; exact hZ x)
    (fun hb => by obtain rfl := Bool.eq_false_iff.2 hb; exact hinterX)

/-- A strategy near the optimal CHSH braiding score has one pair of local isometries
certifying the EPR state and the dummy-averaged basis observables. The conclusion applies
to arbitrary finite-dimensional POVMs, with errors independent of the width. -/
theorem exists_pauliBraidingExtraction
    (S : QuantumStrategy (PauliBraidingQuestion n Bool) (PauliBraidingQuestion n Bool)
      ((Bool × Bool) ⊕ Bool) ((Bool × Bool) ⊕ Bool) I K)
    {ε : ℝ}
    (hwin : (2 + Real.cos (π / 8) ^ 2) / 3 - ε ≤
      (pauliBraidingGame n TwoProverGame.chsh id (fun _ => id)).quantumWinProb S) :
    ∃ (J : Type u) (_ : Fintype J) (_ : DecidableEq J)
      (L : Type v) (_ : Fintype L) (_ : DecidableEq L)
      (V : Matrix ((Fin n → Bool) × J) I ℂ)
      (W : Matrix ((Fin n → Bool) × L) K ℂ),
      PauliBraidingExtraction S V W ε := by
  let a₀ : BraidingAnswer := .inl (false, false)
  let T := S.dilate a₀ a₀
  have hscore :
      (pauliBraidingGame n TwoProverGame.chsh id (fun _ => id)).quantumWinProb T =
        (pauliBraidingGame n TwoProverGame.chsh id (fun _ => id)).quantumWinProb S := by
    rw [SeededGame.quantumWinProb, SeededGame.quantumWinProb]
    exact congrArg _ (funext₂ (S.answers_dilate a₀ a₀))
  obtain ⟨P, Q, _, hclose, hcross, ⟨J, _, _, V, hV⟩, ⟨L, _, _, W, hW⟩⟩ :=
    exists_local_pauliCompression_of_pauliBraidingGame T
      (fun b q => S.isProjective_alice_dilate a₀ a₀ (.basis b q))
      (fun b q => S.isProjective_bob_dilate a₀ a₀ (.basis b q))
      (by rwa [hscore])
  have h := norm_sub_extractedEprProjection_sq_le T.state T.norm_state
    (fun b => (P b).charObs) (fun b => (Q b).charObs) V W hV hW hcross
  let E := extractedEprProjection (Q := Fin n → Bool) (J := J) (K := L)
  let D := V ⊗ₖ W
  let F := QuantumStrategy.dilateEmbed (ι := I) (κ := K) a₀ a₀
  have hD : Dᴴ * D = 1 := isometry_kronecker hV.isometry hW.isometry
  have hDF : D * F = (V * ancillaEmbed a₀) ⊗ₖ (W * ancillaEmbed a₀) :=
    (mul_kronecker_mul V (ancillaEmbed a₀) W (ancillaEmbed a₀)).symm
  refine ⟨J, inferInstance, inferInstance, L, inferInstance, inferInstance,
    V * ancillaEmbed a₀, W * ancillaEmbed a₀, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV.isometry,
      Matrix.one_mul, conjTranspose_ancillaEmbed_mul]
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW.isometry,
      Matrix.one_mul, conjTranspose_ancillaEmbed_mul]
  · change ‖(WithLp.toLp 2 (((E - 1) * (V ⊗ₖ W)) *ᵥ
      (QuantumStrategy.dilateEmbed a₀ a₀ *ᵥ S.state.ofLp)) :
        EuclideanSpace ℂ (((Fin n → Bool) × J) × (Fin n → Bool) × L))‖ ^ 2 ≤ _ at h
    rwa [mulVec_mulVec, Matrix.mul_assoc, QuantumStrategy.dilateEmbed, ← mul_kronecker_mul] at h
  · intro b
    rw [← hDF]
    exact expect_norm_extracted_side_sq_le a₀ S.state F D hD T.norm_state
      kroneckerOne kroneckerOne kroneckerOne S.alice S.toCommuting.alice T.toCommuting.alice
      (fun _ _ => rfl) (fun _ _ => rfl) P (fun x => oneKronecker ((Q b).charObs x)) b
      (fun _ => commute_kroneckerOne_oneKronecker _ _)
      (fun _ => by
        simp only [F, QuantumStrategy.dilateEmbed, kroneckerOne_apply, ← mul_kronecker_mul,
          Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc])
      (fun _ => by
        simp only [D, kroneckerOne_apply, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
          hV.intertwinesZ])
      (hclose b).1 (hcross b) (by
        refine (expect_congr rfl fun x _ =>
          congrArg (fun M => (T.toCommuting.state M).re) ?_).trans_le hV.intertwinesX
        have hg : D * kroneckerOne ((P false).charObs x) -
            kroneckerOne (pauliXPow x ⊗ₖ (1 : Matrix J J ℂ)) * D =
            (V * (P false).charObs x - (pauliXPow x ⊗ₖ (1 : Matrix J J ℂ)) * V) ⊗ₖ W := by
          simp only [D, kroneckerOne_apply, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
            ← sub_kronecker]
        rw [hg, conjTranspose_kronecker, ← mul_kronecker_mul, hW.isometry, ← kroneckerOne_apply])
  · intro b
    rw [← hDF]
    exact expect_norm_extracted_side_sq_le a₀ S.state F D hD T.norm_state
      oneKronecker oneKronecker oneKronecker S.bob S.toCommuting.bob T.toCommuting.bob
      (fun _ _ => rfl) (fun _ _ => rfl) Q (fun x => kroneckerOne ((P b).charObs x)) b
      (fun _ => (commute_kroneckerOne_oneKronecker _ _).symm)
      (fun _ => by
        simp only [F, QuantumStrategy.dilateEmbed, oneKronecker_apply, ← mul_kronecker_mul,
          Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc])
      (fun _ => by
        simp only [D, oneKronecker_apply, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
          hW.intertwinesZ])
      (hclose b).2
      ((expect_congr rfl fun _ _ => congrArg (· ^ 2)
        (T.toCommuting.state.norm_sub_comm _ _)).trans_le (hcross b)) (by
        refine (expect_congr rfl fun x _ =>
          congrArg (fun M => (T.toCommuting.state M).re) ?_).trans_le hW.intertwinesX
        have hg : D * oneKronecker ((Q false).charObs x) -
            oneKronecker (pauliXPow x ⊗ₖ (1 : Matrix L L ℂ)) * D =
            V ⊗ₖ (W * (Q false).charObs x - (pauliXPow x ⊗ₖ (1 : Matrix L L ℂ)) * W) := by
          simp only [D, oneKronecker_apply, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
            ← kronecker_sub]
        rw [hg, conjTranspose_kronecker, ← mul_kronecker_mul, hV.isometry, ← oneKronecker_apply])

end Game

end Cslib.PCP
