/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import CslibFrontier.Foundations.Combinatorics.MajorityVote.Weighted
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Two-Projector Jordan Decomposition and Marriott–Watrous Alternating Measurements

This module formalizes the linear-algebraic engine behind **Marriott–Watrous witness-preserving
strong error reduction for `QMA`** ([MarriottWatrous2005], Section 3.2;
[Watrous2008], Section V.3).

Given two orthogonal projections `P0, P1 : H →L[ℂ] H` on a finite-dimensional complex inner
product space `H` (`Cslib.Quantum.ProjectorPair`), consider the acceptance operator
`Q = P0 * P1 * P0` (`ProjectorPair.acceptOp`) and the alternating projective measurement chain
`altChain a` (`ProjectorPair.altChain`), which applies `{P1, I - P1}` on even `0`-indexed steps
`t.val` and `{P0, I - P0}` on odd `0`-indexed steps `t.val`. Define the parity-transition bit
string `transitionBits a` by `Y_0 = (a 0 == true)` and `Y_{t+1} = (a (t + 1) == a t)`.

1. **Division-free two-projector Jordan invariant** (`ProjectorPair.norm_sq_altChain_eigenvec`):
   for every unit eigenvector `ψ ∈ Im(P0)` of `Q` with eigenvalue `p ∈ [0, 1]`, working in the
   unnormalized Jordan generators `{ψ, (I - P0) P1 ψ}` and `{P1 ψ, (I - P1) ψ}` avoids any
   division by `√p` or `√(1 - p)` (handling `p ∈ {0, 1}` uniformly) and proves that
   `‖altChain a ψ‖² = p ^ w * (1 - p) ^ (T - w)`, where `w` is the Hamming weight of
   `transitionBits a`.
2. **Pairwise orthogonality of Jordan blocks** (`ProjectorPair.inner_altChain_eq_zero_of_orthog`):
   orthogonal eigenvectors `ψ₁, ψ₂ ∈ Im(P0)` of `Q` generate mutually orthogonal `{P0, P1}`-
   invariant subspaces, so `⟪altChain a ψ₁, altChain a ψ₂⟫_ℂ = 0` for every outcome `a`.
3. **Exact spectral Bernoulli mixture and majority-vote amplification**
   (`ProjectorPair.exists_spectral_altChain_mixture`,
   `ProjectorPair.sum_norm_sq_altChain_le_of_sound`,
   `ProjectorPair.exists_one_sub_le_sum_norm_sq_altChain`):
   for an arbitrary witness `ξ ∈ Im(P0)`, `‖altChain a ξ‖²` is the exact spectral convex mixture
   of `p_k ^ w * (1 - p_k) ^ (T - w)` over the eigenbasis of `Q` on `Im(P0)`. Combining this with
   `Cslib.sum_prod_le_of_card_filter_le` yields exponential soundness `(8 / 9) ^ r * ‖ξ‖²` on every
   witness and exponential completeness `1 - (8 / 9) ^ r` on an optimal unit eigenstate in the
   exact same witness space `Im(P0)`.

## Main definitions

* `Cslib.Quantum.ProjectorPair`: a pair of orthogonal projections `P0, P1` on a complex Hilbert
  space.
* `Cslib.Quantum.ProjectorPair.acceptOp`: the positive acceptance operator `P0 * P1 * P0`.
* `Cslib.Quantum.ProjectorPair.stepOp`, `Cslib.Quantum.ProjectorPair.altChain`: single-step and
  iterated alternating projective measurement operators (0-indexed: `P1` on even steps, `P0` on
  odd steps).
* `Cslib.Quantum.transitionBits`: parity-transition indicators `Y_0 = a 0` and
  `Y_{t+1} = (a (t + 1) == a t)`.

## Main results

* `Cslib.Quantum.transitionBits_bijective`: `transitionBits` is a bijection on `Fin T → Bool`.
* `Cslib.Quantum.ProjectorPair.inner_altChain_eq_zero_of_orthog`: Jordan subspace orthogonality.
* `Cslib.Quantum.ProjectorPair.norm_sq_altChain_eigenvec`: exact i.i.d. `Bernoulli(p)` law on
  each eigenstate of `Q` (including `p ∈ {0, 1}`).
* `Cslib.Quantum.ProjectorPair.exists_spectral_altChain_mixture`: exact convex spectral mixture
  law for arbitrary witnesses in `Im(P0)`.
* `Cslib.Quantum.ProjectorPair.sum_norm_sq_altChain_le_of_sound`,
  `Cslib.Quantum.ProjectorPair.exists_one_sub_le_sum_norm_sq_altChain`: witness-preserving
  `(8 / 9) ^ r` soundness and completeness amplification.

## References

* [C. Marriott, J. Watrous, *Quantum Arthur–Merlin games*][MarriottWatrous2005], Section 3.2.
* [J. Watrous, *Quantum computational complexity*][Watrous2008], Section V.3.
-/

public section

namespace Cslib.Quantum

open Finset
open scoped InnerProductSpace

/-- Parity-transition indicators of a 0-indexed measurement record `a : Fin T → Bool`:
`Y_0 = a 0` (comparing against implicit initial outcome `a_{-1} = true`) and
`Y_{t+1} = (a (t + 1) == a t)`. -/
@[expose] def transitionBits {T : ℕ} (a : Fin T → Bool) : Fin T → Bool :=
  fun t => if h : t.val = 0 then a t else (a t == a ⟨t.val - 1, by omega⟩)

/-- Inverse of `transitionBits`: recovers `a` from its transition bits `y` by cumulative
XNOR starting from `true`. -/
private def invTransitionBitsAux {T : ℕ} (y : Fin T → Bool) : (k : ℕ) → k < T → Bool
  | 0, hk => y ⟨0, hk⟩
  | k + 1, hk => (invTransitionBitsAux y k (by omega) == y ⟨k + 1, hk⟩)

private theorem invTransitionBitsAux_transitionBits {T : ℕ} (a : Fin T → Bool) :
    ∀ (k : ℕ) (hk : k < T), invTransitionBitsAux (transitionBits a) k hk = a ⟨k, hk⟩
  | 0, hk => by simp [invTransitionBitsAux, transitionBits]
  | k + 1, hk => by
    simp only [invTransitionBitsAux, invTransitionBitsAux_transitionBits a k (by omega)]
    have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
    simp only [transitionBits, hne, ↓reduceDIte, Nat.add_sub_cancel]
    cases a ⟨k, by omega⟩ <;> cases a ⟨k + 1, hk⟩ <;> rfl

private theorem transitionBits_invTransitionBitsAux {T : ℕ} (y : Fin T → Bool) (t : Fin T) :
    transitionBits (fun i : Fin T => invTransitionBitsAux y i.val i.isLt) t = y t := by
  rcases t with ⟨k, hk⟩
  cases k with
  | zero => simp [transitionBits, invTransitionBitsAux]
  | succ k =>
    have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
    simp only [transitionBits, hne, ↓reduceDIte, Nat.add_sub_cancel, invTransitionBitsAux]
    cases invTransitionBitsAux y k (by omega) <;> cases y ⟨k + 1, hk⟩ <;> rfl

/-- `transitionBits` is a bijection on `Fin T → Bool`. -/
theorem transitionBits_bijective (T : ℕ) :
    Function.Bijective (transitionBits (T := T)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun y t => invTransitionBitsAux y t.val t.isLt,
      fun a => funext fun t => invTransitionBitsAux_transitionBits a t.val t.isLt,
      fun y => funext fun t => transitionBits_invTransitionBitsAux y t⟩

/-- A pair of orthogonal projections `P0, P1` on a complex Hilbert space `H`. -/
structure ProjectorPair (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- Initial-subspace projection `Π₀`. -/
  P0 : H →L[ℂ] H
  /-- Accepting-subspace projection `Π₁`. -/
  P1 : H →L[ℂ] H
  /-- Idempotence of `Π₀`. -/
  isIdemp_P0 : P0 * P0 = P0
  /-- Self-adjointness of `Π₀`. -/
  isSelfAdjoint_P0 : IsSelfAdjoint P0
  /-- Idempotence of `Π₁`. -/
  isIdemp_P1 : P1 * P1 = P1
  /-- Self-adjointness of `Π₁`. -/
  isSelfAdjoint_P1 : IsSelfAdjoint P1

namespace ProjectorPair

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The positive acceptance operator `Q = Π₀ Π₁ Π₀`. -/
@[expose] noncomputable def acceptOp (π : ProjectorPair H) : H →L[ℂ] H :=
  π.P0 * π.P1 * π.P0

/-- The `t`-th alternating measurement projector (0-indexed: `{Π₁, I - Π₁}` on even `t`,
`{Π₀, I - Π₀}` on odd `t`). -/
@[expose] noncomputable def stepOp (π : ProjectorPair H) (t : ℕ) (b : Bool) : H →L[ℂ] H :=
  if t % 2 = 0 then
    if b then π.P1 else 1 - π.P1
  else
    if b then π.P0 else 1 - π.P0

/-- Iterated alternating measurement operator for a 0-indexed outcome sequence
`a : Fin T → Bool`. -/
@[expose] noncomputable def altChain (π : ProjectorPair H) :
    {T : ℕ} → (Fin T → Bool) → H →L[ℂ] H
  | 0, _ => 1
  | T + 1, a => π.stepOp T (a (Fin.last T)) * π.altChain (fun i : Fin T => a i.castSucc)

@[simp] theorem altChain_zero (π : ProjectorPair H) (a : Fin 0 → Bool) :
    π.altChain a = 1 := rfl

@[simp] theorem altChain_succ (π : ProjectorPair H) {T : ℕ} (a : Fin (T + 1) → Bool) :
    π.altChain a = π.stepOp T (a (Fin.last T)) * π.altChain (fun i : Fin T => a i.castSucc) := rfl

private theorem P0_P0 (π : ProjectorPair H) (v : H) : π.P0 (π.P0 v) = π.P0 v :=
  congrArg (fun f : H →L[ℂ] H => f v) π.isIdemp_P0

private theorem P1_P1 (π : ProjectorPair H) (v : H) : π.P1 (π.P1 v) = π.P1 v :=
  congrArg (fun f : H →L[ℂ] H => f v) π.isIdemp_P1

private theorem inner_P0_left (π : ProjectorPair H) (u v : H) :
    ⟪π.P0 u, v⟫_ℂ = ⟪u, π.P0 v⟫_ℂ := by
  have h := ContinuousLinearMap.adjoint_inner_right π.P0 u v
  rw [show ContinuousLinearMap.adjoint π.P0 = π.P0 from π.isSelfAdjoint_P0] at h
  exact h.symm

private theorem inner_P1_left (π : ProjectorPair H) (u v : H) :
    ⟪π.P1 u, v⟫_ℂ = ⟪u, π.P1 v⟫_ℂ := by
  have h := ContinuousLinearMap.adjoint_inner_right π.P1 u v
  rw [show ContinuousLinearMap.adjoint π.P1 = π.P1 from π.isSelfAdjoint_P1] at h
  exact h.symm

private theorem P0_P1_of_eigen (π : ProjectorPair H) {ψ : H} {p : ℝ}
    (hP0 : π.P0 ψ = ψ) (hQ : π.acceptOp ψ = (p : ℂ) • ψ) :
    π.P0 (π.P1 ψ) = (p : ℂ) • ψ := by
  have h : π.P0 (π.P1 (π.P0 ψ)) = (p : ℂ) • ψ := hQ
  rwa [hP0] at h

private theorem inner_P1_eigen (π : ProjectorPair H) {ψ : H} {p : ℝ}
    (hP0 : π.P0 ψ = ψ) (hQ : π.acceptOp ψ = (p : ℂ) • ψ) :
    ⟪ψ, π.P1 ψ⟫_ℂ = (p : ℂ) * ⟪ψ, ψ⟫_ℂ := by
  conv_lhs => rw [← hP0]
  rw [π.inner_P0_left]
  change ⟪ψ, π.acceptOp ψ⟫_ℂ = _
  rw [hQ, inner_smul_right]

omit [CompleteSpace H] in
private theorem re_ofReal_mul_inner_self (c : ℝ) (x : H) :
    ((c : ℂ) * ⟪x, x⟫_ℂ).re = c * ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  change ((c : ℂ) * (‖x‖ : ℂ) ^ 2).re = c * ‖x‖ ^ 2
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- On an eigenstate `ψ ∈ Im(P0)` of `Q` with eigenvalue `p`, `‖P1 ψ‖² = p * ‖ψ‖²`. -/
theorem norm_sq_P1_of_eigen (π : ProjectorPair H) {ψ : H} {p : ℝ}
    (hP0 : π.P0 ψ = ψ) (hQ : π.acceptOp ψ = (p : ℂ) • ψ) :
    ‖π.P1 ψ‖ ^ 2 = p * ‖ψ‖ ^ 2 := by
  have hinner : ⟪π.P1 ψ, π.P1 ψ⟫_ℂ = (p : ℂ) * ⟪ψ, ψ⟫_ℂ := by
    rw [π.inner_P1_left, π.P1_P1, π.inner_P1_eigen hP0 hQ]
  have hre := congrArg Complex.re hinner
  rw [← re_ofReal_mul_inner_self _ ψ, ← hre]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

/-- On an eigenstate `ψ ∈ Im(P0)` of `Q` with eigenvalue `p`, `‖(I - P1) ψ‖² = (1 - p) * ‖ψ‖²`. -/
theorem norm_sq_one_sub_P1_of_eigen (π : ProjectorPair H) {ψ : H} {p : ℝ}
    (hP0 : π.P0 ψ = ψ) (hQ : π.acceptOp ψ = (p : ℂ) • ψ) :
    ‖(1 - π.P1) ψ‖ ^ 2 = (1 - p) * ‖ψ‖ ^ 2 := by
  have h2 : ⟪ψ, π.P1 ψ⟫_ℂ = (p : ℂ) * ⟪ψ, ψ⟫_ℂ := π.inner_P1_eigen hP0 hQ
  have h1 : ⟪π.P1 ψ, ψ⟫_ℂ = (p : ℂ) * ⟪ψ, ψ⟫_ℂ := by rw [π.inner_P1_left, h2]
  have h3 : ⟪π.P1 ψ, π.P1 ψ⟫_ℂ = (p : ℂ) * ⟪ψ, ψ⟫_ℂ := by rw [π.inner_P1_left, π.P1_P1, h2]
  have hinner : ⟪(1 - π.P1) ψ, (1 - π.P1) ψ⟫_ℂ = ((1 - p : ℝ) : ℂ) * ⟪ψ, ψ⟫_ℂ := by
    simp only [sub_apply, one_apply_eq_self, inner_sub_left, inner_sub_right, h1, h2, h3,
      Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hre := congrArg Complex.re hinner
  rw [← re_ofReal_mul_inner_self _ ψ, ← hre]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

/-- On an eigenstate `ψ ∈ Im(P0)` of `Q` with eigenvalue `p`,
`‖(I - P0) (P1 ψ)‖² = p * (1 - p) * ‖ψ‖²`. -/
private theorem norm_sq_v0_of_eigen (π : ProjectorPair H) {ψ : H} {p : ℝ}
    (hP0 : π.P0 ψ = ψ) (hQ : π.acceptOp ψ = (p : ℂ) • ψ) :
    ‖π.P1 ψ - (p : ℂ) • ψ‖ ^ 2 = p * (1 - p) * ‖ψ‖ ^ 2 := by
  have h2 : ⟪ψ, π.P1 ψ⟫_ℂ = (p : ℂ) * ⟪ψ, ψ⟫_ℂ := π.inner_P1_eigen hP0 hQ
  have h1 : ⟪π.P1 ψ, ψ⟫_ℂ = (p : ℂ) * ⟪ψ, ψ⟫_ℂ := by rw [π.inner_P1_left, h2]
  have h3 : ⟪π.P1 ψ, π.P1 ψ⟫_ℂ = (p : ℂ) * ⟪ψ, ψ⟫_ℂ := by rw [π.inner_P1_left, π.P1_P1, h2]
  have hinner : ⟪π.P1 ψ - (p : ℂ) • ψ, π.P1 ψ - (p : ℂ) • ψ⟫_ℂ =
      ((p * (1 - p) : ℝ) : ℂ) * ⟪ψ, ψ⟫_ℂ := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, h1, h2, h3, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hre := congrArg Complex.re hinner
  rw [← re_ofReal_mul_inner_self _ ψ, ← hre]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

/-- Every eigenvalue `p` of `Q = P0 * P1 * P0` on a nonzero eigenvector in `Im(P0)` lies in
`[0, 1]`. -/
theorem eigenval_mem_Icc (π : ProjectorPair H) {ψ : H} {p : ℝ}
    (hψ : ψ ≠ 0) (hP0 : π.P0 ψ = ψ) (hQ : π.acceptOp ψ = (p : ℂ) • ψ) :
    0 ≤ p ∧ p ≤ 1 := by
  have hpos : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ)
  have h1 := π.norm_sq_P1_of_eigen hP0 hQ
  have h2 := π.norm_sq_one_sub_P1_of_eigen hP0 hQ
  exact ⟨by nlinarith [sq_nonneg ‖π.P1 ψ‖], by nlinarith [sq_nonneg ‖(1 - π.P1) ψ‖]⟩

/-! ### Division-free Jordan 2D block invariant and orthogonality -/

/-- Unnormalized Jordan basis vector for step parity `even` and last measurement outcome `b`:
`(true, true) ↦ ψ`, `(true, false) ↦ P1 ψ - p • ψ`, `(false, true) ↦ P1 ψ`,
`(false, false) ↦ (1 - P1) ψ`. -/
private noncomputable def jordanBasis (π : ProjectorPair H) (ψ : H) (p : ℝ) :
    Bool → Bool → H
  | true, true => ψ
  | true, false => π.P1 ψ - (p : ℂ) • ψ
  | false, true => π.P1 ψ
  | false, false => (1 - π.P1) ψ

/-- Squared norm factor of `jordanBasis π ψ p even b` when `‖ψ‖ = 1`. -/
private def jordanScale (p : ℝ) : Bool → Bool → ℝ
  | true, true => 1
  | true, false => p * (1 - p)
  | false, true => p
  | false, false => 1 - p

/-- Scalar transition factor `stepOp` applies to `jordanBasis π ψ p even bPrev` when obtaining
outcome `bCur`. -/
private def jordanCoeff (p : ℝ) : Bool → Bool → Bool → ℝ
  | true, true, _ => 1
  | true, false, true => 1 - p
  | true, false, false => -p
  | false, true, true => p
  | false, true, false => 1
  | false, false, true => 1 - p
  | false, false, false => -1

private theorem jordanBasis_norm_sq (π : ProjectorPair H) {ψ : H} {p : ℝ}
    (hnorm : ‖ψ‖ = 1) (hP0 : π.P0 ψ = ψ) (hQ : π.acceptOp ψ = (p : ℂ) • ψ)
    (even b : Bool) :
    ‖π.jordanBasis ψ p even b‖ ^ 2 = jordanScale p even b := by
  have hP1 := π.norm_sq_P1_of_eigen hP0 hQ
  have h1P1 := π.norm_sq_one_sub_P1_of_eigen hP0 hQ
  have hv0 := π.norm_sq_v0_of_eigen hP0 hQ
  rw [hnorm, one_pow, mul_one] at hP1 h1P1 hv0
  cases even <;> cases b <;> simp only [jordanBasis, jordanScale, hnorm, one_pow, hP1, h1P1, hv0]

private theorem jordanBasis_mem_span (π : ProjectorPair H) (ψ : H) (p : ℝ) (even b : Bool) :
    ∃ α β : ℂ, π.jordanBasis ψ p even b = α • ψ + β • π.P1 ψ := by
  cases even <;> cases b
  · exact ⟨1, -1, by simp [jordanBasis, sub_eq_add_neg]⟩
  · exact ⟨0, 1, by simp [jordanBasis]⟩
  · exact ⟨-(p : ℂ), 1, by simp [jordanBasis, sub_eq_add_neg, add_comm]⟩
  · exact ⟨1, 0, by simp [jordanBasis]⟩

private theorem stepOp_jordanBasis (π : ProjectorPair H) {ψ : H} {p : ℝ}
    (hP0 : π.P0 ψ = ψ) (hQ : π.acceptOp ψ = (p : ℂ) • ψ)
    (T : ℕ) (bPrev bCur : Bool) :
    π.stepOp T bCur (π.jordanBasis ψ p (decide (T % 2 = 0)) bPrev) =
      (jordanCoeff p (decide (T % 2 = 0)) bPrev bCur : ℂ) •
        π.jordanBasis ψ p (decide ((T + 1) % 2 = 0)) bCur ∧
    (jordanCoeff p (decide (T % 2 = 0)) bPrev bCur) ^ 2 *
        jordanScale p (decide ((T + 1) % 2 = 0)) bCur =
      jordanScale p (decide (T % 2 = 0)) bPrev *
        (if (bCur == bPrev) = true then p else 1 - p) := by
  have hP0P1 : π.P0 (π.P1 ψ) = (p : ℂ) • ψ := π.P0_P1_of_eigen hP0 hQ
  by_cases hpar : T % 2 = 0
  · have hpar1 : (T + 1) % 2 ≠ 0 := by omega
    simp only [hpar, hpar1, decide_true, decide_false]
    cases bPrev <;> cases bCur <;>
      refine ⟨?_, ?_⟩ <;>
      simp only [stepOp, hpar, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, jordanBasis,
        jordanCoeff, jordanScale, beq_iff_eq]
    · simp only [sub_apply, one_apply_eq_self, map_sub, map_smul, π.P1_P1, sub_self, zero_sub,
        Complex.ofReal_neg, neg_smul]
    · ring
    · simp only [map_sub, map_smul, π.P1_P1, Complex.ofReal_sub, Complex.ofReal_one, sub_smul,
        one_smul]
    · ring
    · simp
    · ring
    · simp
    · ring
  · have hpar1 : (T + 1) % 2 = 0 := by omega
    simp only [hpar, hpar1, decide_true, decide_false]
    cases bPrev <;> cases bCur <;>
      refine ⟨?_, ?_⟩ <;>
      simp only [stepOp, hpar, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, jordanBasis,
        jordanCoeff, jordanScale, beq_iff_eq]
    · simp only [sub_apply, one_apply_eq_self, map_sub, hP0, hP0P1, Complex.ofReal_neg,
        Complex.ofReal_one, neg_smul, one_smul]
      abel
    · ring
    · simp only [sub_apply, one_apply_eq_self, map_sub, hP0, hP0P1, Complex.ofReal_sub,
        Complex.ofReal_one, sub_smul, one_smul]
    · ring
    · simp only [sub_apply, one_apply_eq_self, hP0P1, Complex.ofReal_one, one_smul]
    · ring
    · simp only [hP0P1]
    · ring

private theorem card_filter_transitionBits_succ {T : ℕ} (a : Fin (T + 1) → Bool) (val : Bool) :
    let aPrev : Fin T → Bool := fun i => a i.castSucc
    let lastBit : Bool := if h : T = 0 then true else aPrev ⟨T - 1, by omega⟩
    (univ.filter fun t : Fin (T + 1) => transitionBits a t = val).card =
      (univ.filter fun t : Fin T => transitionBits aPrev t = val).card +
        if (a (Fin.last T) == lastBit) = val then 1 else 0 := by
  intro aPrev lastBit
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  have hcast (i : Fin T) : transitionBits a i.castSucc = transitionBits aPrev i := by
    by_cases hi : i.val = 0
    · simp [transitionBits, hi, aPrev]
    · simp [transitionBits, hi, aPrev]
  have hlast : transitionBits a (Fin.last T) = (a (Fin.last T) == lastBit) := by
    by_cases hT : T = 0
    · subst hT
      simp [transitionBits, lastBit]
    · simp [transitionBits, hT, lastBit, aPrev, Fin.last]
  simp only [hcast, hlast]

/-- Division-free Jordan state invariant for `altChain a ψ` on any eigenvector `ψ ∈ Im(P0)` of `Q`
with eigenvalue `p`. Works uniformly for all `p ∈ [0, 1]` including `p ∈ {0, 1}`. -/
private theorem altChain_eigenvec_form (π : ProjectorPair H) {ψ : H} {p : ℝ}
    (hP0 : π.P0 ψ = ψ) (hQ : π.acceptOp ψ = (p : ℂ) • ψ) :
    ∀ (T : ℕ) (a : Fin T → Bool),
      let w := (univ.filter fun t : Fin T => transitionBits a t = true).card
      let z := (univ.filter fun t : Fin T => transitionBits a t = false).card
      let lastBit : Bool := if h : T = 0 then true else a ⟨T - 1, by omega⟩
      ∃ c : ℝ,
        π.altChain a ψ = (c : ℂ) • π.jordanBasis ψ p (decide (T % 2 = 0)) lastBit ∧
        c ^ 2 * jordanScale p (decide (T % 2 = 0)) lastBit = p ^ w * (1 - p) ^ z := by
  intro T
  induction T with
  | zero =>
    intro a
    exact ⟨1, by simp [jordanBasis], by simp [jordanScale]⟩
  | succ T ih =>
    intro a
    let aPrev : Fin T → Bool := fun i => a i.castSucc
    let bPrev : Bool := if h : T = 0 then true else aPrev ⟨T - 1, by omega⟩
    let bCur : Bool := a (Fin.last T)
    obtain ⟨c, hc_vec, hc_norm⟩ := ih aPrev
    obtain ⟨hstep_vec, hstep_norm⟩ := π.stepOp_jordanBasis hP0 hQ T bPrev bCur
    have hlast_eq : (if h : T + 1 = 0 then true else a ⟨T + 1 - 1, by omega⟩) = bCur := by
      simp [bCur, Fin.last]
    refine ⟨c * jordanCoeff p (decide (T % 2 = 0)) bPrev bCur, ?_, ?_⟩
    · rw [hlast_eq]
      change π.stepOp T bCur (π.altChain aPrev ψ) = _
      rw [hc_vec, map_smul, hstep_vec, Complex.ofReal_mul, mul_smul]
    · rw [hlast_eq, card_filter_transitionBits_succ a true,
        card_filter_transitionBits_succ a false]
      calc (c * jordanCoeff p (decide (T % 2 = 0)) bPrev bCur) ^ 2 *
              jordanScale p (decide ((T + 1) % 2 = 0)) bCur
          = c ^ 2 * ((jordanCoeff p (decide (T % 2 = 0)) bPrev bCur) ^ 2 *
              jordanScale p (decide ((T + 1) % 2 = 0)) bCur) := by ring
        _ = (c ^ 2 * jordanScale p (decide (T % 2 = 0)) bPrev) *
              (if (bCur == bPrev) = true then p else 1 - p) := by rw [hstep_norm]; ring
        _ = (p ^ (univ.filter fun t : Fin T => transitionBits aPrev t = true).card *
              (1 - p) ^ (univ.filter fun t : Fin T => transitionBits aPrev t = false).card) *
              (if (bCur == bPrev) = true then p else 1 - p) := by rw [hc_norm]
        _ = p ^ ((univ.filter fun t : Fin T => transitionBits aPrev t = true).card +
                if (bCur == bPrev) = true then 1 else 0) *
              (1 - p) ^ ((univ.filter fun t : Fin T => transitionBits aPrev t = false).card +
                if (bCur == bPrev) = false then 1 else 0) := by
            cases bCur == bPrev <;> simp [pow_succ] <;> ring

/-- **Marriott–Watrous exact i.i.d. `Bernoulli(p)` trajectory law** ([MarriottWatrous2005],
Section 3.2): for every unit eigenvector `ψ ∈ Im(P0)` of `Q = P0 * P1 * P0` with eigenvalue `p`
(including `p = 0` and `p = 1`), the squared norm of `altChain a ψ` equals
`p ^ w * (1 - p) ^ (T - w)` where `w` is the weight of `transitionBits a`. -/
theorem norm_sq_altChain_eigenvec (π : ProjectorPair H) {ψ : H} {p : ℝ}
    (hnorm : ‖ψ‖ = 1) (hP0 : π.P0 ψ = ψ) (hQ : π.acceptOp ψ = (p : ℂ) • ψ)
    {T : ℕ} (a : Fin T → Bool) :
    ‖π.altChain a ψ‖ ^ 2 =
      p ^ (univ.filter fun t => transitionBits a t = true).card *
      (1 - p) ^ (univ.filter fun t => transitionBits a t = false).card := by
  obtain ⟨c, hc_vec, hc_norm⟩ := π.altChain_eigenvec_form hP0 hQ T a
  rw [hc_vec, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    π.jordanBasis_norm_sq hnorm hP0 hQ, hc_norm]

/-- Every alternating measurement chain maps an eigenstate `ψ ∈ Im(P0)` of `Q` into
`span {ψ, P1 ψ}`. -/
private theorem altChain_eigenvec_mem_span (π : ProjectorPair H) {ψ : H} {p : ℝ}
    (hP0 : π.P0 ψ = ψ) (hQ : π.acceptOp ψ = (p : ℂ) • ψ)
    {T : ℕ} (a : Fin T → Bool) :
    ∃ α β : ℂ, π.altChain a ψ = α • ψ + β • π.P1 ψ := by
  obtain ⟨c, hc_vec, -⟩ := π.altChain_eigenvec_form hP0 hQ T a
  obtain ⟨α, β, hspan⟩ := π.jordanBasis_mem_span ψ p _ _
  exact ⟨(c : ℂ) * α, (c : ℂ) * β, by rw [hc_vec, hspan, smul_add, mul_smul, mul_smul]⟩

/-- **Jordan 2D subspace orthogonality**: orthogonal eigenvectors `ψ₁, ψ₂ ∈ Im(P0)` of `Q`
generate mutually orthogonal `{P0, P1}`-invariant subspaces, so `altChain a ψ₁ ⊥ altChain a ψ₂`
for every outcome sequence `a`. -/
theorem inner_altChain_eq_zero_of_orthog (π : ProjectorPair H) {ψ₁ ψ₂ : H} {p₁ p₂ : ℝ}
    (hP0₁ : π.P0 ψ₁ = ψ₁) (hP0₂ : π.P0 ψ₂ = ψ₂)
    (hQ₁ : π.acceptOp ψ₁ = (p₁ : ℂ) • ψ₁) (hQ₂ : π.acceptOp ψ₂ = (p₂ : ℂ) • ψ₂)
    (horth : ⟪ψ₁, ψ₂⟫_ℂ = 0) {T : ℕ} (a : Fin T → Bool) :
    ⟪π.altChain a ψ₁, π.altChain a ψ₂⟫_ℂ = 0 := by
  obtain ⟨α₁, β₁, h1⟩ := π.altChain_eigenvec_mem_span hP0₁ hQ₁ a
  obtain ⟨α₂, β₂, h2⟩ := π.altChain_eigenvec_mem_span hP0₂ hQ₂ a
  have h12 : ⟪ψ₁, π.P1 ψ₂⟫_ℂ = 0 := by
    conv_lhs => rw [← hP0₁]
    rw [π.inner_P0_left, π.P0_P1_of_eigen hP0₂ hQ₂, inner_smul_right, horth, mul_zero]
  have h21 : ⟪π.P1 ψ₁, ψ₂⟫_ℂ = 0 := by
    rw [π.inner_P1_left, h12]
  have h1122 : ⟪π.P1 ψ₁, π.P1 ψ₂⟫_ℂ = 0 := by
    rw [π.inner_P1_left, π.P1_P1, h12]
  rw [h1, h2]
  simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, horth, h12, h21, h1122]

/-! ### Exact spectral Bernoulli mixture and witness-preserving amplification -/

/-- The self-adjoint restriction of `Q = P0 * P1 * P0` to `S0 = range P0`. -/
private noncomputable def acceptOpOnRange (π : ProjectorPair H) :
    LinearMap.range π.P0.toLinearMap →ₗ[ℂ] LinearMap.range π.P0.toLinearMap where
  toFun v := ⟨π.acceptOp v.val, ⟨π.P1 (π.P0 v.val), rfl⟩⟩
  map_add' u v := Subtype.ext (map_add π.acceptOp u.val v.val)
  map_smul' c u := Subtype.ext (map_smul π.acceptOp c u.val)

private theorem isSymmetric_acceptOpOnRange (π : ProjectorPair H) :
    (π.acceptOpOnRange).IsSymmetric := by
  intro u v
  change ⟪π.acceptOp u.val, v.val⟫_ℂ = ⟪u.val, π.acceptOp v.val⟫_ℂ
  change ⟪π.P0 (π.P1 (π.P0 u.val)), v.val⟫_ℂ = ⟪u.val, π.P0 (π.P1 (π.P0 v.val))⟫_ℂ
  rw [π.inner_P0_left, π.inner_P1_left, π.inner_P0_left]

/-- **Spectral Bernoulli mixture theorem** ([MarriottWatrous2005], Section 3.2): on a
finite-dimensional Hilbert space `H`, `Im(P0)` admits an orthonormal eigenbasis `{ψ_k}` of `Q`
with eigenvalues `p_k ∈ [0, 1]` such that for **every** `ξ ∈ Im(P0)` and **every** outcome
sequence `a : Fin T → Bool`,
`‖altChain a ξ‖² = ∑ k, ‖⟪ψ_k, ξ⟫‖² * p_k ^ w * (1 - p_k) ^ (T - w)`. -/
theorem exists_spectral_altChain_mixture [FiniteDimensional ℂ H] (π : ProjectorPair H) :
    ∃ (d : ℕ) (ψ : Fin d → H) (p : Fin d → ℝ),
      (∀ k, ‖ψ k‖ = 1) ∧
      (∀ k, π.P0 (ψ k) = ψ k) ∧
      (∀ k, π.acceptOp (ψ k) = (p k : ℂ) • ψ k) ∧
      (∀ k, 0 ≤ p k ∧ p k ≤ 1) ∧
      (∀ ξ : H, π.P0 ξ = ξ →
        (∑ k : Fin d, ‖⟪ψ k, ξ⟫_ℂ‖ ^ 2 = ‖ξ‖ ^ 2) ∧
        (∑ k : Fin d, ‖⟪ψ k, ξ⟫_ℂ‖ ^ 2 * p k = ‖π.P1 ξ‖ ^ 2) ∧
        ∀ {T : ℕ} (a : Fin T → Bool),
          ‖π.altChain a ξ‖ ^ 2 =
            ∑ k : Fin d, ‖⟪ψ k, ξ⟫_ℂ‖ ^ 2 *
              (p k ^ (univ.filter fun t => transitionBits a t = true).card *
               (1 - p k) ^ (univ.filter fun t => transitionBits a t = false).card)) := by
  let S0 : Submodule ℂ H := LinearMap.range π.P0.toLinearMap
  let d : ℕ := Module.finrank ℂ S0
  have hsym := π.isSymmetric_acceptOpOnRange
  let b : OrthonormalBasis (Fin d) ℂ S0 := hsym.eigenvectorBasis rfl
  let ev : Fin d → ℝ := hsym.eigenvalues rfl
  let ψ : Fin d → H := fun k => (b k : H)
  have hnorm (k : Fin d) : ‖ψ k‖ = 1 := b.orthonormal.1 k
  have hP0 (k : Fin d) : π.P0 (ψ k) = ψ k := by
    obtain ⟨w, hw⟩ := (b k).property
    change π.P0 (b k : H) = (b k : H)
    rw [← hw]
    exact π.P0_P0 w
  have hQ (k : Fin d) : π.acceptOp (ψ k) = (ev k : ℂ) • ψ k :=
    congrArg Subtype.val (hsym.apply_eigenvectorBasis rfl k)
  have hIcc (k : Fin d) : 0 ≤ ev k ∧ ev k ≤ 1 :=
    π.eigenval_mem_Icc (norm_ne_zero_iff.mp (by rw [hnorm k]; norm_num)) (hP0 k) (hQ k)
  have horth {j k : Fin d} (hjk : j ≠ k) : ⟪ψ j, ψ k⟫_ℂ = 0 := b.orthonormal.2 hjk
  refine ⟨d, ψ, ev, hnorm, hP0, hQ, hIcc, fun ξ hξ0 => ?_⟩
  let ξS : S0 := ⟨ξ, ⟨ξ, hξ0⟩⟩
  have hexp : ξ = ∑ k : Fin d, ⟪ψ k, ξ⟫_ℂ • ψ k := by
    have h := congrArg Subtype.val (b.sum_repr' ξS)
    simpa [ψ, ξS] using h.symm
  have hsum_norm : ∑ k : Fin d, ‖⟪ψ k, ξ⟫_ℂ‖ ^ 2 = ‖ξ‖ ^ 2 := by
    have h := b.sum_sq_norm_inner_right ξS
    simpa [ψ, ξS] using h
  have hsum_P1 : ∑ k : Fin d, ‖⟪ψ k, ξ⟫_ℂ‖ ^ 2 * ev k = ‖π.P1 ξ‖ ^ 2 := by
    have hinner : ⟪ξ, π.acceptOp ξ⟫_ℂ = ∑ k : Fin d, (‖⟪ψ k, ξ⟫_ℂ‖ ^ 2 : ℂ) * (ev k : ℂ) := by
      conv_lhs => rw [hexp]
      simp only [map_sum, map_smul, hQ, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · rw [inner_self_eq_norm_sq_to_K, hnorm j]
        have hmul : (starRingEnd ℂ) ⟪ψ j, ξ⟫_ℂ * ⟪ψ j, ξ⟫_ℂ = (‖⟪ψ j, ξ⟫_ℂ‖ ^ 2 : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        rw [← hmul]
        simp only [RCLike.ofReal_one, one_pow, mul_one]
        ring
      · intro k _ hkj
        simp [horth hkj]
      · intro hj; exact absurd (mem_univ j) hj
    have hlhs : (⟪ξ, π.acceptOp ξ⟫_ℂ).re = ‖π.P1 ξ‖ ^ 2 := by
      have heq : ⟪ξ, π.acceptOp ξ⟫_ℂ = ⟪π.P1 ξ, π.P1 ξ⟫_ℂ := by
        change ⟪ξ, π.P0 (π.P1 (π.P0 ξ))⟫_ℂ = _
        rw [hξ0, ← π.inner_P0_left, hξ0]
        conv_lhs => rw [← π.P1_P1 ξ]
        rw [← π.inner_P1_left]
      rw [heq]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) (π.P1 ξ)
    have hre := congrArg Complex.re hinner
    rw [hlhs, Complex.re_sum] at hre
    have hrhs :
        (∑ k : Fin d, ((‖⟪ψ k, ξ⟫_ℂ‖ ^ 2 : ℂ) * (ev k : ℂ)).re) =
          ∑ k : Fin d, ‖⟪ψ k, ξ⟫_ℂ‖ ^ 2 * ev k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hrhs] at hre
    exact hre.symm
  refine ⟨hsum_norm, hsum_P1, fun {T} a => ?_⟩
  have hvec : π.altChain a ξ = ∑ k : Fin d, ⟪ψ k, ξ⟫_ℂ • π.altChain a (ψ k) := by
    conv_lhs => rw [hexp]
    simp only [map_sum, map_smul]
  rw [hvec]
  have hpyth :
      ‖∑ k : Fin d, ⟪ψ k, ξ⟫_ℂ • π.altChain a (ψ k)‖ ^ 2 =
        ∑ k : Fin d, ‖⟪ψ k, ξ⟫_ℂ • π.altChain a (ψ k)‖ ^ 2 := by
    have hinner :
        ⟪∑ j : Fin d, ⟪ψ j, ξ⟫_ℂ • π.altChain a (ψ j),
          ∑ k : Fin d, ⟪ψ k, ξ⟫_ℂ • π.altChain a (ψ k)⟫_ℂ =
        ∑ k : Fin d, ⟪⟪ψ k, ξ⟫_ℂ • π.altChain a (ψ k), ⟪ψ k, ξ⟫_ℂ • π.altChain a (ψ k)⟫_ℂ := by
      simp only [sum_inner, inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · intro k _ hkj
        rw [inner_smul_left, inner_smul_right,
          π.inner_altChain_eq_zero_of_orthog (hP0 k) (hP0 j) (hQ k) (hQ j) (horth hkj) a,
          mul_zero, mul_zero]
      · intro hj; exact absurd (mem_univ j) hj
    have hre := congrArg Complex.re hinner
    rw [show (⟪∑ k : Fin d, ⟪ψ k, ξ⟫_ℂ • π.altChain a (ψ k),
        ∑ k : Fin d, ⟪ψ k, ξ⟫_ℂ • π.altChain a (ψ k)⟫_ℂ).re =
        ‖∑ k : Fin d, ⟪ψ k, ξ⟫_ℂ • π.altChain a (ψ k)‖ ^ 2 from
      inner_self_eq_norm_sq (𝕜 := ℂ) _, Complex.re_sum] at hre
    exact hre.trans (Finset.sum_congr rfl fun k _ => inner_self_eq_norm_sq (𝕜 := ℂ) _)
  rw [hpyth]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [norm_smul, mul_pow, π.norm_sq_altChain_eigenvec (hnorm k) (hP0 k) (hQ k) a]

/-- Helper for `sum_bernoulli_gt_half_le` and `one_sub_le_sum_bernoulli_gt_half`: applies
`Cslib.sum_prod_le_of_card_filter_le` to the Bernoulli distribution `b ↦ if b then p else 1 - p`. -/
private theorem sum_prod_bernoulli_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (target : Bool)
    (hG : 2 ≤ 3 * (if target then p else 1 - p)) (r : ℕ) :
    (∑ y : Fin (2 * r) → Bool with (univ.filter fun i => y i ∈ ({target} : Finset Bool)).card ≤ r,
      ∏ i : Fin (2 * r), (if y i then p else 1 - p)) ≤ (8 / 9 : ℝ) ^ r := by
  let q : Bool → ℝ := fun b => if b then p else 1 - p
  have hq0 : ∀ b, 0 ≤ q b := fun b => by cases b <;> simp [q] <;> linarith
  have hqsum : ∑ b : Bool, q b = 1 := by simp [q]
  have hG' : 2 ≤ 3 * ∑ b ∈ ({target} : Finset Bool), q b := by simpa [q] using hG
  exact Cslib.sum_prod_le_of_card_filter_le q hq0 hqsum {target} hG' r

/-- **Bernoulli majority-vote bound (upper tail)** for `p ≤ 1 / 3` over `2 r` trials. -/
private theorem sum_bernoulli_gt_half_le {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 3) (r : ℕ) :
    ∑ a : Fin (2 * r) → Bool with
        r < (univ.filter fun t => transitionBits a t = true).card,
      (p ^ (univ.filter fun t => transitionBits a t = true).card *
       (1 - p) ^ (univ.filter fun t => transitionBits a t = false).card) ≤
      (8 / 9 : ℝ) ^ r := by
  let q : Bool → ℝ := fun b => if b then p else 1 - p
  have hq0 : ∀ b, 0 ≤ q b := fun b => by cases b <;> simp [q] <;> linarith
  have hbound := sum_prod_bernoulli_le hp0 (by linarith) false (by simp; linarith) r
  let S := univ.filter fun a : Fin (2 * r) → Bool =>
    r < (univ.filter fun t => transitionBits a t = true).card
  let Tset := univ.filter fun y : Fin (2 * r) → Bool =>
    (univ.filter fun i => y i ∈ ({false} : Finset Bool)).card ≤ r
  have himg_eq :
      (∑ a ∈ S,
        p ^ (univ.filter fun t => transitionBits a t = true).card *
        (1 - p) ^ (univ.filter fun t => transitionBits a t = false).card) =
      ∑ y ∈ S.image transitionBits, ∏ i : Fin (2 * r), q (y i) := by
    rw [Finset.sum_image fun a₁ _ a₂ _ h => (transitionBits_bijective (2 * r)).1 h]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [q, prod_ite, prod_const]
  have hsub : S.image transitionBits ⊆ Tset := by
    intro y hy
    rw [mem_image] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    simp only [S, Tset, mem_filter, mem_univ, true_and] at ha ⊢
    have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * r))))
      (fun t => transitionBits a t = true)
    rw [card_univ, Fintype.card_fin] at htot
    have hfalse : (univ.filter fun t => transitionBits a t ∈ ({false} : Finset Bool)).card =
        (univ.filter fun t => ¬ transitionBits a t = true).card := by
      congr 1; ext t; simp
    rw [hfalse]
    omega
  have hle : ∑ y ∈ S.image transitionBits, ∏ i : Fin (2 * r), q (y i) ≤
      ∑ y ∈ Tset, ∏ i : Fin (2 * r), q (y i) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => Finset.prod_nonneg fun i _ => hq0 (y i)
  exact himg_eq.trans_le (hle.trans hbound)

/-- **Bernoulli majority-vote bound (lower tail)** for `2 / 3 ≤ p ≤ 1` over `2 r` trials. -/
private theorem one_sub_le_sum_bernoulli_gt_half {p : ℝ} (hp : 2 / 3 ≤ p) (hp1 : p ≤ 1) (r : ℕ) :
    1 - (8 / 9 : ℝ) ^ r ≤
      ∑ a : Fin (2 * r) → Bool with
          r < (univ.filter fun t => transitionBits a t = true).card,
        (p ^ (univ.filter fun t => transitionBits a t = true).card *
         (1 - p) ^ (univ.filter fun t => transitionBits a t = false).card) := by
  let q : Bool → ℝ := fun b => if b then p else 1 - p
  have hqsum : ∑ b : Bool, q b = 1 := by simp [q]
  have hbad := sum_prod_bernoulli_le (by linarith) hp1 true (by simp; linarith) r
  have htot :
      ∑ y : Fin (2 * r) → Bool, ∏ i : Fin (2 * r), q (y i) = 1 := by
    rw [← Fintype.sum_pow q (2 * r), hqsum, one_pow]
  rw [← sum_filter_add_sum_filter_not univ
    (fun y : Fin (2 * r) → Bool => r < (univ.filter fun i => y i = true).card)] at htot
  have hnot_eq :
      (∑ y : Fin (2 * r) → Bool with ¬ r < (univ.filter fun i => y i = true).card,
        ∏ i : Fin (2 * r), q (y i)) =
      ∑ y : Fin (2 * r) → Bool with (univ.filter fun i => y i ∈ ({true} : Finset Bool)).card ≤ r,
        ∏ i : Fin (2 * r), q (y i) := by
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y; simp
  have hgood_eq :
      (∑ a : Fin (2 * r) → Bool with
          r < (univ.filter fun t => transitionBits a t = true).card,
        p ^ (univ.filter fun t => transitionBits a t = true).card *
        (1 - p) ^ (univ.filter fun t => transitionBits a t = false).card) =
      ∑ y : Fin (2 * r) → Bool with r < (univ.filter fun i => y i = true).card,
        ∏ i : Fin (2 * r), q (y i) := by
    refine Finset.sum_bij (fun a _ => transitionBits a) ?_ ?_ ?_ ?_
    · intro a ha; rw [mem_filter] at ha ⊢; exact ⟨mem_univ _, ha.2⟩
    · intro a₁ _ a₂ _ h; exact (transitionBits_bijective (2 * r)).1 h
    · intro y hy
      rw [mem_filter] at hy
      obtain ⟨a, ha⟩ := (transitionBits_bijective (2 * r)).2 y
      exact ⟨a, by rw [mem_filter]; exact ⟨mem_univ _, ha ▸ hy.2⟩, ha⟩
    · intro a _
      simp [q, prod_ite, prod_const]
  rw [hgood_eq]
  rw [hnot_eq] at htot
  linarith

/-- **Marriott–Watrous witness-preserving soundness amplification**: if every unit state in
`Im(P0)` has `‖P1 ψ‖² ≤ 1 / 3`, then for **every** `ξ ∈ Im(P0)`, the strict-majority acceptance
probability over `2 r` alternating projective measurements is at most `(8 / 9) ^ r * ‖ξ‖²`. -/
theorem sum_norm_sq_altChain_le_of_sound [FiniteDimensional ℂ H] (π : ProjectorPair H)
    (hsound : ∀ ψ : H, ‖ψ‖ = 1 → π.P0 ψ = ψ → ‖π.P1 ψ‖ ^ 2 ≤ 1 / 3)
    (r : ℕ) {ξ : H} (hξ0 : π.P0 ξ = ξ) :
    ∑ a : Fin (2 * r) → Bool with
        r < (univ.filter fun t => transitionBits a t = true).card,
      ‖π.altChain a ξ‖ ^ 2 ≤ (8 / 9 : ℝ) ^ r * ‖ξ‖ ^ 2 := by
  obtain ⟨d, ψ, p, hnorm, hP0, hQ, hIcc, hmix⟩ := π.exists_spectral_altChain_mixture
  obtain ⟨hsum_norm, _, halt⟩ := hmix ξ hξ0
  simp_rw [halt]
  rw [Finset.sum_comm]
  calc ∑ k : Fin d,
        ∑ a : Fin (2 * r) → Bool with
          r < (univ.filter fun t => transitionBits a t = true).card,
          ‖⟪ψ k, ξ⟫_ℂ‖ ^ 2 *
            (p k ^ (univ.filter fun t => transitionBits a t = true).card *
             (1 - p k) ^ (univ.filter fun t => transitionBits a t = false).card)
      = ∑ k : Fin d, ‖⟪ψ k, ξ⟫_ℂ‖ ^ 2 *
          ∑ a : Fin (2 * r) → Bool with
            r < (univ.filter fun t => transitionBits a t = true).card,
            (p k ^ (univ.filter fun t => transitionBits a t = true).card *
             (1 - p k) ^ (univ.filter fun t => transitionBits a t = false).card) := by
          refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ k : Fin d, ‖⟪ψ k, ξ⟫_ℂ‖ ^ 2 * (8 / 9 : ℝ) ^ r := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hpk_le : p k ≤ 1 / 3 := by
            have h1 := π.norm_sq_P1_of_eigen (hP0 k) (hQ k)
            rw [hnorm k, one_pow, mul_one] at h1
            exact h1 ▸ hsound (ψ k) (hnorm k) (hP0 k)
          exact sum_bernoulli_gt_half_le (hIcc k).1 hpk_le r
    _ = (8 / 9 : ℝ) ^ r * ‖ξ‖ ^ 2 := by
          rw [← Finset.sum_mul, hsum_norm, mul_comm]

/-- **Marriott–Watrous witness-preserving completeness amplification**: if some unit state in
`Im(P0)` has `2 / 3 ≤ ‖P1 ψ‖²`, then there exists a unit state `ψ* ∈ Im(P0)` (in the exact
same witness space!) accepted by the strict-majority `2 r`-step alternating protocol with
probability at least `1 - (8 / 9) ^ r`. -/
theorem exists_one_sub_le_sum_norm_sq_altChain [FiniteDimensional ℂ H] (π : ProjectorPair H)
    {ψ : H} (hnorm : ‖ψ‖ = 1) (hP0 : π.P0 ψ = ψ) (hcomp : 2 / 3 ≤ ‖π.P1 ψ‖ ^ 2) (r : ℕ) :
    ∃ ψStar : H, ‖ψStar‖ = 1 ∧ π.P0 ψStar = ψStar ∧
      1 - (8 / 9 : ℝ) ^ r ≤
        ∑ a : Fin (2 * r) → Bool with
            r < (univ.filter fun t => transitionBits a t = true).card,
          ‖π.altChain a ψStar‖ ^ 2 := by
  obtain ⟨d, e, p, he_norm, he_P0, he_Q, he_Icc, hmix⟩ := π.exists_spectral_altChain_mixture
  obtain ⟨hsum_norm, hsum_P1, _⟩ := hmix ψ hP0
  rw [hnorm, one_pow] at hsum_norm
  have hex : ∃ k : Fin d, 2 / 3 ≤ p k := by
    by_contra hlt
    push Not at hlt
    have hle : ∑ k : Fin d, ‖⟪e k, ψ⟫_ℂ‖ ^ 2 * p k ≤
        ∑ k : Fin d, ‖⟪e k, ψ⟫_ℂ‖ ^ 2 * (2 / 3) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hlt k).le (sq_nonneg _)
    have hstrict : ∃ k : Fin d, 0 < ‖⟪e k, ψ⟫_ℂ‖ ^ 2 := by
      by_contra hzero
      push Not at hzero
      have h0 : ∑ k : Fin d, ‖⟪e k, ψ⟫_ℂ‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun k _ => le_antisymm (hzero k) (sq_nonneg _)
      linarith
    obtain ⟨k0, hk0⟩ := hstrict
    have hlt_sum : ∑ k : Fin d, ‖⟪e k, ψ⟫_ℂ‖ ^ 2 * p k <
        ∑ k : Fin d, ‖⟪e k, ψ⟫_ℂ‖ ^ 2 * (2 / 3) :=
      Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (hlt k).le (sq_nonneg _))
        ⟨k0, mem_univ k0, mul_lt_mul_of_pos_left (hlt k0) hk0⟩
    rw [← Finset.sum_mul, hsum_norm, one_mul, hsum_P1] at hlt_sum
    linarith
  obtain ⟨k0, hk0⟩ := hex
  refine ⟨e k0, he_norm k0, he_P0 k0, ?_⟩
  simp_rw [π.norm_sq_altChain_eigenvec (he_norm k0) (he_P0 k0) (he_Q k0)]
  exact one_sub_le_sum_bernoulli_gt_half hk0 (he_Icc k0).2 r

end ProjectorPair

end Cslib.Quantum
