/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.LyapunovCertificate
public import CslibFrontier.Algorithms.LinearAlgebra.RowMatrix
public import CslibFrontier.Foundations.Analysis.ODE.StateSpace
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Kernel-checked certificates that no feedback removes an instability

For the linear system `ẋ = A x + B u`, an unstable mode that the input does not reach cannot be
removed by any controller. This module checks such an obstruction exactly over `ℚ`, by a Boolean
function that the kernel evaluates (`decide +kernel`).

A certificate `Cslib.LinearAlgebra.UnstabilizableCert` for the `n × n` matrix `A` and the
`n × m` matrix `B`, both given by their rows, lists

* an `r × n` matrix `W` and an `r × r` matrix `A_u` with `W A = A_u W` and `W B = 0`;
* a symmetric `P` and an instability certificate (`Cslib.LinearAlgebra.InstabilityCert`) for
  `ż = A_u z` with rate `ε ≥ 0` and initial vector `z₀`;
* an initial state `x₀` with `W x₀ = z₀`.

The checker `UnstabilizableCert.check` recomputes the products `W A`, `A_u W`, `W B` and `W x₀`
over `ℚ`, tests `ε ≥ 0` and runs `InstabilityCert.check` on `A_u` and `P`.

The sign test is what makes the conclusions below obstructions to stabilization.
`InstabilityCert.check` alone accepts negative rates: for the scalar system `A = A_u = -1`,
`B = 0`, with `W = 1`, `P = -1`, `ε = -1` and `x₀ = z₀ = 1`, the shifted residual is `0`, yet
`ẋ = -x` is stable. A rate `ε ≥ 0` is enough: it leaves an eigenvalue with `re μ ≥ 0` and keeps
`‖x t‖ ≥ C > 0`, so the state does not tend to `0`; a positive rate gives exponential growth.

## What acceptance proves

Along every solution of `ẋ = A x + B u` on `[0, ∞)` (`LTISystem.IsSolutionOn`), whatever the
input, `z = W x` obeys `ż = A_u z` (`LTISystem.IsSolutionOn.mulVec_eq_exp_smul_mulVec`). The input
needs no regularity, because the derivative of `W x` does not involve it. A closed loop with any
controller, whether a static gain `u = K x`, a dynamic or nonlinear controller or an open-loop
signal, is a solution of the plant for the input signal that the controller produces. So
from `x₀` every closed loop satisfies `‖W x t‖ ≥ C₀ exp (ε t)` for `t ≥ 0`, and since
`‖W x‖ ≤ ‖W‖ ‖x‖` for the operator norm of `W` on Euclidean space, the state itself
satisfies `‖x t‖ ≥ C exp (ε t)` with `C = C₀ / (‖W‖ + 1)`, one constant `C > 0` for all
controllers (`UnstabilizableCert.exists_forall_le_norm_of_check`, through
`Matrix.exists_pos_forall_div_le_norm`). Solutions exist for every input continuous on `[0, ∞)`
(`LTISystem.isSolutionOn_Ici`), so the statement is not vacuous. Since `ε ≥ 0`, no controller
makes the state tend to `0`, and with `ε > 0` the state grows exponentially.

For static gains the conclusion is also a statement about matrices: for every real `m × n`
matrix `K`, `W (A + B K) = A_u W`, so `Wᵀ P W` satisfies the instability inequality for
`A + B K` with the same rate and initial state `x₀`
(`UnstabilizableCert.sound_add_mul_of_check`), and `A + B K` has an eigenvalue `μ` with
`ε ≤ re μ` (`UnstabilizableCert.exists_mem_spectrum_add_mul_le_re_of_check`), so `A + B K` is
not Hurwitz. This is one theorem for all `K`, not a certificate rechecked for each gain.

## Relation to the eigenvector test

For `r = 1`, `W` is a row `wᵀ` with `wᵀ A = λ wᵀ` and `wᵀ B = 0`: a left eigenvector of `A` for a
real eigenvalue `λ` that the input does not reach. If `λ ≥ 0` and `λ` and `w` are rational,
then `A_u = (λ)`, `P = (-1)`, `ε = λ`, `z₀ = 1` and a rational `x₀` with `wᵀ x₀ = 1` (for
instance `x₀ = w / (wᵀ w)`) give the residual `0`, so the certificate is accepted. Likewise, a
complex pair of eigenvalues `a ± b i` (`a ≥ 0`, `b ≠ 0`) with rational `a`, `b` and a left
eigenvector `p + q i` with rational `p`, `q` and `pᵀ B = qᵀ B = 0` uses `r = 2`, with rows
`pᵀ`, `qᵀ`, `A_u = !![a, -b; b, a]`, `P = -1`, `ε = a`, `z₀ = (1, 0)` and a rational `x₀` with
`pᵀ x₀ = 1` and `qᵀ x₀ = 0`, which exists because `p` and `q` are linearly independent. An
irrational eigenvalue or eigenvector supplies no such data directly.

## Completeness off the boundary

Call `μ` an *uncontrollable mode* of `(A, B)` if `A` has a complex left eigenvector `w ≠ 0` for
`μ` with `wᵀ B = 0`. An accepted certificate with positive rate exists exactly when `(A, B)` has
an uncontrollable mode with `re μ > 0` (`UnstabilizableCert.exists_check_iff_exists_re_pos`),
whether or not `μ` and `w` are rational. The certificate uses a rational basis `W` of the left
annihilator of the controllability matrix `[B, A B, …, Aⁿ⁻¹ B]`, which satisfies `W A = A_u W`
and `W B = 0` for a rational `A_u` by the Cayley–Hamilton theorem; the eigenvalues of `A_u` are
the uncontrollable modes, because every complex row annihilating every `Aᵏ B` is a complex
combination of the rational rows of `W`. The instability certificate for `A_u` comes from
`InstabilityCert.exists_check_iff_exists_re_pos`. Uncontrollable modes on the imaginary axis,
such as an uncontrollable integrator, are the boundary case: there no certificate with positive
rate exists, as for `InstabilityCert`.

## Main definitions

* `Cslib.LinearAlgebra.UnstabilizableCert`, `UnstabilizableCert.check`.

## Main results

* `Cslib.LinearAlgebra.UnstabilizableCert.rate_nonneg_of_check`: the certified rate is `ε ≥ 0`.
* `Cslib.LinearAlgebra.UnstabilizableCert.exists_forall_le_norm_of_check`: from `x₀`, every
  solution, for every input, satisfies `‖x t‖ ≥ C exp (ε t)`.
* `Cslib.LinearAlgebra.UnstabilizableCert.sound_add_mul_of_check`: for every real `K`, `Wᵀ P W`
  satisfies the instability inequality for `A + B K`.
* `Cslib.LinearAlgebra.UnstabilizableCert.exists_mem_spectrum_add_mul_le_re_of_check`: for every
  real `K`, `A + B K` has an eigenvalue with `0 ≤ ε ≤ re μ`.
* `Cslib.LinearAlgebra.UnstabilizableCert.exists_check_iff_exists_re_pos`: soundness and
  completeness, a certificate with positive rate exists iff some uncontrollable mode has
  `re μ > 0`.
-/

public section

open Set Matrix Mathlib.Tactic.Matrix

namespace Cslib.LinearAlgebra

/-- A certificate that an instability of `ẋ = A x + B u` is not reached by the input: an
`r × n` matrix `W` and an `r × r` matrix `A_u` with `W A = A_u W` and `W B = 0`, an instability
certificate for `A_u` with the symmetric matrix `P`, and an initial state `x₀` with `W x₀ = z₀`
for the certificate's initial vector `z₀`. The checker requires the rate `ε` to be nonnegative.
-/
structure UnstabilizableCert where
  /-- The number `r` of rows of `W`. -/
  dim : ℕ
  /-- The rows of `W`, an `r × n` matrix. -/
  W : List (List ℚ)
  /-- The rows of `A_u`, an `r × r` matrix with `W A = A_u W`. -/
  Au : List (List ℚ)
  /-- The rows of the symmetric `r × r` matrix `P` of the instability certificate. -/
  P : List (List ℚ)
  /-- An instability certificate for `ż = A_u z` with `P`; its `x₀` is `z₀`. -/
  inst : InstabilityCert
  /-- An initial state `x₀` with `W x₀ = z₀`. -/
  x₀ : List ℚ

namespace UnstabilizableCert

/-- Whether `c` certifies, for the `n × n` matrix with rows `A` and the `n × m` matrix with rows
`B`, that `W A = A_u W`, `W B = 0`, `W x₀ = z₀`, that the rate is `ε ≥ 0` and that `c.inst` is
an accepted instability certificate for `A_u` and `P`. The products are recomputed over `ℚ`. -/
@[expose] def check (c : UnstabilizableCert) (n m : ℕ) (A B : List (List ℚ)) : Bool :=
  isShape c.dim n c.W && isShape n n A && isShape n m B && c.x₀.length == n &&
    rowsMul c.dim n n c.W A == rowsMul c.dim c.dim n c.Au c.W &&
    isZeroRows c.dim m (rowsMul c.dim n m c.W B) &&
    rowsMulVec c.dim n c.W c.x₀ == c.inst.x₀ && decide (0 ≤ c.inst.rate) &&
    c.inst.check c.dim c.Au c.P

variable {c : UnstabilizableCert} {n m : ℕ} {A B : List (List ℚ)}

/-- The real facts behind an accepted certificate: `W A = A_u W`, `W B = 0`, `W x₀ = z₀`, and
the instability certificate is accepted. -/
private theorem facts_of_check (h : c.check n m A B = true) :
    realOfRows c.dim n c.W * realOfRows n n A =
        realOfRows c.dim c.dim c.Au * realOfRows c.dim n c.W ∧
      realOfRows c.dim n c.W * realOfRows n m B = 0 ∧
      realOfRows c.dim n c.W *ᵥ realOfList n c.x₀ = realOfList c.dim c.inst.x₀ ∧
      c.inst.check c.dim c.Au c.P = true := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨-, hWA⟩, hWB⟩, hz⟩, -⟩, hinst⟩ := h
  exact ⟨by rw [realOfRows_mul, realOfRows_mul, hWA], by
    rw [realOfRows_mul, realOfRows_eq_zero hWB], by rw [realOfRows_mulVec, hz], hinst⟩

/-- An accepted certificate has a nonnegative rate `ε`. -/
theorem rate_nonneg_of_check (h : c.check n m A B = true) : 0 ≤ c.inst.rate := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

/-- The growth of `W x` along every solution from the certified `x₀`, whatever the input. -/
private theorem exists_forall_le_norm_mulVec_of_check (h : c.check n m A B = true) :
    ∃ C > 0, ∀ {p : Type*} (S : LTISystem (Fin n) (Fin m) p), S.A = realOfRows n n A →
      S.B = realOfRows n m B → ∀ (u : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ),
      S.IsSolutionOn u x (Ici 0) → x 0 = realOfList n c.x₀ → ∀ t : ℝ, 0 ≤ t →
      C * Real.exp (c.inst.rate * t) ≤ ‖WithLp.toLp 2 (realOfRows c.dim n c.W *ᵥ x t)‖ := by
  obtain ⟨hWA, hWB, hz, hinst⟩ := facts_of_check h
  refine ⟨_, InstabilityCert.sqrt_pos_of_check hinst, fun S hA hB u x hx hx₀ t ht => ?_⟩
  rw [(hx.mulVec_eq_exp_smul_mulVec (by rw [hA]; exact hWA) (by rw [hB]; exact hWB) ht), hx₀,
    hz]
  exact InstabilityCert.sqrt_mul_exp_le_norm_of_check hinst ht

/-- **No input removes the instability.** If the kernel accepts `c` for `A` and `B`, there is a
constant `C > 0` such that for every system `S` with state matrix `A` and input matrix `B`,
every input `u` and every solution `x` of `ẋ = A x + B u` on `[0, ∞)` from the certified `x₀`,
`C exp (ε t) ≤ ‖x t‖` in the Euclidean norm for all `t ≥ 0`, with `ε = c.inst.rate ≥ 0`
(`rate_nonneg_of_check`), so `x t` does not tend to `0`. The constant is that of the growth of
`W x`, divided by `‖W‖ + 1` for the operator norm (`Matrix.exists_pos_forall_div_le_norm`). The
input needs no regularity, so this covers every closed loop: static or dynamic, linear or
nonlinear feedback, and open-loop inputs. -/
theorem exists_forall_le_norm_of_check (h : c.check n m A B = true) :
    ∃ C > 0, ∀ {p : Type*} (S : LTISystem (Fin n) (Fin m) p), S.A = realOfRows n n A →
      S.B = realOfRows n m B → ∀ (u : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ),
      S.IsSolutionOn u x (Ici 0) → x 0 = realOfList n c.x₀ → ∀ t : ℝ, 0 ≤ t →
      C * Real.exp (c.inst.rate * t) ≤ ‖WithLp.toLp 2 (x t)‖ := by
  obtain ⟨C, hC, hW⟩ := exists_forall_le_norm_mulVec_of_check h
  obtain ⟨K, hK, hWx⟩ := (realOfRows c.dim n c.W).exists_pos_forall_div_le_norm
  refine ⟨C / K, div_pos hC hK, fun S hA hB u x hx hx₀ t ht => ?_⟩
  rw [div_mul_eq_mul_div]
  exact hWx _ _ (hW S hA hB u x hx hx₀ t ht)

/-- **The certificate lifts to every static gain.** If the kernel accepts `c` for `A` and `B`,
then for every real `m × n` matrix `K` the matrix `Wᵀ P W` satisfies the instability inequality
for `A + B K` with the certified rate `ε` and initial state `x₀`: `x₀ᵀ (Wᵀ P W) x₀ < 0` and
`-((A + B K - ε • 1)ᵀ (Wᵀ P W) + (Wᵀ P W) (A + B K - ε • 1)) ⪰ 0`, since
`W (A + B K) = A_u W`. -/
theorem sound_add_mul_of_check (h : c.check n m A B = true) (K : Matrix (Fin m) (Fin n) ℝ) :
    realOfList n c.x₀ ⬝ᵥ ((realOfRows c.dim n c.W)ᵀ * realOfRows c.dim c.dim c.P *
        realOfRows c.dim n c.W) *ᵥ realOfList n c.x₀ < 0 ∧
      (-((realOfRows n n A + realOfRows n m B * K - (c.inst.rate : ℝ) • 1)ᵀ *
          ((realOfRows c.dim n c.W)ᵀ * realOfRows c.dim c.dim c.P * realOfRows c.dim n c.W) +
        ((realOfRows c.dim n c.W)ᵀ * realOfRows c.dim c.dim c.P * realOfRows c.dim n c.W) *
          (realOfRows n n A + realOfRows n m B * K - (c.inst.rate : ℝ) • 1))).PosSemidef := by
  obtain ⟨hWA, hWB, hz, hinst⟩ := facts_of_check h
  obtain ⟨hneg, hQ⟩ := InstabilityCert.sound_of_check hinst
  set W := realOfRows c.dim n c.W
  set P := realOfRows c.dim c.dim c.P
  set Au := realOfRows c.dim c.dim c.Au
  set ε : ℝ := (c.inst.rate : ℝ)
  refine ⟨?_, ?_⟩
  · rwa [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hz]
  · replace hQ : (-((Au - ε • 1)ᵀ * P + P * (Au - ε • 1))).PosSemidef := hQ
    set A' := realOfRows n n A + realOfRows n m B * K - ε • 1
    have hshift : W * A' = (Au - ε • 1) * W := by
      rw [Matrix.mul_sub, Matrix.mul_add, ← Matrix.mul_assoc, hWB, Matrix.zero_mul, add_zero,
        hWA, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    have hT : A'ᵀ * Wᵀ = Wᵀ * (Au - ε • 1)ᵀ := by rw [← transpose_mul, hshift, transpose_mul]
    have hW := hQ.conjTranspose_mul_mul_same W
    rw [conjTranspose_eq_transpose_of_trivial] at hW
    convert hW using 1
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, neg_inj]
    have e1 : A'ᵀ * (Wᵀ * P * W) = Wᵀ * ((Au - ε • 1)ᵀ * P) * W := by
      simp only [← Matrix.mul_assoc]
      rw [hT]
    have e2 : Wᵀ * P * W * A' = Wᵀ * (P * (Au - ε • 1)) * W := by
      simp only [Matrix.mul_assoc]
      rw [hshift]
    rw [e1, e2]

/-- **No static gain stabilizes.** If the kernel accepts `c` for `A` and `B`, then for every
real `m × n` matrix `K` the closed-loop matrix `A + B K` has a complex eigenvalue `μ` with
`ε ≤ re μ`, for `ε = c.inst.rate`. The checker requires `ε ≥ 0` (`rate_nonneg_of_check`), so no
gain makes `A + B K` Hurwitz. -/
theorem exists_mem_spectrum_add_mul_le_re_of_check (h : c.check n m A B = true)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    ∃ μ ∈ spectrum ℂ ((realOfRows n n A + realOfRows n m B * K).map (algebraMap ℝ ℂ)),
      (c.inst.rate : ℝ) ≤ μ.re :=
  have ⟨hx, hQ⟩ := sound_add_mul_of_check h K
  exists_mem_spectrum_le_re_of_posSemidef hQ hx

end UnstabilizableCert

/-! ### Completeness off the boundary

The completeness proof uses the left annihilator `L` over `ℚ` of the controllability matrix
`[B, A B, …, Aⁿ⁻¹ B]`. A basis of `L`, as the rows of `W`, gives `W A = A_u W` and `W B = 0`, and
the eigenvalues of `A_u` are exactly the eigenvalues of `A` with a left eigenvector `w ≠ 0` with
`wᵀ B = 0`: every such complex `w` is a complex combination of the rational rows of `W`. -/

section Completeness

variable {n m : ℕ}

/-- The controllability matrix `[B, A B, …, Aⁿ⁻¹ B]`: its column `(k, j)` is column `j` of
`Aᵏ B`. -/
private def ctrb {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin m) K) : Matrix (Fin n) (Fin n × Fin m) K :=
  Matrix.of fun i kj => (A ^ (kj.1 : ℕ) * B) i kj.2

/-- A row `v` is in the left kernel of the controllability matrix exactly when `v Aᵏ B = 0` for
every `k`, by the Cayley–Hamilton theorem. -/
private theorem vecMul_ctrb_eq_zero_iff {K : Type*} [Field K] {A : Matrix (Fin n) (Fin n) K}
    {B : Matrix (Fin n) (Fin m) K} {v : Fin n → K} :
    v ᵥ* ctrb A B = 0 ↔ ∀ k : ℕ, v ᵥ* (A ^ k * B) = 0 := by
  refine ⟨fun hv k => ?_, fun h => funext fun kj => by
    simpa [ctrb, vecMul, dotProduct] using congrFun (h kj.1) kj.2⟩
  have hlt : ∀ i < n, v ᵥ* (A ^ i * B) = 0 := fun i hi => funext fun j => by
    simpa [ctrb, vecMul, dotProduct] using congrFun hv (⟨i, hi⟩, j)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext j
    simp [vecMul, dotProduct]
  have hne : A.charpoly ≠ 1 := fun h => by
    have := A.charpoly_natDegree_eq_dim
    rw [h, Polynomial.natDegree_one, Fintype.card_fin] at this
    omega
  have hdeg : (Polynomial.X ^ k %ₘ A.charpoly).natDegree < n :=
    (Polynomial.natDegree_modByMonic_lt _ A.charpoly_monic hne).trans_eq
      (by rw [charpoly_natDegree_eq_dim, Fintype.card_fin])
  rw [pow_eq_aeval_mod_charpoly, Polynomial.aeval_eq_sum_range' hdeg, Matrix.sum_mul, vecMul_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Matrix.smul_mul, vecMul_smul, hlt i (Finset.mem_range.1 hi), smul_zero]

/-- The complex matrix of a rational matrix. -/
private noncomputable abbrev cpx {p q : Type*} (X : Matrix p q ℚ) : Matrix p q ℂ :=
  X.map (algebraMap ℚ ℂ)

/-- The complex matrix through `ℝ` is the complex matrix. -/
private theorem cpx_eq {p q : Type*} (X : Matrix p q ℚ) :
    (X.map ((↑) : ℚ → ℝ)).map (algebraMap ℝ ℂ) = cpx X := by
  ext i j
  simp

/-- `cpx` is multiplicative. -/
private theorem cpx_mul {p q s : ℕ} (X : Matrix (Fin p) (Fin q) ℚ) (Y : Matrix (Fin q) (Fin s) ℚ) :
    cpx (X * Y) = cpx X * cpx Y :=
  Matrix.map_mul

/-- Rows independent over a field `K` can be cancelled on the right. -/
private theorem eq_of_vecMul_eq {K : Type*} [Field K] {r : ℕ} {W : Matrix (Fin r) (Fin n) K}
    (hW : LinearIndependent K fun i => W i) {x y : Fin r → K} (h : x ᵥ* W = y ᵥ* W) : x = y := by
  rw [← sub_eq_zero]
  refine funext (Fintype.linearIndependent_iff.1 hW _ ?_)
  rw [← vecMul_eq_sum, sub_vecMul, h, sub_self]

/-- `μ` is an eigenvalue of a complex matrix exactly when it has a left eigenvector. -/
private theorem mem_spectrum_iff_exists_vecMul {r : ℕ} {X : Matrix (Fin r) (Fin r) ℂ} {μ : ℂ} :
    μ ∈ spectrum ℂ X ↔ ∃ v ≠ 0, v ᵥ* X = μ • v := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    not_not, ← exists_vecMul_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [vecMul_sub, vecMul_smul, vecMul_one, sub_eq_zero, eq_comm]

/-- **Base change of a left kernel.** If the rational vectors `b i` form a basis of the left
kernel of a rational matrix `M`, every complex row `w` with `w M = 0` is a complex combination of
them. -/
private theorem exists_eq_vecMul_of_vecMul_eq_zero {ι : Type*} [Finite ι]
    (M : Matrix (Fin n) ι ℚ) {r : ℕ} (b : Module.Basis (Fin r) ℚ (LinearMap.ker M.vecMulLinear))
    {w : Fin n → ℂ} (hw : w ᵥ* cpx M = 0) :
    ∃ c : Fin r → ℂ, w = c ᵥ* cpx (Matrix.of fun i => (b i : Fin n → ℚ)) := by
  obtain ⟨C, hLC⟩ := Submodule.exists_isCompl (LinearMap.ker M.vecMulLinear)
  obtain ⟨e⟩ : Nonempty (Module.Basis (Fin (Module.finrank ℚ C)) ℚ C) := ⟨Module.finBasis ℚ C⟩
  have hb : LinearIndependent ℚ fun i => (b i : Fin n → ℚ) :=
    b.linearIndependent.map' _ (Submodule.ker_subtype _)
  have he : LinearIndependent ℚ fun j => (e j : Fin n → ℚ) :=
    e.linearIndependent.map' _ C.ker_subtype
  have hbL : Submodule.span ℚ (Set.range fun i => (b i : Fin n → ℚ)) ≤
      LinearMap.ker M.vecMulLinear :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (b i).property)
  have heC : Submodule.span ℚ (Set.range fun j => (e j : Fin n → ℚ)) ≤ C :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (e j).property)
  have hf := linearIndependent_algebraMap_comp_iff (S := ℂ).2
    (hb.sum_type he (hLC.disjoint.mono hbL heC))
  have hcard : Fintype.card (Fin r ⊕ Fin (Module.finrank ℚ C)) = Module.finrank ℂ (Fin n → ℂ) := by
    have hr : Module.finrank ℚ (LinearMap.ker M.vecMulLinear) = r := by
      rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, ← hr,
      Submodule.finrank_add_eq_of_isCompl hLC, Module.finrank_fin_fun, Module.finrank_fin_fun]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
    ((hf.span_eq_top_of_card_eq_finrank' hcard).ge (Submodule.mem_top (x := w)))
  rw [Fintype.sum_sum_type] at hc
  simp only [Sum.elim_inl, Sum.elim_inr] at hc
  -- The images `e j M` are independent, so the coefficients of the `e j` vanish.
  have hg := linearIndependent_algebraMap_comp_iff (S := ℂ).2
    (he.map (f := M.vecMulLinear) (hLC.disjoint.symm.mono_left heC))
  have hcast : ∀ v : Fin n → ℚ, (algebraMap ℚ ℂ ∘ v) ᵥ* cpx M = algebraMap ℚ ℂ ∘ (v ᵥ* M) :=
    fun v => funext fun j => (RingHom.map_vecMul (algebraMap ℚ ℂ) M v j).symm
  have hzero : ∀ j, c (Sum.inr j) = 0 := by
    refine Fintype.linearIndependent_iff.1 hg _ ?_
    rw [← hc, add_vecMul, sum_vecMul, sum_vecMul] at hw
    have hb0 : ∀ i, (b i : Fin n → ℚ) ᵥ* M = 0 := fun i => by
      rw [← Matrix.vecMulLinear_apply]
      exact LinearMap.mem_ker.1 (b i).property
    simpa [smul_vecMul, hcast, hb0] using hw
  refine ⟨fun i => c (Sum.inl i), ?_⟩
  rw [← hc, vecMul_eq_sum]
  simp only [hzero, zero_smul, Finset.sum_const_zero, add_zero]
  rfl

/-- **The uncontrollable part.** For rational `A` and `B` there are a rational `r × n` matrix `W`
with rows independent over `ℚ` and an `r × r` matrix `A_u` with `W A = A_u W` and `W B = 0`, such
that every rational row annihilating every `Aᵏ B` is a rational combination of the rows of `W`, and
every complex row annihilating every `Aᵏ B` is a complex combination of them. -/
private theorem exists_uncontrollable (A : Matrix (Fin n) (Fin n) ℚ)
    (B : Matrix (Fin n) (Fin m) ℚ) :
    ∃ (r : ℕ) (W : Matrix (Fin r) (Fin n) ℚ) (Au : Matrix (Fin r) (Fin r) ℚ),
      W * A = Au * W ∧ W * B = 0 ∧ LinearIndependent ℚ (fun i => W i) ∧
      LinearIndependent ℂ (fun i => cpx W i) ∧
      (∀ v : Fin n → ℚ, (∀ k : ℕ, v ᵥ* (A ^ k * B) = 0) → ∃ c, v = c ᵥ* W) ∧
      ∀ w : Fin n → ℂ, (∀ k : ℕ, w ᵥ* cpx (A ^ k * B) = 0) → ∃ c, w = c ᵥ* cpx W := by
  set L := LinearMap.ker (ctrb A B).vecMulLinear
  have hL : ∀ v, v ∈ L ↔ ∀ k : ℕ, v ᵥ* (A ^ k * B) = 0 := fun v => by
    rw [LinearMap.mem_ker, vecMulLinear_apply, vecMul_ctrb_eq_zero_iff]
  let b := Module.finBasis ℚ L
  have hinv : ∀ i, (b i : Fin n → ℚ) ᵥ* A ∈ L := fun i => (hL _).2 fun k => by
    rw [vecMul_vecMul, ← Matrix.mul_assoc, ← pow_succ']
    exact (hL _).1 (b i).property (k + 1)
  have hrow : ∀ v : L, (v : Fin n → ℚ) = b.repr v ᵥ* Matrix.of fun i => (b i : Fin n → ℚ) := by
    intro v
    rw [vecMul_eq_sum]
    conv_lhs => rw [← b.sum_repr v]
    rw [Submodule.coe_sum]
    rfl
  have hind : LinearIndependent ℚ fun i => (b i : Fin n → ℚ) :=
    b.linearIndependent.map' _ L.ker_subtype
  have hindC : LinearIndependent ℂ fun i => cpx (Matrix.of fun i => (b i : Fin n → ℚ)) i := by
    have e : (fun i => cpx (Matrix.of fun i => (b i : Fin n → ℚ)) i) =
        fun i => algebraMap ℚ ℂ ∘ (b i : Fin n → ℚ) := by
      funext i j
      simp
    rw [e]
    exact linearIndependent_algebraMap_comp_iff.2 hind
  refine ⟨_, Matrix.of fun i => (b i : Fin n → ℚ), Matrix.of fun i => b.repr ⟨_, hinv i⟩, ?_, ?_,
    hind, hindC, fun v hv => ⟨_, hrow ⟨v, (hL v).2 hv⟩⟩, ?_⟩
  · funext i
    exact (hrow ⟨_, hinv i⟩ :)
  · funext i j
    have := (hL _).1 (b i).property 0
    rw [pow_zero, Matrix.one_mul] at this
    exact congrFun this j
  · intro w hw
    refine exists_eq_vecMul_of_vecMul_eq_zero (ctrb A B) b (funext fun kj => ?_)
    have := congrFun (hw kj.1) kj.2
    simpa [ctrb, cpx, vecMul, dotProduct] using this

/-- `rowsMul l k n X Y` has `l` rows of `n` entries when `X` has `l` rows. -/
private theorem isShape_rowsMul {l k : ℕ} {X Y : List (List ℚ)} (hX : X.length = l) :
    isShape l n (rowsMul l k n X Y) = true := by
  simp [isShape, rowsMul, hX, ListMatrix.length_transpose]

/-- A list of `r` rows of entries all `0` in the first `r × m` block passes `isZeroRows`. -/
private theorem isZeroRows_of_eq_zero {r : ℕ} {rows : List (List ℚ)} (h : ofLists r m rows = 0) :
    isZeroRows r m rows = true := by
  simp only [isZeroRows, List.all_eq_true, List.mem_range, beq_iff_eq]
  intro i hi j hj
  simpa [ofLists_apply, ofList_apply] using congrFun (congrFun h ⟨i, hi⟩) ⟨j, hj⟩

end Completeness

namespace UnstabilizableCert

variable {n m : ℕ} {A B : List (List ℚ)}

/-- The rational facts behind an accepted certificate. -/
private theorem ratFacts_of_check {c : UnstabilizableCert} (h : c.check n m A B = true) :
    isShape n n A = true ∧ isShape n m B = true ∧
      ofLists c.dim n c.W * ofLists n n A = ofLists c.dim c.dim c.Au * ofLists c.dim n c.W ∧
      ofLists c.dim n c.W * ofLists n m B = 0 ∧
      ofLists c.dim n c.W *ᵥ ofList n c.x₀ = ofList c.dim c.inst.x₀ := by
  have h0 : (ofLists c.dim m (rowsMul c.dim n m c.W B)).map ((↑) : ℚ → ℝ) = 0 :=
    (realOfRows_mul _ _ _ _ _).symm.trans (facts_of_check h).2.1
  rw [ofLists_rowsMul] at h0
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hA⟩, hBs⟩, -⟩, hWA⟩, -⟩, hz⟩, -⟩, -⟩ := h
  refine ⟨hA, hBs, by rw [← ofLists_rowsMul, ← ofLists_rowsMul, hWA], ?_, by
    rw [← ofList_rowsMulVec, hz]⟩
  exact Matrix.map_injective Rat.cast_injective (h0.trans (Matrix.map_zero _ Rat.cast_zero).symm)

/-- **Transfer of an instability witness.** If `M A_u = A_u' M` for rational matrices and
`P` is an instability witness for `A_u'` with rate `ε` and a vector `M z`, then `Mᵀ P M` is one
for `A_u` with the vector `z`, so `A_u` has an eigenvalue `μ` with `ε ≤ re μ`. -/
private theorem exists_mem_spectrum_of_mul_eq {p r : ℕ} {M : Matrix (Fin p) (Fin r) ℚ}
    {Au : Matrix (Fin r) (Fin r) ℚ} {Au' : Matrix (Fin p) (Fin p) ℚ} (hM : M * Au = Au' * M)
    {P : Matrix (Fin p) (Fin p) ℝ} {ε : ℝ}
    (hQ : (-((Au'.map ((↑) : ℚ → ℝ) - ε • 1)ᵀ * P +
      P * (Au'.map ((↑) : ℚ → ℝ) - ε • 1))).PosSemidef)
    {z : Fin r → ℝ} (hz : M.map ((↑) : ℚ → ℝ) *ᵥ z ⬝ᵥ P *ᵥ (M.map ((↑) : ℚ → ℝ) *ᵥ z) < 0) :
    ∃ μ ∈ spectrum ℂ (cpx Au), ε ≤ μ.re := by
  set Mr := M.map ((↑) : ℚ → ℝ) with hMr
  have hshift : Mr * (Au.map ((↑) : ℚ → ℝ) - ε • 1) = (Au'.map ((↑) : ℚ → ℝ) - ε • 1) * Mr := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hMr, ← map_mul_ratCast, hM, map_mul_ratCast,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  have hQ' := hQ.conjTranspose_mul_mul_same Mr
  rw [conjTranspose_eq_transpose_of_trivial] at hQ'
  have hQM : (-((Au.map ((↑) : ℚ → ℝ) - ε • 1)ᵀ * (Mrᵀ * P * Mr) +
      (Mrᵀ * P * Mr) * (Au.map ((↑) : ℚ → ℝ) - ε • 1))).PosSemidef := by
    convert hQ' using 1
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul]
    congr 2
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, hshift, transpose_mul]
      simp only [Matrix.mul_assoc]
    · rw [Matrix.mul_assoc, hshift]
      simp only [Matrix.mul_assoc]
  have hx : z ⬝ᵥ (Mrᵀ * P * Mr) *ᵥ z < 0 := by
    rwa [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [← cpx_eq]
  exact exists_mem_spectrum_le_re_of_posSemidef hQM hx

/-- **Soundness, as an uncontrollable mode.** An accepted certificate with positive rate gives
an eigenvalue `μ` of `A` with `re μ > 0` and a left eigenvector `w ≠ 0` with `wᵀ B = 0`. -/
private theorem exists_mode_of_check {c : UnstabilizableCert} (hc : c.check n m A B = true)
    (hr : 0 < c.inst.rate) :
    ∃ μ : ℂ, 0 < μ.re ∧ ∃ w : Fin n → ℂ, w ≠ 0 ∧ w ᵥ* cpx (ofLists n n A) = μ • w ∧
      w ᵥ* cpx (ofLists n m B) = 0 := by
  obtain ⟨r, W, Au, hWA, hWB, hind, hindC, hratW, -⟩ :=
    exists_uncontrollable (ofLists n n A) (ofLists n m B)
  obtain ⟨-, -, hWA', hWB', hz⟩ := ratFacts_of_check hc
  set W' := ofLists c.dim n c.W
  set Au' := ofLists c.dim c.dim c.Au
  -- The rows of the certificate's `W` lie in the left annihilator, so `W' = M W`.
  have hpow : ∀ k : ℕ, W' * ofLists n n A ^ k = Au' ^ k * W' := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hWA',
        ← Matrix.mul_assoc, ← pow_succ]
  choose M hM using fun i => hratW (W' i) fun k => by
    have : W' * (ofLists n n A ^ k * ofLists n m B) = 0 := by
      rw [← Matrix.mul_assoc, hpow, Matrix.mul_assoc, hWB', Matrix.mul_zero]
    exact congrFun this i
  have hW' : W' = Matrix.of M * W := funext fun i => hM i
  have hMAu : Matrix.of M * Au = Au' * Matrix.of M := funext fun i => eq_of_vecMul_eq hind <| by
    change ((Matrix.of M * Au) * W) i = ((Au' * Matrix.of M) * W) i
    rw [Matrix.mul_assoc, ← hWA, ← Matrix.mul_assoc, ← hW', hWA', Matrix.mul_assoc, ← hW']
  obtain ⟨hneg, hQ⟩ := InstabilityCert.sound_of_check (facts_of_check hc).2.2.2
  have hMx : (Matrix.of M).map ((↑) : ℚ → ℝ) *ᵥ (fun i => (((W *ᵥ ofList n c.x₀) i : ℚ) : ℝ)) =
      fun i => ((ofList c.dim c.inst.x₀ i : ℚ) : ℝ) := funext fun i => by
    have := RingHom.map_mulVec (Rat.castHom ℝ) (Matrix.of M) (W *ᵥ ofList n c.x₀) i
    rw [mulVec_mulVec, ← hW', hz] at this
    exact this.symm
  obtain ⟨μ, hμ, hle⟩ := exists_mem_spectrum_of_mul_eq hMAu hQ (by rwa [hMx])
  obtain ⟨v, hv0, hv⟩ := mem_spectrum_iff_exists_vecMul.1 hμ
  refine ⟨μ, (Rat.cast_pos.2 hr).trans_le hle, v ᵥ* cpx W,
    fun h0 => hv0 (eq_of_vecMul_eq hindC (by rw [h0, zero_vecMul])), ?_, ?_⟩
  · rw [vecMul_vecMul, ← cpx_mul, hWA, cpx_mul, ← vecMul_vecMul, hv, smul_vecMul]
  · rw [vecMul_vecMul, ← cpx_mul, hWB]
    simp [cpx]

/-- An accepted certificate from rational matrices: rows `W` (`r × n`) and `A_u` with
`W A = A_u W` and `W B = 0`, an accepted instability certificate for `A_u` with positive rate,
and `x₀` with `W x₀ = z₀`. -/
private theorem exists_check_of_mul_eq (hA : isShape n n A = true) (hB : isShape n m B = true)
    {r : ℕ} {W : Matrix (Fin r) (Fin n) ℚ} {Au : List (List ℚ)} (hAu : isShape r r Au = true)
    (hWA : W * ofLists n n A = ofLists r r Au * W) (hWB : W * ofLists n m B = 0)
    {P : List (List ℚ)} {inst : InstabilityCert} (hinst : inst.check r Au P = true)
    (hrate : 0 < inst.rate) {x : Fin n → ℚ} (hx : W *ᵥ x = ofList r inst.x₀) :
    ∃ c : UnstabilizableCert, c.check n m A B = true ∧ 0 < c.inst.rate := by
  obtain ⟨WR, hWR, rfl⟩ := exists_isShape_ofLists_eq W
  have hlen : inst.x₀.length = r := by
    simp only [InstabilityCert.check, Bool.and_eq_true, beq_iff_eq] at hinst
    exact hinst.1.1.1.2
  have hrows : ∀ {k} {X : List (List ℚ)}, isShape r k X = true → X.length = r := fun h => by
    simp only [isShape, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1
  have hofFn : ofList n (List.ofFn x) = x := funext fun j => by
    simp [ofList_apply, List.getD_eq_getElem?_getD]
  refine ⟨⟨r, WR, Au, P, inst, List.ofFn x⟩, ?_, hrate⟩
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.length_ofFn]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hWR, hA⟩, hB⟩, trivial⟩, ?_⟩, ?_⟩, ?_⟩, hrate.le⟩, hinst⟩
  · exact eq_of_ofLists_eq (isShape_rowsMul (hrows hWR)) (isShape_rowsMul (hrows hAu))
      (by rw [ofLists_rowsMul, ofLists_rowsMul, hWA])
  · exact isZeroRows_of_eq_zero (by rw [ofLists_rowsMul, hWB])
  · refine List.ext_getElem (by simp [rowsMulVec, hlen]) fun i h1 h2 => ?_
    have h1' : i < r := by simpa [rowsMulVec] using h1
    have := congrFun (ofList_rowsMulVec r n WR (List.ofFn x)) ⟨i, h1'⟩
    rw [hofFn, hx] at this
    simpa only [ofList_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2, Option.getD_some] using this

/-- **Completeness, from an uncontrollable mode.** An eigenvalue `μ` of `A` with `re μ > 0` and
a left eigenvector `w ≠ 0` with `wᵀ B = 0` give an accepted certificate with positive rate. -/
private theorem exists_check_of_mode (hA : isShape n n A = true) (hB : isShape n m B = true)
    {μ : ℂ} (hμ : 0 < μ.re) {w : Fin n → ℂ} (hw0 : w ≠ 0)
    (hwA : w ᵥ* cpx (ofLists n n A) = μ • w) (hwB : w ᵥ* cpx (ofLists n m B) = 0) :
    ∃ c : UnstabilizableCert, c.check n m A B = true ∧ 0 < c.inst.rate := by
  obtain ⟨r, W, Au, hWA, hWB, hind, hindC, -, hcpxW⟩ :=
    exists_uncontrollable (ofLists n n A) (ofLists n m B)
  have hpow : ∀ k : ℕ, w ᵥ* cpx (ofLists n n A ^ k) = μ ^ k • w := fun k => by
    induction k with
    | zero => simp [cpx]
    | succ k ih => rw [pow_succ, cpx_mul, ← vecMul_vecMul, ih, smul_vecMul, hwA, smul_smul,
        pow_succ]
  obtain ⟨c, rfl⟩ := hcpxW w fun k => by
    rw [cpx_mul, ← vecMul_vecMul, hpow, smul_vecMul, hwB, smul_zero]
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hw0 (zero_vecMul _)
  have heig : c ᵥ* cpx Au = μ • c := eq_of_vecMul_eq hindC <| by
    rw [vecMul_vecMul, ← cpx_mul, ← hWA, cpx_mul, ← vecMul_vecMul, hwA, smul_vecMul]
  have hsurj : LinearMap.range W.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun, finrank_range_mulVecLin, ← finrank_span_range_row]
    exact (finrank_span_eq_card hind).trans (Fintype.card_fin r)
  obtain ⟨AuR, hAuR, rfl⟩ := exists_isShape_ofLists_eq Au
  obtain ⟨P, inst, hinst, hrate⟩ := InstabilityCert.exists_check_iff_exists_re_pos.2
    ⟨hAuR, μ, by rw [cpx_eq]; exact mem_spectrum_iff_exists_vecMul.2 ⟨c, hc0, heig⟩, hμ⟩
  obtain ⟨x, hx⟩ := hsurj.ge (Submodule.mem_top (x := ofList r inst.x₀))
  exact exists_check_of_mul_eq hA hB hAuR hWA hWB hinst hrate hx

/-- **Completeness off the boundary.** For rational `A` (`n × n`) and `B` (`n × m`) given by
their rows, an accepted certificate with positive rate exists exactly when the rows have the
right shapes and `A` has an *uncontrollable mode with positive real part*: a complex eigenvalue
`μ` with `re μ > 0` and a left eigenvector `w ≠ 0`, `wᵀ A = μ wᵀ`, with `wᵀ B = 0`.

The certificate is built from a rational basis `W` of the left annihilator of the
controllability matrix `[B, A B, …, Aⁿ⁻¹ B]`, the matrix `A_u` with `W A = A_u W`, and the
instability certificate for `A_u` given by `InstabilityCert.exists_check_iff_exists_re_pos`.
Completeness is a statement of existence: no solver is formalized. An uncontrollable mode on the
imaginary axis, as an uncontrollable integrator, is not covered: no certificate with a positive
rate exists then. -/
theorem exists_check_iff_exists_re_pos :
    (∃ c : UnstabilizableCert, c.check n m A B = true ∧ 0 < c.inst.rate) ↔
      isShape n n A = true ∧ isShape n m B = true ∧ ∃ μ : ℂ, 0 < μ.re ∧ ∃ w : Fin n → ℂ, w ≠ 0 ∧
        w ᵥ* (realOfRows n n A).map (algebraMap ℝ ℂ) = μ • w ∧
        w ᵥ* (realOfRows n m B).map (algebraMap ℝ ℂ) = 0 := by
  rw [realOfRows, realOfRows, cpx_eq, cpx_eq]
  refine ⟨fun ⟨c, hc, hr⟩ => ?_, fun ⟨hA, hB, μ, hμ, w, hw0, hwA, hwB⟩ =>
    exists_check_of_mode hA hB hμ hw0 hwA hwB⟩
  obtain ⟨hA, hB, -⟩ := ratFacts_of_check hc
  exact ⟨hA, hB, exists_mode_of_check hc hr⟩

end UnstabilizableCert

end Cslib.LinearAlgebra
