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
irrational eigenvalue or eigenvector supplies no such data directly. Whether every pair `(A, B)`
with an uncontrollable mode of positive real part has an accepted certificate (completeness) is
not proved here.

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

end Cslib.LinearAlgebra
