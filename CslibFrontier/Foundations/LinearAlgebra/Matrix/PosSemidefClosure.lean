/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, entrywise powers and power-series closure of PSD matrices)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.Matrix.Order

/-!
# Analytic and Hadamard closure of positive semidefinite matrices

Mathlib already provides algebraic closure (`Matrix.PosSemidef.add`, `Matrix.PosSemidef.smul`,
`Matrix.PosSemidef.submatrix`, `Matrix.PosSemidef.kronecker`, `Matrix.PosSemidef.hadamard`),
pointwise-limit closure (`isClosed_setOfPred_posSemidef`), and arbitrary PSD series closure
(`PosSemidef.of_hasSum`, `PosSemidef.tsum`). This module adds diagonal congruence (`diag_mul`,
via the Schur product theorem) together with the entrywise-power and power-series clauses of
[MohriRostamizadehTalwalkar2018, Theorem 6.10] on `Matrix X X 𝕜` over any `[RCLike 𝕜]` and
arbitrary (possibly infinite) index type `X`.

## Main results

* `Matrix.PosSemidef.diag_mul`: diagonal congruence `(x, y) ↦ g x * K x y * star (g y)` preserves
  `Matrix.PosSemidef`.
* `Matrix.PosSemidef.hadamardPow`: entrywise `d`-th powers preserve `Matrix.PosSemidef`.
* `Matrix.PosSemidef.of_hasSum_pow`: entrywise convergent power series with nonnegative real
  coefficients preserve `Matrix.PosSemidef`.
* `Matrix.PosSemidef.kroneckerPow`: `k`-fold Kronecker powers preserve `Matrix.PosSemidef`.
* `Matrix.PosSemidef.kroneckerPow_sub`: operator monotonicity `0 ≤ A ≤ B → A^{⊗ k} ≤ B^{⊗ k}`
  for Kronecker powers of positive semidefinite matrices.

## References

* [M. Mohri, A. Rostamizadeh, A. Talwalkar, *Foundations of Machine Learning*, 2nd
  ed.][MohriRostamizadehTalwalkar2018], Section 6.2.3, Theorem 6.10
-/

public section

open scoped ComplexOrder Kronecker

namespace Matrix.PosSemidef

variable {X 𝕜 : Type*} [RCLike 𝕜]

/-- **Diagonal congruence** preserves positive semidefiniteness: if `K : Matrix X X 𝕜` is positive
semidefinite, then `(x, y) ↦ g x * K x y * star (g y)` is positive semidefinite. -/
theorem diag_mul {K : Matrix X X 𝕜} (hK : K.PosSemidef) (g : X → 𝕜) :
    (Matrix.of fun x y => g x * K x y * star (g y)).PosSemidef := by
  have heq : (Matrix.of fun x y => g x * K x y * star (g y)) =
      Matrix.vecMulVec g (star g) ⊙ K := by
    ext x y
    simp only [Matrix.of_apply, Matrix.hadamard_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    ring
  rw [heq]
  exact (Matrix.posSemidef_vecMulVec_self_star g).hadamard hK

/-- **Entrywise powers** of a positive semidefinite matrix are positive semidefinite
[MohriRostamizadehTalwalkar2018, Theorem 6.10]. -/
theorem hadamardPow {K : Matrix X X 𝕜} (hK : K.PosSemidef) (d : ℕ) :
    (Matrix.of fun x y => K x y ^ d).PosSemidef := by
  induction d with
  | zero =>
    have h1 : (Matrix.of fun _ _ : X => (1 : 𝕜)) =
        Matrix.vecMulVec (fun _ => (1 : 𝕜)) (star fun _ : X => (1 : 𝕜)) := by
      ext x y
      simp [Matrix.vecMulVec_apply]
    simpa [pow_zero, h1] using Matrix.posSemidef_vecMulVec_self_star (fun _ : X => (1 : 𝕜))
  | succ d ih =>
    have heq : (Matrix.of fun x y => K x y ^ (d + 1)) =
        (Matrix.of fun x y => K x y ^ d) ⊙ K := by
      ext x y
      simp [pow_succ]
    rw [heq]
    exact ih.hadamard hK

/-- **Power-series composition (`HasSum` form)** [MohriRostamizadehTalwalkar2018, Theorem 6.10]:
if `K : Matrix X X 𝕜` is positive semidefinite and every entry `M x y` is the sum of a series
`∑ n, a n • K x y ^ p n` with nonnegative real coefficients `a n ≥ 0`, then `M` is positive
semidefinite. -/
theorem of_hasSum_pow {ι : Type*} {K M : Matrix X X 𝕜} (hK : K.PosSemidef) {a : ι → ℝ}
    {p : ι → ℕ} (ha : ∀ n, 0 ≤ a n)
    (hsum : ∀ x y, HasSum (fun n => a n • K x y ^ p n) (M x y)) :
    M.PosSemidef :=
  _root_.PosSemidef.of_hasSum
    (f := fun n => a n • (Matrix.of fun x y => K x y ^ p n))
    (Matrix.hasSum_iff.2 fun x y => by
      simpa only [Matrix.smul_apply, Matrix.of_apply] using hsum x y)
    fun n => (hK.hadamardPow (p n)).smul (ha n)

/-- **Kronecker powers** of a positive semidefinite matrix are positive semidefinite. -/
theorem kroneckerPow {A : Matrix X X 𝕜} (hA : A.PosSemidef) (k : ℕ) :
    (Matrix.kroneckerPow A k).PosSemidef := by
  classical
  induction k with
  | zero =>
    rw [Matrix.kroneckerPow_zero]
    exact PosSemidef.one
  | succ k ih =>
    rw [Matrix.kroneckerPow_succ_eq_submatrix]
    exact (hA.kronecker ih).submatrix _

/-- **Operator monotonicity of Kronecker powers**: if `A` and `B - A` are positive semidefinite,
then `B^{⊗ k} - A^{⊗ k}` is positive semidefinite. -/
theorem kroneckerPow_sub {A B : Matrix X X 𝕜}
    (hA : A.PosSemidef) (hBA : (B - A).PosSemidef) (k : ℕ) :
    (Matrix.kroneckerPow B k - Matrix.kroneckerPow A k).PosSemidef := by
  classical
  have hB : B.PosSemidef := by
    simpa only [add_sub_cancel] using hA.add hBA
  induction k with
  | zero =>
    simp [PosSemidef.zero]
  | succ k ih =>
    have hstep :
        Matrix.kroneckerPow B (k + 1) - Matrix.kroneckerPow A (k + 1) =
          ((B - A) ⊗ₖ Matrix.kroneckerPow B k +
              A ⊗ₖ (Matrix.kroneckerPow B k - Matrix.kroneckerPow A k)).submatrix
            (Fin.consEquiv fun _ => X).symm (Fin.consEquiv fun _ => X).symm := by
      ext x y
      simp only [Matrix.sub_apply, Matrix.add_apply, submatrix_apply, kroneckerMap_apply,
        Matrix.kroneckerPow_apply, Fin.prod_univ_succ, Fin.consEquiv_symm_apply, Fin.tail]
      ring
    rw [hstep]
    exact ((hBA.kronecker (hB.kroneckerPow k)).add (hA.kronecker ih)).submatrix _

end Matrix.PosSemidef
