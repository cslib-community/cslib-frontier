/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Expander.BipartiteRotation
public import CslibFrontier.Foundations.Combinatorics.Expander.GodsilAndStrictRamanujan
public import CslibFrontier.Foundations.Combinatorics.Expander.MarcusSpielmanSrivastava
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Cubic Circulant Ramanujan Family `Circ(n; {0, 1, 4})`

This module formalizes the explicit, zero-PRNG cubic circulant bipartite family
`A^(n) = I_n + S_n + S_n^4` and its signed companion `W^(n) = -I_n + S_n + S_n^4` on `ZMod n`
(`d = 3`, odd and tie-free), together with exact real-matrix sum-of-squares (SOS) certificates
and the sharp girth-6 joint-Ramanujan window `9 ≤ n ≤ 31`:

1. **Universal Real-Matrix SOS Theorems (`∀ n ≥ 1`, zero complex roots / eigenvalues):**
   Setting `T = (S_n + S_nᵀ) / 2` and `D = (S_n - S_nᵀ) / 2` (`Dᵀ D = I_n - T²`), polynomial
   evaluation `Polynomial.aeval T` gives three exact matrix SOS decompositions valid for every
   `n ≥ 1`:
   - `signedCirc014_opNorm_sq_le` / `signedCirc014_mulVec_sqNorm_le`:
     `‖W^(n)ᵀ v‖₂² = ‖W^(n) v‖₂² ≤ (2179 / 275) ‖v‖₂² < 8 ‖v‖₂²`, whence
     `‖W^(n)‖_{ℓ²} ≤ √(2179 / 275) < 2 √2 = 2 √(d - 1)` (`l2_opNorm_signedCirc014_le`).
   - `signedCirc014_lower_sv_sq`: `(67 / 1156) ‖v‖₂² ≤ ‖W^(n)ᵀ v‖₂²`, proving `W^(n)` is
     invertible (full rank `n`) for all `n ≥ 1`.
   - `unsignedCirc014_lower_sv_sq`: `(37 / 256) ‖v‖₂² ≤ ‖A^(n)ᵀ v‖₂²`, proving `A^(n)` is
     invertible (full rank `n`) for all `n ≥ 1`.
2. **Sharp Girth-6 Characterization (`circ014_c4Free_iff`):**
   For `n ≥ 5`, the bipartite simple graph `circ014SimpleGraph n` has no `4`-cycles (girth `≥ 6`)
   if and only if `9 ≤ n`, with an explicit `4`-cycle witness at `n = 8`.
3. **Sharp Unsigned-Ramanujan Window (`1 ≤ n ≤ 31` vs. `n ≥ 32`):**
   Using elementary discrete Fourier analysis on `ZMod n` and exact rational cosine bounds
   (`cos (2 π / 31) ≤ 48 / 49`, `50 / 51 ≤ cos (2 π / 32)`), we prove:
   - `unsignedCirc014_strict_ramanujan_of_le_31`: for all `1 ≤ n ≤ 31` and mean-zero `v`,
     `‖A^(n) v‖₂² ≤ (8 - 106755 / 5764801) ‖v‖₂² < 8 ‖v‖₂²`.
   - `unsignedCirc014_not_ramanujan_of_ge_32`: for every `n ≥ 32`, there exists a mean-zero
     real vector `v` with `‖A^(n) v‖₂² > 8 ‖v‖₂²`, witnessing failure of the Ramanujan bound.
   - `circ014_joint_ramanujan_girth6_iff`: for `n ≥ 5`, `Circ(n; {0, 1, 4})` is simultaneously
     `C_4`-free and jointly Ramanujan (unsigned and signed) if and only if `9 ≤ n ≤ 31`.
4. **Canonical Expander & Spectral Discrepancy Bridges:**
   - `circ014BipartiteRotation n` (`Cslib.BipartiteRotationMap`): `nontrivialSingularValue`
     strictly `< 2 √2 / 3` (`n ≤ 31`), feeding `BipartiteRotationMap.abs_card_interedges_sub_le`.
   - `circ014SimpleGraph n` (`SimpleGraph (ZMod n ⊕ ZMod n)`): `IsStrictRamanujanBipartite`,
     `IsRamanujanBipartite`, and `Connected` for all `5 ≤ n ≤ 31`, and
     `¬ IsRamanujanBipartite` for all `n ≥ 32`.
   - `abs_sum_sum_signedCirc014_le`: signed rectangle discrepancy
     `|∑ i ∈ U, ∑ j ∈ V, W^(n)_{i,j}| ≤ √(2179 / 275) √|U| √|V| < 2 √2 √|U| √|V|` for all `n ≥ 1`.

## Main definitions

* `Cslib.ExplicitRamanujanMaj4.shiftMat`, `symShift`, `skewShift`: cyclic shift and its
  symmetric/skew parts on `ZMod n`.
* `Cslib.ExplicitRamanujanMaj4.unsignedCirc014`, `signedCirc014`: unsigned `I + S + S^4` and
  signed `-I + S + S^4` circulant matrices.
* `Cslib.ExplicitRamanujanMaj4.IsBipartiteC4Free`: absence of `4`-cycles in a bipartite graph.
* `Cslib.ExplicitRamanujanMaj4.circ014BipartiteRotation`: `BipartiteRotationMap` for
  `Circ(n; {0, 1, 4})`.
* `Cslib.ExplicitRamanujanMaj4.circ014SimpleGraph`: `SimpleGraph (ZMod n ⊕ ZMod n)` for
  `Circ(n; {0, 1, 4})`.

## Main results

* `Cslib.ExplicitRamanujanMaj4.signedCirc014_opNorm_sq_le`,
  `Cslib.ExplicitRamanujanMaj4.signedCirc014_mulVec_sqNorm_le`,
  `Cslib.ExplicitRamanujanMaj4.l2_opNorm_signedCirc014_le`,
  `Cslib.ExplicitRamanujanMaj4.abs_sum_sum_signedCirc014_le`: universal strict signed-Ramanujan
  norm and discrepancy bounds for all `n ≥ 1`.
* `Cslib.ExplicitRamanujanMaj4.signedCirc014_lower_sv_sq`,
  `Cslib.ExplicitRamanujanMaj4.unsignedCirc014_lower_sv_sq`: universal singular-value lower
  bounds and invertibility (full rank `n`) for all `n ≥ 1`.
* `Cslib.ExplicitRamanujanMaj4.circ014_c4Free_iff`: exact `C_4`-free characterization `9 ≤ n`.
* `Cslib.ExplicitRamanujanMaj4.unsignedCirc014_strict_ramanujan_of_le_31`,
  `Cslib.ExplicitRamanujanMaj4.unsignedCirc014_not_ramanujan_of_ge_32`,
  `Cslib.ExplicitRamanujanMaj4.circ014_joint_ramanujan_girth6_iff`: exact sharp window
  `9 ≤ n ≤ 31`.
* `Cslib.ExplicitRamanujanMaj4.circ014SimpleGraph_isStrictRamanujan`,
  `Cslib.ExplicitRamanujanMaj4.circ014SimpleGraph_connected`,
  `Cslib.ExplicitRamanujanMaj4.circ014SimpleGraph_not_isRamanujan_of_ge_32`,
  `Cslib.ExplicitRamanujanMaj4.circ014BipartiteRotation_nontrivialSingularValue_lt`:
  canonical `cslib-frontier` Ramanujan and bipartite-rotation witnesses.

## References

* [S. Hoory, N. Linial, A. Wigderson, *Expander graphs and their applications*]
  [HooryLinialWigderson2006]
* [A. W. Marcus, D. A. Spielman, and N. Srivastava, *Interlacing Families I: Bipartite
  Ramanujan Graphs of All Degrees*][MarcusSpielmanSrivastava2015]
-/

public section

namespace Cslib.ExplicitRamanujanMaj4

open Finset Matrix Polynomial
open scoped BigOperators Matrix.Norms.L2Operator

/-! ### Section 1: Cyclic Shift Algebra on `ZMod n` -/

/-- The cyclic shift matrix `(S_n)_{i, j} = 1` iff `j = i + 1` in `ZMod n`. -/
@[expose] def shiftMat (n : ℕ) : Matrix (ZMod n) (ZMod n) ℝ :=
  Matrix.of fun i j => if j = i + 1 then 1 else 0

/-- Symmetrized shift `T_n = (S_n + S_nᵀ) / 2`. -/
@[expose] noncomputable def symShift (n : ℕ) : Matrix (ZMod n) (ZMod n) ℝ :=
  ((1 : ℝ) / 2) • (shiftMat n + (shiftMat n)ᵀ)

/-- Skew-symmetric shift `D_n = (S_n - S_nᵀ) / 2`. -/
@[expose] noncomputable def skewShift (n : ℕ) : Matrix (ZMod n) (ZMod n) ℝ :=
  ((1 : ℝ) / 2) • (shiftMat n - (shiftMat n)ᵀ)

/-- Unsigned cubic circulant biadjacency `A^(n) = I_n + S_n + S_n^4`. -/
@[expose] def unsignedCirc014 (n : ℕ) [NeZero n] : Matrix (ZMod n) (ZMod n) ℝ :=
  (1 : Matrix (ZMod n) (ZMod n) ℝ) + shiftMat n + shiftMat n ^ 4

/-- Signed cubic circulant biadjacency `W^(n) = -I_n + S_n + S_n^4`. -/
@[expose] def signedCirc014 (n : ℕ) [NeZero n] : Matrix (ZMod n) (ZMod n) ℝ :=
  -(1 : Matrix (ZMod n) (ZMod n) ℝ) + shiftMat n + shiftMat n ^ 4

section ShiftAlgebra

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
@[simp] theorem shiftMat_apply (i j : ZMod n) :
    shiftMat n i j = if j = i + 1 then 1 else 0 := rfl

@[simp] theorem shiftMat_mulVec (v : ZMod n → ℝ) (i : ZMod n) :
    (shiftMat n *ᵥ v) i = v (i + 1) := by
  simp [Matrix.mulVec, dotProduct, shiftMat]

@[simp] theorem shiftMat_transpose_mulVec (v : ZMod n → ℝ) (i : ZMod n) :
    ((shiftMat n)ᵀ *ᵥ v) i = v (i - 1) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, shiftMat_apply]
  rw [Finset.sum_eq_single (i - 1)]
  · simp
  · intro b _ hb
    have hne : i ≠ b + 1 := fun h => hb (by rw [h]; ring)
    simp [hne]
  · intro h; exact absurd (mem_univ _) h

@[simp] theorem shiftMat_pow_mulVec (k : ℕ) (v : ZMod n → ℝ) (i : ZMod n) :
    (shiftMat n ^ k *ᵥ v) i = v (i + (k : ZMod n)) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, shiftMat_mulVec, ih]
    push_cast
    ring_nf

@[simp] theorem shiftMat_pow_apply (k : ℕ) (i j : ZMod n) :
    (shiftMat n ^ k) i j = if j = i + (k : ZMod n) then 1 else 0 := by
  have h := shiftMat_pow_mulVec (n := n) k (Pi.single j 1) i
  have hL : (shiftMat n ^ k *ᵥ Pi.single j (1 : ℝ)) i = (shiftMat n ^ k) i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← hL, h, Pi.single_apply]
  by_cases hij : j = i + (k : ZMod n)
  · simp [hij]
  · have hji : i + (k : ZMod n) ≠ j := fun heq => hij heq.symm
    simp [hij, hji]

theorem shiftMat_mul_transpose : shiftMat n * (shiftMat n)ᵀ = 1 := by
  ext i j
  have h := congrFun
    ((Matrix.mulVec_mulVec (Pi.single j (1 : ℝ)) (shiftMat n) (shiftMat n)ᵀ).symm) i
  have hL : ((shiftMat n * (shiftMat n)ᵀ) *ᵥ Pi.single j (1 : ℝ)) i =
      (shiftMat n * (shiftMat n)ᵀ) i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← hL, h, shiftMat_mulVec, shiftMat_transpose_mulVec, add_sub_cancel_right]
  rw [Matrix.one_apply, Pi.single_apply]

theorem transpose_mul_shiftMat : (shiftMat n)ᵀ * shiftMat n = 1 := by
  ext i j
  have h := congrFun
    ((Matrix.mulVec_mulVec (Pi.single j (1 : ℝ)) (shiftMat n)ᵀ (shiftMat n)).symm) i
  have hL : (((shiftMat n)ᵀ * shiftMat n) *ᵥ Pi.single j (1 : ℝ)) i =
      ((shiftMat n)ᵀ * shiftMat n) i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← hL, h, shiftMat_transpose_mulVec, shiftMat_mulVec, sub_add_cancel]
  rw [Matrix.one_apply, Pi.single_apply]

theorem commute_shiftMat_transpose : Commute (shiftMat n) (shiftMat n)ᵀ := by
  rw [Commute, SemiconjBy, shiftMat_mul_transpose, transpose_mul_shiftMat]

omit [NeZero n] in
theorem symShift_transpose : (symShift n)ᵀ = symShift n := by
  simp [symShift, Matrix.transpose_smul, Matrix.transpose_add, add_comm]

omit [NeZero n] in
theorem skewShift_transpose : (skewShift n)ᵀ = -skewShift n := by
  simp only [skewShift, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose]
  rw [← smul_neg, neg_sub]

theorem commute_skewShift_symShift : Commute (skewShift n) (symShift n) := by
  rw [Commute, SemiconjBy, skewShift, symShift, smul_mul_smul_comm, smul_mul_smul_comm]
  congr 1
  simp only [mul_add, add_mul, sub_mul, mul_sub, shiftMat_mul_transpose, transpose_mul_shiftMat]
  abel

theorem skewShift_transpose_mul_self :
    (skewShift n)ᵀ * skewShift n = 1 - symShift n ^ 2 := by
  rw [skewShift_transpose, neg_mul, skewShift, symShift, sq]
  simp only [smul_mul_smul_comm, mul_sub, sub_mul, mul_add, add_mul,
    shiftMat_mul_transpose, transpose_mul_shiftMat]
  ext i j
  simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.one_apply, smul_eq_mul]
  ring

private theorem aeval_symShift_transpose (p : Polynomial ℝ) :
    (Polynomial.aeval (symShift n) p)ᵀ = Polynomial.aeval (symShift n) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Matrix.transpose_add, hp, hq]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.transpose_mul,
      Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_pow, symShift_transpose]
    rw [Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm, mul_one]

private theorem commute_skewShift_aeval_symShift (p : Polynomial ℝ) :
    Commute (skewShift n) (Polynomial.aeval (symShift n) p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add_right hq
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, one_mul]
    exact (commute_skewShift_symShift.pow_right k).smul_right a

private theorem aeval_C_mul_eq_smul (c : ℝ) (p : Polynomial ℝ) :
    Polynomial.aeval (symShift n) (C c * p) = c • Polynomial.aeval (symShift n) p := by
  rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, one_mul]

private theorem aeval_C_eq_smul_one (c : ℝ) :
    Polynomial.aeval (symShift n) (C c) = c • (1 : Matrix (ZMod n) (ZMod n) ℝ) := by
  rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]

private theorem pow_add_transpose_pow_one :
    shiftMat n + (shiftMat n)ᵀ = Polynomial.aeval (symShift n) (C 2 * X : Polynomial ℝ) := by
  rw [aeval_C_mul_eq_smul, Polynomial.aeval_X, symShift, smul_smul]
  norm_num

private theorem pow_add_transpose_pow_two :
    shiftMat n ^ 2 + (shiftMat n)ᵀ ^ 2 =
      Polynomial.aeval (symShift n) (C 4 * X ^ 2 - C 2 : Polynomial ℝ) := by
  have h1 : (2 : ℝ) • symShift n = shiftMat n + (shiftMat n)ᵀ := by
    rw [symShift, smul_smul]; norm_num
  have h2 : ((2 : ℝ) • symShift n) ^ 2 =
      shiftMat n ^ 2 + (2 : ℝ) • (1 : Matrix (ZMod n) (ZMod n) ℝ) + (shiftMat n)ᵀ ^ 2 := by
    rw [h1, sq, mul_add, add_mul, add_mul, shiftMat_mul_transpose, transpose_mul_shiftMat]
    ext i j; simp [sq, smul_eq_mul]; ring
  have h4 : (4 : ℝ) • symShift n ^ 2 = ((2 : ℝ) • symShift n) ^ 2 := by
    rw [sq, sq, smul_mul_smul_comm]; norm_num
  rw [map_sub, aeval_C_mul_eq_smul, map_pow, Polynomial.aeval_X, aeval_C_eq_smul_one, h4, h2]
  abel

private theorem pow_add_transpose_pow_three :
    shiftMat n ^ 3 + (shiftMat n)ᵀ ^ 3 =
      Polynomial.aeval (symShift n) (C 8 * X ^ 3 - C 6 * X : Polynomial ℝ) := by
  have hprod : (shiftMat n ^ 2 + (shiftMat n)ᵀ ^ 2) * (shiftMat n + (shiftMat n)ᵀ) =
      (shiftMat n ^ 3 + (shiftMat n)ᵀ ^ 3) + (shiftMat n + (shiftMat n)ᵀ) := by
    have hs1 : shiftMat n ^ 2 * (shiftMat n)ᵀ = shiftMat n := by
      rw [sq, Matrix.mul_assoc, shiftMat_mul_transpose, Matrix.mul_one]
    have hs2 : (shiftMat n)ᵀ ^ 2 * shiftMat n = (shiftMat n)ᵀ := by
      rw [sq, Matrix.mul_assoc, transpose_mul_shiftMat, Matrix.mul_one]
    simp only [mul_add, add_mul, hs1, hs2, ← pow_succ]
    abel
  have hpoly : Polynomial.aeval (symShift n) (C 4 * X ^ 2 - C 2 : Polynomial ℝ) *
      Polynomial.aeval (symShift n) (C 2 * X : Polynomial ℝ) -
      Polynomial.aeval (symShift n) (C 2 * X : Polynomial ℝ) =
      Polynomial.aeval (symShift n) (C 8 * X ^ 3 - C 6 * X : Polynomial ℝ) := by
    rw [← map_mul, ← map_sub]
    congr 1
    apply Polynomial.funext; intro x; simp; ring
  rw [← hpoly, ← pow_add_transpose_pow_two, ← pow_add_transpose_pow_one, hprod,
    add_sub_cancel_right]

private theorem pow_add_transpose_pow_four :
    shiftMat n ^ 4 + (shiftMat n)ᵀ ^ 4 =
      Polynomial.aeval (symShift n) (C 16 * X ^ 4 - C 16 * X ^ 2 + C 2 : Polynomial ℝ) := by
  have hprod : (shiftMat n ^ 2 + (shiftMat n)ᵀ ^ 2) * (shiftMat n ^ 2 + (shiftMat n)ᵀ ^ 2) =
      (shiftMat n ^ 4 + (shiftMat n)ᵀ ^ 4) + (2 : ℝ) • (1 : Matrix (ZMod n) (ZMod n) ℝ) := by
    have h1 : shiftMat n ^ 2 * (shiftMat n)ᵀ ^ 2 = 1 := by
      rw [sq, sq, Matrix.mul_assoc, ← Matrix.mul_assoc (shiftMat n) (shiftMat n)ᵀ,
        shiftMat_mul_transpose, Matrix.one_mul, shiftMat_mul_transpose]
    have h2 : (shiftMat n)ᵀ ^ 2 * shiftMat n ^ 2 = 1 := by
      rw [sq, sq, Matrix.mul_assoc, ← Matrix.mul_assoc (shiftMat n)ᵀ (shiftMat n),
        transpose_mul_shiftMat, Matrix.one_mul, transpose_mul_shiftMat]
    have hp4 : shiftMat n ^ 2 * shiftMat n ^ 2 = shiftMat n ^ 4 := by rw [← pow_add]
    have htp4 : (shiftMat n)ᵀ ^ 2 * (shiftMat n)ᵀ ^ 2 = (shiftMat n)ᵀ ^ 4 := by rw [← pow_add]
    simp only [mul_add, add_mul, h1, h2, hp4, htp4]
    ext i j; simp; ring
  have hpoly : Polynomial.aeval (symShift n) (C 4 * X ^ 2 - C 2 : Polynomial ℝ) *
      Polynomial.aeval (symShift n) (C 4 * X ^ 2 - C 2 : Polynomial ℝ) -
      (2 : ℝ) • (1 : Matrix (ZMod n) (ZMod n) ℝ) =
      Polynomial.aeval (symShift n) (C 16 * X ^ 4 - C 16 * X ^ 2 + C 2 : Polynomial ℝ) := by
    rw [← aeval_C_eq_smul_one 2, ← map_mul, ← map_sub]
    congr 1
    apply Polynomial.funext; intro x; simp; ring
  rw [← hpoly, ← pow_add_transpose_pow_two, hprod, add_sub_cancel_right]

private theorem shiftMat_mul_transpose_pow_four :
    shiftMat n * (shiftMat n)ᵀ ^ 4 = (shiftMat n)ᵀ ^ 3 := by
  rw [show (4 : ℕ) = 1 + 3 from rfl, pow_add, pow_one, ← Matrix.mul_assoc,
    shiftMat_mul_transpose, Matrix.one_mul]

private theorem shiftMat_pow_four_mul_transpose :
    shiftMat n ^ 4 * (shiftMat n)ᵀ = shiftMat n ^ 3 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, pow_add, pow_one, Matrix.mul_assoc,
    shiftMat_mul_transpose, Matrix.mul_one]

private theorem shiftMat_pow_four_mul_transpose_pow_four :
    shiftMat n ^ 4 * (shiftMat n)ᵀ ^ 4 = 1 := by
  have hsq : shiftMat n ^ 2 * (shiftMat n)ᵀ ^ 2 = 1 := by
    rw [sq, sq, Matrix.mul_assoc, ← Matrix.mul_assoc (shiftMat n) (shiftMat n)ᵀ,
      shiftMat_mul_transpose, Matrix.one_mul, shiftMat_mul_transpose]
  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_add, Matrix.mul_assoc,
    ← Matrix.mul_assoc (shiftMat n ^ 2) ((shiftMat n)ᵀ ^ 2), hsq, Matrix.one_mul, hsq]

private theorem commute_shiftPoly_transpose (a : ℝ) :
    Commute (a • (1 : Matrix (ZMod n) (ZMod n) ℝ) + shiftMat n + shiftMat n ^ 4)
      (a • (1 : Matrix (ZMod n) (ZMod n) ℝ) + (shiftMat n)ᵀ + (shiftMat n)ᵀ ^ 4) := by
  have hc := commute_shiftMat_transpose (n := n)
  have h1 : Commute (a • (1 : Matrix (ZMod n) (ZMod n) ℝ))
      (a • (1 : Matrix (ZMod n) (ZMod n) ℝ) + (shiftMat n)ᵀ + (shiftMat n)ᵀ ^ 4) :=
    (Commute.one_left _).smul_left a
  have h2 : Commute (shiftMat n)
      (a • (1 : Matrix (ZMod n) (ZMod n) ℝ) + (shiftMat n)ᵀ + (shiftMat n)ᵀ ^ 4) :=
    (((Commute.one_right _).smul_right a).add_right hc).add_right (hc.pow_right 4)
  have h3 : Commute (shiftMat n ^ 4)
      (a • (1 : Matrix (ZMod n) (ZMod n) ℝ) + (shiftMat n)ᵀ + (shiftMat n)ᵀ ^ 4) :=
    (((Commute.one_right _).smul_right a).add_right (hc.pow_left 4)).add_right
      ((hc.pow_left 4).pow_right 4)
  exact (h1.add_left h2).add_left h3

private theorem signedCirc014_eq_shiftPoly :
    signedCirc014 n =
      (-1 : ℝ) • (1 : Matrix (ZMod n) (ZMod n) ℝ) + shiftMat n + shiftMat n ^ 4 := by
  simp [signedCirc014]

private theorem signedCirc014_transpose_eq_shiftPoly :
    (signedCirc014 n)ᵀ =
      (-1 : ℝ) • (1 : Matrix (ZMod n) (ZMod n) ℝ) + (shiftMat n)ᵀ + (shiftMat n)ᵀ ^ 4 := by
  simp [signedCirc014]

private theorem unsignedCirc014_eq_shiftPoly :
    unsignedCirc014 n =
      (1 : ℝ) • (1 : Matrix (ZMod n) (ZMod n) ℝ) + shiftMat n + shiftMat n ^ 4 := by
  simp [unsignedCirc014]

private theorem unsignedCirc014_transpose_eq_shiftPoly :
    (unsignedCirc014 n)ᵀ =
      (1 : ℝ) • (1 : Matrix (ZMod n) (ZMod n) ℝ) + (shiftMat n)ᵀ + (shiftMat n)ᵀ ^ 4 := by
  simp [unsignedCirc014]

/-- `W^(n)` and `(W^(n))ᵀ` commute (`Wᵀ W = W Wᵀ`), since `S_n` and `S_nᵀ` commute. -/
theorem signedCirc014_transpose_mul_eq_mul_transpose :
    (signedCirc014 n)ᵀ * signedCirc014 n = signedCirc014 n * (signedCirc014 n)ᵀ := by
  rw [signedCirc014_transpose_eq_shiftPoly, signedCirc014_eq_shiftPoly]
  exact (commute_shiftPoly_transpose (-1)).symm.eq

private theorem shiftPoly_mul_transpose_eq_aeval (a : ℝ) :
    (a • (1 : Matrix (ZMod n) (ZMod n) ℝ) + shiftMat n + shiftMat n ^ 4) *
      (a • (1 : Matrix (ZMod n) (ZMod n) ℝ) + (shiftMat n)ᵀ + (shiftMat n)ᵀ ^ 4) =
      Polynomial.aeval (symShift n)
        (C (a ^ 2 + 2) + C a * (C 2 * X) + (C 8 * X ^ 3 - C 6 * X) +
          C a * (C 16 * X ^ 4 - C 16 * X ^ 2 + C 2) : Polynomial ℝ) := by
  have hexp :
      (a • (1 : Matrix (ZMod n) (ZMod n) ℝ) + shiftMat n + shiftMat n ^ 4) *
        (a • (1 : Matrix (ZMod n) (ZMod n) ℝ) + (shiftMat n)ᵀ + (shiftMat n)ᵀ ^ 4) =
      (a ^ 2 + 2) • (1 : Matrix (ZMod n) (ZMod n) ℝ) + a • (shiftMat n + (shiftMat n)ᵀ) +
      (shiftMat n ^ 3 + (shiftMat n)ᵀ ^ 3) + a • (shiftMat n ^ 4 + (shiftMat n)ᵀ ^ 4) := by
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      shiftMat_mul_transpose, shiftMat_mul_transpose_pow_four,
      shiftMat_pow_four_mul_transpose, shiftMat_pow_four_mul_transpose_pow_four]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    ring
  rw [hexp, ← aeval_C_eq_smul_one (a ^ 2 + 2), pow_add_transpose_pow_one,
    pow_add_transpose_pow_three, pow_add_transpose_pow_four, ← aeval_C_mul_eq_smul a,
    ← aeval_C_mul_eq_smul a, ← map_add, ← map_add, ← map_add]

/-- Exact polynomial representation of `W^(n) (W^(n))ᵀ` in `T_n = (S_n + S_nᵀ) / 2`. -/
theorem signedCirc014_mul_transpose_eq_aeval :
    signedCirc014 n * (signedCirc014 n)ᵀ =
      Polynomial.aeval (symShift n)
        (1 - 8 * X + 16 * X ^ 2 + 8 * X ^ 3 - 16 * X ^ 4 : Polynomial ℝ) := by
  rw [signedCirc014_transpose_eq_shiftPoly, signedCirc014_eq_shiftPoly,
    shiftPoly_mul_transpose_eq_aeval (-1)]
  congr 1
  apply Polynomial.funext; intro x; simp; ring

/-- Exact polynomial representation of `A^(n) (A^(n))ᵀ` in `T_n = (S_n + S_nᵀ) / 2`. -/
theorem unsignedCirc014_mul_transpose_eq_aeval :
    unsignedCirc014 n * (unsignedCirc014 n)ᵀ =
      Polynomial.aeval (symShift n)
        (5 - 4 * X - 16 * X ^ 2 + 8 * X ^ 3 + 16 * X ^ 4 : Polynomial ℝ) := by
  rw [unsignedCirc014_transpose_eq_shiftPoly, unsignedCirc014_eq_shiftPoly,
    shiftPoly_mul_transpose_eq_aeval 1]
  congr 1
  apply Polynomial.funext; intro x; simp; ring

end ShiftAlgebra

/-! ### Section 2: Universal Real-Matrix SOS Bounds (`∀ n ≥ 1`) -/

section UniversalSOS

variable {n : ℕ} [NeZero n]

private theorem dotProduct_mul_transpose_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (v : ι → ℝ) :
    v ⬝ᵥ ((M * Mᵀ) *ᵥ v) = ∑ j : κ, (Mᵀ *ᵥ v) j ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp [dotProduct, sq]

private theorem dotProduct_transpose_mul_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (v : κ → ℝ) :
    v ⬝ᵥ ((Mᵀ * M) *ᵥ v) = ∑ i : ι, (M *ᵥ v) i ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp [dotProduct, sq]

private theorem dotProduct_transpose_mul_self_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (v : κ → ℝ) :
    0 ≤ v ⬝ᵥ ((Mᵀ * M) *ᵥ v) := by
  rw [dotProduct_transpose_mul_mulVec]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem dotProduct_aeval_sq_nonneg (p : Polynomial ℝ) (v : ZMod n → ℝ) :
    0 ≤ v ⬝ᵥ ((Polynomial.aeval (symShift n) (p ^ 2)) *ᵥ v) := by
  have hsq : Polynomial.aeval (symShift n) (p ^ 2) =
      (Polynomial.aeval (symShift n) p)ᵀ * Polynomial.aeval (symShift n) p := by
    rw [map_pow, sq, aeval_symShift_transpose]
  rw [hsq]
  exact dotProduct_transpose_mul_self_nonneg _ v

private theorem dotProduct_one_sub_sq_mul_sq_nonneg (p : Polynomial ℝ) (v : ZMod n → ℝ) :
    0 ≤ v ⬝ᵥ ((Polynomial.aeval (symShift n) ((1 - X ^ 2 : Polynomial ℝ) * p ^ 2)) *ᵥ v) := by
  let M : Matrix (ZMod n) (ZMod n) ℝ := skewShift n * Polynomial.aeval (symShift n) p
  have hM : Mᵀ * M = Polynomial.aeval (symShift n) ((1 - X ^ 2 : Polynomial ℝ) * p ^ 2) := by
    have hD2 : (skewShift n)ᵀ * skewShift n =
        Polynomial.aeval (symShift n) (1 - X ^ 2 : Polynomial ℝ) := by
      rw [skewShift_transpose_mul_self]
      simp [map_sub, map_one, map_pow]
    have hcomm : Commute ((skewShift n)ᵀ * skewShift n) (Polynomial.aeval (symShift n) p) := by
      rw [skewShift_transpose, neg_mul]
      exact ((commute_skewShift_aeval_symShift p).mul_left
        (commute_skewShift_aeval_symShift p)).neg_left
    calc Mᵀ * M
        = (Polynomial.aeval (symShift n) p)ᵀ * ((skewShift n)ᵀ * skewShift n) *
            Polynomial.aeval (symShift n) p := by
          simp only [M, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = ((skewShift n)ᵀ * skewShift n) *
            (Polynomial.aeval (symShift n) p * Polynomial.aeval (symShift n) p) := by
          rw [aeval_symShift_transpose, ← hcomm.eq, Matrix.mul_assoc]
      _ = Polynomial.aeval (symShift n) ((1 - X ^ 2 : Polynomial ℝ) * p ^ 2) := by
          rw [hD2, ← sq, ← map_pow, ← map_mul]
  rw [← hM]
  exact dotProduct_transpose_mul_self_nonneg M v

private theorem sqNorm_transpose_le_of_smul_sub_nonneg {M : Matrix (ZMod n) (ZMod n) ℝ} {c : ℝ}
    {v : ZMod n → ℝ}
    (hnn : 0 ≤ v ⬝ᵥ ((c • (1 : Matrix (ZMod n) (ZMod n) ℝ) - M * Mᵀ) *ᵥ v)) :
    ∑ i : ZMod n, (Mᵀ *ᵥ v) i ^ 2 ≤ c * ∑ i : ZMod n, v i ^ 2 := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, dotProduct_mul_transpose_mulVec] at hnn
  have h2 : v ⬝ᵥ v = ∑ i : ZMod n, v i ^ 2 := by simp [dotProduct, sq]
  rw [h2] at hnn
  linarith

private theorem le_sqNorm_transpose_of_sub_smul_nonneg {M : Matrix (ZMod n) (ZMod n) ℝ} {c : ℝ}
    {v : ZMod n → ℝ}
    (hnn : 0 ≤ v ⬝ᵥ ((M * Mᵀ - c • (1 : Matrix (ZMod n) (ZMod n) ℝ)) *ᵥ v)) :
    c * ∑ i : ZMod n, v i ^ 2 ≤ ∑ i : ZMod n, (Mᵀ *ᵥ v) i ^ 2 := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, dotProduct_mul_transpose_mulVec] at hnn
  have h2 : v ⬝ᵥ v = ∑ i : ZMod n, v i ^ 2 := by simp [dotProduct, sq]
  rw [h2] at hnn
  linarith

private theorem dotProduct_aeval_twoSq_nonneg (p q : Polynomial ℝ) {d : ℝ} (hd : 0 ≤ d)
    (v : ZMod n → ℝ) :
    0 ≤ v ⬝ᵥ ((Polynomial.aeval (symShift n) (p ^ 2) +
      d • Polynomial.aeval (symShift n) (q ^ 2)) *ᵥ v) := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  exact add_nonneg (dotProduct_aeval_sq_nonneg p v) (mul_nonneg hd (dotProduct_aeval_sq_nonneg q v))

/-- **Universal Strict Signed-Ramanujan SOS Theorem (`∀ n ≥ 1`):**
`‖(W^(n))ᵀ v‖₂² ≤ (2179 / 275) ‖v‖₂² < 8 ‖v‖₂²` for every `v : ZMod n → ℝ`. -/
theorem signedCirc014_opNorm_sq_le (v : ZMod n → ℝ) :
    ∑ i : ZMod n, ((signedCirc014 n)ᵀ *ᵥ v) i ^ 2 ≤
      (2179 / 275 : ℝ) * ∑ i : ZMod n, v i ^ 2 := by
  have hid : (2179 / 275 : ℝ) • (1 : Matrix (ZMod n) (ZMod n) ℝ) -
      signedCirc014 n * (signedCirc014 n)ᵀ =
      Polynomial.aeval (symShift n) ((4 * X ^ 2 - X - C (12 / 5) : Polynomial ℝ) ^ 2) +
      (11 / 5 : ℝ) • Polynomial.aeval (symShift n) ((X + C (8 / 11) : Polynomial ℝ) ^ 2) := by
    rw [signedCirc014_mul_transpose_eq_aeval, ← aeval_C_eq_smul_one (2179 / 275),
      ← aeval_C_mul_eq_smul (11 / 5), ← map_sub, ← map_add]
    congr 1
    apply Polynomial.funext; intro x
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat]
    ring
  refine sqNorm_transpose_le_of_smul_sub_nonneg ?_
  rw [hid]
  exact dotProduct_aeval_twoSq_nonneg _ _ (by positivity) v

/-- Forward-direction signed-Ramanujan bound `‖W^(n) v‖₂² ≤ (2179 / 275) ‖v‖₂²` (`∀ n ≥ 1`). -/
theorem signedCirc014_mulVec_sqNorm_le (v : ZMod n → ℝ) :
    ∑ i : ZMod n, (signedCirc014 n *ᵥ v) i ^ 2 ≤
      (2179 / 275 : ℝ) * ∑ i : ZMod n, v i ^ 2 := by
  have heq : ∑ i : ZMod n, (signedCirc014 n *ᵥ v) i ^ 2 =
      ∑ i : ZMod n, ((signedCirc014 n)ᵀ *ᵥ v) i ^ 2 := by
    rw [← dotProduct_transpose_mul_mulVec, ← dotProduct_mul_transpose_mulVec,
      signedCirc014_transpose_mul_eq_mul_transpose]
  rw [heq]
  exact signedCirc014_opNorm_sq_le v

/-- **Universal Strict Signed-Ramanujan Operator-Norm Bound (`∀ n ≥ 1`):**
`‖W^(n)‖_{ℓ²} ≤ √(2179 / 275) < 2 √2`. -/
theorem l2_opNorm_signedCirc014_le :
    ‖signedCirc014 n‖ ≤ Real.sqrt (2179 / 275) := by
  refine Matrix.l2_opNorm_le_of_bilinear (signedCirc014 n) (Real.sqrt_nonneg _) fun p q => ?_
  have h1 : |∑ i : ZMod n, ∑ j : ZMod n, p i * signedCirc014 n i j * q j| =
      |∑ j : ZMod n, ∑ i : ZMod n, q j * (signedCirc014 n)ᵀ j i * p i| := by
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.transpose_apply]; ring
  rw [h1]
  have hcs := Matrix.abs_sum_mul_le_sqrt_mul_sqrt (signedCirc014 n)ᵀ q p
  have hbd := Real.sqrt_le_sqrt (signedCirc014_opNorm_sq_le p)
  rw [Real.sqrt_mul (by positivity)] at hbd
  calc |∑ j : ZMod n, ∑ i : ZMod n, q j * (signedCirc014 n)ᵀ j i * p i|
      ≤ Real.sqrt (∑ j : ZMod n, q j ^ 2) *
          Real.sqrt (∑ j : ZMod n, ((signedCirc014 n)ᵀ *ᵥ p) j ^ 2) := hcs
    _ ≤ Real.sqrt (∑ j : ZMod n, q j ^ 2) *
          (Real.sqrt (2179 / 275) * Real.sqrt (∑ i : ZMod n, p i ^ 2)) :=
        mul_le_mul_of_nonneg_left hbd (Real.sqrt_nonneg _)
    _ = Real.sqrt (2179 / 275) * Real.sqrt (∑ i : ZMod n, p i ^ 2) *
          Real.sqrt (∑ j : ZMod n, q j ^ 2) := by ring

/-- Strict gap `√(2179 / 275) < 2 √2`. -/
theorem sqrt_2179_div_275_lt_two_mul_sqrt_two :
    Real.sqrt (2179 / 275) < 2 * Real.sqrt 2 := by
  have hsq : Real.sqrt (2179 / 275) ^ 2 < (2 * Real.sqrt 2) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

/-- **Universal Signed Spectral Discrepancy Witness (`∀ n ≥ 1`):**
for all subsets `U, V ⊆ ZMod n`,
`|∑ i ∈ U, ∑ j ∈ V, W^(n)_{i,j}| ≤ √(2179 / 275) √|U| √|V|`. -/
theorem abs_sum_sum_signedCirc014_le (U V : Finset (ZMod n)) :
    |∑ i ∈ U, ∑ j ∈ V, signedCirc014 n i j| ≤
      Real.sqrt (2179 / 275) * Real.sqrt (U.card : ℝ) * Real.sqrt (V.card : ℝ) := by
  calc |∑ i ∈ U, ∑ j ∈ V, signedCirc014 n i j|
      ≤ ‖signedCirc014 n‖ * Real.sqrt (U.card : ℝ) * Real.sqrt (V.card : ℝ) :=
        Matrix.abs_sum_sum_le_l2_opNorm (signedCirc014 n) U V
    _ ≤ Real.sqrt (2179 / 275) * Real.sqrt (U.card : ℝ) * Real.sqrt (V.card : ℝ) := by
        gcongr
        exact l2_opNorm_signedCirc014_le

/-- **Universal Signed Singular-Value Floor (`∀ n ≥ 1`):**
`(67 / 1156) ‖v‖₂² ≤ ‖(W^(n))ᵀ v‖₂²`, proving `W^(n)` has full rank `n` over `ℝ`. -/
theorem signedCirc014_lower_sv_sq (v : ZMod n → ℝ) :
    (67 / 1156 : ℝ) * ∑ i : ZMod n, v i ^ 2 ≤
      ∑ i : ZMod n, ((signedCirc014 n)ᵀ *ᵥ v) i ^ 2 := by
  have hid : signedCirc014 n * (signedCirc014 n)ᵀ -
      (67 / 1156 : ℝ) • (1 : Matrix (ZMod n) (ZMod n) ℝ) =
      (1 / 17 : ℝ) • Polynomial.aeval (symShift n)
          ((1 - X ^ 2 : Polynomial ℝ) * (17 * X - 4 : Polynomial ℝ) ^ 2) +
      Polynomial.aeval (symShift n) ((X ^ 2 - C (1 / 34 : ℝ) : Polynomial ℝ) ^ 2) := by
    rw [signedCirc014_mul_transpose_eq_aeval, ← aeval_C_eq_smul_one (67 / 1156),
      ← aeval_C_mul_eq_smul (1 / 17), ← map_sub, ← map_add]
    congr 1
    apply Polynomial.funext; intro x
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat]
    ring
  refine le_sqNorm_transpose_of_sub_smul_nonneg ?_
  rw [hid, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  exact add_nonneg (mul_nonneg (by positivity) (dotProduct_one_sub_sq_mul_sq_nonneg _ v))
    (dotProduct_aeval_sq_nonneg _ v)

private theorem mulVec_injective_of_lower_sv {M : Matrix (ZMod n) (ZMod n) ℝ} {c : ℝ}
    (hc : 0 < c) (hbd : ∀ w : ZMod n → ℝ, c * ∑ i, w i ^ 2 ≤ ∑ i, (M *ᵥ w) i ^ 2) :
    Function.Injective M.mulVec := by
  intro u v huv
  have hsub : M *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  have hle := hbd (u - v)
  rw [hsub] at hle
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero] at hle
  have hsum0 : ∑ i : ZMod n, (u - v) i ^ 2 = 0 :=
    le_antisymm (by nlinarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  funext i
  exact sub_eq_zero.1 (sq_eq_zero_iff.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hsum0 i (mem_univ i)))

private theorem mulVec_injective_of_comm_transpose {M : Matrix (ZMod n) (ZMod n) ℝ}
    (hcomm : Mᵀ * M = M * Mᵀ) (hinj : Function.Injective Mᵀ.mulVec) :
    Function.Injective M.mulVec := by
  intro u v huv
  have hsub : M *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  have hsq : ∑ i : ZMod n, (Mᵀ *ᵥ (u - v)) i ^ 2 = 0 := by
    rw [← dotProduct_mul_transpose_mulVec, ← hcomm, dotProduct_transpose_mul_mulVec, hsub]
    simp
  have hT0 : Mᵀ *ᵥ (u - v) = 0 := funext fun i =>
    sq_eq_zero_iff.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hsq i (mem_univ i))
  exact sub_eq_zero.1 (hinj (by simpa using hT0))

/-- `W^(n)` has injective `mulVec` (hence full rank `n` and nonzero determinant) for all `n ≥ 1`. -/
theorem signedCirc014_transpose_mulVec_injective :
    Function.Injective (signedCirc014 n)ᵀ.mulVec :=
  mulVec_injective_of_lower_sv (by norm_num) signedCirc014_lower_sv_sq

/-- Forward-direction injectivity of `W^(n).mulVec` for all `n ≥ 1`. -/
theorem signedCirc014_mulVec_injective :
    Function.Injective (signedCirc014 n).mulVec :=
  mulVec_injective_of_comm_transpose signedCirc014_transpose_mul_eq_mul_transpose
    signedCirc014_transpose_mulVec_injective

/-- **Universal Unsigned Singular-Value Floor (`∀ n ≥ 1`):**
`(37 / 256) ‖v‖₂² ≤ ‖(A^(n))ᵀ v‖₂²`, proving `A^(n)` has full rank `n` over `ℝ`. -/
theorem unsignedCirc014_lower_sv_sq (v : ZMod n → ℝ) :
    (37 / 256 : ℝ) * ∑ i : ZMod n, v i ^ 2 ≤
      ∑ i : ZMod n, ((unsignedCirc014 n)ᵀ *ᵥ v) i ^ 2 := by
  have hid : unsignedCirc014 n * (unsignedCirc014 n)ᵀ -
      (37 / 256 : ℝ) • (1 : Matrix (ZMod n) (ZMod n) ℝ) =
      Polynomial.aeval (symShift n) ((4 * X ^ 2 + X - C (35 / 16 : ℝ) : Polynomial ℝ) ^ 2) +
      (1 / 2 : ℝ) • Polynomial.aeval (symShift n) ((X + C (3 / 8 : ℝ) : Polynomial ℝ) ^ 2) := by
    rw [unsignedCirc014_mul_transpose_eq_aeval, ← aeval_C_eq_smul_one (37 / 256),
      ← aeval_C_mul_eq_smul (1 / 2), ← map_sub, ← map_add]
    congr 1
    apply Polynomial.funext; intro x
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
    ring
  refine le_sqNorm_transpose_of_sub_smul_nonneg ?_
  rw [hid]
  exact dotProduct_aeval_twoSq_nonneg _ _ (by positivity) v

/-- `A^(n)` has injective `mulVec` (hence full rank `n`) for all `n ≥ 1`. -/
theorem unsignedCirc014_transpose_mulVec_injective :
    Function.Injective (unsignedCirc014 n)ᵀ.mulVec :=
  mulVec_injective_of_lower_sv (by norm_num) unsignedCirc014_lower_sv_sq

/-- `A^(n)` commutes with `(A^(n))ᵀ` and hence has injective `mulVec` for all `n ≥ 1`. -/
theorem unsignedCirc014_mulVec_injective :
    Function.Injective (unsignedCirc014 n).mulVec := by
  have hcomm : (unsignedCirc014 n)ᵀ * unsignedCirc014 n =
      unsignedCirc014 n * (unsignedCirc014 n)ᵀ := by
    rw [unsignedCirc014_transpose_eq_shiftPoly, unsignedCirc014_eq_shiftPoly]
    exact (commute_shiftPoly_transpose 1).symm.eq
  exact mulVec_injective_of_comm_transpose hcomm unsignedCirc014_transpose_mulVec_injective

end UniversalSOS

/-! ### Section 3: Support, Regularity, Bipartite Graphs, and Exact Girth-6 Boundary -/

/-- The three shift offsets `{0, 1, 4}` for `Circ(n; {0, 1, 4})`. -/
@[expose] def circ014Offset : Fin 3 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 4

/-- A bipartite adjacency predicate `Adj : L → R' → Prop` is **`C_4`-free** (girth `≥ 6` as a
bipartite graph) if no two distinct left vertices share two distinct right neighbors. -/
@[expose] def IsBipartiteC4Free {L R' : Type*} (Adj : L → R' → Prop) : Prop :=
  ∀ u₁ u₂ : L, u₁ ≠ u₂ → ∀ v₁ v₂ : R', v₁ ≠ v₂ →
    ¬ (Adj u₁ v₁ ∧ Adj u₁ v₂ ∧ Adj u₂ v₁ ∧ Adj u₂ v₂)

/-- Bipartite incidence relation of `Circ(n; {0, 1, 4})` on `ZMod n × ZMod n`. -/
@[expose] def circ014Rel (n : ℕ) (u v : ZMod n) : Prop :=
  v = u ∨ v = u + 1 ∨ v = u + 4

instance instDecidableRelCirc014Rel (n : ℕ) : DecidableRel (circ014Rel n) := fun u v =>
  inferInstanceAs (Decidable (v = u ∨ v = u + 1 ∨ v = u + 4))

/-- Explicit `3`-regular `BipartiteRotationMap` for `Circ(n; {0, 1, 4})`. -/
@[expose] def circ014BipartiteRotation (n : ℕ) :
    BipartiteRotationMap (ZMod n) (ZMod n) (Fin 3) where
  toRight :=
    { toFun := fun p => (p.1 + (circ014Offset p.2 : ZMod n), p.2)
      invFun := fun q => (q.1 - (circ014Offset q.2 : ZMod n), q.2)
      left_inv := fun p => by simp
      right_inv := fun q => by simp }

/-- Explicit bipartite `SimpleGraph` for `Circ(n; {0, 1, 4})` on `ZMod n ⊕ ZMod n`. -/
@[expose] def circ014SimpleGraph (n : ℕ) : SimpleGraph (ZMod n ⊕ ZMod n) where
  Adj x y := match x, y with
    | .inl u, .inr v => circ014Rel n u v
    | .inr v, .inl u => circ014Rel n u v
    | _, _ => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h => by cases x <;> exact h⟩

instance instDecidableRelCirc014SimpleGraph (n : ℕ) :
    DecidableRel (circ014SimpleGraph n).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [circ014SimpleGraph] <;> infer_instance

section GraphStructure

private theorem zmod_natCast_ne_zero_of_pos_lt {n a : ℕ} (ha : 0 < a) (hlt : a < n) :
    (a : ZMod n) ≠ 0 := by
  intro h
  have hdvd : n ∣ a := (ZMod.natCast_eq_zero_iff a n).1 h
  have := Nat.le_of_dvd ha hdvd
  omega

theorem circ014Offset_injective {n : ℕ} (hn : 5 ≤ n) :
    Function.Injective (fun k : Fin 3 => (circ014Offset k : ZMod n)) := by
  have hlt_ne : ∀ {a b : ℕ}, a < b → b < 5 → (a : ZMod n) ≠ (b : ZMod n) := by
    intro a b hab hb heq
    have hsub : ((b - a : ℕ) : ZMod n) = 0 := by
      rw [Nat.cast_sub hab.le, sub_eq_zero]
      exact heq.symm
    exact zmod_natCast_ne_zero_of_pos_lt (by omega) (by omega) hsub
  intro a b hab
  fin_cases a <;> fin_cases b <;> try rfl
  all_goals dsimp [circ014Offset] at hab; exfalso
  · exact hlt_ne (a := 0) (b := 1) (by omega) (by omega) hab
  · exact hlt_ne (a := 0) (b := 4) (by omega) (by omega) hab
  · exact hlt_ne (a := 0) (b := 1) (by omega) (by omega) hab.symm
  · exact hlt_ne (a := 1) (b := 4) (by omega) (by omega) hab
  · exact hlt_ne (a := 0) (b := 4) (by omega) (by omega) hab.symm
  · exact hlt_ne (a := 1) (b := 4) (by omega) (by omega) hab.symm

private theorem circ014_offsets_ne {n : ℕ} (hn : 5 ≤ n) :
    (0 : ZMod n) ≠ 1 ∧ (0 : ZMod n) ≠ 4 ∧ (1 : ZMod n) ≠ 4 := by
  have hinj := circ014Offset_injective hn
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (hinj (by simpa [circ014Offset] using h :
      (circ014Offset 0 : ZMod n) = circ014Offset 1)) (by decide)
  · exact absurd (hinj (by simpa [circ014Offset] using h :
      (circ014Offset 0 : ZMod n) = circ014Offset 2)) (by decide)
  · exact absurd (hinj (by simpa [circ014Offset] using h :
      (circ014Offset 1 : ZMod n) = circ014Offset 2)) (by decide)

private theorem circ014_shiftPoly_apply {n : ℕ} [NeZero n] (hn : 5 ≤ n) (c : ℝ) (u v : ZMod n) :
    (c • (1 : Matrix (ZMod n) (ZMod n) ℝ) + shiftMat n + shiftMat n ^ 4) u v =
      if v = u then c else if v = u + 1 then 1 else if v = u + 4 then 1 else 0 := by
  obtain ⟨h01, h04, h14⟩ := circ014_offsets_ne hn
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, shiftMat_apply,
    shiftMat_pow_apply, smul_eq_mul]
  norm_num
  by_cases h0 : v = u
  · rw [h0]
    have ha : u ≠ u + 1 := fun h => h01 (by linear_combination h)
    have hb : u ≠ u + 4 := fun h => h04 (by linear_combination h)
    simp [ha, hb]
  · by_cases h1 : v = u + 1
    · rw [h1]
      have ha : u ≠ u + 1 := fun h => h01 (by linear_combination h)
      have hb : u + 1 ≠ u + 4 := fun h => h14 (by linear_combination h)
      simp [ha, ha.symm, hb]
    · by_cases h4 : v = u + 4
      · rw [h4]
        have ha : u ≠ u + 4 := fun h => h04 (by linear_combination h)
        have hb : u + 4 ≠ u + 1 := fun h => h14 (by linear_combination -h)
        simp [ha, ha.symm, hb]
      · have h0' : u ≠ v := fun h => h0 h.symm
        simp [h0, h0', h1, h4]

theorem unsignedCirc014_apply_of_five_le {n : ℕ} [NeZero n] (hn : 5 ≤ n) (u v : ZMod n) :
    unsignedCirc014 n u v = if circ014Rel n u v then 1 else 0 := by
  rw [unsignedCirc014_eq_shiftPoly, circ014_shiftPoly_apply hn 1]
  simp only [circ014Rel]
  split_ifs <;> simp_all

theorem abs_signedCirc014_eq_unsignedCirc014 {n : ℕ} [NeZero n] (hn : 5 ≤ n) (u v : ZMod n) :
    |signedCirc014 n u v| = unsignedCirc014 n u v := by
  rw [signedCirc014_eq_shiftPoly, unsignedCirc014_eq_shiftPoly,
    circ014_shiftPoly_apply hn (-1), circ014_shiftPoly_apply hn 1]
  split_ifs <;> norm_num

@[simp] theorem unsignedCirc014_mulVec_apply {n : ℕ} [NeZero n] (v : ZMod n → ℝ) (i : ZMod n) :
    (unsignedCirc014 n *ᵥ v) i = v i + v (i + 1) + v (i + 4) := by
  simp [unsignedCirc014, Matrix.add_mulVec, Matrix.one_mulVec, shiftMat_mulVec,
    shiftMat_pow_mulVec]

@[simp] theorem signedCirc014_mulVec_apply {n : ℕ} [NeZero n] (v : ZMod n → ℝ) (i : ZMod n) :
    (signedCirc014 n *ᵥ v) i = -v i + v (i + 1) + v (i + 4) := by
  simp [signedCirc014, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec,
    shiftMat_mulVec, shiftMat_pow_mulVec]

theorem circ014BipartiteRotation_walkLeft {n : ℕ} [NeZero n] (g : ZMod n → ℝ) (u : ZMod n) :
    (circ014BipartiteRotation n).walkLeft g u = (unsignedCirc014 n *ᵥ g) u / 3 := by
  simp only [BipartiteRotationMap.walkLeft_apply, BipartiteRotationMap.neighborRight,
    circ014BipartiteRotation, Equiv.coe_fn_mk, Fintype.expect_eq_sum_div_card,
    Fintype.card_fin, Fin.sum_univ_three, circ014Offset, Nat.cast_zero, add_zero,
    Nat.cast_one, Nat.cast_ofNat, unsignedCirc014_mulVec_apply]

theorem circ014SimpleGraph_isRegularOfDegree {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    (circ014SimpleGraph n).IsRegularOfDegree 3 := by
  have hinj := circ014Offset_injective hn
  intro x
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  cases x with
  | inl u =>
    have hset : (circ014SimpleGraph n).neighborFinset (.inl u) =
        univ.image fun k : Fin 3 => Sum.inr (u + (circ014Offset k : ZMod n)) := by
      ext y; cases y with
      | inl _ =>
        rw [SimpleGraph.mem_neighborFinset]
        simp [circ014SimpleGraph]
      | inr v =>
        simp only [SimpleGraph.mem_neighborFinset, mem_image, mem_univ, true_and, Sum.inr.injEq]
        change circ014Rel n u v ↔ ∃ k : Fin 3, u + (circ014Offset k : ZMod n) = v
        constructor
        · rintro (rfl | rfl | rfl)
          · exact ⟨0, by simp [circ014Offset]⟩
          · exact ⟨1, by simp [circ014Offset]⟩
          · exact ⟨2, by simp [circ014Offset]⟩
        · rintro ⟨k, hk⟩
          fin_cases k <;> simp [circ014Offset] at hk <;> [exact Or.inl hk.symm;
            exact Or.inr (Or.inl hk.symm); exact Or.inr (Or.inr hk.symm)]
    rw [hset, Finset.card_image_of_injective _ fun a b hab =>
      hinj (add_left_cancel (Sum.inr.inj hab)), Finset.card_univ, Fintype.card_fin]
  | inr v =>
    have hset : (circ014SimpleGraph n).neighborFinset (.inr v) =
        univ.image fun k : Fin 3 => Sum.inl (v - (circ014Offset k : ZMod n)) := by
      ext y; cases y with
      | inr _ =>
        rw [SimpleGraph.mem_neighborFinset]
        simp [circ014SimpleGraph]
      | inl u =>
        simp only [SimpleGraph.mem_neighborFinset, mem_image, mem_univ, true_and, Sum.inl.injEq]
        change circ014Rel n u v ↔ ∃ k : Fin 3, v - (circ014Offset k : ZMod n) = u
        constructor
        · rintro (rfl | rfl | rfl)
          · exact ⟨0, by simp [circ014Offset]⟩
          · exact ⟨1, by simp [circ014Offset]⟩
          · exact ⟨2, by simp [circ014Offset]⟩
        · rintro ⟨k, hk⟩
          fin_cases k <;>
            simp only [circ014Offset, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero] at hk
          · exact Or.inl hk
          · exact Or.inr (Or.inl (by linear_combination hk))
          · exact Or.inr (Or.inr (by linear_combination hk))
    rw [hset, Finset.card_image_of_injective _ fun a b hab =>
      hinj (sub_right_inj.mp (Sum.inl.inj hab)), Finset.card_univ, Fintype.card_fin]

/-- Canonical 2-coloring of `circ014SimpleGraph n`. -/
@[expose] def circ014Coloring (n : ℕ) : (circ014SimpleGraph n).Coloring Bool :=
  SimpleGraph.Coloring.mk (fun x => match x with | .inl _ => true | .inr _ => false)
    fun {x y} h => by cases x <;> cases y <;> simp_all [circ014SimpleGraph]

/-- **Sharp `C_4`-Free (Girth `≥ 6`) Characterization:**
for `n ≥ 5`, `Circ(n; {0, 1, 4})` is `C_4`-free if and only if `9 ≤ n`. -/
theorem circ014_c4Free_iff {n : ℕ} (hn : 5 ≤ n) :
    IsBipartiteC4Free (circ014Rel n) ↔ 9 ≤ n := by
  constructor
  · intro hc4
    by_contra hlt
    push Not at hlt
    interval_cases n
    · exact hc4 0 1 (by decide) 1 0 (by decide) ⟨by decide, by decide, by decide, by decide⟩
    · exact hc4 0 3 (by decide) 1 4 (by decide) ⟨by decide, by decide, by decide, by decide⟩
    · exact hc4 0 3 (by decide) 4 0 (by decide) ⟨by decide, by decide, by decide, by decide⟩
    · exact hc4 0 4 (by decide) 0 4 (by decide) ⟨by decide, by decide, by decide, by decide⟩
  · intro hn9 u₁ u₂ hu v₁ v₂ hv ⟨h11, h12, h21, h22⟩
    have hnz : ∀ k : ℕ, 0 < k → k < 9 → (k : ZMod n) ≠ 0 := fun k hk1 hk2 =>
      zmod_natCast_ne_zero_of_pos_lt hk1 (by omega)
    have hdiff : ∀ a b c d : Fin 3, a ≠ b →
        (circ014Offset a : ZMod n) - circ014Offset c =
          (circ014Offset b : ZMod n) - circ014Offset d →
        (circ014Offset a : ZMod n) = circ014Offset c := by
      intro a b c d hab heq
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        dsimp [circ014Offset] at * <;> try contradiction
      all_goals
        exfalso
        first
        | exact hnz 1 (by omega) (by omega) (by linear_combination heq)
        | exact hnz 1 (by omega) (by omega) (by linear_combination -heq)
        | exact hnz 2 (by omega) (by omega) (by linear_combination heq)
        | exact hnz 2 (by omega) (by omega) (by linear_combination -heq)
        | exact hnz 3 (by omega) (by omega) (by linear_combination heq)
        | exact hnz 3 (by omega) (by omega) (by linear_combination -heq)
        | exact hnz 4 (by omega) (by omega) (by linear_combination heq)
        | exact hnz 4 (by omega) (by omega) (by linear_combination -heq)
        | exact hnz 5 (by omega) (by omega) (by linear_combination heq)
        | exact hnz 5 (by omega) (by omega) (by linear_combination -heq)
        | exact hnz 6 (by omega) (by omega) (by linear_combination heq)
        | exact hnz 6 (by omega) (by omega) (by linear_combination -heq)
        | exact hnz 7 (by omega) (by omega) (by linear_combination heq)
        | exact hnz 7 (by omega) (by omega) (by linear_combination -heq)
        | exact hnz 8 (by omega) (by omega) (by linear_combination heq)
        | exact hnz 8 (by omega) (by omega) (by linear_combination -heq)
    have exOf : ∀ u v : ZMod n, circ014Rel n u v → ∃ k : Fin 3, v = u + circ014Offset k := by
      rintro u v (rfl | rfl | rfl)
      · exact ⟨0, by simp [circ014Offset]⟩
      · exact ⟨1, by simp [circ014Offset]⟩
      · exact ⟨2, by simp [circ014Offset]⟩
    obtain ⟨a, ha⟩ := exOf u₁ v₁ h11
    obtain ⟨b, hb⟩ := exOf u₁ v₂ h12
    obtain ⟨c, hc⟩ := exOf u₂ v₁ h21
    obtain ⟨d, hd⟩ := exOf u₂ v₂ h22
    have hab : a ≠ b := fun h => hv (by rw [ha, hb, h])
    have heq : (circ014Offset a : ZMod n) - circ014Offset c =
        (circ014Offset b : ZMod n) - circ014Offset d := by
      linear_combination (hc - ha) - (hd - hb)
    have hac := hdiff a b c d hab heq
    exact hu (by linear_combination hc - ha - hac)

end GraphStructure

/-! ### Section 4: Discrete Fourier Analysis and Sharp Ramanujan Window `9 ≤ n ≤ 31` -/

section SharpFourierWindow

private noncomputable def dftChar (n : ℕ) (k j : ZMod n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((k.val * j.val : ℕ) : ℂ) / (n : ℂ))

private theorem dftChar_add {n : ℕ} [NeZero n] (k j s : ZMod n) :
    dftChar n k (j + s) = dftChar n k j * dftChar n k s := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  unfold dftChar
  rw [← Complex.exp_add]
  have hval : (j + s).val + n * ((j.val + s.val) / n) = j.val + s.val := by
    rw [ZMod.val_add, add_comm, Nat.div_add_mod]
  have hmul : k.val * (j + s).val + n * (k.val * ((j.val + s.val) / n)) =
      k.val * j.val + k.val * s.val := by
    have := congrArg (k.val * ·) hval
    ring_nf at this ⊢
    omega
  let m : ℕ := k.val * ((j.val + s.val) / n)
  let q : ℤ := -(m : ℤ)
  have hmulC : ((k.val * (j + s).val : ℕ) : ℂ) =
      ((k.val * j.val : ℕ) : ℂ) + ((k.val * s.val : ℕ) : ℂ) + (q : ℂ) * (n : ℂ) := by
    have hcast : ((k.val * (j + s).val + n * m : ℕ) : ℂ) =
        ((k.val * j.val + k.val * s.val : ℕ) : ℂ) := by exact_mod_cast hmul
    simp only [Nat.cast_add, Nat.cast_mul, q, Int.cast_neg, Int.cast_natCast] at hcast ⊢
    linear_combination hcast
  have hexp_diff :
      2 * (Real.pi : ℂ) * Complex.I * ((k.val * (j + s).val : ℕ) : ℂ) / (n : ℂ) =
      (2 * (Real.pi : ℂ) * Complex.I * ((k.val * j.val : ℕ) : ℂ) / (n : ℂ) +
       2 * (Real.pi : ℂ) * Complex.I * ((k.val * s.val : ℕ) : ℂ) / (n : ℂ)) +
      (q : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hmulC]
    field_simp
  rw [hexp_diff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem dftChar_zero_left {n : ℕ} (j : ZMod n) : dftChar n 0 j = 1 := by
  simp [dftChar]

private theorem dftChar_star {n : ℕ} (k j : ZMod n) :
    star (dftChar n k j) =
      Complex.exp (-(2 * Real.pi * Complex.I * ((k.val * j.val : ℕ) : ℂ) / (n : ℂ))) := by
  simp only [dftChar, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  ring

private theorem dftChar_mul_star {n : ℕ} (k j : ZMod n) :
    dftChar n k j * star (dftChar n k j) = 1 := by
  rw [dftChar_star, dftChar, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private theorem dftChar_normSq_eq_one {n : ℕ} (k j : ZMod n) :
    Complex.normSq (dftChar n k j) = 1 := by
  have h := dftChar_mul_star k j
  rw [Complex.star_def, Complex.mul_conj] at h
  exact_mod_cast h

private theorem dftChar_one_ne_one {n : ℕ} [NeZero n] {k : ZMod n} (hk : k ≠ 0) :
    dftChar n k 1 ≠ 1 := by
  have hn_pos : 0 < n := NeZero.pos n
  have hk_pos : 0 < k.val := Nat.pos_of_ne_zero fun h => hk ((ZMod.val_eq_zero k).1 h)
  have hk_lt : k.val < n := k.val_lt
  have h1 : (1 : ZMod n).val = 1 := by
    rcases Nat.eq_or_lt_of_le (show 1 ≤ n by omega) with rfl | hgt
    · exact absurd (Subsingleton.elim k 0) hk
    · exact ZMod.val_one'' (by omega)
  unfold dftChar
  rw [h1, mul_one]
  intro heq
  rw [Complex.exp_eq_one_iff] at heq
  obtain ⟨m, hm⟩ := heq
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hm_eq : ((k.val : ℝ) : ℂ) / (n : ℂ) = (m : ℂ) := by
    apply mul_left_cancel₀ hpi
    have hm' : 2 * (Real.pi : ℂ) * Complex.I * ((k.val : ℕ) : ℂ) / (n : ℂ) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by simpa using hm
    rw [Complex.ofReal_natCast]
    linear_combination hm'
  have hm_real : (k.val : ℝ) / (n : ℝ) = (m : ℝ) := by exact_mod_cast hm_eq
  have h0lt : (0 : ℝ) < (m : ℝ) := by rw [← hm_real]; positivity
  have hlt1 : (m : ℝ) < 1 := by
    rw [← hm_real, div_lt_one (by exact_mod_cast hn_pos)]
    exact_mod_cast hk_lt
  have hm0 : (0 : ℤ) < m := by exact_mod_cast h0lt
  have hm1 : m < 1 := by exact_mod_cast hlt1
  omega

private theorem sum_dftChar {n : ℕ} [NeZero n] (k : ZMod n) :
    ∑ j : ZMod n, dftChar n k j = if k = 0 then (n : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp [dftChar_zero_left, ZMod.card]
  · have hshift : ∑ j : ZMod n, dftChar n k (j + 1) = ∑ j : ZMod n, dftChar n k j :=
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod n)) _ _ fun _ => rfl
    have hmul : dftChar n k 1 * ∑ j : ZMod n, dftChar n k j = ∑ j : ZMod n, dftChar n k j := by
      rw [Finset.mul_sum]
      calc ∑ j : ZMod n, dftChar n k 1 * dftChar n k j
          = ∑ j : ZMod n, dftChar n k (j + 1) :=
            Finset.sum_congr rfl fun j _ => by rw [dftChar_add, mul_comm]
        _ = ∑ j : ZMod n, dftChar n k j := hshift
    have hsub : (dftChar n k 1 - 1) * ∑ j : ZMod n, dftChar n k j = 0 := by
      linear_combination hmul
    exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 (dftChar_one_ne_one hk))

private noncomputable def dftCoeff {n : ℕ} [NeZero n] (v : ZMod n → ℝ) (k : ZMod n) : ℂ :=
  ∑ j : ZMod n, (v j : ℂ) * star (dftChar n k j)

private theorem dftChar_comm {n : ℕ} (k j : ZMod n) : dftChar n k j = dftChar n j k := by
  simp [dftChar, mul_comm]

private theorem parseval_zmod {n : ℕ} [NeZero n] (v : ZMod n → ℝ) :
    ∑ k : ZMod n, Complex.normSq (dftCoeff v k) = (n : ℝ) * ∑ j : ZMod n, v j ^ 2 := by
  have hC : (∑ k : ZMod n, (Complex.normSq (dftCoeff v k) : ℂ)) =
      (n : ℂ) * ∑ j : ZMod n, ((v j : ℂ) * (v j : ℂ)) := by
    have hexp : ∀ k : ZMod n, (Complex.normSq (dftCoeff v k) : ℂ) =
        ∑ i : ZMod n, ∑ j : ZMod n, (v i : ℂ) * (v j : ℂ) * dftChar n (j - i) k := by
      intro k
      rw [← Complex.mul_conj, dftCoeff, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.star_def, star_star]
      have hsub : dftChar n (j - i) k = dftChar n k j * star (dftChar n k i) := by
        rw [dftChar_comm, show j - i = j + (-i) from sub_eq_add_neg j i, dftChar_add]
        congr 1
        have hinv : dftChar n k (-i) * dftChar n k i = 1 := by
          rw [← dftChar_add, neg_add_cancel, dftChar_comm, dftChar_zero_left]
        have hst : star (dftChar n k i) * dftChar n k i = 1 := by
          rw [mul_comm]; exact dftChar_mul_star k i
        have hne : dftChar n k i ≠ 0 := by unfold dftChar; exact Complex.exp_ne_zero _
        exact mul_right_cancel₀ hne (hinv.trans hst.symm)
      rw [hsub]; ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    calc ∑ i : ZMod n, ∑ k : ZMod n, ∑ j : ZMod n, (v i : ℂ) * (v j : ℂ) * dftChar n (j - i) k
        = ∑ i : ZMod n, ∑ j : ZMod n,
            (v i : ℂ) * (v j : ℂ) * ∑ k : ZMod n, dftChar n (j - i) k := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ i : ZMod n, (v i : ℂ) * (v i : ℂ) * (n : ℂ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · simp [sum_dftChar]
          · intro j _ hji
            have hne : j - i ≠ 0 := sub_ne_zero.2 hji
            simp [sum_dftChar, hne]
          · intro h; exact absurd (mem_univ i) h
      _ = (n : ℂ) * ∑ j : ZMod n, (v j : ℂ) * (v j : ℂ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hre := congrArg Complex.re hC
  simp only [Complex.re_sum, Complex.ofReal_re, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero, ← sq] at hre
  simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using hre

private theorem dftCoeff_shift_mulVec {n : ℕ} [NeZero n] (m : ℕ) (v : ZMod n → ℝ) (k : ZMod n) :
    dftCoeff (shiftMat n ^ m *ᵥ v) k = dftChar n k (m : ZMod n) * dftCoeff v k := by
  simp only [dftCoeff, shiftMat_pow_mulVec, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (m : ZMod n)) _ _ fun j => ?_
  simp only [Equiv.coe_addRight]
  have hst : dftChar n k (m : ZMod n) * star (dftChar n k (j + (m : ZMod n))) =
      star (dftChar n k j) := by
    rw [dftChar_add, star_mul']
    have hmul : dftChar n k (m : ZMod n) * star (dftChar n k (m : ZMod n)) = 1 :=
      dftChar_mul_star k (m : ZMod n)
    linear_combination star (dftChar n k j) * hmul
  linear_combination (v (j + (m : ZMod n)) : ℂ) * hst.symm

private theorem dftCoeff_unsignedCirc014 {n : ℕ} [NeZero n] (v : ZMod n → ℝ) (k : ZMod n) :
    dftCoeff (unsignedCirc014 n *ᵥ v) k =
      (1 + dftChar n k 1 + dftChar n k 4) * dftCoeff v k := by
  have hsplit : dftCoeff (unsignedCirc014 n *ᵥ v) k =
      dftCoeff v k + dftCoeff (shiftMat n ^ 1 *ᵥ v) k + dftCoeff (shiftMat n ^ 4 *ᵥ v) k := by
    simp only [dftCoeff, unsignedCirc014_mulVec_apply, shiftMat_pow_mulVec, Nat.cast_one,
      Nat.cast_ofNat, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
  rw [hsplit, dftCoeff_shift_mulVec 1, dftCoeff_shift_mulVec 4]
  simp only [Nat.cast_one, Nat.cast_ofNat]
  ring

/-- The unsigned circulant symbol `f_+(x) = (4x² + x - 2)² + (1 - x²)`. -/
@[expose] def circ014UnsignedSymbol (x : ℝ) : ℝ :=
  (4 * x ^ 2 + x - 2) ^ 2 + (1 - x ^ 2)

private theorem normSq_one_add_exp_add_exp_four (θ : ℝ) :
    Complex.normSq (1 + Complex.exp (θ * Complex.I) + Complex.exp ((4 * θ) * Complex.I)) =
      circ014UnsignedSymbol (Real.cos θ) := by
  have h4cast : (4 * (θ : ℂ)) = ((4 * θ : ℝ) : ℂ) := by push_cast; rfl
  rw [h4cast, Complex.exp_mul_I, Complex.exp_mul_I, Complex.normSq_apply]
  have hre : (1 + (Complex.cos θ + Complex.sin θ * Complex.I) +
      (Complex.cos ((4 * θ : ℝ) : ℂ) + Complex.sin ((4 * θ : ℝ) : ℂ) * Complex.I)).re =
      1 + Real.cos θ + Real.cos (4 * θ) := by
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have him : (1 + (Complex.cos θ + Complex.sin θ * Complex.I) +
      (Complex.cos ((4 * θ : ℝ) : ℂ) + Complex.sin ((4 * θ : ℝ) : ℂ) * Complex.I)).im =
      Real.sin θ + Real.sin (4 * θ) := by
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_add, add_zero, Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  rw [hre, him]
  have hcos4 : Real.cos (4 * θ) = 8 * Real.cos θ ^ 4 - 8 * Real.cos θ ^ 2 + 1 := by
    rw [show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.cos_two_mul, Real.cos_two_mul]; ring
  have hsin4 : Real.sin (4 * θ) = 4 * Real.sin θ * Real.cos θ * (2 * Real.cos θ ^ 2 - 1) := by
    rw [show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.sin_two_mul, Real.sin_two_mul,
      Real.cos_two_mul]; ring
  have hpyth : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
  rw [hcos4, hsin4, circ014UnsignedSymbol]
  linear_combination (1 + 4 * Real.cos θ * (2 * Real.cos θ ^ 2 - 1)) ^ 2 * hpyth

private theorem normSq_unsignedCirc014_symbol {n : ℕ} [NeZero n] (k : ZMod n) :
    Complex.normSq (1 + dftChar n k 1 + dftChar n k 4) =
      circ014UnsignedSymbol (Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))) := by
  set θ : ℝ := 2 * Real.pi * (k.val : ℝ) / (n : ℝ)
  have hd1 : dftChar n k 1 = Complex.exp (θ * Complex.I) := by
    rcases Nat.eq_or_lt_of_le (show 1 ≤ n from NeZero.pos n) with rfl | hn1
    · have hk0 : k = 0 := Subsingleton.elim k 0
      subst hk0
      simp [dftChar, θ]
    · unfold dftChar
      rw [ZMod.val_one'' (by omega), mul_one]
      congr 1; simp only [θ]; push_cast; ring
  have hd4 : dftChar n k 4 = Complex.exp ((4 * θ) * Complex.I) := by
    have hpow : dftChar n k 4 = dftChar n k 1 ^ 4 := by
      have h4eq : (4 : ZMod n) = 1 + 1 + 1 + 1 := by norm_num
      rw [h4eq, dftChar_add, dftChar_add, dftChar_add]; ring
    rw [hpow, hd1, ← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  rw [hd1, hd4]
  exact normSq_one_add_exp_add_exp_four θ

private theorem circ014UnsignedSymbol_le_on_Icc {x : ℝ} (hlo : -1 ≤ x) (hhi : x ≤ 48 / 49) :
    circ014UnsignedSymbol x ≤ 8 - 106755 / 5764801 := by
  have hid : (8 - 106755 / 5764801) - circ014UnsignedSymbol x =
      (48 / 49 - x) * (16 * (1 + x) * x ^ 2 +
        (376 / 49) * (x + 1079 / 2303) ^ 2 + 7515644 / 5529503) := by
    unfold circ014UnsignedSymbol; ring
  have hfac : 0 ≤ 16 * (1 + x) * x ^ 2 +
      (376 / 49) * (x + 1079 / 2303) ^ 2 + 7515644 / 5529503 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 + x by linarith) (sq_nonneg x),
      sq_nonneg (x + 1079 / 2303)]
  have hprod : 0 ≤ (8 - 106755 / 5764801) - circ014UnsignedSymbol x := by
    rw [hid]
    exact mul_nonneg (by linarith) hfac
  linarith

private theorem eight_lt_circ014UnsignedSymbol_of_ge {x : ℝ} (hlo : 50 / 51 ≤ x) :
    8 < circ014UnsignedSymbol x := by
  have hid : circ014UnsignedSymbol x - 8 =
      (x - 50 / 51) * (16 * x ^ 3 + (1208 / 51) * x ^ 2 + (18784 / 2601) * x +
        408596 / 132651) + 134197 / 6765201 := by
    unfold circ014UnsignedSymbol; ring
  have hx0 : 0 ≤ x := by linarith
  have hfac : 0 ≤ 16 * x ^ 3 + (1208 / 51) * x ^ 2 + (18784 / 2601) * x + 408596 / 132651 := by
    positivity
  have hpos : 0 < circ014UnsignedSymbol x - 8 := by
    rw [hid]
    linarith [mul_nonneg (show (0 : ℝ) ≤ x - 50 / 51 by linarith) hfac]
  linarith

private theorem cos_two_pi_div_31_le : Real.cos (2 * Real.pi / 31) ≤ 48 / 49 := by
  set θ : ℝ := 2 * Real.pi / 31
  have hpi_lo : (3.14159 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < (3.1416 : ℝ) := by linarith [Real.pi_lt_d6]
  have hθ_lo : (6.28318 / 31 : ℝ) < θ := by dsimp [θ]; linarith
  have hθ_hi : θ < (6.2832 / 31 : ℝ) := by dsimp [θ]; linarith
  have hhalf_pos : 0 < θ / 2 := by linarith
  have hsin := Real.sin_gt_sub_cube hhalf_pos
  have hhalf_sq : (θ / 2) ^ 2 < 1 := by nlinarith
  have hsub_pos : 0 ≤ θ / 2 - (θ / 2) ^ 3 / 6 := by nlinarith
  have hsin_sq : (θ / 2 - (θ / 2) ^ 3 / 6) ^ 2 ≤ Real.sin (θ / 2) ^ 2 :=
    pow_le_pow_left₀ hsub_pos hsin.le 2
  have hcos_eq : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.sin_sq_eq_half_sub (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith
  have hpoly : 1 - 2 * (θ / 2 - (θ / 2) ^ 3 / 6) ^ 2 ≤ 48 / 49 := by
    have hθ2_lo : (0.041078 : ℝ) < θ ^ 2 := by nlinarith
    have hθ2_hi : θ ^ 2 < (0.041082 : ℝ) := by nlinarith
    have hθ4_hi : θ ^ 4 < (0.001688 : ℝ) := by nlinarith
    have hθ6_nn : 0 ≤ θ ^ 6 := by positivity
    nlinarith
  linarith

private theorem fifty_div_51_le_cos_two_pi_div_32 :
    (50 / 51 : ℝ) ≤ Real.cos (2 * Real.pi / 32) := by
  have hpi_hi : Real.pi < (3.1416 : ℝ) := by linarith [Real.pi_lt_d6]
  have hpi_lo : (0 : ℝ) < Real.pi := Real.pi_pos
  have hcos := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi / 32)
  have hsq : (2 * Real.pi / 32) ^ 2 < (2 * 3.1416 / 32) ^ 2 := by nlinarith
  linarith

private theorem cos_two_pi_mul_div_le_cos_two_pi_div {n : ℕ} (hn2 : 2 ≤ n)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)) ≤ Real.cos (2 * Real.pi / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h2le : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hlow_mem : 2 * Real.pi / (n : ℝ) ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, (div_le_iff₀ hn_pos).2 (by nlinarith)⟩
  by_cases hhalf : 2 * k ≤ n
  · refine Real.strictAntiOn_cos.antitoneOn hlow_mem ?_ ?_
    · refine ⟨by positivity, (div_le_iff₀ hn_pos).2 ?_⟩
      have : (2 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hhalf
      nlinarith
    · have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      rw [div_le_div_iff_of_pos_right hn_pos]
      nlinarith
  · push Not at hhalf
    have hsym : Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)) =
        Real.cos (2 * Real.pi * ((n - k : ℕ) : ℝ) / (n : ℝ)) := by
      have harg : 2 * Real.pi * ((n - k : ℕ) : ℝ) / (n : ℝ) =
          2 * Real.pi - 2 * Real.pi * (k : ℝ) / (n : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        field_simp
      rw [harg, Real.cos_two_pi_sub]
    rw [hsym]
    refine Real.strictAntiOn_cos.antitoneOn hlow_mem ?_ ?_
    · refine ⟨by positivity, (div_le_iff₀ hn_pos).2 ?_⟩
      have : (2 : ℝ) * ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        have : (n : ℝ) < 2 * (k : ℝ) := by exact_mod_cast hhalf
        linarith
      nlinarith
    · have h1 : (1 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - k by omega)
      rw [div_le_div_iff_of_pos_right hn_pos]
      nlinarith

/-- **Sharp Unsigned Strict-Ramanujan Bound (`1 ≤ n ≤ 31`):**
for all `1 ≤ n ≤ 31` and every mean-zero `v : ZMod n → ℝ`,
`‖A^(n) v‖₂² ≤ (8 - 106755 / 5764801) ‖v‖₂²`. -/
theorem unsignedCirc014_strict_ramanujan_of_le_31 {n : ℕ} [NeZero n] (hn31 : n ≤ 31)
    {v : ZMod n → ℝ} (hv : ∑ j : ZMod n, v j = 0) :
    ∑ i : ZMod n, (unsignedCirc014 n *ᵥ v) i ^ 2 ≤
      (8 - 106755 / 5764801 : ℝ) * ∑ j : ZMod n, v j ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  rcases Nat.eq_or_lt_of_le (show 1 ≤ n from NeZero.pos n) with rfl | hn2
  · have hv0 : ∀ j : ZMod 1, v j = 0 := fun j => by
      have hsum : ∑ i : ZMod 1, v i = v j := by
        rw [Finset.sum_eq_single j]
        · intro b _ hb; exact absurd (Subsingleton.elim b j) hb
        · intro h; exact absurd (mem_univ j) h
      rw [← hsum, hv]
    simp [hv0]
  · have hparsA := parseval_zmod (unsignedCirc014 n *ᵥ v)
    have hparsV := parseval_zmod v
    have hmode : ∀ k : ZMod n, Complex.normSq (dftCoeff (unsignedCirc014 n *ᵥ v) k) ≤
        (8 - 106755 / 5764801 : ℝ) * Complex.normSq (dftCoeff v k) := by
      intro k
      by_cases hk : k = 0
      · subst hk
        have hd0 : dftCoeff v 0 = 0 := by
          simp only [dftCoeff, dftChar_zero_left, star_one, mul_one]
          exact_mod_cast hv
        rw [dftCoeff_unsignedCirc014, hd0, mul_zero, map_zero, mul_zero]
      · rw [dftCoeff_unsignedCirc014, map_mul, normSq_unsignedCirc014_symbol]
        refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
        have hk1 : 1 ≤ k.val := Nat.pos_of_ne_zero fun h => hk ((ZMod.val_eq_zero k).1 h)
        have hkn : k.val ≤ n - 1 := Nat.le_sub_one_of_lt k.val_lt
        have hcos1 := cos_two_pi_mul_div_le_cos_two_pi_div (by omega) hk1 hkn
        have hcos2 : Real.cos (2 * Real.pi / (n : ℝ)) ≤ Real.cos (2 * Real.pi / 31) := by
          refine Real.strictAntiOn_cos.antitoneOn ?_ ?_ ?_
          · exact ⟨by positivity, by nlinarith [Real.pi_pos]⟩
          · refine ⟨by positivity, (div_le_iff₀ hn_pos).2 ?_⟩
            have : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
            nlinarith [Real.pi_pos]
          · gcongr
            exact_mod_cast hn31
        exact circ014UnsignedSymbol_le_on_Icc (Real.neg_one_le_cos _)
          (hcos1.trans (hcos2.trans cos_two_pi_div_31_le))
    have hsum : (n : ℝ) * ∑ i : ZMod n, (unsignedCirc014 n *ᵥ v) i ^ 2 ≤
        (n : ℝ) * ((8 - 106755 / 5764801 : ℝ) * ∑ j : ZMod n, v j ^ 2) := by
      calc (n : ℝ) * ∑ i : ZMod n, (unsignedCirc014 n *ᵥ v) i ^ 2
          = ∑ k : ZMod n, Complex.normSq (dftCoeff (unsignedCirc014 n *ᵥ v) k) := hparsA.symm
        _ ≤ ∑ k : ZMod n, (8 - 106755 / 5764801 : ℝ) * Complex.normSq (dftCoeff v k) :=
            Finset.sum_le_sum fun k _ => hmode k
        _ = (8 - 106755 / 5764801 : ℝ) * ∑ k : ZMod n, Complex.normSq (dftCoeff v k) :=
            (Finset.mul_sum _ _ _).symm
        _ = (n : ℝ) * ((8 - 106755 / 5764801 : ℝ) * ∑ j : ZMod n, v j ^ 2) := by
            rw [hparsV]; ring
    exact le_of_mul_le_mul_left hsum hn_pos

private theorem unsignedCirc014_firstMode_norm {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) :
    let uRe : ZMod n → ℝ := fun j => (dftChar n 1 j).re
    let uIm : ZMod n → ℝ := fun j => (dftChar n 1 j).im
    (∑ j : ZMod n, uRe j = 0) ∧ (∑ j : ZMod n, uIm j = 0) ∧
    (∑ j : ZMod n, (uRe j ^ 2 + uIm j ^ 2) = (n : ℝ)) ∧
    (∑ i : ZMod n, ((unsignedCirc014 n *ᵥ uRe) i ^ 2 + (unsignedCirc014 n *ᵥ uIm) i ^ 2) =
      circ014UnsignedSymbol (Real.cos (2 * Real.pi / (n : ℝ))) * (n : ℝ)) := by
  intro uRe uIm
  have h1ne : (1 : ZMod n) ≠ 0 := by
    intro h
    have hdvd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).1 (by simpa using h)
    have := Nat.le_of_dvd Nat.one_pos hdvd
    omega
  have hsum0 : ∑ j : ZMod n, dftChar n 1 j = 0 := by simpa [h1ne] using sum_dftChar (n := n) 1
  have huRe0 : ∑ j : ZMod n, uRe j = 0 := by
    have := congrArg Complex.re hsum0; simpa [uRe, Complex.re_sum] using this
  have huIm0 : ∑ j : ZMod n, uIm j = 0 := by
    have := congrArg Complex.im hsum0; simpa [uIm, Complex.im_sum] using this
  have hnorm_sum : ∑ j : ZMod n, (uRe j ^ 2 + uIm j ^ 2) = (n : ℝ) := by
    have h1 : ∀ j : ZMod n, uRe j ^ 2 + uIm j ^ 2 = 1 := fun j => by
      have hns := dftChar_normSq_eq_one (n := n) 1 j
      rw [Complex.normSq_apply] at hns
      simpa [uRe, uIm, sq] using hns
    simp [h1, ZMod.card]
  have heig : ∀ i : ZMod n,
      ((unsignedCirc014 n *ᵥ uRe) i : ℂ) + ((unsignedCirc014 n *ᵥ uIm) i : ℂ) * Complex.I =
        (1 + dftChar n 1 1 + dftChar n 1 4) * dftChar n 1 i := by
    intro i
    have hsplit : ∀ j : ZMod n, (uRe j : ℂ) + (uIm j : ℂ) * Complex.I = dftChar n 1 j := fun j =>
      Complex.re_add_im _
    simp only [unsignedCirc014_mulVec_apply, Complex.ofReal_add]
    calc ((uRe i : ℂ) + uRe (i + 1) + uRe (i + 4)) +
            ((uIm i : ℂ) + uIm (i + 1) + uIm (i + 4)) * Complex.I
        = ((uRe i : ℂ) + uIm i * Complex.I) + ((uRe (i + 1) : ℂ) + uIm (i + 1) * Complex.I) +
            ((uRe (i + 4) : ℂ) + uIm (i + 4) * Complex.I) := by ring
      _ = dftChar n 1 i + dftChar n 1 (i + 1) + dftChar n 1 (i + 4) := by
            rw [hsplit, hsplit, hsplit]
      _ = (1 + dftChar n 1 1 + dftChar n 1 4) * dftChar n 1 i := by
            rw [dftChar_add, dftChar_add]; ring
  have h1val : (1 : ZMod n).val = 1 := ZMod.val_one'' (by omega)
  have hterm : ∀ i : ZMod n, (unsignedCirc014 n *ᵥ uRe) i ^ 2 +
      (unsignedCirc014 n *ᵥ uIm) i ^ 2 =
      circ014UnsignedSymbol (Real.cos (2 * Real.pi / (n : ℝ))) := fun i => by
    have hns := congrArg Complex.normSq (heig i)
    rw [map_mul, normSq_unsignedCirc014_symbol, h1val, Nat.cast_one, mul_one,
      dftChar_normSq_eq_one, mul_one, Complex.normSq_apply] at hns
    simpa [sq] using hns
  refine ⟨huRe0, huIm0, hnorm_sum, ?_⟩
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, mul_comm]

/-- **Sharp Unsigned Ramanujan Failure (`∀ n ≥ 32`):**
for every `n ≥ 32`, there is an explicit mean-zero real vector `v` with
`‖A^(n) v‖₂² > 8 ‖v‖₂²`. -/
theorem unsignedCirc014_not_ramanujan_of_ge_32 {n : ℕ} [NeZero n] (hn32 : 32 ≤ n) :
    ∃ v : ZMod n → ℝ, (∑ j : ZMod n, v j = 0) ∧
      8 * ∑ j : ZMod n, v j ^ 2 < ∑ i : ZMod n, (unsignedCirc014 n *ᵥ v) i ^ 2 := by
  obtain ⟨huRe0, huIm0, hnorm_sum, hnormA⟩ := unsignedCirc014_firstMode_norm (n := n) (by omega)
  let uRe : ZMod n → ℝ := fun j => (dftChar n 1 j).re
  let uIm : ZMod n → ℝ := fun j => (dftChar n 1 j).im
  have hcos_ge : (50 / 51 : ℝ) ≤ Real.cos (2 * Real.pi / (n : ℝ)) := by
    have hle : Real.cos (2 * Real.pi / 32) ≤ Real.cos (2 * Real.pi / (n : ℝ)) := by
      refine Real.strictAntiOn_cos.antitoneOn ?_ ?_ ?_
      · exact ⟨by positivity, (div_le_iff₀ (by exact_mod_cast (show 0 < n by omega))).2
          (by have : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
              nlinarith [Real.pi_pos])⟩
      · exact ⟨by positivity, by nlinarith [Real.pi_pos]⟩
      · gcongr; exact_mod_cast hn32
    exact fifty_div_51_le_cos_two_pi_div_32.trans hle
  have hgt8 : 8 < circ014UnsignedSymbol (Real.cos (2 * Real.pi / (n : ℝ))) :=
    eight_lt_circ014UnsignedSymbol_of_ge hcos_ge
  have hsum_gt : 8 * (∑ j : ZMod n, uRe j ^ 2 + ∑ j : ZMod n, uIm j ^ 2) <
      ∑ i : ZMod n, (unsignedCirc014 n *ᵥ uRe) i ^ 2 +
      ∑ i : ZMod n, (unsignedCirc014 n *ᵥ uIm) i ^ 2 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, hnorm_sum, hnormA]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    nlinarith
  by_cases hre : 8 * ∑ j : ZMod n, uRe j ^ 2 < ∑ i : ZMod n, (unsignedCirc014 n *ᵥ uRe) i ^ 2
  · exact ⟨uRe, huRe0, hre⟩
  · exact ⟨uIm, huIm0, by linarith⟩

/-- **Exact Sharp Window Theorem (`9 ≤ n ≤ 31`):**
for `n ≥ 5`, `Circ(n; {0, 1, 4})` is simultaneously `C_4`-free (girth `≥ 6`) and jointly
Ramanujan (unsigned `σ₂(A^(n)) ≤ 2 √2` and signed `σ₁(W^(n)) ≤ 2 √2`) if and only if
`9 ≤ n ≤ 31`. -/
theorem circ014_joint_ramanujan_girth6_iff {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    (IsBipartiteC4Free (circ014Rel n) ∧
      (∀ v : ZMod n → ℝ, ∑ j : ZMod n, v j = 0 →
        ∑ i : ZMod n, (unsignedCirc014 n *ᵥ v) i ^ 2 ≤ 8 * ∑ j : ZMod n, v j ^ 2) ∧
      (∀ v : ZMod n → ℝ,
        ∑ i : ZMod n, ((signedCirc014 n)ᵀ *ᵥ v) i ^ 2 ≤ 8 * ∑ j : ZMod n, v j ^ 2)) ↔
      9 ≤ n ∧ n ≤ 31 := by
  constructor
  · rintro ⟨hc4, hramA, _⟩
    refine ⟨(circ014_c4Free_iff hn).1 hc4, ?_⟩
    by_contra hgt
    push Not at hgt
    obtain ⟨v, hv0, hviol⟩ := unsignedCirc014_not_ramanujan_of_ge_32 (n := n) (by omega)
    linarith [hramA v hv0]
  · rintro ⟨hn9, hn31⟩
    refine ⟨(circ014_c4Free_iff hn).2 hn9, fun v hv0 => ?_, fun v => ?_⟩
    · have hnn : 0 ≤ ∑ j : ZMod n, v j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h1 := unsignedCirc014_strict_ramanujan_of_le_31 hn31 hv0
      linarith
    · have hnn : 0 ≤ ∑ j : ZMod n, v j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h1 := signedCirc014_opNorm_sq_le v
      linarith

end SharpFourierWindow

/-! ### Section 5: Canonical `BipartiteRotationMap` & `IsStrictRamanujanBipartite` Bridges -/

section CanonicalBridges

/-- **Bipartite Rotation Map Spectral Bound (`1 ≤ n ≤ 31`):**
`(circ014BipartiteRotation n).nontrivialSingularValue ≤ √(8 - 106755/5764801) / 3 < 2 √2 / 3`. -/
theorem circ014BipartiteRotation_nontrivialSingularValue_le {n : ℕ} [NeZero n] (hn31 : n ≤ 31) :
    (circ014BipartiteRotation n).nontrivialSingularValue ≤
      Real.sqrt (8 - 106755 / 5764801) / 3 := by
  have hc_nn : 0 ≤ Real.sqrt (8 - 106755 / 5764801) / 3 := by positivity
  refine (BipartiteRotationMap.nontrivialSingularValue_le_iff hc_nn).2 fun g hg => ?_
  have hn_pos : (0 : ℝ) < Fintype.card (ZMod n) := Nat.cast_pos.2 Fintype.card_pos
  have hg_sum : ∑ j : ZMod n, g j = 0 := by
    rw [Fintype.expect_eq_sum_div_card, div_eq_zero_iff] at hg
    exact hg.resolve_right hn_pos.ne'
  have hbd := unsignedCirc014_strict_ramanujan_of_le_31 hn31 hg_sum
  simp only [Fintype.expect_eq_sum_div_card, circ014BipartiteRotation_walkLeft, div_pow,
    ← Finset.sum_div]
  rw [div_le_iff₀ hn_pos, mul_div_assoc', div_mul_cancel₀ _ hn_pos.ne',
    div_le_iff₀ (by norm_num : (0 : ℝ) < 3 ^ 2), Real.sq_sqrt (by norm_num)]
  linarith

/-- Strict unsigned Ramanujan spectral gap `√(8 - 106755 / 5764801) < 2 √2`. -/
theorem sqrt_eight_sub_gap_lt_two_mul_sqrt_two :
    Real.sqrt (8 - 106755 / 5764801) < 2 * Real.sqrt 2 := by
  have hsq : Real.sqrt (8 - 106755 / 5764801) ^ 2 < (2 * Real.sqrt 2) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

/-- Strict Ramanujan bound for `circ014BipartiteRotation n` (`1 ≤ n ≤ 31`). -/
theorem circ014BipartiteRotation_nontrivialSingularValue_lt {n : ℕ} [NeZero n] (hn31 : n ≤ 31) :
    (circ014BipartiteRotation n).nontrivialSingularValue < 2 * Real.sqrt 2 / 3 := by
  refine (circ014BipartiteRotation_nontrivialSingularValue_le hn31).trans_lt ?_
  linarith [sqrt_eight_sub_gap_lt_two_mul_sqrt_two]

/-- **Explicit Unsigned Bipartite EML Discrepancy Witness (`1 ≤ n ≤ 31`):**
for all `U, W : Finset (ZMod n)`,
`|e(U, W) - 3 |U| |W| / n| ≤ 2 √2 √(|U| |Uᶜ| |W| |Wᶜ|) / n`. -/
theorem circ014BipartiteRotation_discrepancy_le {n : ℕ} [NeZero n] (hn31 : n ≤ 31)
    (U W : Finset (ZMod n)) :
    |(#((circ014BipartiteRotation n).interedges U W) : ℝ) -
        3 * #U * #W / (n : ℝ)| ≤
      2 * Real.sqrt 2 * √((#U : ℝ) * #Uᶜ * #W * #Wᶜ) / (n : ℝ) := by
  have h1 := (circ014BipartiteRotation n).abs_card_interedges_sub_le U W
  have hsig : (circ014BipartiteRotation n).nontrivialSingularValue * 3 ≤ 2 * Real.sqrt 2 := by
    have := (circ014BipartiteRotation_nontrivialSingularValue_lt hn31).le
    linarith
  simp only [Fintype.card_fin, ZMod.card, Nat.cast_ofNat] at h1
  exact h1.trans (by gcongr)

/-- Every strictly Ramanujan bipartite graph is Ramanujan (`IsRamanujanBipartite`). -/
theorem isRamanujanBipartite_of_isStrictRamanujan {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (h : Cslib.InterlacingFamilies.IsStrictRamanujanBipartite G d) :
    Cslib.Ramanujan.IsRamanujanBipartite G d := by
  obtain ⟨hreg, c, γ, _, hγ_lt, hquad⟩ := h
  refine ⟨hreg, c, fun f hf1 hf2 => (hquad f hf1 hf2).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hγ_lt.le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

/-- General bridge: a `d`-regular `{0, 1}` biadjacency matrix `A` on `L × R` with strict
mean-zero singular-value bound `γ < 2 √(d - 1)` induces a strictly Ramanujan bipartite simple
graph on `L ⊕ R`. -/
theorem isStrictRamanujanBipartite_of_biadj_bound {L R : Type*} [Fintype L] [Fintype R]
    (Adj : L → R → Prop) [DecidableRel Adj] {d : ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ_lt : γ < 2 * Real.sqrt ((d : ℝ) - 1))
    (G : SimpleGraph (L ⊕ R)) [DecidableRel G.Adj]
    (hG_adj : ∀ x y, G.Adj x y ↔ match x, y with
      | .inl u, .inr v => Adj u v
      | .inr v, .inl u => Adj u v
      | _, _ => False)
    (hreg : G.IsRegularOfDegree d)
    (hbd : ∀ v : R → ℝ, ∑ j : R, v j = 0 →
      ∑ i : L, (∑ j : R, (if Adj i j then (1 : ℝ) else 0) * v j) ^ 2 ≤
        γ ^ 2 * ∑ j : R, v j ^ 2) :
    Cslib.InterlacingFamilies.IsStrictRamanujanBipartite G d := by
  let c : G.Coloring Bool :=
    SimpleGraph.Coloring.mk (fun x => match x with | .inl _ => true | .inr _ => false)
      fun {x y} h => by rw [hG_adj] at h; cases x <;> cases y <;> simp_all
  refine ⟨hreg, c, γ, hγ0, hγ_lt, fun f hf1 hf2 => ?_⟩
  let fL : L → ℝ := fun i => f (.inl i)
  let fR : R → ℝ := fun j => f (.inr j)
  have hsum1 : ∑ i : L, fL i + ∑ j : R, fR j = 0 := by
    simpa only [Fintype.sum_sum_type, fL, fR] using hf1
  have hsum2 : ∑ i : L, fL i - ∑ j : R, fR j = 0 := by
    have hsplit : ∑ x : L ⊕ R, (if c x then (1 : ℝ) else -1) * f x =
        ∑ i : L, fL i - ∑ j : R, fR j := by
      rw [Fintype.sum_sum_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        change (if true then (1 : ℝ) else -1) * f (.inl i) = f (.inl i); simp
      · refine Finset.sum_congr rfl fun j _ => ?_
        change (if false then (1 : ℝ) else -1) * f (.inr j) = -f (.inr j); simp
    exact hsplit.symm.trans hf2
  have hR0 : ∑ j : R, fR j = 0 := by linarith
  let A : Matrix L R ℝ := Matrix.of fun i j => if Adj i j then 1 else 0
  have hqf : f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) = 2 * ∑ i : L, ∑ j : R, fL i * A i j * fR j := by
    simp only [dotProduct, Matrix.mulVec, SimpleGraph.adjMatrix_apply, Fintype.sum_sum_type,
      hG_adj, fL, fR, A, Matrix.of_apply, ite_false, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add]
    have hcomm : ∑ j : R, f (.inr j) * ∑ i : L, (if Adj i j then (1 : ℝ) else 0) * f (.inl i) =
        ∑ i : L, f (.inl i) * ∑ j : R, (if Adj i j then (1 : ℝ) else 0) * f (.inr j) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hcomm, ← two_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hcs := Matrix.abs_sum_mul_le_sqrt_mul_sqrt A fL fR
  have hAv : ∑ i : L, (A *ᵥ fR) i ^ 2 ≤ γ ^ 2 * ∑ j : R, fR j ^ 2 := by
    simpa [A, Matrix.mulVec, dotProduct] using hbd fR hR0
  have hsqrt : Real.sqrt (∑ i : L, (A *ᵥ fR) i ^ 2) ≤ γ * Real.sqrt (∑ j : R, fR j ^ 2) := by
    calc Real.sqrt (∑ i : L, (A *ᵥ fR) i ^ 2)
        ≤ Real.sqrt (γ ^ 2 * ∑ j : R, fR j ^ 2) := Real.sqrt_le_sqrt hAv
      _ = γ * Real.sqrt (∑ j : R, fR j ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg γ), Real.sqrt_sq hγ0]
  have hnorm : f ⬝ᵥ f = ∑ i : L, fL i ^ 2 + ∑ j : R, fR j ^ 2 := by
    simp [dotProduct, Fintype.sum_sum_type, fL, fR, sq]
  have h2ab : 2 * (Real.sqrt (∑ i : L, fL i ^ 2) * Real.sqrt (∑ j : R, fR j ^ 2)) ≤
      ∑ i : L, fL i ^ 2 + ∑ j : R, fR j ^ 2 := by
    have hsq := sq_nonneg (Real.sqrt (∑ i : L, fL i ^ 2) - Real.sqrt (∑ j : R, fR j ^ 2))
    have hLnn : 0 ≤ ∑ i : L, fL i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hRnn : 0 ≤ ∑ j : R, fR j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [Real.sq_sqrt hLnn, Real.sq_sqrt hRnn]
  rw [hqf, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hnorm]
  calc 2 * |∑ i : L, ∑ j : R, fL i * A i j * fR j|
      ≤ 2 * (Real.sqrt (∑ i : L, fL i ^ 2) * Real.sqrt (∑ i : L, (A *ᵥ fR) i ^ 2)) := by gcongr
    _ ≤ 2 * (Real.sqrt (∑ i : L, fL i ^ 2) * (γ * Real.sqrt (∑ j : R, fR j ^ 2))) := by gcongr
    _ = γ * (2 * (Real.sqrt (∑ i : L, fL i ^ 2) * Real.sqrt (∑ j : R, fR j ^ 2))) := by ring
    _ ≤ γ * (∑ i : L, fL i ^ 2 + ∑ j : R, fR j ^ 2) := by gcongr

/-- Biadjacency-indicator form of the sharp strict unsigned Ramanujan bound (`5 ≤ n ≤ 31`). -/
theorem circ014Rel_biadj_sqNorm_le {n : ℕ} [NeZero n] (hn5 : 5 ≤ n) (hn31 : n ≤ 31)
    {v : ZMod n → ℝ} (hv : ∑ j : ZMod n, v j = 0) :
    ∑ i : ZMod n, (∑ j : ZMod n, (if circ014Rel n i j then (1 : ℝ) else 0) * v j) ^ 2 ≤
      Real.sqrt (8 - 106755 / 5764801) ^ 2 * ∑ j : ZMod n, v j ^ 2 := by
  rw [Real.sq_sqrt (by norm_num)]
  have heq : ∀ i : ZMod n,
      ∑ j : ZMod n, (if circ014Rel n i j then (1 : ℝ) else 0) * v j =
        (unsignedCirc014 n *ᵥ v) i := fun i => by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [unsignedCirc014_apply_of_five_le hn5]
  simp_rw [heq]
  exact unsignedCirc014_strict_ramanujan_of_le_31 hn31 hv

/-- **Canonical Strict Bipartite Ramanujan Witness (`5 ≤ n ≤ 31`):**
`circ014SimpleGraph n` satisfies `Cslib.InterlacingFamilies.IsStrictRamanujanBipartite · 3`. -/
theorem circ014SimpleGraph_isStrictRamanujan {n : ℕ} [NeZero n] (hn5 : 5 ≤ n) (hn31 : n ≤ 31) :
    Cslib.InterlacingFamilies.IsStrictRamanujanBipartite (circ014SimpleGraph n) 3 := by
  refine isStrictRamanujanBipartite_of_biadj_bound (circ014Rel n)
    (γ := Real.sqrt (8 - 106755 / 5764801)) (by positivity)
    (by rw [show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num]; exact sqrt_eight_sub_gap_lt_two_mul_sqrt_two)
    (circ014SimpleGraph n) (fun x y => by cases x <;> cases y <;> rfl)
    (circ014SimpleGraph_isRegularOfDegree hn5) fun v hv => circ014Rel_biadj_sqNorm_le hn5 hn31 hv

/-- `circ014SimpleGraph n` satisfies `Cslib.Ramanujan.IsRamanujanBipartite · 3` for `5 ≤ n ≤ 31`. -/
theorem circ014SimpleGraph_isRamanujan {n : ℕ} [NeZero n] (hn5 : 5 ≤ n) (hn31 : n ≤ 31) :
    Cslib.Ramanujan.IsRamanujanBipartite (circ014SimpleGraph n) 3 :=
  isRamanujanBipartite_of_isStrictRamanujan (circ014SimpleGraph_isStrictRamanujan hn5 hn31)

/-- `circ014SimpleGraph n` is connected for all `5 ≤ n ≤ 31`. -/
theorem circ014SimpleGraph_connected {n : ℕ} [NeZero n] (hn5 : 5 ≤ n) (hn31 : n ≤ 31) :
    (circ014SimpleGraph n).Connected :=
  Cslib.Ramanujan.connected_of_isRamanujanBipartite (circ014SimpleGraph n) (by omega)
    (circ014SimpleGraph_isRamanujan hn5 hn31)

private theorem circ014SimpleGraph_coloring_const {n : ℕ} [NeZero n]
    (c : (circ014SimpleGraph n).Coloring Bool) :
    (∀ u : ZMod n, c (.inl u) = c (.inl 0)) ∧
      (∀ v : ZMod n, c (.inr v) = !c (.inl 0)) := by
  have hadj0 : ∀ u : ZMod n, c (.inr u) = !c (.inl u) := fun u => by
    have hne := c.valid (show (circ014SimpleGraph n).Adj (.inl u) (.inr u) from Or.inl rfl)
    cases h1 : c (.inl u) <;> cases h2 : c (.inr u) <;> simp_all
  have hstep : ∀ u : ZMod n, c (.inl (u + 1)) = c (.inl u) := fun u => by
    have h1 := c.valid (show (circ014SimpleGraph n).Adj (.inl u) (.inr (u + 1)) from
      Or.inr (Or.inl rfl))
    have h2 := hadj0 (u + 1)
    cases ha : c (.inl u) <;> cases hb : c (.inl (u + 1)) <;> simp_all
  have hL : ∀ u : ZMod n, c (.inl u) = c (.inl 0) := fun u => by
    have hk : ∀ m : ℕ, c (.inl (m : ZMod n)) = c (.inl 0) := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [Nat.cast_succ, hstep, ih]
    simpa [ZMod.natCast_zmod_val] using hk u.val
  exact ⟨hL, fun v => by rw [hadj0, hL]⟩

private theorem circ014SimpleGraph_quadForm_sumElim {n : ℕ} [NeZero n] (hn5 : 5 ≤ n)
    (w v : ZMod n → ℝ) (α : ℝ) (hw : w = unsignedCirc014 n *ᵥ v) :
    let f : ZMod n ⊕ ZMod n → ℝ := Sum.elim w (fun j => α * v j)
    f ⬝ᵥ ((circ014SimpleGraph n).adjMatrix ℝ *ᵥ f) = 2 * α * ∑ i : ZMod n, w i ^ 2 := by
  intro f
  have hA : ∀ i j : ZMod n, (if circ014Rel n i j then (1 : ℝ) else 0) = unsignedCirc014 n i j :=
    fun i j => (unsignedCirc014_apply_of_five_le hn5 i j).symm
  have hL : ∑ i : ZMod n, w i * ∑ j : ZMod n, unsignedCirc014 n i j * (α * v j) =
      α * ∑ i : ZMod n, w i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : ∑ j : ZMod n, unsignedCirc014 n i j * (α * v j) = α * w i := by
      rw [hw]; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hi]; ring
  have hR : ∑ j : ZMod n, α * v j * ∑ i : ZMod n, unsignedCirc014 n i j * w i =
      α * ∑ i : ZMod n, w i ^ 2 := by
    rw [← hL]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hexp : f ⬝ᵥ ((circ014SimpleGraph n).adjMatrix ℝ *ᵥ f) =
      (∑ i : ZMod n, w i * ∑ j : ZMod n, unsignedCirc014 n i j * (α * v j)) +
      (∑ j : ZMod n, α * v j * ∑ i : ZMod n, unsignedCirc014 n i j * w i) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, f, Sum.elim_inl, Sum.elim_inr]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_; congr 1
      have h0 : ∑ x : ZMod n, (circ014SimpleGraph n).adjMatrix ℝ (.inl i) (.inl x) * w x = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [SimpleGraph.adjMatrix_apply]
        simp [circ014SimpleGraph]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [SimpleGraph.adjMatrix_apply]
      change (if circ014Rel n i j then (1 : ℝ) else 0) * (α * v j) = _
      rw [hA]
    · refine Finset.sum_congr rfl fun j _ => ?_; congr 1
      have h0 : ∑ x : ZMod n,
          (circ014SimpleGraph n).adjMatrix ℝ (.inr j) (.inr x) * (α * v x) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [SimpleGraph.adjMatrix_apply]
        simp [circ014SimpleGraph]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [SimpleGraph.adjMatrix_apply]
      change (if circ014Rel n i j then (1 : ℝ) else 0) * w i = _
      rw [hA]
  rw [hexp, hL, hR]; ring

/-- **Matched Failing Control (`n ≥ 32`):**
`circ014SimpleGraph n` is NOT Ramanujan for any `n ≥ 32`. -/
theorem circ014SimpleGraph_not_isRamanujan_of_ge_32 {n : ℕ} [NeZero n] (hn32 : 32 ≤ n) :
    ¬ Cslib.Ramanujan.IsRamanujanBipartite (circ014SimpleGraph n) 3 := by
  intro ⟨_, c, hquad⟩
  obtain ⟨v, hv0, hviol⟩ := unsignedCirc014_not_ramanujan_of_ge_32 (n := n) hn32
  have hv_pos : 0 < ∑ j : ZMod n, v j ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : ∑ j : ZMod n, v j ^ 2 = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hvz : ∀ j : ZMod n, v j = 0 := fun j =>
      sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1
        h0 j (mem_univ j))
    simp [hvz] at hviol
  let w : ZMod n → ℝ := unsignedCirc014 n *ᵥ v
  have hw0 : ∑ i : ZMod n, w i = 0 := by
    have hs : ∀ s : ZMod n, ∑ i : ZMod n, v (i + s) = ∑ i : ZMod n, v i := fun s =>
      Fintype.sum_equiv (Equiv.addRight s) _ _ fun _ => rfl
    simp only [w, unsignedCirc014_mulVec_apply, Finset.sum_add_distrib, hs, hv0, add_zero]
  have hw_pos : 0 < ∑ i : ZMod n, w i ^ 2 := by linarith
  let α : ℝ := Real.sqrt ((∑ i : ZMod n, w i ^ 2) / (∑ j : ZMod n, v j ^ 2))
  have hα_pos : 0 < α := Real.sqrt_pos.2 (div_pos hw_pos hv_pos)
  have hα_sq : α ^ 2 * ∑ j : ZMod n, v j ^ 2 = ∑ i : ZMod n, w i ^ 2 := by
    dsimp [α]; rw [Real.sq_sqrt (div_nonneg hw_pos.le hv_pos.le), div_mul_cancel₀ _ hv_pos.ne']
  obtain ⟨hcL, hcR⟩ := circ014SimpleGraph_coloring_const c
  let f : ZMod n ⊕ ZMod n → ℝ := Sum.elim w (fun j => α * v j)
  have hf1 : ∑ x : ZMod n ⊕ ZMod n, f x = 0 := by
    simp [f, Fintype.sum_sum_type, hw0, ← Finset.mul_sum, hv0]
  have hf2 : ∑ x : ZMod n ⊕ ZMod n, (if c x then (1 : ℝ) else -1) * f x = 0 := by
    rw [Fintype.sum_sum_type]
    have h1 : ∑ u : ZMod n, (if c (.inl u) then (1 : ℝ) else -1) * w u = 0 := by
      simp_rw [hcL, ← Finset.mul_sum, hw0, mul_zero]
    have h2 : ∑ j : ZMod n, (if c (.inr j) then (1 : ℝ) else -1) * (α * v j) = 0 := by
      simp_rw [hcR, ← mul_assoc, ← Finset.mul_sum, hv0, mul_zero]
    simp only [f, Sum.elim_inl, Sum.elim_inr]; linarith
  have hbd := hquad f hf1 hf2
  have hqf := circ014SimpleGraph_quadForm_sumElim (by omega) w v α rfl
  have hff : f ⬝ᵥ f = 2 * ∑ i : ZMod n, w i ^ 2 := by
    simp only [dotProduct, Fintype.sum_sum_type, f, Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ j : ZMod n, α * v j * (α * v j) = α ^ 2 * ∑ j : ZMod n, v j ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1, hα_sq]; simp [sq]; ring
  rw [hqf, hff, abs_of_pos (by positivity)] at hbd
  have hα_le : α ≤ 2 * Real.sqrt 2 := by
    have h3 : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
    rw [h3] at hbd
    have hpos : 0 < 2 * ∑ i : ZMod n, w i ^ 2 := by positivity
    nlinarith
  have hα_sq_le : α ^ 2 ≤ 8 := by
    have hsq := pow_le_pow_left₀ hα_pos.le hα_le 2
    have h2 : (2 * Real.sqrt 2) ^ 2 = 8 := by
      rw [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]; norm_num
    linarith
  have hcontra : ∑ i : ZMod n, w i ^ 2 ≤ 8 * ∑ j : ZMod n, v j ^ 2 := by
    rw [← hα_sq]; exact mul_le_mul_of_nonneg_right hα_sq_le hv_pos.le
  exact absurd hcontra (not_le.2 hviol)

end CanonicalBridges

end Cslib.ExplicitRamanujanMaj4
