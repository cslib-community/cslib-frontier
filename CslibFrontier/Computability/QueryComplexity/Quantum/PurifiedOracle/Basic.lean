/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.TableRegister
import Mathlib.Analysis.Matrix.Hermitian

/-!
# The purified random oracle

A uniformly random table `T : (x : X) → V x` is purified by one register per address, of dimension
`|V x|`, each in the uniform superposition `|+⟩ = |V x|^{-1/2} ∑ v, |v⟩` (`plus`). Next to a device
in the state `ψ`, the purified state is `ψ ⊗ |+⟩^X` (`allPlus`), a vector of the space of
`Cslib.Quantum.TableRegister`. A device operator `K T` that depends on the table becomes the
controlled operator `ctrl K = ∑ T, K T ⊗ |T⟩⟨T|`.

**Purification.** For every score `f` on tables,
`𝔼_T f T ‖K T ψ‖² = ∑ T, f T ‖(ctrl K (ψ ⊗ |+⟩^X))(·, T)‖²`
(`expect_norm_sq_eq_sum_slice_ctrl_allPlus`), and for a nonnegative score this is the squared norm
`‖√F · ctrl K (ψ ⊗ |+⟩^X)‖²` with `√F` the diagonal score operator (`scoreOp`,
`expect_norm_sq_eq_norm_sq_scoreOp_mul_ctrl_allPlus`). So a statistical statement about a
uniformly random table is a statement about one vector, as in [Zhandry][Zhandry2019].

**The tests at an address.** `E x` projects the register `x` onto `|+⟩`, and `R x = 1 - E x` onto
its orthogonal complement. They are self-adjoint projectors, they commute across addresses and with
every operator on the device, and `E x` commutes with the value projectors of other registers. The
purified state passes every test: `R x (ψ ⊗ |+⟩^X) = 0` (`R_allPlus`). The two tests split the
squared norm of every vector (`norm_sq_E_apply_add_norm_sq_R_apply`).

## Main definitions

* `Cslib.Quantum.PurifiedOracle.plus`: the uniform unit vector `|+⟩` on `V x`.
* `Cslib.Quantum.PurifiedOracle.plusProj`: the projector `|+⟩⟨+|` on `V x`.
* `Cslib.Quantum.PurifiedOracle.E`, `Cslib.Quantum.PurifiedOracle.R`: `|+⟩⟨+|` on the register `x`,
  and its complement.
* `Cslib.Quantum.PurifiedOracle.allPlus`: the purified state `ψ ⊗ |+⟩^X`.
* `Cslib.Quantum.PurifiedOracle.scoreOp`: the diagonal operator `√F = ∑ T, √(f T) · 1 ⊗ |T⟩⟨T|`.

## Main results

* `Cslib.Quantum.PurifiedOracle.expect_norm_sq_eq_sum_slice_ctrl_allPlus`: the purification
  identity.
* `Cslib.Quantum.PurifiedOracle.expect_norm_sq_eq_norm_sq_scoreOp_mul_ctrl_allPlus`: its score
  form.
* `Cslib.Quantum.PurifiedOracle.E_mul_self`, `Cslib.Quantum.PurifiedOracle.R_mul_self`,
  `Cslib.Quantum.PurifiedOracle.isHermitian_E`, `Cslib.Quantum.PurifiedOracle.isHermitian_R`: the
  tests are self-adjoint projectors.
* `Cslib.Quantum.PurifiedOracle.E_commute_E`, `Cslib.Quantum.PurifiedOracle.E_commute_onDevice`,
  `Cslib.Quantum.PurifiedOracle.E_commute_valueProj`: their commutation relations, and the same
  for `R`.
* `Cslib.Quantum.PurifiedOracle.E_allPlus`, `Cslib.Quantum.PurifiedOracle.R_allPlus`: the purified
  state passes every test.
* `Cslib.Quantum.PurifiedOracle.norm_sq_E_apply_add_norm_sq_R_apply`,
  `Cslib.Quantum.PurifiedOracle.norm_sq_E_apply_le`: `E x` and `R x` split the squared norm.

## References

* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019]
-/

@[expose] public section

namespace Cslib.Quantum.PurifiedOracle

open Matrix Finset Function TableRegister
open scoped Kronecker

variable {X : Type*} {V : X → Type*} {D : Type*}

/-! ### The uniform vector on one register -/

section Plus

variable [∀ x, Fintype (V x)]

variable (V) in
/-- The **uniform unit vector** `|+⟩ = |V x|^{-1/2} ∑ v, |v⟩` on the register `x`. -/
noncomputable def plus (x : X) : EuclideanSpace ℂ (V x) :=
  WithLp.toLp 2 fun _ => (((√(Fintype.card (V x) : ℝ))⁻¹ : ℝ) : ℂ)

@[simp] theorem plus_apply (x : X) (v : V x) :
    (plus V x).ofLp v = (((√(Fintype.card (V x) : ℝ))⁻¹ : ℝ) : ℂ) :=
  rfl

variable (V) in
/-- The **projector** `|+⟩⟨+|` on the register `x`: every entry is `1 / |V x|`. -/
noncomputable def plusProj (x : X) : Matrix (V x) (V x) ℂ :=
  Matrix.of fun _ _ => (Fintype.card (V x) : ℂ)⁻¹

theorem plusProj_apply (x : X) (v w : V x) : plusProj V x v w = (Fintype.card (V x) : ℂ)⁻¹ :=
  rfl

/-- `plusProj V x` is the outer product `|+⟩⟨+|`. -/
theorem plusProj_eq_vecMulVec (x : X) :
    plusProj V x = vecMulVec (plus V x).ofLp (star (plus V x).ofLp) := by
  ext v w
  simp only [plusProj_apply, vecMulVec_apply, plus_apply, Pi.star_apply]
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_inv, Complex.ofReal_natCast]

theorem conjTranspose_plusProj (x : X) : (plusProj V x)ᴴ = plusProj V x := by
  ext v w
  simp [plusProj_apply]

variable [∀ x, Nonempty (V x)]

private theorem card_pos (x : X) : (0 : ℝ) < Fintype.card (V x) := by
  exact_mod_cast Fintype.card_pos

private theorem card_ne_zero_complex (x : X) : (Fintype.card (V x) : ℂ) ≠ 0 := by
  exact_mod_cast (Fintype.card_pos (α := V x)).ne'

/-- `|+⟩` is a unit vector. -/
theorem norm_plus (x : X) : ‖plus V x‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [plus_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, inv_pow, Real.sq_sqrt (card_pos x).le]
  rw [mul_inv_cancel₀ (card_pos x).ne', Real.sqrt_one]

theorem plusProj_mul_self (x : X) : plusProj V x * plusProj V x = plusProj V x := by
  ext v w
  simp only [Matrix.mul_apply, plusProj_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (card_ne_zero_complex x), one_mul]

end Plus

/-! ### The tests at an address -/

section Tests

variable [Fintype X] [DecidableEq X] [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)]
  [DecidableEq D]

variable (V D) in
/-- The test `E x = |+⟩⟨+|` on the register `x`. -/
noncomputable def E (x : X) : Matrix (D × Table V) (D × Table V) ℂ :=
  onRegister x (plusProj V x)

variable (V D) in
/-- The complementary test `R x = 1 - E x`. -/
noncomputable def R (x : X) : Matrix (D × Table V) (D × Table V) ℂ :=
  1 - E V D x

theorem E_add_R (x : X) : E V D x + R V D x = 1 := by
  rw [R, add_sub_cancel]

theorem isHermitian_E (x : X) : (E V D x).IsHermitian := by
  rw [IsHermitian, E, conjTranspose_onRegister, conjTranspose_plusProj]

theorem isHermitian_R (x : X) : (R V D x).IsHermitian := by
  rw [IsHermitian, R, conjTranspose_sub, conjTranspose_one, (isHermitian_E x).eq]

variable [Fintype D]

theorem E_mulVec (x : X) (φ : D × Table V → ℂ) (d : D) (T : Table V) :
    (E V D x *ᵥ φ) (d, T) = (Fintype.card (V x) : ℂ)⁻¹ * ∑ v, φ (d, update T x v) := by
  rw [E, onRegister_mulVec, Finset.mul_sum]
  rfl

theorem E_toEuclideanLin_apply (x : X) (φ : EuclideanSpace ℂ (D × Table V)) (d : D)
    (T : Table V) :
    ((E V D x).toEuclideanLin φ).ofLp (d, T) =
      (Fintype.card (V x) : ℂ)⁻¹ * ∑ v, φ.ofLp (d, update T x v) := by
  rw [Matrix.ofLp_toLpLin, E_mulVec]

/-! #### Commutation -/

/-- A matrix that commutes with `E x` commutes with `R x`. -/
private theorem commute_R_of_commute_E {x : X} {A : Matrix (D × Table V) (D × Table V) ℂ}
    (h : Commute (E V D x) A) : Commute (R V D x) A :=
  (Commute.one_left A).sub_left h

/-- **The tests at different addresses commute.** -/
theorem E_commute_E {x y : X} (hxy : x ≠ y) : Commute (E V D x) (E V D y) :=
  onRegister_commute hxy _ _

theorem E_commute_R {x y : X} (hxy : x ≠ y) : Commute (E V D x) (R V D y) :=
  (commute_R_of_commute_E (E_commute_E hxy).symm).symm

theorem R_commute_R {x y : X} (hxy : x ≠ y) : Commute (R V D x) (R V D y) :=
  commute_R_of_commute_E (E_commute_R hxy)

/-- **The tests commute with every operator on the device.** -/
theorem E_commute_onDevice (x : X) (G : Matrix D D ℂ) : Commute (E V D x) (onDevice G) :=
  onRegister_commute_onDevice x _ G

theorem R_commute_onDevice (x : X) (G : Matrix D D ℂ) : Commute (R V D x) (onDevice G) :=
  commute_R_of_commute_E (E_commute_onDevice x G)

/-- **`E x` commutes with the value projectors of the other registers.** -/
theorem E_commute_valueProj {x y : X} (hxy : x ≠ y) (v : V y) :
    Commute (E V D x) (valueProj y v) :=
  (valueProj_commute_onRegister hxy.symm v _).symm

theorem R_commute_valueProj {x y : X} (hxy : x ≠ y) (v : V y) :
    Commute (R V D x) (valueProj y v) :=
  commute_R_of_commute_E (E_commute_valueProj hxy v)

/-- The tests at `x` commute with a controlled operator that does not look at `x`. -/
theorem E_commute_ctrl {K : Table V → Matrix D D ℂ} (x : X)
    (hK : ∀ T T' : Table V, (∀ z, z ≠ x → T z = T' z) → K T = K T') :
    Commute (E V D x) (ctrl K) :=
  (ctrl_commute_onRegister x hK _).symm

theorem R_commute_ctrl {K : Table V → Matrix D D ℂ} (x : X)
    (hK : ∀ T T' : Table V, (∀ z, z ≠ x → T z = T' z) → K T = K T') :
    Commute (R V D x) (ctrl K) :=
  commute_R_of_commute_E (E_commute_ctrl x hK)

/-! #### Projectors -/

variable [∀ x, Nonempty (V x)]

theorem E_mul_self (x : X) : E V D x * E V D x = E V D x := by
  rw [E, onRegister_mul, plusProj_mul_self]

theorem R_mul_self (x : X) : R V D x * R V D x = R V D x := by
  rw [R, sub_mul, mul_sub, mul_sub, E_mul_self, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    sub_self, sub_zero]

theorem E_mul_R (x : X) : E V D x * R V D x = 0 := by
  rw [R, mul_sub, Matrix.mul_one, E_mul_self, sub_self]

theorem R_mul_E (x : X) : R V D x * E V D x = 0 := by
  rw [R, sub_mul, Matrix.one_mul, E_mul_self, sub_self]

theorem isIdempotentElem_E (x : X) : IsIdempotentElem (E V D x) :=
  E_mul_self x

theorem isIdempotentElem_R (x : X) : IsIdempotentElem (R V D x) :=
  R_mul_self x

/-! #### Norms -/

/-- **`E x` and `R x` split the squared norm.** -/
theorem norm_sq_E_apply_add_norm_sq_R_apply (x : X) (φ : EuclideanSpace ℂ (D × Table V)) :
    ‖(E V D x).toEuclideanLin φ‖ ^ 2 + ‖(R V D x).toEuclideanLin φ‖ ^ 2 = ‖φ‖ ^ 2 := by
  have hsum : (E V D x).toEuclideanLin φ + (R V D x).toEuclideanLin φ = φ := by
    rw [← LinearMap.add_apply, ← map_add, E_add_R, Matrix.toLpLin_one, LinearMap.id_apply]
  have horth : inner ℂ ((E V D x).toEuclideanLin φ) ((R V D x).toEuclideanLin φ) = 0 := by
    rw [(isSymmetric_toEuclideanLin_iff.2 (isHermitian_E x)) φ, ← toEuclideanLin_mul_apply,
      E_mul_R, map_zero, LinearMap.zero_apply, inner_zero_right]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [hsum] at h
  rw [sq, sq, sq, h]

/-- The test `E x` is a contraction. -/
theorem norm_sq_E_apply_le (x : X) (φ : EuclideanSpace ℂ (D × Table V)) :
    ‖(E V D x).toEuclideanLin φ‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
  rw [← norm_sq_E_apply_add_norm_sq_R_apply x φ]
  exact le_add_of_nonneg_right (sq_nonneg _)

end Tests

/-! ### The purified state -/

section AllPlus

variable [Fintype X] [∀ x, Fintype (V x)]

/-- The **purified state** `ψ ⊗ |+⟩^X`, with amplitude `ψ d · ∏ x, ⟨T x|+⟩` at `(d, T)`. -/
noncomputable def allPlus (ψ : EuclideanSpace ℂ D) : EuclideanSpace ℂ (D × Table V) :=
  WithLp.toLp 2 fun p => ψ.ofLp p.1 * ∏ x, (plus V x).ofLp (p.2 x)

theorem allPlus_apply (ψ : EuclideanSpace ℂ D) (d : D) (T : Table V) :
    (allPlus ψ).ofLp (d, T) = ψ.ofLp d * ∏ x, (plus V x).ofLp (T x) :=
  rfl

variable [DecidableEq X] [∀ x, Nonempty (V x)]

/-- Every amplitude of `|+⟩^X` is `|Table|^{-1/2}`. -/
theorem prod_plus_apply (T : Table V) :
    ∏ x, (plus V x).ofLp (T x) = (((√(Fintype.card (Table V) : ℝ))⁻¹ : ℝ) : ℂ) := by
  simp only [plus_apply, ← Complex.ofReal_prod, Fintype.card_pi, Nat.cast_prod,
    Finset.prod_inv_distrib]
  rw [Real.sqrt_prod _ fun x _ => (card_pos x).le]

/-- The purified state at `(d, T)`: `ψ d · |Table|^{-1/2}`, the same for every table. -/
theorem allPlus_apply' (ψ : EuclideanSpace ℂ D) (d : D) (T : Table V) :
    (allPlus ψ).ofLp (d, T) = ψ.ofLp d * (((√(Fintype.card (Table V) : ℝ))⁻¹ : ℝ) : ℂ) := by
  rw [allPlus_apply, prod_plus_apply]

theorem slice_allPlus (ψ : EuclideanSpace ℂ D) (T : Table V) :
    slice (allPlus ψ) T = (((√(Fintype.card (Table V) : ℝ))⁻¹ : ℝ) : ℂ) • ψ := by
  ext d
  rw [slice_apply, allPlus_apply', PiLp.smul_apply, smul_eq_mul, mul_comm]

private theorem card_table_pos : (0 : ℝ) < Fintype.card (Table V) := by
  exact_mod_cast Fintype.card_pos

/-- Scaling by `|Table|^{-1/2}` divides the squared norm by `|Table|`. -/
private theorem norm_sq_smul_inv_sqrt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (u : F) :
    ‖(((√(Fintype.card (Table V) : ℝ))⁻¹ : ℝ) : ℂ) • u‖ ^ 2 =
      (Fintype.card (Table V) : ℝ)⁻¹ * ‖u‖ ^ 2 := by
  rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt card_table_pos.le]

/-- The purified state has the norm of `ψ`. -/
theorem norm_allPlus [Fintype D] (ψ : EuclideanSpace ℂ D) : ‖allPlus (V := V) ψ‖ = ‖ψ‖ := by
  have h : ‖allPlus (V := V) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [norm_sq_eq_sum_slice]
    simp only [slice_allPlus, norm_sq_smul_inv_sqrt]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ card_table_pos.ne', one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

variable [∀ x, DecidableEq (V x)] [Fintype D] [DecidableEq D]

/-- **The purification identity**: for a device operator `K T` that depends on the table and a
score `f`, `𝔼_T f T ‖K T ψ‖² = ∑ T, f T ‖(ctrl K (ψ ⊗ |+⟩^X))(·, T)‖²`. -/
theorem expect_norm_sq_eq_sum_slice_ctrl_allPlus (K : Table V → Matrix D D ℂ)
    (f : Table V → ℝ) (ψ : EuclideanSpace ℂ D) :
    (Fintype.card (Table V) : ℝ)⁻¹ * ∑ T, f T * ‖(K T).toEuclideanLin ψ‖ ^ 2 =
      ∑ T, f T * ‖slice ((ctrl K).toEuclideanLin (allPlus ψ)) T‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [slice_ctrl, slice_allPlus, map_smul, norm_sq_smul_inv_sqrt]
  ring

/-- **The purified state passes the test `E x`.** -/
theorem E_allPlus (x : X) (ψ : EuclideanSpace ℂ D) :
    (E V D x).toEuclideanLin (allPlus ψ) = allPlus ψ := by
  ext ⟨d, T⟩
  rw [E_toEuclideanLin_apply]
  simp only [allPlus_apply', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (card_ne_zero_complex x), one_mul]

/-- **The purified state fails no test**: `R x (ψ ⊗ |+⟩^X) = 0`. -/
theorem R_allPlus (x : X) (ψ : EuclideanSpace ℂ D) :
    (R V D x).toEuclideanLin (allPlus ψ) = 0 := by
  rw [R, map_sub, LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply, E_allPlus,
    sub_self]

end AllPlus

/-! ### The score operator -/

section Score

variable [Fintype X] [DecidableEq X] [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)]
  [Fintype D] [DecidableEq D]

/-- The **score operator** `√F = ∑ T, √(f T) · 1 ⊗ |T⟩⟨T|` of a score on tables. -/
noncomputable def scoreOp (f : Table V → ℝ) : Matrix (D × Table V) (D × Table V) ℂ :=
  ctrl fun T => ((√(f T) : ℝ) : ℂ) • (1 : Matrix D D ℂ)

/-- For a nonnegative score, `‖√F φ‖² = ∑ T, f T ‖φ(·, T)‖²`. -/
theorem norm_sq_scoreOp (f : Table V → ℝ) (hf : ∀ T, 0 ≤ f T)
    (φ : EuclideanSpace ℂ (D × Table V)) :
    ‖(scoreOp f).toEuclideanLin φ‖ ^ 2 = ∑ T, f T * ‖slice φ T‖ ^ 2 := by
  rw [norm_sq_eq_sum_slice]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [scoreOp, slice_ctrl, map_smul, Matrix.toLpLin_one, LinearMap.smul_apply,
    LinearMap.id_apply, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (hf T)]

/-- **The purification identity, score form**: for a nonnegative score,
`𝔼_T f T ‖K T ψ‖² = ‖√F · ctrl K · (ψ ⊗ |+⟩^X)‖²`. -/
theorem expect_norm_sq_eq_norm_sq_scoreOp_mul_ctrl_allPlus [∀ x, Nonempty (V x)]
    (K : Table V → Matrix D D ℂ) (f : Table V → ℝ) (hf : ∀ T, 0 ≤ f T)
    (ψ : EuclideanSpace ℂ D) :
    (Fintype.card (Table V) : ℝ)⁻¹ * ∑ T, f T * ‖(K T).toEuclideanLin ψ‖ ^ 2 =
      ‖(scoreOp f * ctrl K).toEuclideanLin (allPlus ψ)‖ ^ 2 := by
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, norm_sq_scoreOp f hf,
    expect_norm_sq_eq_sum_slice_ctrl_allPlus]

end Score

end Cslib.Quantum.PurifiedOracle
