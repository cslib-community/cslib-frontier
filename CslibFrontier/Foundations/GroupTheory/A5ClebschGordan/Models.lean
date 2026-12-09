/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.IcosahedralRep
public import CslibFrontier.Foundations.GroupTheory.SL2F4
public import CslibFrontier.Foundations.GroupTheory.SL2F4Fourier
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact `ℚ(φ)` models of all five `A₅` irreps and sparse Clebsch–Gordan basis

Supporting algebraic models and sparse `4 × 4` `ℤ[φ]` intertwining bases for the explicit
`A₅` Clebsch–Gordan decomposition `ρ₄ ⊗ ρ₄ ≅ 1 ⊕ ρ₃ ⊕ ρ₃' ⊕ ρ₄ ⊕ ρ₅` proved in
`CslibFrontier.Foundations.GroupTheory.A5ClebschGordan`.

* **Section 1:** Arithmetic of `Cslib.QPhi = QuadraticAlgebra ℚ 1 1` (`sqrt5`, `galoisConj`,
  `not_isSquare_three_qphi`), `alternatingGroup_induction`, `frob`, `kron4`, `tensorSq4`,
  and `packCols4`.
* **Section 2:** Exact `ℚ(φ)` models of the nontrivial `A₅` irreps (`icosahedralRepQPhi`,
  `icosahedralGalRepQPhi`, `orthRep4A4QPhi`, `stdPermRep4QPhi`, `unitRep4QPhi`,
  `symTracelessRep5QPhi`, `orthRep5QPhi`) and their exact basis transitions.
* **Section 3:** Sparse `4 × 4` `ℤ[φ]` intertwining bases `cgBasis1`, `cgBasis3`, `cgBasis3p`,
  `cgBasis4`, `cgBasis5SL`, exact Frobenius Gram matrices, and `A₅`-equivariance on all 5 blocks.
-/

public section

namespace Cslib.A5CG

open Equiv Equiv.Perm Matrix Finset
open scoped QuadraticAlgebra

/-! ### Section 1: Arithmetic of `ℚ(φ) = QuadraticAlgebra ℚ 1 1` -/

/-- Index type for the five irreducible representations of `A₅`. -/
inductive A5Irrep : Type
  | triv
  | rho3
  | rho3p
  | rho4
  | rho5
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance for `A5Irrep`. -/
instance : Fintype A5Irrep :=
  Fintype.ofEquiv (Fin 5)
    { toFun
        | ⟨0, _⟩ => .triv
        | ⟨1, _⟩ => .rho3
        | ⟨2, _⟩ => .rho3p
        | ⟨3, _⟩ => .rho4
        | ⟨4, _⟩ => .rho5
      invFun
        | .triv => 0
        | .rho3 => 1
        | .rho3p => 2
        | .rho4 => 3
        | .rho5 => 4
      left_inv i := by fin_cases i <;> rfl
      right_inv x := by cases x <;> rfl }

/-- Dimension of each irreducible representation of `A₅`. -/
@[expose] def A5Irrep.dim : A5Irrep → ℕ
  | .triv => 1
  | .rho3 => 3
  | .rho3p => 3
  | .rho4 => 4
  | .rho5 => 5

/-- Canonical square root of `5` in `ℚ(φ)`: `sqrt5 = 2ω - 1`. -/
@[expose] def sqrt5 : QPhi := ⟨-1, 2⟩

/-- `sqrt5 ^ 2 = 5` in `ℚ(φ)`. -/
theorem sqrt5_sq : sqrt5 ^ 2 = (5 : QPhi) := by
  rw [sq]
  apply QuadraticAlgebra.ext <;> (simp only [sqrt5, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; norm_num)

/-- Nontrivial Galois automorphism `ω ↦ 1 - ω` of `ℚ(φ)` over `ℚ`. -/
@[expose] def galoisConj : QPhi →+* QPhi where
  toFun z := ⟨z.re + z.im, -z.im⟩
  map_one' := QuadraticAlgebra.ext
    (by simp only [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, add_zero])
    (by simp only [QuadraticAlgebra.im_one, neg_zero])
  map_mul' x y := QuadraticAlgebra.ext
    (by simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; ring)
    (by simp only [QuadraticAlgebra.im_mul]; ring)
  map_zero' := QuadraticAlgebra.ext
    (by simp only [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, add_zero])
    (by simp only [QuadraticAlgebra.im_zero, neg_zero])
  map_add' x y := QuadraticAlgebra.ext
    (by simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; ring)
    (by simp only [QuadraticAlgebra.im_add]; ring)

/-- `galoisConj` is an involution. -/
theorem galoisConj_invol (z : QPhi) : galoisConj (galoisConj z) = z :=
  QuadraticAlgebra.ext (by change (z.re + z.im) + -z.im = z.re; ring)
    (by change -(-z.im) = z.im; ring)

/-- An element of `ℚ(φ)` is fixed by `galoisConj` iff its `ω`-coordinate vanishes. -/
theorem galoisConj_eq_self_iff (z : QPhi) : galoisConj z = z ↔ z.im = 0 := by
  constructor
  · intro h
    have him : -z.im = z.im := congrArg QuadraticAlgebra.im h
    linarith
  · intro h
    exact QuadraticAlgebra.ext (by change z.re + z.im = z.re; linarith)
      (by change -z.im = z.im; linarith)

/-- `galoisConj` fixes rational scalars `q : ℚ`. -/
theorem galoisConj_ratCast (q : ℚ) : galoisConj (q : QPhi) = (q : QPhi) := by
  rw [galoisConj_eq_self_iff]
  rfl

/-- `galoisConj` negates `sqrt5`. -/
theorem galoisConj_sqrt5 : galoisConj sqrt5 = -sqrt5 :=
  QuadraticAlgebra.ext (by norm_num [galoisConj, sqrt5]) (by norm_num [galoisConj, sqrt5])

/-- Helper: `k * q^2 ≠ 3` in `ℚ` when `k ∈ {1, 5}` (mod-3 descent on coprime `num`/`den`). -/
private theorem rat_sq_ne_three_div {k : ℕ} (hk : k % 3 ≠ 0) (q : ℚ) :
    (k : ℚ) * q ^ 2 ≠ 3 := by
  intro h
  have hden_pos : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.pos
  have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  rw [hq] at h
  have hmul : (k : ℚ) * (q.num : ℚ) ^ 2 = 3 * (q.den : ℚ) ^ 2 := by
    field_simp at h ⊢; linarith
  have hint : (k : ℤ) * q.num ^ 2 = 3 * (q.den : ℤ) ^ 2 := by exact_mod_cast hmul
  have hnat : k * q.num.natAbs ^ 2 = 3 * q.den ^ 2 := by
    zify; rw [sq_abs]; exact hint
  have h3_dvd_lhs : 3 ∣ k * q.num.natAbs ^ 2 := ⟨q.den ^ 2, hnat⟩
  have hp3 : Nat.Prime 3 := by decide
  have h3_ndvd_k : ¬ 3 ∣ k := fun ⟨m, hm⟩ => hk (by omega)
  have h3_dvd_num : 3 ∣ q.num.natAbs :=
    hp3.dvd_of_dvd_pow ((hp3.dvd_mul.mp h3_dvd_lhs).resolve_left h3_ndvd_k)
  rcases h3_dvd_num with ⟨m, hm⟩
  have h3_dvd_den_sq : 3 ∣ q.den ^ 2 := ⟨k * m ^ 2, by rw [hm] at hnat; linarith⟩
  have h3_dvd_den : 3 ∣ q.den := hp3.dvd_of_dvd_pow h3_dvd_den_sq
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have h3_dvd_one : 3 ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd ⟨m, hm⟩ h3_dvd_den
  omega

/-- `3` is not a square in `ℚ(φ)` (explaining why `ρ_{4,a4} ⊗ ρ_{4,a4} → ρ_{4,a4}` cannot be
orthonormal over `ℚ(φ)` without twisting to the `c = 3` similitude class `unitRep4QPhi`). -/
theorem not_isSquare_three_qphi : ¬ IsSquare (3 : QPhi) := by
  rintro ⟨z, hz⟩
  have hre : z.re ^ 2 + z.im ^ 2 = 3 := by
    have := congrArg QuadraticAlgebra.re hz.symm
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_ofNat] at this
    linarith
  have him : z.im * (2 * z.re + z.im) = 0 := by
    have := congrArg QuadraticAlgebra.im hz.symm
    simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_ofNat] at this
    linarith
  rcases mul_eq_zero.mp him with h0 | h1
  · rw [h0] at hre
    exact rat_sq_ne_three_div (k := 1) (by decide) z.re (by push_cast; linarith)
  · have hb : z.im = -2 * z.re := by linarith
    rw [hb] at hre
    exact rat_sq_ne_three_div (k := 5) (by decide) z.re (by push_cast; linarith)

/-- `(1 / 2 : QPhi) * 2 = 1`. -/
theorem qphi_half_mul_two : (⟨1 / 2, 0⟩ : QPhi) * 2 = 1 :=
  QuadraticAlgebra.ext (by norm_num [QuadraticAlgebra.re_mul])
    (by norm_num [QuadraticAlgebra.im_mul])

/-- `(1 / 3 : QPhi) * 3 = 1`. -/
theorem qphi_third_mul_three : (⟨1 / 3, 0⟩ : QPhi) * 3 = 1 :=
  QuadraticAlgebra.ext (by norm_num [QuadraticAlgebra.re_mul])
    (by norm_num [QuadraticAlgebra.im_mul])

/-- `(1 / 6 : QPhi) * 6 = 1`. -/
theorem qphi_sixth_mul_six : (⟨1 / 6, 0⟩ : QPhi) * 6 = 1 :=
  QuadraticAlgebra.ext (by norm_num [QuadraticAlgebra.re_mul])
    (by norm_num [QuadraticAlgebra.im_mul])

/-- Every element of `QPhi` with nonzero norm is cancellative (used for Schur steps). -/
theorem qphi_ne_zero_mul_cancel {a z : QPhi}
    (hnorm : a.re ^ 2 + a.re * a.im - a.im ^ 2 ≠ 0) (hz : a * z = 0) : z = 0 := by
  have hbar : galoisConj a * a =
      ⟨a.re ^ 2 + a.re * a.im - a.im ^ 2, 0⟩ := by
    apply QuadraticAlgebra.ext <;>
      (simp only [galoisConj, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; ring)
  have h0 : galoisConj a * a * z = 0 := by rw [mul_assoc, hz, mul_zero]
  rw [hbar] at h0
  have hre : (a.re ^ 2 + a.re * a.im - a.im ^ 2) * z.re = 0 := by
    have := congrArg QuadraticAlgebra.re h0
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_zero] at this
    linarith
  have him : (a.re ^ 2 + a.re * a.im - a.im ^ 2) * z.im = 0 := by
    have := congrArg QuadraticAlgebra.im h0
    simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_zero] at this
    linarith
  exact QuadraticAlgebra.ext ((mul_eq_zero.mp hre).resolve_left hnorm)
    ((mul_eq_zero.mp him).resolve_left hnorm)

/-- Helper: `z = -z` in `ℚ(φ)` implies `z = 0`. -/
theorem qphi_eq_zero_of_eq_neg {z : QPhi} (h : z = -z) : z = 0 := by
  apply QuadraticAlgebra.ext
  · have hr := congrArg QuadraticAlgebra.re h
    simp only [QuadraticAlgebra.re_neg] at hr
    simp only [QuadraticAlgebra.re_zero]; linarith
  · have hi := congrArg QuadraticAlgebra.im h
    simp only [QuadraticAlgebra.im_neg] at hi
    simp only [QuadraticAlgebra.im_zero]; linarith

/-- Explicit generator induction principle on `alternatingGroup (Fin 5)` using
`p2Alt`, `p3Alt`, `p5Alt`. -/
theorem alternatingGroup_induction {P : alternatingGroup (Fin 5) → Prop}
    (h1 : P 1) (hmul : ∀ a b, P a → P b → P (a * b)) (hinv : ∀ a, P a → P a⁻¹)
    (hp2 : P p2Alt) (hp3 : P p3Alt) (hp5 : P p5Alt) (g : alternatingGroup (Fin 5)) : P g := by
  let H : Subgroup (alternatingGroup (Fin 5)) :=
    { carrier := {x | P x}, one_mem' := h1, mul_mem' := hmul _ _, inv_mem' := hinv _ }
  have hle : Subgroup.closure ({p2Alt, p3Alt, p5Alt} : Set (alternatingGroup (Fin 5))) ≤ H := by
    rw [Subgroup.closure_le]
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact hp2
    · exact hp3
    · exact hp5
  rw [closure_p2Alt_p3Alt_p5Alt] at hle
  exact hle (Subgroup.mem_top g)

/-- Conjugation-equivariance between two group homomorphisms into invertible matrices holds on all
of `A₅` once verified on `p2Alt`, `p3Alt`, `p5Alt`. -/
theorem intertwines_of_gens {R : Type*} [CommRing R] {m n : ℕ}
    (ρ₁ : alternatingGroup (Fin 5) →* Matrix.GeneralLinearGroup (Fin m) R)
    (ρ₂ : alternatingGroup (Fin 5) →* Matrix.GeneralLinearGroup (Fin n) R)
    (C : Matrix (Fin m) (Fin n) R)
    (hp2 : (ρ₁ p2Alt).val * C = C * (ρ₂ p2Alt).val)
    (hp3 : (ρ₁ p3Alt).val * C = C * (ρ₂ p3Alt).val)
    (hp5 : (ρ₁ p5Alt).val * C = C * (ρ₂ p5Alt).val)
    (g : alternatingGroup (Fin 5)) :
    (ρ₁ g).val * C = C * (ρ₂ g).val := by
  refine alternatingGroup_induction (P := fun x => (ρ₁ x).val * C = C * (ρ₂ x).val)
    ?_ ?_ ?_ hp2 hp3 hp5 g
  · simp only [map_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]
  · intro a b ha hb
    simp only [map_mul, Units.val_mul]
    calc (ρ₁ a).val * (ρ₁ b).val * C = (ρ₁ a).val * ((ρ₁ b).val * C) := Matrix.mul_assoc _ _ _
      _ = (ρ₁ a).val * (C * (ρ₂ b).val) := by rw [hb]
      _ = ((ρ₁ a).val * C) * (ρ₂ b).val := (Matrix.mul_assoc _ _ _).symm
      _ = C * (ρ₂ a).val * (ρ₂ b).val := by rw [ha]
      _ = C * ((ρ₂ a).val * (ρ₂ b).val) := Matrix.mul_assoc _ _ _
  · intro a ha
    have h1l : (ρ₁ a⁻¹).val * (ρ₁ a).val = 1 := by
      have := congrArg Units.val (map_mul ρ₁ a⁻¹ a)
      simpa only [inv_mul_cancel, map_one, Units.val_one, Units.val_mul] using this.symm
    have h2r : (ρ₂ a).val * (ρ₂ a⁻¹).val = 1 := by
      have := congrArg Units.val (map_mul ρ₂ a a⁻¹)
      simpa only [mul_inv_cancel, map_one, Units.val_one, Units.val_mul] using this.symm
    calc (ρ₁ a⁻¹).val * C = (ρ₁ a⁻¹).val * C * ((ρ₂ a).val * (ρ₂ a⁻¹).val) := by
            rw [h2r, Matrix.mul_one]
      _ = (ρ₁ a⁻¹).val * (C * (ρ₂ a).val) * (ρ₂ a⁻¹).val := by simp only [Matrix.mul_assoc]
      _ = (ρ₁ a⁻¹).val * ((ρ₁ a).val * C) * (ρ₂ a⁻¹).val := by rw [← ha]
      _ = ((ρ₁ a⁻¹).val * (ρ₁ a).val) * C * (ρ₂ a⁻¹).val := by simp only [Matrix.mul_assoc]
      _ = C * (ρ₂ a⁻¹).val := by rw [h1l, Matrix.one_mul]

/-- Frobenius inner product `trace (Xᵀ * Y)` on `d × d` matrices. -/
@[expose] def frob {R : Type*} [CommRing R] {d : ℕ}
    (X Y : Matrix (Fin d) (Fin d) R) : R :=
  (Xᵀ * Y).trace

/-- Any symmetric matrix is Frobenius-orthogonal to any skew-symmetric matrix (when `2` is
cancellative). -/
theorem frob_sym_skew {d : ℕ} {X Y : Matrix (Fin d) (Fin d) QPhi}
    (hX : Xᵀ = X) (hY : Yᵀ = -Y) : frob X Y = 0 := by
  have h : frob X Y = -frob X Y := by
    calc frob X Y = (Xᵀ * Y).trace := rfl
      _ = ((Xᵀ * Y)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (Yᵀ * X).trace := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = ((-Y) * Xᵀ).trace := by rw [hY, hX]
      _ = -(Y * Xᵀ).trace := by rw [Matrix.neg_mul, Matrix.trace_neg]
      _ = -(Xᵀ * Y).trace := by rw [Matrix.trace_mul_comm]
  exact qphi_eq_zero_of_eq_neg h

/-- Equivalence `Fin 4 × Fin 4 ≃ Fin 16` used to index `16 × 16` tensor-product matrices. -/
@[expose] def idx16 : Fin 4 × Fin 4 ≃ Fin 16 := finProdFinEquiv

/-- Kronecker product `A ⊗ B` indexed on `Fin 16` via `idx16`. -/
@[expose] def kron4 {R : Type*} [Mul R]
    (A B : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 16) (Fin 16) R :=
  Matrix.reindex idx16 idx16 (Matrix.kroneckerMap (· * ·) A B)

/-- `kron4 1 1 = 1`. -/
theorem kron4_one {R : Type*} [CommRing R] :
    kron4 (1 : Matrix (Fin 4) (Fin 4) R) 1 = 1 := by
  refine Matrix.ext fun r c => ?_
  simp only [kron4, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  have heq : idx16.symm r = idx16.symm c ↔ r = c := idx16.symm.injective.eq_iff
  by_cases hrc : r = c
  · subst hrc; simp only [↓reduceIte, mul_one]
  · have hne : ¬ ((idx16.symm r).1 = (idx16.symm c).1 ∧ (idx16.symm r).2 = (idx16.symm c).2) :=
      fun ⟨h1, h2⟩ => hrc (heq.mp (Prod.ext h1 h2))
    simp only [hrc, ↓reduceIte]
    by_cases h1 : (idx16.symm r).1 = (idx16.symm c).1
    · have h2 : (idx16.symm r).2 ≠ (idx16.symm c).2 := fun h2 => hne ⟨h1, h2⟩
      simp only [h1, h2, ↓reduceIte, mul_zero]
    · simp only [h1, ↓reduceIte, zero_mul]

/-- Mixed-product property `kron4 (A₁ * A₂) (B₁ * B₂) = kron4 A₁ B₁ * kron4 A₂ B₂`. -/
theorem kron4_mul {R : Type*} [CommRing R]
    (A₁ A₂ B₁ B₂ : Matrix (Fin 4) (Fin 4) R) :
    kron4 (A₁ * A₂) (B₁ * B₂) = kron4 A₁ B₁ * kron4 A₂ B₂ := by
  refine Matrix.ext fun r c => ?_
  simp only [kron4, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply]
  rw [← Equiv.sum_comp idx16]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Left scalar linearity of `kron4`. -/
theorem kron4_smul_left {R : Type*} [CommRing R] (c : R)
    (A B : Matrix (Fin 4) (Fin 4) R) : kron4 (c • A) B = c • kron4 A B := by
  refine Matrix.ext fun r k => ?_
  simp only [kron4, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- Right scalar linearity of `kron4`. -/
theorem kron4_smul_right {R : Type*} [CommRing R] (c : R)
    (A B : Matrix (Fin 4) (Fin 4) R) : kron4 A (c • B) = c • kron4 A B := by
  refine Matrix.ext fun r k => ?_
  simp only [kron4, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

/-- Lift a `GL₄` representation `ρ` to its `GL₁₆` tensor square `ρ ⊗ ρ`. -/
@[expose] def tensorSq4 {R : Type*} [CommRing R] {G : Type*} [Group G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 4) R) :
    G →* Matrix.GeneralLinearGroup (Fin 16) R where
  toFun g :=
    { val := kron4 (ρ g).val (ρ g).val
      inv := kron4 (ρ g⁻¹).val (ρ g⁻¹).val
      val_inv := by
        rw [← kron4_mul]
        have h : (ρ g).val * (ρ g⁻¹).val = 1 := by
          have := congrArg Units.val (map_mul ρ g g⁻¹)
          simpa only [mul_inv_cancel, map_one, Units.val_one, Units.val_mul] using this.symm
        rw [h, kron4_one]
      inv_val := by
        rw [← kron4_mul]
        have h : (ρ g⁻¹).val * (ρ g).val = 1 := by
          have := congrArg Units.val (map_mul ρ g⁻¹ g)
          simpa only [inv_mul_cancel, map_one, Units.val_one, Units.val_mul] using this.symm
        rw [h, kron4_one] }
  map_one' := Units.ext (by simp only [map_one, Units.val_one, kron4_one])
  map_mul' a b := Units.ext (by simp only [map_mul, Units.val_mul, kron4_mul])

/-- Pack a family of `d` matrices in `M₄(R)` as the columns of a `16 × d` matrix. -/
@[expose] def packCols4 {R : Type*} {d : ℕ}
    (B : Fin d → Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 16) (Fin d) R :=
  Matrix.of fun r k => B k (idx16.symm r).1 (idx16.symm r).2

/-- Key vectorization identity: `(A ⊗ B) * packCols4 F = packCols4 (fun k => A * F k * Bᵀ)`. -/
theorem kron4_mul_packCols4 {R : Type*} [CommRing R] {d : ℕ}
    (A B : Matrix (Fin 4) (Fin 4) R) (F : Fin d → Matrix (Fin 4) (Fin 4) R) :
    kron4 A B * packCols4 F = packCols4 (fun k => A * F k * Bᵀ) := by
  refine Matrix.ext fun r k => ?_
  rcases hr : idx16.symm r with ⟨i, j⟩
  simp only [Matrix.mul_apply, kron4, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, packCols4, Matrix.of_apply, hr]
  rw [← Equiv.sum_comp idx16]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type,
    Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  ring

/-- Right multiplication of `packCols4 F` by a coefficient matrix `M`. -/
theorem packCols4_mul {R : Type*} [CommRing R] {d₁ d₂ : ℕ}
    (F : Fin d₁ → Matrix (Fin 4) (Fin 4) R) (M : Matrix (Fin d₁) (Fin d₂) R) :
    packCols4 F * M = packCols4 (fun k => ∑ m : Fin d₁, M m k • F m) := by
  refine Matrix.ext fun r k => ?_
  simp only [Matrix.mul_apply, packCols4, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

/-- Gram matrix of `packCols4 F` equals the Frobenius inner product matrix. -/
theorem transpose_packCols4_mul {R : Type*} [CommRing R] {d₁ d₂ : ℕ}
    (F : Fin d₁ → Matrix (Fin 4) (Fin 4) R) (G : Fin d₂ → Matrix (Fin 4) (Fin 4) R) :
    (packCols4 F)ᵀ * packCols4 G = Matrix.of fun a b => frob (F a) (G b) := by
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, packCols4, Matrix.of_apply, frob,
    Matrix.trace, Matrix.diag_apply]
  rw [← Equiv.sum_comp idx16]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

/-! ### Section 2: Exact `ℚ(φ)` models of all five `A₅` irreps -/

/-- Galois-conjugate 3D icosahedral representation `ρ₃' = galoisConj ∘ ρ₃` over `ℚ(φ)`. -/
noncomputable def icosahedralGalRepQPhi :
    alternatingGroup (Fin 5) →* Matrix.SpecialLinearGroup (Fin 3) QPhi :=
  (Matrix.SpecialLinearGroup.map galoisConj).comp icosahedralRepQPhi

/-- Explicit entrywise characterization of `icosahedralGalRepQPhi`. -/
theorem icosahedralGalRepQPhi_val (g : alternatingGroup (Fin 5)) :
    (icosahedralGalRepQPhi g).val = (icosahedralRepQPhi g).val.map galoisConj := by rfl

/-- `icosahedralGalRepQPhi` is orthogonal (`Mᵀ * M = 1`). -/
theorem icosahedralGalRepQPhi_orthogonal (g : alternatingGroup (Fin 5)) :
    (icosahedralGalRepQPhi g).valᵀ * (icosahedralGalRepQPhi g).val = 1 := by
  change ((icosahedralRepQPhi g).val.map galoisConj)ᵀ *
      (icosahedralRepQPhi g).val.map galoisConj = 1
  rw [← Matrix.transpose_map, ← Matrix.map_mul, icosahedralRepQPhi_orthogonal g,
    Matrix.map_one _ galoisConj.map_zero galoisConj.map_one]

/-- Integer permutation matrix of `π : Perm (Fin 5)` over `ℚ(φ)`. -/
private def permMat5QPhi (π : Perm (Fin 5)) : Matrix (Fin 5) (Fin 5) QPhi :=
  Matrix.of fun i j => if π j = i then 1 else 0

private theorem permMat5QPhi_one : permMat5QPhi 1 = 1 := by
  refine Matrix.ext fun i j => ?_
  simp only [permMat5QPhi, Matrix.of_apply, Perm.coe_one, id_eq, Matrix.one_apply, eq_comm]

private theorem permMat5QPhi_mul (π σ : Perm (Fin 5)) :
    permMat5QPhi (π * σ) = permMat5QPhi π * permMat5QPhi σ := by
  refine Matrix.ext fun i j => ?_
  simp only [permMat5QPhi, Matrix.of_apply, Matrix.mul_apply, Perm.mul_apply]
  rw [Finset.sum_eq_single (σ j)]
  · simp only [↓reduceIte, mul_one]
    rfl
  · intro k _ hk
    simp only [hk.symm, ↓reduceIte, mul_zero]
  · intro h; exact absurd (mem_univ _) h

private theorem permMat5QPhi_transpose (π : Perm (Fin 5)) :
    (permMat5QPhi π)ᵀ = permMat5QPhi π⁻¹ := by
  refine Matrix.ext fun i j => ?_
  simp only [permMat5QPhi, Matrix.transpose_apply, Matrix.of_apply]
  have h : π i = j ↔ π⁻¹ j = i := by
    constructor <;> intro heq <;> subst heq
    · change (π⁻¹ * π) i = i; rw [inv_mul_cancel]; rfl
    · change (π * π⁻¹) j = j; rw [mul_inv_cancel]; rfl
  simp only [h]

/-- Orthonormal `5 × 4` matrix `basisA4` spanning `{v : Fin 5 → QPhi | ∑ i, v i = 0}`, aligned
with the tetrahedral subgroup `A₄ = ⟨p2Alt, p3Alt⟩` fixing `0`. -/
@[expose] def basisA4 : Matrix (Fin 5) (Fin 4) QPhi :=
  !![⟨2 / 5, -4 / 5⟩, 0, 0, 0;
     ⟨-1 / 10, 1 / 5⟩, ⟨1 / 2, 0⟩, ⟨-1 / 2, 0⟩, ⟨1 / 2, 0⟩;
     ⟨-1 / 10, 1 / 5⟩, ⟨-1 / 2, 0⟩, ⟨1 / 2, 0⟩, ⟨1 / 2, 0⟩;
     ⟨-1 / 10, 1 / 5⟩, ⟨-1 / 2, 0⟩, ⟨-1 / 2, 0⟩, ⟨-1 / 2, 0⟩;
     ⟨-1 / 10, 1 / 5⟩, ⟨1 / 2, 0⟩, ⟨1 / 2, 0⟩, ⟨-1 / 2, 0⟩]

/-- Columns of `basisA4` are orthonormal (`basisA4ᵀ * basisA4 = 1`). -/
theorem basisA4_orth : basisA4ᵀ * basisA4 = 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      (simp only [basisA4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_five,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.one_apply, Fin.isValue, Fin.reduceFinMk,
        QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_mul, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero,
        Matrix.cons_val]; norm_num))

/-- `basisA4 * basisA4ᵀ = I₅ - (1/5) J₅` (the orthogonal projector onto `{∑ v_i = 0}`). -/
theorem basisA4_mul_transpose (i j : Fin 5) :
    (basisA4 * basisA4ᵀ) i j = if i = j then ⟨4 / 5, 0⟩ else ⟨-1 / 5, 0⟩ := by
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      (simp only [basisA4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.isValue, Fin.reduceFinMk, ↓reduceIte,
        QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_mul, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero,
        Matrix.cons_val]; norm_num))

/-- Every column of `basisA4` has zero coordinate sum. -/
private theorem basisA4_col_sum (j : Fin 4) : ∑ i : Fin 5, basisA4 i j = 0 := by
  fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      (simp only [basisA4, Fin.sum_univ_five, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue,
        Fin.reduceFinMk, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, Matrix.cons_val]; norm_num))

/-- Key invariance: `permMat5QPhi π` maps the column space of `basisA4` into itself. -/
private theorem permMat5QPhi_mul_basisA4 (π : Perm (Fin 5)) :
    basisA4 * (basisA4ᵀ * permMat5QPhi π * basisA4) = permMat5QPhi π * basisA4 := by
  rw [← Matrix.mul_assoc basisA4, ← Matrix.mul_assoc basisA4,
    Matrix.mul_assoc (basisA4 * basisA4ᵀ)]
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply]
  have hsum_pb : ∑ k : Fin 5, (permMat5QPhi π * basisA4) k j = 0 := by
    simp only [Matrix.mul_apply, permMat5QPhi, Matrix.of_apply]
    have h1 : ∀ k : Fin 5,
        (∑ l : Fin 5, (if π l = k then (1 : QPhi) else 0) * basisA4 l j) = basisA4 (π⁻¹ k) j := by
      intro k
      rw [Finset.sum_eq_single (π⁻¹ k)]
      · have hpi : π (π⁻¹ k) = k := by change (π * π⁻¹) k = k; rw [mul_inv_cancel]; rfl
        simp only [hpi, ↓reduceIte, one_mul]
      · intro l _ hl
        have hne : π l ≠ k := fun h => hl (by
          rw [← h]
          have hinv : (π⁻¹ * π) l = l := by rw [inv_mul_cancel]; rfl
          exact hinv.symm)
        simp only [hne, ↓reduceIte, zero_mul]
      · intro h; exact absurd (mem_univ _) h
    simp_rw [h1]
    rw [Equiv.sum_comp π⁻¹ (fun l => basisA4 l j)]
    exact basisA4_col_sum j
  have hsplit : ∀ k : Fin 5,
      (basisA4 * basisA4ᵀ) i k * (permMat5QPhi π * basisA4) k j =
      (if i = k then (permMat5QPhi π * basisA4) k j else 0) +
        (⟨-1 / 5, 0⟩ : QPhi) * (permMat5QPhi π * basisA4) k j := by
    intro k
    rw [basisA4_mul_transpose]
    by_cases hik : i = k
    · subst hik; simp only [↓reduceIte]
      have h1 : (⟨4 / 5, 0⟩ : QPhi) = 1 + ⟨-1 / 5, 0⟩ :=
        QuadraticAlgebra.ext (by norm_num) (by norm_num)
      rw [h1, add_mul, one_mul]
    · simp only [ite_eq_right_iff.mpr fun h => absurd h hik, zero_add]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_pb, mul_zero, add_zero]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]
  · intro k _ hk; exact ite_eq_right_iff.mpr fun h => absurd h.symm hk
  · intro h; exact absurd (mem_univ _) h

/-- Raw `4 × 4` orthogonal representation formula `basisA4ᵀ * permMat5QPhi π * basisA4`. -/
private def orthMat4A4 (π : Perm (Fin 5)) : Matrix (Fin 4) (Fin 4) QPhi :=
  basisA4ᵀ * permMat5QPhi π * basisA4

private theorem orthMat4A4_one : orthMat4A4 1 = 1 := by
  simp only [orthMat4A4, permMat5QPhi_one, Matrix.mul_one, basisA4_orth]

private theorem orthMat4A4_mul (π σ : Perm (Fin 5)) :
    orthMat4A4 (π * σ) = orthMat4A4 π * orthMat4A4 σ := by
  calc orthMat4A4 (π * σ) = basisA4ᵀ * (permMat5QPhi π * (permMat5QPhi σ * basisA4)) := by
          simp only [orthMat4A4, permMat5QPhi_mul, Matrix.mul_assoc]
    _ = basisA4ᵀ * (permMat5QPhi π * (basisA4 * orthMat4A4 σ)) := by
          rw [← permMat5QPhi_mul_basisA4 σ]; rfl
    _ = orthMat4A4 π * orthMat4A4 σ := by simp only [orthMat4A4, Matrix.mul_assoc]

private theorem orthMat4A4_orth (π : Perm (Fin 5)) :
    (orthMat4A4 π)ᵀ * orthMat4A4 π = 1 := by
  have ht : (orthMat4A4 π)ᵀ = orthMat4A4 π⁻¹ := by
    simp only [orthMat4A4, Matrix.transpose_mul, Matrix.transpose_transpose, permMat5QPhi_transpose,
      Matrix.mul_assoc]
  rw [ht, ← orthMat4A4_mul, inv_mul_cancel, orthMat4A4_one]

/-- **`A₄`-aligned orthogonal 4D standard representation `ρ_{4,a4} : A₅ →* GL₄(ℚ(φ))`** (in fact
landing in `SO₄(ℤ[1/2, φ])`). -/
def orthRep4A4QPhi :
    alternatingGroup (Fin 5) →* Matrix.GeneralLinearGroup (Fin 4) QPhi where
  toFun g :=
    { val := orthMat4A4 g.val
      inv := orthMat4A4 g.val⁻¹
      val_inv := by rw [← orthMat4A4_mul, mul_inv_cancel, orthMat4A4_one]
      inv_val := by rw [← orthMat4A4_mul, inv_mul_cancel, orthMat4A4_one] }
  map_one' := by exact Units.ext orthMat4A4_one
  map_mul' a b := by exact Units.ext (orthMat4A4_mul a.val b.val)

/-- Every matrix in the image of `orthRep4A4QPhi` is orthogonal (`Mᵀ * M = 1`). -/
theorem orthRep4A4QPhi_orthogonal (g : alternatingGroup (Fin 5)) :
    (orthRep4A4QPhi g).valᵀ * (orthRep4A4QPhi g).val = 1 :=
  orthMat4A4_orth g.val

/-- Exact matrix of `orthRep4A4QPhi` on `p2Alt`: `diag(1, 1, -1, -1)`. -/
theorem orthRep4A4QPhi_p2Alt :
    (orthRep4A4QPhi p2Alt).val =
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1] := by
  refine Matrix.ext fun i j => ?_
  change (orthMat4A4 p2Alt.val) i j = _
  rw [orthMat4A4, p2Alt_val]
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      (simp only [basisA4, permMat5QPhi, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_five, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, Fin.reduceFinMk,
        Perm.mul_apply, Equiv.swap_apply_def, ↓reduceIte,
        QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_mul, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_neg,
        QuadraticAlgebra.im_neg, Matrix.cons_val]; norm_num))

/-- Exact matrix of `orthRep4A4QPhi` on `p3Alt`: `diag(1, g₃)`. -/
theorem orthRep4A4QPhi_p3Alt :
    (orthRep4A4QPhi p3Alt).val =
      !![1, 0, 0, 0; 0, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0] := by
  refine Matrix.ext fun i j => ?_
  change (orthMat4A4 p3Alt.val) i j = _
  rw [orthMat4A4, p3Alt_val]
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      (simp only [basisA4, permMat5QPhi, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_five, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, Fin.reduceFinMk,
        Perm.mul_apply, Equiv.swap_apply_def, ↓reduceIte,
        QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_mul, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, Matrix.cons_val]; norm_num))

/-- Exact matrix of `orthRep4A4QPhi` on `p5Alt` (entries in `ℤ[1/4, φ]`, zero `1/5`). -/
theorem orthRep4A4QPhi_p5Alt :
    (orthRep4A4QPhi p5Alt).val =
      !![⟨-1 / 4, 0⟩, ⟨1 / 4, -1 / 2⟩, ⟨1 / 4, -1 / 2⟩, ⟨-1 / 4, 1 / 2⟩;
         ⟨1 / 4, -1 / 2⟩, ⟨-1 / 4, 0⟩, ⟨-1 / 4, 0⟩, ⟨-3 / 4, 0⟩;
         ⟨-1 / 4, 1 / 2⟩, ⟨1 / 4, 0⟩, ⟨-3 / 4, 0⟩, ⟨-1 / 4, 0⟩;
         ⟨1 / 4, -1 / 2⟩, ⟨3 / 4, 0⟩, ⟨-1 / 4, 0⟩, ⟨1 / 4, 0⟩] := by
  refine Matrix.ext fun i j => ?_
  change (orthMat4A4 p5Alt.val) i j = _
  rw [orthMat4A4, p5Alt_val]
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      (simp only [basisA4, permMat5QPhi, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_five, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, Fin.reduceFinMk,
        Equiv.coe_addRight, Fin.reduceAdd, ↓reduceIte,
        QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_mul, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, Matrix.cons_val]; norm_num))

/-- `det (orthRep4A4QPhi g) = 1` for every `g ∈ A₅` (i.e. `orthRep4A4QPhi` lands in `SO₄(ℚ(φ))`). -/
theorem orthRep4A4QPhi_det (g : alternatingGroup (Fin 5)) :
    (orthRep4A4QPhi g).val.det = 1 := by
  have hdet_sq : ∀ x : alternatingGroup (Fin 5), (orthRep4A4QPhi x).val.det ^ 2 = 1 := fun x => by
    have h := congrArg Matrix.det (orthRep4A4QPhi_orthogonal x)
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq, Matrix.det_one] at h
    exact h
  have hp3_cube : p3Alt ^ 3 = 1 := Subtype.ext (by
    simp only [Subgroup.coe_pow, OneMemClass.coe_one, p3Alt_val]; decide)
  have hp5_five : p5Alt ^ 5 = 1 := Subtype.ext (by
    simp only [Subgroup.coe_pow, OneMemClass.coe_one, p5Alt_val]; decide)
  refine alternatingGroup_induction (P := fun x => (orthRep4A4QPhi x).val.det = 1)
    ?_ ?_ ?_ ?_ ?_ ?_ g
  · simp only [map_one, Units.val_one, Matrix.det_one]
  · intro a b ha hb; simp only [map_mul, Units.val_mul, Matrix.det_mul, ha, hb, mul_one]
  · intro a ha
    have h := congrArg Matrix.det (congrArg Units.val (map_mul orthRep4A4QPhi a⁻¹ a))
    simp only [inv_mul_cancel, map_one, Units.val_one, Units.val_mul, Matrix.det_mul,
      Matrix.det_one, ha, mul_one] at h
    exact h.symm
  · have hdiag : (orthRep4A4QPhi p2Alt).val = Matrix.diagonal ![1, 1, -1, -1] := by
      rw [orthRep4A4QPhi_p2Alt]
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> rfl
    rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_four]
    norm_num
  · have h3 : (orthRep4A4QPhi p3Alt).val.det ^ 3 = 1 := by
      rw [← Matrix.det_pow, ← Units.val_pow_eq_pow_val, ← map_pow, hp3_cube, map_one, Units.val_one,
        Matrix.det_one]
    calc (orthRep4A4QPhi p3Alt).val.det
        = (orthRep4A4QPhi p3Alt).val.det * (orthRep4A4QPhi p3Alt).val.det ^ 2 := by
            rw [hdet_sq p3Alt, mul_one]
      _ = (orthRep4A4QPhi p3Alt).val.det ^ 3 := by ring
      _ = 1 := h3
  · have h5 : (orthRep4A4QPhi p5Alt).val.det ^ 5 = 1 := by
      rw [← Matrix.det_pow, ← Units.val_pow_eq_pow_val, ← map_pow, hp5_five, map_one, Units.val_one,
        Matrix.det_one]
    calc (orthRep4A4QPhi p5Alt).val.det
        = (orthRep4A4QPhi p5Alt).val.det * ((orthRep4A4QPhi p5Alt).val.det ^ 2) ^ 2 := by
            rw [hdet_sq p5Alt, one_pow, mul_one]
      _ = (orthRep4A4QPhi p5Alt).val.det ^ 5 := by ring
      _ = 1 := h5

/-- Diagonal reflection `refl0 = diag(-1, 1, 1, 1)` implementing Galois conjugation on `basisA4`. -/
@[expose] def refl0 : Matrix (Fin 4) (Fin 4) QPhi :=
  !![-1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- `refl0` is symmetric (`refl0ᵀ = refl0`). -/
theorem refl0_symm : refl0ᵀ = refl0 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- `refl0` is an involution (`refl0 * refl0 = 1`). -/
theorem refl0_sq : refl0 * refl0 = 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      (simp only [refl0, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
        Matrix.one_apply, Fin.isValue, Fin.reduceFinMk, QuadraticAlgebra.re_add,
        QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, QuadraticAlgebra.re_zero,
        QuadraticAlgebra.im_zero, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]; norm_num))

private theorem map_galoisConj_basisA4 : basisA4.map galoisConj = basisA4 * refl0 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      (simp only [basisA4, refl0, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_four,
        galoisConj, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val, Fin.isValue, Fin.reduceFinMk, QuadraticAlgebra.re_add,
        QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, QuadraticAlgebra.re_zero,
        QuadraticAlgebra.im_zero, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]; norm_num))

private theorem map_galoisConj_permMat5 (π : Perm (Fin 5)) :
    (permMat5QPhi π).map galoisConj = permMat5QPhi π := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, permMat5QPhi, Matrix.of_apply]
  split_ifs <;> simp only [map_one, map_zero]

/-- Galois conjugation acts on `orthRep4A4QPhi` by conjugation with `refl0 = diag(-1, 1, 1, 1)`. -/
theorem map_galoisConj_orthRep4A4QPhi (g : alternatingGroup (Fin 5)) :
    (orthRep4A4QPhi g).val.map galoisConj = refl0 * (orthRep4A4QPhi g).val * refl0 := by
  change (basisA4ᵀ * permMat5QPhi g.val * basisA4).map galoisConj =
    refl0 * (basisA4ᵀ * permMat5QPhi g.val * basisA4) * refl0
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, map_galoisConj_basisA4,
    map_galoisConj_permMat5, Matrix.transpose_mul, refl0_symm]
  simp only [Matrix.mul_assoc]

/-- Pure-integer 4D standard representation `stdPermRep4QPhi` in basis `b_j = e_j - e_4` over
`ℚ(φ)` (lifted by `liftQPhiToReal` directly to `Cslib.stdPermRep4`). -/
@[expose] def basisStd4 : Matrix (Fin 5) (Fin 4) QPhi :=
  Matrix.of fun i j => (if j.castSucc = i then 1 else 0) - (if (4 : Fin 5) = i then 1 else 0)

/-- Top-4-row coordinate extraction `leftStd4 * basisStd4 = 1`. -/
@[expose] def leftStd4 : Matrix (Fin 4) (Fin 5) QPhi :=
  Matrix.of fun i j => if i.castSucc = j then 1 else 0

private theorem leftStd4_mul_basisStd4 : leftStd4 * basisStd4 = 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    (simp only [leftStd4, basisStd4, Matrix.mul_apply, Fin.sum_univ_five, Matrix.of_apply,
      Matrix.one_apply, Fin.isValue, Fin.reduceFinMk]; norm_num)

/-- Explicit transition `transStdToA4 = basisA4ᵀ * basisStd4` and its inverse
`transA4ToStd = leftStd4 * basisA4`. -/
@[expose] def transStdToA4 : Matrix (Fin 4) (Fin 4) QPhi := basisA4ᵀ * basisStd4

/-- Explicit inverse `transA4ToStd = leftStd4 * basisA4` of `transStdToA4`. -/
@[expose] def transA4ToStd : Matrix (Fin 4) (Fin 4) QPhi := leftStd4 * basisA4

private theorem basisA4_mul_transStdToA4 : basisA4 * transStdToA4 = basisStd4 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      (simp only [basisA4, transStdToA4, basisStd4, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_four, Fin.sum_univ_five, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
        Fin.isValue, Fin.reduceFinMk,
        QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_sub,
        QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero]; norm_num))

private theorem basisStd4_mul_transA4ToStd : basisStd4 * transA4ToStd = basisA4 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      (simp only [basisA4, transA4ToStd, leftStd4, basisStd4, Matrix.mul_apply,
        Fin.sum_univ_four, Fin.sum_univ_five, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
        Fin.isValue, Fin.reduceFinMk,
        QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_sub,
        QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero]; norm_num))

/-- `transA4ToStd * transStdToA4 = 1`. -/
theorem transA4ToStd_mul_transStdToA4 : transA4ToStd * transStdToA4 = 1 := by
  calc transA4ToStd * transStdToA4 = leftStd4 * (basisA4 * transStdToA4) := Matrix.mul_assoc _ _ _
    _ = leftStd4 * basisStd4 := by rw [basisA4_mul_transStdToA4]
    _ = 1 := leftStd4_mul_basisStd4

/-- `transStdToA4 * transA4ToStd = 1`. -/
theorem transStdToA4_mul_transA4ToStd : transStdToA4 * transA4ToStd = 1 := by
  calc transStdToA4 * transA4ToStd = basisA4ᵀ * (basisStd4 * transA4ToStd) :=
          Matrix.mul_assoc _ _ _
    _ = basisA4ᵀ * basisA4 := by rw [basisStd4_mul_transA4ToStd]
    _ = 1 := basisA4_orth

/-- Galois conjugation acts on `transStdToA4` by left multiplication with `refl0`. -/
theorem map_galoisConj_transStdToA4 :
    transStdToA4.map galoisConj = refl0 * transStdToA4 := by
  have hstd : basisStd4.map galoisConj = basisStd4 := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, basisStd4, Matrix.of_apply, map_sub]
    split_ifs <;> simp only [map_one, map_zero]
  rw [transStdToA4, Matrix.map_mul, Matrix.transpose_map, map_galoisConj_basisA4, hstd,
    Matrix.transpose_mul, refl0_symm, Matrix.mul_assoc]

/-- Galois conjugation acts on `transA4ToStd` by right multiplication with `refl0`. -/
theorem map_galoisConj_transA4ToStd :
    transA4ToStd.map galoisConj = transA4ToStd * refl0 := by
  have hl : leftStd4.map galoisConj = leftStd4 := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, leftStd4, Matrix.of_apply]
    split_ifs <;> simp only [map_one, map_zero]
  simp only [transA4ToStd, Matrix.map_mul, hl, map_galoisConj_basisA4, Matrix.mul_assoc]

private theorem stdPermMat4QPhi_eq_conj (π : Perm (Fin 5)) :
    leftStd4 * permMat5QPhi π * basisStd4 = transA4ToStd * orthMat4A4 π * transStdToA4 := by
  calc leftStd4 * permMat5QPhi π * basisStd4
      = leftStd4 * (permMat5QPhi π * basisA4) * transStdToA4 := by
          rw [← basisA4_mul_transStdToA4]; simp only [Matrix.mul_assoc]
    _ = leftStd4 * (basisA4 * orthMat4A4 π) * transStdToA4 := by
          rw [← permMat5QPhi_mul_basisA4 π]; rfl
    _ = transA4ToStd * orthMat4A4 π * transStdToA4 := by
          simp only [transA4ToStd, Matrix.mul_assoc]

/-- Pure-integer 4D standard representation `stdPermRep4QPhi` of `A₅` over `ℚ(φ)`. -/
def stdPermRep4QPhi :
    alternatingGroup (Fin 5) →* Matrix.GeneralLinearGroup (Fin 4) QPhi where
  toFun g :=
    { val := leftStd4 * permMat5QPhi g.val * basisStd4
      inv := leftStd4 * permMat5QPhi g.val⁻¹ * basisStd4
      val_inv := by
        rw [stdPermMat4QPhi_eq_conj, stdPermMat4QPhi_eq_conj]
        calc transA4ToStd * orthMat4A4 g.val * transStdToA4 *
              (transA4ToStd * orthMat4A4 g.val⁻¹ * transStdToA4)
            = transA4ToStd * (orthMat4A4 g.val * ((transStdToA4 * transA4ToStd) *
                orthMat4A4 g.val⁻¹)) * transStdToA4 := by simp only [Matrix.mul_assoc]
          _ = transA4ToStd * (orthMat4A4 g.val * orthMat4A4 g.val⁻¹) * transStdToA4 := by
                rw [transStdToA4_mul_transA4ToStd, Matrix.one_mul]
          _ = 1 := by
                rw [← orthMat4A4_mul, mul_inv_cancel, orthMat4A4_one, Matrix.mul_one,
                  transA4ToStd_mul_transStdToA4]
      inv_val := by
        rw [stdPermMat4QPhi_eq_conj, stdPermMat4QPhi_eq_conj]
        calc transA4ToStd * orthMat4A4 g.val⁻¹ * transStdToA4 *
              (transA4ToStd * orthMat4A4 g.val * transStdToA4)
            = transA4ToStd * (orthMat4A4 g.val⁻¹ * ((transStdToA4 * transA4ToStd) *
                orthMat4A4 g.val)) * transStdToA4 := by simp only [Matrix.mul_assoc]
          _ = transA4ToStd * (orthMat4A4 g.val⁻¹ * orthMat4A4 g.val) * transStdToA4 := by
                rw [transStdToA4_mul_transA4ToStd, Matrix.one_mul]
          _ = 1 := by
                rw [← orthMat4A4_mul, inv_mul_cancel, orthMat4A4_one, Matrix.mul_one,
                  transA4ToStd_mul_transStdToA4] }
  map_one' := Units.ext (by
    simp only [OneMemClass.coe_one, permMat5QPhi_one, Matrix.mul_one, leftStd4_mul_basisStd4,
      Units.val_one])
  map_mul' a b := Units.ext (by
    change leftStd4 * permMat5QPhi (a.val * b.val) * basisStd4 =
      (leftStd4 * permMat5QPhi a.val * basisStd4) * (leftStd4 * permMat5QPhi b.val * basisStd4)
    rw [stdPermMat4QPhi_eq_conj, stdPermMat4QPhi_eq_conj, stdPermMat4QPhi_eq_conj, orthMat4A4_mul]
    calc transA4ToStd * (orthMat4A4 a.val * orthMat4A4 b.val) * transStdToA4
        = transA4ToStd * (orthMat4A4 a.val * ((transStdToA4 * transA4ToStd) *
            orthMat4A4 b.val)) * transStdToA4 := by
              rw [transStdToA4_mul_transA4ToStd, Matrix.one_mul]
      _ = _ := by simp only [Matrix.mul_assoc])

/-- Exact similarity `transStdToA4 * stdPermRep4QPhi g = orthRep4A4QPhi g * transStdToA4`. -/
theorem transStdToA4_intertwines (g : alternatingGroup (Fin 5)) :
    transStdToA4 * (stdPermRep4QPhi g).val = (orthRep4A4QPhi g).val * transStdToA4 := by
  change transStdToA4 * (leftStd4 * permMat5QPhi g.val * basisStd4) =
    orthMat4A4 g.val * transStdToA4
  rw [stdPermMat4QPhi_eq_conj, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    transStdToA4_mul_transA4ToStd, Matrix.one_mul]

/-- `stdPermRep4QPhi` matches `Cslib.stdPermRep4` entrywise under `liftQPhiToReal`. -/
theorem map_liftQPhi_stdPermRep4QPhi (g : alternatingGroup (Fin 5)) :
    (stdPermRep4QPhi g).val.map liftQPhiToReal = (stdPermRep4 g).val := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.map_apply, stdPermRep4_val_apply]
  change liftQPhiToReal ((leftStd4 * permMat5QPhi g.val * basisStd4) i j) = _
  have hent : (leftStd4 * permMat5QPhi g.val * basisStd4) i j =
      (if g.val j.castSucc = i.castSucc then (1 : QPhi) else 0) -
        (if g.val 4 = i.castSucc then 1 else 0) := by
    simp only [Matrix.mul_apply, leftStd4, permMat5QPhi, basisStd4, Matrix.of_apply]
    have hrow : ∀ k : Fin 5,
        (∑ l : Fin 5, (if i.castSucc = l then (1 : QPhi) else 0) *
          (if g.val k = l then 1 else 0)) =
        if g.val k = i.castSucc then 1 else 0 := by
      intro k
      rw [Finset.sum_eq_single i.castSucc]
      · simp only [↓reduceIte, one_mul]
      · intro l _ hl; simp only [hl.symm, ↓reduceIte, zero_mul]
      · intro h; exact absurd (mem_univ _) h
    simp_rw [hrow, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single j.castSucc]
      · simp only [↓reduceIte, mul_one]
      · intro k _ hk; simp only [hk.symm, ↓reduceIte, mul_zero]
      · intro h; exact absurd (mem_univ _) h
    · rw [Finset.sum_eq_single (4 : Fin 5)]
      · simp only [↓reduceIte, mul_one]
      · intro k _ hk; simp only [hk.symm, ↓reduceIte, mul_zero]
      · intro h; exact absurd (mem_univ _) h
  rw [hent, map_sub]
  congr 1 <;> (split_ifs <;> simp only [map_one, map_zero])

/-- Integer quaternion similitude matrix `Q₃ = quat(1, 1, 1, 0)` satisfying `Q₃ᵀ * Q₃ = 3 • 1`. -/
@[expose] def quatQ3 : Matrix (Fin 4) (Fin 4) QPhi :=
  !![1, -1, -1, 0;
     1,  1,  0, 1;
     1,  0,  1, -1;
     0, -1,  1, 1]

/-- Inverse of `quatQ3`: `(1/3) • quatQ3ᵀ`. -/
@[expose] def quatQ3Inv : Matrix (Fin 4) (Fin 4) QPhi :=
  (⟨1 / 3, 0⟩ : QPhi) • quatQ3ᵀ

/-- `quatQ3ᵀ * quatQ3 = 3 • 1`. -/
theorem quatQ3_orth_three : quatQ3ᵀ * quatQ3 = (3 : QPhi) • 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      (simp only [quatQ3, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
        Fin.isValue, Fin.reduceFinMk, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_neg,
        QuadraticAlgebra.im_neg, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_ofNat,
        QuadraticAlgebra.im_ofNat]; norm_num))

/-- `quatQ3Inv * quatQ3 = 1`. -/
theorem quatQ3Inv_mul : quatQ3Inv * quatQ3 = 1 := by
  rw [quatQ3Inv, Matrix.smul_mul, quatQ3_orth_three, smul_smul, qphi_third_mul_three, one_smul]

/-- `quatQ3 * quatQ3Inv = 1`. -/
theorem quatQ3_mul_inv : quatQ3 * quatQ3Inv = 1 :=
  mul_eq_one_comm.mp quatQ3Inv_mul

/-- `quatQ3 * quatQ3ᵀ = 3 • 1`. -/
theorem quatQ3_mul_transpose : quatQ3 * quatQ3ᵀ = (3 : QPhi) • 1 := by
  have h := congrArg ((3 : QPhi) • ·) quatQ3_mul_inv
  rw [quatQ3Inv, Matrix.mul_smul, smul_smul, mul_comm (3 : QPhi), qphi_third_mul_three,
    one_smul] at h
  exact h

/-- `det quatQ3 = 9`. -/
theorem quatQ3_det : quatQ3.det = 9 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have hs2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  have hc2 : (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 := rfl
  have hv3 : (3 : Fin 4).val = 3 := rfl
  apply QuadraticAlgebra.ext <;>
    (simp only [quatQ3, Matrix.submatrix_apply, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
      Fin.val_zero, Fin.val_one, Fin.val_two, hv3, hs2, hc2, Fin.castSucc_zero, Fin.castSucc_one,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Nat.reduceLT, ↓reduceIte, pow_zero, pow_succ,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val, Fin.isValue,
      QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_sub,
      QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, QuadraticAlgebra.re_zero,
      QuadraticAlgebra.im_zero, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
      QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; norm_num)

/-- **Similitude-`c=3` orthogonal 4D model `unitRep4QPhi : A₅ →* GL₄(ℚ(φ))`** (landing in
`SO₄(ℤ[1/6, φ])`), uniquely supporting an exact `SO₁₆(ℤ[1/6, φ])` self-tensor Clebsch–Gordan
matrix. -/
@[expose] def unitRep4QPhi :
    alternatingGroup (Fin 5) →* Matrix.GeneralLinearGroup (Fin 4) QPhi where
  toFun g :=
    { val := quatQ3Inv * (orthRep4A4QPhi g).val * quatQ3
      inv := quatQ3Inv * (orthRep4A4QPhi g⁻¹).val * quatQ3
      val_inv := by
        calc quatQ3Inv * (orthRep4A4QPhi g).val * quatQ3 *
              (quatQ3Inv * (orthRep4A4QPhi g⁻¹).val * quatQ3)
            = quatQ3Inv * ((orthRep4A4QPhi g).val * ((quatQ3 * quatQ3Inv) *
                (orthRep4A4QPhi g⁻¹).val)) * quatQ3 := by simp only [Matrix.mul_assoc]
          _ = quatQ3Inv * ((orthRep4A4QPhi g).val * (orthRep4A4QPhi g⁻¹).val) * quatQ3 := by
                rw [quatQ3_mul_inv, Matrix.one_mul]
          _ = 1 := by
                have h := congrArg Units.val (map_mul orthRep4A4QPhi g g⁻¹)
                simp only [mul_inv_cancel, map_one, Units.val_one, Units.val_mul] at h
                rw [← h, Matrix.mul_one, quatQ3Inv_mul]
      inv_val := by
        calc quatQ3Inv * (orthRep4A4QPhi g⁻¹).val * quatQ3 *
              (quatQ3Inv * (orthRep4A4QPhi g).val * quatQ3)
            = quatQ3Inv * ((orthRep4A4QPhi g⁻¹).val * ((quatQ3 * quatQ3Inv) *
                (orthRep4A4QPhi g).val)) * quatQ3 := by simp only [Matrix.mul_assoc]
          _ = quatQ3Inv * ((orthRep4A4QPhi g⁻¹).val * (orthRep4A4QPhi g).val) * quatQ3 := by
                rw [quatQ3_mul_inv, Matrix.one_mul]
          _ = 1 := by
                have h := congrArg Units.val (map_mul orthRep4A4QPhi g⁻¹ g)
                simp only [inv_mul_cancel, map_one, Units.val_one, Units.val_mul] at h
                rw [← h, Matrix.mul_one, quatQ3Inv_mul] }
  map_one' := Units.ext (by simp only [map_one, Units.val_one, Matrix.mul_one, quatQ3Inv_mul])
  map_mul' a b := Units.ext (by
    simp only [map_mul, Units.val_mul]
    calc quatQ3Inv * ((orthRep4A4QPhi a).val * (orthRep4A4QPhi b).val) * quatQ3
        = quatQ3Inv * ((orthRep4A4QPhi a).val * ((quatQ3 * quatQ3Inv) *
            (orthRep4A4QPhi b).val)) * quatQ3 := by rw [quatQ3_mul_inv, Matrix.one_mul]
      _ = _ := by simp only [Matrix.mul_assoc])

/-- Explicit defining equation for `unitRep4QPhi`. -/
theorem unitRep4QPhi_val (g : alternatingGroup (Fin 5)) :
    (unitRep4QPhi g).val = quatQ3Inv * (orthRep4A4QPhi g).val * quatQ3 := rfl

/-- Every matrix in `unitRep4QPhi` is orthogonal (`Mᵀ * M = 1`). -/
theorem unitRep4QPhi_orthogonal (g : alternatingGroup (Fin 5)) :
    (unitRep4QPhi g).valᵀ * (unitRep4QPhi g).val = 1 := by
  change (quatQ3Inv * (orthRep4A4QPhi g).val * quatQ3)ᵀ *
    (quatQ3Inv * (orthRep4A4QPhi g).val * quatQ3) = 1
  rw [Matrix.transpose_mul, Matrix.transpose_mul, quatQ3Inv, Matrix.transpose_smul,
    Matrix.transpose_transpose]
  calc quatQ3ᵀ * ((orthRep4A4QPhi g).valᵀ * ((⟨1 / 3, 0⟩ : QPhi) • quatQ3)) *
        (((⟨1 / 3, 0⟩ : QPhi) • quatQ3ᵀ) * (orthRep4A4QPhi g).val * quatQ3)
      = ((⟨1 / 3, 0⟩ : QPhi) * ⟨1 / 3, 0⟩) •
          (quatQ3ᵀ * ((orthRep4A4QPhi g).valᵀ * ((quatQ3 * quatQ3ᵀ) *
            (orthRep4A4QPhi g).val)) * quatQ3) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    _ = ((⟨1 / 3, 0⟩ : QPhi) * ⟨1 / 3, 0⟩ * 3) •
          (quatQ3ᵀ * ((orthRep4A4QPhi g).valᵀ * (orthRep4A4QPhi g).val) * quatQ3) := by
          rw [quatQ3_mul_transpose, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
            Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    _ = 1 := by
          rw [orthRep4A4QPhi_orthogonal g, Matrix.mul_one, quatQ3_orth_three, smul_smul]
          have h : ((⟨1 / 3, 0⟩ : QPhi) * ⟨1 / 3, 0⟩ * 3) * 3 = 1 :=
            QuadraticAlgebra.ext (by norm_num [QuadraticAlgebra.re_mul])
              (by norm_num [QuadraticAlgebra.im_mul])
          rw [h, one_smul]

/-- `det (unitRep4QPhi g) = 1` for every `g ∈ A₅`. -/
theorem unitRep4QPhi_det (g : alternatingGroup (Fin 5)) :
    (unitRep4QPhi g).val.det = 1 := by
  change (quatQ3Inv * (orthRep4A4QPhi g).val * quatQ3).det = 1
  rw [Matrix.det_mul, Matrix.det_mul, orthRep4A4QPhi_det g, mul_one, mul_comm,
    ← Matrix.det_mul, quatQ3_mul_inv, Matrix.det_one]

/-- Pure-integer basis of traceless symmetric `3 × 3` matrices over `ℚ(φ)`, matching
`Cslib.symBasis5` verbatim. -/
@[expose] def symBasis5QPhi : Fin 5 → Matrix (Fin 3) (Fin 3) QPhi
  | ⟨0, _⟩ => !![0, 1, 0; 1, 0, 0; 0, 0, 0]
  | ⟨1, _⟩ => !![0, 0, 1; 0, 0, 0; 1, 0, 0]
  | ⟨2, _⟩ => !![0, 0, 0; 0, 0, 1; 0, 1, 0]
  | ⟨3, _⟩ => !![1, 0, 0; 0, -1, 0; 0, 0, 0]
  | ⟨4, _⟩ => !![0, 0, 0; 0, 1, 0; 0, 0, -1]

/-- Coordinate functional relative to `symBasis5QPhi`, matching `Cslib.symCoord5`. -/
@[expose] def symCoord5QPhi (Y : Matrix (Fin 3) (Fin 3) QPhi) : Fin 5 → QPhi
  | ⟨0, _⟩ => Y 0 1
  | ⟨1, _⟩ => Y 0 2
  | ⟨2, _⟩ => Y 1 2
  | ⟨3, _⟩ => Y 0 0
  | ⟨4, _⟩ => -Y 2 2

private theorem symBasis5QPhi_symm (j : Fin 5) : (symBasis5QPhi j)ᵀ = symBasis5QPhi j := by
  refine Matrix.ext fun r s => ?_
  fin_cases j <;> fin_cases r <;> fin_cases s <;> rfl

private theorem symBasis5QPhi_trace (j : Fin 5) : (symBasis5QPhi j).trace = 0 := by
  fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      (simp only [symBasis5QPhi, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.cons_val, Fin.isValue,
        QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_neg,
        QuadraticAlgebra.im_neg, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]; norm_num))

/-- Every traceless symmetric `3 × 3` matrix over `ℚ(φ)` expands uniquely in `symBasis5QPhi`. -/
theorem symBasis5QPhi_repr {Y : Matrix (Fin 3) (Fin 3) QPhi}
    (hsym : Yᵀ = Y) (htr : Y.trace = 0) :
    Y = ∑ k : Fin 5, symCoord5QPhi Y k • symBasis5QPhi k := by
  have htr' : Y 0 0 + Y 1 1 + Y 2 2 = 0 := by
    simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] using htr
  have h10 : Y 1 0 = Y 0 1 := congrFun (congrFun hsym 0) 1
  have h20 : Y 2 0 = Y 0 2 := congrFun (congrFun hsym 0) 2
  have h21 : Y 2 1 = Y 1 2 := congrFun (congrFun hsym 1) 2
  refine Matrix.ext fun r s => ?_
  fin_cases r <;> fin_cases s <;>
    (simp only [Matrix.sum_apply, Matrix.smul_apply, Fin.sum_univ_five, symCoord5QPhi,
      symBasis5QPhi, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val, smul_eq_mul, Fin.isValue, Fin.reduceFinMk,
      mul_zero, mul_one, mul_neg, add_zero, zero_add, neg_neg])
  · exact h10
  · apply QuadraticAlgebra.ext
    · have := congrArg QuadraticAlgebra.re htr'
      simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_zero] at this
      simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_neg]; linarith
    · have := congrArg QuadraticAlgebra.im htr'
      simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_zero] at this
      simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_neg]; linarith
  · exact h20
  · exact h21

private theorem symCoord5QPhi_sum (f : Fin 5 → Matrix (Fin 3) (Fin 3) QPhi) (i : Fin 5) :
    symCoord5QPhi (∑ k : Fin 5, f k) i = ∑ k : Fin 5, symCoord5QPhi (f k) i := by
  fin_cases i <;> simp only [symCoord5QPhi, Matrix.sum_apply, Finset.sum_neg_distrib]

private theorem symCoord5QPhi_smul (c : QPhi) (Y : Matrix (Fin 3) (Fin 3) QPhi) (i : Fin 5) :
    symCoord5QPhi (c • Y) i = c * symCoord5QPhi Y i := by
  fin_cases i <;> simp only [symCoord5QPhi, Matrix.smul_apply, smul_eq_mul, mul_neg]

private theorem symMat5QPhi_one :
    (Matrix.of fun i j : Fin 5 => symCoord5QPhi ((1 : Matrix (Fin 3) (Fin 3) QPhi) *
      symBasis5QPhi j * (1 : Matrix (Fin 3) (Fin 3) QPhi)ᵀ) i) = 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, Matrix.of_apply,
      symCoord5QPhi, symBasis5QPhi, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val, Matrix.one_apply, Fin.isValue, Fin.reduceFinMk,
      Fin.reduceEq, ↓reduceIte, neg_neg, neg_zero]

private theorem symMat5QPhi_mul {Q₁ Q₂ : Matrix (Fin 3) (Fin 3) QPhi} (hQ₂ : Q₂ᵀ * Q₂ = 1) :
    (Matrix.of fun i j : Fin 5 => symCoord5QPhi ((Q₁ * Q₂) * symBasis5QPhi j * (Q₁ * Q₂)ᵀ) i) =
    (Matrix.of fun i k : Fin 5 => symCoord5QPhi (Q₁ * symBasis5QPhi k * Q₁ᵀ) i) *
    (Matrix.of fun k j : Fin 5 => symCoord5QPhi (Q₂ * symBasis5QPhi j * Q₂ᵀ) k) := by
  refine Matrix.ext fun i j => ?_
  set Y := Q₂ * symBasis5QPhi j * Q₂ᵀ
  have hY_sym : Yᵀ = Y := by
    simp only [Y, Matrix.transpose_mul, Matrix.transpose_transpose, symBasis5QPhi_symm,
      Matrix.mul_assoc]
  have hY_tr : Y.trace = 0 := by
    simp only [Y]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ₂, Matrix.one_mul, symBasis5QPhi_trace]
  have hconj : (Q₁ * Q₂) * symBasis5QPhi j * (Q₁ * Q₂)ᵀ =
      ∑ k : Fin 5, symCoord5QPhi Y k • (Q₁ * symBasis5QPhi k * Q₁ᵀ) := by
    calc (Q₁ * Q₂) * symBasis5QPhi j * (Q₁ * Q₂)ᵀ = Q₁ * Y * Q₁ᵀ := by
            simp only [Y, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Q₁ * (∑ k : Fin 5, symCoord5QPhi Y k • symBasis5QPhi k) * Q₁ᵀ := by
            rw [← symBasis5QPhi_repr hY_sym hY_tr]
      _ = ∑ k : Fin 5, symCoord5QPhi Y k • (Q₁ * symBasis5QPhi k * Q₁ᵀ) := by
            simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.of_apply, Matrix.mul_apply, hconj, symCoord5QPhi_sum, symCoord5QPhi_smul]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- **5D symmetric traceless adjoint representation `symTracelessRep5QPhi` over `ℚ(φ)`**,
lifting entrywise via `liftQPhiToReal` to `Cslib.symTracelessRep5`. -/
noncomputable def symTracelessRep5QPhi :
    alternatingGroup (Fin 5) →* Matrix.GeneralLinearGroup (Fin 5) QPhi where
  toFun g :=
    { val := Matrix.of fun i j =>
        symCoord5QPhi ((icosahedralRepQPhi g).val * symBasis5QPhi j *
          (icosahedralRepQPhi g).valᵀ) i
      inv := Matrix.of fun i j =>
        symCoord5QPhi ((icosahedralRepQPhi g⁻¹).val * symBasis5QPhi j *
          (icosahedralRepQPhi g⁻¹).valᵀ) i
      val_inv := by
        rw [← symMat5QPhi_mul (icosahedralRepQPhi_orthogonal g⁻¹)]
        have h := congrArg Subtype.val (map_mul icosahedralRepQPhi g g⁻¹)
        simp only [mul_inv_cancel, map_one, Matrix.SpecialLinearGroup.coe_one,
          Matrix.SpecialLinearGroup.coe_mul] at h
        rw [← h]; exact symMat5QPhi_one
      inv_val := by
        rw [← symMat5QPhi_mul (icosahedralRepQPhi_orthogonal g)]
        have h := congrArg Subtype.val (map_mul icosahedralRepQPhi g⁻¹ g)
        simp only [inv_mul_cancel, map_one, Matrix.SpecialLinearGroup.coe_one,
          Matrix.SpecialLinearGroup.coe_mul] at h
        rw [← h]; exact symMat5QPhi_one }
  map_one' := Units.ext (by
    change (Matrix.of fun i j => symCoord5QPhi ((icosahedralRepQPhi 1).val * symBasis5QPhi j *
      (icosahedralRepQPhi 1).valᵀ) i) = 1
    rw [map_one, Matrix.SpecialLinearGroup.coe_one]; exact symMat5QPhi_one)
  map_mul' a b := Units.ext (by
    change (Matrix.of fun i j => symCoord5QPhi ((icosahedralRepQPhi (a * b)).val * symBasis5QPhi j *
      (icosahedralRepQPhi (a * b)).valᵀ) i) = _
    rw [map_mul, Matrix.SpecialLinearGroup.coe_mul]
    exact symMat5QPhi_mul (icosahedralRepQPhi_orthogonal b))

/-- `symTracelessRep5QPhi` lifts entrywise via `liftQPhiToReal` to `Cslib.symTracelessRep5`. -/
theorem map_liftQPhi_symTracelessRep5QPhi (g : alternatingGroup (Fin 5)) :
    (symTracelessRep5QPhi g).val.map liftQPhiToReal = (symTracelessRep5 g).val := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.map_apply, symTracelessRep5_val_apply, icosahedralRep_val_eq_map]
  have hb : (symBasis5QPhi j).map liftQPhiToReal = symBasis5 j := by
    refine Matrix.ext fun r s => ?_
    fin_cases j <;> fin_cases r <;> fin_cases s <;>
      simp only [Matrix.map_apply, symBasis5QPhi, symBasis5, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
        Fin.isValue, Fin.reduceFinMk, map_zero, map_one, map_neg]
  have hc : ∀ Y : Matrix (Fin 3) (Fin 3) QPhi,
      liftQPhiToReal (symCoord5QPhi Y i) = symCoord5 (Y.map liftQPhiToReal) i := by
    intro Y
    fin_cases i <;> simp only [symCoord5QPhi, symCoord5, Matrix.map_apply, map_neg]
  change liftQPhiToReal (symCoord5QPhi ((icosahedralRepQPhi g).val * symBasis5QPhi j *
    (icosahedralRepQPhi g).valᵀ) i) = _
  rw [hc, Matrix.map_mul, Matrix.map_mul, hb, Matrix.transpose_map]

/-- Integer `5 × 5` change of basis turning `symBasis5QPhi` into an orthogonal norm²-`6` basis:
first `E_std[4] = E_sl[3] + 2 E_sl[4]`, then mix indices `0..3` by `quatQ3`. -/
@[expose] def trans5SLToOrth : Matrix (Fin 5) (Fin 5) QPhi :=
  !![1, -1, -1,  0, 0;
     1,  1,  0,  1, 0;
     1,  0,  1, -1, 0;
     0, -1,  1,  1, 1;
     0,  0,  0,  0, 2]

/-- Explicit inverse of `trans5SLToOrth` (entries in `ℤ[1/6]`). -/
@[expose] def trans5OrthToSL : Matrix (Fin 5) (Fin 5) QPhi :=
  !![⟨1 / 3, 0⟩, ⟨1 / 3, 0⟩, ⟨1 / 3, 0⟩, 0, 0;
     ⟨-1 / 3, 0⟩, ⟨1 / 3, 0⟩, 0, ⟨-1 / 3, 0⟩, ⟨1 / 6, 0⟩;
     ⟨-1 / 3, 0⟩, 0, ⟨1 / 3, 0⟩, ⟨1 / 3, 0⟩, ⟨-1 / 6, 0⟩;
     0, ⟨1 / 3, 0⟩, ⟨-1 / 3, 0⟩, ⟨1 / 3, 0⟩, ⟨-1 / 6, 0⟩;
     0, 0, 0, 0, ⟨1 / 2, 0⟩]

/-- `trans5OrthToSL * trans5SLToOrth = 1`. -/
theorem trans5OrthToSL_mul : trans5OrthToSL * trans5SLToOrth = 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      (simp only [trans5OrthToSL, trans5SLToOrth, Matrix.mul_apply, Fin.sum_univ_five,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.cons_val, Matrix.one_apply, Fin.isValue, Fin.reduceFinMk,
        QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
        QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, QuadraticAlgebra.re_one,
        QuadraticAlgebra.im_one, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; norm_num))

/-- `trans5SLToOrth * trans5OrthToSL = 1`. -/
theorem trans5SLToOrth_mul : trans5SLToOrth * trans5OrthToSL = 1 :=
  mul_eq_one_comm.mp trans5OrthToSL_mul

/-- `det trans5SLToOrth = 18` (since `trans5SLToOrth` is block upper-triangular with blocks
`quatQ3` of det `9` and `[2]`). -/
theorem trans5SLToOrth_det : trans5SLToOrth.det = 18 := by
  let e : Fin 4 ⊕ Fin 1 ≃ Fin 5 := finSumFinEquiv
  have hblk : Matrix.reindex e.symm e.symm trans5SLToOrth =
      Matrix.fromBlocks quatQ3 !![0; 0; 0; 1] 0 !![2] := by
    refine Matrix.ext fun i j => ?_
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;> rfl
  have hdet : trans5SLToOrth.det = (Matrix.reindex e.symm e.symm trans5SLToOrth).det :=
    (Matrix.det_reindex_self e.symm trans5SLToOrth).symm
  rw [hdet, hblk, Matrix.det_fromBlocks_zero₂₁, quatQ3_det, Matrix.det_fin_one]
  apply QuadraticAlgebra.ext <;> norm_num [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

/-- Gram matrix of `symBasis5QPhi` under Frobenius inner product. -/
@[expose] def gramSym5 : Matrix (Fin 5) (Fin 5) QPhi :=
  !![2, 0, 0,  0,  0;
     0, 2, 0,  0,  0;
     0, 0, 2,  0,  0;
     0, 0, 0,  2, -1;
     0, 0, 0, -1,  2]

private theorem frob_symBasis5QPhi (i j : Fin 5) :
    frob (symBasis5QPhi i) (symBasis5QPhi j) = gramSym5 i j := by
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      (simp only [frob, symBasis5QPhi, gramSym5, Matrix.trace, Matrix.diag_apply,
        Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val, Fin.isValue, Fin.reduceFinMk, QuadraticAlgebra.re_add,
        QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, QuadraticAlgebra.re_zero,
        QuadraticAlgebra.im_zero, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
        QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; norm_num))

/-- `trans5SLToOrth` diagonalizes `gramSym5` to `6 • 1`. -/
theorem trans5_gram :
    trans5SLToOrthᵀ * gramSym5 * trans5SLToOrth = (6 : QPhi) • 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      (simp only [trans5SLToOrth, gramSym5, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_five, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val, Fin.isValue, Fin.reduceFinMk, QuadraticAlgebra.re_add,
        QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, QuadraticAlgebra.re_zero,
        QuadraticAlgebra.im_zero, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
        QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; norm_num))

/-- **Orthogonal 5D irreducible representation `orthRep5QPhi : A₅ →* GL₅(ℚ(φ))`** (landing in
`SO₅(ℤ[1/6, φ])`), obtained from `symTracelessRep5QPhi` via `trans5SLToOrth`. -/
noncomputable def orthRep5QPhi :
    alternatingGroup (Fin 5) →* Matrix.GeneralLinearGroup (Fin 5) QPhi where
  toFun g :=
    { val := trans5OrthToSL * (symTracelessRep5QPhi g).val * trans5SLToOrth
      inv := trans5OrthToSL * (symTracelessRep5QPhi g⁻¹).val * trans5SLToOrth
      val_inv := by
        calc trans5OrthToSL * (symTracelessRep5QPhi g).val * trans5SLToOrth *
              (trans5OrthToSL * (symTracelessRep5QPhi g⁻¹).val * trans5SLToOrth)
            = trans5OrthToSL * ((symTracelessRep5QPhi g).val *
                ((trans5SLToOrth * trans5OrthToSL) * (symTracelessRep5QPhi g⁻¹).val)) *
                trans5SLToOrth := by simp only [Matrix.mul_assoc]
          _ = 1 := by
                have h := congrArg Units.val (map_mul symTracelessRep5QPhi g g⁻¹)
                simp only [mul_inv_cancel, map_one, Units.val_one, Units.val_mul] at h
                rw [trans5SLToOrth_mul, Matrix.one_mul, ← h, Matrix.mul_one, trans5OrthToSL_mul]
      inv_val := by
        calc trans5OrthToSL * (symTracelessRep5QPhi g⁻¹).val * trans5SLToOrth *
              (trans5OrthToSL * (symTracelessRep5QPhi g).val * trans5SLToOrth)
            = trans5OrthToSL * ((symTracelessRep5QPhi g⁻¹).val *
                ((trans5SLToOrth * trans5OrthToSL) * (symTracelessRep5QPhi g).val)) *
                trans5SLToOrth := by simp only [Matrix.mul_assoc]
          _ = 1 := by
                have h := congrArg Units.val (map_mul symTracelessRep5QPhi g⁻¹ g)
                simp only [inv_mul_cancel, map_one, Units.val_one, Units.val_mul] at h
                rw [trans5SLToOrth_mul, Matrix.one_mul, ← h, Matrix.mul_one, trans5OrthToSL_mul] }
  map_one' := Units.ext (by simp only [map_one, Units.val_one, Matrix.mul_one, trans5OrthToSL_mul])
  map_mul' a b := Units.ext (by
    simp only [map_mul, Units.val_mul]
    calc trans5OrthToSL * ((symTracelessRep5QPhi a).val * (symTracelessRep5QPhi b).val) *
            trans5SLToOrth
        = trans5OrthToSL * ((symTracelessRep5QPhi a).val *
            ((trans5SLToOrth * trans5OrthToSL) * (symTracelessRep5QPhi b).val)) *
            trans5SLToOrth := by rw [trans5SLToOrth_mul, Matrix.one_mul]
      _ = _ := by simp only [Matrix.mul_assoc])

/-- Explicit defining equation for `orthRep5QPhi`. -/
theorem orthRep5QPhi_val (g : alternatingGroup (Fin 5)) :
    (orthRep5QPhi g).val = trans5OrthToSL * (symTracelessRep5QPhi g).val * trans5SLToOrth := by rfl

private theorem symTracelessRep5QPhi_gram (g : alternatingGroup (Fin 5)) :
    (symTracelessRep5QPhi g).valᵀ * gramSym5 * (symTracelessRep5QPhi g).val = gramSym5 := by
  set Q := (icosahedralRepQPhi g).val
  have hQ : Qᵀ * Q = 1 := icosahedralRepQPhi_orthogonal g
  refine Matrix.ext fun i j => ?_
  have hact : ∀ k : Fin 5,
      Q * symBasis5QPhi k * Qᵀ =
        ∑ m : Fin 5, (symTracelessRep5QPhi g).val m k • symBasis5QPhi m := fun k => by
    have hsym : (Q * symBasis5QPhi k * Qᵀ)ᵀ = Q * symBasis5QPhi k * Qᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, symBasis5QPhi_symm,
        Matrix.mul_assoc]
    have htr : (Q * symBasis5QPhi k * Qᵀ).trace = 0 := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ, Matrix.one_mul, symBasis5QPhi_trace]
    exact symBasis5QPhi_repr hsym htr
  have hf : frob (Q * symBasis5QPhi i * Qᵀ) (Q * symBasis5QPhi j * Qᵀ) =
      frob (symBasis5QPhi i) (symBasis5QPhi j) := by
    simp only [frob, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    calc (Q * ((symBasis5QPhi i)ᵀ * (Qᵀ * (Q * (symBasis5QPhi j * Qᵀ))))).trace
        = (Q * ((symBasis5QPhi i)ᵀ * ((Qᵀ * Q) * (symBasis5QPhi j * Qᵀ)))).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Q * ((symBasis5QPhi i)ᵀ * symBasis5QPhi j) * Qᵀ).trace := by
            rw [hQ, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = ((symBasis5QPhi i)ᵀ * symBasis5QPhi j).trace := by
            rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ, Matrix.one_mul]
  rw [hact i, hact j] at hf
  simp only [frob, Matrix.transpose_sum, Matrix.transpose_smul, Matrix.sum_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    Finset.mul_sum] at hf
  have hfrob : ∀ x y : Fin 5, ((symBasis5QPhi x)ᵀ * symBasis5QPhi y).trace = gramSym5 x y :=
    frob_symBasis5QPhi
  have hf' : ∑ b : Fin 5, ∑ a : Fin 5, (symTracelessRep5QPhi g).val b j *
      ((symTracelessRep5QPhi g).val a i * gramSym5 a b) = gramSym5 i j := by
    simpa only [hfrob] using hf
  rw [← hf']
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  ring

/-- Every matrix in `orthRep5QPhi` is orthogonal (`Mᵀ * M = 1`). -/
theorem orthRep5QPhi_orthogonal (g : alternatingGroup (Fin 5)) :
    (orthRep5QPhi g).valᵀ * (orthRep5QPhi g).val = 1 := by
  have h6 : (6 : QPhi) • ((orthRep5QPhi g).valᵀ * (orthRep5QPhi g).val) = (6 : QPhi) • 1 := by
    calc (6 : QPhi) • ((orthRep5QPhi g).valᵀ * (orthRep5QPhi g).val)
        = (orthRep5QPhi g).valᵀ * ((6 : QPhi) • 1) * (orthRep5QPhi g).val := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = trans5SLToOrthᵀ * (symTracelessRep5QPhi g).valᵀ *
            (trans5OrthToSLᵀ * trans5SLToOrthᵀ) * gramSym5 *
            (trans5SLToOrth * trans5OrthToSL) *
            (symTracelessRep5QPhi g).val * trans5SLToOrth := by
            rw [← trans5_gram]
            change (trans5OrthToSL * (symTracelessRep5QPhi g).val * trans5SLToOrth)ᵀ * _ *
              (trans5OrthToSL * (symTracelessRep5QPhi g).val * trans5SLToOrth) = _
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = trans5SLToOrthᵀ * ((symTracelessRep5QPhi g).valᵀ * gramSym5 *
            (symTracelessRep5QPhi g).val) * trans5SLToOrth := by
            have ht : trans5OrthToSLᵀ * trans5SLToOrthᵀ = 1 := by
              rw [← Matrix.transpose_mul, trans5SLToOrth_mul, Matrix.transpose_one]
            rw [ht, trans5SLToOrth_mul]
            simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (6 : QPhi) • 1 := by rw [symTracelessRep5QPhi_gram g, trans5_gram]
  have := congrArg ((⟨1 / 6, 0⟩ : QPhi) • ·) h6
  simpa only [smul_smul, qphi_sixth_mul_six, one_smul] using this

/-! ### Section 3: Sparse `4 × 4` `ℤ[φ]` Clebsch–Gordan basis for `ρ₄ ⊗ ρ₄` -/

/-- `1` block (`dim 1`): `I₄` (norm² `4`, symmetric). -/
@[expose] def cgBasis1 : Fin 1 → Matrix (Fin 4) (Fin 4) QPhi
  | _ => 1

/-- `ρ₃` block (`dim 3`): self-dual quaternion basis (pure `{0, ±1}`, norm² `4`, skew-symmetric). -/
@[expose] def cgBasis3 : Fin 3 → Matrix (Fin 4) (Fin 4) QPhi
  | ⟨0, _⟩ => !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]
  | ⟨1, _⟩ => !![0, 0, 1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, 1, 0, 0]
  | ⟨2, _⟩ => !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]

/-- `ρ₃'` block (`dim 3`): anti-self-dual quaternion basis (`-refl0 * cgBasis3 k * refl0`). -/
@[expose] def cgBasis3p : Fin 3 → Matrix (Fin 4) (Fin 4) QPhi
  | ⟨0, _⟩ => !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]
  | ⟨1, _⟩ => !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0]
  | ⟨2, _⟩ => !![0, 0, 0, 1; 0, 0, -1, 0; 0, 1, 0, 0; -1, 0, 0, 0]

/-- `ρ₄` block (`dim 4`): symmetric traceless basis (norm² `12`). -/
@[expose] def cgBasis4 : Fin 4 → Matrix (Fin 4) (Fin 4) QPhi
  | ⟨0, _⟩ => !![3, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]
  | ⟨1, _⟩ => !![0, -1, 0, 0; -1, 0, 0, 0; 0, 0, 0, sqrt5; 0, 0, sqrt5, 0]
  | ⟨2, _⟩ => !![0, 0, -1, 0; 0, 0, 0, sqrt5; -1, 0, 0, 0; 0, sqrt5, 0, 0]
  | ⟨3, _⟩ => !![0, 0, 0, -1; 0, 0, sqrt5, 0; 0, sqrt5, 0, 0; -1, 0, 0, 0]

/-- `ρ₅` block (`dim 5`): symmetric traceless basis matching `symTracelessRep5QPhi` verbatim. -/
@[expose] def cgBasis5SL : Fin 5 → Matrix (Fin 4) (Fin 4) QPhi
  | ⟨0, _⟩ => !![0, 0, 0, sqrt5; 0, 0, 1, 0; 0, 1, 0, 0; sqrt5, 0, 0, 0]
  | ⟨1, _⟩ => !![0, 0, sqrt5, 0; 0, 0, 0, 1; sqrt5, 0, 0, 0; 0, 1, 0, 0]
  | ⟨2, _⟩ => !![0, sqrt5, 0, 0; sqrt5, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]
  | ⟨3, _⟩ => !![0, 0, 0, 0; 0, ⟨-1, -1⟩, 0, 0; 0, 0, ⟨2, -1⟩, 0; 0, 0, 0, ⟨-1, 2⟩]
  | ⟨4, _⟩ => !![0, 0, 0, 0; 0, ⟨-1, 2⟩, 0, 0; 0, 0, ⟨-1, -1⟩, 0; 0, 0, 0, ⟨2, -1⟩]

/-- Each `cgBasis3 k` is skew-symmetric. -/
theorem cgBasis3_skew (k : Fin 3) : (cgBasis3 k)ᵀ = -cgBasis3 k := by
  refine Matrix.ext fun i j => ?_
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    (simp only [cgBasis3, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.cons_val, Fin.isValue, Fin.reduceFinMk, neg_neg, neg_zero])

/-- Each `cgBasis3p k` is skew-symmetric. -/
theorem cgBasis3p_skew (k : Fin 3) : (cgBasis3p k)ᵀ = -cgBasis3p k := by
  refine Matrix.ext fun i j => ?_
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    (simp only [cgBasis3p, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.cons_val, Fin.isValue, Fin.reduceFinMk, neg_neg, neg_zero])

/-- Each `cgBasis4 k` is symmetric. -/
theorem cgBasis4_symm (k : Fin 4) : (cgBasis4 k)ᵀ = cgBasis4 k := by
  refine Matrix.ext fun i j => ?_
  fin_cases k <;> fin_cases i <;> fin_cases j <;> rfl

/-- Each `cgBasis5SL k` is symmetric. -/
theorem cgBasis5SL_symm (k : Fin 5) : (cgBasis5SL k)ᵀ = cgBasis5SL k := by
  refine Matrix.ext fun i j => ?_
  fin_cases k <;> fin_cases i <;> fin_cases j <;> rfl

/-- Each `cgBasis4 k` is traceless. -/
theorem cgBasis4_trace (k : Fin 4) : (cgBasis4 k).trace = 0 := by
  fin_cases k <;>
    (apply QuadraticAlgebra.ext <;>
      (simp only [cgBasis4, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.cons_val, Fin.isValue,
        QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_neg,
        QuadraticAlgebra.im_neg, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_ofNat,
        QuadraticAlgebra.im_ofNat]; norm_num))

/-- Each `cgBasis5SL k` is traceless. -/
theorem cgBasis5SL_trace (k : Fin 5) : (cgBasis5SL k).trace = 0 := by
  fin_cases k <;>
    (apply QuadraticAlgebra.ext <;>
      (simp only [cgBasis5SL, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.cons_val, Fin.isValue,
        QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_zero,
        QuadraticAlgebra.im_zero]; norm_num))

private theorem refl0_mul_mul_refl0_apply (M : Matrix (Fin 4) (Fin 4) QPhi) (i j : Fin 4) :
    (refl0 * M * refl0) i j =
      (if i = 0 then (-1 : QPhi) else 1) * M i j * (if j = 0 then (-1 : QPhi) else 1) := by
  fin_cases i <;> fin_cases j <;>
    simp only [refl0, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
      Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, one_mul,
      mul_one, add_zero, zero_add]

/-- Conjugating `cgBasis3 k` by `refl0` yields `-cgBasis3p k`. -/
theorem refl0_cgBasis3_refl0 (k : Fin 3) :
    refl0 * cgBasis3 k * refl0 = -cgBasis3p k := by
  refine Matrix.ext fun i j => ?_
  rw [refl0_mul_mul_refl0_apply]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      (simp only [cgBasis3, cgBasis3p, Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
        Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
        QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, QuadraticAlgebra.re_one,
        QuadraticAlgebra.im_one]; norm_num))

/-- `cgBasis3 k` has rational (integer) entries fixed by `galoisConj`. -/
theorem map_galoisConj_cgBasis3 (k : Fin 3) :
    (cgBasis3 k).map galoisConj = cgBasis3 k := by
  refine Matrix.ext fun i j => ?_
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp only [Matrix.map_apply, cgBasis3, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
      Fin.isValue, Fin.reduceFinMk, map_zero, map_one, map_neg]

/-- Conjugating `cgBasis4 k` by `refl0` acts by `galoisConj` up to sign `±1`. -/
theorem refl0_cgBasis4_refl0 (k : Fin 4) :
    refl0 * cgBasis4 k * refl0 =
      (if k = 0 then (1 : QPhi) else -1) • (cgBasis4 k).map galoisConj := by
  refine Matrix.ext fun i j => ?_
  rw [refl0_mul_mul_refl0_apply]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      (simp only [cgBasis4, sqrt5, galoisConj, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
        Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
        QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, QuadraticAlgebra.re_one,
        QuadraticAlgebra.im_one, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; norm_num))

/-! #### Gram matrices and pairwise orthogonality of the 5 sparse blocks -/

/-- Frobenius Gram matrix of `cgBasis3` is `4 • 1`. -/
theorem frob_cgBasis3 (i j : Fin 3) :
    frob (cgBasis3 i) (cgBasis3 j) = if i = j then 4 else 0 := by
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      (simp only [frob, cgBasis3, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
        Fin.isValue, Fin.reduceFinMk, ↓reduceIte, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_neg,
        QuadraticAlgebra.im_neg, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_ofNat,
        QuadraticAlgebra.im_ofNat]; norm_num))

/-- Frobenius Gram matrix of `cgBasis3p` is `4 • 1`. -/
theorem frob_cgBasis3p (i j : Fin 3) :
    frob (cgBasis3p i) (cgBasis3p j) = if i = j then 4 else 0 := by
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      (simp only [frob, cgBasis3p, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
        Fin.isValue, Fin.reduceFinMk, ↓reduceIte, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_neg,
        QuadraticAlgebra.im_neg, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_ofNat,
        QuadraticAlgebra.im_ofNat]; norm_num))

/-- `cgBasis3` and `cgBasis3p` are Frobenius-orthogonal. -/
theorem frob_cgBasis3_3p (i j : Fin 3) :
    frob (cgBasis3 i) (cgBasis3p j) = 0 := by
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      (simp only [frob, cgBasis3, cgBasis3p, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
        Fin.isValue, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_neg,
        QuadraticAlgebra.im_neg, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]; norm_num))

/-- Frobenius Gram matrix of `cgBasis4` is `12 • 1`. -/
theorem frob_cgBasis4 (i j : Fin 4) :
    frob (cgBasis4 i) (cgBasis4 j) = if i = j then 12 else 0 := by
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      (simp only [frob, cgBasis4, sqrt5, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
        Fin.isValue, Fin.reduceFinMk, ↓reduceIte, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_neg,
        QuadraticAlgebra.im_neg, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_ofNat,
        QuadraticAlgebra.im_ofNat]; norm_num))

/-- Frobenius Gram matrix of `cgBasis5SL` is `6 • gramSym5`. -/
theorem frob_cgBasis5SL (i j : Fin 5) :
    frob (cgBasis5SL i) (cgBasis5SL j) = (6 : QPhi) * gramSym5 i j := by
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      (simp only [frob, cgBasis5SL, gramSym5, sqrt5, Matrix.trace, Matrix.diag_apply,
        Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val, Fin.isValue, Fin.reduceFinMk, QuadraticAlgebra.re_add,
        QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, QuadraticAlgebra.re_zero,
        QuadraticAlgebra.im_zero, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
        QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; norm_num))

/-- `cgBasis4` and `cgBasis5SL` are Frobenius-orthogonal. -/
theorem frob_cgBasis4_5SL (i : Fin 4) (j : Fin 5) :
    frob (cgBasis4 i) (cgBasis5SL j) = 0 := by
  fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      (simp only [frob, cgBasis4, cgBasis5SL, sqrt5, Matrix.trace, Matrix.diag_apply,
        Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val, Fin.isValue, QuadraticAlgebra.re_add,
        QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, QuadraticAlgebra.re_zero,
        QuadraticAlgebra.im_zero, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
        QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; norm_num))

/-! #### Exact `A₅`-equivariance of all 5 blocks -/

private theorem packCols4_intertwines_of_gens {d : ℕ}
    (B : Fin d → Matrix (Fin 4) (Fin 4) QPhi)
    (ρ : alternatingGroup (Fin 5) →* Matrix.GeneralLinearGroup (Fin d) QPhi)
    (hp2 : ∀ k, (orthRep4A4QPhi p2Alt).val * B k * (orthRep4A4QPhi p2Alt).valᵀ =
      ∑ m : Fin d, (ρ p2Alt).val m k • B m)
    (hp3 : ∀ k, (orthRep4A4QPhi p3Alt).val * B k * (orthRep4A4QPhi p3Alt).valᵀ =
      ∑ m : Fin d, (ρ p3Alt).val m k • B m)
    (hp5 : ∀ k, (orthRep4A4QPhi p5Alt).val * B k * (orthRep4A4QPhi p5Alt).valᵀ =
      ∑ m : Fin d, (ρ p5Alt).val m k • B m)
    (g : alternatingGroup (Fin 5)) :
    (tensorSq4 orthRep4A4QPhi g).val * packCols4 B = packCols4 B * (ρ g).val := by
  refine intertwines_of_gens (tensorSq4 orthRep4A4QPhi) ρ (packCols4 B) ?_ ?_ ?_ g
  · rw [show (tensorSq4 orthRep4A4QPhi p2Alt).val =
        kron4 (orthRep4A4QPhi p2Alt).val (orthRep4A4QPhi p2Alt).val from rfl,
      kron4_mul_packCols4, packCols4_mul]; congr 1; exact funext hp2
  · rw [show (tensorSq4 orthRep4A4QPhi p3Alt).val =
        kron4 (orthRep4A4QPhi p3Alt).val (orthRep4A4QPhi p3Alt).val from rfl,
      kron4_mul_packCols4, packCols4_mul]; congr 1; exact funext hp3
  · rw [show (tensorSq4 orthRep4A4QPhi p5Alt).val =
        kron4 (orthRep4A4QPhi p5Alt).val (orthRep4A4QPhi p5Alt).val from rfl,
      kron4_mul_packCols4, packCols4_mul]; congr 1; exact funext hp5

private theorem p2_conj_apply (M : Matrix (Fin 4) (Fin 4) QPhi) (i j : Fin 4) :
    ((orthRep4A4QPhi p2Alt).val * M * (orthRep4A4QPhi p2Alt).valᵀ) i j =
      (if i.val < 2 then (1 : QPhi) else -1) * M i j *
        (if j.val < 2 then (1 : QPhi) else -1) := by
  rw [orthRep4A4QPhi_p2Alt]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.cons_val, Fin.isValue, Fin.reduceFinMk, Nat.reduceLT, ↓reduceIte, mul_zero, zero_mul,
      one_mul, mul_one, add_zero, zero_add]

private def p3PermIdx : Fin 4 → Fin 4
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2

private theorem p3_conj_apply (M : Matrix (Fin 4) (Fin 4) QPhi) (i j : Fin 4) :
    ((orthRep4A4QPhi p3Alt).val * M * (orthRep4A4QPhi p3Alt).valᵀ) i j =
      M (p3PermIdx i) (p3PermIdx j) := by
  rw [orthRep4A4QPhi_p3Alt]
  fin_cases i <;> fin_cases j <;>
    simp only [p3PermIdx, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val, Fin.isValue, Fin.reduceFinMk, mul_zero, zero_mul,
      one_mul, mul_one, add_zero, zero_add]

/-- Block `1`: `ρ₄(g) * I₄ * ρ₄(g)ᵀ = I₄` for all `g ∈ A₅`. -/
theorem cgBasis1_intertwines (g : alternatingGroup (Fin 5)) :
    (tensorSq4 orthRep4A4QPhi g).val * packCols4 cgBasis1 = packCols4 cgBasis1 := by
  rw [show (tensorSq4 orthRep4A4QPhi g).val =
      kron4 (orthRep4A4QPhi g).val (orthRep4A4QPhi g).val from rfl,
    kron4_mul_packCols4]
  congr 1; funext k
  simp only [cgBasis1, Matrix.mul_one]
  exact mul_eq_one_comm.mp (orthRep4A4QPhi_orthogonal g)

private theorem cgBasis3_p2 (k : Fin 3) :
    (orthRep4A4QPhi p2Alt).val * cgBasis3 k * (orthRep4A4QPhi p2Alt).valᵀ =
      ∑ m : Fin 3, (Matrix.SpecialLinearGroup.toGL.comp icosahedralRepQPhi p2Alt).val m k •
        cgBasis3 m := by
  refine Matrix.ext fun i j => ?_
  change ((orthRep4A4QPhi p2Alt).val * cgBasis3 k * (orthRep4A4QPhi p2Alt).valᵀ) i j =
    (∑ m : Fin 3, (icosahedralRepQPhi p2Alt).val m k • cgBasis3 m) i j
  rw [p2_conj_apply, icosahedralRepQPhi_p2Alt]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      (simp only [cgBasis3, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.cons_val, Fin.isValue, Fin.reduceFinMk, Nat.reduceLT,
        ↓reduceIte, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
        QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, QuadraticAlgebra.re_one,
        QuadraticAlgebra.im_one]; norm_num))

private theorem cgBasis3_p3 (k : Fin 3) :
    (orthRep4A4QPhi p3Alt).val * cgBasis3 k * (orthRep4A4QPhi p3Alt).valᵀ =
      ∑ m : Fin 3, (Matrix.SpecialLinearGroup.toGL.comp icosahedralRepQPhi p3Alt).val m k •
        cgBasis3 m := by
  refine Matrix.ext fun i j => ?_
  change ((orthRep4A4QPhi p3Alt).val * cgBasis3 k * (orthRep4A4QPhi p3Alt).valᵀ) i j =
    (∑ m : Fin 3, (icosahedralRepQPhi p3Alt).val m k • cgBasis3 m) i j
  rw [p3_conj_apply, icosahedralRepQPhi_p3Alt]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      (simp only [cgBasis3, p3PermIdx, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val, Fin.isValue,
        Fin.reduceFinMk, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
        QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, QuadraticAlgebra.re_one,
        QuadraticAlgebra.im_one]; norm_num))

private theorem cgBasis3_p5 (k : Fin 3) :
    (orthRep4A4QPhi p5Alt).val * cgBasis3 k * (orthRep4A4QPhi p5Alt).valᵀ =
      ∑ m : Fin 3, (Matrix.SpecialLinearGroup.toGL.comp icosahedralRepQPhi p5Alt).val m k •
        cgBasis3 m := by
  refine Matrix.ext fun i j => ?_
  change ((orthRep4A4QPhi p5Alt).val * cgBasis3 k * (orthRep4A4QPhi p5Alt).valᵀ) i j =
    (∑ m : Fin 3, (icosahedralRepQPhi p5Alt).val m k • cgBasis3 m) i j
  rw [orthRep4A4QPhi_p5Alt, icosahedralRepQPhi_p5Alt]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      (simp only [cgBasis3, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val, Fin.isValue, Fin.reduceFinMk, QuadraticAlgebra.re_add,
        QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, QuadraticAlgebra.re_zero,
        QuadraticAlgebra.im_zero, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]; norm_num))

/-- Block `ρ₃`: `cgBasis3` intertwines `icosahedralRepQPhi` into
`orthRep4A4QPhi ⊗ orthRep4A4QPhi`. -/
theorem cgBasis3_intertwines (g : alternatingGroup (Fin 5)) :
    (tensorSq4 orthRep4A4QPhi g).val * packCols4 cgBasis3 =
      packCols4 cgBasis3 * (Matrix.SpecialLinearGroup.toGL.comp icosahedralRepQPhi g).val :=
  packCols4_intertwines_of_gens cgBasis3 (Matrix.SpecialLinearGroup.toGL.comp icosahedralRepQPhi)
    cgBasis3_p2 cgBasis3_p3 cgBasis3_p5 g

/-- Block `ρ₃'`: deduced from `cgBasis3_intertwines` via Galois conjugation and `refl0` (zero
extra matrix checks!). -/
theorem cgBasis3p_intertwines (g : alternatingGroup (Fin 5)) :
    (tensorSq4 orthRep4A4QPhi g).val * packCols4 cgBasis3p =
      packCols4 cgBasis3p *
        (Matrix.SpecialLinearGroup.toGL.comp icosahedralGalRepQPhi g).val := by
  rw [show (tensorSq4 orthRep4A4QPhi g).val =
      kron4 (orthRep4A4QPhi g).val (orthRep4A4QPhi g).val from rfl,
    kron4_mul_packCols4, packCols4_mul]
  congr 1; funext k
  have h3 : (orthRep4A4QPhi g).val * cgBasis3 k * (orthRep4A4QPhi g).valᵀ =
      ∑ m : Fin 3, (icosahedralRepQPhi g).val m k • cgBasis3 m := by
    have h := cgBasis3_intertwines g
    rw [show (tensorSq4 orthRep4A4QPhi g).val =
        kron4 (orthRep4A4QPhi g).val (orthRep4A4QPhi g).val from rfl,
      kron4_mul_packCols4, packCols4_mul] at h
    refine Matrix.ext fun i j => ?_
    have hEntry := congrFun (congrFun h (idx16 (i, j))) k
    simp only [packCols4, Matrix.of_apply, Equiv.symm_apply_apply] at hEntry
    exact hEntry
  have hgal := congrArg (Matrix.map · galoisConj) h3
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, map_galoisConj_orthRep4A4QPhi,
    map_galoisConj_cgBasis3, Matrix.transpose_mul, Matrix.transpose_mul, refl0_symm] at hgal
  have hrhs : (∑ m : Fin 3, (icosahedralRepQPhi g).val m k • cgBasis3 m).map galoisConj =
      ∑ m : Fin 3, galoisConj ((icosahedralRepQPhi g).val m k) • cgBasis3 m := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
      map_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    exact congrFun (congrFun (map_galoisConj_cgBasis3 m) i) j
  rw [hrhs] at hgal
  have hconj := congrArg (fun M => refl0 * M * refl0) hgal
  have hl : refl0 * (refl0 * (orthRep4A4QPhi g).val * refl0 * cgBasis3 k *
      (refl0 * ((orthRep4A4QPhi g).valᵀ * refl0))) * refl0 =
      -((orthRep4A4QPhi g).val * cgBasis3p k * (orthRep4A4QPhi g).valᵀ) := by
    calc refl0 * (refl0 * (orthRep4A4QPhi g).val * refl0 * cgBasis3 k *
            (refl0 * ((orthRep4A4QPhi g).valᵀ * refl0))) * refl0
        = (refl0 * refl0) * (orthRep4A4QPhi g).val * (refl0 * cgBasis3 k * refl0) *
            (orthRep4A4QPhi g).valᵀ * (refl0 * refl0) := by simp only [Matrix.mul_assoc]
      _ = (orthRep4A4QPhi g).val * (-cgBasis3p k) * (orthRep4A4QPhi g).valᵀ := by
            rw [refl0_sq, Matrix.one_mul, Matrix.mul_one, refl0_cgBasis3_refl0]
      _ = -((orthRep4A4QPhi g).val * cgBasis3p k * (orthRep4A4QPhi g).valᵀ) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul]
  have hr : refl0 * (∑ m : Fin 3, galoisConj ((icosahedralRepQPhi g).val m k) • cgBasis3 m) *
      refl0 = -∑ m : Fin 3, galoisConj ((icosahedralRepQPhi g).val m k) • cgBasis3p m := by
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      refl0_cgBasis3_refl0, smul_neg, Finset.sum_neg_distrib]
  rw [hl, hr, neg_inj] at hconj
  exact hconj

private theorem cgBasis4_p2 (k : Fin 4) :
    (orthRep4A4QPhi p2Alt).val * cgBasis4 k * (orthRep4A4QPhi p2Alt).valᵀ =
      ∑ m : Fin 4, (orthRep4A4QPhi p2Alt).val m k • cgBasis4 m := by
  refine Matrix.ext fun i j => ?_
  rw [p2_conj_apply, orthRep4A4QPhi_p2Alt]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      (simp only [cgBasis4, sqrt5, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val, Fin.isValue,
        Fin.reduceFinMk, Nat.reduceLT, ↓reduceIte, QuadraticAlgebra.re_add,
        QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, QuadraticAlgebra.re_zero,
        QuadraticAlgebra.im_zero, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
        QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; norm_num))

private theorem cgBasis4_p3 (k : Fin 4) :
    (orthRep4A4QPhi p3Alt).val * cgBasis4 k * (orthRep4A4QPhi p3Alt).valᵀ =
      ∑ m : Fin 4, (orthRep4A4QPhi p3Alt).val m k • cgBasis4 m := by
  refine Matrix.ext fun i j => ?_
  rw [p3_conj_apply, orthRep4A4QPhi_p3Alt]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      (simp only [cgBasis4, p3PermIdx, sqrt5, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val, Fin.isValue,
        Fin.reduceFinMk, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
        QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, QuadraticAlgebra.re_one,
        QuadraticAlgebra.im_one, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; norm_num))

private theorem sym_mat4_conj_eq_sum {d : ℕ}
    {A : Matrix (Fin 4) (Fin 4) QPhi} {B : Fin d → Matrix (Fin 4) (Fin 4) QPhi}
    {M : Matrix (Fin d) (Fin d) QPhi} (hB : ∀ m, (B m)ᵀ = B m) (k : Fin d)
    (h : ∀ i j : Fin 4, i ≤ j → (A * B k * Aᵀ) i j = (∑ m : Fin d, M m k • B m) i j) :
    A * B k * Aᵀ = ∑ m : Fin d, M m k • B m := by
  have hX : (A * B k * Aᵀ)ᵀ = A * B k * Aᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hB, Matrix.mul_assoc]
  have hY : (∑ m : Fin d, M m k • B m)ᵀ = ∑ m : Fin d, M m k • B m := by
    simp only [Matrix.transpose_sum, Matrix.transpose_smul, hB]
  refine Matrix.ext fun i j => ?_
  rcases le_total i j with hij | hji
  · exact h i j hij
  · calc (A * B k * Aᵀ) i j = (A * B k * Aᵀ)ᵀ j i := rfl
      _ = (A * B k * Aᵀ) j i := congrFun (congrFun hX j) i
      _ = (∑ m : Fin d, M m k • B m) j i := h j i hji
      _ = (∑ m : Fin d, M m k • B m)ᵀ j i := (congrFun (congrFun hY j) i).symm
      _ = (∑ m : Fin d, M m k • B m) i j := rfl

private theorem cgBasis4_p5 (k : Fin 4) :
    (orthRep4A4QPhi p5Alt).val * cgBasis4 k * (orthRep4A4QPhi p5Alt).valᵀ =
      ∑ m : Fin 4, (orthRep4A4QPhi p5Alt).val m k • cgBasis4 m := by
  refine sym_mat4_conj_eq_sum cgBasis4_symm k fun i j hij => ?_
  rw [orthRep4A4QPhi_p5Alt]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    first
    | (exfalso; revert hij; decide)
    | (apply QuadraticAlgebra.ext <;>
        (simp only [cgBasis4, sqrt5, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply,
          Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
          Fin.isValue, Fin.reduceFinMk, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
          QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_neg,
          QuadraticAlgebra.im_neg, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero,
          QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_ofNat,
          QuadraticAlgebra.im_ofNat]; norm_num))

/-- Block `ρ₄`: `cgBasis4` intertwines `orthRep4A4QPhi` into `orthRep4A4QPhi ⊗ orthRep4A4QPhi`. -/
theorem cgBasis4_intertwines (g : alternatingGroup (Fin 5)) :
    (tensorSq4 orthRep4A4QPhi g).val * packCols4 cgBasis4 =
      packCols4 cgBasis4 * (orthRep4A4QPhi g).val :=
  packCols4_intertwines_of_gens cgBasis4 orthRep4A4QPhi cgBasis4_p2 cgBasis4_p3 cgBasis4_p5 g

private theorem symTracelessRep5QPhi_gens :
    (symTracelessRep5QPhi p2Alt).val =
      !![-1, 0, 0, 0, 0;
          0,-1, 0, 0, 0;
          0, 0, 1, 0, 0;
          0, 0, 0, 1, 0;
          0, 0, 0, 0, 1] ∧
    (symTracelessRep5QPhi p3Alt).val =
      !![0, 1, 0, 0,  0;
         0, 0, 1, 0,  0;
         1, 0, 0, 0,  0;
         0, 0, 0, 0, -1;
         0, 0, 0, 1, -1] ∧
    (symTracelessRep5QPhi p5Alt).val =
      !![⟨-1 / 2, 0⟩, ⟨1 / 2, 0⟩, 0, ⟨1 / 4, 1 / 4⟩, ⟨1 / 4, -1 / 2⟩;
         ⟨1 / 2, 0⟩, 0, ⟨-1 / 2, 0⟩, ⟨1 / 2, -1 / 4⟩, ⟨-1 / 4, -1 / 4⟩;
         0, ⟨1 / 2, 0⟩, ⟨1 / 2, 0⟩, ⟨1 / 4, -1 / 2⟩, ⟨-1 / 2, 1 / 4⟩;
         ⟨-1 / 2, 0⟩, ⟨-1 / 2, 1 / 2⟩, ⟨0, -1 / 2⟩, ⟨1 / 4, -1 / 2⟩, ⟨0, 1 / 4⟩;
         ⟨-1 / 2, 1 / 2⟩, ⟨0, 1 / 2⟩, ⟨-1 / 2, 0⟩, ⟨1 / 4, -1 / 4⟩, ⟨-1 / 4, 1 / 2⟩] := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (refine Matrix.ext fun i j => ?_;
      change symCoord5QPhi ((icosahedralRepQPhi _).val * symBasis5QPhi j *
        (icosahedralRepQPhi _).valᵀ) i = _;
      (first
        | rw [icosahedralRepQPhi_p2Alt]
        | rw [icosahedralRepQPhi_p3Alt]
        | rw [icosahedralRepQPhi_p5Alt]);
      fin_cases i <;> fin_cases j <;>
        (apply QuadraticAlgebra.ext <;>
          (simp only [symCoord5QPhi, symBasis5QPhi, Matrix.mul_apply, Matrix.transpose_apply,
            Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val, Fin.isValue,
            Fin.reduceFinMk, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
            QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_neg,
            QuadraticAlgebra.im_neg, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero,
            QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]; norm_num)))

/-- Explicit generator matrix of `symTracelessRep5QPhi` on `p2Alt`. -/
theorem symTracelessRep5QPhi_p2Alt :
    (symTracelessRep5QPhi p2Alt).val =
      !![-1, 0, 0, 0, 0;
          0,-1, 0, 0, 0;
          0, 0, 1, 0, 0;
          0, 0, 0, 1, 0;
          0, 0, 0, 0, 1] := symTracelessRep5QPhi_gens.1

/-- Explicit generator matrix of `symTracelessRep5QPhi` on `p3Alt`. -/
theorem symTracelessRep5QPhi_p3Alt :
    (symTracelessRep5QPhi p3Alt).val =
      !![0, 1, 0, 0,  0;
         0, 0, 1, 0,  0;
         1, 0, 0, 0,  0;
         0, 0, 0, 0, -1;
         0, 0, 0, 1, -1] := symTracelessRep5QPhi_gens.2.1

/-- Explicit generator matrix of `symTracelessRep5QPhi` on `p5Alt`. -/
theorem symTracelessRep5QPhi_p5Alt :
    (symTracelessRep5QPhi p5Alt).val =
      !![⟨-1 / 2, 0⟩, ⟨1 / 2, 0⟩, 0, ⟨1 / 4, 1 / 4⟩, ⟨1 / 4, -1 / 2⟩;
         ⟨1 / 2, 0⟩, 0, ⟨-1 / 2, 0⟩, ⟨1 / 2, -1 / 4⟩, ⟨-1 / 4, -1 / 4⟩;
         0, ⟨1 / 2, 0⟩, ⟨1 / 2, 0⟩, ⟨1 / 4, -1 / 2⟩, ⟨-1 / 2, 1 / 4⟩;
         ⟨-1 / 2, 0⟩, ⟨-1 / 2, 1 / 2⟩, ⟨0, -1 / 2⟩, ⟨1 / 4, -1 / 2⟩, ⟨0, 1 / 4⟩;
         ⟨-1 / 2, 1 / 2⟩, ⟨0, 1 / 2⟩, ⟨-1 / 2, 0⟩, ⟨1 / 4, -1 / 4⟩, ⟨-1 / 4, 1 / 2⟩] :=
  symTracelessRep5QPhi_gens.2.2

private theorem cgBasis5SL_p2 (k : Fin 5) :
    (orthRep4A4QPhi p2Alt).val * cgBasis5SL k * (orthRep4A4QPhi p2Alt).valᵀ =
      ∑ m : Fin 5, (symTracelessRep5QPhi p2Alt).val m k • cgBasis5SL m := by
  refine Matrix.ext fun i j => ?_
  rw [p2_conj_apply, symTracelessRep5QPhi_p2Alt]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      (simp only [cgBasis5SL, sqrt5, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.sum_univ_five, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val, Fin.isValue,
        Fin.reduceFinMk, Nat.reduceLT, ↓reduceIte, QuadraticAlgebra.re_add,
        QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, QuadraticAlgebra.re_zero,
        QuadraticAlgebra.im_zero, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]; norm_num))

private theorem cgBasis5SL_p3 (k : Fin 5) :
    (orthRep4A4QPhi p3Alt).val * cgBasis5SL k * (orthRep4A4QPhi p3Alt).valᵀ =
      ∑ m : Fin 5, (symTracelessRep5QPhi p3Alt).val m k • cgBasis5SL m := by
  refine Matrix.ext fun i j => ?_
  rw [p3_conj_apply, symTracelessRep5QPhi_p3Alt]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    (apply QuadraticAlgebra.ext <;>
      (simp only [cgBasis5SL, p3PermIdx, sqrt5, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.sum_univ_five, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val, Fin.isValue,
        Fin.reduceFinMk, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
        QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, QuadraticAlgebra.re_one,
        QuadraticAlgebra.im_one]; norm_num))

private theorem cgBasis5SL_p5 (k : Fin 5) :
    (orthRep4A4QPhi p5Alt).val * cgBasis5SL k * (orthRep4A4QPhi p5Alt).valᵀ =
      ∑ m : Fin 5, (symTracelessRep5QPhi p5Alt).val m k • cgBasis5SL m := by
  refine sym_mat4_conj_eq_sum cgBasis5SL_symm k fun i j hij => ?_
  rw [orthRep4A4QPhi_p5Alt, symTracelessRep5QPhi_p5Alt]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    first
    | (exfalso; revert hij; decide)
    | (apply QuadraticAlgebra.ext <;>
        (simp only [cgBasis5SL, sqrt5, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply,
          Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four, Fin.sum_univ_five, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Matrix.cons_val, Fin.isValue, Fin.reduceFinMk, mul_zero, zero_mul, mul_one, one_mul,
          add_zero, zero_add, QuadraticAlgebra.re_add,
          QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
          QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero]; norm_num))

/-- Block `ρ₅`: `cgBasis5SL` intertwines `symTracelessRep5QPhi` into
`orthRep4A4QPhi ⊗ orthRep4A4QPhi`. -/
theorem cgBasis5SL_intertwines (g : alternatingGroup (Fin 5)) :
    (tensorSq4 orthRep4A4QPhi g).val * packCols4 cgBasis5SL =
      packCols4 cgBasis5SL * (symTracelessRep5QPhi g).val :=
  packCols4_intertwines_of_gens cgBasis5SL symTracelessRep5QPhi cgBasis5SL_p2 cgBasis5SL_p3
    cgBasis5SL_p5 g


end Cslib.A5CG
