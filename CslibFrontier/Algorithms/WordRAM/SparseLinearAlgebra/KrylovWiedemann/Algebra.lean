/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Algebraic Krylov Theory and Sparse Linear System Domain Types

This module defines the CSR sparse linear system domain records over `ZMod p`
(`SparseModPSystem`, `PrimeSparseSystem`, `ProjectedSparseSystem`) and establishes the
field-independent algebraic theory of vector minimal polynomials (`minpolyVec`), Krylov subspaces
(`krylovSubspace`), Krylov-separating linear functionals (`IsKrylovSeparating`), and linear
independence of Krylov iterates (`linearIndependent_krylovIterates`).

## Main definitions

* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.SparseModPSystem`,
  `SparseModPSystem.IsCanonical`, `PrimeSparseSystem`, `ProjectedSparseSystem`,
  `SparseModPSystem.toMatrix`, `SparseModPSystem.toRhs`: CSR sparse square linear systems over
  `ZMod p` and their mathematical decoding.
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.minpolyVec`: monic generator of the polynomial
  annihilator ideal of `b` under `A`.
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.krylovSubspace`: the Krylov subspace
  `span_K {A^k *ᵥ b | k < n}`.
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.IsKrylovSeparating`: scalar projection separation
  predicate for `(A, b, u)`.

## Main results

* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.minpolyVec_monic`,
  `aeval_minpolyVec_mulVec`, `aeval_mulVec_eq_zero_iff`, `natDegree_minpolyVec_le`,
  `minpolyVec_eq_of_monic_iff`, `minpolyVec_mulVec_aeval`: characterization and factorization of
  `minpolyVec`.
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.aeval_divX_sol`,
  `aeval_divX_kernel_of_coeff_zero`, `minpolyVec_coeff_zero_ne_zero_of_isUnit_det`: solution and
  nonzero kernel extraction from `(minpolyVec A b).divX`.
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.linearIndependent_krylovIterates`: linear
  independence of the first `deg (minpolyVec A b)` Krylov iterates.

## Implementation notes

* `minpolyVec` is defined as the monic normalization of `Submodule.IsPrincipal.generator` on the
  annihilator ideal in the PID `K[X]`, staying noncomputable and unexposed; clients interact with
  it through `minpolyVec_monic`, `aeval_mulVec_eq_zero_iff`, and `minpolyVec_eq_of_monic_iff`.
* `SparseModPSystem.IsCanonical` is a `Prop`-valued `structure` with named fields (`rows_lt`,
  `rhs_lt`) so downstream proofs avoid positional conjunction projections.
* The normal-form lemmas `aeval_modByMonic_mulVec_of_ann`, `mulVec_aeval_divX_eq`,
  `aeval_divX_sol`, and `aeval_divX_kernel_of_coeff_zero` factor the repeated polynomial-action
  calculations shared by the top-level headlines and Word-RAM solver.
-/

public section

namespace Cslib.Algorithms.WordRAM.SparseLinearAlgebra

open Matrix Polynomial

/-! ## Domain types -/

/-- Named domain record for a sparse square linear system `A *ᵥ x = b` over `ZMod p` in CSR
layout. -/
structure SparseModPSystem where
  /-- Matrix dimension `n`. -/
  dim : ℕ
  /-- Prime modulus `p`. -/
  modulus : ℕ
  /-- CSR row adjacency lists `(col, entryModP)` for `u : Fin dim`. -/
  rows : Fin dim → List (Fin dim × ℕ)
  /-- Right-hand side vector `b : Fin dim → ℕ`. -/
  rhs : Fin dim → ℕ

/-- A `SparseModPSystem` is canonical when every stored CSR entry and every RHS entry is already
reduced to `{0, …, S.modulus - 1}`. -/
structure SparseModPSystem.IsCanonical (S : SparseModPSystem) : Prop where
  /-- Every stored CSR entry weight is strictly less than `S.modulus`. -/
  rows_lt : ∀ (u : Fin S.dim) (e : Fin S.dim × ℕ), e ∈ S.rows u → e.snd < S.modulus
  /-- Every right-hand side entry is strictly less than `S.modulus`. -/
  rhs_lt : ∀ i : Fin S.dim, S.rhs i < S.modulus

/-- Bundled sparse linear system over a prime field `ZMod system.modulus`. -/
structure PrimeSparseSystem where
  /-- Underlying CSR sparse linear system. -/
  system : SparseModPSystem
  /-- Primality certificate for `system.modulus`. -/
  modulusPrime : system.modulus.Prime

/-- Bundled input for the deterministic single-projection Krylov step: a prime-field sparse linear
system paired with a caller-supplied scalar projection vector `proj : Fin system.dim → ℕ`. -/
structure ProjectedSparseSystem extends PrimeSparseSystem where
  /-- Caller-supplied scalar projection vector `u : Fin system.dim → ℕ`. -/
  proj : Fin system.dim → ℕ

/-- Decoded mathematical matrix `Matrix (Fin S.dim) (Fin S.dim) (ZMod S.modulus)` of `S`. -/
@[expose]
def SparseModPSystem.toMatrix (S : SparseModPSystem) :
    Matrix (Fin S.dim) (Fin S.dim) (ZMod S.modulus) :=
  Matrix.of fun i j =>
    (((S.rows i).filter fun e => decide (e.fst = j)).map fun e => (e.snd : ZMod S.modulus)).sum

/-- Decoded right-hand side vector `Fin S.dim → ZMod S.modulus`. -/
@[expose]
def SparseModPSystem.toRhs (S : SparseModPSystem) : Fin S.dim → ZMod S.modulus :=
  fun i => (S.rhs i : ZMod S.modulus)

private theorem list_sum_filter_mul {n p : ℕ} (l : List (Fin n × ℕ)) (v : Fin n → ZMod p) :
    ∑ j : Fin n, (((l.filter fun e => decide (e.fst = j)).map fun e => (e.snd : ZMod p)).sum) *
      v j = (l.map fun e => (e.snd : ZMod p) * v e.fst).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    have hterm : ∀ j : Fin n,
        ((if decide (hd.fst = j) = true then hd :: tl.filter fun e => decide (e.fst = j)
          else tl.filter fun e => decide (e.fst = j)).map
            fun e => (e.snd : ZMod p)).sum * v j =
        (if hd.fst = j then (hd.snd : ZMod p) * v j else 0) +
          ((tl.filter fun e => decide (e.fst = j)).map fun e => (e.snd : ZMod p)).sum * v j := by
      intro j
      by_cases h : hd.fst = j
      · simp [h, add_mul]
      · simp [h]
    have hstep :
        (∑ j : Fin n,
          ((if decide (hd.fst = j) = true then hd :: tl.filter fun e => decide (e.fst = j)
            else tl.filter fun e => decide (e.fst = j)).map
              fun e => (e.snd : ZMod p)).sum * v j) =
        (hd.snd : ZMod p) * v hd.fst +
          ∑ j : Fin n,
            ((tl.filter fun e => decide (e.fst = j)).map fun e => (e.snd : ZMod p)).sum * v j := by
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hstep, ih]

/-- Matrix-vector product `S.toMatrix *ᵥ v` evaluated row-by-row from the CSR adjacency list. -/
theorem SparseModPSystem.toMatrix_mulVec (S : SparseModPSystem)
    (v : Fin S.dim → ZMod S.modulus) (i : Fin S.dim) :
    (S.toMatrix *ᵥ v) i = ((S.rows i).map fun e => (e.snd : ZMod S.modulus) * v e.fst).sum := by
  simp only [mulVec, dotProduct, SparseModPSystem.toMatrix, Matrix.of_apply]
  exact list_sum_filter_mul (S.rows i) v

/-! ## Vector minimal polynomial and Krylov subspace -/

section KrylovAlgebra

variable {K : Type*} [Field K] {n : ℕ}

private def annihilatorIdeal (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) : Ideal K[X] where
  carrier := {g : K[X] | (Polynomial.aeval A g).mulVec b = 0}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq, map_add, add_mulVec] at hf hg ⊢
    rw [hf, hg, add_zero]
  smul_mem' c {g} hg := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, ← mulVec_mulVec] at hg ⊢
    rw [hg, mulVec_zero]

private theorem charpoly_mem_annihilatorIdeal (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) :
    A.charpoly ∈ annihilatorIdeal A b := by
  change (Polynomial.aeval A A.charpoly).mulVec b = 0
  rw [Matrix.aeval_self_charpoly, zero_mulVec]

/-- Monic vector minimal polynomial `f_b(X)` of `b` under `A`, defined as the normalized
(monic) generator of the annihilator ideal `{g : K[X] | (aeval A g).mulVec b = 0}`. -/
noncomputable def minpolyVec (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) : K[X] :=
  let g := Submodule.IsPrincipal.generator (annihilatorIdeal A b)
  g * C g.leadingCoeff⁻¹

private theorem generator_annihilatorIdeal_ne_zero (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) :
    Submodule.IsPrincipal.generator (annihilatorIdeal A b) ≠ 0 := fun h0 =>
  A.charpoly_monic.ne_zero <| Ideal.mem_bot.mp <| by
    have hbot : annihilatorIdeal A b = ⊥ := by
      rw [← Submodule.IsPrincipal.span_singleton_generator (annihilatorIdeal A b), h0,
        Ideal.span_singleton_eq_bot]
    exact hbot ▸ charpoly_mem_annihilatorIdeal A b

/-- `minpolyVec A b` is always monic. -/
theorem minpolyVec_monic (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) :
    (minpolyVec A b).Monic :=
  Polynomial.monic_mul_leadingCoeff_inv (generator_annihilatorIdeal_ne_zero A b)

/-- A polynomial annihilates `b` under `A` if and only if `minpolyVec A b` divides it. -/
theorem aeval_mulVec_eq_zero_iff (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) (g : K[X]) :
    (Polynomial.aeval A g).mulVec b = 0 ↔ minpolyVec A b ∣ g := by
  set gen := Submodule.IsPrincipal.generator (annihilatorIdeal A b)
  have hlc := Polynomial.leadingCoeff_ne_zero.mpr (generator_annihilatorIdeal_ne_zero A b)
  change g ∈ annihilatorIdeal A b ↔ _
  rw [← Submodule.IsPrincipal.span_singleton_generator (annihilatorIdeal A b),
    Ideal.mem_span_singleton]
  have hu : IsUnit (C gen.leadingCoeff⁻¹) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc))
  exact Associated.dvd_iff_dvd_left ⟨hu.unit, rfl⟩

/-- `minpolyVec A b` annihilates `b` under `A`. -/
theorem aeval_minpolyVec_mulVec (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) :
    (Polynomial.aeval A (minpolyVec A b)).mulVec b = 0 :=
  (aeval_mulVec_eq_zero_iff A b _).mpr dvd_rfl

/-- `minpolyVec A b` divides the characteristic polynomial of `A`. -/
theorem minpolyVec_dvd_charpoly (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) :
    minpolyVec A b ∣ A.charpoly :=
  (aeval_mulVec_eq_zero_iff A b _).mp (charpoly_mem_annihilatorIdeal A b)

/-- The degree of `minpolyVec A b` is at most the dimension `n`. -/
theorem natDegree_minpolyVec_le (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) :
    (minpolyVec A b).natDegree ≤ n := by
  simpa [Matrix.charpoly_natDegree_eq_dim] using
    Polynomial.natDegree_le_of_dvd (minpolyVec_dvd_charpoly A b) A.charpoly_monic.ne_zero

/-- Uniqueness characterization of `minpolyVec A b`: any monic polynomial dividing exactly the
annihilators of `b` under `A` equals `minpolyVec A b`. -/
theorem minpolyVec_eq_of_monic_iff (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) {f : K[X]}
    (hf : f.Monic) (hiff : ∀ g : K[X], (Polynomial.aeval A g).mulVec b = 0 ↔ f ∣ g) :
    f = minpolyVec A b :=
  Polynomial.eq_of_monic_of_associated hf (minpolyVec_monic A b) (associated_of_dvd_dvd
    ((hiff _).mp (aeval_minpolyVec_mulVec A b))
    ((aeval_mulVec_eq_zero_iff A b _).mp ((hiff _).mpr dvd_rfl)))

/-- Monomial polynomial action `(aeval A (C c * X ^ k)) *ᵥ b = c • ((A ^ k) *ᵥ b)`. -/
private theorem aeval_C_mul_X_pow_mulVec (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) (c : K)
    (k : ℕ) :
    (Polynomial.aeval A (C c * X ^ k)).mulVec b = c • ((A ^ k) *ᵥ b) := by
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, smul_mulVec]

/-- Reducing a polynomial modulo any monic annihilator `f` of `(A, b)` preserves its action on `b`.
-/
theorem aeval_modByMonic_mulVec_of_ann (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) {f : K[X]}
    (hf_ann : (Polynomial.aeval A f).mulVec b = 0) (g : K[X]) :
    (Polynomial.aeval A (g %ₘ f)).mulVec b = (Polynomial.aeval A g).mulVec b := by
  conv_rhs => rw [(Polynomial.modByMonic_add_div g f).symm, mul_comm f (g /ₘ f)]
  rw [map_add, map_mul, add_mulVec, ← mulVec_mulVec, hf_ann, mulVec_zero, add_zero]

/-- For any polynomial `f` annihilating `(A, b)`, `A *ᵥ ((aeval A f.divX) *ᵥ b) = -(f.coeff 0) • b`.
-/
theorem mulVec_aeval_divX_eq (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) {f : K[X]}
    (hann : (Polynomial.aeval A f).mulVec b = 0) :
    A *ᵥ ((Polynomial.aeval A f.divX).mulVec b) = -(f.coeff 0) • b := by
  have hdecomp : X * f.divX = f - C (f.coeff 0) :=
    eq_sub_of_add_eq (Polynomial.X_mul_divX_add f)
  calc
    A *ᵥ ((Polynomial.aeval A f.divX).mulVec b)
        = (Polynomial.aeval A (X * f.divX)).mulVec b := by
          rw [map_mul, Polynomial.aeval_X, ← mulVec_mulVec]
    _ = (Polynomial.aeval A (f - C (f.coeff 0))).mulVec b := by rw [hdecomp]
    _ = (Polynomial.aeval A f).mulVec b - (Polynomial.aeval A (C (f.coeff 0))).mulVec b := by
          rw [map_sub, sub_mulVec]
    _ = -(f.coeff 0) • b := by
          rw [hann, zero_sub, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec,
            one_mulVec, neg_smul]

/-- When `(minpolyVec A b).coeff 0 ≠ 0`, scaling `(aeval A (minpolyVec A b).divX) *ᵥ b` by
`(-(minpolyVec A b).coeff 0)⁻¹` solves `A *ᵥ x = b`. -/
theorem aeval_divX_sol (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K)
    (hc0 : (minpolyVec A b).coeff 0 ≠ 0) :
    A *ᵥ (-(minpolyVec A b).coeff 0)⁻¹ •
      (Polynomial.aeval A (minpolyVec A b).divX).mulVec b = b := by
  rw [mulVec_smul, mulVec_aeval_divX_eq A b (aeval_minpolyVec_mulVec A b), smul_smul,
    inv_mul_cancel₀ (neg_ne_zero.mpr hc0), one_smul]

/-- Factorization law for vector minimal polynomials: if `f` is monic and divides `minpolyVec A b`,
then `f * minpolyVec A ((aeval A f) *ᵥ b) = minpolyVec A b`. -/
theorem minpolyVec_mulVec_aeval (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) {f : K[X]}
    (hf_mon : f.Monic) (hf_dvd : f ∣ minpolyVec A b) :
    f * minpolyVec A ((Polynomial.aeval A f).mulVec b) = minpolyVec A b := by
  obtain ⟨q, hq⟩ := hf_dvd
  have hq_mon : q.Monic := by
    have hmon := minpolyVec_monic A b
    rw [hq] at hmon
    exact hf_mon.of_mul_monic_left hmon
  have hq_eq : q = minpolyVec A ((Polynomial.aeval A f).mulVec b) := by
    refine minpolyVec_eq_of_monic_iff A _ hq_mon fun g => ?_
    rw [mulVec_mulVec, ← map_mul, aeval_mulVec_eq_zero_iff, hq, mul_comm f q]
    exact mul_dvd_mul_iff_right hf_mon.ne_zero
  rw [← hq_eq, ← hq]

/-- Krylov subspace `span_K {A^k *ᵥ b | k < n}`. -/
@[expose]
def krylovSubspace (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) : Submodule K (Fin n → K) :=
  Submodule.span K (Set.range fun k : Fin n => (A ^ k.val) *ᵥ b)

private theorem aeval_mulVec_mem_krylovSubspace (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K)
    (g : K[X]) : (Polynomial.aeval A g).mulVec b ∈ krylovSubspace A b := by
  set r := g %ₘ A.charpoly
  have hmod : (Polynomial.aeval A g).mulVec b = (Polynomial.aeval A r).mulVec b :=
    (aeval_modByMonic_mulVec_of_ann A b (charpoly_mem_annihilatorIdeal A b) g).symm
  rw [hmod]
  by_cases hr : r = 0
  · rw [hr, map_zero, zero_mulVec]
    exact Submodule.zero_mem _
  · have hdeg : r.natDegree < n := by
      have hlt := Polynomial.degree_modByMonic_lt g A.charpoly_monic
      rw [Polynomial.degree_eq_natDegree hr,
        Polynomial.degree_eq_natDegree A.charpoly_monic.ne_zero,
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hlt
      exact WithBot.coe_lt_coe.mp hlt
    rw [r.as_sum_range_C_mul_X_pow, map_sum, sum_mulVec]
    refine Submodule.sum_mem _ fun k hk => ?_
    have hkn : k < n := lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.succ_le_of_lt hdeg)
    rw [aeval_C_mul_X_pow_mulVec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range.mpr ⟨⟨k, hkn⟩, rfl⟩))

/-- Every element of `krylovSubspace A b` is `(aeval A g).mulVec b` for some polynomial `g`. -/
theorem mem_krylovSubspace_iff_exists_aeval (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K)
    (x : Fin n → K) :
    x ∈ krylovSubspace A b ↔ ∃ g : K[X], (Polynomial.aeval A g).mulVec b = x := by
  refine ⟨fun hx => ?_, fun ⟨g, h⟩ => h ▸ aeval_mulVec_mem_krylovSubspace A b g⟩
  let S : Submodule K (Fin n → K) :=
    { carrier := {y | ∃ g : K[X], (Polynomial.aeval A g).mulVec b = y}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩
        exact ⟨g₁ + g₂, by simp [add_mulVec]⟩
      smul_mem' := by
        rintro c _ ⟨g, rfl⟩
        exact ⟨C c * g, by simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]⟩ }
  have hle : krylovSubspace A b ≤ S := by
    rw [krylovSubspace, Submodule.span_le]
    rintro y ⟨k, rfl⟩
    exact ⟨X ^ k.val, by simp⟩
  exact hle hx

/-! ## Kernel extraction and Krylov separation primitives -/

/-- When `(minpolyVec A b).coeff 0 = 0`, evaluating `(minpolyVec A b).divX` produces a nonzero
vector in `ker A`. -/
theorem aeval_divX_kernel_of_coeff_zero (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K)
    (hc0 : (minpolyVec A b).coeff 0 = 0) :
    (Polynomial.aeval A (Polynomial.divX (minpolyVec A b))).mulVec b ≠ 0 ∧
      A *ᵥ (Polynomial.aeval A (Polynomial.divX (minpolyVec A b))).mulVec b = 0 := by
  set f := minpolyVec A b
  have hf_monic : f.Monic := minpolyVec_monic A b
  have hf_ann : (Polynomial.aeval A f).mulVec b = 0 := aeval_minpolyVec_mulVec A b
  have hdecomp : X * f.divX = f := by
    have h := Polynomial.X_mul_divX_add f
    rwa [hc0, map_zero, add_zero] at h
  have hdivX_ne : f.divX ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hdecomp
    exact hf_monic.ne_zero hdecomp.symm
  have hdeg : f.divX.natDegree < f.natDegree := by
    conv_rhs => rw [← hdecomp]
    rw [Polynomial.natDegree_X_mul hdivX_ne]
    exact Nat.lt_succ_self _
  refine ⟨fun hz => ?_, ?_⟩
  · have hle : f.natDegree ≤ f.divX.natDegree :=
      Polynomial.natDegree_le_of_dvd ((aeval_mulVec_eq_zero_iff A b _).mp hz) hdivX_ne
    omega
  · rw [mulVec_aeval_divX_eq A b hf_ann, hc0, neg_zero, zero_smul]

/-- Whenever `A` is invertible, `(minpolyVec A b).coeff 0 ≠ 0`. -/
theorem minpolyVec_coeff_zero_ne_zero_of_isUnit_det (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K)
    (hdet : IsUnit A.det) : (minpolyVec A b).coeff 0 ≠ 0 := fun hc0 => by
  obtain ⟨hz_ne, hAz⟩ := aeval_divX_kernel_of_coeff_zero A b hc0
  have h := congr_arg (A⁻¹ *ᵥ ·) hAz
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, one_mulVec, mulVec_zero] at h
  exact hz_ne h

/-- A linear functional `u` is Krylov-separating for `(A, b)` when the scalar sequence
`k ↦ u ⬝ᵥ ((A ^ k) *ᵥ b)` has the same minimal polynomial as the vector sequence
`k ↦ (A ^ k) *ᵥ b`. -/
@[expose]
def IsKrylovSeparating (A : Matrix (Fin n) (Fin n) K) (b u : Fin n → K) : Prop :=
  ∀ g : K[X], (∀ k < 2 * n, (∑ j ∈ Finset.range (g.natDegree + 1),
    g.coeff j * (u ⬝ᵥ ((A ^ (k + j)) *ᵥ b))) = 0) →
      (Polynomial.aeval A g).mulVec b = 0

/-- Relating the scalar linear recurrence sum `∑ g_j * (u ⬝ᵥ A^{t+j} b)` to the projected matrix
polynomial action `u ⬝ᵥ (A^t *ᵥ (aeval A g *ᵥ b))`. -/
theorem annihilatesSeq_of_mul_vec (A : Matrix (Fin n) (Fin n) K) (b u : Fin n → K) (g : K[X])
    (t : ℕ) :
    (∑ j ∈ Finset.range (g.natDegree + 1), g.coeff j * (u ⬝ᵥ ((A ^ (t + j)) *ᵥ b))) =
      u ⬝ᵥ ((A ^ t) *ᵥ ((Polynomial.aeval A g).mulVec b)) := by
  conv_rhs => rw [g.as_sum_range_C_mul_X_pow]
  rw [map_sum, sum_mulVec, mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [aeval_C_mul_X_pow_mulVec, mulVec_smul, dotProduct_smul, smul_eq_mul, mulVec_mulVec, ← pow_add]

/-- The first `d = (minpolyVec A b).natDegree` Krylov iterates `A^0 b, …, A^{d-1} b` are linearly
independent over `K`. -/
theorem linearIndependent_krylovIterates (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) :
    LinearIndependent K (fun j : Fin (minpolyVec A b).natDegree => (A ^ j.val) *ᵥ b) := by
  set d := (minpolyVec A b).natDegree
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let g : K[X] := ∑ j : Fin d, Polynomial.monomial j.val (c j)
  have hcoeff : ∀ k, g.coeff k = if hk : k < d then c ⟨k, hk⟩ else 0 := fun k => by
    change (Polynomial.lcoeff K k) g = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩] <;> simp +contextual [Fin.ext_iff]
    · exact Finset.sum_eq_zero fun i _ => by simp [show i.val ≠ k by omega]
  have hga : (Polynomial.aeval A g).mulVec b = 0 := by
    dsimp only [g]
    rw [map_sum, sum_mulVec]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans hc
    rw [← Polynomial.C_mul_X_pow_eq_monomial, aeval_C_mul_X_pow_mulVec]
  have hg0 : g = 0 := by
    by_contra hne
    have hle1 : d ≤ g.natDegree :=
      Polynomial.natDegree_le_of_dvd ((aeval_mulVec_eq_zero_iff A b g).mp hga) hne
    have hle2 : g.natDegree ≤ d - 1 :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
        rw [hcoeff k, dite_eq_right fun h => by omega]
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 => by
      have : g = 0 := by
        ext k
        rw [hcoeff k]
        simp [hd0]
      exact hne this
    omega
  intro j
  have hj := hcoeff j.val
  simp only [j.isLt, hg0, Polynomial.coeff_zero, ↓reduceDIte] at hj
  exact hj.symm

end KrylovAlgebra

end Cslib.Algorithms.WordRAM.SparseLinearAlgebra
