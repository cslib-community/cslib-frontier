/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.CSR
public import CslibFrontier.Computability.WordRAM.Compile
public import CslibFrontier.Computability.WordRAM.Function
public import CslibFrontier.Computability.WordRAM.Heap
public import CslibFrontier.Computability.WordRAM.ListOutput
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.RingTheory.Polynomial.Basic

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.GhostLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.Subroutine
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Data.List.GetD
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Ring

/-!
# Sparse Linear Algebra on Word-RAM: Krylov Subspaces and Wiedemann Solvers

This module develops finite-field sparse linear algebra on the canonical `Cslib.WordRAM` machine
model (`Basis.standard`) using compressed-sparse-row (`Cslib.Algorithms.WordRAM.CSR`) matrix
encodings and `O(n + m)` scratch memory (breaking the `Θ(n^2)` dense elimination fill-in barrier
across all prime characteristics `p ≥ 2`, including `p = 2`).

## Calling Convention and Word-Width Preconditions

Both solvers start from standard `Cslib.WordRAM.State.init` / `Data.init` (all registers initially
`0`, `mem 0 = input.length`) on contiguous `List ℕ` encodings (`encodeWiedemannInput` and
`encodeAdaptiveInput`) with canonical `< p` entries (`SparseModPSystem.IsCanonical`), decode `n`,
`p`, and CSR offsets directly from initial memory, pack length-prefixed canonical `< p` outputs
into scratch memory, and compile via `Code.program` to halting, width-independent (`¬ReadsWidth`),
deterministic (`IsRandFree`) `Program .standard 32` machines certified via `ExecutesList` and
`Program.ComputesListInTime`.

Word-width preconditions (`Fits w`):
* Field arithmetic: `Fits w (p^2 + p + 4)` so every single-step modular product and accumulator
  `a + b * c` (with `a, b, c < p`) fits in a machine word.
* Addressing & scratch arrays: `Fits w (CSR.dbase n rows + 10 * n + 24)` for streaming Wiedemann
  and `Fits w (CSR.dbase n rows + 10 * n + 32)` for coordinate-adaptive Krylov.

## Asymptotic Complexity and Baseline Comparison

Let `n = S.dim`, `m = CSR.m S.dim S.rows` (number of stored CSR entries), `p = S.modulus`, and
`d = (minpolyVec S.toMatrix S.toRhs).natDegree ≤ n`:

| Algorithm | Word-RAM Time | Space | Scope |
|---|---|---|---|
| Dense Gaussian elim. | `Θ(n^3)` | `Θ(n^2)` (fill-in) | Unconditional, all `p` |
| Wiedemann / Massey | `O(n(n+m) + n^2)` ops/trial | `O(n+m)` | Randomized / multi-proj |
| `wiedemannStreamProgram` | `O((n+1)(n+m)+(n+1) log p)` | `10n+24` | 1-proj, self-verifying |
| `adaptiveKrylovProgram` | `O((d+1)n(n+m)+(d+1) log p)` | `10n+32` | Deterministic, `p ≥ 2` |

In particular, `wiedemannStreamProgram` formalizes a single-projection two-pass streaming Wiedemann
solver: it always verifies its candidate solution or kernel witness before setting `status = 1` or
`2` (so it never returns a false positive), and is guaranteed to return `status = 1` whenever
`IsUnit S.toMatrix.det` and `IsKrylovSeparating S.toMatrix S.toRhs u` (which is universally
non-vacuous over every field by `exists_isKrylovSeparating`). By contrast, `adaptiveKrylovProgram`
eliminates the separating-projection requirement completely across all prime characteristics
(including `p = 2`), trading `O((n + 1) n (n + m) + (n + 1) log p)` worst-case time for `O(n + m)`
space and sensitivity to small minimal-polynomial degree `d`.

## Main definitions

* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.SparseModPSystem`,
  `SparseModPSystem.IsCanonical`, `PrimeSparseSystem`, `WiedemannInstance`: CSR sparse square
  linear system `A *ᵥ x = b` modulo `p`, with decoded `toMatrix` and `toRhs`.
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.minpolyVec`,
  `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.krylovSubspace`,
  `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.IsKrylovSeparating`: monic vector minimal
  polynomial, Krylov subspace, and scalar projection separation predicate.
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.encodeWiedemannInput`,
  `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.encodeAdaptiveInput`: contiguous `List ℕ` input
  encodings for `State.init`.
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.wiedemannStreamOutput`,
  `decodeWiedemannStatus`, `decodeWiedemannVec`,
  `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.adaptiveKrylovOutput`,
  `decodeAdaptiveStatus`, `decodeAdaptiveDeg`, `decodeAdaptiveVec`, `decodeAdaptivePoly`:
  canonical `< p` output word-list specifications and decoders.
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.spmvTime`, `wiedemannStreamTime`,
  `adaptiveKrylovTime`: closed-form upper `WordRAM` instruction bounds.
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.wiedemannStreamProgram`,
  `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.adaptiveKrylovProgram`: compiled
  `Program .standard 32` solvers.

## Main results

* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.krylov_solvable_iff`: exact algebraic dichotomy
  characterizing solvability of `A *ᵥ x = b` inside `krylovSubspace A b` via
  `(minpolyVec A b).coeff 0 ≠ 0`, with explicit nonzero kernel extraction when `coeff 0 = 0`.
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.exists_isKrylovSeparating`: universal existence of
  a Krylov-separating linear functional over every field `K` (non-vacuity of `IsKrylovSeparating`).
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.exists_invertible_krylov_blind_of_card_lt`:
  all-field oblivious projection lower bound showing that fewer than `n` fixed functionals cannot
  separate degree-2 sparse invertible systems over any field (including `ZMod 2`).
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.wiedemannStreamOutput_length`,
  `wiedemannStreamOutput_sol_of_status_eq_one`, `wiedemannStreamOutput_kernel_of_status_eq_two`,
  `wiedemannStreamOutput_status_eq_one_of_isUnit_det`: public output-list length and decoding
  specifications for `wiedemannStreamOutput`.
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.adaptiveKrylovOutput_length`,
  `decodeAdaptiveDeg_adaptiveKrylovOutput`, `decodeAdaptivePoly_adaptiveKrylovOutput`,
  `decodeAdaptiveStatus_adaptiveKrylovOutput_eq_one_iff`,
  `decodeAdaptiveStatus_adaptiveKrylovOutput_eq_two_iff`,
  `adaptiveKrylovOutput_sol_of_status_eq_one`, `adaptiveKrylovOutput_kernel_of_status_eq_two`:
  public output-list length, exact `minpolyVec` recovery, and solvability dichotomy for
  `adaptiveKrylovOutput`.
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.wiedemannStreamCode_exec`,
  `wiedemannStreamProgram_executesList`, `wiedemannStreamProgram_computesListInTime`:
  single-projection two-pass `O(n + m)`-space streaming Wiedemann solver from `State.init` in
  `O((n + 1)(n + m) + (n + 1) log p)` instructions, realizing the square coordinate-recurrence core
  of [Wiedemann1986], with Berlekamp–Massey recurrence synthesis ([Massey1969];
  [Berlekamp1968]). Wiedemann's randomized projection-sampling analysis and
  singular/nonsquare preconditioners are outside the scope of this module.
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.adaptiveKrylovCode_exec`,
  `adaptiveKrylovProgram_executesList`, `adaptiveKrylovProgram_computesListInTime`: unconditional
  deterministic coordinate-adaptive Krylov solver from `State.init` computing `minpolyVec` and
  solving every nonsingular system (or certifying a nonzero kernel vector) in `O(n + m)` space and
  `O((d + 1) n (n + m) + (d + 1) log p)` instructions.
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.not_readsWidth_wiedemannStreamProgram`,
  `isRandFree_wiedemannStreamProgram`, `not_readsWidth_adaptiveKrylovProgram`,
  `isRandFree_adaptiveKrylovProgram`: width-independence and determinism certificates.

## References

* [D. H. Wiedemann, *Solving sparse linear equations over finite fields*][Wiedemann1986]
* [J. L. Massey, *Shift-register synthesis and BCH decoding*][Massey1969]
* [E. R. Berlekamp, *Algebraic Coding Theory*][Berlekamp1968]
-/

public section

namespace Cslib.Algorithms.WordRAM.SparseLinearAlgebra

open Cslib.WordRAM Matrix Polynomial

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
@[expose]
def SparseModPSystem.IsCanonical (S : SparseModPSystem) : Prop :=
  (∀ (u : Fin S.dim) (e : Fin S.dim × ℕ), e ∈ S.rows u → e.snd < S.modulus) ∧
  (∀ i : Fin S.dim, S.rhs i < S.modulus)

/-- Bundled sparse linear system over a prime field `ZMod system.modulus`. -/
structure PrimeSparseSystem where
  /-- Underlying CSR sparse linear system. -/
  system : SparseModPSystem
  /-- Primality certificate for `system.modulus`. -/
  modulusPrime : system.modulus.Prime

/-- Bundled single-projection Wiedemann instance: a prime-field sparse linear system together with
a scalar projection vector `proj : Fin system.dim → ℕ`. -/
structure WiedemannInstance extends PrimeSparseSystem where
  /-- Scalar projection vector `u : Fin system.dim → ℕ`. -/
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
    have hstep :
        (∑ j : Fin n,
          ((if decide (hd.fst = j) = true then hd :: tl.filter fun e => decide (e.fst = j)
            else tl.filter fun e => decide (e.fst = j)).map
              fun e => (e.snd : ZMod p)).sum * v j) =
        (hd.snd : ZMod p) * v hd.fst +
          ∑ j : Fin n,
            ((tl.filter fun e => decide (e.fst = j)).map fun e => (e.snd : ZMod p)).sum * v j := by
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
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hstep, ih]

/-- Matrix-vector product `S.toMatrix *ᵥ v` evaluated row-by-row from the CSR adjacency list. -/
theorem SparseModPSystem.toMatrix_mulVec (S : SparseModPSystem)
    (v : Fin S.dim → ZMod S.modulus) (i : Fin S.dim) :
    (S.toMatrix *ᵥ v) i = ((S.rows i).map fun e => (e.snd : ZMod S.modulus) * v e.fst).sum := by
  simp only [mulVec, dotProduct, SparseModPSystem.toMatrix, Matrix.of_apply]
  exact list_sum_filter_mul (S.rows i) v

/-! ## Vector minimal polynomial and Krylov subspace -/

private def annihilatorIdeal {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) : Ideal K[X] where
  carrier := {g : K[X] | (Polynomial.aeval A g).mulVec b = 0}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq, map_add, add_mulVec] at hf hg ⊢; rw [hf, hg, add_zero]
  smul_mem' c {g} hg := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, ← mulVec_mulVec] at hg ⊢
    rw [hg, mulVec_zero]

private theorem charpoly_mem_annihilatorIdeal {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) : A.charpoly ∈ annihilatorIdeal A b := by
  change (Polynomial.aeval A A.charpoly).mulVec b = 0; rw [Matrix.aeval_self_charpoly, zero_mulVec]

/-- Monic vector minimal polynomial `f_b(X)` of `b` under `A`, defined as the normalized
(monic) generator of the annihilator ideal `{g : K[X] | (aeval A g).mulVec b = 0}`. -/
noncomputable def minpolyVec {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) : K[X] :=
  let g := Submodule.IsPrincipal.generator (annihilatorIdeal A b)
  g * C g.leadingCoeff⁻¹

private theorem generator_annihilatorIdeal_ne_zero {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) :
    Submodule.IsPrincipal.generator (annihilatorIdeal A b) ≠ 0 := fun h0 =>
  A.charpoly_monic.ne_zero <| Ideal.mem_bot.mp <| by
    have hbot : annihilatorIdeal A b = ⊥ := by
      rw [← Submodule.IsPrincipal.span_singleton_generator (annihilatorIdeal A b), h0,
        Ideal.span_singleton_eq_bot]
    exact hbot ▸ charpoly_mem_annihilatorIdeal A b

/-- `minpolyVec A b` is always monic. -/
theorem minpolyVec_monic {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) : (minpolyVec A b).Monic :=
  Polynomial.monic_mul_leadingCoeff_inv (generator_annihilatorIdeal_ne_zero A b)

/-- A polynomial annihilates `b` under `A` if and only if `minpolyVec A b` divides it. -/
theorem aeval_mulVec_eq_zero_iff {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) (g : K[X]) :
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
theorem aeval_minpolyVec_mulVec {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) :
    (Polynomial.aeval A (minpolyVec A b)).mulVec b = 0 :=
  (aeval_mulVec_eq_zero_iff A b _).mpr dvd_rfl

/-- `minpolyVec A b` divides the characteristic polynomial of `A`. -/
theorem minpolyVec_dvd_charpoly {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) : minpolyVec A b ∣ A.charpoly :=
  (aeval_mulVec_eq_zero_iff A b _).mp (charpoly_mem_annihilatorIdeal A b)

/-- The degree of `minpolyVec A b` is at most the dimension `n`. -/
theorem natDegree_minpolyVec_le {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) : (minpolyVec A b).natDegree ≤ n := by
  simpa [Matrix.charpoly_natDegree_eq_dim] using
    Polynomial.natDegree_le_of_dvd (minpolyVec_dvd_charpoly A b) A.charpoly_monic.ne_zero

/-- Uniqueness characterization of `minpolyVec A b`: any monic polynomial dividing exactly the
annihilators of `b` under `A` equals `minpolyVec A b`. -/
theorem minpolyVec_eq_of_monic_iff {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) {f : K[X]} (hf : f.Monic)
    (hiff : ∀ g : K[X], (Polynomial.aeval A g).mulVec b = 0 ↔ f ∣ g) : f = minpolyVec A b :=
  Polynomial.eq_of_monic_of_associated hf (minpolyVec_monic A b) (associated_of_dvd_dvd
    ((hiff _).mp (aeval_minpolyVec_mulVec A b))
    ((aeval_mulVec_eq_zero_iff A b _).mp ((hiff _).mpr dvd_rfl)))

/-- Krylov subspace `span_K {A^k *ᵥ b | k < n}`. -/
@[expose]
def krylovSubspace {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) : Submodule K (Fin n → K) :=
  Submodule.span K (Set.range fun k : Fin n => (A ^ k.val) *ᵥ b)

private theorem aeval_mulVec_mem_krylovSubspace {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) (g : K[X]) :
    (Polynomial.aeval A g).mulVec b ∈ krylovSubspace A b := by
  set r := g %ₘ A.charpoly
  have hmod : (Polynomial.aeval A g).mulVec b = (Polynomial.aeval A r).mulVec b := by
    have heq : g = r + A.charpoly * (g /ₘ A.charpoly) :=
      (Polynomial.modByMonic_add_div g A.charpoly).symm
    conv_lhs => rw [heq]
    simp only [map_add, map_mul, add_mulVec, mul_comm A.charpoly, ← mulVec_mulVec,
      Matrix.aeval_self_charpoly, zero_mulVec, mulVec_zero, add_zero]
  rw [hmod]
  by_cases hr : r = 0
  · rw [hr, map_zero, zero_mulVec]; exact Submodule.zero_mem _
  · have hdeg : r.natDegree < n := by
      have hlt := Polynomial.degree_modByMonic_lt g A.charpoly_monic
      rw [Polynomial.degree_eq_natDegree hr,
        Polynomial.degree_eq_natDegree A.charpoly_monic.ne_zero,
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hlt
      exact WithBot.coe_lt_coe.mp hlt
    rw [r.as_sum_range_C_mul_X_pow, map_sum, sum_mulVec]
    refine Submodule.sum_mem _ fun k hk => ?_
    have hkn : k < n := lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.succ_le_of_lt hdeg)
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mulVec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range.mpr ⟨⟨k, hkn⟩, rfl⟩))

/-- Every element of `krylovSubspace A b` is `(aeval A g).mulVec b` for some polynomial `g`. -/
theorem mem_krylovSubspace_iff_exists_aeval {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) (x : Fin n → K) :
    x ∈ krylovSubspace A b ↔ ∃ g : K[X], (Polynomial.aeval A g).mulVec b = x := by
  refine ⟨fun hx => ?_, fun ⟨g, h⟩ => h ▸ aeval_mulVec_mem_krylovSubspace A b g⟩
  let S : Submodule K (Fin n → K) :=
    { carrier := {y | ∃ g : K[X], (Polynomial.aeval A g).mulVec b = y}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by rintro _ _ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩; exact ⟨g₁ + g₂, by simp [add_mulVec]⟩
      smul_mem' := by
        rintro c _ ⟨g, rfl⟩
        exact ⟨C c * g, by simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]⟩ }
  exact (show krylovSubspace A b ≤ S by
    rw [krylovSubspace, Submodule.span_le]; rintro y ⟨k, rfl⟩; exact ⟨X ^ k.val, by simp⟩) hx

/-! ## Headline 1: Exact Krylov Solvability Dichotomy -/

/-- **Exact Krylov Solvability Dichotomy.** `A *ᵥ x = b` admits a solution inside
`krylovSubspace A b` iff `(minpolyVec A b).coeff 0 ≠ 0` (which holds unconditionally whenever
`IsUnit A.det`). When `(minpolyVec A b).coeff 0 = 0`,
`((minpolyVec A b).divX.aeval A).mulVec b` is a nonzero vector in `ker A`. -/
theorem krylov_solvable_iff {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) :
    ((minpolyVec A b).coeff 0 ≠ 0 ↔ ∃ x ∈ krylovSubspace A b, A *ᵥ x = b) ∧
      ((minpolyVec A b).coeff 0 = 0 →
        let z := (Polynomial.aeval A (Polynomial.divX (minpolyVec A b))).mulVec b
        z ≠ 0 ∧ A *ᵥ z = 0) := by
  set f := minpolyVec A b
  have hf_monic : f.Monic := minpolyVec_monic A b
  have hf_ann : (Polynomial.aeval A f).mulVec b = 0 := aeval_minpolyVec_mulVec A b
  refine ⟨⟨fun hc0 => ?_, fun ⟨x, hx, hAx⟩ => ?_⟩, fun hc0 => ?_⟩
  · set g : K[X] := -C (f.coeff 0)⁻¹ * f.divX
    refine ⟨(Polynomial.aeval A g).mulVec b, aeval_mulVec_mem_krylovSubspace A b g, ?_⟩
    have hXg : X * g = -C (f.coeff 0)⁻¹ * (f - C (f.coeff 0)) := by
      simp only [g]
      rw [← eq_sub_of_add_eq (Polynomial.X_mul_divX_add f)]
      ring
    have hmul : A *ᵥ ((Polynomial.aeval A g).mulVec b) = (Polynomial.aeval A (X * g)).mulVec b := by
      conv_rhs => rw [map_mul, Polynomial.aeval_X, ← mulVec_mulVec]
    rw [hmul, hXg, map_mul, map_neg, map_sub]
    simp only [Polynomial.aeval_C, ← mulVec_mulVec, sub_mulVec, hf_ann, zero_sub, mulVec_neg,
      Algebra.algebraMap_eq_smul_one, neg_mulVec, neg_neg, smul_mulVec, one_mulVec,
      smul_smul, inv_mul_cancel₀ hc0, one_smul]
  · obtain ⟨g, rfl⟩ := (mem_krylovSubspace_iff_exists_aeval A b x).mp hx
    obtain ⟨q, hq⟩ := (aeval_mulVec_eq_zero_iff A b (X * g - 1)).mp <| by
      rw [map_sub, map_mul, map_one, Polynomial.aeval_X, sub_mulVec, ← mulVec_mulVec, one_mulVec,
        hAx, sub_self]
    have hc := congr_arg (fun p : K[X] => p.coeff 0) hq
    simp only [Polynomial.coeff_sub, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero,
      zero_mul, AddMonoidAlgebra.coeff_one_zero, zero_sub] at hc
    intro hc0
    rw [hc0, zero_mul] at hc
    exact neg_ne_zero.mpr one_ne_zero hc
  · have hdecomp : X * f.divX = f := by
      have h := Polynomial.X_mul_divX_add f
      rwa [hc0, map_zero, add_zero] at h
    have hdivX_ne : f.divX ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hdecomp
      exact hf_monic.ne_zero hdecomp.symm
    have hdeg : f.divX.natDegree < f.natDegree := by
      conv_rhs => rw [← hdecomp]
      rw [Polynomial.natDegree_X_mul hdivX_ne]
      exact Nat.lt_succ_self _
    refine ⟨fun hz => by
        have hle : f.natDegree ≤ f.divX.natDegree :=
          Polynomial.natDegree_le_of_dvd ((aeval_mulVec_eq_zero_iff A b _).mp hz) hdivX_ne
        omega, ?_⟩
    have hmul : A *ᵥ ((Polynomial.aeval A f.divX).mulVec b) =
        (Polynomial.aeval A (X * f.divX)).mulVec b := by
      conv_rhs => rw [map_mul, Polynomial.aeval_X, ← mulVec_mulVec]
    rw [hmul, hdecomp, hf_ann]

/-- Whenever `A` is invertible, `(minpolyVec A b).coeff 0 ≠ 0`. -/
theorem minpolyVec_coeff_zero_ne_zero_of_isUnit_det {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) (hdet : IsUnit A.det) :
    (minpolyVec A b).coeff 0 ≠ 0 := fun hc0 => by
  obtain ⟨hz_ne, hAz⟩ := (krylov_solvable_iff A b).2 hc0
  have h := congr_arg (A⁻¹ *ᵥ ·) hAz
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, one_mulVec, mulVec_zero] at h; exact hz_ne h

/-! ## Headline 2: All-Field Oblivious Projection Lower Bound -/

/-- A linear functional `u` is Krylov-separating for `(A, b)` when the scalar sequence
`k ↦ u ⬝ᵥ ((A ^ k) *ᵥ b)` has the same minimal polynomial as the vector sequence
`k ↦ (A ^ k) *ᵥ b`. -/
@[expose]
def IsKrylovSeparating {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (b u : Fin n → K) : Prop :=
  ∀ g : K[X], (∀ k < 2 * n, (∑ j ∈ Finset.range (g.natDegree + 1),
    g.coeff j * (u ⬝ᵥ ((A ^ (k + j)) *ᵥ b))) = 0) →
      (Polynomial.aeval A g).mulVec b = 0

/-- Relating the scalar linear recurrence sum `∑ g_j * (u ⬝ᵥ A^{t+j} b)` to the projected matrix
polynomial action `u ⬝ᵥ (A^t *ᵥ (aeval A g *ᵥ b))`. -/
theorem annihilatesSeq_of_mul_vec {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (b u : Fin n → K) (g : K[X]) (t : ℕ) :
    (∑ j ∈ Finset.range (g.natDegree + 1), g.coeff j * (u ⬝ᵥ ((A ^ (t + j)) *ᵥ b))) =
      u ⬝ᵥ ((A ^ t) *ᵥ ((Polynomial.aeval A g).mulVec b)) := by
  conv_rhs => rw [g.as_sum_range_C_mul_X_pow]
  rw [map_sum, sum_mulVec, mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mulVec, mulVec_smul,
    dotProduct_smul, smul_eq_mul, mulVec_mulVec, ← pow_add]

/-- **Universal Existence of a Krylov-Separating Functional.** Over every field `K` (including
`ZMod 2`) and for every `A` and `b`, there exists a linear functional `u : Fin n → K` such that
`IsKrylovSeparating A b u`. In particular, the separation precondition in single-projection
streaming Wiedemann (`wiedemannStreamCode_exec` / `wiedemannStreamProgram_executesList`) is
universally non-vacuous. -/
theorem exists_isKrylovSeparating {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) :
    ∃ u : Fin n → K, IsKrylovSeparating A b u := by
  classical
  set f := minpolyVec A b
  set d := f.natDegree
  have hf_mon : f.Monic := minpolyVec_monic A b
  have hd_le : d ≤ n := natDegree_minpolyVec_le A b
  by_cases hd0 : d = 0
  · refine ⟨0, fun g _ => ?_⟩
    have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf_mon hd0
    have hb0 : b = 0 := by
      have h0 : (Polynomial.aeval A f).mulVec b = 0 := aeval_minpolyVec_mulVec A b
      rwa [hf1, map_one, one_mulVec] at h0
    rw [hb0, mulVec_zero]
  · let v : Fin d → (Fin n → K) := fun j => (A ^ j.val) *ᵥ b
    have hli : LinearIndependent K v := by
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
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mulVec]
      have hg0 : g = 0 := by
        by_contra hne
        have hle1 : d ≤ g.natDegree :=
          Polynomial.natDegree_le_of_dvd ((aeval_mulVec_eq_zero_iff A b g).mp hga) hne
        have hle2 : g.natDegree ≤ d - 1 :=
          Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
            rw [hcoeff k, dite_eq_right fun h => by omega]
        omega
      intro j
      have hj := hcoeff j.val
      simp only [j.isLt, hg0, Polynomial.coeff_zero, ↓reduceDIte] at hj
      exact hj.symm
    let S : Submodule K (Fin n → K) := Submodule.span K (Set.range v)
    let B : Module.Basis (Fin d) K S := Module.Basis.span hli
    let ψ : S →ₗ[K] K := B.constr K (fun j : Fin d => if j.val = d - 1 then (1 : K) else 0)
    obtain ⟨T, hcompl⟩ := Submodule.exists_isCompl S
    let φ : (Fin n → K) →ₗ[K] K := ψ.comp (S.projectionOnto T hcompl)
    let u : Fin n → K := fun i => φ (Pi.single i (1 : K))
    have hu_dot : ∀ w : Fin n → K, u ⬝ᵥ w = φ w := fun w => by
      have hw : w = ∑ i : Fin n, w i • Pi.single i (1 : K) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hw]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, dotProduct, u]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hu_v : ∀ j : ℕ, j < d → u ⬝ᵥ ((A ^ j) *ᵥ b) = if j = d - 1 then 1 else 0 := fun j hj => by
      rw [hu_dot]
      change ψ (S.projectionOnto T hcompl
        (⟨v ⟨j, hj⟩, Submodule.subset_span (Set.mem_range_self _)⟩ : S)) = _
      rw [Submodule.projectionOnto_apply_left hcompl, ← Module.Basis.span_apply hli,
        Module.Basis.constr_basis]
    refine ⟨u, fun g hg => ?_⟩
    set r := g %ₘ f
    have hfa : (Polynomial.aeval A f).mulVec b = 0 := aeval_minpolyVec_mulVec A b
    have hmod : (Polynomial.aeval A g).mulVec b = (Polynomial.aeval A r).mulVec b := by
      conv_lhs => rw [(Polynomial.modByMonic_add_div g f).symm]
      simp only [map_add, map_mul, add_mulVec, mul_comm f, ← mulVec_mulVec, hfa,
        mulVec_zero, add_zero]
      rfl
    rw [hmod]
    suffices hr0 : r = 0 by rw [hr0, map_zero, zero_mulVec]
    by_contra hr
    have hdeg_lt : r.natDegree < d := by
      have hlt := Polynomial.degree_modByMonic_lt g hf_mon
      rw [Polynomial.degree_eq_natDegree hr,
        Polynomial.degree_eq_natDegree hf_mon.ne_zero] at hlt
      exact WithBot.coe_lt_coe.mp hlt
    set e := r.natDegree
    set k := d - 1 - e
    have h0 := hg k (by omega)
    rw [annihilatesSeq_of_mul_vec, hmod, ← annihilatesSeq_of_mul_vec, Finset.sum_range_succ] at h0
    have hprefix : ∑ j ∈ Finset.range e, r.coeff j * (u ⬝ᵥ ((A ^ (k + j)) *ᵥ b)) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hj' := Finset.mem_range.mp hj
        rw [hu_v (k + j) (by omega)]
        simp only [show k + j ≠ d - 1 by omega, ↓reduceIte, mul_zero]
    rw [hprefix, zero_add, hu_v (k + e) (by omega)] at h0
    simp only [show k + e = d - 1 by omega, ↓reduceIte, mul_one] at h0
    exact Polynomial.leadingCoeff_ne_zero.mpr hr h0

/-- **All-Field Oblivious Projection Lower Bound.** Over every field `K` (including `ZMod 2`) and
every `n ≥ 2`, for any finite set `U : Finset (Fin n → K)` of `U.card < n` oblivious functionals,
there exist an invertible matrix `A` (`IsUnit A.det`) with at most `3 * n` nonzero entries and a
vector `b` such that every `u ∈ U` observes a constant Krylov sequence while
`(minpolyVec A b).natDegree = 2`. -/
theorem exists_invertible_krylov_blind_of_card_lt {K : Type*} [Field K] [DecidableEq K] {n : ℕ}
    (hn : 2 ≤ n) (U : Finset (Fin n → K)) (hU : U.card < n) :
    ∃ (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K),
      IsUnit A.det ∧
      (Finset.univ.filter fun ij : Fin n × Fin n => A ij.fst ij.snd ≠ 0).card ≤ 3 * n ∧
      (minpolyVec A b).natDegree = 2 ∧
      ∀ u ∈ U, ∀ k : ℕ, u ⬝ᵥ ((A ^ k) *ᵥ b) = u ⬝ᵥ b := by
  let L : (Fin n → K) →ₗ[K] (U → K) :=
    { toFun := fun w u => u.val ⬝ᵥ w
      map_add' := fun w₁ w₂ => funext fun u => dotProduct_add u.val w₁ w₂
      map_smul' := fun c w => funext fun u => dotProduct_smul c u.val w }
  have hker : LinearMap.ker L ≠ ⊥ := fun hbot => by
    have hfin : Module.finrank K (U → K) < Module.finrank K (Fin n → K) := by simp [hU]
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
    omega
  obtain ⟨w₁, hw₁_ker, hw₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hw₁_orth : ∀ u ∈ U, u ⬝ᵥ w₁ = 0 := fun u hu =>
    congr_fun (LinearMap.mem_ker.mp hw₁_ker) ⟨u, hu⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, w₁ i₀ ≠ 0 := Function.ne_iff.mp hw₁_ne
  obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin n, i₁ ≠ i₀ :=
    if h0 : i₀ = ⟨0, by omega⟩ then ⟨⟨1, by omega⟩, by simp [h0, Fin.ext_iff]⟩
    else ⟨⟨0, by omega⟩, Ne.symm h0⟩
  let v : Fin n → K := Pi.single i₁ (1 : K) - Pi.single i₀ (w₁ i₁ / w₁ i₀)
  let b : Fin n → K := Pi.single i₁ (1 : K)
  let N : Matrix (Fin n) (Fin n) K := Matrix.vecMulVec w₁ v
  let A : Matrix (Fin n) (Fin n) K := 1 + N
  have hv_w₁ : v ⬝ᵥ w₁ = 0 := by
    simp only [v, dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply,
      ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      div_mul_cancel₀ _ hi₀, sub_self]
  have hv_b : v ⬝ᵥ b = 1 := by
    simp only [v, b, dotProduct, Pi.sub_apply, Pi.single_apply, mul_ite, mul_zero, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hi₁, sub_zero]
  have hN2 : N * N = 0 := by
    ext i j
    simp only [N, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
    have hfact : ∑ k : Fin n, w₁ i * v k * (w₁ k * v j) = w₁ i * (v ⬝ᵥ w₁) * v j := by
      simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hfact, hv_w₁, mul_zero, zero_mul]
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp
    ⟨⟨A, 1 - N, by simp only [A, mul_sub, add_mul, one_mul, mul_one, hN2]; abel,
      by simp only [A, sub_mul, mul_add, one_mul, mul_one, hN2]; abel⟩, rfl⟩
  have hApow : ∀ k : ℕ, A ^ k = 1 + (k : K) • N := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih]
      simp only [A, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, hN2, smul_zero, add_zero,
        Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_assoc]
  have hNb : N *ᵥ b = w₁ := funext fun i => by
    simpa only [N, mulVec, dotProduct, Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum,
      mul_one] using congr_arg (w₁ i * ·) hv_b
  have hAb : ∀ k : ℕ, (A ^ k) *ᵥ b = b + (k : K) • w₁ := fun k => by
    rw [hApow k, add_mulVec, one_mulVec, smul_mulVec, hNb]
  have hblind : ∀ u ∈ U, ∀ k : ℕ, u ⬝ᵥ ((A ^ k) *ᵥ b) = u ⬝ᵥ b := fun u hu k => by
    rw [hAb k, dotProduct_add, dotProduct_smul, hw₁_orth u hu, smul_zero, add_zero]
  have hnnz : (Finset.univ.filter fun ij : Fin n × Fin n => A ij.fst ij.snd ≠ 0).card ≤ 3 * n := by
    let S (g : Fin n → Fin n) := Finset.univ.image fun i : Fin n => (i, g i)
    have hsub : (Finset.univ.filter fun ij : Fin n × Fin n => A ij.fst ij.snd ≠ 0) ⊆
        S id ∪ (S (fun _ => i₀) ∪ S (fun _ => i₁)) := by
      rintro ⟨i, j⟩ hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image, S, id, Prod.mk.injEq] at hij ⊢
      by_contra hnot
      push Not at hnot
      exact hij (by simp [A, N, Matrix.vecMulVec_apply, v,
        hnot.1 i rfl, (hnot.2.1 i rfl).symm, (hnot.2.2 i rfl).symm])
    have hcard (g : Fin n → Fin n) : (S g).card ≤ n := Finset.card_image_le.trans (by simp)
    have h1 := hcard id
    have h2 := hcard (fun _ => i₀)
    have h3 := hcard (fun _ => i₁)
    finset_card
  have hdeg2 : (minpolyVec A b).natDegree = 2 := by
    set f := minpolyVec A b
    have hann2 : (Polynomial.aeval A ((X - C 1 : K[X]) ^ 2)).mulVec b = 0 := by
      rw [map_pow, show Polynomial.aeval A (X - C 1 : K[X]) = N by simp [A], sq, hN2, zero_mulVec]
    have hdeg_le : f.natDegree ≤ 2 := by
      simpa only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] using
        Polynomial.natDegree_le_of_dvd ((aeval_mulVec_eq_zero_iff A b _).mp hann2)
          (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero 1))
    have hf_monic : f.Monic := minpolyVec_monic A b
    have hf_ann : (Polynomial.aeval A f).mulVec b = 0 := aeval_minpolyVec_mulVec A b
    interval_cases hfd : f.natDegree
    · rw [Polynomial.eq_one_of_monic_natDegree_zero hf_monic hfd, map_one, one_mulVec] at hf_ann
      exact absurd (hf_ann ▸ (by simp [b] : b i₁ = 1)) zero_ne_one
    · have hlc : f.coeff 1 = 1 := hfd ▸ hf_monic.leadingCoeff
      have hf_eq : f = X + C (f.coeff 0) := by
        simpa [hlc] using
          Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le hfd.le)
      rw [hf_eq, map_add, Polynomial.aeval_X, Polynomial.aeval_C, add_mulVec,
        Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec,
        show A *ᵥ b = b + w₁ by simpa using hAb 1] at hf_ann
      have heval := congr_fun hf_ann i₀
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        show b i₀ = 0 by simp [b, Ne.symm hi₁], zero_add, mul_zero, add_zero] at heval
      exact absurd heval hi₀
    · rfl
  exact ⟨A, b, hdet, hnnz, hdeg2, hblind⟩

/-! ## Pure Berlekamp–Massey algebra over a field -/

section PureBM

variable {K : Type*} [Field K]

private def bmDisc (s : ℕ → K) (C : K[X]) (L k : ℕ) : K :=
  ∑ j ∈ Finset.range (L + 1), C.coeff j * s (k - j)

private structure GeneratesPrefix (s : ℕ → K) (N L : ℕ) (C : K[X]) : Prop where
  coeff_zero : C.coeff 0 = 1
  deg_le : C.natDegree ≤ L
  ann : ∀ k, L ≤ k → k < N → bmDisc s C L k = 0

private theorem massey_lemma {s : ℕ → K} {N L₁ L₂ : ℕ} {C₁ C₂ : K[X]}
    (h₁ : GeneratesPrefix s N L₁ C₁) (hdisc : bmDisc s C₁ L₁ N ≠ 0)
    (h₂ : GeneratesPrefix s (N + 1) L₂ C₂) : N + 1 ≤ L₁ + L₂ := by
  by_contra hlt; push Not at hlt; apply hdisc
  have hdouble : (∑ i ∈ Finset.range (L₁ + 1), ∑ j ∈ Finset.range (L₂ + 1),
      C₁.coeff i * C₂.coeff j * s (N - i - j)) = 0 := Finset.sum_eq_zero fun i hi => by
    have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show (∑ j ∈ Finset.range (L₂ + 1), C₁.coeff i * C₂.coeff j * s (N - i - j)) =
      C₁.coeff i * bmDisc s C₂ L₂ (N - i) by
        rw [bmDisc, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
      h₂.ann (N - i) (by omega) (by omega), mul_zero]
  rw [Finset.sum_comm, Finset.sum_range_succ'] at hdouble
  have htail : (∑ j ∈ Finset.range L₂, ∑ i ∈ Finset.range (L₁ + 1),
      C₁.coeff i * C₂.coeff (j + 1) * s (N - i - (j + 1))) = 0 := Finset.sum_eq_zero fun j hj => by
    have hj' := Finset.mem_range.mp hj
    rw [show (∑ i ∈ Finset.range (L₁ + 1), C₁.coeff i * C₂.coeff (j + 1) * s (N - i - (j + 1))) =
      C₂.coeff (j + 1) * bmDisc s C₁ L₁ (N - (j + 1)) by
        rw [bmDisc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by rw [Nat.sub_right_comm]; ring,
      h₁.ann (N - (j + 1)) (by omega) (by omega), mul_zero]
  rw [htail, zero_add, h₂.coeff_zero] at hdouble; simpa [bmDisc] using hdouble

private structure BMState (K : Type*) [Field K] where
  C : K[X]
  B : K[X]
  L : ℕ
  degB : ℕ
  shift : ℕ
  bPrev : K

private noncomputable def bmInit (K : Type*) [Field K] : BMState K := ⟨1, 1, 0, 0, 1, 1⟩

private noncomputable def bmStep [DecidableEq K] (s : ℕ → K) (N : ℕ) (st : BMState K) :
    BMState K :=
  let Δ := bmDisc s st.C st.L N
  if Δ = 0 then { st with shift := st.shift + 1 }
  else
    let C' := st.C - C (Δ * st.bPrev⁻¹) * X ^ st.shift * st.B
    if 2 * st.L ≤ N then
      { C := C', B := st.C, L := N + 1 - st.L, degB := st.L, shift := 1, bPrev := Δ }
    else { st with C := C', shift := st.shift + 1 }

private noncomputable def bmRun [DecidableEq K] (s : ℕ → K) : ℕ → BMState K
  | 0 => bmInit K
  | N + 1 => bmStep s N (bmRun s N)

private structure BMInv (s : ℕ → K) (N : ℕ) (st : BMState K) : Prop where
  gen : GeneratesPrefix s N st.L st.C
  bPrev_ne : st.bPrev ≠ 0
  B_c0 : st.B.coeff 0 = 1
  B_deg : st.B.natDegree ≤ st.degB
  shift_pos : 1 ≤ st.shift
  prev : (st.L = 0 ∧ st.B = 1 ∧ st.degB = 0 ∧ st.shift = N + 1 ∧ st.bPrev = 1) ∨
    (0 < st.L ∧ st.shift ≤ N ∧ st.L = (N - st.shift) + 1 - st.degB ∧
      2 * st.degB ≤ N - st.shift ∧ GeneratesPrefix s (N - st.shift) st.degB st.B ∧
      bmDisc s st.B st.degB (N - st.shift) = st.bPrev)
  minimal : ∀ L' C', GeneratesPrefix s N L' C' → st.L ≤ L'

private theorem bmDisc_eq_of_deg_le {s : ℕ → K} {P : K[X]} {d L k : ℕ}
    (hdeg : P.natDegree ≤ d) (hdL : d ≤ L) : bmDisc s P L k = bmDisc s P d k := by
  unfold bmDisc; symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdL)) fun j _ hnot => ?_
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt hdeg (by simp only [Finset.mem_range] at hnot; omega)), zero_mul]

private theorem bmDisc_sub_shift {s : ℕ → K} {P Q : K[X]} {c : K} {sh L degQ k : ℕ}
    (hQ : Q.natDegree ≤ degQ) (hsh : sh + degQ ≤ L) :
    bmDisc s (P - C c * X ^ sh * Q) L k = bmDisc s P L k - c * bmDisc s Q degQ (k - sh) := by
  have hcoeff : ∀ j : ℕ, (P - C c * X ^ sh * Q).coeff j =
      P.coeff j - if sh ≤ j then c * Q.coeff (j - sh) else 0 := fun j => by
    rw [Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs <;> ring
  unfold bmDisc; simp_rw [hcoeff, sub_mul, Finset.sum_sub_distrib]; congr 1
  have himg : ((Finset.range (degQ + 1)).image (sh + ·)) ⊆ Finset.range (L + 1) := fun j hj => by
    rcases Finset.mem_image.mp hj with ⟨r, hr, rfl⟩
    have := Finset.mem_range.mp hr; exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_subset himg]
  · rw [Finset.sum_image (fun _ _ _ _ h => Nat.add_left_cancel h), Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by
      simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]; rw [Nat.sub_add_eq]; ring
  · intro j _ hnot
    by_cases hle : sh ≤ j
    · have hgt : degQ < j - sh := by
        by_contra hle'
        exact hnot (Finset.mem_image.mpr ⟨j - sh, Finset.mem_range.mpr (by omega), by omega⟩)
      simp only [hle, ↓reduceIte]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ hgt), mul_zero, zero_mul]
    · simp only [hle, ↓reduceIte, zero_mul]

private theorem natDegree_sub_shift_le {P Q : K[X]} {c : K} {sh L degQ : ℕ}
    (hP : P.natDegree ≤ L) (hQ : Q.natDegree ≤ degQ) (hsh : sh + degQ ≤ L) :
    (P - C c * X ^ sh * Q).natDegree ≤ L :=
  (Polynomial.natDegree_sub_le P _).trans <| max_le hP <|
    Polynomial.natDegree_mul_le.trans <| (Nat.add_le_add_right Polynomial.natDegree_mul_le _).trans
      (by simp only [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega)

private theorem bmInv_init (s : ℕ → K) : BMInv s 0 (bmInit K) :=
  ⟨⟨by simp [bmInit], by simp [bmInit], fun _ _ hlt => absurd hlt (Nat.not_lt_zero _)⟩,
   one_ne_zero, by simp [bmInit], by simp [bmInit], le_rfl, Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩,
   fun _ _ _ => Nat.zero_le _⟩

private theorem bmInv_step [DecidableEq K] {s : ℕ → K} {N : ℕ} {st : BMState K}
    (h : BMInv s N st) : BMInv s (N + 1) (bmStep s N st) := by
  unfold bmStep
  set Δ := bmDisc s st.C st.L N
  by_cases hΔ : Δ = 0
  · simp only [hΔ, ↓reduceIte]
    refine
      { gen :=
          { coeff_zero := h.gen.coeff_zero
            deg_le := h.gen.deg_le
            ann := fun k hLk hk => by
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
              · exact h.gen.ann k hLk hlt
              · exact hΔ }
        bPrev_ne := h.bPrev_ne
        B_c0 := h.B_c0
        B_deg := h.B_deg
        shift_pos := by dsimp only; exact Nat.le_succ_of_le h.shift_pos
        prev := by
          dsimp only
          rcases h.prev with ⟨hL, hB, hdegB, hsh, hbp⟩ | ⟨hL, hsh, hLeq, h2, hgenB, hdiscB⟩
          · exact Or.inl ⟨hL, hB, hdegB, by omega, hbp⟩
          · have hsub : N + 1 - (st.shift + 1) = N - st.shift := by omega
            exact Or.inr ⟨hL, by omega, hsub ▸ hLeq, hsub ▸ h2, hsub ▸ hgenB, hsub ▸ hdiscB⟩
        minimal := fun L' C' hgen' => h.minimal L' C'
          ⟨hgen'.coeff_zero, hgen'.deg_le, fun k hLk hk => hgen'.ann k hLk (Nat.lt_succ_of_lt hk)⟩ }
  · simp only [hΔ, ↓reduceIte]
    set coef : K := Δ * st.bPrev⁻¹
    set C' : K[X] := st.C - C coef * X ^ st.shift * st.B
    have hC'_c0 : C'.coeff 0 = 1 := by
      have hsh_pos := h.shift_pos
      simp only [C', Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow_mul']
      simp [show ¬ st.shift ≤ 0 by omega, h.gen.coeff_zero]
    have hsh_degB_eq : st.shift + st.degB = N + 1 - st.L := by
      rcases h.prev with ⟨hL, -, hdegB, hsh, -⟩ | ⟨hL, hsh, hLeq, -, -, -⟩ <;> omega
    have hminimal_jump : ∀ L' C'', GeneratesPrefix s (N + 1) L' C'' →
        max st.L (N + 1 - st.L) ≤ L' := fun L' C'' hgen'' => by
      have h1 : st.L ≤ L' := h.minimal L' C''
        ⟨hgen''.coeff_zero, hgen''.deg_le, fun k hLk hk => hgen''.ann k hLk (Nat.lt_succ_of_lt hk)⟩
      have h2 := massey_lemma h.gen hΔ hgen''
      omega
    have hgen_C' : ∀ Lnew : ℕ, Lnew = max st.L (N + 1 - st.L) →
        GeneratesPrefix s (N + 1) Lnew C' := fun Lnew hLnew => by
      have hL_le : st.L ≤ Lnew := by omega
      have hsh_le : st.shift + st.degB ≤ Lnew := by omega
      refine ⟨hC'_c0, natDegree_sub_shift_le (h.gen.deg_le.trans hL_le) h.B_deg hsh_le,
        fun k hLk hk => ?_⟩
      rw [bmDisc_sub_shift h.B_deg hsh_le, bmDisc_eq_of_deg_le h.gen.deg_le hL_le]
      rcases h.prev with ⟨hL0, -, hdegB0, hsh0, -⟩ | ⟨hLpos, hshN, hLeq, h2, hgenB, hdiscB⟩
      · omega
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
        · rw [h.gen.ann k (by omega) hlt, hgenB.ann (k - st.shift) (by omega) (by omega),
            mul_zero, sub_zero]
        · rw [hdiscB]
          simp only [coef, Δ]
          rw [mul_assoc, inv_mul_cancel₀ h.bPrev_ne, mul_one, sub_self]
    by_cases hjump : 2 * st.L ≤ N
    · simp only [hjump, ↓reduceIte]
      have hmax : N + 1 - st.L = max st.L (N + 1 - st.L) := by omega
      refine ⟨hgen_C' (N + 1 - st.L) hmax, hΔ, h.gen.coeff_zero, h.gen.deg_le, le_rfl, ?_,
        fun L' C'' hgen'' => hmax ▸ hminimal_jump L' C'' hgen''⟩
      dsimp only
      exact Or.inr ⟨by omega, by omega, by omega, by omega, by simpa using h.gen,
        by rw [Nat.add_sub_cancel]⟩
    · simp only [hjump, ↓reduceIte]
      have hmax : st.L = max st.L (N + 1 - st.L) := by omega
      refine ⟨hgen_C' st.L hmax, h.bPrev_ne, h.B_c0, h.B_deg,
        Nat.le_succ_of_le h.shift_pos, ?_, fun L' C'' hgen'' => hmax ▸ hminimal_jump L' C'' hgen''⟩
      dsimp only
      rcases h.prev with ⟨hL0, -, -, -, -⟩ | ⟨hLpos, hshN, hLeq, h2, hgenB, hdiscB⟩
      · omega
      · have hsub : N + 1 - (st.shift + 1) = N - st.shift := by omega
        exact Or.inr ⟨hLpos, by omega, hsub ▸ hLeq, hsub ▸ h2, hsub ▸ hgenB, hsub ▸ hdiscB⟩

private theorem bmInv_run [DecidableEq K] (s : ℕ → K) (N : ℕ) : BMInv s N (bmRun s N) := by
  induction N with
  | zero => exact bmInv_init s
  | succ N ih => exact bmInv_step ih

private def AnnihilatesSeq (s : ℕ → K) (g : K[X]) : Prop :=
  ∀ t : ℕ, (∑ j ∈ Finset.range (g.natDegree + 1), g.coeff j * s (t + j)) = 0

private theorem annihilatesSeq_zero (s : ℕ → K) : AnnihilatesSeq s 0 := by intro t; simp

private theorem annihilatesSeq_iff_sum_ge {s : ℕ → K} {g : K[X]} {D : ℕ}
    (hD : g.natDegree ≤ D) (t : ℕ) :
    (∑ j ∈ Finset.range (D + 1), g.coeff j * s (t + j)) =
      ∑ j ∈ Finset.range (g.natDegree + 1), g.coeff j * s (t + j) := by
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hD)) ?_
  intro j hj hnot
  have hj_gt : g.natDegree < j := (by simp only [Finset.mem_range] at hnot; omega)
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj_gt, zero_mul]

private theorem annihilatesSeq_add {s : ℕ → K} {f g : K[X]}
    (hf : AnnihilatesSeq s f) (hg : AnnihilatesSeq s g) : AnnihilatesSeq s (f + g) := fun t => by
  rw [← annihilatesSeq_iff_sum_ge (Polynomial.natDegree_add_le f g)]
  simp_rw [Polynomial.coeff_add, add_mul, Finset.sum_add_distrib]
  rw [annihilatesSeq_iff_sum_ge (le_max_left _ _), annihilatesSeq_iff_sum_ge (le_max_right _ _),
    hf t, hg t, add_zero]

private theorem annihilatesSeq_C_mul {s : ℕ → K} (c : K) {g : K[X]}
    (hg : AnnihilatesSeq s g) : AnnihilatesSeq s (C c * g) := fun t => by
  have hdeg : (C c * g).natDegree ≤ g.natDegree :=
    Polynomial.natDegree_mul_le.trans (by
      simp only [Polynomial.natDegree_C, zero_add]; exact le_rfl)
  rw [← annihilatesSeq_iff_sum_ge hdeg]
  simp_rw [Polynomial.coeff_C_mul, mul_assoc, ← Finset.mul_sum]; rw [hg t, mul_zero]

private theorem annihilatesSeq_X_mul {s : ℕ → K} {g : K[X]}
    (hg : AnnihilatesSeq s g) : AnnihilatesSeq s (X * g) := fun t => by
  have hdeg : (X * g).natDegree ≤ g.natDegree + 1 :=
    Polynomial.natDegree_mul_le.trans (by have := Polynomial.natDegree_X_le (R := K); omega)
  rw [← annihilatesSeq_iff_sum_ge hdeg, Finset.sum_range_succ']
  simp only [Polynomial.coeff_X_mul_zero, zero_mul, add_zero, Polynomial.coeff_X_mul]
  rw [show (∑ k ∈ Finset.range (g.natDegree + 1), g.coeff k * s (t + (k + 1))) =
    ∑ k ∈ Finset.range (g.natDegree + 1), g.coeff k * s ((t + 1) + k) from
      Finset.sum_congr rfl fun k _ => by rw [show t + (k + 1) = (t + 1) + k by omega], hg (t + 1)]

private theorem annihilatesSeq_mul {s : ℕ → K} (p : K[X]) {g : K[X]}
    (hg : AnnihilatesSeq s g) : AnnihilatesSeq s (p * g) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => rw [add_mul]; exact annihilatesSeq_add ihp ihq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc]; apply annihilatesSeq_C_mul
    induction n with
    | zero => simpa using hg
    | succ n ih => rw [pow_succ', mul_assoc]; exact annihilatesSeq_X_mul ih

private def seqAnnihilatorIdeal (s : ℕ → K) : Ideal K[X] where
  carrier := {g : K[X] | AnnihilatesSeq s g}
  zero_mem' := annihilatesSeq_zero s
  add_mem' hf hg := annihilatesSeq_add hf hg
  smul_mem' p _ hg := annihilatesSeq_mul p hg

private noncomputable def revPoly (L : ℕ) (C : K[X]) : K[X] :=
  ∑ k ∈ Finset.range (L + 1), Polynomial.monomial k (C.coeff (L - k))

private theorem revPoly_coeff (L : ℕ) (C : K[X]) (k : ℕ) :
    (revPoly L C).coeff k = if k ≤ L then C.coeff (L - k) else 0 := by
  unfold revPoly; change (Polynomial.lcoeff K k) _ = _
  rw [map_sum]; simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  by_cases hk : k ≤ L
  · rw [Finset.sum_eq_single k (fun j _ hjk => by simp [hjk])
      (fun hnot => absurd (Finset.mem_range.mpr (by omega)) hnot)]; simp [hk]
  · simp only [hk, ↓reduceIte]
    exact Finset.sum_eq_zero fun j hj => by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); simp [show j ≠ k by omega]

private theorem revPoly_monic {L : ℕ} {C : K[X]} (hc0 : C.coeff 0 = 1) :
    (revPoly L C).Monic ∧ (revPoly L C).natDegree = L := by
  have hdeg_le : (revPoly L C).natDegree ≤ L :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
      rw [revPoly_coeff]; simp [show ¬ k ≤ L by omega]
  have hcoeffL : (revPoly L C).coeff L = 1 := (by rw [revPoly_coeff]; simp [hc0])
  have hdeg : (revPoly L C).natDegree = L := le_antisymm hdeg_le
    (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeffL]; exact one_ne_zero))
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeffL], hdeg⟩

private theorem revPoly_sum_eq_bmDisc (s : ℕ → K) (L : ℕ) (C : K[X]) (t : ℕ) :
    (∑ k ∈ Finset.range (L + 1), (revPoly L C).coeff k * s (t + k)) = bmDisc s C L (t + L) := by
  unfold bmDisc
  refine Finset.sum_bij (fun k _ => L - k)
    (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
    (fun k₁ hk₁ k₂ hk₂ h => by
      have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega)
    (fun j hj => ⟨L - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
      by have := Finset.mem_range.mp hj; omega⟩)
    (fun k hk => by
      have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [revPoly_coeff]; simp only [hk', ↓reduceIte, show t + L - (L - k) = t + k by omega])

private theorem revPoly_revPoly {L : ℕ} {h : K[X]} (hdeg : h.natDegree ≤ L) :
    revPoly L (revPoly L h) = h := by
  ext k; rw [revPoly_coeff]
  by_cases hk : k ≤ L
  · simp only [hk, ↓reduceIte, revPoly_coeff, Nat.sub_le, show L - (L - k) = k by omega]
  · simp only [hk, ↓reduceIte]; exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

private theorem generatesPrefix_revPoly_of_annihilatesSeq {s : ℕ → K} {h : K[X]}
    (hmon : h.Monic) (hann : AnnihilatesSeq s h) (N : ℕ) :
    GeneratesPrefix s N h.natDegree (revPoly h.natDegree h) :=
  ⟨by rw [revPoly_coeff]; simp [hmon.leadingCoeff],
   Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
     rw [revPoly_coeff]; simp [show ¬ k ≤ h.natDegree by omega],
   fun k hdk _ => by
     rw [show k = (k - h.natDegree) + h.natDegree by omega, ← revPoly_sum_eq_bmDisc,
       revPoly_revPoly le_rfl]; exact hann (k - h.natDegree)⟩

private theorem bmRun_recovers_minpoly [DecidableEq K] {s : ℕ → K} {h : K[X]} {M : ℕ}
    (hmon : h.Monic) (hmin : ∀ g : K[X], AnnihilatesSeq s g ↔ h ∣ g) (hdegM : h.natDegree ≤ M) :
    let st := bmRun s (2 * M)
    st.L = h.natDegree ∧ revPoly st.L st.C = h ∧
      (∀ N ≤ 2 * M, (bmRun s N).L ≤ h.natDegree) ∧
      (∀ N, 2 * h.natDegree ≤ N → bmDisc s (bmRun s N).C (bmRun s N).L N = 0) := by
  have hL_le : ∀ N : ℕ, (bmRun s N).L ≤ h.natDegree := fun N =>
    (bmInv_run s N).minimal h.natDegree (revPoly h.natDegree h)
      (generatesPrefix_revPoly_of_annihilatesSeq hmon ((hmin h).mpr dvd_rfl) N)
  have hΔ_zero : ∀ N, 2 * h.natDegree ≤ N → bmDisc s (bmRun s N).C (bmRun s N).L N = 0 := by
    intro N hN
    by_contra hne
    have hLnext := hL_le (N + 1)
    have hLN := hL_le N
    have hstep : (bmRun s (N + 1)).L = N + 1 - (bmRun s N).L := by
      simp only [bmRun, bmStep, hne, ↓reduceIte, show 2 * (bmRun s N).L ≤ N by omega]
    omega
  set st := bmRun s (2 * M)
  have hinv := bmInv_run s (2 * M)
  have hall_disc : ∀ k, st.L ≤ k → bmDisc s st.C st.L k = 0 := fun k => by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hLk
      by_cases hlt : k < 2 * M
      · exact hinv.gen.ann k hLk hlt
      · by_contra hne
        have hmas := massey_lemma ⟨hinv.gen.coeff_zero, hinv.gen.deg_le,
          fun j hLj hjk => ih j hjk hLj⟩ hne
          (generatesPrefix_revPoly_of_annihilatesSeq hmon ((hmin h).mpr dvd_rfl) (k + 1))
        have := hL_le (2 * M)
        omega
  have hrev_mon := revPoly_monic (L := st.L) hinv.gen.coeff_zero
  have hdvd : h ∣ revPoly st.L st.C := (hmin _).mp fun t => by
    rw [hrev_mon.2, revPoly_sum_eq_bmDisc]
    exact hall_disc (t + st.L) (Nat.le_add_left _ _)
  have hLeq : st.L = h.natDegree := le_antisymm (hL_le (2 * M))
    (hrev_mon.2 ▸ Polynomial.natDegree_le_of_dvd hdvd hrev_mon.1.ne_zero)
  have heq : revPoly st.L st.C = h := by
    obtain ⟨q, hq⟩ := hdvd
    have hq_ne : q ≠ 0 := fun h0 => hrev_mon.1.ne_zero (by rw [hq, h0, mul_zero])
    have hq_deg : q.natDegree = 0 := by
      have hdeg := Polynomial.natDegree_mul hmon.ne_zero hq_ne
      rw [← hq, hrev_mon.2, hLeq] at hdeg
      omega
    have hq_mon : q.Monic := by
      have hlc : (revPoly st.L st.C).leadingCoeff = h.leadingCoeff * q.leadingCoeff := by
        rw [hq, Polynomial.leadingCoeff_mul]
      rw [hrev_mon.1.leadingCoeff, hmon.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    rw [hq, Polynomial.eq_one_of_monic_natDegree_zero hq_mon hq_deg, mul_one]
  exact ⟨hLeq, heq, fun N _ => hL_le N, hΔ_zero⟩

private noncomputable def minpolySeq (s : ℕ → K) : K[X] :=
  let g := Submodule.IsPrincipal.generator (seqAnnihilatorIdeal s)
  g * C g.leadingCoeff⁻¹

private theorem minpolySeq_spec {s : ℕ → K} {f : K[X]} (hf_ne : f ≠ 0) (hf : AnnihilatesSeq s f) :
    (minpolySeq s).Monic ∧ ∀ g : K[X], AnnihilatesSeq s g ↔ minpolySeq s ∣ g := by
  have hne_bot : seqAnnihilatorIdeal s ≠ ⊥ := fun hbot => hf_ne (Ideal.mem_bot.mp (hbot ▸ hf))
  have hgen_ne : Submodule.IsPrincipal.generator (seqAnnihilatorIdeal s) ≠ 0 := fun h0 =>
    hne_bot (by rw [← Submodule.IsPrincipal.span_singleton_generator (seqAnnihilatorIdeal s),
      h0, Ideal.span_singleton_eq_bot])
  have hlc := Polynomial.leadingCoeff_ne_zero.mpr hgen_ne
  refine ⟨Polynomial.monic_mul_leadingCoeff_inv hgen_ne, fun g => ?_⟩
  change g ∈ seqAnnihilatorIdeal s ↔ _
  rw [← Submodule.IsPrincipal.span_singleton_generator (seqAnnihilatorIdeal s),
    Ideal.mem_span_singleton]
  have hu : IsUnit (C (Submodule.IsPrincipal.generator (seqAnnihilatorIdeal s)).leadingCoeff⁻¹) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc))
  exact Associated.dvd_iff_dvd_left ⟨hu.unit, rfl⟩

end PureBM

/-! ## WordRAM Memory Representation Predicates and Instruction Bounds -/

/-- Closed-form upper instruction bound (`O(n + m)`) for one CSR sparse matrix-vector product
modulo `p`. -/
@[expose]
def spmvTime (n m : ℕ) : ℕ := 19 * m + 14 * n + 12

/-- Closed-form upper instruction bound (`O((n + 1)(n + m) + (n + 1) log p)`) for
single-projection two-pass `O(n + m)`-space streaming Wiedemann (including header decoding and
output-list packing). -/
@[expose]
def wiedemannStreamTime (n m p : ℕ) : ℕ :=
  (3 * n + 2) * spmvTime n m + 92 * n ^ 2 + (n + 1) * (18 * Nat.log 2 p + 29) + 120

/-- Closed-form upper instruction bound (`O((d + 1) n (n + m) + (d + 1) log p)`, worst-case
`O((n + 1) n (n + m) + (n + 1) log p)` at `d = n`) for unconditional deterministic
coordinate-adaptive Krylov solving at minimal polynomial degree `d` (including header decoding and
output-list packing). -/
@[expose]
def adaptiveKrylovTime (n m d p : ℕ) : ℕ :=
  (3 * d + 2) * n * spmvTime n m + 64 * n * max 1 d + 24 * n ^ 2 +
    (d + 1) * (18 * Nat.log 2 p + 29) + 96 * n + 380

private def HoldsVec (base n p : ℕ) (mem : ℕ → ℕ) (v : Fin n → ZMod p) : Prop :=
  ∀ i : Fin n, mem (base + i.val) = (v i).val

private def HoldsPoly (base d p : ℕ) (mem : ℕ → ℕ) (f : Polynomial (ZMod p)) : Prop :=
  f.natDegree ≤ d ∧ ∀ j ≤ d, mem (base + j) = (f.coeff j).val

private def HoldsSeq (base len p : ℕ) (mem : ℕ → ℕ) (s : ℕ → ZMod p) : Prop :=
  ∀ k < len, mem (base + k) = (s k).val

private def HoldsCSR (S : SparseModPSystem) (mem : ℕ → ℕ) : Prop :=
  mem 1 = S.dim ∧
  (∀ u ≤ S.dim, mem (u + 3) = CSR.offset S.dim S.rows u) ∧
  (∀ (u : Fin S.dim) (i : ℕ) (hi : i < (S.rows u).length),
    mem (2 * (CSR.offset S.dim S.rows u.val + i) + S.dim + 4) = ((S.rows u)[i].fst : ℕ) ∧
    mem (2 * (CSR.offset S.dim S.rows u.val + i) + S.dim + 5) = (S.rows u)[i].snd % S.modulus)

private theorem block_disj_left {b1 l1 b2 l2 : ℕ} (h : b1 + l1 ≤ b2) :
    ∀ a ∈ (Block.mk b1 l1).footprint, a < b2 ∨ b2 + l2 ≤ a := fun _ ha => by
  rw [Block.mem_footprint] at ha; dsimp only [Block.Owns] at ha; exact Or.inl (by omega)

private theorem block_disj_left_poly {b1 l1 b2 d : ℕ} (h : b1 + l1 ≤ b2) :
    ∀ a ∈ (Block.mk b1 l1).footprint, a < b2 ∨ b2 + d + 1 ≤ a := fun _ ha => by
  rw [Block.mem_footprint] at ha; dsimp only [Block.Owns] at ha; exact Or.inl (by omega)

private theorem block_disj_right_poly {b1 l1 b2 d : ℕ} (h : b2 + d + 1 ≤ b1) :
    ∀ a ∈ (Block.mk b1 l1).footprint, a < b2 ∨ b2 + d + 1 ≤ a := fun _ ha => by
  rw [Block.mem_footprint] at ha; dsimp only [Block.Owns] at ha; exact Or.inr (by omega)

private theorem modifies_trans_self {F : Finset ℕ} {m₁ m₂ m₃ : ℕ → ℕ}
    (h1 : Modifies F m₁ m₂) (h2 : Modifies F m₂ m₃) : Modifies F m₁ m₃ := by
  simpa only [Finset.union_self] using h1.trans h2

private theorem block_not_mem {a b l : ℕ} (h : a < b ∨ b + l ≤ a) :
    a ∉ (Block.mk b l).footprint := by
  rw [Block.mem_footprint]; dsimp only [Block.Owns]; omega

private theorem layout_fits_10n {w : ℕ} (dbase n : ℕ) (h : Fits w (dbase + 10 * n + 24)) :
    Fits w (dbase + n) ∧ Fits w (dbase + n + n) ∧ Fits w (dbase + 2 * n + n) ∧
    Fits w (dbase + 3 * n + n) ∧ Fits w (dbase + 4 * n + n) ∧ Fits w (dbase + 4 * n + n + n) ∧
    Fits w (dbase + 6 * n + n) ∧ Fits w (dbase + 6 * n + n + 1) ∧
    Fits w (dbase + 7 * n + 1 + n) ∧ Fits w (dbase + 7 * n + 1 + n + 1) ∧
    Fits w (dbase + 8 * n + 2 + n) ∧ Fits w (dbase + 8 * n + 2 + n + 1) ∧
    dbase + n + n = dbase + 2 * n ∧ dbase + 2 * n + n = dbase + 3 * n ∧
    dbase + 3 * n + n = dbase + 4 * n ∧ dbase + 4 * n + n + n = dbase + 6 * n ∧
    dbase + 6 * n + n + 1 = dbase + 7 * n + 1 ∧
    dbase + 7 * n + 1 + n + 1 = dbase + 8 * n + 2 ∧
    dbase + 8 * n + 2 + n + 1 = dbase + 9 * n + 3 :=
  ⟨h.of_le (by omega), h.of_le (by omega), h.of_le (by omega), h.of_le (by omega),
   h.of_le (by omega), h.of_le (by omega), h.of_le (by omega), h.of_le (by omega),
   h.of_le (by omega), h.of_le (by omega), h.of_le (by omega), h.of_le (by omega),
   by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem prime_one_le_log2 {p : ℕ} [Fact p.Prime] : 1 ≤ Nat.log 2 p :=
  Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using (Fact.out : p.Prime).two_le)

private theorem annihilatesSeq_proj_minpolyVec {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (b u : Fin n → K) :
    AnnihilatesSeq (fun k => u ⬝ᵥ ((A ^ k) *ᵥ b)) (minpolyVec A b) := fun _ => by
  rw [annihilatesSeq_of_mul_vec, aeval_minpolyVec_mulVec, mulVec_zero, dotProduct_zero]

private theorem block_disj_right {b1 l1 b2 l2 : ℕ} (h : b2 + l2 ≤ b1) :
    ∀ a ∈ (Block.mk b1 l1).footprint, a < b2 ∨ b2 + l2 ≤ a := fun _ ha => by
  rw [Block.mem_footprint] at ha; dsimp only [Block.Owns] at ha; exact Or.inr (by omega)

private theorem block_disj_ge {b1 l1 d : ℕ} (h : d ≤ b1) :
    ∀ a ∈ (Block.mk b1 l1).footprint, d ≤ a := fun _ ha => by
  rw [Block.mem_footprint] at ha; dsimp only [Block.Owns] at ha; omega

private theorem holdsVec_frame {base n p : ℕ} {F : Finset ℕ} {m m' : ℕ → ℕ}
    {v : Fin n → ZMod p} (h : HoldsVec base n p m v)
    (hdisj : ∀ a ∈ F, a < base ∨ base + n ≤ a) (hmod : Modifies F m m') :
    HoldsVec base n p m' v := by
  intro i
  have hnot : base + i.val ∉ F := (by intro hmem; have := hdisj (base + i.val) hmem; omega)
  rw [hmod _ hnot, h i]

private theorem holdsPoly_frame {base d p : ℕ} {F : Finset ℕ} {m m' : ℕ → ℕ}
    {f : Polynomial (ZMod p)} (h : HoldsPoly base d p m f)
    (hdisj : ∀ a ∈ F, a < base ∨ base + d + 1 ≤ a) (hmod : Modifies F m m') :
    HoldsPoly base d p m' f := by
  refine ⟨h.1, fun j hj => ?_⟩
  have hnot : base + j ∉ F := (by intro hmem; have := hdisj (base + j) hmem; omega)
  rw [hmod _ hnot, h.2 j hj]

private theorem holdsSeq_frame {base len p : ℕ} {F : Finset ℕ} {m m' : ℕ → ℕ}
    {s : ℕ → ZMod p} (h : HoldsSeq base len p m s)
    (hdisj : ∀ a ∈ F, a < base ∨ base + len ≤ a) (hmod : Modifies F m m') :
    HoldsSeq base len p m' s := by
  intro k hk; have hnot : base + k ∉ F := (by intro hmem; have := hdisj (base + k) hmem; omega)
  rw [hmod _ hnot, h k hk]

private theorem holdsCSR_frame {S : SparseModPSystem} {F : Finset ℕ} {m m' : ℕ → ℕ}
    (h : HoldsCSR S m) (hdisj : ∀ a ∈ F, CSR.dbase S.dim S.rows ≤ a)
    (hmod : Modifies F m m') : HoldsCSR S m' := by
  have hlt : ∀ a < CSR.dbase S.dim S.rows, m' a = m a := by
    intro a ha
    refine hmod a fun hmem => ?_
    have := hdisj a hmem; omega
  refine ⟨?_, fun u hu => ?_, fun u i hi => ?_⟩
  · rw [hlt 1 (by unfold CSR.dbase; omega), h.1]
  · rw [hlt (u + 3) (by unfold CSR.dbase; omega), h.2.1 u hu]
  · have hltm := CSR.offset_add_lt_m S.dim S.rows u hi; constructor
    · rw [hlt _ (by unfold CSR.dbase; omega), (h.2.2 u i hi).1]
    · rw [hlt _ (by unfold CSR.dbase; omega), (h.2.2 u i hi).2]

private theorem modifies_subset {F G : Finset ℕ} {m m' : ℕ → ℕ}
    (hsub : F ⊆ G) (h : Modifies F m m') : Modifies G m m' :=
  fun a ha => h a fun hF => ha (hsub hF)

private theorem block_subset_of_le {b₁ l₁ b₂ l₂ : ℕ}
    (hlo : b₂ ≤ b₁) (hhi : b₁ + l₁ ≤ b₂ + l₂) :
    (Block.mk b₁ l₁).footprint ⊆ (Block.mk b₂ l₂).footprint := by
  intro a ha; rw [Block.mem_footprint] at ha ⊢; dsimp only [Block.Owns] at ha ⊢; omega

private theorem modifies_bsub {b1 l1 b2 l2 : ℕ} {m₁ m₂ : ℕ → ℕ}
    (hlo : b2 ≤ b1) (hhi : b1 + l1 ≤ b2 + l2)
    (h : Modifies (Block.mk b1 l1).footprint m₁ m₂) :
    Modifies (Block.mk b2 l2).footprint m₁ m₂ :=
  modifies_subset (block_subset_of_le hlo hhi) h

private theorem modifies_union_bsub {b1 l1 b2 l2 b l : ℕ} {m m' : ℕ → ℕ}
    (h1 : b ≤ b1) (h1' : b1 + l1 ≤ b + l) (h2 : b ≤ b2) (h2' : b2 + l2 ≤ b + l)
    (hm : Modifies ((Block.mk b1 l1).footprint ∪ (Block.mk b2 l2).footprint) m m') :
    Modifies (Block.mk b l).footprint m m' :=
  modifies_subset (Finset.union_subset (block_subset_of_le h1 h1') (block_subset_of_le h2 h2')) hm

private theorem zmod_val_add_mul {p : ℕ} [Fact p.Prime] (a b c : ZMod p) :
    (a.val + b.val * c.val) % p = (a + b * c).val := by
  have hp : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have h : ((a.val + b.val * c.val : ℕ) : ZMod p) = a + b * c := by push_cast; simp
  rw [← ZMod.val_natCast, h]

private theorem zmod_val_mul {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    (a.val * b.val) % p = (a * b).val := by
  have hp : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have h : ((a.val * b.val : ℕ) : ZMod p) = a * b := by push_cast; simp
  rw [← ZMod.val_natCast, h]

private theorem zmod_val_add_mod_mul {p : ℕ} [Fact p.Prime] (a : ZMod p) (b : ℕ) (c : ZMod p) :
    (a.val + (b % p) * c.val) % p = (a + (b : ZMod p) * c).val := by
  have hp : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hb : (b % p) = ((b : ZMod p)).val := by rw [ZMod.val_natCast]
  rw [hb]; exact zmod_val_add_mul a (b : ZMod p) c

private theorem fits_mul_of_lt {w p a b : ℕ} (hmod : Fits w (p * p + p + 4))
    (ha : a < p) (hb : b < p) : Fits w (a * b) :=
  hmod.of_le ((Nat.mul_le_mul (le_of_lt ha) (le_of_lt hb)).trans (by omega))

private theorem fits_add_mul_of_lt {w p a b c : ℕ} (hmod : Fits w (p * p + p + 4))
    (ha : a < p) (hb : b < p) (hc : c < p) : Fits w (a + b * c) :=
  hmod.of_le ((Nat.add_le_add (le_of_lt ha) (Nat.mul_le_mul (le_of_lt hb) (le_of_lt hc))).trans
    (by omega))

private theorem fits_of_le_p {w p a : ℕ} (hmod : Fits w (p * p + p + 4)) (ha : a ≤ p) :
    Fits w a :=
  hmod.of_le (by omega)

private theorem fits_mod_p_basics {w p : ℕ} [Fact p.Prime] (hmod : Fits w (p * p + p + 4)) :
    0 < p ∧ Fits w p ∧ Fits w 1 :=
  ⟨(Fact.out : p.Prime).pos, hmod.of_le (by nlinarith), hmod.of_le (by nlinarith)⟩

private theorem zmod_sub_val_eq_neg_val {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    p - a.val = (-a).val := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have ha_lt : a.val < p := ZMod.val_lt a
  have ha_pos : 0 < a.val := Nat.pos_of_ne_zero fun h0 =>
    ha (by rw [← ZMod.natCast_zmod_val a, h0, Nat.cast_zero])
  have hcast : ((p - a.val : ℕ) : ZMod p) = -a := by
    rw [Nat.cast_sub ha_lt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private theorem zmod_neg_fits {w p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0)
    (hmod : Fits w (p * p + p + 4)) :
    p - a.val = (-a).val ∧ Fits w (p - a.val) ∧ -a ≠ 0 :=
  ⟨zmod_sub_val_eq_neg_val ha, (fits_of_le_p hmod le_rfl).of_le (Nat.sub_le _ _),
    neg_ne_zero.mpr ha⟩

private theorem csr_dbase_layout {w : ℕ} (S : SparseModPSystem)
    {mem : ℕ → ℕ} (hcsr : HoldsCSR S mem)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 24)) :
    let dbase := CSR.dbase S.dim S.rows
    Fits w 1 ∧ Fits w 2 ∧ Fits w 3 ∧ Fits w 4 ∧
    mem 1 = S.dim ∧ mem (S.dim + 3) = CSR.m S.dim S.rows ∧
    CSR.m S.dim S.rows + CSR.m S.dim S.rows + S.dim + 4 = dbase ∧
    Fits w (S.dim + 3) ∧ Fits w (CSR.m S.dim S.rows + CSR.m S.dim S.rows) ∧
    Fits w (CSR.m S.dim S.rows + CSR.m S.dim S.rows + S.dim) ∧ Fits w dbase := by
  refine ⟨hmod.of_le (by nlinarith), hmod.of_le (by nlinarith), hmod.of_le (by nlinarith),
    hmod.of_le (by nlinarith), hcsr.1, by rw [hcsr.2.1 S.dim le_rfl, CSR.offset_n],
    by unfold CSR.dbase; omega, hspace.of_le (by unfold CSR.dbase; omega),
    hspace.of_le (by unfold CSR.dbase; omega), hspace.of_le (by unfold CSR.dbase; omega),
    hspace.of_le (by omega)⟩

private theorem layout_fits_6n_chain {w : ℕ} (dbase n : ℕ) (h : Fits w (dbase + 10 * n + 24)) :
    Fits w (dbase + 2 * n + n) ∧ Fits w (dbase + 2 * n + n + n) ∧
    Fits w (dbase + 2 * n + n + n + n) ∧ Fits w (dbase + 2 * n + n + n + n + n) ∧
    dbase + 2 * n + n + n + n + n = dbase + 6 * n :=
  ⟨h.of_le (by omega), h.of_le (by omega), h.of_le (by omega), h.of_le (by omega), by omega⟩

private theorem pingPong_bounds {w base n r1 r2 bF lF : ℕ}
    (h : (r1 = base ∧ r2 = base + n) ∨ (r1 = base + n ∧ r2 = base))
    (hf1 : Fits w (base + n)) (hf2 : Fits w (base + n + n))
    (hF1 : bF ≤ base) (hF2 : base + 2 * n ≤ bF + lF) :
    Fits w (r1 + n) ∧ Fits w (r2 + n) ∧ (r2 + n ≤ r1 ∨ r1 + n ≤ r2) ∧
    base ≤ r2 ∧ (Block.mk r2 n).footprint ⊆ (Block.mk bF lF).footprint ∧
    ((r2 = base ∧ r1 = base + n) ∨ (r2 = base + n ∧ r1 = base)) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hf1, hf2, Or.inr le_rfl, Nat.le_add_right _ _,
      block_subset_of_le (by omega) (by omega), Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨hf2, hf1, Or.inl le_rfl, le_rfl,
      block_subset_of_le (by omega) (by omega), Or.inl ⟨rfl, rfl⟩⟩

/-! ## Core WordRAM Subroutines -/

/-! ### 1. Modular Inversion modulo prime `p` via binary exponentiation `a ^ (p - 2) % p` -/

private def modInvBody : Code .standard 7 :=
  let rBase : Fin 7 := 0; let rP : Fin 7 := 1; let rRes : Fin 7 := 2; let rExp : Fin 7 := 3
  let rOne : Fin 7 := 4; let rTmp : Fin 7 := 6
  ram[
    rTmp ← rExp &&& rOne;
    if rTmp = rOne then [ rRes ← rRes * rBase; rRes ← rRes % rP ] else [ rTmp ← #0 ];
    rBase ← rBase * rBase; rBase ← rBase % rP; rExp ← rExp >>> rOne
  ]

private def modInvCode : Code .standard 7 :=
  let rP : Fin 7 := 1; let rRes : Fin 7 := 2; let rExp : Fin 7 := 3; let rOne : Fin 7 := 4
  let rZero : Fin 7 := 5; let rTmp : Fin 7 := 6
  ram[
    rRes ← #1; rOne ← #1; rZero ← #0; rTmp ← #2; rExp ← rP - rTmp;
    while rZero < rExp do [ ⟪modInvBody⟫ ]
  ]

private theorem modInvCode_exec {w p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0)
    (hmod : Fits w (p * p + p + 4)) (x : Data 7)
    (ha_reg : x.regs 0 = a.val) (hp_reg : x.regs 1 = p) :
    ∃ y, ExecWithin w modInvCode x y (9 * Nat.log 2 p + 16) ∧
      y.regs 2 = a⁻¹.val ∧ y.regs 1 = p ∧ y.mem = x.mem := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨hp_pos, hfit_p, hfit_1⟩ := fits_mod_p_basics hmod
  have ha_lt : a.val < p := ZMod.val_lt a
  have hfit_2 : Fits w 2 := hmod.of_le (by nlinarith)
  have hinv_pow : a ^ (p - 2) = a⁻¹ := eq_inv_of_mul_eq_one_right <| by
    rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one ha
  wram_exec [modInvCode, hp_reg]
  let I (y : Data 7) : Prop :=
    y.regs 1 = p ∧ y.regs 4 = 1 ∧ y.regs 5 = 0 ∧ y.regs 0 < p ∧ y.regs 2 < p ∧ y.regs 3 ≤ p ∧
    (y.regs 2 : ZMod p) * (y.regs 0 : ZMod p) ^ (y.regs 3) = a ^ (p - 2) ∧ y.mem = x.mem
  let μ (y : Data 7) : ℕ := if y.regs 3 = 0 then 0 else Nat.log 2 (y.regs 3) + 1
  refine WP.of_spec (ExecWithin.loop_invariant (T := 7) I μ ?_ ?_) ?_
  · rintro y ⟨hyp, hy4, hy5, hy0, hy2, hy3, hyinv, hym⟩ hc
    have hexp_pos : 0 < y.regs 3 := by simpa only [Cond.holds_lt, hy5] using hc
    have hmul_rb : Fits w (y.regs 2 * y.regs 0) := hmod.of_le (by nlinarith)
    have hmul_bb : Fits w (y.regs 0 * y.regs 0) := hmod.of_le (by nlinarith)
    have hmod_rb : Fits w (y.regs 2 * y.regs 0 % p) := hfit_p.of_le (le_of_lt (Nat.mod_lt _ hp_pos))
    have hmod_bb : Fits w (y.regs 0 * y.regs 0 % p) := hfit_p.of_le (le_of_lt (Nat.mod_lt _ hp_pos))
    have hband_eq : (y.regs 3 &&& 1) = y.regs 3 % 2 := Nat.and_one_is_mod (y.regs 3)
    have hband_fit : Fits w (y.regs 3 &&& 1) := by
      rw [hband_eq]
      exact hfit_2.of_le (by omega)
    have hshr_eq : (y.regs 3 >>> 1) = y.regs 3 / 2 := by simp [Nat.shiftRight_eq_div_pow]
    have hshr_fit : Fits w (y.regs 3 >>> 1) := by
      rw [hshr_eq]
      exact hfit_p.of_le (by omega)
    have hdec : (if y.regs 3 >>> 1 = 0 then 0 else Nat.log 2 (y.regs 3 >>> 1) + 1) <
        (if y.regs 3 = 0 then 0 else Nat.log 2 (y.regs 3) + 1) := by
      rw [hshr_eq]
      simp only [show y.regs 3 ≠ 0 by omega, ↓reduceIte]
      by_cases hdiv : y.regs 3 / 2 = 0
      · simp [hdiv]
      · simp only [hdiv, ↓reduceIte]
        rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) (show 2 ≤ y.regs 3 by omega)]
        omega
    have hpow_step : ∀ (r b : ZMod p) (e : ℕ),
        (if e % 2 = 1 then r * b else r) * (b * b) ^ (e / 2) = r * b ^ e := fun r b e => by
      rw [show (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) by rw [← sq, ← pow_mul]]
      split_ifs with hodd
      · rw [mul_assoc, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
      · rw [show 2 * (e / 2) = e by omega]
    have hcast_mul : ∀ u v : ℕ, ((u * v % p : ℕ) : ZMod p) = (u : ZMod p) * (v : ZMod p) :=
      fun u v => by rw [ZMod.natCast_mod, Nat.cast_mul]
    wram_exec [modInvBody, hyp, hy4]
    · dsimp only [I, μ]
      wram_simp [hyp, hy4, hy5, hym]
      refine ⟨⟨Nat.mod_lt _ hp_pos, Nat.mod_lt _ hp_pos, by omega, ?_⟩, hdec⟩
      rw [hcast_mul, hcast_mul, hshr_eq]
      have hst := hpow_step (y.regs 2 : ZMod p) (y.regs 0 : ZMod p) (y.regs 3)
      simp only [show y.regs 3 % 2 = 1 by omega, ↓reduceIte] at hst
      rw [hst, hyinv]
    · dsimp only [I, μ]
      wram_simp [hyp, hy4, hy5, hym]
      refine ⟨⟨Nat.mod_lt _ hp_pos, hy2, by omega, ?_⟩, hdec⟩
      rw [hcast_mul, hshr_eq]
      have hst := hpow_step (y.regs 2 : ZMod p) (y.regs 0 : ZMod p) (y.regs 3)
      simp only [show y.regs 3 % 2 ≠ 1 by omega, ↓reduceIte] at hst
      rw [hst, hyinv]
  · dsimp only [I]
    wram_simp [ha_reg, hp_reg]
    exact ⟨ha_lt, by omega, by omega, by simp⟩
  · rintro y ⟨⟨hyp, -, hy5, -, hy2, -, hyinv, hym⟩, hstop⟩
    have he0 : y.regs 3 = 0 := by
      simp only [Cond.holds_lt, hy5] at hstop
      omega
    have hμ0 : μ (((((x.set 2 1).set 4 1).set 5 0).set 6 2).set 3 (p - 2)) ≤ Nat.log 2 p + 1 := by
      dsimp only [μ]
      wram_simp
      split_ifs with h0
      · omega
      · have hle := Nat.log_mono_right (b := 2) (show p - 2 ≤ p by omega)
        omega
    refine ⟨by wram_simp; nlinarith, ?_, hyp, hym⟩
    rw [he0, pow_zero, mul_one, hinv_pow] at hyinv
    rw [← hyinv, ZMod.val_natCast, Nat.mod_eq_of_lt hy2]

private theorem WP.of_loop_potential_state {B : Basis} {r w : ℕ} {σ : Type*}
    {cond : Cond r} {body : Code B r} {x : Data r} {Q : Data r → ℕ → Prop}
    (I : σ → Data r → Prop) (μ : σ → ℕ)
    (hbody : ∀ s y, I s y → cond.Holds y →
      ∃ s' z t, ExecWithin w body y z t ∧ I s' z ∧ t + 2 + μ s' ≤ μ s)
    {s : σ} (hx : I s x)
    (hQ : ∀ s' y, I s' y → ¬cond.Holds y → Q y (μ s + 2)) :
    WP w (.loop cond body) x Q := by
  obtain ⟨s', y, he, hI, hstop⟩ := ExecWithin.loop_potential_state I μ hbody hx
  exact WP.of_execWithin he (hQ s' y hI hstop)

/-! ### 2. CSR Sparse Matrix-Vector Product `out ← A *ᵥ inp` mod `p` -/

private def spmvInnerBody : Code .standard 14 :=
  let rP : Fin 14 := 1; let rIn : Fin 14 := 2; let rOne : Fin 14 := 4; let rEdgeBase : Fin 14 := 5
  let rCur : Fin 14 := 8; let rAcc : Fin 14 := 10; let rAddr : Fin 14 := 11
  let rCol : Fin 14 := 12; let rVal : Fin 14 := 13
  ram[
    rAddr ← rCur + rCur; rAddr ← rAddr + rEdgeBase; rCol ← *rAddr; rAddr ← rAddr + rOne;
    rVal ← *rAddr; rCol ← rIn + rCol; rCol ← *rCol; rVal ← rVal * rCol; rAcc ← rAcc + rVal;
    rAcc ← rAcc % rP; rCur ← rCur + rOne
  ]

private def spmvOuterBody : Code .standard 14 :=
  let rOut : Fin 14 := 3; let rOne : Fin 14 := 4; let rRow : Fin 14 := 6
  let rOffPtr : Fin 14 := 7; let rCur : Fin 14 := 8; let rEnd : Fin 14 := 9
  let rAcc : Fin 14 := 10; let rAddr : Fin 14 := 11
  ram[
    rOffPtr ← rOffPtr + rOne; rEnd ← *rOffPtr; rAcc ← #0;
    while rCur < rEnd do [ ⟪spmvInnerBody⟫ ];
    rAddr ← rOut + rRow; *rAddr ← rAcc; rRow ← rRow + rOne
  ]

private def spmvCode : Code .standard 14 :=
  let rN : Fin 14 := 0; let rOne : Fin 14 := 4; let rEdgeBase : Fin 14 := 5
  let rRow : Fin 14 := 6; let rOffPtr : Fin 14 := 7; let rCur : Fin 14 := 8
  let rAddr : Fin 14 := 11
  ram[
    rOne ← #1; rAddr ← #4; rEdgeBase ← rN + rAddr; rRow ← #0; rOffPtr ← #3; rCur ← *rOffPtr;
    while rRow < rN do [ ⟪spmvOuterBody⟫ ]
  ]

private theorem spmvOuterBody_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    {inBase outBase row : ℕ} {v : Fin S.dim → ZMod S.modulus} (hrow_lt : row < S.dim)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hdbase : Fits w (CSR.dbase S.dim S.rows))
    (hin_fit : Fits w (inBase + S.dim)) (hout_fit : Fits w (outBase + S.dim))
    (hdisj_csr : CSR.dbase S.dim S.rows ≤ outBase)
    (hdisj_in : outBase + S.dim ≤ inBase ∨ inBase + S.dim ≤ outBase)
    {y : Data 14} (h0 : y.regs 0 = S.dim) (h1 : y.regs 1 = S.modulus)
    (h2 : y.regs 2 = inBase) (h3 : y.regs 3 = outBase) (h4 : y.regs 4 = 1)
    (h5 : y.regs 5 = S.dim + 4) (h6 : y.regs 6 = row) (h7 : y.regs 7 = row + 3)
    (h8 : y.regs 8 = CSR.offset S.dim S.rows row)
    (hycsr : HoldsCSR S y.mem) (hyv : HoldsVec inBase S.dim S.modulus y.mem v) :
    ∃ y', ExecWithin w spmvOuterBody y y' (13 * (S.rows ⟨row, hrow_lt⟩).length + 8) ∧
      y'.regs 0 = S.dim ∧ y'.regs 1 = S.modulus ∧ y'.regs 2 = inBase ∧ y'.regs 3 = outBase ∧
      y'.regs 4 = 1 ∧ y'.regs 5 = S.dim + 4 ∧ y'.regs 6 = row + 1 ∧ y'.regs 7 = row + 4 ∧
      y'.regs 8 = CSR.offset S.dim S.rows (row + 1) ∧ HoldsCSR S y'.mem ∧
      HoldsVec inBase S.dim S.modulus y'.mem v ∧
      y'.mem (outBase + row) = ((S.toMatrix *ᵥ v) ⟨row, hrow_lt⟩).val ∧
      (∀ a, a ≠ outBase + row → y'.mem a = y.mem a) ∧
      Modifies (Block.mk outBase S.dim).footprint y.mem y'.mem := by
  obtain ⟨hp_pos, hfit_p, _⟩ := fits_mod_p_basics hmod
  let u : Fin S.dim := ⟨row, hrow_lt⟩
  have hoff_next : y.mem (row + 4) = CSR.offset S.dim S.rows (row + 1) := by
    simpa only [show row + 1 + 3 = row + 4 by omega] using hycsr.2.1 (row + 1) (by omega)
  have hoff_succ := CSR.offset_succ S.dim S.rows hrow_lt
  have hoff_le_m : CSR.offset S.dim S.rows (row + 1) ≤ CSR.m S.dim S.rows :=
    CSR.offset_n S.dim S.rows ▸ CSR.offset_mono S.dim S.rows (by omega)
  have hfit_offPtr : Fits w (row + 4) := hdbase.of_le (by unfold CSR.dbase; omega)
  have hfit_outAddr : Fits w (outBase + row) := hout_fit.of_le (by omega)
  have hfit_row1 : Fits w (row + 1) := hdbase.of_le (by unfold CSR.dbase; omega)
  wram_exec [spmvOuterBody, h4, h7, hoff_next]
  let P (cur : ℕ) (z : Data 14) : Prop :=
    CSR.offset S.dim S.rows row ≤ cur ∧ cur ≤ CSR.offset S.dim S.rows (row + 1) ∧
    z.regs 0 = S.dim ∧ z.regs 1 = S.modulus ∧ z.regs 2 = inBase ∧ z.regs 3 = outBase ∧
    z.regs 4 = 1 ∧ z.regs 5 = S.dim + 4 ∧ z.regs 6 = row ∧ z.regs 7 = row + 4 ∧
    z.regs 9 = CSR.offset S.dim S.rows (row + 1) ∧
    z.regs 10 = (((S.rows u).take (cur - CSR.offset S.dim S.rows row)).map
      fun e => (e.snd : ZMod S.modulus) * v e.fst).sum.val ∧
    z.mem = y.mem
  refine WP.of_spec (ExecWithin.loop_count (N := CSR.offset S.dim S.rows (row + 1)) (T := 11)
    P (fun _ hz => hz.2.2.2.2.2.2.2.2.2.2.1) ?_ ?_ ?_) ?_
  · rintro z ⟨hcur_lo, hcur_hi, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7, hz9, hz10, hzm⟩ hcur_lt
    set k := z.regs 8 - CSR.offset S.dim S.rows row
    have hk_lt : k < (S.rows u).length := by dsimp only [u]; omega
    have hcur_eq : CSR.offset S.dim S.rows u.val + k = z.regs 8 := by dsimp only [u]; omega
    have hltm : z.regs 8 < CSR.m S.dim S.rows := by omega
    have htarget := (hycsr.2.2 u k hk_lt).1
    have hweight := (hycsr.2.2 u k hk_lt).2
    rw [hcur_eq] at htarget hweight
    have haddr_eq1 : z.regs 8 + z.regs 8 + (S.dim + 4) = 2 * z.regs 8 + S.dim + 4 := by omega
    have haddr_eq2 : 2 * z.regs 8 + S.dim + 4 + 1 = 2 * z.regs 8 + S.dim + 5 := by omega
    have hfit_2c : Fits w (z.regs 8 + z.regs 8) := hdbase.of_le (by unfold CSR.dbase; omega)
    have hfit_a1 : Fits w (z.regs 8 + z.regs 8 + (S.dim + 4)) :=
      hdbase.of_le (by unfold CSR.dbase; omega)
    have hfit_a2 : Fits w (2 * z.regs 8 + S.dim + 4 + 1) :=
      hdbase.of_le (by unfold CSR.dbase; omega)
    have hfit_c1 : Fits w (z.regs 8 + 1) := hdbase.of_le (by unfold CSR.dbase; omega)
    have hcol_lt : ((S.rows u)[k].fst : ℕ) < S.dim := (S.rows u)[k].fst.isLt
    have hfit_inCol : Fits w (inBase + ((S.rows u)[k].fst : ℕ)) := hin_fit.of_le (by omega)
    have hv_col : y.mem (inBase + ((S.rows u)[k].fst : ℕ)) = (v (S.rows u)[k].fst).val :=
      hyv (S.rows u)[k].fst
    have hacc_lt : z.regs 10 < S.modulus := by rw [hz10]; exact ZMod.val_lt _
    have hw_lt : (S.rows u)[k].snd % S.modulus < S.modulus := Nat.mod_lt _ hp_pos
    have hv_lt : (v (S.rows u)[k].fst).val < S.modulus := ZMod.val_lt _
    have hfit_prod := fits_mul_of_lt hmod hw_lt hv_lt
    have hfit_sum := fits_add_mul_of_lt hmod hacc_lt hw_lt hv_lt
    have hfit_mod : Fits w ((z.regs 10 + ((S.rows u)[k].snd % S.modulus) *
        (v (S.rows u)[k].fst).val) % S.modulus) :=
      hfit_p.of_le (Nat.le_of_lt (Nat.mod_lt _ hp_pos))
    wram_exec [spmvInnerBody, hz1, hz2, hz4, hz5, hzm, haddr_eq1, htarget, haddr_eq2, hweight,
      hv_col]
    dsimp only [P]
    wram_simp [hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7, hz9, hzm]
    refine ⟨by omega, by omega, ?_⟩
    rw [show z.regs 8 + 1 - CSR.offset S.dim S.rows row = k + 1 by omega,
      List.take_succ_eq_append_getElem hk_lt, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton, hz10]
    exact zmod_val_add_mod_mul _ _ _
  · wram_simp [h8]
    omega
  · dsimp only [P]
    wram_simp [h0, h1, h2, h3, h4, h5, h6, h8]
    exact ⟨le_rfl, by omega, by simp⟩
  · rintro z ⟨⟨-, -, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7, -, hz10, hzm⟩, hz8⟩
    wram_exec [hz3, hz4, hz6]
    have hz10_eq : z.regs 10 = ((S.toMatrix *ᵥ v) u).val := by
      rw [hz10, show CSR.offset S.dim S.rows (row + 1) - CSR.offset S.dim S.rows row =
        (S.rows u).length by dsimp only [u]; omega, List.take_length, S.toMatrix_mulVec]
    have hw : Modifies (Block.mk outBase S.dim).footprint y.mem
        (Function.update y.mem (outBase + row) (z.regs 10)) :=
      Modifies.write_of_owns ⟨by omega, by omega⟩ _
    wram_simp [hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7, hz8, hzm]
    exact ⟨holdsCSR_frame hycsr (block_disj_ge hdisj_csr) hw,
      holdsVec_frame hyv (hdisj_in.elim block_disj_left block_disj_right) hw, hz10_eq,
      fun a ha => by wram_simp [hzm, Function.update_of_ne ha], hw⟩

private theorem spmvCode_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    {inBase outBase : ℕ} {v : Fin S.dim → ZMod S.modulus}
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hdbase : Fits w (CSR.dbase S.dim S.rows))
    (hin_fit : Fits w (inBase + S.dim)) (hout_fit : Fits w (outBase + S.dim))
    (hdisj_csr : CSR.dbase S.dim S.rows ≤ outBase)
    (hdisj_in : outBase + S.dim ≤ inBase ∨ inBase + S.dim ≤ outBase)
    (x : Data 14) (hn : x.regs 0 = S.dim) (hp : x.regs 1 = S.modulus)
    (hin : x.regs 2 = inBase) (hout : x.regs 3 = outBase)
    (hcsr : HoldsCSR S x.mem) (hv : HoldsVec inBase S.dim S.modulus x.mem v) :
    ∃ y, ExecWithin w spmvCode x y (13 * CSR.m S.dim S.rows + 10 * S.dim + 9) ∧
      HoldsVec outBase S.dim S.modulus y.mem (S.toMatrix *ᵥ v) ∧
      Modifies (Block.mk outBase S.dim).footprint x.mem y.mem ∧
      y.regs 0 = S.dim ∧ y.regs 1 = S.modulus ∧ y.regs 2 = inBase ∧ y.regs 3 = outBase := by
  have hfit_4 : Fits w 4 := hmod.of_le (by nlinarith)
  have hfit_3 : Fits w 3 := hmod.of_le (by nlinarith)
  have hfit_1 : Fits w 1 := hmod.of_le (by nlinarith)
  have hfit_edgeBase : Fits w (S.dim + 4) := hdbase.of_le (by unfold CSR.dbase; omega)
  have hmem3 : x.mem 3 = 0 := by
    simpa [CSR.offset] using hcsr.2.1 0 (Nat.zero_le _)
  wram_exec [spmvCode, hn, hmem3]
  let I (row : ℕ) (y : Data 14) : Prop :=
    row ≤ S.dim ∧
    y.regs 0 = S.dim ∧ y.regs 1 = S.modulus ∧ y.regs 2 = inBase ∧ y.regs 3 = outBase ∧
    y.regs 4 = 1 ∧ y.regs 5 = S.dim + 4 ∧ y.regs 6 = row ∧ y.regs 7 = row + 3 ∧
    y.regs 8 = CSR.offset S.dim S.rows row ∧ HoldsCSR S y.mem ∧
    HoldsVec inBase S.dim S.modulus y.mem v ∧
    (∀ i : Fin S.dim, i.val < row → y.mem (outBase + i.val) = ((S.toMatrix *ᵥ v) i).val) ∧
    Modifies (Block.mk outBase S.dim).footprint x.mem y.mem
  let μ (row : ℕ) : ℕ :=
    13 * (CSR.m S.dim S.rows - CSR.offset S.dim S.rows row) + 10 * (S.dim - row)
  refine WP.of_loop_potential_state I μ ?_ (s := 0) ?_ ?_
  · rintro row y ⟨hrow_le, h0, h1, h2, h3, h4, h5, h6, h7, h8, hycsr, hyv, hdone, hymod⟩ hc
    have hrow_lt : row < S.dim := by simpa only [Cond.holds_lt, h6, h0] using hc
    have hoff_succ := CSR.offset_succ S.dim S.rows hrow_lt
    have hoff_le_m : CSR.offset S.dim S.rows (row + 1) ≤ CSR.m S.dim S.rows :=
      CSR.offset_n S.dim S.rows ▸ CSR.offset_mono S.dim S.rows (by omega)
    obtain ⟨y', he, r0, r1, r2, r3, r4, r5, r6, r7, r8, hcsr', hv', hcur, hne, hw⟩ :=
      spmvOuterBody_exec S hrow_lt hmod hdbase hin_fit hout_fit hdisj_csr hdisj_in
        h0 h1 h2 h3 h4 h5 h6 h7 h8 hycsr hyv
    refine ⟨row + 1, y', _, he, ⟨by omega, r0, r1, r2, r3, r4, r5, r6, r7, r8, hcsr', hv',
      fun i hi => ?_, modifies_trans_self hymod hw⟩, ?_⟩
    · by_cases hir : i.val = row
      · have hiu : i = ⟨row, hrow_lt⟩ := Fin.ext hir
        rw [hir, hiu, hcur]
      · rw [hne _ (by omega)]
        exact hdone i (by omega)
    · dsimp only [μ]
      rw [hoff_succ]
      omega
  · dsimp only [I]
    wram_simp [hn, hp, hin, hout, hcsr, hv]
    exact ⟨Nat.zero_le _, by simp [CSR.offset], fun _ h => False.elim h, Modifies.refl _ _⟩
  · rintro row y ⟨hrow_le, h0, h1, h2, h3, -, -, h6, -, -, -, -, hdone, hymod⟩ hstop
    have hrow_eq : row = S.dim := by
      simp only [Cond.holds_lt, h6, h0] at hstop
      omega
    refine ⟨?_, fun i => hdone i (by omega), hymod, h0, h1, h2, h3⟩
    dsimp only [μ]
    wram_simp
    have hoff0 : CSR.offset S.dim S.rows 0 = 0 := by simp [CSR.offset]
    rw [hoff0]
    omega

/-! ### 3. Modular Dot Product `acc ← (u ⬝ᵥ v) % p` -/

private def dotProdBody : Code .standard 9 :=
  let rP : Fin 9 := 1; let rUPtr : Fin 9 := 2; let rVPtr : Fin 9 := 3; let rAcc : Fin 9 := 4
  let rOne : Fin 9 := 6; let rT1 : Fin 9 := 7; let rT2 : Fin 9 := 8
  ram[
    rT1 ← *rUPtr; rT2 ← *rVPtr; rT1 ← rT1 * rT2; rAcc ← rAcc + rT1; rAcc ← rAcc % rP;
    rUPtr ← rUPtr + rOne; rVPtr ← rVPtr + rOne
  ]

private def dotProdCode : Code .standard 9 :=
  let rN : Fin 9 := 0; let rUPtr : Fin 9 := 2; let rAcc : Fin 9 := 4; let rUEnd : Fin 9 := 5
  let rOne : Fin 9 := 6
  ram[
    rAcc ← #0; rOne ← #1; rUEnd ← rUPtr + rN;
    while rUPtr < rUEnd do [ ⟪dotProdBody⟫ ]
  ]

private theorem dotProdCode_exec {w n p uBase vBase : ℕ} [Fact p.Prime]
    {u v : Fin n → ZMod p} (hmod : Fits w (p * p + p + 4))
    (hu_fit : Fits w (uBase + n)) (hv_fit : Fits w (vBase + n))
    (x : Data 9) (hn : x.regs 0 = n) (hp : x.regs 1 = p)
    (hu_reg : x.regs 2 = uBase) (hv_reg : x.regs 3 = vBase)
    (hu : HoldsVec uBase n p x.mem u) (hv : HoldsVec vBase n p x.mem v) :
    ∃ y, ExecWithin w dotProdCode x y (9 * n + 5) ∧
      y.regs 4 = (u ⬝ᵥ v).val ∧ y.mem = x.mem := by
  obtain ⟨hp_pos, hfit_p, hfit_1⟩ := fits_mod_p_basics hmod
  wram_exec [dotProdCode, hn, hu_reg]
  let P (pos : ℕ) (z : Data 9) : Prop :=
    uBase ≤ pos ∧ pos ≤ uBase + n ∧
    z.regs 1 = p ∧ z.regs 3 = vBase + (pos - uBase) ∧ z.regs 5 = uBase + n ∧ z.regs 6 = 1 ∧
    z.regs 4 = (∑ i : Fin n, if i.val < pos - uBase then u i * v i else 0).val ∧
    z.mem = x.mem
  refine WP.of_spec (ExecWithin.loop_count (N := uBase + n) (T := 7) P
    (fun _ hz => hz.2.2.2.2.1) ?_ ?_ ?_) ?_
  · rintro z ⟨hlo, hhi, hz1, hz3, hz5, hz6, hz4, hzm⟩ hlt
    set k := z.regs 2 - uBase
    have hk_lt : k < n := by omega
    let ki : Fin n := ⟨k, hk_lt⟩
    have hpos_eq : uBase + k = z.regs 2 := by omega
    have hu_val : x.mem (z.regs 2) = (u ki).val := hpos_eq ▸ hu ki
    have hv_val : x.mem (vBase + k) = (v ki).val := hv ki
    have hacc_lt : z.regs 4 < p := hz4 ▸ ZMod.val_lt _
    have hu_lt : (u ki).val < p := ZMod.val_lt _
    have hv_lt : (v ki).val < p := ZMod.val_lt _
    have hfit_prod : Fits w ((u ki).val * (v ki).val) := hmod.of_le (by nlinarith)
    have hfit_sum : Fits w (z.regs 4 + (u ki).val * (v ki).val) := hmod.of_le (by nlinarith)
    have hfit_mod : Fits w ((z.regs 4 + (u ki).val * (v ki).val) % p) :=
      hfit_p.of_le (Nat.le_of_lt (Nat.mod_lt _ hp_pos))
    have hfit_u1 : Fits w (z.regs 2 + 1) := hu_fit.of_le (by omega)
    have hfit_v1 : Fits w (vBase + k + 1) := hv_fit.of_le (by omega)
    wram_exec [dotProdBody, hz1, hz3, hz6, hzm, hu_val, hv_val]
    dsimp only [P]
    wram_simp [hz1, hz5, hz6, hzm]
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [hz4, zmod_val_add_mul, show z.regs 2 + 1 - uBase = k + 1 by omega]
    congr 1
    have hpt : ∀ i : Fin n, (if i.val < k + 1 then u i * v i else 0) =
        (if i.val < k then u i * v i else 0) + (if i = ki then u i * v i else 0) := fun i => by
      by_cases h1 : i.val < k
      · simp [h1, show i ≠ ki from fun h => by subst h; dsimp only [ki] at h1; omega,
          show i.val < k + 1 by omega]
      · by_cases h2 : i = ki
        · subst h2
          simp [ki]
        · have hnot : ¬ i.val < k + 1 := fun hlt' => h2 (Fin.ext (by dsimp only [ki]; omega))
          simp [h1, h2, hnot]
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · wram_simp [hu_reg]; omega
  · dsimp only [P]
    wram_simp [hp, hu_reg, hv_reg]
    exact ⟨le_rfl, by omega, by simp⟩
  · rintro z ⟨⟨-, -, -, -, -, -, hz4, hzm⟩, -⟩
    refine ⟨by wram_simp [hu_reg]; omega, ?_, hzm⟩
    rw [hz4, Nat.add_sub_cancel_left]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]

/-! ### 4. Vector Copy, Zero, AXPY, Scale, Equality, and First-Nonzero Scan -/

private def vecCopyCode : Code .standard 6 :=
  let rLen : Fin 6 := 0; let rSrc : Fin 6 := 1; let rDst : Fin 6 := 2; let rEnd : Fin 6 := 3
  let rOne : Fin 6 := 4; let rTmp : Fin 6 := 5
  ram[
    rOne ← #1; rEnd ← rSrc + rLen;
    while rSrc < rEnd do [
      rTmp ← *rSrc; *rDst ← rTmp; rSrc ← rSrc + rOne; rDst ← rDst + rOne
    ]
  ]

private theorem vecCopyCode_exec {w len srcBase dstBase : ℕ}
    (hfit1 : Fits w 1) (hsrc_fit : Fits w (srcBase + len)) (hdst_fit : Fits w (dstBase + len))
    (hdisj : dstBase + len ≤ srcBase ∨ srcBase + len ≤ dstBase)
    (x : Data 6) (hlen : x.regs 0 = len) (hsrc : x.regs 1 = srcBase) (hdst : x.regs 2 = dstBase) :
    ∃ y, ExecWithin w vecCopyCode x y (6 * len + 4) ∧
      (∀ i < len, y.mem (dstBase + i) = x.mem (srcBase + i)) ∧
      Modifies (Block.mk dstBase len).footprint x.mem y.mem := by
  wram_exec [vecCopyCode, hlen, hsrc]
  let P (pos : ℕ) (z : Data 6) : Prop :=
    srcBase ≤ pos ∧ pos ≤ srcBase + len ∧
    z.regs 2 = dstBase + (pos - srcBase) ∧ z.regs 3 = srcBase + len ∧ z.regs 4 = 1 ∧
    (∀ i < pos - srcBase, z.mem (dstBase + i) = x.mem (srcBase + i)) ∧
    Modifies (Block.mk dstBase len).footprint x.mem z.mem
  refine WP.of_spec (ExecWithin.loop_count (N := srcBase + len) (T := 4) P
    (fun _ hz => hz.2.2.2.1) ?_ ?_ ?_) ?_
  · rintro z ⟨hlo, hhi, hz2, hz3, hz4, hcopied, hzmod⟩ hlt
    let k := z.regs 1 - srcBase
    have hk_lt : k < len := by omega
    have hsrc_not : z.regs 1 ∉ (Block.mk dstBase len).footprint := block_not_mem (by omega)
    have hsrc_val : z.mem (z.regs 1) = x.mem (srcBase + k) := by
      rw [hzmod _ hsrc_not, show srcBase + k = z.regs 1 by omega]
    have hfit_s1 : Fits w (z.regs 1 + 1) := hsrc_fit.of_le (by omega)
    have hfit_d1 : Fits w (dstBase + k + 1) := hdst_fit.of_le (by omega)
    wram_exec [hz2, hz4, hsrc_val]
    dsimp only [P]
    wram_simp [hz3, hz4]
    refine ⟨by omega, by omega, by omega, fun i hi => ?_,
      modifies_trans_self hzmod (Modifies.write_of_owns ⟨by omega, by omega⟩ _)⟩
    dsimp only [Data.write, Data.set]
    by_cases hik : i = k
    · subst hik
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne (by omega)]
      exact hcopied i (by omega)
  · wram_simp [hsrc]; omega
  · dsimp only [P]
    wram_simp [hsrc, hdst]
    exact ⟨le_rfl, by omega, fun _ h => False.elim h, Modifies.refl _ _⟩
  · rintro z ⟨⟨-, -, -, -, -, hcopied, hzmod⟩, -⟩
    refine ⟨by wram_simp [hsrc]; omega, fun i hi => hcopied i (by omega), hzmod⟩

private def vecZeroCode : Code .standard 5 :=
  let rLen : Fin 5 := 0; let rDst : Fin 5 := 1; let rEnd : Fin 5 := 2; let rZero : Fin 5 := 3
  let rOne : Fin 5 := 4
  ram[
    rZero ← #0; rOne ← #1; rEnd ← rDst + rLen;
    while rDst < rEnd do [
      *rDst ← rZero; rDst ← rDst + rOne
    ]
  ]

private theorem vecZeroCode_exec {w len dstBase : ℕ}
    (hfit1 : Fits w 1) (hdst_fit : Fits w (dstBase + len))
    (x : Data 5) (hlen : x.regs 0 = len) (hdst : x.regs 1 = dstBase) :
    ∃ y, ExecWithin w vecZeroCode x y (4 * len + 5) ∧
      (∀ i < len, y.mem (dstBase + i) = 0) ∧
      Modifies (Block.mk dstBase len).footprint x.mem y.mem := by
  wram_exec [vecZeroCode, hlen, hdst]
  let P (pos : ℕ) (z : Data 5) : Prop :=
    dstBase ≤ pos ∧ pos ≤ dstBase + len ∧ z.regs 2 = dstBase + len ∧ z.regs 3 = 0 ∧ z.regs 4 = 1 ∧
    (∀ i < pos - dstBase, z.mem (dstBase + i) = 0) ∧
    Modifies (Block.mk dstBase len).footprint x.mem z.mem
  refine WP.of_spec (ExecWithin.loop_count (N := dstBase + len) (T := 2) P
    (fun _ hz => hz.2.2.1) ?_ ?_ ?_) ?_
  · rintro z ⟨hlo, hhi, hz2, hz3, hz4, hzero, hzmod⟩ hlt
    have hfit_d1 : Fits w (z.regs 1 + 1) := hdst_fit.of_le (by omega)
    wram_exec [hz3, hz4]; dsimp only [P]; wram_simp [hz2, hz3, hz4]
    refine ⟨by omega, by omega, fun i hi => ?_,
      modifies_trans_self hzmod (Modifies.write_of_owns ⟨by omega, by omega⟩ _)⟩
    dsimp only [Data.write, Data.set]
    by_cases hik : dstBase + i = z.regs 1
    · rw [hik]; exact Function.update_self _ _ _
    · rw [Function.update_of_ne hik]; exact hzero i (by omega)
  · wram_simp [hdst]; omega
  · dsimp only [P]; wram_simp [hdst]
    exact ⟨le_rfl, by omega, fun _ h => False.elim h, Modifies.refl _ _⟩
  · rintro z ⟨⟨-, -, -, -, -, hzero, hzmod⟩, -⟩
    refine ⟨by wram_simp [hdst]; omega, fun i hi => hzero i (by omega), hzmod⟩

private def vecAxpyCode : Code .standard 10 :=
  let rLen : Fin 10 := 0; let rP : Fin 10 := 1; let rScalar : Fin 10 := 2; let rSrc : Fin 10 := 3
  let rB : Fin 10 := 4; let rDst : Fin 10 := 5; let rEnd : Fin 10 := 6; let rOne : Fin 10 := 7
  let rT1 : Fin 10 := 8; let rT2 : Fin 10 := 9
  ram[
    rOne ← #1; rEnd ← rSrc + rLen;
    while rSrc < rEnd do [
      rT1 ← *rB; rT1 ← rT1 * rScalar; rT2 ← *rSrc; rT2 ← rT2 + rT1; rT2 ← rT2 % rP; *rDst ← rT2;
      rSrc ← rSrc + rOne; rB ← rB + rOne; rDst ← rDst + rOne
    ]
  ]

private theorem vecAxpyCode_exec {w len p srcBase bBase dstBase : ℕ} [Fact p.Prime]
    {c : ZMod p} {srcVals bVals : ℕ → ZMod p} (hmod : Fits w (p * p + p + 4))
    (hsrc_fit : Fits w (srcBase + len)) (hb_fit : Fits w (bBase + len))
    (hdst_fit : Fits w (dstBase + len))
    (hdisj_src : dstBase = srcBase ∨ dstBase + len ≤ srcBase ∨ srcBase + len ≤ dstBase)
    (hdisj_b : dstBase + len ≤ bBase ∨ bBase + len ≤ dstBase)
    (x : Data 10) (hlen : x.regs 0 = len) (hp : x.regs 1 = p) (hc : x.regs 2 = c.val)
    (hsrc : x.regs 3 = srcBase) (hb : x.regs 4 = bBase) (hdst : x.regs 5 = dstBase)
    (hsrc_mem : ∀ i < len, x.mem (srcBase + i) = (srcVals i).val)
    (hb_mem : ∀ i < len, x.mem (bBase + i) = (bVals i).val) :
    ∃ y, ExecWithin w vecAxpyCode x y (11 * len + 4) ∧
      (∀ i < len, y.mem (dstBase + i) = (srcVals i + c * bVals i).val) ∧
      Modifies (Block.mk dstBase len).footprint x.mem y.mem := by
  obtain ⟨hp_pos, hfit_p, hfit_1⟩ := fits_mod_p_basics hmod
  wram_exec [vecAxpyCode, hlen, hsrc]
  let P (pos : ℕ) (z : Data 10) : Prop :=
    srcBase ≤ pos ∧ pos ≤ srcBase + len ∧ z.regs 1 = p ∧ z.regs 2 = c.val ∧
    z.regs 4 = bBase + (pos - srcBase) ∧ z.regs 5 = dstBase + (pos - srcBase) ∧
    z.regs 6 = srcBase + len ∧ z.regs 7 = 1 ∧
    (∀ i < pos - srcBase, z.mem (dstBase + i) = (srcVals i + c * bVals i).val) ∧
    Modifies (Block.mk dstBase (pos - srcBase)).footprint x.mem z.mem
  refine WP.of_spec (ExecWithin.loop_count (N := srcBase + len) (T := 9) P
    (fun _ hz => hz.2.2.2.2.2.2.1) ?_ ?_ ?_) ?_
  · rintro z ⟨hlo, hhi, hz1, hz2, hz4, hz5, hz6, hz7, hdone, hzmod⟩ hlt
    set k := z.regs 3 - srcBase
    have hk_lt : k < len := by omega
    have hb_not : bBase + k ∉ (Block.mk dstBase k).footprint := block_not_mem (by omega)
    have hsrc_not : z.regs 3 ∉ (Block.mk dstBase k).footprint := by
      rw [Block.mem_footprint]
      dsimp only [Block.Owns]
      rcases hdisj_src with rfl | h1 | h2 <;> omega
    have hb_val : z.mem (bBase + k) = (bVals k).val := by rw [hzmod _ hb_not, hb_mem k hk_lt]
    have hsrc_val : z.mem (z.regs 3) = (srcVals k).val := by
      rw [hzmod _ hsrc_not, show z.regs 3 = srcBase + k by omega, hsrc_mem k hk_lt]
    have hsrc_lt : (srcVals k).val < p := ZMod.val_lt _
    have hb_lt : (bVals k).val < p := ZMod.val_lt _
    have hc_lt : c.val < p := ZMod.val_lt _
    have hfit_prod : Fits w ((bVals k).val * c.val) := hmod.of_le (by nlinarith)
    have hfit_sum : Fits w ((srcVals k).val + (bVals k).val * c.val) := hmod.of_le (by nlinarith)
    have hfit_mod : Fits w (((srcVals k).val + (bVals k).val * c.val) % p) :=
      hfit_p.of_le (Nat.le_of_lt (Nat.mod_lt _ hp_pos))
    have hfit_s1 : Fits w (z.regs 3 + 1) := hsrc_fit.of_le (by omega)
    have hfit_b1 : Fits w (bBase + k + 1) := hb_fit.of_le (by omega)
    have hfit_d1 : Fits w (dstBase + k + 1) := hdst_fit.of_le (by omega)
    wram_exec [hz1, hz2, hz4, hz5, hz7, hb_val, hsrc_val]
    dsimp only [P]
    wram_simp [hz1, hz2, hz6, hz7]
    refine ⟨by omega, by omega, by omega, by omega, fun i hi => ?_,
      modifies_trans_self (modifies_bsub le_rfl (by omega) hzmod)
        (Modifies.write_of_owns ⟨by omega, by omega⟩ _)⟩
    dsimp only [Data.write, Data.set]
    by_cases hik : i = k
    · subst hik
      rw [Function.update_self, Nat.mul_comm (bVals k).val c.val]
      exact zmod_val_add_mul (srcVals k) c (bVals k)
    · rw [Function.update_of_ne (by omega)]
      exact hdone i (by omega)
  · wram_simp [hsrc]; omega
  · dsimp only [P]
    wram_simp [hp, hc, hsrc, hb, hdst]
    exact ⟨le_rfl, by omega, fun _ h => False.elim h, Modifies.refl _ _⟩
  · rintro z ⟨⟨-, -, -, -, -, -, -, -, hdone, hzmod⟩, -⟩
    have hsub : srcBase + len - srcBase = len := Nat.add_sub_cancel_left _ _
    rw [hsub] at hdone hzmod
    exact ⟨by wram_simp [hsrc]; omega, hdone, hzmod⟩

private def vecScaleCode : Code .standard 8 :=
  let rLen : Fin 8 := 0; let rP : Fin 8 := 1; let rScalar : Fin 8 := 2; let rDst : Fin 8 := 3
  let rEnd : Fin 8 := 4; let rOne : Fin 8 := 5; let rT1 : Fin 8 := 6
  ram[
    rOne ← #1; rEnd ← rDst + rLen;
    while rDst < rEnd do [
      rT1 ← *rDst; rT1 ← rT1 * rScalar; rT1 ← rT1 % rP; *rDst ← rT1; rDst ← rDst + rOne
    ]
  ]

private theorem vecScaleCode_exec {w len p dstBase : ℕ} [Fact p.Prime]
    {c : ZMod p} {v : Fin len → ZMod p}
    (hmod : Fits w (p * p + p + 4)) (hdst_fit : Fits w (dstBase + len))
    (x : Data 8) (hlen : x.regs 0 = len) (hp : x.regs 1 = p) (hc : x.regs 2 = c.val)
    (hdst : x.regs 3 = dstBase) (hv : HoldsVec dstBase len p x.mem v) :
    ∃ y, ExecWithin w vecScaleCode x y (7 * len + 4) ∧
      HoldsVec dstBase len p y.mem (c • v) ∧
      Modifies (Block.mk dstBase len).footprint x.mem y.mem := by
  obtain ⟨hp_pos, hfit_p, hfit_1⟩ := fits_mod_p_basics hmod
  wram_exec [vecScaleCode, hlen, hdst]
  let P (pos : ℕ) (z : Data 8) : Prop :=
    dstBase ≤ pos ∧ pos ≤ dstBase + len ∧
    z.regs 1 = p ∧ z.regs 2 = c.val ∧ z.regs 4 = dstBase + len ∧ z.regs 5 = 1 ∧
    (∀ i : Fin len, i.val < pos - dstBase → z.mem (dstBase + i.val) = ((c • v) i).val) ∧
    Modifies (Block.mk dstBase (pos - dstBase)).footprint x.mem z.mem
  refine WP.of_spec (ExecWithin.loop_count (N := dstBase + len) (T := 5) P
    (fun _ hz => hz.2.2.2.2.1) ?_ ?_ ?_) ?_
  · rintro z ⟨hlo, hhi, hz1, hz2, hz4, hz5, hdone, hzmod⟩ hlt
    set k := z.regs 3 - dstBase
    have hk_lt : k < len := by omega
    let ki : Fin len := ⟨k, hk_lt⟩
    have hnot : z.regs 3 ∉ (Block.mk dstBase k).footprint := block_not_mem (by omega)
    have hval : z.mem (z.regs 3) = (v ki).val := by
      rw [hzmod _ hnot, show z.regs 3 = dstBase + k by omega]
      exact hv ki
    have hv_lt : (v ki).val < p := ZMod.val_lt _
    have hc_lt : c.val < p := ZMod.val_lt _
    have hfit_prod : Fits w ((v ki).val * c.val) := hmod.of_le (by nlinarith)
    have hfit_mod : Fits w (((v ki).val * c.val) % p) :=
      hfit_p.of_le (Nat.le_of_lt (Nat.mod_lt _ hp_pos))
    have hfit_d1 : Fits w (z.regs 3 + 1) := hdst_fit.of_le (by omega)
    wram_exec [hz1, hz2, hz5, hval]
    dsimp only [P]
    wram_simp [hz1, hz2, hz4, hz5]
    refine ⟨by omega, by omega, fun i hi => ?_,
      modifies_trans_self (modifies_bsub le_rfl (by omega) hzmod)
        (Modifies.write_of_owns ⟨by omega, by omega⟩ _)⟩
    dsimp only [Data.write, Data.set]
    by_cases hik : i = ki
    · subst hik
      rw [show dstBase + ki.val = z.regs 3 by dsimp only [ki]; omega, Function.update_self,
        Nat.mul_comm (v ki).val c.val]
      exact zmod_val_mul c (v ki)
    · have hne_val : i.val ≠ k := fun h => hik (Fin.ext h)
      rw [Function.update_of_ne (by omega)]
      exact hdone i (by omega)
  · wram_simp [hdst]; omega
  · dsimp only [P]
    wram_simp [hp, hc, hdst]
    exact ⟨le_rfl, by omega, fun _ h => False.elim h, Modifies.refl _ _⟩
  · rintro z ⟨⟨-, -, -, -, -, -, hdone, hzmod⟩, -⟩
    have hsub : dstBase + len - dstBase = len := Nat.add_sub_cancel_left _ _
    rw [hsub] at hdone hzmod
    exact ⟨by wram_simp [hdst]; omega, fun i => hdone i i.isLt, hzmod⟩

private def vecEqCode : Code .standard 9 :=
  let rN : Fin 9 := 0; let rA : Fin 9 := 1; let rB : Fin 9 := 2; let rRes : Fin 9 := 3
  let rEnd : Fin 9 := 4; let rOne : Fin 9 := 5; let rT1 : Fin 9 := 6; let rT2 : Fin 9 := 7
  let rZero : Fin 9 := 8
  ram[
    rRes ← #1; rOne ← #1; rEnd ← rA + rN;
    while rA < rEnd do [
      rT1 ← *rA; rT2 ← *rB;
      if rT1 = rT2 then [ rZero ← #0 ] else [ rRes ← #0 ];
      rA ← rA + rOne; rB ← rB + rOne
    ]
  ]

private theorem vecEqCode_exec {w n aBase bBase : ℕ}
    (hfit1 : Fits w 1) (ha_fit : Fits w (aBase + n)) (hb_fit : Fits w (bBase + n))
    (x : Data 9) (hn : x.regs 0 = n) (ha : x.regs 1 = aBase) (hb : x.regs 2 = bBase) :
    ∃ y, ExecWithin w vecEqCode x y (9 * n + 5) ∧
      (y.regs 3 = 1 ↔ ∀ i < n, x.mem (aBase + i) = x.mem (bBase + i)) ∧
      y.regs 3 ≤ 1 ∧ y.mem = x.mem := by
  wram_exec [vecEqCode, hn, ha]
  let P (pos : ℕ) (z : Data 9) : Prop :=
    aBase ≤ pos ∧ pos ≤ aBase + n ∧
    z.regs 2 = bBase + (pos - aBase) ∧ z.regs 4 = aBase + n ∧ z.regs 5 = 1 ∧
    (z.regs 3 = 1 ↔ ∀ i < pos - aBase, x.mem (aBase + i) = x.mem (bBase + i)) ∧
    z.regs 3 ≤ 1 ∧ z.mem = x.mem
  refine WP.of_spec (ExecWithin.loop_count (N := aBase + n) (T := 7) P
    (fun _ hz => hz.2.2.2.1) ?_ ?_ ?_) ?_
  · rintro z ⟨hlo, hhi, hz2, hz4, hz5, hres, hle1, hzm⟩ hlt
    let k := z.regs 1 - aBase
    have hfit_a1 : Fits w (z.regs 1 + 1) := ha_fit.of_le (by omega)
    have hfit_b1 : Fits w (bBase + k + 1) := hb_fit.of_le (by omega)
    wram_exec [hz2, hz5, hzm]
    · dsimp only [P]
      wram_simp [hz4, hz5, hzm]
      refine ⟨by omega, by omega, by omega, ?_, hle1⟩
      rw [hres]
      constructor
      · intro hall i hi
        by_cases hik : i = k
        · subst hik
          simpa only [show aBase + k = z.regs 1 by omega] using hc
        · exact hall i (by omega)
      · intro hall i hi
        exact hall i (by omega)
    · dsimp only [P]
      wram_simp [hz4, hz5, hzm]
      refine ⟨by omega, by omega, by omega, False.elim, fun hall => hc ?_⟩
      simpa only [show aBase + k = z.regs 1 by omega] using hall k (by omega)
  · wram_simp [ha]; omega
  · dsimp only [P]
    wram_simp [ha, hb]
    exact ⟨le_rfl, by omega, by simp⟩
  · rintro z ⟨⟨-, -, -, -, -, hres, hle1, hzm⟩, -⟩
    have hsub : aBase + n - aBase = n := Nat.add_sub_cancel_left _ _
    rw [hsub] at hres
    exact ⟨by wram_simp [ha]; omega, hres, hle1, hzm⟩

private def findNonzeroCode : Code .standard 8 :=
  let rN : Fin 8 := 0; let rBase : Fin 8 := 1; let rIdx : Fin 8 := 2; let rLim : Fin 8 := 3
  let rAddr : Fin 8 := 4; let rVal : Fin 8 := 5; let rZero : Fin 8 := 6; let rOne : Fin 8 := 7
  ram[
    rIdx ← #0; rLim ← rN; rZero ← #0; rOne ← #1;
    while rIdx < rLim do [
      rAddr ← rBase + rIdx; rVal ← *rAddr;
      if rVal = rZero then [ rIdx ← rIdx + rOne ] else [ rLim ← rIdx ]
    ]
  ]

private theorem findNonzeroCode_exec {w n aBase : ℕ}
    (hfit1 : Fits w 1) (ha_fit : Fits w (aBase + n))
    (x : Data 8) (hn : x.regs 0 = n) (hbase : x.regs 1 = aBase) :
    ∃ y, ExecWithin w findNonzeroCode x y (7 * n + 6) ∧
      y.regs 2 ≤ n ∧
      (∀ j < y.regs 2, x.mem (aBase + j) = 0) ∧
      (y.regs 2 < n → x.mem (aBase + y.regs 2) ≠ 0) ∧
      y.mem = x.mem := by
  wram_exec [findNonzeroCode, hn]
  let I (y : Data 8) : Prop :=
    y.regs 1 = aBase ∧ y.regs 6 = 0 ∧ y.regs 7 = 1 ∧ y.regs 2 ≤ y.regs 3 ∧ y.regs 3 ≤ n ∧
    (∀ j < y.regs 2, x.mem (aBase + j) = 0) ∧
    (y.regs 3 < n → y.regs 2 = y.regs 3 ∧ x.mem (aBase + y.regs 2) ≠ 0) ∧
    y.mem = x.mem
  refine WP.of_spec (ExecWithin.loop_invariant (T := 5) I (fun y => y.regs 3 - y.regs 2) ?_ ?_) ?_
  · rintro y ⟨hy1, hy6, hy7, hle, hlim, hzeros, hfound, hym⟩ hc
    have hlt : y.regs 2 < y.regs 3 := (by simpa only [Cond.holds_lt] using hc)
    have hfit_addr : Fits w (aBase + y.regs 2) := ha_fit.of_le (by omega)
    have hfit_i1 : Fits w (y.regs 2 + 1) := ha_fit.of_le (by omega)
    wram_exec [hy1, hy6, hy7, hym]
    · dsimp only [I]; wram_simp [hy1, hy6, hy7, hym]
      refine ⟨⟨by omega, hlim, fun j hj => ?_, fun hlim_lt => ?_⟩, by omega⟩
      · by_cases hj2 : j = y.regs 2
        · subst hj2; exact hc
        · exact hzeros j (by omega)
      · exact absurd (hfound hlim_lt).1 (by omega)
    · dsimp only [I]; wram_simp [hy1, hy6, hy7, hym]
      exact ⟨⟨le_rfl, by omega, hzeros, fun _ => hc⟩, by omega⟩
  · dsimp only [I]; wram_simp [hbase]
    exact ⟨Nat.zero_le _, le_rfl, fun _ h => False.elim h, fun hlt => False.elim hlt⟩
  · rintro y ⟨⟨-, -, -, hle, hlim, hzeros, hfound, hym⟩, hstop⟩
    have heq : y.regs 2 = y.regs 3 := (by simp only [Cond.holds_lt] at hstop; omega)
    refine ⟨by wram_simp; omega, by omega, hzeros, fun hlt => (hfound (by omega)).2, hym⟩

/-! ### 5. Monic Polynomial Multiplication `F ← F * revPoly r C` -/

private def polyMulInnerBody : Code .standard 15 :=
  let rP : Fin 15 := 0; let rOne : Fin 15 := 6; let rCVal : Fin 15 := 8; let rFPtr : Fin 15 := 9
  let rTPtr : Fin 15 := 10; let rT1 : Fin 15 := 12; let rT2 : Fin 15 := 13
  ram[
    rT1 ← *rFPtr; rT1 ← rT1 * rCVal; rT2 ← *rTPtr; rT2 ← rT2 + rT1; rT2 ← rT2 % rP; *rTPtr ← rT2;
    rFPtr ← rFPtr + rOne; rTPtr ← rTPtr + rOne
  ]

private def polyMulOuterBody : Code .standard 15 :=
  let rR : Fin 15 := 2; let rFBase : Fin 15 := 3; let rCBase : Fin 15 := 4
  let rTBase : Fin 15 := 5; let rOne : Fin 15 := 6; let rJ : Fin 15 := 7; let rCVal : Fin 15 := 8
  let rFPtr : Fin 15 := 9; let rTPtr : Fin 15 := 10; let rFEnd : Fin 15 := 11
  let rAddr : Fin 15 := 14
  ram[
    rAddr ← rR - rJ; rAddr ← rCBase + rAddr; rCVal ← *rAddr; rFPtr ← rFBase; rTPtr ← rTBase + rJ;
    while rFPtr < rFEnd do [ ⟪polyMulInnerBody⟫ ];
    rJ ← rJ + rOne
  ]

private def embedPM {k : ℕ} (hk : k ≤ 6) : Fin k → Fin 15 := fun i => ⟨9 + i.val, by omega⟩

private theorem cPM {k : ℕ} {hk : k ≤ 6} {x : Data 15} {j : Fin k} {v : ℕ} (i : Fin 15)
    (h : x.regs i = v) (hij : embedPM hk j = i := by decide) :
    (x.comap (embedPM hk)).regs j = v := by
  simpa only [Data.comap, Function.comp_apply, hij] using h

private theorem callPM {k w t : ℕ} (hk : k ≤ 6) {c : Code .standard k} {x : Data 15}
    {Q : Data k → Prop} (h : ∃ y, ExecWithin w c (x.comap (embedPM hk)) y t ∧ Q y) :
    ∃ y, ExecWithin w (c.rename (embedPM hk)) x y t ∧ Q (y.comap (embedPM hk)) ∧
      (∀ i : Fin 15, i.val < 9 → y.regs i = x.regs i) := by
  have hinj : (embedPM hk).Injective := fun i j hij =>
    Fin.ext (by have := congr_arg Fin.val hij; dsimp [embedPM] at this; omega)
  obtain ⟨y, he, hQ, hfr⟩ := ExecWithin.rename_post hinj h
  exact ⟨y, he, hQ, fun i hi => hfr i fun j hj => by
    have := congr_arg Fin.val hj; dsimp [embedPM] at this; omega⟩

private def polyMulCode : Code .standard 15 :=
  let rDF : Fin 15 := 1; let rR : Fin 15 := 2; let rFBase : Fin 15 := 3; let rTBase : Fin 15 := 5
  let rOne : Fin 15 := 6; let rJ : Fin 15 := 7; let rS0 : Fin 15 := 9; let rS1 : Fin 15 := 10
  let rS2 : Fin 15 := 11
  ram[
    rOne ← #1; rS0 ← rR; rS1 ← rTBase; ⟪vecZeroCode.rename (embedPM (by decide))⟫;
    rS0 ← rDF + rOne; rS1 ← rFBase; rS2 ← rTBase + rR; ⟪vecCopyCode.rename (embedPM (by decide))⟫;
    rJ ← #0; rS2 ← rFBase + rDF; rS2 ← rS2 + rOne;
    while rJ < rR do [ ⟪polyMulOuterBody⟫ ];
    rS0 ← rDF + rR; rS0 ← rS0 + rOne; rS1 ← rTBase; rS2 ← rFBase;
    ⟪vecCopyCode.rename (embedPM (by decide))⟫
  ]

private theorem polyMulOuterBody_exec {w p dF r j fBase cBase tBase : ℕ} [Fact p.Prime]
    {F C G : Polynomial (ZMod p)} (hj_lt : j < r) (hmod : Fits w (p * p + p + 4))
    (hf_fit : Fits w (fBase + dF + r + 1)) (hc_fit : Fits w (cBase + r + 1))
    (ht_fit : Fits w (tBase + dF + r + 1))
    (hdisj_ft : tBase + dF + r + 1 ≤ fBase ∨ fBase + dF + r + 1 ≤ tBase)
    (hdisj_ct : tBase + dF + r + 1 ≤ cBase ∨ cBase + r + 1 ≤ tBase)
    {z : Data 15} (hF : HoldsPoly fBase dF p z.mem F) (hC : HoldsPoly cBase r p z.mem C)
    (hG : ∀ k ≤ dF + r, z.mem (tBase + k) = (G.coeff k).val)
    (hz0 : z.regs 0 = p) (hz1 : z.regs 1 = dF) (hz2 : z.regs 2 = r)
    (hz3 : z.regs 3 = fBase) (hz4 : z.regs 4 = cBase) (hz5 : z.regs 5 = tBase)
    (hz6 : z.regs 6 = 1) (hz7 : z.regs 7 = j) (hz11 : z.regs 11 = fBase + dF + 1) :
    ∃ z', ExecWithin w polyMulOuterBody z z' (10 * (dF + 1) + 8) ∧
      z'.regs 0 = p ∧ z'.regs 1 = dF ∧ z'.regs 2 = r ∧ z'.regs 3 = fBase ∧
      z'.regs 4 = cBase ∧ z'.regs 5 = tBase ∧ z'.regs 6 = 1 ∧ z'.regs 7 = j + 1 ∧
      z'.regs 11 = fBase + dF + 1 ∧
      (∀ k ≤ dF + r, z'.mem (tBase + k) =
        ((G + Polynomial.C (C.coeff (r - j)) * X ^ j * F).coeff k).val) ∧
      Modifies (Block.mk tBase (dF + r + 1)).footprint z.mem z'.mem := by
  obtain ⟨hp_pos, hfit_p, _⟩ := fits_mod_p_basics hmod
  have hfit_rj : Fits w (r - j) := hc_fit.of_le (by omega)
  have hfit_crj : Fits w (cBase + (r - j)) := hc_fit.of_le (by omega)
  have hfit_tj : Fits w (tBase + j) := ht_fit.of_le (by omega)
  have hfit_j1 : Fits w (j + 1) := hc_fit.of_le (by omega)
  have hc_val : z.mem (cBase + (r - j)) = (C.coeff (r - j)).val := hC.2 (r - j) (by omega)
  wram_exec [polyMulOuterBody, hz2, hz3, hz4, hz5, hz7, hc_val]
  let Pin (pos : ℕ) (u : Data 15) : Prop :=
    fBase ≤ pos ∧ pos ≤ fBase + dF + 1 ∧
    u.regs 0 = p ∧ u.regs 1 = dF ∧ u.regs 2 = r ∧ u.regs 3 = fBase ∧ u.regs 4 = cBase ∧
    u.regs 5 = tBase ∧ u.regs 6 = 1 ∧ u.regs 7 = j ∧
    u.regs 8 = (C.coeff (r - j)).val ∧ u.regs 10 = tBase + j + (pos - fBase) ∧
    u.regs 11 = fBase + dF + 1 ∧
    (∀ k ≤ dF + r, u.mem (tBase + k) =
      (G.coeff k +
        if j ≤ k ∧ k - j < pos - fBase then C.coeff (r - j) * F.coeff (k - j) else 0).val) ∧
    Modifies (Block.mk tBase (dF + r + 1)).footprint z.mem u.mem
  refine WP.of_spec (ExecWithin.loop_count (N := fBase + dF + 1) (T := 8) Pin
    (fun _ hu => hu.2.2.2.2.2.2.2.2.2.2.2.2.1) ?_ ?_ ?_) ?_
  · rintro u ⟨hlo, hhi, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu10, hu11, hupoly, hum⟩ hult
    set i := u.regs 9 - fBase
    have hi_le : i ≤ dF := by omega
    have hf_not : u.regs 9 ∉ (Block.mk tBase (dF + r + 1)).footprint := block_not_mem (by omega)
    have hf_val : u.mem (u.regs 9) = (F.coeff i).val := by
      rw [hum _ hf_not, show u.regs 9 = fBase + i by omega, hF.2 i hi_le]
    have ht_val : u.mem (tBase + j + i) = (G.coeff (j + i)).val := by
      have h1 := hupoly (j + i) (by omega)
      have hnot : ¬ (j ≤ j + i ∧ j + i - j < i) := by omega
      rw [Nat.add_assoc]
      simpa only [hnot, ↓reduceIte, add_zero] using h1
    have hfi_lt : (F.coeff i).val < p := ZMod.val_lt _
    have hcj_lt : (C.coeff (r - j)).val < p := ZMod.val_lt _
    have hti_lt : (G.coeff (j + i)).val < p := ZMod.val_lt _
    have hfit_prod := fits_mul_of_lt hmod hfi_lt hcj_lt
    have hfit_sum := fits_add_mul_of_lt hmod hti_lt hfi_lt hcj_lt
    have hfit_mod : Fits w (((G.coeff (j + i)).val +
        (F.coeff i).val * (C.coeff (r - j)).val) % p) :=
      hfit_p.of_le (le_of_lt (Nat.mod_lt _ hp_pos))
    have hfit_f1 : Fits w (u.regs 9 + 1) := hf_fit.of_le (by omega)
    have hfit_t1 : Fits w (tBase + j + i + 1) := ht_fit.of_le (by omega)
    wram_exec [polyMulInnerBody, hu0, hu6, hu8, hu10, hf_val, ht_val]
    dsimp only [Pin]
    wram_simp [hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu11]
    refine ⟨by omega, by omega, by omega, fun k hk => ?_,
      modifies_trans_self hum (Modifies.write_of_owns ⟨by omega, by omega⟩ _)⟩
    dsimp only [Data.write, Data.set]
    by_cases hkji : k = j + i
    · subst hkji
      rw [show tBase + (j + i) = tBase + j + i by omega, Function.update_self,
        Nat.mul_comm (F.coeff i).val (C.coeff (r - j)).val, zmod_val_add_mul]
      simp only [Nat.le_add_right, Nat.add_sub_cancel_left, true_and,
        show i < u.regs 9 + 1 - fBase by omega, ↓reduceIte]
    · rw [Function.update_of_ne (by omega)]
      simpa only [show (j ≤ k ∧ k - j < u.regs 9 + 1 - fBase) ↔ (j ≤ k ∧ k - j < i) by omega]
        using hupoly k hk
  · wram_simp; omega
  · dsimp only [Pin]
    wram_simp [hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7, hz11]
    exact ⟨le_rfl, by omega, fun k hk => by simpa using hG k hk, Modifies.refl _ _⟩
  · rintro u ⟨⟨-, -, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, -, -, hu11, hupoly, hum⟩, -⟩
    wram_exec [hu6, hu7]
    refine ⟨by wram_simp; omega, ?_⟩
    wram_simp [hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu11]
    refine ⟨fun k hk => ?_, hum⟩
    have hu_k := hupoly k hk
    rw [show fBase + dF + 1 - fBase = dF + 1 by omega] at hu_k
    rw [hu_k]
    congr 1
    simp only [Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    congr 1
    by_cases hjk : j ≤ k
    · by_cases hkd : k - j < dF + 1
      · simp [hjk, hkd]
      · simp only [hjk, hkd, and_false, ↓reduceIte]
        have hF0 : F.coeff (k - j) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hF.1; omega)
        rw [hF0, mul_zero]
    · simp [hjk]

private theorem polyMulCode_exec {w p dF r fBase cBase tBase : ℕ} [Fact p.Prime]
    {F C : Polynomial (ZMod p)} (hmod : Fits w (p * p + p + 4))
    (hf_fit : Fits w (fBase + dF + r + 1)) (hc_fit : Fits w (cBase + r + 1))
    (ht_fit : Fits w (tBase + dF + r + 1))
    (hdisj_ft : tBase + dF + r + 1 ≤ fBase ∨ fBase + dF + r + 1 ≤ tBase)
    (hdisj_ct : tBase + dF + r + 1 ≤ cBase ∨ cBase + r + 1 ≤ tBase)
    (hdisj_fc : fBase + dF + r + 1 ≤ cBase ∨ cBase + r + 1 ≤ fBase)
    {x : Data 15} (hF : HoldsPoly fBase dF p x.mem F) (hC : HoldsPoly cBase r p x.mem C)
    (hC0 : C.coeff 0 = 1) (hp : x.regs 0 = p) (hdF : x.regs 1 = dF) (hr : x.regs 2 = r)
    (hf_reg : x.regs 3 = fBase) (hc_reg : x.regs 4 = cBase) (ht_reg : x.regs 5 = tBase) :
    ∃ y, ExecWithin w polyMulCode x y
        (10 * r * (dF + 1) + 12 * (dF + 1) + 20 * r + 28) ∧
      HoldsPoly fBase (dF + r) p y.mem (F * revPoly r C) ∧
      Modifies ((Block.mk fBase (dF + r + 1)).footprint ∪
        (Block.mk tBase (dF + r + 1)).footprint) x.mem y.mem := by
  have hfit_1 : Fits w 1 := hmod.of_le (by nlinarith)
  have hfit_dF1 : Fits w (dF + 1) := hf_fit.of_le (by omega)
  have hfit_tr : Fits w (tBase + r) := ht_fit.of_le (by omega)
  have hfit_fd : Fits w (fBase + dF) := hf_fit.of_le (by omega)
  have hfit_fd1 : Fits w (fBase + dF + 1) := hf_fit.of_le (by omega)
  have hfit_dr : Fits w (dF + r) := hf_fit.of_le (by omega)
  have hfit_dr1 : Fits w (dF + r + 1) := hf_fit.of_le (by omega)
  have hdeg_prod : (F * revPoly r C).natDegree ≤ dF + r :=
    Polynomial.natDegree_mul_le.trans <| by
      rw [(revPoly_monic (L := r) hC0).2]
      exact Nat.add_le_add_right hF.1 r
  let targetPoly (j : ℕ) : Polynomial (ZMod p) :=
    F * X ^ r + ∑ k ∈ Finset.range j, Polynomial.C (C.coeff (r - k)) * X ^ k * F
  have htarget_full : targetPoly r = F * revPoly r C := by
    dsimp only [targetPoly, revPoly]
    rw [Finset.sum_range_succ, mul_add, Finset.mul_sum, add_comm (F * _)]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by rw [← Polynomial.C_mul_X_pow_eq_monomial]; ring
    · rw [Nat.sub_self, hC0, ← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul]
  have htarget_succ : ∀ j, targetPoly (j + 1) =
      targetPoly j + Polynomial.C (C.coeff (r - j)) * X ^ j * F := fun j => by
    dsimp only [targetPoly]
    rw [Finset.sum_range_succ, add_assoc]
  wram_exec * [polyMulCode]
  wram_call (callPM (by decide : 5 ≤ 6) (vecZeroCode_exec hfit_1 hfit_tr _
    (cPM 9 (by wram_simp)) (cPM 10 (by wram_simp)))) with z1 ⟨⟨hzero, hz1m⟩, hfr1⟩
  wram_simp at hzero hz1m
  wram_exec *
  wram_call (callPM (by decide : 6 ≤ 6) (vecCopyCode_exec (len := dF + 1)
    (srcBase := fBase) (dstBase := tBase + r) hfit_1 (hf_fit.of_le (by omega))
    (ht_fit.of_le (by omega)) (by omega) _
    (cPM 9 (by wram_simp)) (cPM 10 (by wram_simp)) (cPM 11 (by wram_simp))))
    with z2 ⟨⟨hcop, hz2m⟩, hfr2⟩
  wram_simp at hcop hz2m
  have hz12m : Modifies (Block.mk tBase (dF + r + 1)).footprint x.mem z2.mem :=
    modifies_trans_self (modifies_subset (block_subset_of_le le_rfl (by omega)) hz1m)
      (modifies_subset (block_subset_of_le (by omega) (by omega)) hz2m)
  wram_exec *
  let P3 (j : ℕ) (z : Data 15) : Prop :=
    j ≤ r ∧ z.regs 0 = p ∧ z.regs 1 = dF ∧ z.regs 2 = r ∧ z.regs 3 = fBase ∧ z.regs 4 = cBase ∧
    z.regs 5 = tBase ∧ z.regs 6 = 1 ∧ z.regs 11 = fBase + dF + 1 ∧
    (∀ k ≤ dF + r, z.mem (tBase + k) = ((targetPoly j).coeff k).val) ∧
    Modifies (Block.mk tBase (dF + r + 1)).footprint x.mem z.mem
  refine WP.of_spec (ExecWithin.loop_count (N := r) (T := 10 * (dF + 1) + 8) P3
    (fun _ hz => hz.2.2.2.1) ?_ ?_ ?_) ?_
  · rintro z ⟨hj_le, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz11, hpoly, hzm⟩ hj_lt
    have hFz := holdsPoly_frame hF (hdisj_ft.elim (fun h => block_disj_left_poly (by omega))
      (fun h => block_disj_right_poly (by omega))) hzm
    have hCz := holdsPoly_frame hC (hdisj_ct.elim (fun h => block_disj_left_poly (by omega))
      (fun h => block_disj_right_poly (by omega))) hzm
    obtain ⟨z', he', hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr11, hpoly', hzm'⟩ :=
      polyMulOuterBody_exec hj_lt hmod hf_fit hc_fit ht_fit hdisj_ft hdisj_ct hFz hCz hpoly
        hz0 hz1 hz2 hz3 hz4 hz5 hz6 rfl hz11
    exact ⟨z', he', ⟨by omega, hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr11,
      fun k hk => by rw [hpoly' k hk, ← htarget_succ], modifies_trans_self hzm hzm'⟩, hr7⟩
  · wram_simp
    omega
  · dsimp only [P3]
    wram_simp *
    refine ⟨Nat.zero_le _, fun k hk => ?_, hz12m⟩
    dsimp only [targetPoly]
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, Polynomial.coeff_mul_X_pow']
    by_cases hkr : r ≤ k
    · simp only [hkr, ↓reduceIte]
      have hc := hcop (k - r) (by omega)
      rw [show tBase + r + (k - r) = tBase + k by omega] at hc
      rw [hc, hz1m _ (block_not_mem (by omega)), hF.2 (k - r) (by omega)]
    · simp only [hkr, ↓reduceIte, ZMod.val_zero]
      rw [hz2m _ (block_not_mem (by omega)), hzero k (by omega)]
  · rintro z3 ⟨⟨-, -, h1, h2, h3, -, h5, h6, -, hpoly3, hz3m⟩, -⟩
    wram_exec *
    wram_call (callPM (by decide : 6 ≤ 6) (vecCopyCode_exec (len := dF + r + 1)
      (srcBase := tBase) (dstBase := fBase) hfit_1 (ht_fit.of_le (by omega))
      (hf_fit.of_le (by omega)) (by omega) _
      (cPM 9 (by wram_simp)) (cPM 10 (by wram_simp)) (cPM 11 (by wram_simp))))
      with z4 ⟨⟨hdone, hz4m⟩, -⟩
    wram_simp at hdone hz4m
    refine ⟨?_, ⟨hdeg_prod, fun k hk => by
        rw [hdone k (by omega), hpoly3 k hk, htarget_full]⟩,
      modifies_trans_self (modifies_subset Finset.subset_union_right hz3m)
        (modifies_subset Finset.subset_union_left hz4m)⟩
    wram_simp
    have h1' : r * (10 * (dF + 1) + 8 + 2) = 10 * r * (dF + 1) + 10 * r := by ring
    omega

/-! ### 6. Degree-Adaptive Berlekamp–Massey on Word-RAM (`GhostLoop`) -/

private def bmInvEmbed : Fin 7 → Fin 21 := ![18, 1, 9, 15, 16, 17, 19]

private theorem bmInvEmbed_injective : bmInvEmbed.Injective := by decide

private def bmDiscLoop : Code .standard 21 :=
  let rP : Fin 21 := 1; let rOne : Fin 21 := 12; let rDelta : Fin 21 := 14
  let rPtr1 : Fin 21 := 15; let rPtr2 : Fin 21 := 16; let rTmp1 : Fin 21 := 18
  let rTmp2 : Fin 21 := 19; let rCEnd : Fin 21 := 20
  ram[
    while rPtr1 < rCEnd do [
      rPtr2 ← rPtr2 - rOne; rTmp1 ← *rPtr1; rTmp2 ← *rPtr2; rTmp1 ← rTmp1 * rTmp2;
      rDelta ← rDelta + rTmp1; rDelta ← rDelta % rP; rPtr1 ← rPtr1 + rOne
    ]
  ]

private def bmAxpyCode (rScr : Fin 21) : Code .standard 21 :=
  let rP : Fin 21 := 1; let rCBase : Fin 21 := 3; let rBBase : Fin 21 := 4
  let rDegB : Fin 21 := 7; let rShift : Fin 21 := 8; let rOne : Fin 21 := 12
  let rPtr1 : Fin 21 := 15; let rPtr2 : Fin 21 := 16; let rEnd : Fin 21 := 17
  let rTmp1 : Fin 21 := 18; let rTmp2 : Fin 21 := 19
  ram[
    rPtr1 ← rBBase; rEnd ← rBBase + rDegB; rEnd ← rEnd + rOne; rPtr2 ← rCBase + rShift;
    while rPtr1 < rEnd do [
      rTmp2 ← *rPtr1; rTmp2 ← rTmp2 * rTmp1; rScr ← *rPtr2; rScr ← rScr + rTmp2;
      rScr ← rScr % rP; *rPtr2 ← rScr; rPtr1 ← rPtr1 + rOne; rPtr2 ← rPtr2 + rOne
    ]
  ]

private def bmUpdateNonJump : Code .standard 21 :=
  let rShift : Fin 21 := 8; let rOne : Fin 21 := 12
  ram[ ⟪bmAxpyCode 14⟫; rShift ← rShift + rOne ]

private def bmUpdateJump : Code .standard 21 :=
  let rCBase : Fin 21 := 3; let rBBase : Fin 21 := 4; let rTBase : Fin 21 := 5
  let rL : Fin 21 := 6; let rDegB : Fin 21 := 7; let rShift : Fin 21 := 8; let rN : Fin 21 := 10
  let rOne : Fin 21 := 12; let rZero : Fin 21 := 13; let rDelta : Fin 21 := 14
  let rPtr1 : Fin 21 := 15; let rPtr2 : Fin 21 := 16; let rTmp1 : Fin 21 := 18
  let rTmp2 : Fin 21 := 19; let rCEnd : Fin 21 := 20
  ram[
    rPtr1 ← rCBase; rPtr2 ← rTBase;
    while rPtr1 < rCEnd do [
      rTmp2 ← *rPtr1; *rPtr2 ← rTmp2; rPtr1 ← rPtr1 + rOne; rPtr2 ← rPtr2 + rOne
    ];
    ⟪bmAxpyCode 13⟫; rZero ← #0;
    rTmp2 ← rBBase; rBBase ← rTBase; rTBase ← rTmp2;
    rDegB ← rL; rTmp2 ← rN + rOne; rL ← rTmp2 - rL; rCEnd ← rCBase + rL; rCEnd ← rCEnd + rOne;
    rShift ← #1; rTmp1 ← rDelta; ⟪modInvCode.rename bmInvEmbed⟫
  ]

private def bmOuterBody : Code .standard 21 :=
  let rP : Fin 21 := 1; let rSeqBase : Fin 21 := 2; let rCBase : Fin 21 := 3; let rL : Fin 21 := 6
  let rShift : Fin 21 := 8; let rInvB : Fin 21 := 9; let rN : Fin 21 := 10
  let rOne : Fin 21 := 12; let rZero : Fin 21 := 13; let rDelta : Fin 21 := 14
  let rPtr1 : Fin 21 := 15; let rPtr2 : Fin 21 := 16; let rEnd : Fin 21 := 17
  let rTmp1 : Fin 21 := 18
  ram[
    rPtr2 ← rSeqBase + rN; rDelta ← *rPtr2; rPtr1 ← rCBase + rOne;
    ⟪bmDiscLoop⟫;
    if rDelta = rZero then [
      rShift ← rShift + rOne
    ] else [
      rTmp1 ← rDelta * rInvB; rTmp1 ← rTmp1 % rP; rTmp1 ← rP - rTmp1; rEnd ← rL + rL;
      if rN < rEnd then [
        ⟪bmUpdateNonJump⟫
      ] else [
        ⟪bmUpdateJump⟫
      ]
    ];
    rN ← rN + rOne
  ]

private def berlekampMasseyCode : Code .standard 21 :=
  let rM : Fin 21 := 0; let rCBase : Fin 21 := 3; let rBBase : Fin 21 := 4; let rL : Fin 21 := 6
  let rDegB : Fin 21 := 7; let rShift : Fin 21 := 8; let rInvB : Fin 21 := 9
  let rN : Fin 21 := 10; let rTwoM : Fin 21 := 11; let rOne : Fin 21 := 12
  let rZero : Fin 21 := 13; let rPtr1 : Fin 21 := 15; let rEnd : Fin 21 := 17
  let rCEnd : Fin 21 := 20
  ram[
    rOne ← #1; rZero ← #0; rTwoM ← rM + rM; rPtr1 ← rCBase; rEnd ← rCBase + rM; rEnd ← rEnd + rOne;
    while rPtr1 < rEnd do [
      *rPtr1 ← rZero; rPtr1 ← rPtr1 + rOne
    ];
    *rCBase ← rOne; *rBBase ← rOne; rL ← #0; rDegB ← #0; rShift ← #1; rInvB ← #1; rN ← #0;
    rCEnd ← rCBase + rOne;
    while rN < rTwoM do [ ⟪bmOuterBody⟫ ]
  ]

private theorem sum_half_range (d : ℕ) :
    (∑ k ∈ Finset.range (2 * d), k / 2) = d * (d - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show 2 * (d + 1) = (2 * d + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    have h1 : 2 * d / 2 = d := (by omega); have h2 : (2 * d + 1) / 2 = d := (by omega)
    rw [h1, h2]
    cases d with
    | zero => simp
    | succ d' => simp only [Nat.add_sub_cancel]; ring

private noncomputable def bmStepCost {p : ℕ} [Fact p.Prime] (s : ℕ → ZMod p) (N : ℕ) : ℕ :=
  let st := bmRun s N
  if bmDisc s st.C st.L N = 0 then 9 * st.L + 10
  else if 2 * st.L ≤ N then
    9 * st.L + 6 * (st.L + 1) + 10 * (st.degB + 1) + (9 * Nat.log 2 p + 56)
  else 9 * st.L + 10 * (st.degB + 1) + 22

private theorem bmStepCost_sum_le {p M : ℕ} [Fact p.Prime] {s : ℕ → ZMod p}
    {h : Polynomial (ZMod p)} (hmon : h.Monic)
    (hmin : ∀ g : Polynomial (ZMod p), AnnihilatesSeq s g ↔ h ∣ g) (hdegM : h.natDegree ≤ M) :
    (∑ N ∈ Finset.range (2 * M), bmStepCost s N) + 4 * M + 24 ≤
      (31 * h.natDegree + 24) * M + h.natDegree * (9 * Nat.log 2 p + 71) + 24 := by
  set d := h.natDegree
  have hrec := bmRun_recovers_minpoly hmon hmin hdegM
  have hL_le := hrec.2.2.1
  have hΔ_zero := hrec.2.2.2
  have hL_mono : ∀ N, (bmRun s N).L ≤ (bmRun s (N + 1)).L := fun N => by
    change (bmRun s N).L ≤ (bmStep s N (bmRun s N)).L
    unfold bmStep
    by_cases h1 : bmDisc s (bmRun s N).C (bmRun s N).L N = 0
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      split_ifs <;> dsimp only <;> omega
  let baseCost (N : ℕ) := 9 * (bmRun s N).L + 10
  let nonJumpExtra (N : ℕ) := if N < 2 * d then 10 * ((bmRun s N).degB + 1) + 12 else 0
  let jumpExtra (N : ℕ) := 3 * ((bmRun s (N + 1)).L ^ 2 - (bmRun s N).L ^ 2) +
    ((bmRun s (N + 1)).L - (bmRun s N).L) * (9 * Nat.log 2 p + 37)
  have hpoint : ∀ N < 2 * M, bmStepCost s N ≤ baseCost N + nonJumpExtra N + jumpExtra N :=
      fun N _ => by
    dsimp only [bmStepCost, baseCost, nonJumpExtra, jumpExtra]
    by_cases hΔ : bmDisc s (bmRun s N).C (bmRun s N).L N = 0
    · simp only [hΔ, ↓reduceIte]
      omega
    · have hNlt : N < 2 * d := by
        by_contra hge
        exact hΔ (hΔ_zero N (by omega))
      simp only [hΔ, ↓reduceIte, hNlt]
      by_cases hjump : 2 * (bmRun s N).L ≤ N
      · simp only [hjump, ↓reduceIte]
        have hLnext : (bmRun s (N + 1)).L = N + 1 - (bmRun s N).L := by
          change (bmStep s N (bmRun s N)).L = _
          unfold bmStep
          simp only [hΔ, ↓reduceIte, hjump]
        set a := (bmRun s N).L
        set b := (bmRun s (N + 1)).L
        have hsq : 2 * (a + 1) ≤ (b ^ 2 - a ^ 2) + (b - a) := by
          have hpow : b ^ 2 = a ^ 2 + 2 * a * (b - a) + (b - a) ^ 2 := by
            conv_lhs => rw [show b = a + (b - a) by omega]
            ring
          have hsub : b ^ 2 - a ^ 2 = 2 * a * (b - a) + (b - a) ^ 2 := by omega
          have hd1 : 1 ≤ b - a := by omega
          nlinarith
        have hlog : 9 * Nat.log 2 p + 37 ≤ (b - a) * (9 * Nat.log 2 p + 37) :=
          Nat.le_mul_of_pos_left _ (by omega)
        nlinarith
      · simp only [hjump, ↓reduceIte]
        omega
  have hsum_le : (∑ N ∈ Finset.range (2 * M), bmStepCost s N) ≤
      (∑ N ∈ Finset.range (2 * M), baseCost N) + (∑ N ∈ Finset.range (2 * M), nonJumpExtra N) +
      (∑ N ∈ Finset.range (2 * M), jumpExtra N) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun N hN => hpoint N (Finset.mem_range.mp hN)
  have hbase_le : (∑ N ∈ Finset.range (2 * M), baseCost N) ≤ (18 * d + 20) * M :=
    (Finset.sum_le_sum fun N hN => show baseCost N ≤ 9 * d + 10 by
      have := hL_le N (le_of_lt (Finset.mem_range.mp hN))
      dsimp only [baseCost]
      omega).trans
      (by simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring_nf; exact le_rfl)
  have hnj_le : (∑ N ∈ Finset.range (2 * M), nonJumpExtra N) ≤ 10 * d * d + 34 * d := by
    rw [← Finset.sum_subset (Finset.range_mono (show 2 * d ≤ 2 * M by omega)) (fun N _ hnot => by
      simp [nonJumpExtra, show ¬ N < 2 * d by simp only [Finset.mem_range] at hnot; omega])]
    calc (∑ N ∈ Finset.range (2 * d), nonJumpExtra N)
        ≤ ∑ N ∈ Finset.range (2 * d), (10 * (N / 2) + 22) := Finset.sum_le_sum fun N hN => by
          have hNlt := Finset.mem_range.mp hN
          dsimp only [nonJumpExtra]
          simp only [hNlt, ↓reduceIte]
          rcases (bmInv_run s N).prev with ⟨-, -, h0, -, -⟩ | ⟨-, -, -, h2, -, -⟩ <;> omega
      _ = 10 * (d * (d - 1)) + 2 * d * 22 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_half_range]
          simp
      _ ≤ 10 * d * d + 34 * d := by
          cases d with
          | zero => simp
          | succ d' => simp only [Nat.add_sub_cancel]; nlinarith
  have htele : ∀ (f : ℕ → ℕ), (∀ N, f N ≤ f (N + 1)) → ∀ K,
      (∑ N ∈ Finset.range K, (f (N + 1) - f N)) = f K - f 0 := fun f hf K => by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      have h0K : f 0 ≤ f K := by
        clear ih
        induction K with
        | zero => exact le_rfl
        | succ k ihk => exact ihk.trans (hf k)
      have := hf K
      omega
  have hj_le : (∑ N ∈ Finset.range (2 * M), jumpExtra N) ≤
      3 * d * d + d * (9 * Nat.log 2 p + 37) := by
    dsimp only [jumpExtra]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      htele (fun N => (bmRun s N).L ^ 2) (fun N => Nat.pow_le_pow_left (hL_mono N) 2) (2 * M),
      htele (fun N => (bmRun s N).L) hL_mono (2 * M), hrec.1, show (bmRun s 0).L = 0 from rfl,
      show (0 : ℕ) ^ 2 = 0 from rfl, Nat.sub_zero, Nat.sub_zero, sq, Nat.mul_assoc]
  have hp_log : 1 ≤ Nat.log 2 p :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using (Fact.out : p.Prime).two_le)
  nlinarith

private theorem natDegree_add_C_X_pow_mul_le {p M degB shift : ℕ} [Fact p.Prime]
    {C B : Polynomial (ZMod p)} {c : ZMod p}
    (hC : C.natDegree ≤ M) (hB : B.natDegree ≤ degB) (hsh : shift + degB ≤ M) :
    (C + Polynomial.C c * X ^ shift * B).natDegree ≤ M := by
  have hq : (Polynomial.C c * X ^ shift * B).natDegree ≤ M :=
    Polynomial.natDegree_mul_le.trans <|
      (Nat.add_le_add_right Polynomial.natDegree_mul_le _).trans <| by
        simp only [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega
  exact (Polynomial.natDegree_add_le C _).trans (max_le hC hq)

private theorem bmDiscLoop_exec {w M p N seqBase cBase : ℕ} [Fact p.Prime]
    {s : ℕ → ZMod p} {C : Polynomial (ZMod p)} {L : ℕ}
    (hN_lt : N < 2 * M) (hL_le_M : L ≤ M) (hL_le_N : L ≤ N) (hC0 : C.coeff 0 = 1)
    (hmod : Fits w (p * p + p + 4)) (hseq_fit : Fits w (seqBase + 2 * M + 2))
    (hc_fit : Fits w (cBase + M + 2))
    {z : Data 21} (hC : HoldsPoly cBase M p z.mem C) (hseq : HoldsSeq seqBase (2 * M) p z.mem s)
    (h1 : z.regs 1 = p) (h12 : z.regs 12 = 1) (h14 : z.regs 14 = (s N).val)
    (h15 : z.regs 15 = cBase + 1) (h16 : z.regs 16 = seqBase + N)
    (h20 : z.regs 20 = cBase + L + 1) :
    ∃ u, ExecWithin w bmDiscLoop z u (9 * L + 2) ∧
      u.regs 14 = (bmDisc s C L N).val ∧ u.mem = z.mem ∧
      (∀ i : Fin 21, i.val < 14 ∨ i = 20 → u.regs i = z.regs i) := by
  obtain ⟨hp_pos, hfit_p, _⟩ := fits_mod_p_basics hmod
  unfold bmDiscLoop
  refine WP.exists_execWithin ?_
  let P (pos : ℕ) (u : Data 21) : Prop :=
    cBase + 1 ≤ pos ∧ pos ≤ cBase + L + 1 ∧
    u.regs 1 = p ∧ u.regs 12 = 1 ∧ u.regs 20 = cBase + L + 1 ∧
    u.regs 16 = seqBase + N - (pos - (cBase + 1)) ∧
    u.regs 14 = (∑ j ∈ Finset.range (pos - cBase), C.coeff j * s (N - j)).val ∧
    u.mem = z.mem ∧ (∀ i : Fin 21, i.val < 14 ∨ i = 20 → u.regs i = z.regs i)
  refine WP.of_spec (ExecWithin.loop_count (N := cBase + L + 1) (T := 7) P
    (fun _ hu => hu.2.2.2.2.1) ?_ ?_ ?_) ?_
  · rintro u ⟨hlo, hhi, hu1, hu12, hu20, hu16, hu14, hum, hpres⟩ hlt
    set j := u.regs 15 - cBase
    have hj_pos : 1 ≤ j := by omega
    have hj_le : j ≤ L := by omega
    have hptr2_sub : u.regs 16 - 1 = seqBase + (N - j) := by omega
    have hfit_ptr2 : Fits w (u.regs 16 - 1) := hseq_fit.of_le (by omega)
    have hfit_ptr1 : Fits w (u.regs 15 + 1) := hc_fit.of_le (by omega)
    have hc_val : z.mem (u.regs 15) = (C.coeff j).val := by
      rw [show u.regs 15 = cBase + j by omega]
      exact hC.2 j (by omega)
    have hs_val : z.mem (u.regs 16 - 1) = (s (N - j)).val := by
      rw [hptr2_sub]
      exact hseq (N - j) (by omega)
    have hacc_lt : u.regs 14 < p := hu14 ▸ ZMod.val_lt _
    have hcj_lt : (C.coeff j).val < p := ZMod.val_lt _
    have hsj_lt : (s (N - j)).val < p := ZMod.val_lt _
    have hfit_prod := fits_mul_of_lt hmod hcj_lt hsj_lt
    have hfit_sum := fits_add_mul_of_lt hmod hacc_lt hcj_lt hsj_lt
    have hfit_mod : Fits w ((u.regs 14 + (C.coeff j).val * (s (N - j)).val) % p) :=
      hfit_p.of_le (Nat.le_of_lt (Nat.mod_lt _ hp_pos))
    wram_exec [hu1, hu12, hum, hc_val, hs_val]
    dsimp only [P]
    wram_simp [hu1, hu12, hu20, hum]
    refine ⟨by omega, by omega, by omega, ?_, fun i hi => ?_⟩
    · rw [show u.regs 15 + 1 - cBase = j + 1 by omega, Finset.sum_range_succ, hu14]
      exact zmod_val_add_mul _ _ _
    · have hne : ∀ k : Fin 21, 14 ≤ k.val → k.val ≤ 19 → i ≠ k := fun k hk1 hk2 heq => by
        subst heq
        rcases hi with hi | rfl <;> omega
      rw [Data.set_regs_of_ne (hne 15 (by decide) (by decide)),
        Data.set_regs_of_ne (hne 14 (by decide) (by decide)),
        Data.set_regs_of_ne (hne 14 (by decide) (by decide)),
        Data.set_regs_of_ne (hne 18 (by decide) (by decide)),
        Data.set_regs_of_ne (hne 19 (by decide) (by decide)),
        Data.set_regs_of_ne (hne 18 (by decide) (by decide)),
        Data.set_regs_of_ne (hne 16 (by decide) (by decide))]
      exact hpres i hi
  · omega
  · dsimp only [P]
    rw [h15]
    refine ⟨le_rfl, by omega, h1, h12, h20, by simp [h16], ?_, rfl, fun _ _ => rfl⟩
    rw [show cBase + 1 - cBase = 1 by omega]
    simp [hC0, h14]
  · rintro u ⟨⟨-, -, -, -, -, -, hu14, hum, hpres⟩, -⟩
    refine ⟨by rw [h15]; omega, ?_, hum, hpres⟩
    rw [hu14, show cBase + L + 1 - cBase = L + 1 by omega]
    rfl

private theorem bmAxpyCode_exec {w M p cBase bBase degB shift : ℕ} [Fact p.Prime]
    {rScr : Fin 21} (hScr : rScr = 13 ∨ rScr = 14)
    {C B : Polynomial (ZMod p)} {negCoef : ZMod p}
    (hB_deg : B.natDegree ≤ degB) (hsh_deg : shift + degB ≤ M) (hmod : Fits w (p * p + p + 4))
    (hc_fit : Fits w (cBase + M + 2)) (hb_fit : Fits w (bBase + M + 2))
    (hdisj_cb : cBase + M + 1 ≤ bBase ∨ bBase + M + 1 ≤ cBase)
    {z : Data 21} (hC : HoldsPoly cBase M p z.mem C) (hB : HoldsPoly bBase degB p z.mem B)
    (h1 : z.regs 1 = p) (h3 : z.regs 3 = cBase) (h4 : z.regs 4 = bBase)
    (h7 : z.regs 7 = degB) (h8 : z.regs 8 = shift) (h12 : z.regs 12 = 1)
    (h18 : z.regs 18 = negCoef.val) :
    ∃ u, ExecWithin w (bmAxpyCode rScr) z u (10 * (degB + 1) + 6) ∧
      HoldsPoly cBase M p u.mem (C + Polynomial.C negCoef * X ^ shift * B) ∧
      Modifies (Block.mk cBase (M + 1)).footprint z.mem u.mem ∧
      (∀ i : Fin 21, i ≠ rScr → i ≠ 15 → i ≠ 16 → i ≠ 17 → i ≠ 19 → u.regs i = z.regs i) := by
  obtain ⟨hp_pos, hfit_p, _⟩ := fits_mod_p_basics hmod
  have hfit_bdeg : Fits w (bBase + degB) := hb_fit.of_le (by omega)
  have hfit_bdeg1 : Fits w (bBase + degB + 1) := hb_fit.of_le (by omega)
  have hfit_csh : Fits w (cBase + shift) := hc_fit.of_le (by omega)
  have hC'_deg := natDegree_add_C_X_pow_mul_le (c := negCoef) hC.1 hB_deg hsh_deg
  have hScr_ne : ∀ k : Fin 21, k = 1 ∨ k = 12 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 →
      k ≠ rScr := fun k hk => by
    rcases hScr with rfl | rfl <;> rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  wram_exec [bmAxpyCode, h3, h4, h7, h8, h12]
  let P (pos : ℕ) (v : Data 21) : Prop :=
    bBase ≤ pos ∧ pos ≤ bBase + degB + 1 ∧
    v.regs 1 = p ∧ v.regs 12 = 1 ∧ v.regs 18 = negCoef.val ∧
    v.regs 16 = cBase + shift + (pos - bBase) ∧ v.regs 17 = bBase + degB + 1 ∧
    (∀ j ≤ M, v.mem (cBase + j) =
      (C.coeff j + if shift ≤ j ∧ j - shift < pos - bBase then
        negCoef * B.coeff (j - shift) else 0).val) ∧
    Modifies (Block.mk cBase (M + 1)).footprint z.mem v.mem ∧
    (∀ i : Fin 21, i ≠ rScr → i ≠ 15 → i ≠ 16 → i ≠ 17 → i ≠ 19 → v.regs i = z.regs i)
  refine WP.of_spec (ExecWithin.loop_count (N := bBase + degB + 1) (T := 8) P
    (fun _ hv => hv.2.2.2.2.2.2.1) ?_ ?_ ?_) ?_
  · rintro v ⟨hlo, hhi, hv1, hv12, hv18, hv16, hv17, hCv, hvm, hpres⟩ hlt
    set k := v.regs 15 - bBase
    have hk_le : k ≤ degB := by omega
    have hb_not := block_not_mem (a := v.regs 15) (b := cBase) (l := M + 1) (by omega)
    have hbv : v.mem (v.regs 15) = (B.coeff k).val := by
      rw [hvm _ hb_not, show v.regs 15 = bBase + k by omega]
      exact hB.2 k hk_le
    have hcv : v.mem (cBase + shift + k) = (C.coeff (shift + k)).val := by
      have h1 := hCv (shift + k) (by omega)
      have hnot : ¬ (shift ≤ shift + k ∧ shift + k - shift < k) := by omega
      rw [Nat.add_assoc]
      simpa only [hnot, ↓reduceIte, add_zero] using h1
    have hb_lt : (B.coeff k).val < p := ZMod.val_lt _
    have hc_lt : (C.coeff (shift + k)).val < p := ZMod.val_lt _
    have hnc_lt : negCoef.val < p := ZMod.val_lt _
    have hfit_p1 := fits_mul_of_lt hmod hb_lt hnc_lt
    have hfit_s1 := fits_add_mul_of_lt hmod hc_lt hb_lt hnc_lt
    have hfit_m1 : Fits w (((C.coeff (shift + k)).val + (B.coeff k).val * negCoef.val) % p) :=
      hfit_p.of_le (Nat.le_of_lt (Nat.mod_lt _ hp_pos))
    have hfit_b1 : Fits w (v.regs 15 + 1) := hb_fit.of_le (by omega)
    have hfit_c1 : Fits w (cBase + shift + k + 1) := hc_fit.of_le (by omega)
    wram_exec [hv1, hv12, hv16, hv18, hbv, hcv, hScr_ne 1 (by simp), hScr_ne 12 (by simp),
      hScr_ne 15 (by simp), hScr_ne 16 (by simp), hScr_ne 17 (by simp), hScr_ne 18 (by simp),
      hScr_ne 19 (by simp)]
    dsimp only [P]
    wram_simp [hv1, hv12, hv17, hv18, hScr_ne 1 (by simp), hScr_ne 12 (by simp),
      hScr_ne 15 (by simp), hScr_ne 16 (by simp), hScr_ne 17 (by simp), hScr_ne 18 (by simp),
      hScr_ne 19 (by simp)]
    have hw_c : Modifies (Block.mk cBase (M + 1)).footprint v.mem
        (Function.update v.mem (cBase + shift + k)
          (((C.coeff (shift + k)).val + (B.coeff k).val * negCoef.val) % p)) :=
      Modifies.write_of_owns ⟨by omega, by omega⟩ _
    refine ⟨by omega, by omega, by omega, fun j hj => ?_, modifies_trans_self hvm hw_c,
      fun i hiS hi15 hi16 hi17 hi19 => ?_⟩
    · dsimp only [Data.write, Data.set]
      by_cases hjeq : j = shift + k
      · subst hjeq
        rw [show cBase + (shift + k) = cBase + shift + k by omega, Function.update_self,
          Nat.mul_comm (B.coeff k).val negCoef.val, zmod_val_add_mul]
        simp only [Nat.le_add_right, Nat.add_sub_cancel_left, true_and,
          show k < v.regs 15 + 1 - bBase by omega, ↓reduceIte]
      · rw [Function.update_of_ne (by omega)]
        simpa only [show (shift ≤ j ∧ j - shift < v.regs 15 + 1 - bBase) ↔
          (shift ≤ j ∧ j - shift < k) by omega] using hCv j hj
    · rw [Data.set_regs_of_ne hi16, Data.set_regs_of_ne hi15, Data.write_regs_apply,
        Data.set_regs_of_ne hiS, Data.set_regs_of_ne hiS, Data.set_regs_of_ne hiS,
        Data.set_regs_of_ne hi19, Data.set_regs_of_ne hi19]
      exact hpres i hiS hi15 hi16 hi17 hi19
  · wram_simp; omega
  · dsimp only [P]
    wram_simp [h1, h12, h18]
    refine ⟨le_rfl, by omega, fun j hj => by simpa using hC.2 j hj, Modifies.refl _ _,
      fun i _ hi15 hi16 hi17 _ => ?_⟩
    rw [Data.set_regs_of_ne hi16, Data.set_regs_of_ne hi17, Data.set_regs_of_ne hi17,
      Data.set_regs_of_ne hi15]
  · rintro v1 ⟨⟨-, -, -, -, -, -, -, hCv, hv1m, hpres⟩, -⟩
    refine ⟨by wram_simp; omega, ⟨hC'_deg, fun j hj => ?_⟩, hv1m, hpres⟩
    have hCj := hCv j hj
    rw [show bBase + degB + 1 - bBase = degB + 1 by omega] at hCj
    rw [hCj]
    congr 1
    simp only [Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    congr 1
    by_cases h1' : shift ≤ j
    · by_cases h2' : j - shift < degB + 1
      · simp [h1', h2']
      · simp only [h1', h2', and_false, ↓reduceIte]
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    · simp [h1']

private theorem bmUpdateNonJump_exec {w M p cBase bBase degB shift : ℕ} [Fact p.Prime]
    {C B : Polynomial (ZMod p)} {negCoef : ZMod p}
    (hB_deg : B.natDegree ≤ degB) (hsh_deg : shift + degB ≤ M) (hmod : Fits w (p * p + p + 4))
    (hc_fit : Fits w (cBase + M + 2)) (hb_fit : Fits w (bBase + M + 2))
    (hdisj_cb : cBase + M + 1 ≤ bBase ∨ bBase + M + 1 ≤ cBase)
    {z : Data 21} (hC : HoldsPoly cBase M p z.mem C) (hB : HoldsPoly bBase degB p z.mem B)
    (h1 : z.regs 1 = p) (h3 : z.regs 3 = cBase) (h4 : z.regs 4 = bBase)
    (h7 : z.regs 7 = degB) (h8 : z.regs 8 = shift) (h12 : z.regs 12 = 1)
    (h18 : z.regs 18 = negCoef.val) (hfit_sh1 : Fits w (shift + 1)) :
    ∃ u, ExecWithin w bmUpdateNonJump z u (10 * (degB + 1) + 7) ∧
      u.regs 8 = shift + 1 ∧
      HoldsPoly cBase M p u.mem (C + Polynomial.C negCoef * X ^ shift * B) ∧
      Modifies (Block.mk cBase (M + 1)).footprint z.mem u.mem ∧
      (∀ i : Fin 21, (i.val < 14 ∧ i ≠ 8) ∨ i = 20 → u.regs i = z.regs i) := by
  wram_exec [bmUpdateNonJump]
  refine WP.of_spec (bmAxpyCode_exec (Or.inr rfl) hB_deg hsh_deg hmod hc_fit hb_fit hdisj_cb
    hC hB h1 h3 h4 h7 h8 h12 h18) ?_
  rintro v1 ⟨hC', hv1m, hpres⟩
  have hv8 := (hpres 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h8
  have hv12 := (hpres 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h12
  wram_exec [hv8, hv12]; wram_simp
  refine ⟨hC', hv1m, fun i hi => ?_⟩
  have h8ne : i ≠ 8 := hi.elim (fun ⟨_, h8⟩ => h8) (fun h => by subst h; decide)
  have hne : ∀ k : Fin 21, 14 ≤ k.val → k.val ≤ 19 → i ≠ k := fun k hk1 hk2 heq => by
    subst heq; rcases hi with ⟨hi, _⟩ | rfl <;> omega
  rw [Data.set_regs_of_ne h8ne]
  exact hpres i (hne 14 (by decide) (by decide)) (hne 15 (by decide) (by decide))
    (hne 16 (by decide) (by decide)) (hne 17 (by decide) (by decide))
    (hne 19 (by decide) (by decide))

private theorem bmUpdateJump_exec {w M p N L degB shift cBase bBase tBase : ℕ} [Fact p.Prime]
    {C B : Polynomial (ZMod p)} {Δ negCoef : ZMod p}
    (hΔ_ne : Δ ≠ 0) (hC_deg : C.natDegree ≤ L) (hB_deg : B.natDegree ≤ degB)
    (hL_le_M : L ≤ M) (hL_le_N : L ≤ N) (hLnew_le_M : N + 1 - L ≤ M) (hsh_deg : shift + degB ≤ M)
    (hmod : Fits w (p * p + p + 4)) (hseq_fit : Fits w (N + 2))
    (hc_fit : Fits w (cBase + M + 2)) (hb_fit : Fits w (bBase + M + 2))
    (ht_fit : Fits w (tBase + M + 2)) (hdisj_cb : cBase + M + 1 ≤ bBase ∨ bBase + M + 1 ≤ cBase)
    (hdisj_ct : cBase + M + 1 ≤ tBase ∨ tBase + M + 1 ≤ cBase)
    (hdisj_bt : bBase + M + 1 ≤ tBase ∨ tBase + M + 1 ≤ bBase)
    {z : Data 21} (hC : HoldsPoly cBase M p z.mem C) (hB : HoldsPoly bBase degB p z.mem B)
    (h1 : z.regs 1 = p) (h3 : z.regs 3 = cBase) (h4 : z.regs 4 = bBase) (h5 : z.regs 5 = tBase)
    (h6 : z.regs 6 = L) (h7 : z.regs 7 = degB) (h8 : z.regs 8 = shift)
    (h10 : z.regs 10 = N) (h12 : z.regs 12 = 1) (h14 : z.regs 14 = Δ.val)
    (h18 : z.regs 18 = negCoef.val) (h20 : z.regs 20 = cBase + L + 1) :
    ∃ u, ExecWithin w bmUpdateJump z u
        (6 * (L + 1) + 10 * (degB + 1) + (9 * Nat.log 2 p + 38)) ∧
      u.regs 4 = tBase ∧ u.regs 5 = bBase ∧ u.regs 6 = N + 1 - L ∧ u.regs 7 = L ∧
      u.regs 8 = 1 ∧ u.regs 9 = Δ⁻¹.val ∧ u.regs 13 = 0 ∧ u.regs 20 = cBase + (N + 1 - L) + 1 ∧
      HoldsPoly cBase M p u.mem (C + Polynomial.C negCoef * X ^ shift * B) ∧
      HoldsPoly tBase L p u.mem C ∧
      Modifies ((Block.mk cBase (M + 1)).footprint ∪
        (Block.mk tBase (M + 1)).footprint) z.mem u.mem ∧
      (∀ i : Fin 21, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 10 ∨ i = 11 ∨ i = 12 →
        u.regs i = z.regs i) := by
  have hfit_1 : Fits w 1 := hmod.of_le (by nlinarith)
  have hfit_N1 : Fits w (N + 1) := hseq_fit.of_le (by omega)
  have hfit_Lnew : Fits w (N + 1 - L) := hseq_fit.of_le (by omega)
  have hfit_cLnew : Fits w (cBase + (N + 1 - L)) := hc_fit.of_le (by omega)
  have hfit_cLnew1 : Fits w (cBase + (N + 1 - L) + 1) := hc_fit.of_le (by omega)
  wram_exec * [bmUpdateJump]
  let Pcopy (pos : ℕ) (v : Data 21) : Prop :=
    cBase ≤ pos ∧ pos ≤ cBase + L + 1 ∧ v.regs 16 = tBase + (pos - cBase) ∧
    (∀ k < pos - cBase, v.mem (tBase + k) = (C.coeff k).val) ∧
    Modifies (Block.mk tBase (M + 1)).footprint z.mem v.mem ∧
    (∀ i : Fin 21, i ≠ 15 → i ≠ 16 → i ≠ 19 → v.regs i = z.regs i)
  refine WP.of_spec (ExecWithin.loop_count (N := cBase + L + 1) (T := 4) Pcopy
    (fun _ hv => (hv.2.2.2.2.2 20 (by decide) (by decide) (by decide)).trans h20) ?_ ?_ ?_) ?_
  · rintro v ⟨hlo, hhi, hv16, hcop, hvm, hpres⟩ hlt
    set k := v.regs 15 - cBase
    have hcv : v.mem (v.regs 15) = (C.coeff k).val := by
      rw [hvm _ (block_not_mem (by omega)), show v.regs 15 = cBase + k by omega]
      exact hC.2 k (by omega)
    have hfit_c1 : Fits w (v.regs 15 + 1) := hc_fit.of_le (by omega)
    have hfit_t1 : Fits w (tBase + k + 1) := ht_fit.of_le (by omega)
    wram_exec * [hcv]
    dsimp only [Pcopy]
    wram_simp *
    have hw_t : Modifies (Block.mk tBase (M + 1)).footprint v.mem
        (Function.update v.mem (tBase + k) (C.coeff k).val) :=
      Modifies.write_of_owns ⟨by omega, by omega⟩ _
    refine ⟨by omega, by omega, by omega, fun i hi => ?_, modifies_trans_self hvm hw_t,
      fun i hi15 hi16 hi19 => ?_⟩
    · dsimp only [Data.write, Data.set]
      by_cases hik : i = k
      · subst hik
        exact Function.update_self _ _ _
      · rw [Function.update_of_ne (by omega)]
        exact hcop i (by omega)
    · rw [Data.set_regs_of_ne hi16, Data.set_regs_of_ne hi15, Data.write_regs_apply,
        Data.set_regs_of_ne hi19]
      exact hpres i hi15 hi16 hi19
  · wram_simp
    omega
  · dsimp only [Pcopy]
    wram_simp
    refine ⟨le_rfl, by omega, fun _ h => False.elim h, Modifies.refl _ _,
      fun i hi15 hi16 _ => by rw [Data.set_regs_of_ne hi16, Data.set_regs_of_ne hi15]⟩
  · rintro v1 ⟨⟨-, -, -, hcop, hv1m, hpres1⟩, -⟩
    have hT_holds : HoldsPoly tBase L p v1.mem C := ⟨hC_deg, fun k hk => hcop k (by omega)⟩
    have hC1 := holdsPoly_frame hC
      (hdisj_ct.elim (fun h => block_disj_right_poly (by omega))
        (fun h => block_disj_left_poly (by omega))) hv1m
    have hB1 := holdsPoly_frame hB
      (hdisj_bt.elim (fun h => block_disj_right_poly (by omega))
        (fun h => block_disj_left_poly (by omega))) hv1m
    wram_exec *
    wram_call (bmAxpyCode_exec (Or.inl rfl) hB_deg hsh_deg hmod hc_fit hb_fit hdisj_cb hC1 hB1
      (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame)
      (by regs_frame) (by regs_frame)) with v2 ⟨hC2, hv2m, hpres2⟩
    wram_exec *
    wram_call (ExecWithin.rename_post bmInvEmbed_injective (modInvCode_exec hΔ_ne hmod _
      (by simp only [Data.comap, bmInvEmbed, Function.comp_apply, Matrix.cons_val_zero]; wram_simp)
      (by simp only [Data.comap, bmInvEmbed, Function.comp_apply, Matrix.cons_val_one]
          regs_frame))) with v3 ⟨⟨hv3_inv, hv3_p, hv3_mem⟩, hv3_frame⟩
    simp only [bmInvEmbed, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.tail_cons] at hv3_inv hv3_p hv3_mem
    wram_simp at hv3_mem
    refine ⟨by wram_simp; rw [show cBase + L + 1 - cBase = L + 1 by omega]; omega,
      by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame, hv3_inv,
      by regs_frame, by regs_frame, hv3_mem.symm ▸ hC2,
      hv3_mem.symm ▸ holdsPoly_frame hT_holds
        (hdisj_ct.elim (fun h => block_disj_left_poly (by omega))
          (fun h => block_disj_right_poly (by omega))) hv2m,
      hv3_mem.symm ▸ modifies_trans_self (modifies_subset Finset.subset_union_right hv1m)
        (modifies_subset Finset.subset_union_left hv2m), fun i hi => ?_⟩
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact hv3_p.trans h1.symm | (regs_frame)

private def BMStateInv {p : ℕ} [Fact p.Prime] (M seqBase cBase bBase tBase : ℕ)
    (s : ℕ → ZMod p) (xmem : ℕ → ℕ) (N : ℕ) (z : Data 21) : Prop :=
  N ≤ 2 * M ∧ let st := bmRun s N
  z.regs 0 = M ∧ z.regs 1 = p ∧ z.regs 2 = seqBase ∧ z.regs 3 = cBase ∧
  ((z.regs 4 = bBase ∧ z.regs 5 = tBase) ∨ (z.regs 4 = tBase ∧ z.regs 5 = bBase)) ∧
  z.regs 6 = st.L ∧ z.regs 7 = st.degB ∧ z.regs 8 = st.shift ∧
  z.regs 9 = st.bPrev⁻¹.val ∧ z.regs 10 = N ∧ z.regs 11 = 2 * M ∧
  z.regs 12 = 1 ∧ z.regs 13 = 0 ∧ z.regs 20 = cBase + st.L + 1 ∧
  HoldsPoly cBase M p z.mem st.C ∧ HoldsPoly (z.regs 4) st.degB p z.mem st.B ∧
  Modifies ((Block.mk cBase (M + 1)).footprint ∪
    ((Block.mk bBase (M + 1)).footprint ∪ (Block.mk tBase (M + 1)).footprint)) xmem z.mem

private theorem bmOuterBody_exec {w M p seqBase cBase bBase tBase N : ℕ} [Fact p.Prime]
    {s : ℕ → ZMod p} {h : Polynomial (ZMod p)} {xmem : ℕ → ℕ} {z : Data 21}
    (hN_lt : N < 2 * M) (hmon : h.Monic)
    (hmin : ∀ g : Polynomial (ZMod p), AnnihilatesSeq s g ↔ h ∣ g) (hdegM : h.natDegree ≤ M)
    (hmod : Fits w (p * p + p + 4)) (hseq_fit : Fits w (seqBase + 2 * M + 2))
    (hc_fit : Fits w (cBase + M + 2)) (hb_fit : Fits w (bBase + M + 2))
    (ht_fit : Fits w (tBase + M + 2))
    (hdisj_cb : cBase + M + 1 ≤ bBase ∨ bBase + M + 1 ≤ cBase)
    (hdisj_ct : cBase + M + 1 ≤ tBase ∨ tBase + M + 1 ≤ cBase)
    (hdisj_bt : bBase + M + 1 ≤ tBase ∨ tBase + M + 1 ≤ bBase)
    (hseq_z : HoldsSeq seqBase (2 * M) p z.mem s)
    (hI : BMStateInv M seqBase cBase bBase tBase s xmem N z) :
    ∃ z' t, ExecWithin w bmOuterBody z z' t ∧ t + 2 ≤ bmStepCost s N ∧
      BMStateInv M seqBase cBase bBase tBase s xmem (N + 1) z' := by
  obtain ⟨hN_le, h0, h1, h2, h3, hbt, h6, h7, h8, h9, h10, h11, h12, h13, h20, hC, hB, hzm⟩ := hI
  obtain ⟨hp_pos, hfit_p, _⟩ := fits_mod_p_basics hmod
  have hrec := bmRun_recovers_minpoly hmon hmin hdegM
  set st := bmRun s N with hst
  have hinv : BMInv s N st := bmInv_run s N
  have hstL_le_M : st.L ≤ M := (hrec.2.2.1 N hN_lt.le).trans hdegM
  obtain ⟨hstL_le_N, hsh_le_N1⟩ : st.L ≤ N ∧ st.shift ≤ N + 1 := by
    have := hinv.shift_pos
    rcases hinv.prev with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ <;> omega
  have hbt_fit : Fits w (z.regs 4 + M + 2) ∧ Fits w (z.regs 5 + M + 2) :=
    hbt.elim (fun ⟨a, b⟩ => a ▸ b ▸ ⟨hb_fit, ht_fit⟩) (fun ⟨a, b⟩ => a ▸ b ▸ ⟨ht_fit, hb_fit⟩)
  have hbt_disj : (cBase + M + 1 ≤ z.regs 4 ∨ z.regs 4 + M + 1 ≤ cBase) ∧
      (cBase + M + 1 ≤ z.regs 5 ∨ z.regs 5 + M + 1 ≤ cBase) ∧
      (z.regs 4 + M + 1 ≤ z.regs 5 ∨ z.regs 5 + M + 1 ≤ z.regs 4) :=
    hbt.elim (fun ⟨a, b⟩ => a ▸ b ▸ ⟨hdisj_cb, hdisj_ct, hdisj_bt⟩)
      (fun ⟨a, b⟩ => a ▸ b ▸ ⟨hdisj_ct, hdisj_cb, hdisj_bt.symm⟩)
  have hbt_sub : (Block.mk (z.regs 5) (M + 1)).footprint ⊆ (Block.mk cBase (M + 1)).footprint ∪
      ((Block.mk bBase (M + 1)).footprint ∪ (Block.mk tBase (M + 1)).footprint) :=
    hbt.elim (fun ⟨_, b⟩ => b ▸ Finset.subset_union_right.trans' Finset.subset_union_right)
      (fun ⟨_, b⟩ => b ▸ Finset.subset_union_right.trans' Finset.subset_union_left)
  have hfit_seqN : Fits w (seqBase + N) := hseq_fit.of_le (by omega)
  have hfit_c1 : Fits w (cBase + 1) := hc_fit.of_le (by omega)
  have hsN : z.mem (seqBase + N) = (s N).val := hseq_z N hN_lt
  suffices hwp : WP w bmOuterBody z (fun z' t =>
      t + 2 ≤ bmStepCost s N ∧ BMStateInv M seqBase cBase bBase tBase s xmem (N + 1) z') by
    obtain ⟨z', t, he, ht, hI'⟩ := hwp
    exact ⟨z', t, he, ht, hI'⟩
  wram_exec * [bmOuterBody, hsN]
  wram_call (bmDiscLoop_exec hN_lt hstL_le_M hstL_le_N hinv.gen.coeff_zero hmod hseq_fit hc_fit hC
    hseq_z (by regs_frame) (by regs_frame) (by wram_simp) (by wram_simp) (by wram_simp)
    (by regs_frame)) with u1 ⟨hu14, hu1m, hpres1⟩
  set Δ := bmDisc s st.C st.L N
  have hfit_N1 : Fits w (N + 1) := hseq_fit.of_le (by omega)
  have hfit_sh1 : Fits w (st.shift + 1) := hseq_fit.of_le (by omega)
  by_cases hΔ0 : Δ = 0
  · have h14_zero : u1.regs 14 = 0 := by rw [hu14, hΔ0, ZMod.val_zero]
    wram_exec * [h14_zero]
    refine ⟨by simp only [bmStepCost, ← hst, show bmDisc s st.C st.L N = 0 from hΔ0,
        ↓reduceIte]; omega, ?_⟩
    simp only [BMStateInv, bmRun, bmStep, ← hst, show bmDisc s st.C st.L N = 0 from hΔ0, ↓reduceIte]
    wram_simp * [hu1m]
    exact ⟨by omega, hbt, hC, hB, hzm⟩
  · have h14_ne : u1.regs 14 ≠ 0 := fun h0' => hΔ0 ((ZMod.val_eq_zero Δ).mp (hu14 ▸ h0'))
    set coef : ZMod p := Δ * st.bPrev⁻¹
    have hcoef_ne : coef ≠ 0 := mul_ne_zero hΔ0 (inv_ne_zero hinv.bPrev_ne)
    obtain ⟨hneg_val, hfit_neg, -⟩ := zmod_neg_fits hcoef_ne hmod
    have hfit_di := fits_mul_of_lt hmod (ZMod.val_lt Δ) (ZMod.val_lt st.bPrev⁻¹)
    have hfit_dim : Fits w (Δ.val * st.bPrev⁻¹.val % p) :=
      hfit_p.of_le (Nat.le_of_lt (Nat.mod_lt _ hp_pos))
    have hdim_eq : Δ.val * st.bPrev⁻¹.val % p = coef.val := zmod_val_mul Δ st.bPrev⁻¹
    have hfit_2L : Fits w (st.L + st.L) := hseq_fit.of_le (by omega)
    have hsh_degB_eq : st.shift + st.degB = N + 1 - st.L := by
      have := hinv.shift_pos
      rcases hinv.prev with ⟨_, -, _, _, -⟩ | ⟨-, _, _, _, -, -⟩ <;> omega
    have hC_sub_eq : st.C + Polynomial.C (-coef) * X ^ st.shift * st.B =
        st.C - Polynomial.C coef * X ^ st.shift * st.B := by
      simp only [map_neg, neg_mul, sub_eq_add_neg]
    by_cases hjump : 2 * st.L ≤ N
    · have hLnext_le : N + 1 - st.L ≤ M := by
        have hinv' := (hrec.2.2.1 (N + 1) (by omega)).trans hdegM
        simpa only [bmRun, bmStep, ← hst, show bmDisc s st.C st.L N ≠ 0 from hΔ0, hjump,
          ↓reduceIte] using hinv'
      wram_exec * [hu14, h14_ne, hdim_eq, hneg_val, show ¬ N < st.L + st.L by omega]
      wram_call (bmUpdateJump_exec (shift := st.shift) (negCoef := -coef) hΔ0 hinv.gen.deg_le
        hinv.B_deg hstL_le_M hstL_le_N hLnext_le (by omega) hmod (hseq_fit.of_le (by omega))
        hc_fit hbt_fit.1 hbt_fit.2 hbt_disj.1 hbt_disj.2.1 hbt_disj.2.2 (hu1m.symm ▸ hC)
        (hu1m.symm ▸ hB) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame)
        (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame)
        (by regs_frame) (by wram_simp) (by regs_frame))
        with u2 ⟨hu2_4, hu2_5, hu2_6, hu2_7, hu2_8, hu2_9, hu2_13, hu2_20, hC', hT', hmod2, hpres2⟩
      wram_exec *
      refine ⟨by simp only [bmStepCost, ← hst, show bmDisc s st.C st.L N ≠ 0 from hΔ0,
          hjump, ↓reduceIte]; omega, ?_⟩
      simp only [BMStateInv, bmRun, bmStep, ← hst, show bmDisc s st.C st.L N ≠ 0 from hΔ0, hjump,
        ↓reduceIte]
      wram_simp *
      exact ⟨by omega, hbt.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩), rfl,
        hC_sub_eq ▸ hC', hT', modifies_trans_self hzm
          (modifies_subset (Finset.union_subset Finset.subset_union_left hbt_sub) (hu1m ▸ hmod2))⟩
    · wram_exec * [hu14, h14_ne, hdim_eq, hneg_val, show N < st.L + st.L by omega]
      wram_call (bmUpdateNonJump_exec (negCoef := -coef) hinv.B_deg (by omega) hmod hc_fit
        hbt_fit.1 hbt_disj.1 (hu1m.symm ▸ hC) (hu1m.symm ▸ hB) (by regs_frame) (by regs_frame)
        (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by wram_simp) hfit_sh1)
        with u2 ⟨hu2_8, hC', hmod2, hpres2⟩
      wram_exec *
      refine ⟨by simp only [bmStepCost, ← hst, show bmDisc s st.C st.L N ≠ 0 from hΔ0,
          hjump, ↓reduceIte]; omega, ?_⟩
      simp only [BMStateInv, bmRun, bmStep, ← hst, show bmDisc s st.C st.L N ≠ 0 from hΔ0, hjump,
        ↓reduceIte]
      wram_simp *
      exact ⟨by omega, hbt, hC_sub_eq ▸ hC',
        holdsPoly_frame hB (hbt_disj.1.elim (fun h => block_disj_left_poly (by omega))
          (fun h => block_disj_right_poly (by omega))) (hu1m ▸ hmod2),
        modifies_trans_self hzm (modifies_subset Finset.subset_union_left (hu1m ▸ hmod2))⟩

private theorem berlekampMasseyCode_exec {w M p seqBase cBase bBase tBase : ℕ} [Fact p.Prime]
    {s : ℕ → ZMod p} {h : Polynomial (ZMod p)}
    (hmon : h.Monic) (hmin : ∀ g : Polynomial (ZMod p), AnnihilatesSeq s g ↔ h ∣ g)
    (hdegM : h.natDegree ≤ M) (hmod : Fits w (p * p + p + 4))
    (hseq_fit : Fits w (seqBase + 2 * M + 2)) (hc_fit : Fits w (cBase + M + 2))
    (hb_fit : Fits w (bBase + M + 2)) (ht_fit : Fits w (tBase + M + 2))
    (hdisj_cb : cBase + M + 1 ≤ bBase ∨ bBase + M + 1 ≤ cBase)
    (hdisj_ct : cBase + M + 1 ≤ tBase ∨ tBase + M + 1 ≤ cBase)
    (hdisj_bt : bBase + M + 1 ≤ tBase ∨ tBase + M + 1 ≤ bBase)
    (hdisj_sc : seqBase + 2 * M ≤ cBase ∨ cBase + M + 1 ≤ seqBase)
    (hdisj_sb : seqBase + 2 * M ≤ bBase ∨ bBase + M + 1 ≤ seqBase)
    (hdisj_st : seqBase + 2 * M ≤ tBase ∨ tBase + M + 1 ≤ seqBase)
    {x : Data 21} (hseq : HoldsSeq seqBase (2 * M) p x.mem s)
    (hM : x.regs 0 = M) (hp : x.regs 1 = p)
    (hseq_reg : x.regs 2 = seqBase) (hc_reg : x.regs 3 = cBase)
    (hb_reg : x.regs 4 = bBase) (ht_reg : x.regs 5 = tBase) :
    ∃ y, ExecWithin w berlekampMasseyCode x y
        ((31 * h.natDegree + 24) * M + h.natDegree * (9 * Nat.log 2 p + 71) + 24) ∧
      y.regs 6 = h.natDegree ∧ HoldsPoly cBase h.natDegree p y.mem (revPoly h.natDegree h) ∧
      Modifies ((Block.mk cBase (M + 1)).footprint ∪
        ((Block.mk bBase (M + 1)).footprint ∪ (Block.mk tBase (M + 1)).footprint)) x.mem y.mem := by
  obtain ⟨_, _, hfit_1⟩ := fits_mod_p_basics hmod
  have hfit_2M : Fits w (2 * M) := hseq_fit.of_le (by omega)
  have hfit_cM : Fits w (cBase + M) := hc_fit.of_le (by omega)
  have hfit_cM1 : Fits w (cBase + M + 1) := hc_fit.of_le (by omega)
  have hrec := bmRun_recovers_minpoly hmon hmin hdegM
  let F : Finset ℕ := (Block.mk cBase (M + 1)).footprint ∪
    ((Block.mk bBase (M + 1)).footprint ∪ (Block.mk tBase (M + 1)).footprint)
  have hseq_disj : ∀ a ∈ F, a < seqBase ∨ seqBase + 2 * M ≤ a := fun a ha => by
    simp only [F, Finset.mem_union, Block.mem_footprint, Block.Owns] at ha
    rcases ha with h1 | h2 | h3 <;> omega
  wram_exec [berlekampMasseyCode, hM, hc_reg]
  let P0 (pos : ℕ) (z : Data 21) : Prop :=
    cBase ≤ pos ∧ pos ≤ cBase + M + 1 ∧
    z.regs 0 = M ∧ z.regs 1 = p ∧ z.regs 2 = seqBase ∧ z.regs 3 = cBase ∧
    z.regs 4 = bBase ∧ z.regs 5 = tBase ∧ z.regs 11 = 2 * M ∧ z.regs 12 = 1 ∧ z.regs 13 = 0 ∧
    z.regs 17 = cBase + M + 1 ∧
    (∀ k < pos - cBase, z.mem (cBase + k) = 0) ∧ Modifies F x.mem z.mem
  refine WP.of_spec (ExecWithin.loop_count (N := cBase + M + 1) (T := 2) P0
    (fun _ hz => hz.2.2.2.2.2.2.2.2.2.2.2.1) ?_ ?_ ?_) ?_
  · rintro z ⟨hlo, hhi, h0, h1, h2, h3, h4, h5, h11, h12, h13, h17, hzero, hzm⟩ hlt
    have hfit_p1 : Fits w (z.regs 15 + 1) := hc_fit.of_le (by omega)
    wram_exec [h12, h13]
    dsimp only [P0]
    wram_simp [h0, h1, h2, h3, h4, h5, h11, h12, h13, h17]
    refine ⟨by omega, by omega, fun k hk => ?_, modifies_trans_self hzm
      (modifies_subset Finset.subset_union_left (Modifies.write_of_owns ⟨by omega, by omega⟩ _))⟩
    dsimp only [Data.write, Data.set]
    by_cases hkeq : cBase + k = z.regs 15
    · rw [hkeq]
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne hkeq]
      exact hzero k (by omega)
  · wram_simp [hc_reg]; omega
  · dsimp only [P0]
    wram_simp [hM, hp, hseq_reg, hc_reg, hb_reg, ht_reg]
    exact ⟨le_rfl, by omega, by omega, fun _ h => False.elim h, Modifies.refl _ _⟩
  · rintro z0 ⟨⟨-, -, h0, h1, h2, h3, h4, h5, h11, h12, h13, -, hzero0, hz0m⟩, -⟩
    have hfit_c1 : Fits w (cBase + 1) := hc_fit.of_le (by omega)
    wram_exec [h3, h4, h12]
    let μ (N : ℕ) : ℕ := ∑ k ∈ Finset.Ico N (2 * M), bmStepCost s k
    refine WP.of_loop_potential_state (BMStateInv M seqBase cBase bBase tBase s x.mem) μ ?_
      (s := 0) ?_ ?_
    · rintro N z hI hc
      have hN_lt : N < 2 * M := by
        simpa only [Cond.holds_lt, hI.2.2.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.2.2.1] using hc
      obtain ⟨z', t, he, ht, hI'⟩ := bmOuterBody_exec hN_lt hmon hmin hdegM hmod hseq_fit hc_fit
        hb_fit ht_fit hdisj_cb hdisj_ct hdisj_bt
        (holdsSeq_frame hseq hseq_disj hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) hI
      refine ⟨N + 1, z', t, he, hI', ?_⟩
      dsimp only [μ]
      rw [Finset.sum_eq_sum_Ico_succ_bot hN_lt]
      omega
    · dsimp only [BMStateInv]
      have h1val : (1 : ZMod p).val = 1 := ZMod.val_one p
      have hmod0 : Modifies F x.mem (Function.update (Function.update z0.mem cBase 1) bBase 1) :=
        modifies_trans_self (modifies_trans_self hz0m (modifies_subset Finset.subset_union_left
          (Modifies.write_of_owns ⟨by omega, by omega⟩ _)))
          (modifies_subset (Finset.subset_union_right.trans' Finset.subset_union_left)
            (Modifies.write_of_owns ⟨by omega, by omega⟩ _))
      refine ⟨Nat.zero_le _, by wram_simp [h0], by wram_simp [h1], by wram_simp [h2],
        by wram_simp [h3], Or.inl ⟨by wram_simp [h4], by wram_simp [h5]⟩,
        by wram_simp [bmRun, bmInit], by wram_simp [bmRun, bmInit], by wram_simp [bmRun, bmInit],
        by wram_simp [bmRun, bmInit, inv_one, h1val], by wram_simp, by wram_simp [h11],
        by wram_simp [h12], by wram_simp [h13], by wram_simp [bmRun, bmInit],
        ⟨by simp [bmRun, bmInit], fun j hj => ?_⟩,
        ⟨by simp [bmRun, bmInit], fun j hj => by
          have hj0 : j = 0 := by dsimp only [bmRun, bmInit] at hj; omega
          subst hj0
          wram_simp [h4]
          simp [bmRun, bmInit, h1val]⟩, hmod0⟩
      dsimp only [Data.write, Data.set]
      rw [Function.update_of_ne (by omega)]
      cases j with
      | zero => simp [bmRun, bmInit, h1val]
      | succ j' =>
        rw [Function.update_of_ne (by omega)]
        simp [bmRun, bmInit, Polynomial.coeff_one, hzero0 (j' + 1) (by omega)]
    · rintro N y ⟨hN_le, -, -, -, -, -, h6, -, -, -, h10, h11, -, -, -, hC, -, hym⟩ hstop
      have hN_eq : N = 2 * M := by simp only [Cond.holds_lt, h10, h11] at hstop; omega
      subst hN_eq
      have hC_eq : (bmRun s (2 * M)).C = revPoly h.natDegree h := by
        have hrr := revPoly_revPoly (hrec.1 ▸ (bmInv_run s (2 * M)).gen.deg_le)
        rw [← hrec.1] at hrr
        rw [hrec.2.1] at hrr
        rw [← hrec.1]
        exact hrr.symm
      have hsum_bd := bmStepCost_sum_le hmon hmin hdegM
      refine ⟨by wram_simp [h3]; dsimp only [μ]; rw [Nat.Ico_zero_eq_range]; omega,
        h6.trans hrec.1,
        ⟨by rw [← hC_eq, ← hrec.1]; exact (bmInv_run s (2 * M)).gen.deg_le,
         fun j hj => by rw [← hC_eq]; exact hC.2 j (hj.trans hdegM)⟩, hym⟩

/-! ## Public Machine Interface (Encodings, Outputs, Decoders) -/

/-- Output status register (`1` = certified solution `A *ᵥ x = b`, `2` = certified nonzero kernel
vector `z ≠ 0 ∧ A *ᵥ z = 0`, `0` = inconclusive projection). -/
abbrev rStatus : Fin 32 := 0

/-- Output degree register holding `(minpolyVec S.toMatrix S.toRhs).natDegree` after
`adaptiveKrylovCode`. -/
abbrev rDeg : Fin 32 := 1

private abbrev rMod : Fin 32 := 2

/-- Output-list base address register returned by `wiedemannStreamProgram` and
`adaptiveKrylovProgram` under the `Cslib.WordRAM.ExecutesList` convention. -/
abbrev rOut : Fin 32 := 3

private def csrPrefix (S : SparseModPSystem) : List ℕ :=
  S.dim :: S.modulus ::
    ((List.range (S.dim + 1)).map (CSR.offset S.dim S.rows) ++
      (List.finRange S.dim).flatMap fun u =>
        (S.rows u).flatMap fun e => [(e.fst : ℕ), e.snd])

/-- Contiguous CSR + RHS word-list encoding of `S` for `State.init` / `Data.init`:
`[n, p, offset 0, …, offset n, col_0, val_0, …, col_{m-1}, val_{m-1}, rhs_0, …, rhs_{n-1}]`. -/
@[expose]
def encodeAdaptiveInput (S : SparseModPSystem) : List ℕ :=
  S.dim :: S.modulus ::
    ((List.range (S.dim + 1)).map (CSR.offset S.dim S.rows) ++
      ((List.finRange S.dim).flatMap fun u =>
        (S.rows u).flatMap fun e => [(e.fst : ℕ), e.snd]) ++
      (List.finRange S.dim).map S.rhs)

/-- Contiguous CSR + RHS + projection word-list encoding of `(S, u)` for `State.init` / `Data.init`:
`encodeAdaptiveInput S ++ [u_0, …, u_{n-1}]`. -/
@[expose]
def encodeWiedemannInput (S : SparseModPSystem) (u : Fin S.dim → ℕ) : List ℕ :=
  encodeAdaptiveInput S ++ (List.finRange S.dim).map u

private theorem encodeAdaptiveInput_eq_append (S : SparseModPSystem) :
    encodeAdaptiveInput S = csrPrefix S ++ (List.finRange S.dim).map S.rhs := by
  simp only [encodeAdaptiveInput, csrPrefix, List.cons_append, List.append_assoc]

private theorem length_csrPrefix (S : SparseModPSystem) :
    (csrPrefix S).length = S.dim + 2 * CSR.m S.dim S.rows + 3 := by
  by_cases h : 0 < S.dim
  · have hlen := CSR.encode_length S.dim ⟨0, h⟩ S.rows id
    simpa only [csrPrefix, CSR.encode, id_eq, List.length_cons] using hlen
  · have hdim : S.dim = 0 := by omega
    cases S with | mk dim modulus rows rhs =>
      dsimp only at hdim; subst hdim
      simp [csrPrefix, CSR.m]

/-- `encodeAdaptiveInput S` has length `2 * S.dim + 2 * CSR.m S.dim S.rows + 3`. -/
theorem encodeAdaptiveInput_length (S : SparseModPSystem) :
    (encodeAdaptiveInput S).length = 2 * S.dim + 2 * CSR.m S.dim S.rows + 3 := by
  rw [encodeAdaptiveInput_eq_append, List.length_append, length_csrPrefix, List.length_map,
    List.length_finRange]; omega

/-- `encodeWiedemannInput S u` has length `3 * S.dim + 2 * CSR.m S.dim S.rows + 3`. -/
theorem encodeWiedemannInput_length (S : SparseModPSystem) (u : Fin S.dim → ℕ) :
    (encodeWiedemannInput S u).length = 3 * S.dim + 2 * CSR.m S.dim S.rows + 3 := by
  rw [encodeWiedemannInput, List.length_append, encodeAdaptiveInput_length, List.length_map,
    List.length_finRange]; omega

private theorem mem_encodeAdaptiveInput_fits {w : ℕ} (S : SparseModPSystem) (hcan : S.IsCanonical)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 24)) :
    ∀ x ∈ encodeAdaptiveInput S, Fits w x := by
  have hfit_p : Fits w S.modulus := fits_of_le_p hmod le_rfl
  intro x hx; rw [encodeAdaptiveInput_eq_append, List.mem_append] at hx
  rcases hx with hx | hx
  · simp only [csrPrefix, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
      List.mem_flatMap, List.mem_finRange, true_and] at hx
    rcases hx with rfl | rfl | ⟨i, hi, rfl⟩ | ⟨u, ⟨v, c⟩, he, hx⟩
    · exact hspace.of_le (by unfold CSR.dbase; omega)
    · exact hfit_p
    · have hle : CSR.offset S.dim S.rows i ≤ CSR.m S.dim S.rows :=
        CSR.offset_n S.dim S.rows ▸ CSR.offset_mono S.dim S.rows (by omega)
      exact hspace.of_le (by unfold CSR.dbase; omega)
    · simp only [List.not_mem_nil, or_false] at hx
      rcases hx with rfl | hxc
      · have := v.isLt; exact hspace.of_le (by unfold CSR.dbase; omega)
      · subst hxc; exact hfit_p.of_le (le_of_lt (hcan.1 u (v, x) he))
  · simp only [List.mem_map, List.mem_finRange, true_and] at hx
    rcases hx with ⟨i, rfl⟩; exact hfit_p.of_le (le_of_lt (hcan.2 i))

/-- `encodeAdaptiveInput S` fits in word width `w` whenever `S.IsCanonical` and the standard
modulus and scratch-space word-width bounds hold. -/
theorem inputFits_encodeAdaptiveInput {w : ℕ} (S : SparseModPSystem) (hcan : S.IsCanonical)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 32)) :
    InputFits w (encodeAdaptiveInput S) :=
  ⟨by rw [encodeAdaptiveInput_length]; exact hspace.of_le (by unfold CSR.dbase; omega),
   mem_encodeAdaptiveInput_fits S hcan hmod (hspace.of_le (by omega))⟩

/-- `encodeWiedemannInput S u` fits in word width `w` whenever `S.IsCanonical`, `u` has canonical
entries `< S.modulus`, and the standard modulus and scratch-space word-width bounds hold. -/
theorem inputFits_encodeWiedemannInput {w : ℕ} (S : SparseModPSystem) (u : Fin S.dim → ℕ)
    (hcan : S.IsCanonical) (hu_lt : ∀ i : Fin S.dim, u i < S.modulus)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 24)) :
    InputFits w (encodeWiedemannInput S u) := by
  refine ⟨by rw [encodeWiedemannInput_length]; exact hspace.of_le (by unfold CSR.dbase; omega),
    fun x hx => ?_⟩
  rw [encodeWiedemannInput, List.mem_append] at hx
  rcases hx with hx | hx
  · exact mem_encodeAdaptiveInput_fits S hcan hmod hspace x hx
  · simp only [List.mem_map, List.mem_finRange, true_and] at hx
    rcases hx with ⟨i, rfl⟩; exact (fits_of_le_p hmod le_rfl).of_le (le_of_lt (hu_lt i))

private noncomputable def wiedemannStreamVec (S : SparseModPSystem) [Fact S.modulus.Prime]
    (u : Fin S.dim → ℕ) : Fin S.dim → ZMod S.modulus :=
  let uVec : Fin S.dim → ZMod S.modulus := fun i => (u i : ZMod S.modulus)
  let h := minpolySeq (fun k => uVec ⬝ᵥ ((S.toMatrix ^ k) *ᵥ S.toRhs))
  let z := (Polynomial.aeval S.toMatrix h.divX).mulVec S.toRhs
  if h.coeff 0 = 0 then z else (-h.coeff 0)⁻¹ • z

private noncomputable def wiedemannStreamStatus (S : SparseModPSystem) [Fact S.modulus.Prime]
    (u : Fin S.dim → ℕ) : ℕ :=
  let uVec : Fin S.dim → ZMod S.modulus := fun i => (u i : ZMod S.modulus)
  let h := minpolySeq (fun k => uVec ⬝ᵥ ((S.toMatrix ^ k) *ᵥ S.toRhs))
  let x := wiedemannStreamVec S u
  if h.coeff 0 = 0 then
    if x ≠ 0 ∧ S.toMatrix *ᵥ x = 0 then 2 else 0
  else
    if S.toMatrix *ᵥ x = S.toRhs then 1 else 0

/-- Canonical output word list `[status, x_0, …, x_{n-1}]` returned by `wiedemannStreamProgram`
under `Cslib.WordRAM.ExecutesList`, with every vector entry `< S.modulus`. -/
noncomputable def wiedemannStreamOutput (S : SparseModPSystem) [Fact S.modulus.Prime]
    (u : Fin S.dim → ℕ) : List ℕ :=
  wiedemannStreamStatus S u :: (List.finRange S.dim).map fun i => (wiedemannStreamVec S u i).val

/-- Every vector entry of `wiedemannStreamOutput S u` is a canonical residue `< S.modulus`. -/
theorem wiedemannStreamOutput_entries_lt (S : SparseModPSystem) [Fact S.modulus.Prime]
    (u : Fin S.dim → ℕ) (i : Fin S.dim) :
    (wiedemannStreamOutput S u)[i.val + 1]'(by simp [wiedemannStreamOutput]) < S.modulus := by
  simp only [wiedemannStreamOutput, List.getElem_cons_succ, List.getElem_map,
    List.getElem_finRange]
  exact ZMod.val_lt _

/-- The output word list `wiedemannStreamOutput S u` has exact length `S.dim + 1`. -/
theorem wiedemannStreamOutput_length (S : SparseModPSystem) [Fact S.modulus.Prime]
    (u : Fin S.dim → ℕ) :
    (wiedemannStreamOutput S u).length = S.dim + 1 := by
  simp [wiedemannStreamOutput]

/-- Decodes the status word (`1` = verified solution, `2` = verified nonzero kernel witness,
`0` = separating failure) from a `wiedemannStreamProgram` output list `[status, x_0, …, x_{n-1}]`.
-/
@[expose]
def decodeWiedemannStatus (ws : List ℕ) : ℕ :=
  ws.getD 0 0

/-- Decodes the candidate solution or kernel vector `Fin S.dim → ZMod S.modulus` from a
`wiedemannStreamProgram` output list `[status, x_0, …, x_{n-1}]`. -/
@[expose]
def decodeWiedemannVec (S : SparseModPSystem) (ws : List ℕ) : Fin S.dim → ZMod S.modulus :=
  fun i => (ws.getD (i.val + 1) 0 : ZMod S.modulus)

private theorem decodeWiedemannStatus_wiedemannStreamOutput (S : SparseModPSystem)
    [Fact S.modulus.Prime] (u : Fin S.dim → ℕ) :
    decodeWiedemannStatus (wiedemannStreamOutput S u) = wiedemannStreamStatus S u := by
  simp [decodeWiedemannStatus, wiedemannStreamOutput]

private theorem decodeWiedemannVec_wiedemannStreamOutput (S : SparseModPSystem)
    [Fact S.modulus.Prime] (u : Fin S.dim → ℕ) :
    decodeWiedemannVec S (wiedemannStreamOutput S u) = wiedemannStreamVec S u := by
  funext i
  have hi : i.val < (List.finRange S.dim).length := by simp
  simp only [decodeWiedemannVec, wiedemannStreamOutput, List.getD_eq_getElem?_getD,
    List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem_finRange, Option.map_some, Option.getD_some, ZMod.natCast_zmod_val]
  rfl

private theorem minpolySeq_eq_minpolyVec_of_isKrylovSeparating (S : SparseModPSystem)
    [Fact S.modulus.Prime] (u : Fin S.dim → ℕ)
    (hsep : IsKrylovSeparating S.toMatrix S.toRhs (fun i => (u i : ZMod S.modulus))) :
    minpolySeq (fun k => (fun i => (u i : ZMod S.modulus)) ⬝ᵥ ((S.toMatrix ^ k) *ᵥ S.toRhs)) =
      minpolyVec S.toMatrix S.toRhs := by
  set uVec : Fin S.dim → ZMod S.modulus := fun i => (u i : ZMod S.modulus)
  set sSeq : ℕ → ZMod S.modulus := fun k => uVec ⬝ᵥ ((S.toMatrix ^ k) *ᵥ S.toRhs)
  set h := minpolySeq sSeq
  have hann_mv : AnnihilatesSeq sSeq (minpolyVec S.toMatrix S.toRhs) := fun t => by
    dsimp only [sSeq]
    rw [annihilatesSeq_of_mul_vec, aeval_minpolyVec_mulVec, mulVec_zero, dotProduct_zero]
  have hspec := minpolySeq_spec (minpolyVec_monic S.toMatrix S.toRhs).ne_zero hann_mv
  have hdvd1 : minpolyVec S.toMatrix S.toRhs ∣ h :=
    (aeval_mulVec_eq_zero_iff S.toMatrix S.toRhs h).mp
      (hsep h fun k _ => ((hspec.2 h).mpr dvd_rfl) k)
  have hdvd2 : h ∣ minpolyVec S.toMatrix S.toRhs := (hspec.2 _).mp hann_mv
  exact Polynomial.eq_of_monic_of_associated hspec.1 (minpolyVec_monic S.toMatrix S.toRhs)
    (associated_of_dvd_dvd hdvd2 hdvd1)

private theorem aeval_divX_sol {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K)
    (hc0 : (minpolyVec A b).coeff 0 ≠ 0) :
    A *ᵥ (-(minpolyVec A b).coeff 0)⁻¹ •
      (Polynomial.aeval A (minpolyVec A b).divX).mulVec b = b := by
  set f := minpolyVec A b
  have hann : (Polynomial.aeval A f).mulVec b = 0 := aeval_minpolyVec_mulVec A b
  have hX : X * f.divX = f - C (f.coeff 0) :=
    eq_sub_of_add_eq (Polynomial.X_mul_divX_add f)
  have hAz : A *ᵥ ((Polynomial.aeval A f.divX).mulVec b) = -(f.coeff 0 • b) := by
    have h1 : A *ᵥ ((Polynomial.aeval A f.divX).mulVec b) =
        (Polynomial.aeval A (X * f.divX)).mulVec b := by
      rw [map_mul, Polynomial.aeval_X, ← mulVec_mulVec]
    rw [h1, hX, map_sub, sub_mulVec, hann, zero_sub, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
  rw [mulVec_smul, hAz, smul_neg, smul_smul, inv_neg, neg_mul, neg_smul, neg_neg,
    inv_mul_cancel₀ hc0, one_smul]

/-- The decoded status word of `wiedemannStreamOutput S u` is one of `0` (separating failure),
`1` (verified solution), or `2` (verified nonzero kernel witness). -/
theorem decodeWiedemannStatus_wiedemannStreamOutput_cases (S : SparseModPSystem)
    [Fact S.modulus.Prime] (u : Fin S.dim → ℕ) :
    decodeWiedemannStatus (wiedemannStreamOutput S u) = 0 ∨
      decodeWiedemannStatus (wiedemannStreamOutput S u) = 1 ∨
      decodeWiedemannStatus (wiedemannStreamOutput S u) = 2 := by
  rw [decodeWiedemannStatus_wiedemannStreamOutput]
  unfold wiedemannStreamStatus; dsimp only; split_ifs <;> simp

/-- Whenever `wiedemannStreamOutput S u` reports status `1`, its decoded vector solves
`S.toMatrix *ᵥ x = S.toRhs`. -/
theorem wiedemannStreamOutput_sol_of_status_eq_one (S : SparseModPSystem)
    [Fact S.modulus.Prime] (u : Fin S.dim → ℕ)
    (h1 : decodeWiedemannStatus (wiedemannStreamOutput S u) = 1) :
    S.toMatrix *ᵥ decodeWiedemannVec S (wiedemannStreamOutput S u) = S.toRhs := by
  rw [decodeWiedemannStatus_wiedemannStreamOutput] at h1
  rw [decodeWiedemannVec_wiedemannStreamOutput]
  unfold wiedemannStreamStatus at h1; dsimp only at h1
  split_ifs at h1 with hc0 hker hsol <;> first | exact hsol | omega

/-- Whenever `wiedemannStreamOutput S u` reports status `2`, its decoded vector is a nonzero
kernel witness of `S.toMatrix`. -/
theorem wiedemannStreamOutput_kernel_of_status_eq_two (S : SparseModPSystem)
    [Fact S.modulus.Prime] (u : Fin S.dim → ℕ)
    (h2 : decodeWiedemannStatus (wiedemannStreamOutput S u) = 2) :
    decodeWiedemannVec S (wiedemannStreamOutput S u) ≠ 0 ∧
      S.toMatrix *ᵥ decodeWiedemannVec S (wiedemannStreamOutput S u) = 0 := by
  rw [decodeWiedemannStatus_wiedemannStreamOutput] at h2
  rw [decodeWiedemannVec_wiedemannStreamOutput]
  unfold wiedemannStreamStatus at h2; dsimp only at h2
  split_ifs at h2 with hc0 hker hsol <;> first | exact hker | omega

/-- Whenever `S.toMatrix` is invertible and `u` is Krylov-separating for `(S.toMatrix, S.toRhs)`,
`wiedemannStreamOutput S u` reports status `1`. -/
theorem wiedemannStreamOutput_status_eq_one_of_isUnit_det (S : SparseModPSystem)
    [Fact S.modulus.Prime] (u : Fin S.dim → ℕ)
    (hdet : IsUnit S.toMatrix.det)
    (hsep : IsKrylovSeparating S.toMatrix S.toRhs (fun i => (u i : ZMod S.modulus))) :
    decodeWiedemannStatus (wiedemannStreamOutput S u) = 1 := by
  rw [decodeWiedemannStatus_wiedemannStreamOutput]
  unfold wiedemannStreamStatus wiedemannStreamVec; dsimp only
  rw [minpolySeq_eq_minpolyVec_of_isKrylovSeparating S u hsep]
  have hc0 : (minpolyVec S.toMatrix S.toRhs).coeff 0 ≠ 0 :=
    minpolyVec_coeff_zero_ne_zero_of_isUnit_det S.toMatrix S.toRhs hdet
  have hsol := aeval_divX_sol S.toMatrix S.toRhs hc0
  simp only [hc0, ↓reduceIte, hsol]

/-- Whenever `u` is Krylov-separating for `(S.toMatrix, S.toRhs)` and
`(minpolyVec S.toMatrix S.toRhs).coeff 0 = 0`, `wiedemannStreamOutput S u` reports status `2`. -/
theorem wiedemannStreamOutput_status_eq_two_of_isKrylovSeparating (S : SparseModPSystem)
    [Fact S.modulus.Prime] (u : Fin S.dim → ℕ)
    (hc0 : (minpolyVec S.toMatrix S.toRhs).coeff 0 = 0)
    (hsep : IsKrylovSeparating S.toMatrix S.toRhs (fun i => (u i : ZMod S.modulus))) :
    decodeWiedemannStatus (wiedemannStreamOutput S u) = 2 := by
  rw [decodeWiedemannStatus_wiedemannStreamOutput]
  unfold wiedemannStreamStatus wiedemannStreamVec; dsimp only
  rw [minpolySeq_eq_minpolyVec_of_isKrylovSeparating S u hsep]
  have hker := (krylov_solvable_iff S.toMatrix S.toRhs).2 hc0
  simp [hc0, hker]

private noncomputable def adaptiveKrylovVec (S : SparseModPSystem) [Fact S.modulus.Prime] :
    Fin S.dim → ZMod S.modulus :=
  let f := minpolyVec S.toMatrix S.toRhs
  let z := (Polynomial.aeval S.toMatrix f.divX).mulVec S.toRhs
  if f.coeff 0 = 0 then z else (-f.coeff 0)⁻¹ • z

private noncomputable def adaptiveKrylovStatus (S : SparseModPSystem) [Fact S.modulus.Prime] : ℕ :=
  if (minpolyVec S.toMatrix S.toRhs).coeff 0 = 0 then 2 else 1

/-- Canonical output word list `[status, deg, x_0, …, x_{n-1}, c_0, …, c_deg]` returned by
`adaptiveKrylovProgram` under `Cslib.WordRAM.ExecutesList`, with every vector entry and every
minimal-polynomial coefficient canonical `< S.modulus`. -/
noncomputable def adaptiveKrylovOutput (S : SparseModPSystem) [Fact S.modulus.Prime] : List ℕ :=
  let f := minpolyVec S.toMatrix S.toRhs
  adaptiveKrylovStatus S :: f.natDegree ::
    ((List.finRange S.dim).map (fun i => (adaptiveKrylovVec S i).val) ++
      (List.range (f.natDegree + 1)).map (fun j => (f.coeff j).val))

/-- Every vector entry and every polynomial coefficient in `adaptiveKrylovOutput S` is a canonical
residue `< S.modulus`. -/
theorem adaptiveKrylovOutput_entries_lt (S : SparseModPSystem) [Fact S.modulus.Prime] :
    (∀ i : Fin S.dim,
      (adaptiveKrylovOutput S)[i.val + 2]'(by simp [adaptiveKrylovOutput]; omega) < S.modulus) ∧
    (∀ (j : ℕ) (hj : j ≤ (minpolyVec S.toMatrix S.toRhs).natDegree),
      (adaptiveKrylovOutput S)[S.dim + j + 2]'(by simp [adaptiveKrylovOutput]; omega) <
        S.modulus) := by
  constructor
  · intro i
    simp only [adaptiveKrylovOutput, List.getElem_cons_succ]
    rw [List.getElem_append_left (by simp)]
    simp only [List.getElem_map, List.getElem_finRange]
    exact ZMod.val_lt _
  · intro j hj
    simp only [adaptiveKrylovOutput, List.getElem_cons_succ]
    rw [List.getElem_append_right (by simp)]
    simp only [List.length_map, List.length_finRange, Nat.add_sub_cancel_left,
      List.getElem_map, List.getElem_range]
    exact ZMod.val_lt _

/-- The output word list `adaptiveKrylovOutput S` has exact length
`S.dim + (minpolyVec S.toMatrix S.toRhs).natDegree + 3`. -/
theorem adaptiveKrylovOutput_length (S : SparseModPSystem) [Fact S.modulus.Prime] :
    (adaptiveKrylovOutput S).length =
      S.dim + (minpolyVec S.toMatrix S.toRhs).natDegree + 3 := by
  simp [adaptiveKrylovOutput]; omega

/-- Decodes the status word (`1` = solved, `2` = nonzero kernel witness) from an
`adaptiveKrylovProgram` output list `[status, deg, x_0, …, x_{n-1}, c_0, …, c_deg]`. -/
@[expose]
def decodeAdaptiveStatus (ws : List ℕ) : ℕ :=
  ws.getD 0 0

/-- Decodes the minimal-polynomial degree `deg` from an `adaptiveKrylovProgram` output list
`[status, deg, x_0, …, x_{n-1}, c_0, …, c_deg]`. -/
@[expose]
def decodeAdaptiveDeg (ws : List ℕ) : ℕ :=
  ws.getD 1 0

/-- Decodes the solution or kernel vector `Fin S.dim → ZMod S.modulus` from an
`adaptiveKrylovProgram` output list `[status, deg, x_0, …, x_{n-1}, c_0, …, c_deg]`. -/
@[expose]
def decodeAdaptiveVec (S : SparseModPSystem) (ws : List ℕ) : Fin S.dim → ZMod S.modulus :=
  fun i => (ws.getD (i.val + 2) 0 : ZMod S.modulus)

/-- Decodes the minimal polynomial `Polynomial (ZMod S.modulus)` from an `adaptiveKrylovProgram`
output list `[status, deg, x_0, …, x_{n-1}, c_0, …, c_deg]`. -/
@[expose]
noncomputable def decodeAdaptivePoly (S : SparseModPSystem) (ws : List ℕ) :
    Polynomial (ZMod S.modulus) :=
  ∑ k ∈ Finset.range (decodeAdaptiveDeg ws + 1),
    Polynomial.monomial k (ws.getD (S.dim + k + 2) 0 : ZMod S.modulus)

private theorem decodeAdaptiveStatus_adaptiveKrylovOutput (S : SparseModPSystem)
    [Fact S.modulus.Prime] :
    decodeAdaptiveStatus (adaptiveKrylovOutput S) = adaptiveKrylovStatus S := by
  simp [decodeAdaptiveStatus, adaptiveKrylovOutput]

private theorem decodeAdaptiveVec_adaptiveKrylovOutput (S : SparseModPSystem)
    [Fact S.modulus.Prime] :
    decodeAdaptiveVec S (adaptiveKrylovOutput S) = adaptiveKrylovVec S := by
  funext i
  have hi : i.val < ((List.finRange S.dim).map fun j => (adaptiveKrylovVec S j).val).length := by
    simp
  simp only [decodeAdaptiveVec, adaptiveKrylovOutput, List.getD_eq_getElem?_getD,
    List.getElem?_cons_succ]
  rw [List.getElem?_append_left hi, List.getElem?_map,
    List.getElem?_eq_getElem (by simp : i.val < (List.finRange S.dim).length),
    List.getElem_finRange]
  simp

/-- Decoding the degree word of `adaptiveKrylovOutput S` recovers
`(minpolyVec S.toMatrix S.toRhs).natDegree` exactly. -/
theorem decodeAdaptiveDeg_adaptiveKrylovOutput (S : SparseModPSystem) [Fact S.modulus.Prime] :
    decodeAdaptiveDeg (adaptiveKrylovOutput S) =
      (minpolyVec S.toMatrix S.toRhs).natDegree := by
  simp [decodeAdaptiveDeg, adaptiveKrylovOutput]

/-- For every `j ≤ (minpolyVec S.toMatrix S.toRhs).natDegree`, word `S.dim + j + 2` of
`adaptiveKrylovOutput S` decodes to `(minpolyVec S.toMatrix S.toRhs).coeff j`. -/
theorem adaptiveKrylovOutput_coeff (S : SparseModPSystem) [Fact S.modulus.Prime]
    (j : ℕ) (hj : j ≤ (minpolyVec S.toMatrix S.toRhs).natDegree) :
    ((adaptiveKrylovOutput S).getD (S.dim + j + 2) 0 : ZMod S.modulus) =
      (minpolyVec S.toMatrix S.toRhs).coeff j := by
  set f := minpolyVec S.toMatrix S.toRhs
  have hlen : ((List.finRange S.dim).map fun i => (adaptiveKrylovVec S i).val).length = S.dim := by
    simp
  simp only [adaptiveKrylovOutput, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left,
    List.getElem?_map, List.getElem?_eq_getElem (by simp; omega), List.getElem_range]
  simp [f]

/-- Decoding the polynomial slice of `adaptiveKrylovOutput S` recovers
`minpolyVec S.toMatrix S.toRhs` exactly (degree and all coefficients). -/
theorem decodeAdaptivePoly_adaptiveKrylovOutput (S : SparseModPSystem) [Fact S.modulus.Prime] :
    decodeAdaptivePoly S (adaptiveKrylovOutput S) = minpolyVec S.toMatrix S.toRhs := by
  set f := minpolyVec S.toMatrix S.toRhs
  unfold decodeAdaptivePoly
  rw [decodeAdaptiveDeg_adaptiveKrylovOutput S]
  conv_rhs => rw [f.as_sum_range]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [adaptiveKrylovOutput_coeff S k hk_le]

/-- The decoded status word of `adaptiveKrylovOutput S` is always `1` (solved) or `2` (nonzero
kernel witness). -/
theorem decodeAdaptiveStatus_adaptiveKrylovOutput_cases (S : SparseModPSystem)
    [Fact S.modulus.Prime] :
    decodeAdaptiveStatus (adaptiveKrylovOutput S) = 1 ∨
      decodeAdaptiveStatus (adaptiveKrylovOutput S) = 2 := by
  rw [decodeAdaptiveStatus_adaptiveKrylovOutput]
  unfold adaptiveKrylovStatus; split_ifs <;> simp

/-- `adaptiveKrylovOutput S` reports status `1` if and only if
`(minpolyVec S.toMatrix S.toRhs).coeff 0 ≠ 0`. -/
theorem decodeAdaptiveStatus_adaptiveKrylovOutput_eq_one_iff (S : SparseModPSystem)
    [Fact S.modulus.Prime] :
    decodeAdaptiveStatus (adaptiveKrylovOutput S) = 1 ↔
      (minpolyVec S.toMatrix S.toRhs).coeff 0 ≠ 0 := by
  rw [decodeAdaptiveStatus_adaptiveKrylovOutput]
  unfold adaptiveKrylovStatus; split_ifs with h <;> simp [h]

/-- `adaptiveKrylovOutput S` reports status `2` if and only if
`(minpolyVec S.toMatrix S.toRhs).coeff 0 = 0`. -/
theorem decodeAdaptiveStatus_adaptiveKrylovOutput_eq_two_iff (S : SparseModPSystem)
    [Fact S.modulus.Prime] :
    decodeAdaptiveStatus (adaptiveKrylovOutput S) = 2 ↔
      (minpolyVec S.toMatrix S.toRhs).coeff 0 = 0 := by
  rw [decodeAdaptiveStatus_adaptiveKrylovOutput]
  unfold adaptiveKrylovStatus; split_ifs with h <;> simp [h]

/-- Whenever `adaptiveKrylovOutput S` reports status `1`, its decoded vector solves
`S.toMatrix *ᵥ x = S.toRhs`. -/
theorem adaptiveKrylovOutput_sol_of_status_eq_one (S : SparseModPSystem)
    [Fact S.modulus.Prime]
    (h1 : decodeAdaptiveStatus (adaptiveKrylovOutput S) = 1) :
    S.toMatrix *ᵥ decodeAdaptiveVec S (adaptiveKrylovOutput S) = S.toRhs := by
  have hc0 : (minpolyVec S.toMatrix S.toRhs).coeff 0 ≠ 0 :=
    (decodeAdaptiveStatus_adaptiveKrylovOutput_eq_one_iff S).mp h1
  rw [decodeAdaptiveVec_adaptiveKrylovOutput]
  unfold adaptiveKrylovVec; dsimp only; simp only [hc0, ↓reduceIte]
  exact aeval_divX_sol S.toMatrix S.toRhs hc0

/-- Whenever `adaptiveKrylovOutput S` reports status `2`, its decoded vector is a nonzero kernel
witness of `S.toMatrix`. -/
theorem adaptiveKrylovOutput_kernel_of_status_eq_two (S : SparseModPSystem)
    [Fact S.modulus.Prime]
    (h2 : decodeAdaptiveStatus (adaptiveKrylovOutput S) = 2) :
    decodeAdaptiveVec S (adaptiveKrylovOutput S) ≠ 0 ∧
      S.toMatrix *ᵥ decodeAdaptiveVec S (adaptiveKrylovOutput S) = 0 := by
  have hc0 : (minpolyVec S.toMatrix S.toRhs).coeff 0 = 0 :=
    (decodeAdaptiveStatus_adaptiveKrylovOutput_eq_two_iff S).mp h2
  rw [decodeAdaptiveVec_adaptiveKrylovOutput]
  unfold adaptiveKrylovVec; dsimp only; simp only [hc0, ↓reduceIte]
  exact (krylov_solvable_iff S.toMatrix S.toRhs).2 hc0

/-- Whenever `S.toMatrix` is invertible, `adaptiveKrylovOutput S` unconditionally reports status
`1`. -/
theorem decodeAdaptiveStatus_adaptiveKrylovOutput_eq_one_of_isUnit_det
    (S : SparseModPSystem) [Fact S.modulus.Prime] (hdet : IsUnit S.toMatrix.det) :
    decodeAdaptiveStatus (adaptiveKrylovOutput S) = 1 :=
  (decodeAdaptiveStatus_adaptiveKrylovOutput_eq_one_iff S).mpr
    (minpolyVec_coeff_zero_ne_zero_of_isUnit_det S.toMatrix S.toRhs hdet)

/-- Decoded output vector `Fin S.dim → ZMod S.modulus` from `[dbase + 2 * n, dbase + 3 * n)`. -/
@[expose]
def decodeVec (S : SparseModPSystem) (y : Data 32) : Fin S.dim → ZMod S.modulus :=
  fun i => (y.mem (CSR.dbase S.dim S.rows + 2 * S.dim + i.val) : ZMod S.modulus)

/-- Decoded output polynomial `Polynomial (ZMod S.modulus)` from `[dbase + 6 * n, …]` with degree
`y.regs rDeg`. -/
@[expose]
noncomputable def decodePoly (S : SparseModPSystem) (y : Data 32) : Polynomial (ZMod S.modulus) :=
  ∑ k ∈ Finset.range (y.regs rDeg + 1),
    Polynomial.monomial k (y.mem (CSR.dbase S.dim S.rows + 6 * S.dim + k) : ZMod S.modulus)

private theorem decodeVec_eq_of_holdsVec {S : SparseModPSystem} [Fact S.modulus.Prime]
    {y : Data 32} {v : Fin S.dim → ZMod S.modulus}
    (hv : HoldsVec (CSR.dbase S.dim S.rows + 2 * S.dim) S.dim S.modulus y.mem v) :
    decodeVec S y = v := by
  ext i; simp only [decodeVec, hv i, ZMod.natCast_zmod_val]

private theorem decodePoly_eq_of_holdsPoly {S : SparseModPSystem} [Fact S.modulus.Prime]
    {y : Data 32} {f : Polynomial (ZMod S.modulus)} (hdeg : y.regs rDeg = f.natDegree)
    (hf : HoldsPoly (CSR.dbase S.dim S.rows + 6 * S.dim) f.natDegree S.modulus y.mem f) :
    decodePoly S y = f := by
  unfold decodePoly; rw [hdeg]
  conv_rhs => rw [f.as_sum_range_C_mul_X_pow]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkle : k ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [hf.2 k hkle, ZMod.natCast_zmod_val, Polynomial.C_mul_X_pow_eq_monomial]

private theorem holdsCSR_init_csrPrefix (S : SparseModPSystem) (hcan : S.IsCanonical)
    (tail : List ℕ) :
    HoldsCSR S (Data.init (csrPrefix S ++ tail) : Data 32).mem := by
  have hget : ∀ k < (csrPrefix S).length,
      (Data.init (csrPrefix S ++ tail) : Data 32).mem (k + 1) = (csrPrefix S).getD k 0 := by
    intro k hk
    rw [Data.init_mem_succ, List.getD_append _ _ _ _ hk]
  have hlen := length_csrPrefix S
  refine ⟨by rw [show (1 : ℕ) = 0 + 1 from rfl, hget 0 (by omega)]; rfl, ?_, ?_⟩
  · intro u hu
    by_cases h : 0 < S.dim
    · have h0 := CSR.init_offset (r := 32) S.dim ⟨0, h⟩ S.rows id hu
      rw [show u + 3 = (u + 2) + 1 by omega, hget (u + 2) (by omega)]
      rw [show u + 3 = (u + 2) + 1 by omega, Data.init_mem_succ] at h0
      simpa only [csrPrefix, CSR.encode, id_eq, List.getD_cons_succ] using h0
    · have hdim : S.dim = 0 := by omega
      have hu0 : u = 0 := by omega
      subst hu0
      rw [show (0 + 3 : ℕ) = 2 + 1 from rfl, hget 2 (by omega)]
      simp [csrPrefix, CSR.offset]
  · intro u i hi
    have hpos : 0 < S.dim := Nat.pos_of_ne_zero fun h0 => Fin.elim0 (h0 ▸ u)
    have hltm := CSR.offset_add_lt_m S.dim S.rows u hi
    have ht := CSR.init_target (r := 32) S.dim ⟨0, hpos⟩ S.rows id u hi
    have hw := CSR.init_weight (r := 32) S.dim ⟨0, hpos⟩ S.rows id u hi
    have hlt_val : (S.rows u)[i].snd < S.modulus := hcan.1 u (S.rows u)[i] (List.getElem_mem hi)
    constructor
    · rw [show 2 * (CSR.offset S.dim S.rows u.val + i) + S.dim + 4 =
        (2 * (CSR.offset S.dim S.rows u.val + i) + S.dim + 3) + 1 by omega,
        hget _ (by omega)]
      rw [show 2 * (CSR.offset S.dim S.rows u.val + i) + S.dim + 4 =
        (2 * (CSR.offset S.dim S.rows u.val + i) + S.dim + 3) + 1 by omega,
        Data.init_mem_succ] at ht
      simpa only [csrPrefix, CSR.encode, id_eq, List.getD_cons_succ] using ht
    · rw [show 2 * (CSR.offset S.dim S.rows u.val + i) + S.dim + 5 =
        (2 * (CSR.offset S.dim S.rows u.val + i) + S.dim + 4) + 1 by omega,
        hget _ (by omega), Nat.mod_eq_of_lt hlt_val]
      rw [show 2 * (CSR.offset S.dim S.rows u.val + i) + S.dim + 5 =
        (2 * (CSR.offset S.dim S.rows u.val + i) + S.dim + 4) + 1 by omega,
        Data.init_mem_succ] at hw
      simpa only [csrPrefix, CSR.encode, id_eq, List.getD_cons_succ] using hw

private theorem holdsCSR_init_adaptive (S : SparseModPSystem) (hcan : S.IsCanonical) :
    HoldsCSR S (Data.init (encodeAdaptiveInput S) : Data 32).mem := by
  rw [encodeAdaptiveInput_eq_append]
  exact holdsCSR_init_csrPrefix S hcan _

private theorem holdsCSR_init_wiedemann (S : SparseModPSystem) (u : Fin S.dim → ℕ)
    (hcan : S.IsCanonical) :
    HoldsCSR S (Data.init (encodeWiedemannInput S u) : Data 32).mem := by
  rw [encodeWiedemannInput, encodeAdaptiveInput_eq_append, List.append_assoc]
  exact holdsCSR_init_csrPrefix S hcan _

private theorem mem_two_init_adaptive (S : SparseModPSystem) :
    (Data.init (encodeAdaptiveInput S) : Data 32).mem 2 = S.modulus := rfl

private theorem mem_two_init_wiedemann (S : SparseModPSystem) (u : Fin S.dim → ℕ) :
    (Data.init (encodeWiedemannInput S u) : Data 32).mem 2 = S.modulus := rfl

private theorem holdsVec_rhs_init_adaptive (S : SparseModPSystem) (hcan : S.IsCanonical) :
    HoldsVec (CSR.dbase S.dim S.rows) S.dim S.modulus
      (Data.init (encodeAdaptiveInput S) : Data 32).mem S.toRhs := by
  intro i
  rw [encodeAdaptiveInput_eq_append,
    show CSR.dbase S.dim S.rows + i.val = (S.dim + 2 * CSR.m S.dim S.rows + 3 + i.val) + 1 by
      unfold CSR.dbase; omega,
    Data.init_mem_succ, List.getD_append_right _ _ _ _ (by rw [length_csrPrefix]; omega),
    length_csrPrefix, Nat.add_sub_cancel_left,
    List.getD_eq_getElem _ _ (by simp [i.isLt])]
  simp only [List.getElem_map, List.getElem_finRange, SparseModPSystem.toRhs,
    ZMod.val_natCast, Nat.mod_eq_of_lt (hcan.2 i)]; rfl

private theorem holdsVec_rhs_init_wiedemann (S : SparseModPSystem) (u : Fin S.dim → ℕ)
    (hcan : S.IsCanonical) :
    HoldsVec (CSR.dbase S.dim S.rows) S.dim S.modulus
      (Data.init (encodeWiedemannInput S u) : Data 32).mem S.toRhs := by
  intro i
  rw [encodeWiedemannInput,
    show CSR.dbase S.dim S.rows + i.val = (S.dim + 2 * CSR.m S.dim S.rows + 3 + i.val) + 1 by
      unfold CSR.dbase; omega,
    Data.init_mem_succ, List.getD_append _ _ _ _ (by rw [encodeAdaptiveInput_length]; omega)]
  have h := holdsVec_rhs_init_adaptive S hcan i
  rw [show CSR.dbase S.dim S.rows + i.val = (S.dim + 2 * CSR.m S.dim S.rows + 3 + i.val) + 1 by
      unfold CSR.dbase; omega, Data.init_mem_succ] at h
  exact h

private theorem holdsVec_u_init_wiedemann (S : SparseModPSystem) (u : Fin S.dim → ℕ)
    (hu_lt : ∀ i : Fin S.dim, u i < S.modulus) :
    HoldsVec (CSR.dbase S.dim S.rows + S.dim) S.dim S.modulus
      (Data.init (encodeWiedemannInput S u) : Data 32).mem (fun i => (u i : ZMod S.modulus)) := by
  intro i
  rw [encodeWiedemannInput,
    show CSR.dbase S.dim S.rows + S.dim + i.val =
      (2 * S.dim + 2 * CSR.m S.dim S.rows + 3 + i.val) + 1 by unfold CSR.dbase; omega,
    Data.init_mem_succ, List.getD_append_right _ _ _ _ (by rw [encodeAdaptiveInput_length]; omega),
    encodeAdaptiveInput_length, Nat.add_sub_cancel_left,
    List.getD_eq_getElem _ _ (by simp [i.isLt])]
  simp only [List.getElem_map, List.getElem_finRange, ZMod.val_natCast,
    Nat.mod_eq_of_lt (hu_lt i)]; rfl

/-! ## Callee Bank Embeddings (`Fin k → Fin 32` at offset `11`) and Compact Call Wrappers -/

private def embed11 {k : ℕ} (hk : k ≤ 21) : Fin k → Fin 32 :=
  fun i => ⟨11 + i.val, by omega⟩

private theorem embed11_injective {k : ℕ} (hk : k ≤ 21) : (embed11 hk).Injective := by
  intro i j h; have hv : 11 + i.val = 11 + j.val := (by simpa [embed11] using congr_arg Fin.val h)
  exact Fin.ext (by omega)

private theorem embed11_ne_low {k : ℕ} (hk : k ≤ 21) {i : Fin 32} (hi : i.val < 11) (j : Fin k) :
    embed11 hk j ≠ i := by
  intro h; have hv : 11 + j.val = i.val := (by simpa [embed11] using congr_arg Fin.val h); omega

private theorem c11 {k : ℕ} {hk : k ≤ 21} {x : Data 32} {j : Fin k} {v : ℕ} (i : Fin 32)
    (h : x.regs i = v) (hij : embed11 hk j = i := by decide) :
    (x.comap (embed11 hk)).regs j = v := by
  simpa only [Data.comap, Function.comp_apply, hij] using h

private theorem call11 {k w t : ℕ} (hk : k ≤ 21) {c : Code .standard k} {x : Data 32}
    {Q : Data k → Prop} (h : ∃ y, ExecWithin w c (x.comap (embed11 hk)) y t ∧ Q y) :
    ∃ y, ExecWithin w (c.rename (embed11 hk)) x y t ∧ Q (y.comap (embed11 hk)) ∧
      (∀ i : Fin 32, i.val < 11 → y.regs i = x.regs i) := by
  obtain ⟨y, he, hQ, hfr⟩ := ExecWithin.rename_post (embed11_injective hk) h
  exact ⟨y, he, hQ, fun i hi => hfr i (embed11_ne_low hk hi)⟩

private theorem callSpmv {w inBase outBase : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    {v : Fin S.dim → ZMod S.modulus} (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hdb : Fits w (CSR.dbase S.dim S.rows))
    (hin : Fits w (inBase + S.dim)) (hout : Fits w (outBase + S.dim))
    (hcsr_d : CSR.dbase S.dim S.rows ≤ outBase)
    (hio : outBase + S.dim ≤ inBase ∨ inBase + S.dim ≤ outBase)
    {x : Data 32} (hcsr : HoldsCSR S x.mem) (hv : HoldsVec inBase S.dim S.modulus x.mem v)
    (r11 : x.regs 11 = S.dim) (r12 : x.regs 12 = S.modulus)
    (r13 : x.regs 13 = inBase) (r14 : x.regs 14 = outBase) :
    ∃ y, ExecWithin w (spmvCode.rename (embed11 (by decide))) x y
        (13 * CSR.m S.dim S.rows + 10 * S.dim + 9) ∧
      HoldsVec outBase S.dim S.modulus y.mem (S.toMatrix *ᵥ v) ∧
      Modifies (Block.mk outBase S.dim).footprint x.mem y.mem ∧
      (∀ i : Fin 32, i.val < 11 → y.regs i = x.regs i) := by
  obtain ⟨y, he, ⟨hv', hm', -, -, -, -⟩, hfr⟩ := call11 (by decide : 14 ≤ 21)
    (spmvCode_exec S hmod hdb hin hout hcsr_d hio (x.comap _) r11 r12 r13 r14 hcsr hv)
  exact ⟨y, he, hv', hm', hfr⟩

private theorem callVecCopy {w len srcBase dstBase : ℕ}
    (hf1 : Fits w 1) (hs : Fits w (srcBase + len)) (hd : Fits w (dstBase + len))
    (hdisj : dstBase + len ≤ srcBase ∨ srcBase + len ≤ dstBase)
    {x : Data 32} (r11 : x.regs 11 = len) (r12 : x.regs 12 = srcBase) (r13 : x.regs 13 = dstBase) :
    ∃ y, ExecWithin w (vecCopyCode.rename (embed11 (by decide))) x y (6 * len + 4) ∧
      (∀ i < len, y.mem (dstBase + i) = x.mem (srcBase + i)) ∧
      Modifies (Block.mk dstBase len).footprint x.mem y.mem ∧
      (∀ i : Fin 32, i.val < 11 → y.regs i = x.regs i) := by
  obtain ⟨y, he, ⟨hc, hm⟩, hfr⟩ := call11 (by decide : 6 ≤ 21)
    (vecCopyCode_exec hf1 hs hd hdisj (x.comap _) r11 r12 r13)
  exact ⟨y, he, hc, hm, hfr⟩

private theorem callFindNonzero {w n aBase : ℕ} (hf1 : Fits w 1) (ha : Fits w (aBase + n))
    {x : Data 32} (r11 : x.regs 11 = n) (r12 : x.regs 12 = aBase) :
    ∃ y, ExecWithin w (findNonzeroCode.rename (embed11 (by decide))) x y (7 * n + 6) ∧
      y.regs 13 ≤ n ∧ (∀ j < y.regs 13, x.mem (aBase + j) = 0) ∧
      (y.regs 13 < n → x.mem (aBase + y.regs 13) ≠ 0) ∧
      y.mem = x.mem ∧ (∀ i : Fin 32, i.val < 11 → y.regs i = x.regs i) := by
  obtain ⟨y, he, ⟨hl, hz, hnz, hm⟩, hfr⟩ := call11 (by decide : 8 ≤ 21)
    (findNonzeroCode_exec hf1 ha (x.comap _) r11 r12)
  exact ⟨y, he, hl, hz, hnz, hm, hfr⟩

private theorem callDotProd {w n p uBase vBase : ℕ} [Fact p.Prime] {u v : Fin n → ZMod p}
    (hmod : Fits w (p * p + p + 4)) (hu_fit : Fits w (uBase + n)) (hv_fit : Fits w (vBase + n))
    {x : Data 32} (hu : HoldsVec uBase n p x.mem u) (hv : HoldsVec vBase n p x.mem v)
    (r11 : x.regs 11 = n) (r12 : x.regs 12 = p)
    (r13 : x.regs 13 = uBase) (r14 : x.regs 14 = vBase) :
    ∃ y, ExecWithin w (dotProdCode.rename (embed11 (by decide))) x y (9 * n + 5) ∧
      y.regs 15 = (u ⬝ᵥ v).val ∧ y.mem = x.mem ∧
      (∀ i : Fin 32, i.val < 11 → y.regs i = x.regs i) := by
  obtain ⟨y, he, ⟨hd, hm⟩, hfr⟩ := call11 (by decide : 9 ≤ 21)
    (dotProdCode_exec hmod hu_fit hv_fit (x.comap _) r11 r12 r13 r14 hu hv)
  exact ⟨y, he, hd, hm, hfr⟩

private theorem callVecZero {w len dstBase : ℕ} (hf1 : Fits w 1) (hd : Fits w (dstBase + len))
    {x : Data 32} (r11 : x.regs 11 = len) (r12 : x.regs 12 = dstBase) :
    ∃ y, ExecWithin w (vecZeroCode.rename (embed11 (by decide))) x y (4 * len + 5) ∧
      (∀ i < len, y.mem (dstBase + i) = 0) ∧
      Modifies (Block.mk dstBase len).footprint x.mem y.mem ∧
      (∀ i : Fin 32, i.val < 11 → y.regs i = x.regs i) := by
  obtain ⟨y, he, ⟨hz, hm⟩, hfr⟩ := call11 (by decide : 5 ≤ 21)
    (vecZeroCode_exec hf1 hd (x.comap _) r11 r12)
  exact ⟨y, he, hz, hm, hfr⟩

private theorem callVecEq {w n aBase bBase : ℕ} (hf1 : Fits w 1)
    (ha : Fits w (aBase + n)) (hb : Fits w (bBase + n)) {x : Data 32}
    (r11 : x.regs 11 = n) (r12 : x.regs 12 = aBase) (r13 : x.regs 13 = bBase) :
    ∃ y, ExecWithin w (vecEqCode.rename (embed11 (by decide))) x y (9 * n + 5) ∧
      (y.regs 14 = 1 ↔ ∀ i < n, x.mem (aBase + i) = x.mem (bBase + i)) ∧
      y.regs 14 ≤ 1 ∧ y.mem = x.mem ∧
      (∀ i : Fin 32, i.val < 11 → y.regs i = x.regs i) := by
  obtain ⟨y, he, ⟨hiff, hle, hm⟩, hfr⟩ := call11 (by decide : 9 ≤ 21)
    (vecEqCode_exec hf1 ha hb (x.comap _) r11 r12 r13)
  exact ⟨y, he, hiff, hle, hm, hfr⟩

private theorem callModInv {w p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0)
    (hmod : Fits w (p * p + p + 4)) {x : Data 32}
    (r11 : x.regs 11 = a.val) (r12 : x.regs 12 = p) :
    ∃ y, ExecWithin w (modInvCode.rename (embed11 (by decide))) x y (9 * Nat.log 2 p + 16) ∧
      y.regs 13 = a⁻¹.val ∧ y.mem = x.mem ∧
      (∀ i : Fin 32, i.val < 11 → y.regs i = x.regs i) := by
  obtain ⟨y, he, ⟨hi, -, hm⟩, hfr⟩ := call11 (by decide : 7 ≤ 21)
    (modInvCode_exec ha hmod (x.comap _) r11 r12)
  exact ⟨y, he, hi, hm, hfr⟩

private theorem callVecScale {w len p dstBase : ℕ} [Fact p.Prime] {c : ZMod p}
    {v : Fin len → ZMod p} (hmod : Fits w (p * p + p + 4)) (hd : Fits w (dstBase + len))
    {x : Data 32} (hv : HoldsVec dstBase len p x.mem v) (r11 : x.regs 11 = len)
    (r12 : x.regs 12 = p) (r13 : x.regs 13 = c.val) (r14 : x.regs 14 = dstBase) :
    ∃ y, ExecWithin w (vecScaleCode.rename (embed11 (by decide))) x y (7 * len + 4) ∧
      HoldsVec dstBase len p y.mem (c • v) ∧
      Modifies (Block.mk dstBase len).footprint x.mem y.mem ∧
      (∀ i : Fin 32, i.val < 11 → y.regs i = x.regs i) := by
  obtain ⟨y, he, ⟨hv', hm⟩, hfr⟩ := call11 (by decide : 8 ≤ 21)
    (vecScaleCode_exec hmod hd (x.comap _) r11 r12 r13 r14 hv)
  exact ⟨y, he, hv', hm, hfr⟩

private theorem callBM {w M p seqBase cBase bBase tBase : ℕ} [Fact p.Prime]
    {s : ℕ → ZMod p} {h : Polynomial (ZMod p)} (hmon : h.Monic)
    (hmin : ∀ g : Polynomial (ZMod p), AnnihilatesSeq s g ↔ h ∣ g) (hdegM : h.natDegree ≤ M)
    (hmod : Fits w (p * p + p + 4)) (ht_fit : Fits w (tBase + M + 2))
    (hseq_c : seqBase + 2 * M ≤ cBase) (hc_b : cBase + M + 1 ≤ bBase)
    (hb_t : bBase + M + 1 ≤ tBase)
    {x : Data 32} (hseq : HoldsSeq seqBase (2 * M) p x.mem s)
    (r11 : x.regs 11 = M) (r12 : x.regs 12 = p) (r13 : x.regs 13 = seqBase)
    (r14 : x.regs 14 = cBase) (r15 : x.regs 15 = bBase) (r16 : x.regs 16 = tBase) :
    ∃ y, ExecWithin w (berlekampMasseyCode.rename (embed11 (by decide))) x y
        ((31 * h.natDegree + 24) * M + h.natDegree * (9 * Nat.log 2 p + 71) + 24) ∧
      y.regs 17 = h.natDegree ∧ HoldsPoly cBase h.natDegree p y.mem (revPoly h.natDegree h) ∧
      Modifies (Block.mk cBase (tBase + M + 1 - cBase)).footprint x.mem y.mem ∧
      (∀ i : Fin 32, i.val < 11 → y.regs i = x.regs i) := by
  obtain ⟨y, he, ⟨hL, hC, hm⟩, hfr⟩ := call11 (by decide : 21 ≤ 21)
    (berlekampMasseyCode_exec hmon hmin hdegM hmod (ht_fit.of_le (by omega))
      (ht_fit.of_le (by omega)) (ht_fit.of_le (by omega)) ht_fit
      (Or.inl hc_b) (Or.inl (by omega)) (Or.inl hb_t)
      (Or.inl hseq_c) (Or.inl (by omega)) (Or.inl (by omega)) (x := x.comap _)
      hseq r11 r12 r13 r14 r15 r16)
  exact ⟨y, he, hL, hC, modifies_subset (Finset.union_subset (block_subset_of_le le_rfl (by omega))
    (Finset.union_subset (block_subset_of_le (by omega) (by omega))
      (block_subset_of_le (by omega) (by omega)))) hm, hfr⟩

private theorem vecEq_of_holdsVec {n p aBase bBase r : ℕ} [Fact p.Prime] {mem : ℕ → ℕ}
    {u v : Fin n → ZMod p} (hu : HoldsVec aBase n p mem u) (hv : HoldsVec bBase n p mem v)
    (hiff : r = 1 ↔ ∀ i < n, mem (aBase + i) = mem (bBase + i)) (hle : r ≤ 1) :
    (r = 1 ↔ u = v) ∧ r = if u = v then 1 else 0 := by
  have heq : r = 1 ↔ u = v := hiff.trans
    ⟨fun h => funext fun i => ZMod.val_injective p (hu i ▸ hv i ▸ h i.val i.isLt),
     fun h i hi => by rw [hu ⟨i, hi⟩, hv ⟨i, hi⟩, h]⟩
  refine ⟨heq, ?_⟩
  by_cases huv : u = v
  · simp [huv, heq.mpr huv]
  · simp only [huv, ↓reduceIte]
    have hne : r ≠ 1 := fun h1 => huv (heq.mp h1)
    omega

private theorem holdsVec_eq_zero_iff_findNonzero {n p base idx : ℕ} [Fact p.Prime] {mem : ℕ → ℕ}
    {v : Fin n → ZMod p} (hv : HoldsVec base n p mem v) (hle : idx ≤ n)
    (hz : ∀ j < idx, mem (base + j) = 0) (hnz : idx < n → mem (base + idx) ≠ 0) :
    (idx = n → v = 0) ∧ (idx < n → v ≠ 0) :=
  ⟨fun h => funext fun i => (ZMod.val_eq_zero _).mp (hv i ▸ hz i.val (h ▸ i.isLt)),
   fun h hv0 => hnz h (by rw [hv ⟨idx, h⟩, hv0]; simp)⟩

/-! ## Reversed Horner Evaluator (`hornerRevCode`) -/

private def hornerRevBody : Code .standard 32 :=
  let rMod : Fin 32 := 2; let rN : Fin 32 := 3; let rIn : Fin 32 := 4
  let rOut : Fin 32 := 5; let rTmp : Fin 32 := 6; let rC : Fin 32 := 7
  let rJ : Fin 32 := 9; let rOne : Fin 32 := 10
  let rS0 : Fin 32 := 11; let rS1 : Fin 32 := 12; let rS2 : Fin 32 := 13
  let rS3 : Fin 32 := 14; let rS4 : Fin 32 := 15; let rS5 : Fin 32 := 16
  ram[
    rS0 ← rN; rS1 ← rMod; rS2 ← rOut; rS3 ← rTmp;
    ⟪spmvCode.rename (embed11 (by decide))⟫;
    rS0 ← rN; rS1 ← rMod; rS2 ← rC + rJ; rS2 ← *rS2; rS3 ← rTmp; rS4 ← rIn; rS5 ← rOut;
    ⟪vecAxpyCode.rename (embed11 (by decide))⟫;
    rJ ← rJ + rOne
  ]

private def hornerRevCode : Code .standard 32 :=
  let rN : Fin 32 := 3; let rIn : Fin 32 := 4; let rOut : Fin 32 := 5
  let rK : Fin 32 := 8; let rJ : Fin 32 := 9; let rOne : Fin 32 := 10
  let rS0 : Fin 32 := 11; let rS1 : Fin 32 := 12; let rS2 : Fin 32 := 13
  ram[
    rS0 ← rN; rS1 ← rIn; rS2 ← rOut;
    ⟪vecCopyCode.rename (embed11 (by decide))⟫;
    rOne ← #1; rJ ← #1; rK ← rK + rOne;
    while rJ < rK do [ ⟪hornerRevBody⟫ ]
  ]

private theorem revPoly_step {K : Type*} [Field K] (C : K[X]) (j : ℕ) :
    revPoly (j + 1) C = X * revPoly j C + Polynomial.C (C.coeff (j + 1)) := by
  ext k; rw [revPoly_coeff, Polynomial.coeff_add, Polynomial.coeff_C]
  cases k with
  | zero => simp
  | succ k' =>
    rw [Polynomial.coeff_X_mul]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero, revPoly_coeff]
    by_cases hk : k' ≤ j
    · have hk1 : k' + 1 ≤ j + 1 := by omega
      simp [hk, hk1, show j + 1 - (k' + 1) = j - k' by omega]
    · have hk1 : ¬ k' + 1 ≤ j + 1 := by omega
      simp [hk, hk1]

private theorem revPoly_divX {K : Type*} [Field K] {L : ℕ} (hL : 1 ≤ L) (C : K[X]) :
    (revPoly L C).divX = revPoly (L - 1) C := by
  ext k; rw [Polynomial.coeff_divX, revPoly_coeff, revPoly_coeff]
  by_cases hk : k ≤ L - 1
  · have hk1 : k + 1 ≤ L := by omega
    simp [hk, hk1, show L - (k + 1) = L - 1 - k by omega]
  · have hk1 : ¬ k + 1 ≤ L := by omega
    simp [hk, hk1]

private theorem hornerRevCode_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    {inBase outBase tmpBase cBase K : ℕ} {v₀ : Fin S.dim → ZMod S.modulus}
    {C : Polynomial (ZMod S.modulus)} (hC0 : C.coeff 0 = 1)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hdbase : Fits w (CSR.dbase S.dim S.rows))
    (hin_fit : Fits w (inBase + S.dim)) (hout_fit : Fits w (outBase + S.dim))
    (htmp_fit : Fits w (tmpBase + S.dim)) (hc_fit : Fits w (cBase + K + 1))
    (hK_fit : Fits w (K + 1)) (hdisj_out_csr : CSR.dbase S.dim S.rows ≤ outBase)
    (hdisj_tmp_csr : CSR.dbase S.dim S.rows ≤ tmpBase)
    (hdisj_in_out : outBase + S.dim ≤ inBase ∨ inBase + S.dim ≤ outBase)
    (hdisj_in_tmp : tmpBase + S.dim ≤ inBase ∨ inBase + S.dim ≤ tmpBase)
    (hdisj_out_tmp : outBase + S.dim ≤ tmpBase ∨ tmpBase + S.dim ≤ outBase)
    (hdisj_c_out : outBase + S.dim ≤ cBase ∨ cBase + K + 1 ≤ outBase)
    (hdisj_c_tmp : tmpBase + S.dim ≤ cBase ∨ cBase + K + 1 ≤ tmpBase)
    {x : Data 32} (hcsr : HoldsCSR S x.mem) (hv₀ : HoldsVec inBase S.dim S.modulus x.mem v₀)
    (hC : ∀ j ≤ K, x.mem (cBase + j) = (C.coeff j).val)
    (hp : x.regs 2 = S.modulus) (hn : x.regs 3 = S.dim) (hin : x.regs 4 = inBase)
    (hout : x.regs 5 = outBase) (htmp : x.regs 6 = tmpBase) (hc : x.regs 7 = cBase)
    (hK : x.regs 8 = K) :
    ∃ y, ExecWithin w hornerRevCode x y
        (K * (13 * CSR.m S.dim S.rows + 21 * S.dim + 27) + 6 * S.dim + 12) ∧
      HoldsVec outBase S.dim S.modulus y.mem
        ((Polynomial.aeval S.toMatrix (revPoly K C)).mulVec v₀) ∧
      Modifies ((Block.mk outBase S.dim).footprint ∪
        (Block.mk tmpBase S.dim).footprint) x.mem y.mem ∧
      y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 2 = S.modulus ∧
      y.regs 3 = S.dim ∧ y.regs 4 = inBase := by
  have hfit_1 : Fits w 1 := hmod.of_le (by nlinarith)
  let F : Finset ℕ := (Block.mk outBase S.dim).footprint ∪ (Block.mk tmpBase S.dim).footprint
  have hF_csr : ∀ a ∈ F, CSR.dbase S.dim S.rows ≤ a := fun a ha => by
    simp only [F, Finset.mem_union, Block.mem_footprint, Block.Owns] at ha
    rcases ha with h1 | h2 <;> omega
  have hF_in : ∀ a ∈ F, a < inBase ∨ inBase + S.dim ≤ a := fun a ha => by
    simp only [F, Finset.mem_union, Block.mem_footprint, Block.Owns] at ha
    rcases ha with h1 | h2 <;> omega
  have hF_c : ∀ a ∈ F, a < cBase ∨ cBase + K + 1 ≤ a := fun a ha => by
    simp only [F, Finset.mem_union, Block.mem_footprint, Block.Owns] at ha
    rcases ha with h1 | h2 <;> omega
  wram_exec * [hornerRevCode]
  wram_call (callVecCopy hfit_1 hin_fit hout_fit hdisj_in_out
    (by wram_simp) (by wram_simp) (by wram_simp)) with z0 ⟨hcop, hmod0, hfr0⟩
  wram_simp at hcop hmod0
  wram_exec *
  let P (j : ℕ) (z : Data 32) : Prop :=
    1 ≤ j ∧ j ≤ K + 1 ∧
    z.regs 0 = x.regs 0 ∧ z.regs 1 = x.regs 1 ∧ z.regs 2 = S.modulus ∧ z.regs 3 = S.dim ∧
    z.regs 4 = inBase ∧ z.regs 5 = outBase ∧ z.regs 6 = tmpBase ∧ z.regs 7 = cBase ∧
    z.regs 8 = K + 1 ∧ z.regs 10 = 1 ∧
    HoldsVec outBase S.dim S.modulus z.mem
      ((Polynomial.aeval S.toMatrix (revPoly (j - 1) C)).mulVec v₀) ∧
    Modifies F x.mem z.mem
  refine WP.of_spec (ExecWithin.loop_count (N := K + 1)
    (T := 13 * CSR.m S.dim S.rows + 21 * S.dim + 25) P
    (fun _ hz => hz.2.2.2.2.2.2.2.2.2.2.1) ?_ ?_ ?_) ?_
  · rintro z ⟨hj_lo, hj_hi, h0, h1, h2, h3, h4, h5, h6, h7, h8, h10, hv_out, hzm⟩ hj_lt
    set j := z.regs 9 with hj
    have hj_le_K : j ≤ K := by omega
    have hcsr_z : HoldsCSR S z.mem := holdsCSR_frame hcsr hF_csr hzm
    have hvin_z : HoldsVec inBase S.dim S.modulus z.mem v₀ := holdsVec_frame hv₀ hF_in hzm
    wram_exec * [hornerRevBody]
    wram_call (callSpmv S hmod hdbase hout_fit htmp_fit hdisj_tmp_csr hdisj_out_tmp.symm
      hcsr_z hv_out (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp))
      with z1 ⟨hv_tmp, hmod1, hfr1⟩
    wram_simp at hv_tmp hmod1
    have hfit_cj : Fits w (cBase + j) := hc_fit.of_le (by omega)
    have hcj_val : z1.mem (cBase + j) = (C.coeff j).val := by
      rw [hmod1 _ (block_not_mem (by omega)), hzm _ fun hm => by have := hF_c _ hm; omega,
        hC j hj_le_K]
    have hvin_z1 := holdsVec_frame hvin_z (hdisj_in_tmp.elim block_disj_left block_disj_right) hmod1
    wram_exec * [hj.symm, hcj_val]
    let tmpV : ℕ → ZMod S.modulus := fun i =>
      if hi : i < S.dim then
        (S.toMatrix *ᵥ ((Polynomial.aeval S.toMatrix (revPoly (j - 1) C)).mulVec v₀)) ⟨i, hi⟩
      else 0
    let inV : ℕ → ZMod S.modulus := fun i => if hi : i < S.dim then v₀ ⟨i, hi⟩ else 0
    wram_call (call11 (by decide : 10 ≤ 21) (vecAxpyCode_exec (c := C.coeff j)
      (srcVals := tmpV) (bVals := inV) hmod htmp_fit hin_fit hout_fit (Or.inr hdisj_out_tmp)
      hdisj_in_out _ (c11 11 (by wram_simp)) (c11 12 (by wram_simp)) (c11 13 (by wram_simp))
      (c11 14 (by wram_simp)) (c11 15 (by wram_simp)) (c11 16 (by wram_simp))
      (fun i hi => by dsimp only [Data.comap]; wram_simp; simp [tmpV, hi, hv_tmp ⟨i, hi⟩])
      (fun i hi => by dsimp only [Data.comap]; wram_simp; simp [inV, hi, hvin_z1 ⟨i, hi⟩])))
      with z2 ⟨⟨haxpy, hmod2⟩, hfr2⟩
    wram_simp at haxpy hmod2
    have hfit_j1 : Fits w (j + 1) := hK_fit.of_le (by omega)
    wram_exec *
    refine ⟨?_, by wram_simp [hj]⟩
    dsimp only [P]
    wram_simp *
    refine ⟨by omega, fun i => ?_,
      modifies_trans_self (modifies_trans_self hzm
        (modifies_subset Finset.subset_union_right hmod1))
        (modifies_subset Finset.subset_union_left hmod2)⟩
    rw [haxpy i.val i.isLt]
    dsimp only [tmpV, inV]
    simp only [i.isLt, ↓reduceDIte, Fin.eta]
    have hj' : j = (j - 1) + 1 := by omega
    conv_rhs => rw [hj', revPoly_step C (j - 1), ← hj']
    congr 1
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, add_mulVec, ← mulVec_mulVec,
      Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
    rfl
  · wram_simp
  · dsimp only [P]
    wram_simp *
    refine ⟨fun i => ?_, modifies_subset Finset.subset_union_left hmod0⟩
    rw [hcop i.val i.isLt, hv₀ i]
    have hr0 : revPoly 0 C = 1 := by
      ext k
      rw [revPoly_coeff]
      cases k with
      | zero => simp [hC0]
      | succ _ => simp [Polynomial.coeff_one]
    simp [hr0]
  · rintro z ⟨⟨-, -, h0, h1, h2, h3, h4, -, -, -, -, -, hv_out, hzm⟩, -⟩
    rw [show K + 1 - 1 = K by omega] at hv_out
    refine ⟨?_, hv_out, hzm, h0, h1, h2, h3, h4⟩
    wram_simp
    have h27 : 13 * CSR.m S.dim S.rows + 21 * S.dim + 25 + 2 =
        13 * CSR.m S.dim S.rows + 21 * S.dim + 27 := by omega
    rw [h27]
    omega

/-! ## Headline 3: Two-Pass Streaming Wiedemann (`O(n + m)` Space) -/

private def wiedemannPass1Body : Code .standard 32 :=
  let rP : Fin 32 := 2; let rN : Fin 32 := 3; let rU : Fin 32 := 5
  let rSeq : Fin 32 := 6; let rV : Fin 32 := 7; let rW : Fin 32 := 8; let rK : Fin 32 := 9
  let rS0 : Fin 32 := 11; let rS1 : Fin 32 := 12; let rS2 : Fin 32 := 13
  let rS3 : Fin 32 := 14; let rS4 : Fin 32 := 15
  ram[
    rS0 ← rN; rS1 ← rP; rS2 ← rV; rS3 ← rW;
    ⟪spmvCode.rename (embed11 (by decide))⟫;
    rS0 ← rV; rV ← rW; rW ← rS0; rS0 ← rN; rS1 ← rP; rS2 ← rU; rS3 ← rV;
    ⟪dotProdCode.rename (embed11 (by decide))⟫;
    rS0 ← rSeq + rK; *rS0 ← rS4; rS0 ← #1; rK ← rK + rS0
  ]

private def wiedemannPostBMScale : Code .standard 32 :=
  let rP : Fin 32 := 2; let rN : Fin 32 := 3; let rX : Fin 32 := 6
  let rS0 : Fin 32 := 11; let rS1 : Fin 32 := 12; let rS3 : Fin 32 := 14
  ram[
    rS0 ← rP - rS0; rS1 ← rP; ⟪modInvCode.rename (embed11 (by decide))⟫;
    rS0 ← rN; rS1 ← rP; rS3 ← rX; ⟪vecScaleCode.rename (embed11 (by decide))⟫
  ]

private def wiedemannPostBMVerify : Code .standard 32 :=
  let rP : Fin 32 := 2; let rN : Fin 32 := 3; let rDbase : Fin 32 := 4
  let rX : Fin 32 := 6; let rV : Fin 32 := 7
  let rS0 : Fin 32 := 11; let rS1 : Fin 32 := 12; let rS2 : Fin 32 := 13; let rS3 : Fin 32 := 14
  ram[
    rS0 ← rN; rS1 ← rP; rS2 ← rX; rS3 ← rV; ⟪spmvCode.rename (embed11 (by decide))⟫;
    rS0 ← rN; rS1 ← rV; rS2 ← rDbase; ⟪vecEqCode.rename (embed11 (by decide))⟫; rStatus ← rS3
  ]

private def wiedemannPostBMKernelVerify : Code .standard 32 :=
  let rP : Fin 32 := 2; let rN : Fin 32 := 3; let rX : Fin 32 := 6; let rV : Fin 32 := 7
  let rS0 : Fin 32 := 11; let rS1 : Fin 32 := 12; let rS2 : Fin 32 := 13; let rS3 : Fin 32 := 14
  ram[
    rS0 ← rN; rS1 ← rX; ⟪findNonzeroCode.rename (embed11 (by decide))⟫;
    if rS2 < rN then [
      rS0 ← rN; rS1 ← rP; rS2 ← rX; rS3 ← rV; ⟪spmvCode.rename (embed11 (by decide))⟫;
      rS0 ← rN; rS1 ← rV; ⟪findNonzeroCode.rename (embed11 (by decide))⟫;
      if rS2 = rN then [ rStatus ← #2 ] else [ rStatus ← #0 ]
    ] else [ rStatus ← #0 ]
  ]

private def wiedemannPostBMNz : Code .standard 32 :=
  ram[ ⟪wiedemannPostBMScale⟫; ⟪wiedemannPostBMVerify⟫ ]

private def wiedemannPostBM : Code .standard 32 :=
  let rP : Fin 32 := 2; let rN : Fin 32 := 3; let rDbase : Fin 32 := 4
  let rU : Fin 32 := 5; let rX : Fin 32 := 6; let rV : Fin 32 := 7
  let rW : Fin 32 := 8; let rC : Fin 32 := 10
  let rS0 : Fin 32 := 11; let rS1 : Fin 32 := 12; let rS2 : Fin 32 := 13
  let rS3 : Fin 32 := 14; let rS6 : Fin 32 := 17
  ram[
    rS0 ← #0;
    if rS6 = rS0 then [
      rS0 ← rN; rS1 ← rX; ⟪vecZeroCode.rename (embed11 (by decide))⟫;
      rS0 ← rN; rS1 ← rX; rS2 ← rDbase; ⟪vecEqCode.rename (embed11 (by decide))⟫; rStatus ← rS3
    ] else [
      rStatus ← rC; rDeg ← rS6; rS0 ← #1; rW ← rDeg - rS0; rU ← rX; rX ← rV; rV ← rC;
      ⟪hornerRevCode⟫;
      rS0 ← rN + rN; rX ← rDbase + rS0; rV ← rX + rN; rS0 ← rStatus + rDeg; rS0 ← *rS0; rS1 ← #0;
      if rS0 = rS1 then [ ⟪wiedemannPostBMKernelVerify⟫ ] else [ ⟪wiedemannPostBMNz⟫ ]
    ]
  ]

private def packWiedemannOutput : Code .standard 32 :=
  let rN : Fin 32 := 4; let rDbase : Fin 32 := 5; let rX : Fin 32 := 6
  let rS0 : Fin 32 := 11; let rS1 : Fin 32 := 12; let rS2 : Fin 32 := 13
  ram[
    rS0 ← #1; rN ← *rS0;
    rS1 ← #3; rS1 ← rN + rS1; rS2 ← *rS1;
    rDbase ← rS2 + rS2; rDbase ← rDbase + rN; rS1 ← #4; rDbase ← rDbase + rS1;
    rX ← rDbase + rN; rX ← rX + rN; rOut ← rX + rN;
    rS0 ← #1; rS1 ← rN + rS0; *rOut ← rS1;
    rS1 ← rOut + rS0; *rS1 ← rStatus;
    rS2 ← rS1 + rS0; rS0 ← rN; rS1 ← rX;
    ⟪vecCopyCode.rename (embed11 (by decide))⟫
  ]

private def wiedemannStreamCore : Code .standard 32 :=
  let rP : Fin 32 := 2; let rN : Fin 32 := 3; let rDbase : Fin 32 := 4
  let rU : Fin 32 := 5; let rX : Fin 32 := 6; let rV : Fin 32 := 7
  let rW : Fin 32 := 8; let rSeq : Fin 32 := 9; let rC : Fin 32 := 10
  let rS0 : Fin 32 := 11; let rS1 : Fin 32 := 12; let rS2 : Fin 32 := 13
  let rS3 : Fin 32 := 14; let rS4 : Fin 32 := 15; let rS5 : Fin 32 := 16; let rS6 : Fin 32 := 17
  ram[
    rS0 ← #2; rP ← *rS0;
    rStatus ← #0; rS0 ← #1; rN ← *rS0; rS1 ← #0;
    if rN = rS1 then [ rStatus ← #1 ] else [
      rS2 ← #3; rS2 ← rN + rS2; rS3 ← *rS2;
      rDbase ← rS3 + rS3; rDbase ← rDbase + rN; rS2 ← #4; rDbase ← rDbase + rS2;
      rU ← rDbase + rN; rX ← rU + rN; rV ← rX + rN; rW ← rV + rN;
      rS0 ← rN; rS1 ← rDbase; rS2 ← rV; ⟪vecCopyCode.rename (embed11 (by decide))⟫;
      rS0 ← rN; rS1 ← rP; rS2 ← rU; rS3 ← rV; ⟪dotProdCode.rename (embed11 (by decide))⟫;
      rX ← rW + rN; *rX ← rS4; rSeq ← #1; rC ← rN + rN;
      while rSeq < rC do [ ⟪wiedemannPass1Body⟫ ];
      rSeq ← rX; rC ← rSeq + rN; rC ← rC + rN; rX ← rU + rN;
      rS0 ← rN; rS1 ← rP; rS2 ← rSeq; rS3 ← rC; rS6 ← #1; rS4 ← rC + rN; rS4 ← rS4 + rS6;
      rS5 ← rS4 + rN; rS5 ← rS5 + rS6;
      ⟪berlekampMasseyCode.rename (embed11 (by decide))⟫;
      rV ← rX + rN;
      ⟪wiedemannPostBM⟫
    ]
  ]

/-- Full single-projection two-pass streaming Wiedemann solver on `WordRAM` (`Basis.standard`),
decoding `n`, `p`, CSR, `rhs`, and `u` from `Data.init (encodeWiedemannInput S u)` and packing the
length-prefixed output list `[status, x_0, …, x_{n-1}]` at `rOut`. -/
def wiedemannStreamCode : Code .standard 32 :=
  Code.seq wiedemannStreamCore packWiedemannOutput

/-- Compiled flat `WordRAM` program for single-projection two-pass streaming Wiedemann, halting
with the base address of the length-prefixed canonical output list in `rOut`. -/
def wiedemannStreamProgram : Program .standard 32 :=
  wiedemannStreamCode.program rOut

private theorem mulVec_aeval_divX_eq {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) {f : K[X]}
    (hann : (Polynomial.aeval A f).mulVec b = 0) :
    A *ᵥ ((Polynomial.aeval A f.divX).mulVec b) = -(f.coeff 0) • b := by
  have hdecomp : X * f.divX = f - Polynomial.C (f.coeff 0) :=
    eq_sub_of_add_eq (Polynomial.X_mul_divX_add f)
  have hmul : A *ᵥ ((Polynomial.aeval A f.divX).mulVec b) =
      (Polynomial.aeval A (X * f.divX)).mulVec b := by
    conv_rhs => rw [map_mul, Polynomial.aeval_X, ← mulVec_mulVec]
  rw [hmul, hdecomp, map_sub, Polynomial.aeval_C, sub_mulVec, hann, zero_sub,
    Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, neg_smul]

private theorem wiedemann_time_arith {n m d p : ℕ} (hn : 1 ≤ n) (hd : d ≤ n)
    (hlg : 1 ≤ Nat.log 2 p) :
    (2 * n - 1) * (13 * m + 19 * n + 31) + (n - 1) * (13 * m + 21 * n + 27) +
      ((31 * d + 24) * n + d * (9 * Nat.log 2 p + 71) + 24) + 13 * m + 53 * n +
      9 * Nat.log 2 p + 157 ≤ wiedemannStreamTime n m p := by
  unfold wiedemannStreamTime spmvTime
  generalize Nat.log 2 p = lg at *
  have hbm_le : (31 * d + 24) * n + d * (9 * lg + 71) + 24 ≤
      (31 * n + 24) * n + n * (9 * lg + 71) + 24 := by
    have ha := Nat.mul_le_mul_right n (show 31 * d + 24 ≤ 31 * n + 24 by omega)
    have hb := Nat.mul_le_mul_right (9 * lg + 71) hd; omega
  cases n with
  | zero => omega
  | succ n' =>
    have hs1 : 2 * (n' + 1) - 1 = 2 * n' + 1 := (by omega)
    have hs2 : n' + 1 - 1 = n' := (by omega); rw [hs1, hs2]
    have h3 : (3 * (n' + 1) + 2) * (19 * m + 14 * (n' + 1) + 12) + 92 * (n' + 1) ^ 2 +
        (n' + 1 + 1) * (18 * lg + 29) + 120 =
        (57 * n' + 95) * m + 134 * n' ^ 2 + 361 * n' + 400 + (18 * n' + 36) * lg := by ring
    have h4 : (2 * n' + 1) * (13 * m + 19 * (n' + 1) + 31) +
        n' * (13 * m + 21 * (n' + 1) + 27) +
        ((31 * (n' + 1) + 24) * (n' + 1) + (n' + 1) * (9 * lg + 71) + 24) +
        13 * m + 53 * (n' + 1) + 9 * lg + 157 =
        (39 * n' + 26) * m + 90 * n' ^ 2 + 377 * n' + 410 + (9 * n' + 18) * lg := by ring
    have hlg_ge : 9 * n' + 18 ≤ (9 * n' + 18) * lg := Nat.le_mul_of_pos_right _ hlg
    have hm_le : (39 * n' + 26) * m ≤ (57 * n' + 95) * m := Nat.mul_le_mul_right m (by omega)
    have hn_sq : n' ≤ n' ^ 2 := (by rw [sq]; exact Nat.le_mul_self n')
    have hsq_le : 90 * n' ^ 2 + 7 * n' ≤ 134 * n' ^ 2 := (by omega)
    have hlg_split : (18 * n' + 36) * lg = (9 * n' + 18) * lg + (9 * n' + 18) * lg := (by ring)
    omega

private theorem adaptive_time_arith {n m d p : ℕ} (hn : 1 ≤ n) (hd : d ≤ n)
    (hlg : 1 ≤ Nat.log 2 p) :
    (d - 1) * (13 * m + 21 * n + 27) + 8 * d + 13 * n + 9 * Nat.log 2 p + 75 +
      (d * (2 * n * (13 * m + 10 * n + 24) + 13 * m + 101 * n + 9 * Nat.log 2 p + 284) + 2) +
      1 + (7 * n + 6) + 1 + 1 + (6 * n + 4) +
      1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 +
      1 + 1 + 1 + 1 + 1 + 1 + 1 ≤
      adaptiveKrylovTime n m d p - (6 * n + 6 * d + 48) := by
  unfold adaptiveKrylovTime spmvTime
  generalize Nat.log 2 p = lg at *
  refine Nat.le_sub_of_add_le (le_trans (show _ ≤
      d * (2 * n * (13 * m + 10 * n + 24) + 13 * m + 101 * n + 9 * lg + 284) +
        (d - 1) * (13 * m + 21 * n + 27) + 14 * d + 32 * n + 9 * lg + 180 by omega) ?_)
  cases d with
  | zero =>
    simp only [Nat.zero_sub, zero_mul, Nat.max_eq_left (by decide : 0 ≤ 1)]
    have h2n : 0 ≤ 2 * n * (19 * m + 14 * n + 12) := Nat.zero_le _; omega
  | succ d' =>
    have hmax : max 1 (d' + 1) = d' + 1 := (by omega)
    have hsub : d' + 1 - 1 = d' := Nat.add_sub_cancel d' 1; rw [hmax, hsub]
    have hrhs : (3 * (d' + 1) + 2) * n * (19 * m + 14 * n + 12) + 64 * n * (d' + 1) +
        24 * n ^ 2 + (d' + 1 + 1) * (18 * lg + 29) + 96 * n + 380 =
        (57 * d' * n + 95 * n) * m + 42 * d' * n ^ 2 + 94 * n ^ 2 + 100 * d' * n +
        220 * n + 29 * d' + (18 * d' + 36) * lg + 438 := by ring
    have hlhs : (d' + 1) * (2 * n * (13 * m + 10 * n + 24) + 13 * m + 101 * n + 9 * lg + 284) +
        d' * (13 * m + 21 * n + 27) + 14 * (d' + 1) + 32 * n + 9 * lg + 180 =
        (26 * d' * n + 26 * n + 26 * d' + 13) * m + 20 * d' * n ^ 2 + 20 * n ^ 2 +
        170 * d' * n + 181 * n + 325 * d' + (9 * d' + 18) * lg + 478 := by ring
    rw [hrhs, hlhs]
    have hm1 : (26 * d' * n + 26 * n + 26 * d' + 13) * m ≤ (57 * d' * n + 95 * n) * m := by
      refine Nat.mul_le_mul_right m ?_
      have hd_dn : 26 * d' ≤ 26 * (d' * n) := Nat.mul_le_mul_left 26 (Nat.le_mul_of_pos_right d' hn)
      have ha1 : 26 * d' * n = 26 * (d' * n) := Nat.mul_assoc ..
      have ha2 : 57 * d' * n = 57 * (d' * n) := Nat.mul_assoc ..; omega
    have hlg_ge : 9 * d' + 18 ≤ (9 * d' + 18) * lg := Nat.le_mul_of_pos_right _ hlg
    have hlg_sp : (18 * d' + 36) * lg = (9 * d' + 18) * lg + (9 * d' + 18) * lg := (by ring)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hd
    have hpoly : 20 * d' * n ^ 2 + 20 * n ^ 2 + 170 * d' * n + 181 * n + 325 * d' + 478 ≤
        42 * d' * n ^ 2 + 94 * n ^ 2 + 100 * d' * n + 220 * n + 29 * d' +
          (9 * d' + 18) + 438 := by
      rw [hk]
      rcases d' with _ | _ | d''
      · exact Nat.le_of_add_right_le (le_of_eq (show _ + (74 * k ^ 2 + 187 * k + 91) = _ by ring))
      · exact Nat.le_of_add_right_le (le_of_eq (show _ + (96 * k ^ 2 + 353 * k + 13) = _ by ring))
      · exact Nat.le_of_add_right_le (le_of_eq (show _ +
          (22 * d'' ^ 3 + 180 * d'' ^ 2 + 308 * d'' + 163 +
            (22 * d'' + 118) * k ^ 2 + (44 * d'' ^ 2 + 298 * d'' + 607) * k) = _ by ring))
    omega

private theorem wiedemann_stream_sum_le (n m d lg : ℕ) :
    (n - 1) * (13 * m + 21 * n + 27) + 13 * m + 32 * n + 9 * lg + 77 + 1 +
      ((31 * d + 24) * n + d * (9 * lg + 71) + 24) +
      1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
      ((2 * n - 1) * (13 * m + 19 * n + 31) + 2) +
      1 + 1 + 1 + 1 + (9 * n + 5) + 1 + 1 + 1 + 1 + (6 * n + 4) +
      1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 ≤
      (2 * n - 1) * (13 * m + 19 * n + 31) + (n - 1) * (13 * m + 21 * n + 27) +
        ((31 * d + 24) * n + d * (9 * lg + 71) + 24) + 13 * m + 47 * n + 9 * lg + 133 := by
  omega

private theorem adaptive_round_time_arith {n m dF r lg : ℕ} (hr : 1 ≤ r) (hdr : dF + r ≤ n) :
    2 * (n - dF) * (13 * m + 10 * n + 24) + 6 * n + 15 +
      (((31 * r + 24) * (n - dF) + r * (9 * lg + 71) + 42) +
        ((r * (13 * m + 21 * n + 27) + 12 * n + 35) +
          (10 * r * (dF + 1) + 12 * (dF + 1) + 20 * r + 7 * n + 50))) ≤
      r * (2 * n * (13 * m + 10 * n + 24) + 13 * m + 101 * n + 9 * lg + 282) := by
  set M := n - dF
  have h1' : 2 * M * (13 * m + 10 * n + 24) ≤ 2 * n * (13 * m + 10 * n + 24) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2' : 31 * r * M + 10 * r * (dF + 1) ≤ 31 * r * n + 10 * r := by
    have hMdf : M + dF = n := (by omega)
    have h10 : 10 * r * (M + dF + 1) = 10 * r * n + 10 * r := (by rw [hMdf]; ring)
    have h21 : 21 * r * M ≤ 21 * r * n := Nat.mul_le_mul_left _ (by omega)
    have hsp : 31 * r * M + 10 * r * (dF + 1) = 21 * r * M + 10 * r * (M + dF + 1) := (by ring)
    have h31 : 31 * r * n = 21 * r * n + 10 * r * n := (by ring); omega
  have h3' : 24 * M + 12 * (dF + 1) ≤ 24 * n + 12 := (by omega)
  have h4' : 2 * n * (13 * m + 10 * n + 24) ≤ r * (2 * n * (13 * m + 10 * n + 24)) :=
    Nat.le_mul_of_pos_left _ hr
  have h5' : 49 * n + 154 ≤ r * (49 * n + 154) := Nat.le_mul_of_pos_left _ hr
  have hbm_sp : (31 * r + 24) * M = 31 * r * M + 24 * M := (by ring)
  have hrhs : r * (2 * n * (13 * m + 10 * n + 24) + 13 * m + 101 * n + 9 * lg + 282) =
      r * (2 * n * (13 * m + 10 * n + 24)) + r * (13 * m + 21 * n + 27) +
      31 * r * n + 10 * r + r * (49 * n + 154) + r * (9 * lg + 71) + 20 * r := by ring
  omega

private theorem wiedemannPass1_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    {uVec : Fin S.dim → ZMod S.modulus} (hn_pos : 0 < S.dim)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 24))
    {x : Data 32} (hcsr : HoldsCSR S x.mem)
    (hu : HoldsVec (CSR.dbase S.dim S.rows + S.dim) S.dim S.modulus x.mem uVec)
    (hv0 : HoldsVec (CSR.dbase S.dim S.rows + 3 * S.dim) S.dim S.modulus x.mem S.toRhs)
    (hs0 : x.mem (CSR.dbase S.dim S.rows + 5 * S.dim) = (uVec ⬝ᵥ S.toRhs).val)
    (h2 : x.regs 2 = S.modulus) (h3 : x.regs 3 = S.dim) (h4 : x.regs 4 = CSR.dbase S.dim S.rows)
    (h5 : x.regs 5 = CSR.dbase S.dim S.rows + S.dim)
    (h6 : x.regs 6 = CSR.dbase S.dim S.rows + 5 * S.dim)
    (h7 : x.regs 7 = CSR.dbase S.dim S.rows + 3 * S.dim)
    (h8 : x.regs 8 = CSR.dbase S.dim S.rows + 4 * S.dim)
    (h9 : x.regs 9 = 1) (h10 : x.regs 10 = 2 * S.dim) :
    ∃ y, ExecWithin w (.loop (.lt 9 10) wiedemannPass1Body) x y
        ((2 * S.dim - 1) * (13 * CSR.m S.dim S.rows + 19 * S.dim + 31) + 2) ∧
      HoldsSeq (CSR.dbase S.dim S.rows + 5 * S.dim) (2 * S.dim) S.modulus y.mem
        (fun k => uVec ⬝ᵥ ((S.toMatrix ^ k) *ᵥ S.toRhs)) ∧
      Modifies (Block.mk (CSR.dbase S.dim S.rows + 3 * S.dim) (4 * S.dim)).footprint x.mem y.mem ∧
      y.regs 2 = S.modulus ∧ y.regs 3 = S.dim ∧ y.regs 4 = CSR.dbase S.dim S.rows ∧
      y.regs 5 = CSR.dbase S.dim S.rows + S.dim ∧
      y.regs 6 = CSR.dbase S.dim S.rows + 5 * S.dim := by
  set dbase := CSR.dbase S.dim S.rows
  let F := (Block.mk (dbase + 3 * S.dim) (4 * S.dim)).footprint
  have hfit_1 : Fits w 1 := hmod.of_le (by nlinarith)
  have hdb_f : Fits w dbase := hspace.of_le (by omega)
  have hu_f : Fits w (dbase + S.dim + S.dim) := hspace.of_le (by omega)
  have hv_f : Fits w (dbase + 3 * S.dim + S.dim) := hspace.of_le (by omega)
  have hw_f : Fits w (dbase + 3 * S.dim + S.dim + S.dim) := hspace.of_le (by omega)
  let P (k : ℕ) (z : Data 32) : Prop :=
    1 ≤ k ∧ k ≤ 2 * S.dim ∧ z.regs 2 = S.modulus ∧ z.regs 3 = S.dim ∧ z.regs 4 = dbase ∧
    z.regs 5 = dbase + S.dim ∧ z.regs 6 = dbase + 5 * S.dim ∧ z.regs 10 = 2 * S.dim ∧
    ((z.regs 7 = dbase + 3 * S.dim ∧ z.regs 8 = dbase + 3 * S.dim + S.dim) ∨
     (z.regs 7 = dbase + 3 * S.dim + S.dim ∧ z.regs 8 = dbase + 3 * S.dim)) ∧
    HoldsVec (z.regs 7) S.dim S.modulus z.mem ((S.toMatrix ^ (k - 1)) *ᵥ S.toRhs) ∧
    HoldsSeq (dbase + 5 * S.dim) k S.modulus z.mem
      (fun j => uVec ⬝ᵥ ((S.toMatrix ^ j) *ᵥ S.toRhs)) ∧
    Modifies F x.mem z.mem
  refine WP.exists_execWithin (WP.of_spec (ExecWithin.loop_count (N := 2 * S.dim)
    (T := 13 * CSR.m S.dim S.rows + 19 * S.dim + 29) P
    (fun _ hz => hz.2.2.2.2.2.2.2.1) ?_ ?_ ?_) ?_)
  · rintro z ⟨hk_lo, hk_hi, hz2, hz3, hz4, hz5, hz6, hz10, hvw, hv_cur, hseq_cur, hzm⟩ hk_lt
    set k := z.regs 9 with hk
    have hcsr_z := holdsCSR_frame hcsr (block_disj_ge (by omega)) hzm
    have hu_z := holdsVec_frame hu (block_disj_right (by omega)) hzm
    obtain ⟨hf7, hf8, hvw_d, hw_ge, hw_sub, hvw_swap⟩ :=
      pingPong_bounds (bF := dbase + 3 * S.dim) (lF := 4 * S.dim) hvw hv_f hw_f le_rfl (by omega)
    wram_exec * [wiedemannPass1Body]
    wram_call (callSpmv S hmod hdb_f hf7 hf8 (by omega) hvw_d hcsr_z hv_cur
      (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp))
      with z1 ⟨hv_next, hmod1, hfr1⟩
    wram_simp at hv_next hmod1
    rw [mulVec_mulVec, ← pow_succ', show k - 1 + 1 = k by omega] at hv_next
    have hu_z1 := holdsVec_frame hu_z (block_disj_right (by omega)) hmod1
    have hseq_z1 := holdsSeq_frame hseq_cur
      (block_disj_left (by rcases hvw with ⟨-, b⟩ | ⟨-, b⟩ <;> omega)) hmod1
    wram_exec *
    wram_call (callDotProd hmod hu_f hf8 hu_z1 hv_next
      (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp))
      with z2 ⟨hdot, hmem2, hfr2⟩
    wram_simp at hmem2
    have hfit_seqk : Fits w (dbase + 5 * S.dim + k) := hspace.of_le (by omega)
    have hfit_k1 : Fits w (k + 1) := hspace.of_le (by omega)
    wram_exec * [hdot]
    refine ⟨?_, by wram_simp [hk]⟩
    dsimp only [P]
    wram_simp * [hmem2]
    have hw_seq : Modifies F z1.mem (Function.update z1.mem (dbase + 5 * S.dim + k)
        (uVec ⬝ᵥ ((S.toMatrix ^ k) *ᵥ S.toRhs)).val) :=
      Modifies.write_of_owns ⟨by omega, by omega⟩ _
    refine ⟨by omega, hvw_swap, fun i => ?_, fun j hj => ?_,
      modifies_trans_self (modifies_trans_self hzm (modifies_subset hw_sub hmod1)) hw_seq⟩
    · rw [Function.update_of_ne (by rcases hvw with ⟨-, b⟩ | ⟨-, b⟩ <;> omega)]
      exact hv_next i
    · by_cases hjk : j = k
      · subst hjk
        exact Function.update_self _ _ _
      · rw [Function.update_of_ne (by omega)]
        exact hseq_z1 j (by omega)
  · omega
  · dsimp only [P]
    rw [h9]
    refine ⟨le_rfl, by omega, h2, h3, h4, h5, h6, h10,
      Or.inl ⟨h7, by rw [h8]; omega⟩, ?_, ?_, Modifies.refl _ _⟩
    · rw [h7]
      simpa using hv0
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simpa using hs0
  · rintro y ⟨⟨-, -, hy2, hy3, hy4, hy5, hy6, -, -, -, hyseq, hym⟩, -⟩
    exact ⟨by rw [h9], hyseq, hym, hy2, hy3, hy4, hy5, hy6⟩

private theorem wiedemannPostBMScale_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    {c0 : ZMod S.modulus} {zVec : Fin S.dim → ZMod S.modulus} (hc0 : c0 ≠ 0)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 24)) {x : Data 32}
    (hx : HoldsVec (CSR.dbase S.dim S.rows + 2 * S.dim) S.dim S.modulus x.mem zVec)
    (h2 : x.regs 2 = S.modulus) (h3 : x.regs 3 = S.dim)
    (h6 : x.regs 6 = CSR.dbase S.dim S.rows + 2 * S.dim)
    (h11 : x.regs 11 = c0.val) :
    ∃ z, ExecWithin w wiedemannPostBMScale x z
        (7 * S.dim + 9 * Nat.log 2 S.modulus + 25) ∧
      HoldsVec (CSR.dbase S.dim S.rows + 2 * S.dim) S.dim S.modulus z.mem ((-c0)⁻¹ • zVec) ∧
      Modifies (Block.mk (CSR.dbase S.dim S.rows + 2 * S.dim) S.dim).footprint x.mem z.mem ∧
      ∀ i : Fin 32, i.val < 11 → z.regs i = x.regs i := by
  set dbase := CSR.dbase S.dim S.rows
  have hx_f : Fits w (dbase + 2 * S.dim + S.dim) := hspace.of_le (by omega)
  obtain ⟨hneg_val, hfit_neg, hneg_ne⟩ := zmod_neg_fits hc0 hmod
  wram_exec * [wiedemannPostBMScale, hneg_val]
  wram_call (callModInv hneg_ne hmod (by wram_simp) (by wram_simp))
    with z2 ⟨hz2_inv, hz2_mem, hfr2⟩
  wram_simp at hz2_mem
  wram_exec *
  wram_call (callVecScale (c := (-c0)⁻¹) hmod hx_f (hz2_mem.symm ▸ hx) (by wram_simp)
    (by wram_simp) (by wram_simp [hz2_inv]) (by wram_simp)) with z3 ⟨hz3_x, hmod3, hfr3⟩
  wram_simp at hz3_x hmod3
  exact ⟨by omega, hz3_x, hz2_mem ▸ hmod3, fun i hi => by
    have hfr3i := hfr3 i hi
    have hfr2i := hfr2 i hi
    have h11' : i ≠ 11 := fun heq => by subst heq; omega
    have h12' : i ≠ 12 := fun heq => by subst heq; omega
    have h14' : i ≠ 14 := fun heq => by subst heq; omega
    wram_simp [hfr3i, hfr2i, h11', h12', h14']⟩

private theorem wiedemannPostBMVerify_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    {xSol : Fin S.dim → ZMod S.modulus} (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 24))
    {x : Data 32} (hcsr : HoldsCSR S x.mem)
    (hb : HoldsVec (CSR.dbase S.dim S.rows) S.dim S.modulus x.mem S.toRhs)
    (hx : HoldsVec (CSR.dbase S.dim S.rows + 2 * S.dim) S.dim S.modulus x.mem xSol)
    (h2 : x.regs 2 = S.modulus) (h3 : x.regs 3 = S.dim) (h4 : x.regs 4 = CSR.dbase S.dim S.rows)
    (h6 : x.regs 6 = CSR.dbase S.dim S.rows + 2 * S.dim)
    (h7 : x.regs 7 = CSR.dbase S.dim S.rows + 3 * S.dim) :
    ∃ y, ExecWithin w wiedemannPostBMVerify x y
        (13 * CSR.m S.dim S.rows + 19 * S.dim + 22) ∧
      Modifies (Block.mk (CSR.dbase S.dim S.rows + 3 * S.dim) S.dim).footprint x.mem y.mem ∧
      HoldsVec (CSR.dbase S.dim S.rows + 2 * S.dim) S.dim S.modulus y.mem xSol ∧
      y.regs rStatus = (if S.toMatrix *ᵥ xSol = S.toRhs then 1 else 0) ∧
      (y.regs rStatus = 1 → S.toMatrix *ᵥ decodeVec S y = S.toRhs) ∧
      (y.regs rStatus = 2 → decodeVec S y ≠ 0 ∧ S.toMatrix *ᵥ decodeVec S y = 0) ∧
      (S.toMatrix *ᵥ xSol = S.toRhs → y.regs rStatus = 1) := by
  set dbase := CSR.dbase S.dim S.rows
  have hfit_1 : Fits w 1 := hmod.of_le (by nlinarith)
  wram_exec * [wiedemannPostBMVerify]
  wram_call (callSpmv S (outBase := dbase + 3 * S.dim) hmod (hspace.of_le (by omega))
    (hspace.of_le (by omega)) (hspace.of_le (by omega)) (by omega) (Or.inr (by omega)) hcsr hx
    (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp))
    with z4 ⟨hz4_v, hmod4, hfr4⟩
  wram_simp at hz4_v hmod4
  wram_exec *
  wram_call (callVecEq (n := S.dim) (aBase := dbase + 3 * S.dim) (bBase := dbase) hfit_1
    (hspace.of_le (by omega)) (hspace.of_le (by omega))
    (by wram_simp) (by wram_simp) (by wram_simp)) with z5 ⟨heq_iff, hle1, hz5_mem, hfr5⟩
  wram_simp at heq_iff hz5_mem
  have hz5_x := hz5_mem.symm ▸ holdsVec_frame hx (block_disj_right (by omega)) hmod4
  have hb_z4 := holdsVec_frame hb (block_disj_right (by omega)) hmod4
  obtain ⟨hst_iff, hst_eq⟩ := vecEq_of_holdsVec hz4_v hb_z4 heq_iff hle1
  wram_exec *
  exact ⟨by simpa [hz5_mem] using hmod4, by simpa using hz5_x, by wram_simp [hst_eq],
    fun h1 => by
      rw [show decodeVec S (z5.set rStatus _) = decodeVec S z5 from rfl,
        decodeVec_eq_of_holdsVec hz5_x]
      simpa using h1,
    fun h2' => by wram_simp at h2'; split_ifs at h2'; omega,
    fun hAx => by simp [hAx]⟩

private theorem wiedemannPostBMKernelVerify_exec {w : ℕ} (S : SparseModPSystem)
    [Fact S.modulus.Prime] {zVec : Fin S.dim → ZMod S.modulus}
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 24))
    {x : Data 32} (hcsr : HoldsCSR S x.mem)
    (hz : HoldsVec (CSR.dbase S.dim S.rows + 2 * S.dim) S.dim S.modulus x.mem zVec)
    (h2 : x.regs 2 = S.modulus) (h3 : x.regs 3 = S.dim)
    (h6 : x.regs 6 = CSR.dbase S.dim S.rows + 2 * S.dim)
    (h7 : x.regs 7 = CSR.dbase S.dim S.rows + 3 * S.dim) :
    ∃ y, ExecWithin w wiedemannPostBMKernelVerify x y (13 * CSR.m S.dim S.rows + 25 * S.dim + 32) ∧
      Modifies (Block.mk (CSR.dbase S.dim S.rows + 3 * S.dim) S.dim).footprint x.mem y.mem ∧
      HoldsVec (CSR.dbase S.dim S.rows + 2 * S.dim) S.dim S.modulus y.mem zVec ∧
      y.regs rStatus = (if zVec ≠ 0 ∧ S.toMatrix *ᵥ zVec = 0 then 2 else 0) := by
  set dbase := CSR.dbase S.dim S.rows
  have hfit_1 : Fits w 1 := hmod.of_le (by nlinarith)
  have hx_f : Fits w (dbase + 2 * S.dim + S.dim) := hspace.of_le (by omega)
  have hv_f : Fits w (dbase + 3 * S.dim + S.dim) := hspace.of_le (by omega)
  wram_exec * [wiedemannPostBMKernelVerify]
  wram_call (callFindNonzero hfit_1 hx_f (by wram_simp) (by wram_simp))
    with z2 ⟨hz2_le, hz2_z, hz2_nz, hz2_mem, hfr2⟩
  wram_simp at hz2_z hz2_nz hz2_mem
  obtain ⟨hz_eq0, hz_ne0⟩ := holdsVec_eq_zero_iff_findNonzero hz hz2_le hz2_z hz2_nz
  by_cases hnz : z2.regs 13 < S.dim
  · wram_exec * [hnz]
    wram_call (callSpmv S hmod (hspace.of_le (by omega)) hx_f hv_f (by omega) (Or.inr (by omega))
      (hz2_mem.symm ▸ hcsr) (hz2_mem.symm ▸ hz)
      (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp))
      with z3 ⟨hz3_v, hmod3, hfr3⟩
    wram_simp at hz3_v hmod3
    wram_exec *
    wram_call (callFindNonzero hfit_1 hv_f (by wram_simp) (by wram_simp))
      with z4 ⟨hz4_le, hz4_z, hz4_nz, hz4_mem, hfr4⟩
    wram_simp at hz4_z hz4_nz hz4_mem
    obtain ⟨hAz_eq0, hAz_ne0⟩ := holdsVec_eq_zero_iff_findNonzero hz3_v hz4_le hz4_z hz4_nz
    have hz4_x := hz4_mem.symm ▸ holdsVec_frame (hz2_mem.symm ▸ hz)
      (block_disj_right (by omega)) hmod3
    wram_exec *
    · exact ⟨by simpa [hz4_mem, hz2_mem] using hmod3, by simpa using hz4_x,
        by simp [hz_ne0 hnz, hAz_eq0 (by omega)]⟩
    · exact ⟨by simpa [hz4_mem, hz2_mem] using hmod3, by simpa using hz4_x,
        by simp [hAz_ne0 (by omega)]⟩
  · wram_exec * [hnz]
    exact ⟨by simpa [hz2_mem] using Modifies.refl _ x.mem, by simpa [hz2_mem] using hz,
      by simp [hz_eq0 (by omega)]⟩

private theorem wiedemannPostBMNz_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    {h : Polynomial (ZMod S.modulus)} (hc0 : h.coeff 0 ≠ 0)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 24))
    {x : Data 32} (hcsr : HoldsCSR S x.mem)
    (hb : HoldsVec (CSR.dbase S.dim S.rows) S.dim S.modulus x.mem S.toRhs)
    (hx : HoldsVec (CSR.dbase S.dim S.rows + 2 * S.dim) S.dim S.modulus x.mem
      ((Polynomial.aeval S.toMatrix h.divX).mulVec S.toRhs))
    (h2 : x.regs 2 = S.modulus) (h3 : x.regs 3 = S.dim) (h4 : x.regs 4 = CSR.dbase S.dim S.rows)
    (h6 : x.regs 6 = CSR.dbase S.dim S.rows + 2 * S.dim)
    (h7 : x.regs 7 = CSR.dbase S.dim S.rows + 3 * S.dim)
    (h11 : x.regs 11 = (h.coeff 0).val) :
    ∃ y, ExecWithin w wiedemannPostBMNz x y
        (13 * CSR.m S.dim S.rows + 26 * S.dim + 9 * Nat.log 2 S.modulus + 47) ∧
      Modifies (Block.mk (CSR.dbase S.dim S.rows + 2 * S.dim) (2 * S.dim)).footprint x.mem y.mem ∧
      HoldsVec (CSR.dbase S.dim S.rows + 2 * S.dim) S.dim S.modulus y.mem
        ((-h.coeff 0)⁻¹ • ((Polynomial.aeval S.toMatrix h.divX).mulVec S.toRhs)) ∧
      y.regs rStatus =
        (if S.toMatrix *ᵥ ((-h.coeff 0)⁻¹ • ((Polynomial.aeval S.toMatrix h.divX).mulVec S.toRhs)) =
          S.toRhs then 1 else 0) ∧
      (y.regs rStatus = 1 → S.toMatrix *ᵥ decodeVec S y = S.toRhs) ∧
      (y.regs rStatus = 2 → decodeVec S y ≠ 0 ∧ S.toMatrix *ᵥ decodeVec S y = 0) ∧
      (h = minpolyVec S.toMatrix S.toRhs → y.regs rStatus = 1) := by
  set dbase := CSR.dbase S.dim S.rows
  obtain ⟨z3, he1, hz3_x, hmod3, hfr3⟩ :=
    wiedemannPostBMScale_exec S hc0 hmod hspace hx h2 h3 h6 h11
  obtain ⟨y, he2, hmod4, hy_x, hy_st, hst1, hst2, hst_ok⟩ :=
    wiedemannPostBMVerify_exec S hmod hspace
    (holdsCSR_frame hcsr (block_disj_ge (by omega)) hmod3)
    (holdsVec_frame hb (block_disj_right (by omega)) hmod3) hz3_x
    ((hfr3 2 (by decide)).trans h2) ((hfr3 3 (by decide)).trans h3)
    ((hfr3 4 (by decide)).trans h4) ((hfr3 6 (by decide)).trans h6)
    ((hfr3 7 (by decide)).trans h7)
  refine ⟨y, (he1.seq he2).mono (by omega),
    modifies_trans_self (modifies_bsub le_rfl (by omega) hmod3)
      (modifies_bsub (by omega) (by omega) hmod4), hy_x, hy_st, hst1, hst2, fun hheq => hst_ok ?_⟩
  have hAz := mulVec_aeval_divX_eq S.toMatrix S.toRhs
    (hheq ▸ aeval_minpolyVec_mulVec S.toMatrix S.toRhs)
  rw [mulVec_smul, hAz, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hc0), one_smul]

private theorem wiedemannPostBM_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    {uVec : Fin S.dim → ZMod S.modulus} {h : Polynomial (ZMod S.modulus)}
    (hn_pos : 0 < S.dim) (hmon : h.Monic) (hdeg_le : h.natDegree ≤ S.dim)
    (hmin : ∀ g : Polynomial (ZMod S.modulus),
      AnnihilatesSeq (fun k => uVec ⬝ᵥ ((S.toMatrix ^ k) *ᵥ S.toRhs)) g ↔ h ∣ g)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 24))
    {x : Data 32} (hcsr : HoldsCSR S x.mem)
    (hb : HoldsVec (CSR.dbase S.dim S.rows) S.dim S.modulus x.mem S.toRhs)
    (hC : HoldsPoly (CSR.dbase S.dim S.rows + 7 * S.dim) h.natDegree S.modulus x.mem
      (revPoly h.natDegree h))
    (h2 : x.regs 2 = S.modulus) (h3 : x.regs 3 = S.dim) (h4 : x.regs 4 = CSR.dbase S.dim S.rows)
    (h6 : x.regs 6 = CSR.dbase S.dim S.rows + 2 * S.dim)
    (h7 : x.regs 7 = CSR.dbase S.dim S.rows + 3 * S.dim)
    (h10 : x.regs 10 = CSR.dbase S.dim S.rows + 7 * S.dim)
    (h17 : x.regs 17 = h.natDegree) :
    ∃ y, ExecWithin w wiedemannPostBM x y
        ((S.dim - 1) * (13 * CSR.m S.dim S.rows + 21 * S.dim + 27) +
          13 * CSR.m S.dim S.rows + 32 * S.dim + 9 * Nat.log 2 S.modulus + 77) ∧
      Modifies (Block.mk (CSR.dbase S.dim S.rows + 2 * S.dim) (2 * S.dim)).footprint x.mem y.mem ∧
      HoldsVec (CSR.dbase S.dim S.rows + 2 * S.dim) S.dim S.modulus y.mem
        (if h.coeff 0 = 0 then (Polynomial.aeval S.toMatrix h.divX).mulVec S.toRhs
          else (-h.coeff 0)⁻¹ • ((Polynomial.aeval S.toMatrix h.divX).mulVec S.toRhs)) ∧
      y.regs rStatus =
        (if h.coeff 0 = 0 then
          (if (Polynomial.aeval S.toMatrix h.divX).mulVec S.toRhs ≠ 0 ∧
              S.toMatrix *ᵥ ((Polynomial.aeval S.toMatrix h.divX).mulVec S.toRhs) = 0 then 2 else 0)
        else
          (if S.toMatrix *ᵥ ((-h.coeff 0)⁻¹ •
              ((Polynomial.aeval S.toMatrix h.divX).mulVec S.toRhs)) = S.toRhs then 1 else 0)) ∧
      (y.regs rStatus = 1 → S.toMatrix *ᵥ decodeVec S y = S.toRhs) ∧
      (y.regs rStatus = 2 → decodeVec S y ≠ 0 ∧ S.toMatrix *ᵥ decodeVec S y = 0) ∧
      (IsUnit S.toMatrix.det → IsKrylovSeparating S.toMatrix S.toRhs uVec →
        y.regs rStatus = 1) := by
  set dbase := CSR.dbase S.dim S.rows
  let F := (Block.mk (dbase + 2 * S.dim) (2 * S.dim)).footprint
  let zVec := (Polynomial.aeval S.toMatrix h.divX).mulVec S.toRhs
  have hfit_1 : Fits w 1 := hmod.of_le (by nlinarith)
  have hb_f : Fits w (dbase + S.dim) := hspace.of_le (by omega)
  have hx_f : Fits w (dbase + 2 * S.dim + S.dim) := hspace.of_le (by omega)
  have hsep_eq : IsKrylovSeparating S.toMatrix S.toRhs uVec →
      h = minpolyVec S.toMatrix S.toRhs := fun hsep =>
    Polynomial.eq_of_monic_of_associated hmon (minpolyVec_monic S.toMatrix S.toRhs)
      (associated_of_dvd_dvd
        ((hmin _).mp (annihilatesSeq_proj_minpolyVec S.toMatrix S.toRhs uVec))
        ((aeval_mulVec_eq_zero_iff S.toMatrix S.toRhs h).mp
          (hsep h fun k _ => ((hmin h).mpr dvd_rfl) k)))
  by_cases hL0 : h.natDegree = 0
  · have hh1 : h = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon hL0
    wram_exec * [wiedemannPostBM, h17.trans hL0]
    wram_call (callVecZero hfit_1 hx_f (by wram_simp) (by wram_simp))
      with z1 ⟨hz1_z, hmod1, hfr1⟩
    wram_simp at hz1_z hmod1
    wram_exec *
    wram_call (callVecEq hfit_1 hx_f hb_f (by wram_simp) (by wram_simp) (by wram_simp))
      with z2 ⟨heq_iff, hle1, hmem2, hfr2⟩
    wram_simp at heq_iff hmem2
    have hb_z1 := holdsVec_frame hb (block_disj_right (by omega)) hmod1
    have hz_vec : HoldsVec (dbase + 2 * S.dim) S.dim S.modulus z1.mem 0 := fun i => by
      simpa using hz1_z i.val i.isLt
    obtain ⟨hst_iff, hst_eq⟩ := vecEq_of_holdsVec hz_vec hb_z1 heq_iff hle1
    wram_exec *
    exact ⟨by simpa [hmem2] using modifies_bsub le_rfl (by omega) hmod1,
      by simpa [hh1, Polynomial.divX_one, hmem2] using hz_vec,
      by simp [hh1, Polynomial.divX_one],
      fun h1 => by
        rw [decodeVec_eq_of_holdsVec (hmem2.symm ▸ hz_vec), mulVec_zero]
        simpa using h1,
      fun h2' => by wram_simp at h2'; split_ifs at h2'; omega,
      fun _ hsep => by
        have h0 := aeval_minpolyVec_mulVec S.toMatrix S.toRhs
        rw [← hsep_eq hsep, hh1, map_one, one_mulVec] at h0
        simpa using h0.symm⟩
  · have hL_pos : 1 ≤ h.natDegree := by omega
    have hfit_Lm1 : Fits w (h.natDegree - 1) := hspace.of_le (by omega)
    wram_exec * [wiedemannPostBM, show x.regs 17 ≠ 0 by omega]
    wram_call (hornerRevCode_exec S (inBase := dbase) (outBase := dbase + 2 * S.dim)
      (tmpBase := dbase + 3 * S.dim) (cBase := dbase + 7 * S.dim) (K := h.natDegree - 1)
      (by simpa [revPoly_coeff] using hmon.leadingCoeff) hmod (hspace.of_le (by omega)) hb_f hx_f
      (hspace.of_le (by omega)) (hspace.of_le (by omega)) (hspace.of_le (by omega))
      (by omega) (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) hcsr hb (fun j hj => hC.2 j (by omega))
      (by regs_frame) (by regs_frame) (by regs_frame) (by wram_simp) (by wram_simp) (by wram_simp)
      (by wram_simp)) with z1 ⟨hz1_x, hmod1, hz1_0, hz1_1, hz1_2, hz1_3, hz1_4⟩
    wram_simp at hz1_0 hz1_1 hz1_4
    have hmod1_F : Modifies F x.mem z1.mem :=
      modifies_union_bsub le_rfl (by omega) (by omega) (by omega) hmod1
    rw [show revPoly (h.natDegree - 1) (revPoly h.natDegree h) = h.divX by
      rw [← revPoly_divX hL_pos, revPoly_revPoly le_rfl]] at hz1_x
    have hcsr_z1 := holdsCSR_frame hcsr (block_disj_ge (by omega)) hmod1_F
    have hcL_val : z1.mem (dbase + 7 * S.dim + h.natDegree) = (h.coeff 0).val := by
      simpa [revPoly_coeff] using
        (hmod1_F _ (block_not_mem (by omega))).trans (hC.2 h.natDegree le_rfl)
    obtain ⟨hf_2N, hf_2n, hf_3n, hf_cL, h2N_eq, h3n_eq⟩ :
        Fits w (S.dim + S.dim) ∧ Fits w (dbase + 2 * S.dim) ∧
        Fits w (dbase + 2 * S.dim + S.dim) ∧ Fits w (dbase + 7 * S.dim + h.natDegree) ∧
        S.dim + S.dim = 2 * S.dim ∧ dbase + 2 * S.dim + S.dim = dbase + 3 * S.dim :=
      ⟨hspace.of_le (by omega), hspace.of_le (by omega), hspace.of_le (by omega),
       hspace.of_le (by omega), by omega, by omega⟩
    have hmul_le := Nat.mul_le_mul_right (13 * CSR.m S.dim S.rows + 21 * S.dim + 27)
      (show h.natDegree - 1 ≤ S.dim - 1 by omega)
    by_cases hc0 : h.coeff 0 = 0
    · wram_exec * [h2N_eq, h3n_eq, show z1.mem (dbase + 7 * S.dim + h.natDegree) = 0 by
        simpa [hc0] using hcL_val]
      wram_call (wiedemannPostBMKernelVerify_exec S hmod hspace hcsr_z1 hz1_x
        (by wram_simp [hz1_2]) (by wram_simp [hz1_3]) (by wram_simp; rfl) (by wram_simp; rfl))
        with z4 ⟨hmod4, hz4_x, hz4_st⟩
      wram_simp at hmod4
      refine ⟨by omega, modifies_trans_self hmod1_F (modifies_bsub (by omega) (by omega) hmod4),
        by simpa [hc0] using hz4_x, by simpa [hc0] using hz4_st,
        fun h1' => by rw [hz4_st] at h1'; split_ifs at h1'; omega,
        fun h2' => by
          rw [hz4_st] at h2'
          split_ifs at h2' with hok
          exact decodeVec_eq_of_holdsVec hz4_x ▸ hok,
        fun hdet hsep => False.elim <|
          (hsep_eq hsep ▸ minpolyVec_coeff_zero_ne_zero_of_isUnit_det _ _ hdet) hc0⟩
    · wram_exec * [h2N_eq, h3n_eq, hcL_val, (ZMod.val_ne_zero _).mpr hc0]
      wram_call (wiedemannPostBMNz_exec S hc0 hmod hspace hcsr_z1
        (holdsVec_frame hb (block_disj_right (by omega)) hmod1_F) hz1_x
        (by wram_simp [hz1_2]) (by wram_simp [hz1_3]) (by wram_simp [hz1_4]; rfl)
        (by wram_simp; rfl) (by wram_simp; rfl) (by wram_simp [hcL_val]))
        with z5 ⟨hmod5, hz5_x, hz5_st, hst1, hst2, hok⟩
      wram_simp at hmod5
      exact ⟨by omega, modifies_trans_self hmod1_F hmod5,
        by simpa [hc0] using hz5_x, by simpa [hc0] using hz5_st,
        hst1, hst2, fun _ hsep => hok (hsep_eq hsep)⟩

private theorem packWiedemannOutput_exec {w status : ℕ} (S : SparseModPSystem)
    {xVec : Fin S.dim → ZMod S.modulus}
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 24))
    {x : Data 32} (hcsr : HoldsCSR S x.mem)
    (hx : HoldsVec (CSR.dbase S.dim S.rows + 2 * S.dim) S.dim S.modulus x.mem xVec)
    (hst : x.regs rStatus = status) (_hst_le : status ≤ 2) :
    let dbase := CSR.dbase S.dim S.rows
    let outBase := dbase + 3 * S.dim
    ∃ y, ExecWithin w packWiedemannOutput x y (6 * S.dim + 24) ∧
      Modifies (Block.mk outBase (S.dim + 2)).footprint x.mem y.mem ∧
      y.regs rStatus = status ∧ y.regs rOut = outBase ∧
      HoldsVec (dbase + 2 * S.dim) S.dim S.modulus y.mem xVec ∧
      outputList y.mem (y.regs rOut) =
        status :: (List.finRange S.dim).map fun i => (xVec i).val := by
  dsimp only
  obtain ⟨hfit_1, -, hfit_3, hfit_4, hmem1, hmem_m, hdbase_eq, hfit_n3, hfit_2m, hfit_2mn,
    hfit_db⟩ := csr_dbase_layout S hcsr hmod hspace
  set dbase := CSR.dbase S.dim S.rows
  set outBase := dbase + 3 * S.dim
  obtain ⟨hfit_1n, hfit_2n, hfit_3n, -, -, -, -, -, -, -, -, -, h2n_eq, h3n_eq, -, -, -, -, -⟩ :=
    layout_fits_10n dbase S.dim hspace
  have hfit_n1 : Fits w (S.dim + 1) := hspace.of_le (by omega)
  have hfit_o1 : Fits w (outBase + 1) := hspace.of_le (by dsimp only [outBase]; omega)
  have hfit_o2 : Fits w (outBase + 1 + 1) := hspace.of_le (by dsimp only [outBase]; omega)
  wram_exec * [packWiedemannOutput, hmem1, hmem_m, hdbase_eq, h2n_eq, h3n_eq]
  have hw01 : Modifies (Block.mk outBase (S.dim + 2)).footprint x.mem
      (Function.update (Function.update x.mem outBase (S.dim + 1)) (outBase + 1) status) :=
    modifies_trans_self (Modifies.write_of_owns ⟨by omega, by omega⟩ _)
      (Modifies.write_of_owns ⟨by omega, by omega⟩ _)
  wram_call (callVecCopy (len := S.dim) (srcBase := dbase + 2 * S.dim) (dstBase := outBase + 2)
    hfit_1 hfit_3n (hspace.of_le (by dsimp only [outBase]; omega))
    (Or.inr (by dsimp only [outBase]; omega)) (by wram_simp) (by wram_simp) (by wram_simp; rfl))
    with y ⟨hcop, hmod_c, hfr⟩
  wram_simp at hcop hmod_c
  have hmod_all : Modifies (Block.mk outBase (S.dim + 2)).footprint x.mem y.mem :=
    modifies_trans_self hw01 (modifies_bsub (by omega) (by omega) hmod_c)
  have hy_out : y.regs rOut = outBase := by regs_frame
  refine ⟨by wram_simp; omega, hmod_all, by regs_frame, hy_out,
    holdsVec_frame hx (block_disj_right (by dsimp only [outBase]; omega)) hmod_all, ?_⟩
  rw [hy_out, outputList_eq_iff]
  refine ⟨?_, fun ⟨k, hk⟩ => ?_⟩
  · rw [hmod_c _ (block_not_mem (by omega)),
      Function.update_of_ne (show outBase ≠ outBase + 1 by omega), Function.update_self]
    simp
  · cases k with
    | zero =>
      dsimp only [Block.read]
      rw [show outBase + 1 + 0 = outBase + 1 by omega,
        hmod_c _ (block_not_mem (by omega)), Function.update_self]
      rfl
    | succ j =>
      have hj : j < S.dim := by
        simp only [List.length_cons, List.length_map, List.length_finRange] at hk
        omega
      dsimp only [Block.read]
      rw [show outBase + 1 + (j + 1) = outBase + 2 + j by omega, hcop j hj]
      wram_simp
      rw [hx ⟨j, hj⟩]
      simp [List.getElem_cons_succ]

private theorem wiedemannStreamCore_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    (u : Fin S.dim → ℕ) (hcan : S.IsCanonical) (hu_lt : ∀ i : Fin S.dim, u i < S.modulus)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 24)) :
    let dbase := CSR.dbase S.dim S.rows
    let x₀ : Data 32 := Data.init (encodeWiedemannInput S u)
    ∃ y, ExecWithin w wiedemannStreamCore x₀ y
      (wiedemannStreamTime S.dim (CSR.m S.dim S.rows) S.modulus - (6 * S.dim + 24)) ∧
      Modifies (Block.mk dbase (10 * S.dim + 24)).footprint x₀.mem y.mem ∧
      HoldsCSR S y.mem ∧
      HoldsVec (dbase + 2 * S.dim) S.dim S.modulus y.mem (wiedemannStreamVec S u) ∧
      y.regs rStatus = wiedemannStreamStatus S u ∧
      (y.regs rStatus = 1 → S.toMatrix *ᵥ decodeVec S y = S.toRhs) ∧
      (y.regs rStatus = 2 → decodeVec S y ≠ 0 ∧ S.toMatrix *ᵥ decodeVec S y = 0) ∧
      (IsUnit S.toMatrix.det →
        IsKrylovSeparating S.toMatrix S.toRhs (fun i => (u i : ZMod S.modulus)) →
        y.regs rStatus = 1) := by
  dsimp only
  have hcsr0 := holdsCSR_init_wiedemann S u hcan
  have hb0 := holdsVec_rhs_init_wiedemann S u hcan
  have hu0 := holdsVec_u_init_wiedemann S u hu_lt
  obtain ⟨hfit_1, hfit_2, hfit_3, hfit_4, hmem1, hmem_m, hdbase_eq, hfit_n3, hfit_2m, hfit_2mn,
    hfit_db⟩ := csr_dbase_layout S hcsr0 hmod hspace
  have hmem2 := mem_two_init_wiedemann S u
  set dbase := CSR.dbase S.dim S.rows
  set x₀ : Data 32 := Data.init (encodeWiedemannInput S u)
  let uVec : Fin S.dim → ZMod S.modulus := fun i => (u i : ZMod S.modulus)
  by_cases hn0 : S.dim = 0
  · wram_exec * [wiedemannStreamCore, hmem2, hmem1, hn0]
    have hann1 : AnnihilatesSeq (fun k => (fun i => (u i : ZMod S.modulus)) ⬝ᵥ
        ((S.toMatrix ^ k) *ᵥ S.toRhs)) 1 := fun _ => by simp [dotProduct, hn0]
    have hsp := minpolySeq_spec one_ne_zero hann1
    have hmin1 := Polynomial.eq_one_of_monic_natDegree_zero hsp.1 (Nat.le_zero.mp <| by
      simpa using Polynomial.natDegree_le_of_dvd ((hsp.2 1).mp hann1) one_ne_zero)
    exact ⟨by unfold wiedemannStreamTime spmvTime; omega, by wram_simp [Modifies.refl],
      hcsr0, fun i => Fin.elim0 (hn0 ▸ i),
      by simp [wiedemannStreamStatus, hmin1,
        (funext fun i => Fin.elim0 (hn0 ▸ i) : S.toMatrix *ᵥ wiedemannStreamVec S u = S.toRhs)],
      fun _ => funext fun i => Fin.elim0 (hn0 ▸ i),
      fun h2' => by wram_simp at h2', fun _ _ => by wram_simp⟩
  · have hn_pos : 0 < S.dim := Nat.pos_of_ne_zero hn0
    obtain ⟨hfit_1n, hfit_2n, hfit_3n, hfit_4n, hfit_5n, -, -, -, -, -, -, -,
      h2n_eq, h3n_eq, h4n_eq, -, -, -, -⟩ := layout_fits_10n dbase S.dim hspace
    wram_exec * [wiedemannStreamCore, hmem2, hmem1, hn0, hmem_m, hdbase_eq, h2n_eq, h3n_eq, h4n_eq]
    wram_call (callVecCopy (len := S.dim) (srcBase := dbase) (dstBase := dbase + 3 * S.dim)
      hfit_1 hfit_1n hfit_4n (Or.inr (by omega)) (by wram_simp) (by wram_simp) (by wram_simp))
      with z1 ⟨hcop1, hmod1, hfr1⟩
    wram_simp at hcop1 hmod1
    have hu_z1 := holdsVec_frame hu0 (block_disj_right (by omega)) hmod1
    have hv_z1 : HoldsVec (dbase + 3 * S.dim) S.dim S.modulus z1.mem S.toRhs := fun i =>
      (hcop1 i.val i.isLt).trans (hb0 i)
    wram_exec *
    wram_call (callDotProd hmod (hspace.of_le (by omega)) hfit_4n hu_z1 hv_z1
      (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp))
      with z2 ⟨hdot0, hz2_mem, hfr2⟩
    wram_simp at hz2_mem
    have hfit_2N : Fits w (S.dim + S.dim) := hspace.of_le (by omega)
    wram_exec * [show dbase + 4 * S.dim + S.dim = dbase + 5 * S.dim by omega,
      show S.dim + S.dim = 2 * S.dim by omega, hdot0]
    have hw_s0 := Modifies.write_of_owns (base := dbase + 5 * S.dim) (n := 1)
      (a := dbase + 5 * S.dim) ⟨by omega, by omega⟩ (m := z1.mem) (uVec ⬝ᵥ S.toRhs).val
    wram_call (wiedemannPass1_exec S hn_pos hmod hspace
      (by simpa [hz2_mem] using holdsCSR_frame (holdsCSR_frame hcsr0 (block_disj_ge (by omega))
        hmod1) (block_disj_ge (by omega)) hw_s0)
      (by simpa [hz2_mem] using holdsVec_frame hu_z1 (block_disj_right (by omega)) hw_s0)
      (by simpa [hz2_mem] using holdsVec_frame hv_z1 (block_disj_right (by omega)) hw_s0)
      (by wram_simp [hz2_mem]) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame)
      (by wram_simp; rfl) (by regs_frame) (by regs_frame) (by wram_simp) (by wram_simp))
      with z3 ⟨hseq3, hmod3, h3_2, h3_3, h3_4, h3_5, h3_6⟩
    wram_simp [hz2_mem] at hmod3
    rw [show CSR.dbase S.dim S.rows = dbase from rfl] at h3_4 h3_5 h3_6
    have hann_mv := annihilatesSeq_proj_minpolyVec S.toMatrix S.toRhs uVec
    let h := minpolySeq (fun k => uVec ⬝ᵥ ((S.toMatrix ^ k) *ᵥ S.toRhs))
    have hspec := minpolySeq_spec (minpolyVec_monic S.toMatrix S.toRhs).ne_zero hann_mv
    have hdeg_le : h.natDegree ≤ S.dim := (Polynomial.natDegree_le_of_dvd ((hspec.2 _).mp hann_mv)
      (minpolyVec_monic _ _).ne_zero).trans (natDegree_minpolyVec_le _ _)
    obtain ⟨hf6, hf7, hf8, hf81, hf91, hf92⟩ : Fits w (dbase + 5 * S.dim + S.dim) ∧
        Fits w (dbase + 5 * S.dim + S.dim + S.dim) ∧ Fits w (dbase + 7 * S.dim + S.dim) ∧
        Fits w (dbase + 7 * S.dim + S.dim + 1) ∧ Fits w (dbase + 8 * S.dim + 1 + S.dim) ∧
        Fits w (dbase + 8 * S.dim + 1 + S.dim + 1) :=
      ⟨hspace.of_le (by omega), hspace.of_le (by omega), hspace.of_le (by omega),
       hspace.of_le (by omega), hspace.of_le (by omega), hspace.of_le (by omega)⟩
    wram_exec * [show dbase + 5 * S.dim + S.dim + S.dim = dbase + 7 * S.dim by omega,
      show dbase + 7 * S.dim + S.dim + 1 = dbase + 8 * S.dim + 1 by omega,
      show dbase + 8 * S.dim + 1 + S.dim + 1 = dbase + 9 * S.dim + 2 by omega, h2n_eq]
    wram_call (callBM (seqBase := dbase + 5 * S.dim) (cBase := dbase + 7 * S.dim)
      (bBase := dbase + 8 * S.dim + 1) (tBase := dbase + 9 * S.dim + 2) hspec.1 hspec.2 hdeg_le hmod
      (hspace.of_le (by omega)) (by omega) (by omega) (by omega) (by simpa using hseq3)
      (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp))
      with z4 ⟨h4_L, h4_C, hmod4, hfr4⟩
    wram_simp at h4_C hmod4
    have hmod_z4 : Modifies (Block.mk (dbase + 3 * S.dim) (7 * S.dim + 3)).footprint x₀.mem
        z4.mem := modifies_trans_self (modifies_trans_self (modifies_trans_self
      (modifies_bsub le_rfl (by omega) hmod1) (modifies_bsub (by omega) (by omega) hw_s0))
      (modifies_bsub le_rfl (by omega) hmod3)) (modifies_bsub (by omega) (by omega) hmod4)
    wram_exec * [h2n_eq, h3n_eq]
    wram_call (wiedemannPostBM_exec S hn_pos hspec.1 hdeg_le hspec.2 hmod hspace
      (holdsCSR_frame hcsr0 (block_disj_ge (by omega)) hmod_z4)
      (holdsVec_frame hb0 (block_disj_right (by omega)) hmod_z4) h4_C
      (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by wram_simp; rfl)
      (by regs_frame) (by wram_simp [h4_L])) with y ⟨hmod5, hy_x, hy_st, hst1, hst2, hdet_ok⟩
    wram_simp at hmod5
    have hmod_all : Modifies (Block.mk dbase (10 * S.dim + 24)).footprint x₀.mem y.mem :=
      modifies_trans_self (modifies_bsub (by omega) (by omega) hmod_z4)
        (modifies_bsub (by omega) (by omega) hmod5)
    refine ⟨Nat.le_sub_of_add_le (le_trans ((Nat.add_le_add_right (wiedemann_stream_sum_le S.dim
        (CSR.m S.dim S.rows) h.natDegree (Nat.log 2 S.modulus)) (6 * S.dim + 24)).trans
        (le_of_eq (by ring))) (wiedemann_time_arith hn_pos hdeg_le prime_one_le_log2)),
      hmod_all, holdsCSR_frame hcsr0 (block_disj_ge le_rfl) hmod_all, hy_x, ?_, hst1, hst2, hdet_ok⟩
    by_cases hc0 : (minpolySeq fun k => (fun i => (u i : ZMod S.modulus)) ⬝ᵥ
      ((S.toMatrix ^ k) *ᵥ S.toRhs)).coeff 0 = 0 <;>
      simpa [wiedemannStreamStatus, wiedemannStreamVec, uVec, hc0] using hy_st

/-- **Single-Projection Two-Pass Streaming Wiedemann Execution (`O(n + m)` Space,
`O((n + 1)(n + m) + (n + 1) log p)` Time).** Starts from standard
`Data.init (encodeWiedemannInput S u)` (all registers initially `0`, `mem 0 = input.length`) under
word-width bounds `Fits w (p^2 + p + 4)` and `Fits w (CSR.dbase n rows + 10 * n + 24)`, preserves
CSR input `[0, dbase)`, touches at most `10 * S.dim + 24` scratch words, packs the canonical `< p`
length-prefixed output list `wiedemannStreamOutput S u` at `rOut`, unconditionally certifies
`A *ᵥ x = b` on `status = 1` and `z ≠ 0 ∧ A *ᵥ z = 0` on `status = 2`, and succeeds with
`status = 1` whenever `IsUnit S.toMatrix.det` and `IsKrylovSeparating S.toMatrix S.toRhs u`
(universally non-vacuous by `exists_isKrylovSeparating`). -/
theorem wiedemannStreamCode_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    (u : Fin S.dim → ℕ) (hcan : S.IsCanonical) (hu_lt : ∀ i : Fin S.dim, u i < S.modulus)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 24)) :
    ∃ y, ExecWithin w wiedemannStreamCode (Data.init (encodeWiedemannInput S u)) y
      (wiedemannStreamTime S.dim (CSR.m S.dim S.rows) S.modulus) ∧
      Modifies (Block.mk (CSR.dbase S.dim S.rows) (10 * S.dim + 24)).footprint
        (Data.init (encodeWiedemannInput S u) : Data 32).mem y.mem ∧
      y.regs rOut = CSR.dbase S.dim S.rows + 3 * S.dim ∧
      outputList y.mem (y.regs rOut) = wiedemannStreamOutput S u ∧
      (∀ i : Fin S.dim, y.mem (CSR.dbase S.dim S.rows + 2 * S.dim + i.val) < S.modulus) ∧
      (y.regs rStatus = 1 → S.toMatrix *ᵥ decodeVec S y = S.toRhs) ∧
      (y.regs rStatus = 2 → decodeVec S y ≠ 0 ∧ S.toMatrix *ᵥ decodeVec S y = 0) ∧
      (IsUnit S.toMatrix.det →
        IsKrylovSeparating S.toMatrix S.toRhs (fun i => (u i : ZMod S.modulus)) →
        y.regs rStatus = 1) := by
  have hst_le : wiedemannStreamStatus S u ≤ 2 := by
    unfold wiedemannStreamStatus; dsimp only; split_ifs <;> omega
  obtain ⟨z, he1, hmod1, hcsr1, hx1, hst1, hok1, hok2, hdet_ok⟩ :=
    wiedemannStreamCore_exec S u hcan hu_lt hmod hspace
  obtain ⟨y, he2, hmod2, hy_st, hy_out, hy_x, hy_list⟩ :=
    packWiedemannOutput_exec S hmod hspace hcsr1 hx1 hst1 hst_le
  have hge : 6 * S.dim + 24 ≤ wiedemannStreamTime S.dim (CSR.m S.dim S.rows) S.modulus := by
    unfold wiedemannStreamTime spmvTime
    have h1 : 6 * S.dim + 24 ≤
        (3 * S.dim + 2) * (19 * CSR.m S.dim S.rows + 14 * S.dim + 12) + 120 := by
      nlinarith
    omega
  have hdec_eq : decodeVec S y = decodeVec S z := by
    rw [decodeVec_eq_of_holdsVec hy_x, decodeVec_eq_of_holdsVec hx1]
  refine ⟨y, (he1.seq he2).mono (by omega),
    modifies_trans_self hmod1 (modifies_bsub (by omega) (by omega) hmod2),
    hy_out, hy_list, fun i => by rw [hy_x i]; exact ZMod.val_lt _,
    fun h1 => hdec_eq ▸ hok1 (by omega),
    fun h2 => hdec_eq ▸ hok2 (by omega),
    fun hdet hsep => by rw [hy_st, ← hst1]; exact hdet_ok hdet hsep⟩

/-- **Compiled Single-Projection Streaming Wiedemann (`ExecutesList` from `State.init`).**
Halts within `wiedemannStreamTime n m p + 1 = O((n + 1)(n + m) + (n + 1) log p)` instructions
(including the final `halt`) returning `wiedemannStreamOutput S u` as a length-prefixed canonical
`< p` array. -/
theorem wiedemannStreamProgram_executesList {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    (u : Fin S.dim → ℕ) (hcan : S.IsCanonical) (hu_lt : ∀ i : Fin S.dim, u i < S.modulus)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 24)) :
    ∃ steps ≤ wiedemannStreamTime S.dim (CSR.m S.dim S.rows) S.modulus + 1,
      ExecutesList w wiedemannStreamProgram (State.init (encodeWiedemannInput S u))
        (wiedemannStreamOutput S u) steps := by
  obtain ⟨y, ⟨steps, hsteps, hexec⟩, -, hy_out, hy_list, -, -, -, -⟩ :=
    wiedemannStreamCode_exec S u hcan hu_lt hmod hspace
  have hfit_out : Fits w (y.regs rOut + (outputList y.mem (y.regs rOut)).length) := by
    rw [hy_list, hy_out]
    simp only [wiedemannStreamOutput, List.length_cons, List.length_map, List.length_finRange]
    exact hspace.of_le (by omega)
  refine ⟨steps + 1, Nat.add_le_add_right hsteps 1, ?_⟩
  have hex := hexec.executesList rOut hfit_out
  rwa [hy_list] at hex

/-- Fixed-program `Program.ComputesListInTime` certificate for single-projection streaming
Wiedemann (`O((n + 1)(n + m) + (n + 1) log p)` time, `O(n + m)` space). -/
theorem wiedemannStreamProgram_computesListInTime :
    wiedemannStreamProgram.ComputesListInTime
      (fun _ (inst : WiedemannInstance) => encodeWiedemannInput inst.system inst.proj)
      (fun inst _ =>
        wiedemannStreamTime inst.system.dim (CSR.m inst.system.dim inst.system.rows)
          inst.system.modulus + 1)
      (fun inst w =>
        inst.system.IsCanonical ∧
        (∀ i : Fin inst.system.dim, inst.proj i < inst.system.modulus) ∧
        Fits w (inst.system.modulus * inst.system.modulus + inst.system.modulus + 4) ∧
        Fits w (CSR.dbase inst.system.dim inst.system.rows + 10 * inst.system.dim + 24))
      (fun inst =>
        haveI : Fact inst.system.modulus.Prime := ⟨inst.modulusPrime⟩
        wiedemannStreamOutput inst.system inst.proj) := by
  rintro inst w ⟨hcan, hu_lt, hmod, hspace⟩ _
  have : Fact inst.system.modulus.Prime := ⟨inst.modulusPrime⟩
  obtain ⟨steps, hle, hex⟩ :=
    wiedemannStreamProgram_executesList inst.system inst.proj hcan hu_lt hmod hspace
  exact ⟨steps, hex, hle⟩

/-- `wiedemannStreamProgram` does not read the machine word width (`width%`). -/
theorem not_readsWidth_wiedemannStreamProgram : ¬ wiedemannStreamProgram.ReadsWidth := by
  apply Code.not_readsWidth_program
  decide +kernel

/-- `wiedemannStreamProgram` is deterministic (`rand`-free). -/
theorem isRandFree_wiedemannStreamProgram : wiedemannStreamProgram.IsRandFree := by
  rw [wiedemannStreamProgram, Code.isRandFree_program]
  decide +kernel

/-! ## Headline 4: Unconditional Coordinate-Adaptive Krylov Solver (`O(n + m)` Space) -/

private theorem minpolyVec_mulVec_aeval {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) {f : K[X]}
    (hf_mon : f.Monic) (hf_dvd : f ∣ minpolyVec A b) :
    f * minpolyVec A ((Polynomial.aeval A f).mulVec b) = minpolyVec A b := by
  obtain ⟨q, hq⟩ := hf_dvd
  have hq_mon : q.Monic := by
    have hmon := minpolyVec_monic A b; rw [hq] at hmon; exact hf_mon.of_mul_monic_left hmon
  have hq_eq : q = minpolyVec A ((Polynomial.aeval A f).mulVec b) := by
    refine minpolyVec_eq_of_monic_iff A _ hq_mon fun g => ?_
    rw [mulVec_mulVec, ← map_mul, aeval_mulVec_eq_zero_iff, hq, mul_comm f q]
    exact mul_dvd_mul_iff_right hf_mon.ne_zero
  rw [← hq_eq, ← hq]

private def revCopyCode : Code .standard 7 :=
  let rD : Fin 7 := 0; let rSrc : Fin 7 := 1; let rDst : Fin 7 := 2
  let rJ : Fin 7 := 3; let rLim : Fin 7 := 4; let rAddr : Fin 7 := 5; let rOne : Fin 7 := 6
  ram[
    rOne ← #1; rJ ← #0; rLim ← rD + rOne;
    while rJ < rLim do [
      rAddr ← rD - rJ; rAddr ← rSrc + rAddr; rAddr ← *rAddr;
      *rDst ← rAddr; rDst ← rDst + rOne; rJ ← rJ + rOne
    ]
  ]

private theorem revCopyCode_exec {w p d srcBase dstBase : ℕ} [Fact p.Prime]
    {f : Polynomial (ZMod p)} (hf1 : Fits w 1)
    (hs : Fits w (srcBase + d + 1)) (hd : Fits w (dstBase + d + 1))
    (hdisj : dstBase + d + 1 ≤ srcBase ∨ srcBase + d + 1 ≤ dstBase)
    {x : Data 7} (hf : HoldsPoly srcBase d p x.mem f)
    (r0 : x.regs 0 = d) (r1 : x.regs 1 = srcBase) (r2 : x.regs 2 = dstBase) :
    ∃ y, ExecWithin w revCopyCode x y (8 * d + 13) ∧
      (∀ j ≤ d, y.mem (dstBase + j) = ((revPoly d f).coeff j).val) ∧
      Modifies (Block.mk dstBase (d + 1)).footprint x.mem y.mem := by
  have hfit_d1 : Fits w (d + 1) := hs.of_le (by omega)
  wram_exec * [revCopyCode]
  let P (j : ℕ) (z : Data 7) : Prop :=
    j ≤ d + 1 ∧ z.regs 0 = d ∧ z.regs 1 = srcBase ∧ z.regs 2 = dstBase + j ∧
    z.regs 4 = d + 1 ∧ z.regs 6 = 1 ∧
    (∀ k < j, z.mem (dstBase + k) = (f.coeff (d - k)).val) ∧
    Modifies (Block.mk dstBase (d + 1)).footprint x.mem z.mem
  refine WP.of_spec (ExecWithin.loop_count (N := d + 1) (T := 6) P
    (fun _ hz => hz.2.2.2.2.1) ?_ ?_ ?_) ?_
  · rintro z ⟨hj_le, hz0, hz1, hz2, hz4, hz6, hcop, hzm⟩ hj_lt
    set j := z.regs 3
    have hs_val : z.mem (srcBase + (d - z.regs 3)) = (f.coeff (d - j)).val := by
      rw [hzm _ (block_not_mem (by omega))]
      exact hf.2 (d - j) (by omega)
    have hf_dj : Fits w (d - j) := hs.of_le (by omega)
    have hf_sdj : Fits w (srcBase + (d - j)) := hs.of_le (by omega)
    have hf_dst1 : Fits w (dstBase + j + 1) := hd.of_le (by omega)
    have hf_j1 : Fits w (j + 1) := hs.of_le (by omega)
    wram_exec * [hs_val]
    dsimp only [P]
    wram_simp *
    have hw : Modifies (Block.mk dstBase (d + 1)).footprint z.mem
        (Function.update z.mem (dstBase + j) (f.coeff (d - j)).val) :=
      Modifies.write_of_owns ⟨by omega, by omega⟩ _
    refine ⟨⟨by omega, by omega, fun k hk => ?_, modifies_trans_self hzm hw⟩, rfl⟩
    dsimp only [Data.write, Data.set]
    by_cases hkj : k = j
    · subst hkj
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne (by omega)]
      exact hcop k (by omega)
  · wram_simp
  · dsimp only [P]
    wram_simp *
    exact ⟨fun _ h => False.elim h, Modifies.refl _ _⟩
  · rintro y ⟨⟨-, -, -, -, -, -, hcop, hym⟩, -⟩
    refine ⟨by wram_simp; omega, fun j hj => ?_, hym⟩
    rw [hcop j (by omega), revPoly_coeff]
    simp [hj]

private def adaptiveSeqBody : Code .standard 32 :=
  let rP : Fin 32 := 2; let rN : Fin 32 := 3; let rI0 : Fin 32 := 4
  let rSeq : Fin 32 := 5; let rX : Fin 32 := 6; let rV : Fin 32 := 7; let rK : Fin 32 := 8
  let rS0 : Fin 32 := 11; let rS1 : Fin 32 := 12; let rS2 : Fin 32 := 13; let rS3 : Fin 32 := 14
  ram[
    rS0 ← rX + rI0; rS0 ← *rS0; rS1 ← rSeq + rK; *rS1 ← rS0; rS0 ← rN; rS1 ← rP; rS2 ← rX; rS3 ← rV;
    ⟪spmvCode.rename (embed11 (by decide))⟫;
    rS0 ← rX; rX ← rV; rV ← rS0; rS0 ← #1; rK ← rK + rS0
  ]

private theorem adaptiveSeqLoop_exec {w M : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    {yVec : Fin S.dim → ZMod S.modulus} {i₀ : Fin S.dim} (hM_le : M ≤ S.dim)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 32))
    {x : Data 32} (hcsr : HoldsCSR S x.mem)
    (hx0 : HoldsVec (CSR.dbase S.dim S.rows + 2 * S.dim) S.dim S.modulus x.mem yVec)
    (h2 : x.regs 2 = S.modulus) (h3 : x.regs 3 = S.dim) (h4 : x.regs 4 = i₀.val)
    (h5 : x.regs 5 = CSR.dbase S.dim S.rows + 4 * S.dim)
    (h6 : x.regs 6 = CSR.dbase S.dim S.rows + 2 * S.dim)
    (h7 : x.regs 7 = CSR.dbase S.dim S.rows + 3 * S.dim)
    (h8 : x.regs 8 = 0) (h9 : x.regs 9 = 2 * M) :
    ∃ y, ExecWithin w (.loop (.lt 8 9) adaptiveSeqBody) x y
        (2 * M * (13 * CSR.m S.dim S.rows + 10 * S.dim + 24) + 2) ∧
      HoldsSeq (CSR.dbase S.dim S.rows + 4 * S.dim) (2 * M) S.modulus y.mem
        (fun k => ((S.toMatrix ^ k) *ᵥ yVec) i₀) ∧
      Modifies (Block.mk (CSR.dbase S.dim S.rows + 2 * S.dim) (4 * S.dim)).footprint x.mem y.mem ∧
      y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 2 = S.modulus ∧
      y.regs 3 = S.dim ∧ y.regs 5 = CSR.dbase S.dim S.rows + 4 * S.dim := by
  set dbase := CSR.dbase S.dim S.rows
  let F := (Block.mk (dbase + 2 * S.dim) (4 * S.dim)).footprint
  have hfit_1 : Fits w 1 := hmod.of_le (by nlinarith)
  have hx_f : Fits w (dbase + 2 * S.dim + S.dim) := hspace.of_le (by omega)
  have hv_f : Fits w (dbase + 2 * S.dim + S.dim + S.dim) := hspace.of_le (by omega)
  let P (k : ℕ) (z : Data 32) : Prop :=
    z.regs 9 = 2 * M ∧ k ≤ 2 * M ∧ z.regs 0 = x.regs 0 ∧ z.regs 1 = x.regs 1 ∧
    z.regs 2 = S.modulus ∧ z.regs 3 = S.dim ∧ z.regs 4 = i₀.val ∧
    z.regs 5 = dbase + 4 * S.dim ∧
    ((z.regs 6 = dbase + 2 * S.dim ∧ z.regs 7 = dbase + 2 * S.dim + S.dim) ∨
     (z.regs 6 = dbase + 2 * S.dim + S.dim ∧ z.regs 7 = dbase + 2 * S.dim)) ∧
    HoldsVec (z.regs 6) S.dim S.modulus z.mem ((S.toMatrix ^ k) *ᵥ yVec) ∧
    HoldsSeq (dbase + 4 * S.dim) k S.modulus z.mem
      (fun j => ((S.toMatrix ^ j) *ᵥ yVec) i₀) ∧
    Modifies F x.mem z.mem
  refine WP.exists_execWithin (WP.of_spec (ExecWithin.loop_count (N := 2 * M)
    (T := 13 * CSR.m S.dim S.rows + 10 * S.dim + 22) P (fun _ hz => hz.1) ?_ (by rw [h8]; omega) ?_)
    ?_)
  · rintro z ⟨hz9, hk_le, h0, h1, hz2, hz3, hz4, hz5, hxv, hv_cur, hseq_cur, hzm⟩ hk_lt
    set k := z.regs 8 with hk
    obtain ⟨hf6, hf7, hxv_d, hv_ge, hv_sub, hxv_swap⟩ :=
      pingPong_bounds (bF := dbase + 2 * S.dim) (lF := 4 * S.dim) hxv hx_f hv_f le_rfl (by omega)
    have hf_xi0 : Fits w (z.regs 6 + i₀.val) := hf6.of_le (by omega)
    have hf_sqk : Fits w (dbase + 4 * S.dim + k) := hspace.of_le (by omega)
    have hxi0_val : z.mem (z.regs 6 + i₀.val) = (((S.toMatrix ^ k) *ᵥ yVec) i₀).val := hv_cur i₀
    have hw_sq : Modifies (Block.mk (dbase + 4 * S.dim + k) 1).footprint z.mem
        (Function.update z.mem (dbase + 4 * S.dim + k) (((S.toMatrix ^ k) *ᵥ yVec) i₀).val) :=
      Modifies.write_of_owns ⟨by omega, by omega⟩ _
    have hcsr_w := holdsCSR_frame (holdsCSR_frame hcsr (block_disj_ge (by omega)) hzm)
      (block_disj_ge (by omega)) hw_sq
    have hv_w := holdsVec_frame hv_cur
      (block_disj_right (by rcases hxv with ⟨a', -⟩ | ⟨a', -⟩ <;> omega)) hw_sq
    refine WP.exists_execWithin ?_
    wram_exec * [adaptiveSeqBody, hxi0_val]
    wram_call (callSpmv S hmod (hspace.of_le (by omega)) hf6 hf7 (by omega) hxv_d
      (by simpa using hcsr_w) (by simpa using hv_w)
      (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp))
      with z1 ⟨hv_next, hmod1, hfr1⟩
    wram_simp at hv_next hmod1
    have hf_k1 : Fits w (k + 1) := hspace.of_le (by omega)
    wram_exec *
    refine ⟨?_, by wram_simp [hk]⟩
    dsimp only [P]
    rw [mulVec_mulVec, ← pow_succ'] at hv_next
    wram_simp *
    refine ⟨by omega, hxv_swap, hv_next, fun j hj => ?_,
      modifies_trans_self (modifies_trans_self hzm (modifies_bsub (by omega) (by omega) hw_sq))
        (modifies_subset hv_sub hmod1)⟩
    rw [hmod1 _ (block_not_mem (by rcases hxv with ⟨-, b⟩ | ⟨-, b⟩ <;> omega))]
    by_cases hjk : j = k
    · subst hjk
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne (by omega)]
      exact hseq_cur j (by omega)
  · dsimp only [P]
    rw [h8]
    refine ⟨h9, Nat.zero_le _, rfl, rfl, h2, h3, h4, h5, Or.inl ⟨h6, by rw [h7]; omega⟩, ?_,
      fun _ h => absurd h (Nat.not_lt_zero _), Modifies.refl _ _⟩
    rw [h6]
    simpa using hx0
  · rintro y ⟨⟨-, -, hy0, hy1, hy2, hy3, -, hy5, -, -, hyseq, hym⟩, -⟩
    have h24 : 13 * CSR.m S.dim S.rows + 10 * S.dim + 22 + 2 =
        13 * CSR.m S.dim S.rows + 10 * S.dim + 24 := by omega
    exact ⟨by simp only [h8, Nat.sub_zero, h24]; exact le_rfl,
      hyseq, hym, hy0, hy1, hy2, hy3, hy5⟩

private def adaptiveRoundSeq : Code .standard 32 :=
  let rN : Fin 32 := 3; let rDbase : Fin 32 := 4; let rY : Fin 32 := 5; let rX : Fin 32 := 6
  let rSeq : Fin 32 := 8; let rI0 : Fin 32 := 9
  let rS0 : Fin 32 := 11; let rS1 : Fin 32 := 12; let rS2 : Fin 32 := 13
  ram[
    rS0 ← rN; rS1 ← rY; rS2 ← rX; ⟪vecCopyCode.rename (embed11 (by decide))⟫;
    rStatus ← rDbase; rDbase ← rI0; rY ← rSeq; rSeq ← #0; rI0 ← rN - rDeg; rI0 ← rI0 + rI0;
    while rSeq < rI0 do [ ⟪adaptiveSeqBody⟫ ]
  ]

private def adaptiveRoundOnlyBM : Code .standard 32 :=
  let rP : Fin 32 := 2; let rN : Fin 32 := 3; let rDbase : Fin 32 := 4
  let rY : Fin 32 := 5; let rX : Fin 32 := 6; let rV : Fin 32 := 7
  let rSeq : Fin 32 := 8; let rF : Fin 32 := 10
  let rS0 : Fin 32 := 11; let rS1 : Fin 32 := 12; let rS2 : Fin 32 := 13
  let rS3 : Fin 32 := 14; let rS4 : Fin 32 := 15; let rS5 : Fin 32 := 16; let rS6 : Fin 32 := 17
  ram[
    rDbase ← rStatus; rY ← rDbase + rN; rX ← rY + rN; rV ← rX + rN;
    rSeq ← rV + rN; rF ← rSeq + rN; rF ← rF + rN; rS0 ← rN - rDeg; rS1 ← rP; rS2 ← rSeq;
    rS3 ← rF + rN; rS6 ← #1; rS3 ← rS3 + rS6; rS4 ← rS3 + rN; rS4 ← rS4 + rS6;
    rS5 ← rS4 + rN; rS5 ← rS5 + rS6;
    ⟪berlekampMasseyCode.rename (embed11 (by decide))⟫
  ]

private def adaptiveRoundHorner : Code .standard 32 :=
  let rN : Fin 32 := 3; let rDbase : Fin 32 := 4; let rY : Fin 32 := 5
  let rX : Fin 32 := 6; let rV : Fin 32 := 7; let rSeq : Fin 32 := 8; let rF : Fin 32 := 10
  let rS0 : Fin 32 := 11; let rS1 : Fin 32 := 12; let rS2 : Fin 32 := 13; let rS6 : Fin 32 := 17
  ram[
    rStatus ← rS6; rDbase ← rY; rY ← rX; rX ← rV;
    rV ← rF + rN; rS0 ← #1; rV ← rV + rS0; rSeq ← rStatus;
    ⟪hornerRevCode⟫;
    rDbase ← rDbase - rN; rY ← rDbase + rN; rX ← rY + rN; rV ← rX + rN;
    rSeq ← rV + rN; rF ← rSeq + rN; rF ← rF + rN;
    rS0 ← rN; rS1 ← rX; rS2 ← rY; ⟪vecCopyCode.rename (embed11 (by decide))⟫
  ]

private def adaptiveRoundUpdate : Code .standard 32 :=
  let rP : Fin 32 := 2; let rN : Fin 32 := 3; let rY : Fin 32 := 5
  let rI0 : Fin 32 := 9; let rF : Fin 32 := 10
  let rS0 : Fin 32 := 11; let rS1 : Fin 32 := 12; let rS2 : Fin 32 := 13
  let rS3 : Fin 32 := 14; let rS4 : Fin 32 := 15; let rS5 : Fin 32 := 16; let rS6 : Fin 32 := 17
  ram[
    rS0 ← rP; rS1 ← rDeg; rS2 ← rStatus; rS3 ← rF; rS4 ← rF + rN; rS6 ← #1; rS4 ← rS4 + rS6;
    rS5 ← rS4 + rN; rS5 ← rS5 + rS6; rS5 ← rS5 + rN; rS5 ← rS5 + rS6;
    ⟪polyMulCode.rename (embed11 (by decide))⟫;
    rDeg ← rDeg + rStatus; rS0 ← rN; rS1 ← rY; ⟪findNonzeroCode.rename (embed11 (by decide))⟫;
    rI0 ← rS2
  ]

private def adaptiveRoundBody : Code .standard 32 :=
  Code.seq adaptiveRoundSeq
    (Code.seq adaptiveRoundOnlyBM (Code.seq adaptiveRoundHorner adaptiveRoundUpdate))

private def adaptivePostLoop : Code .standard 32 :=
  let rP : Fin 32 := 2; let rN : Fin 32 := 3; let rDbase : Fin 32 := 4
  let rY : Fin 32 := 5; let rX : Fin 32 := 6; let rV : Fin 32 := 7
  let rSeq : Fin 32 := 8; let rF : Fin 32 := 10
  let rS0 : Fin 32 := 11; let rS1 : Fin 32 := 12; let rS2 : Fin 32 := 13; let rS3 : Fin 32 := 14
  ram[
    rS0 ← #0;
    if rDeg = rS0 then [
      rS0 ← rN; rS1 ← rX; ⟪vecZeroCode.rename (embed11 (by decide))⟫; rStatus ← #1
    ] else [
      -- Reverse `F[0 .. d]` into `C[0 .. d]` (`C = F + n + 1`)
      rS0 ← rDeg; rS1 ← rF; rS2 ← rF + rN; rS3 ← #1; rS2 ← rS2 + rS3;
      ⟪revCopyCode.rename (embed11 (by decide))⟫;
      -- Evaluate `x ← (f.divX)(A) *ᵥ b` via `hornerRevCode` (`4=b, 5=x, 6=v, 7=C, 8=d-1`)
      rY ← rX; rX ← rV; rV ← rF + rN; rS0 ← #1; rV ← rV + rS0; rSeq ← rDeg - rS0;
      ⟪hornerRevCode⟫;
      -- Restore `rX = dbase + 2n`, `rF = dbase + 6n`, load `f0 = F[0]`
      rX ← rDbase + rN; rX ← rX + rN; rF ← rX + rN; rF ← rF + rN; rF ← rF + rN; rF ← rF + rN;
      rS0 ← *rF; rS1 ← #0;
      if rS0 = rS1 then [
        rStatus ← #2
      ] else [
        ⟪wiedemannPostBMScale⟫; rStatus ← #1
      ]
    ]
  ]

private def packAdaptiveOutput : Code .standard 32 :=
  let rN : Fin 32 := 4; let rDbase : Fin 32 := 5; let rX : Fin 32 := 6
  let rF : Fin 32 := 7; let rDst : Fin 32 := 8
  let rS0 : Fin 32 := 11; let rS1 : Fin 32 := 12; let rS2 : Fin 32 := 13
  ram[
    rS0 ← #1; rN ← *rS0;
    rS1 ← #3; rS1 ← rN + rS1; rS2 ← *rS1;
    rDbase ← rS2 + rS2; rDbase ← rDbase + rN; rS1 ← #4; rDbase ← rDbase + rS1;
    rX ← rDbase + rN; rX ← rX + rN;
    rF ← rX + rN; rF ← rF + rN; rF ← rF + rN; rF ← rF + rN;
    rOut ← rF + rN; rS0 ← #1; rOut ← rOut + rS0;
    rS1 ← rN + rDeg; rS2 ← #3; rS1 ← rS1 + rS2; *rOut ← rS1;
    rDst ← rOut + rS0; *rDst ← rStatus;
    rDst ← rDst + rS0; *rDst ← rDeg;
    rDst ← rDst + rS0;
    rS0 ← rN; rS1 ← rX; rS2 ← rDst;
    ⟪vecCopyCode.rename (embed11 (by decide))⟫;
    rS0 ← #1; rS0 ← rDeg + rS0; rS1 ← rF; rS2 ← rDst + rN;
    ⟪vecCopyCode.rename (embed11 (by decide))⟫
  ]

private def adaptiveKrylovCore : Code .standard 32 :=
  let rN : Fin 32 := 3; let rDbase : Fin 32 := 4; let rY : Fin 32 := 5
  let rX : Fin 32 := 6; let rV : Fin 32 := 7; let rSeq : Fin 32 := 8
  let rI0 : Fin 32 := 9; let rF : Fin 32 := 10
  let rS0 : Fin 32 := 11; let rS1 : Fin 32 := 12; let rS2 : Fin 32 := 13; let rS3 : Fin 32 := 14
  ram[
    rS0 ← #2; rMod ← *rS0;
    rStatus ← #0; rDeg ← #0; rS0 ← #1; rN ← *rS0; rS1 ← #0;
    if rN = rS1 then [
      rS2 ← #3; rS3 ← *rS2; rDbase ← rS3 + rS3; rS2 ← #4; rDbase ← rDbase + rS2;
      rS0 ← #1; *rDbase ← rS0; rStatus ← #1
    ] else [
      rS2 ← #3; rS2 ← rN + rS2; rS3 ← *rS2;
      rDbase ← rS3 + rS3; rDbase ← rDbase + rN; rS2 ← #4; rDbase ← rDbase + rS2;
      rY ← rDbase + rN; rX ← rY + rN; rV ← rX + rN; rSeq ← rV + rN; rF ← rSeq + rN; rF ← rF + rN;
      -- Initialize `F[0] ← 1` (`f = 1`, `d = 0`), `y ← b`
      rS0 ← #1; *rF ← rS0;
      rS0 ← rN; rS1 ← rDbase; rS2 ← rY; ⟪vecCopyCode.rename (embed11 (by decide))⟫;
      rS0 ← rN; rS1 ← rY; ⟪findNonzeroCode.rename (embed11 (by decide))⟫; rI0 ← rS2;
      while rI0 < rN do [ ⟪adaptiveRoundBody⟫ ];
      ⟪adaptivePostLoop⟫
    ]
  ]

/-- Unconditional deterministic coordinate-adaptive Krylov solver on `WordRAM` (`Basis.standard`),
decoding `n`, `p`, CSR, and `rhs` from `Data.init (encodeAdaptiveInput S)` and packing the
length-prefixed output list `[status, deg, x_0, …, x_{n-1}, c_0, …, c_deg]` at `rOut`. -/
def adaptiveKrylovCode : Code .standard 32 :=
  Code.seq adaptiveKrylovCore packAdaptiveOutput

/-- Compiled flat `WordRAM` program for unconditional deterministic coordinate-adaptive Krylov
solving, halting with the base address of the length-prefixed canonical output list in `rOut`. -/
def adaptiveKrylovProgram : Program .standard 32 :=
  adaptiveKrylovCode.program rOut

private theorem adaptiveRoundSeq_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    {f : Polynomial (ZMod S.modulus)} {i₀ : Fin S.dim} (hd_lt_n : f.natDegree < S.dim)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 32))
    {x : Data 32} (hcsr : HoldsCSR S x.mem)
    (hy : HoldsVec (CSR.dbase S.dim S.rows + S.dim) S.dim S.modulus x.mem
      ((Polynomial.aeval S.toMatrix f).mulVec S.toRhs))
    (h1 : x.regs 1 = f.natDegree) (h2 : x.regs 2 = S.modulus) (h3 : x.regs 3 = S.dim)
    (h4 : x.regs 4 = CSR.dbase S.dim S.rows) (h5 : x.regs 5 = CSR.dbase S.dim S.rows + S.dim)
    (h6 : x.regs 6 = CSR.dbase S.dim S.rows + 2 * S.dim)
    (h7 : x.regs 7 = CSR.dbase S.dim S.rows + 3 * S.dim)
    (h8 : x.regs 8 = CSR.dbase S.dim S.rows + 4 * S.dim)
    (h9 : x.regs 9 = i₀.val) :
    let dbase := CSR.dbase S.dim S.rows; let M := S.dim - f.natDegree
    ∃ z, ExecWithin w adaptiveRoundSeq x z
        (2 * M * (13 * CSR.m S.dim S.rows + 10 * S.dim + 24) + 6 * S.dim + 15) ∧
      HoldsSeq (dbase + 4 * S.dim) (2 * M) S.modulus z.mem
        (fun k => ((S.toMatrix ^ k) *ᵥ ((Polynomial.aeval S.toMatrix f).mulVec S.toRhs)) i₀) ∧
      Modifies (Block.mk (dbase + 2 * S.dim) (4 * S.dim)).footprint x.mem z.mem ∧
      z.regs 0 = dbase ∧ z.regs 1 = f.natDegree ∧ z.regs 2 = S.modulus ∧ z.regs 3 = S.dim := by
  dsimp only
  set dbase := CSR.dbase S.dim S.rows
  set M := S.dim - f.natDegree
  have hfit_1 : Fits w 1 := hmod.of_le (by nlinarith)
  set yVec := (Polynomial.aeval S.toMatrix f).mulVec S.toRhs
  wram_exec * [adaptiveRoundSeq]
  wram_call (callVecCopy (len := S.dim) (srcBase := dbase + S.dim) (dstBase := dbase + 2 * S.dim)
    hfit_1 (hspace.of_le (by omega)) (hspace.of_le (by omega)) (Or.inr (by omega))
    (by wram_simp) (by wram_simp) (by wram_simp)) with z1 ⟨hcop1, hmod1, hfr1⟩
  wram_simp at hcop1 hmod1
  have hf_M : Fits w M := hspace.of_le (by omega)
  have hf_2M : Fits w (M + M) := hspace.of_le (by omega)
  have h2M_eq : M + M = 2 * M := by omega
  wram_exec * [h2M_eq]
  wram_call (adaptiveSeqLoop_exec S (M := M) (i₀ := i₀) (yVec := yVec) (by omega) hmod hspace
    (holdsCSR_frame hcsr (block_disj_ge (by omega)) hmod1)
    (fun i => by wram_simp; exact (hcop1 i.val i.isLt).trans (hy i))
    (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame)
    (by wram_simp) (by wram_simp; dsimp only [M]; omega))
    with z2 ⟨hseq2, hmod2, h2_0, h2_1, h2_2, h2_3, -⟩
  wram_simp at h2_0 h2_1 hmod2
  exact ⟨by omega, hseq2, modifies_trans_self (modifies_bsub le_rfl (by omega) hmod1)
    (modifies_bsub le_rfl (by omega) hmod2), h2_0, by regs_frame, h2_2, h2_3⟩

private theorem adaptiveRoundOnlyBM_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    {f h : Polynomial (ZMod S.modulus)} {sSeq : ℕ → ZMod S.modulus}
    (hd_lt_n : f.natDegree < S.dim)
    (hh_mon : h.Monic) (hh_deg_le : h.natDegree ≤ S.dim - f.natDegree)
    (hspec : ∀ g : Polynomial (ZMod S.modulus), AnnihilatesSeq sSeq g ↔ h ∣ g)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 32))
    {x : Data 32} (hseq : HoldsSeq (CSR.dbase S.dim S.rows + 4 * S.dim) (2 * (S.dim - f.natDegree))
      S.modulus x.mem sSeq)
    (h0 : x.regs 0 = CSR.dbase S.dim S.rows) (h1 : x.regs 1 = f.natDegree)
    (h2 : x.regs 2 = S.modulus) (h3 : x.regs 3 = S.dim) :
    let dbase := CSR.dbase S.dim S.rows; let M := S.dim - f.natDegree
    ∃ z, ExecWithin w adaptiveRoundOnlyBM x z
        ((31 * h.natDegree + 24) * M + h.natDegree * (9 * Nat.log 2 S.modulus + 71) + 42) ∧
      Modifies (Block.mk (dbase + 7 * S.dim + 1) (3 * S.dim + 3)).footprint x.mem z.mem ∧
      HoldsPoly (dbase + 7 * S.dim + 1) h.natDegree S.modulus z.mem (revPoly h.natDegree h) ∧
      z.regs 1 = f.natDegree ∧ z.regs 2 = S.modulus ∧ z.regs 3 = S.dim ∧
      z.regs 5 = dbase + S.dim ∧ z.regs 6 = dbase + 2 * S.dim ∧
      z.regs 7 = dbase + 3 * S.dim ∧ z.regs 10 = dbase + 6 * S.dim ∧
      z.regs 17 = h.natDegree := by
  dsimp only
  set dbase := CSR.dbase S.dim S.rows
  set M := S.dim - f.natDegree
  have hfit_1 : Fits w 1 := hmod.of_le (by nlinarith)
  have hf_M : Fits w M := hspace.of_le (by omega)
  obtain ⟨hf_1n, hf_2n, hf_3n, hf_4n, hf_5n, hf_6n, hf_7n, hf_7n1, hf_8n1, hf_8n2, hf_9n2, hf_9n3,
    h2n_eq, h3n_eq, h4n_eq, h6n_eq, h7n1_eq, h8n2_eq, h9n3_eq⟩ :=
    layout_fits_10n dbase S.dim (hspace.of_le (by omega))
  wram_exec * [adaptiveRoundOnlyBM, h2n_eq, h3n_eq, h4n_eq, h6n_eq, h7n1_eq, h8n2_eq, h9n3_eq]
  wram_call (callBM (seqBase := dbase + 4 * S.dim) (cBase := dbase + 7 * S.dim + 1)
    (bBase := dbase + 8 * S.dim + 2) (tBase := dbase + 9 * S.dim + 3) hh_mon hspec hh_deg_le hmod
    (hspace.of_le (by omega)) (by omega) (by omega) (by omega) (by simpa using hseq)
    (by wram_simp; rfl) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp))
    with z3 ⟨h3_r, h3_C, hmod3, hfr3⟩
  wram_simp at h3_C hmod3
  exact ⟨by omega, modifies_bsub le_rfl (by omega) hmod3, h3_C,
    by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame,
    by regs_frame, by regs_frame, h3_r⟩

private theorem adaptiveRoundHorner_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    {f h : Polynomial (ZMod S.modulus)} (hh_mon : h.Monic) (hh_deg_le : h.natDegree ≤ S.dim)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 32))
    {x : Data 32} (hcsr : HoldsCSR S x.mem)
    (hy : HoldsVec (CSR.dbase S.dim S.rows + S.dim) S.dim S.modulus x.mem
      ((Polynomial.aeval S.toMatrix f).mulVec S.toRhs))
    (hC : HoldsPoly (CSR.dbase S.dim S.rows + 7 * S.dim + 1) h.natDegree S.modulus x.mem
      (revPoly h.natDegree h))
    (h1 : x.regs 1 = f.natDegree) (h2 : x.regs 2 = S.modulus) (h3 : x.regs 3 = S.dim)
    (h5 : x.regs 5 = CSR.dbase S.dim S.rows + S.dim)
    (h6 : x.regs 6 = CSR.dbase S.dim S.rows + 2 * S.dim)
    (h7 : x.regs 7 = CSR.dbase S.dim S.rows + 3 * S.dim)
    (h10 : x.regs 10 = CSR.dbase S.dim S.rows + 6 * S.dim)
    (h17 : x.regs 17 = h.natDegree) :
    let dbase := CSR.dbase S.dim S.rows
    ∃ z, ExecWithin w adaptiveRoundHorner x z
        (h.natDegree * (13 * CSR.m S.dim S.rows + 21 * S.dim + 27) + 12 * S.dim + 35) ∧
      Modifies (Block.mk (dbase + S.dim) (3 * S.dim)).footprint x.mem z.mem ∧
      HoldsVec (dbase + S.dim) S.dim S.modulus z.mem
        ((Polynomial.aeval S.toMatrix (f * h)).mulVec S.toRhs) ∧
      z.regs 0 = h.natDegree ∧ z.regs 1 = f.natDegree ∧ z.regs 2 = S.modulus ∧
      z.regs 3 = S.dim ∧ z.regs 4 = dbase ∧ z.regs 5 = dbase + S.dim ∧
      z.regs 6 = dbase + 2 * S.dim ∧ z.regs 7 = dbase + 3 * S.dim ∧
      z.regs 8 = dbase + 4 * S.dim ∧ z.regs 10 = dbase + 6 * S.dim := by
  dsimp only
  set dbase := CSR.dbase S.dim S.rows
  have hfit_1 : Fits w 1 := hmod.of_le (by nlinarith)
  have hdb_f : Fits w dbase := hspace.of_le (by omega)
  obtain ⟨hf_1n, hf_2n, hf_3n, hf_4n, hf_5n, hf_6n, hf_7n, hf_7n1, -, -, -, -,
    h2n_eq, h3n_eq, h4n_eq, h6n_eq, h7n1_eq, -, -⟩ :=
    layout_fits_10n dbase S.dim (hspace.of_le (by omega))
  have hC0 : (revPoly h.natDegree h).coeff 0 = 1 := by
    rw [revPoly_coeff]
    simp [hh_mon.leadingCoeff]
  wram_exec * [adaptiveRoundHorner, h7n1_eq]
  wram_call (hornerRevCode_exec S (inBase := dbase + S.dim) (outBase := dbase + 2 * S.dim)
    (tmpBase := dbase + 3 * S.dim) (cBase := dbase + 7 * S.dim + 1) (K := h.natDegree) hC0
    hmod hdb_f (hspace.of_le (by omega)) (hspace.of_le (by omega)) (hspace.of_le (by omega))
    (hspace.of_le (by omega)) (hspace.of_le (by omega)) (by omega) (by omega)
    (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inl (by omega)) hcsr hy (fun j hj => hC.2 j hj)
    (by regs_frame) (by regs_frame) (by wram_simp [h5]) (by wram_simp [h6]) (by wram_simp [h7])
    (by wram_simp) (by wram_simp [h17])) with z4 ⟨hz4_x, hmod4, h4_0, h4_1, h4_2, h4_3, h4_4⟩
  wram_simp at h4_0 h4_1 h4_4 hmod4
  rw [revPoly_revPoly le_rfl, mulVec_mulVec, ← map_mul, mul_comm h f] at hz4_x
  have hsub_db : dbase + S.dim - S.dim = dbase := Nat.add_sub_cancel _ _
  wram_exec * [hsub_db, h2n_eq, h3n_eq, h4n_eq, h6n_eq]
  wram_call (callVecCopy (len := S.dim) (srcBase := dbase + 2 * S.dim) (dstBase := dbase + S.dim)
    hfit_1 (hspace.of_le (by omega)) (hspace.of_le (by omega)) (Or.inl (by omega))
    (by wram_simp) (by wram_simp) (by wram_simp)) with z5 ⟨hcop5, hmod5, hfr5⟩
  wram_simp at hcop5 hmod5
  exact ⟨by omega,
    modifies_trans_self (modifies_subset (Finset.union_subset
        (block_subset_of_le (by omega) (by omega))
        (block_subset_of_le (by omega) (by omega))) hmod4)
      (modifies_bsub le_rfl (by omega) hmod5),
    fun i => by rw [hcop5 i.val i.isLt, hz4_x i],
    by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame,
    by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame⟩

private abbrev AdaptiveState (S : SparseModPSystem) (d : ℕ) (z : Data 32) : Prop :=
  let dbase := CSR.dbase S.dim S.rows
  z.regs 1 = d ∧ z.regs 2 = S.modulus ∧ z.regs 3 = S.dim ∧
  z.regs 4 = dbase ∧ z.regs 5 = dbase + S.dim ∧ z.regs 6 = dbase + 2 * S.dim ∧
  z.regs 7 = dbase + 3 * S.dim ∧ z.regs 8 = dbase + 4 * S.dim ∧
  z.regs 10 = dbase + 6 * S.dim ∧ z.regs 9 ≤ S.dim ∧
  (∀ j < z.regs 9, z.mem (dbase + S.dim + j) = 0) ∧
  (z.regs 9 < S.dim → z.mem (dbase + S.dim + z.regs 9) ≠ 0)

private theorem adaptiveRoundUpdate_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    {f h : Polynomial (ZMod S.modulus)} (hf_mon : f.Monic) (hh_mon : h.Monic)
    (hfh_le : f.natDegree + h.natDegree ≤ S.dim)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 32)) {x : Data 32}
    (hy : HoldsVec (CSR.dbase S.dim S.rows + S.dim) S.dim S.modulus x.mem
      ((Polynomial.aeval S.toMatrix (f * h)).mulVec S.toRhs))
    (hF : HoldsPoly (CSR.dbase S.dim S.rows + 6 * S.dim) f.natDegree S.modulus x.mem f)
    (hC : HoldsPoly (CSR.dbase S.dim S.rows + 7 * S.dim + 1) h.natDegree S.modulus x.mem
      (revPoly h.natDegree h))
    (h0 : x.regs 0 = h.natDegree) (h1 : x.regs 1 = f.natDegree) (h2 : x.regs 2 = S.modulus)
    (h3 : x.regs 3 = S.dim) (h4 : x.regs 4 = CSR.dbase S.dim S.rows)
    (h5 : x.regs 5 = CSR.dbase S.dim S.rows + S.dim)
    (h6 : x.regs 6 = CSR.dbase S.dim S.rows + 2 * S.dim)
    (h7 : x.regs 7 = CSR.dbase S.dim S.rows + 3 * S.dim)
    (h8 : x.regs 8 = CSR.dbase S.dim S.rows + 4 * S.dim)
    (h10 : x.regs 10 = CSR.dbase S.dim S.rows + 6 * S.dim) :
    let dbase := CSR.dbase S.dim S.rows
    ∃ z, ExecWithin w adaptiveRoundUpdate x z
        (10 * h.natDegree * (f.natDegree + 1) + 12 * (f.natDegree + 1) +
          20 * h.natDegree + 7 * S.dim + 50) ∧
      Modifies ((Block.mk (dbase + 6 * S.dim) (f.natDegree + h.natDegree + 1)).footprint ∪
        (Block.mk (dbase + 9 * S.dim + 3) (f.natDegree + h.natDegree + 1)).footprint) x.mem z.mem ∧
      HoldsVec (dbase + S.dim) S.dim S.modulus z.mem
        ((Polynomial.aeval S.toMatrix (f * h)).mulVec S.toRhs) ∧
      HoldsPoly (dbase + 6 * S.dim) (f * h).natDegree S.modulus z.mem (f * h) ∧
      AdaptiveState S (f * h).natDegree z := by
  dsimp only
  set dbase := CSR.dbase S.dim S.rows
  have hfit_1 : Fits w 1 := hmod.of_le (by nlinarith)
  have hfh_deg : (f * h).natDegree = f.natDegree + h.natDegree :=
    Polynomial.natDegree_mul hf_mon.ne_zero hh_mon.ne_zero
  have hC0 : (revPoly h.natDegree h).coeff 0 = 1 := by
    rw [revPoly_coeff]
    simp [hh_mon.leadingCoeff]
  obtain ⟨-, -, -, -, -, -, hf_7n, hf_7n1, hf_8n1, hf_8n2, hf_9n2, hf_9n3,
    -, -, -, -, h7n1_eq, h8n2_eq, h9n3_eq⟩ := layout_fits_10n dbase S.dim (hspace.of_le (by omega))
  wram_exec * [adaptiveRoundUpdate, h7n1_eq, h8n2_eq, h9n3_eq]
  wram_call (call11 (by decide : 15 ≤ 21) (polyMulCode_exec (dF := f.natDegree)
    (r := h.natDegree) (fBase := dbase + 6 * S.dim) (cBase := dbase + 7 * S.dim + 1)
    (tBase := dbase + 9 * S.dim + 3) hmod (hspace.of_le (by omega)) (hspace.of_le (by omega))
    (hspace.of_le (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
    hF hC hC0 (c11 11 (by wram_simp)) (c11 12 (by wram_simp)) (c11 13 (by wram_simp))
    (c11 14 (by wram_simp)) (c11 15 (by wram_simp)) (c11 16 (by wram_simp))))
    with z6 ⟨⟨h6_F, hmod6⟩, hfr6⟩
  wram_simp at h6_F hmod6
  rw [revPoly_revPoly le_rfl, ← hfh_deg] at h6_F
  have hf_dr : Fits w (f.natDegree + h.natDegree) := hspace.of_le (by omega)
  wram_exec *
  wram_call (callFindNonzero (n := S.dim) (aBase := dbase + S.dim) hfit_1
    (hspace.of_le (by omega)) (by wram_simp) (by wram_simp))
    with z7 ⟨h7_le, h7_z, h7_nz, h7_mem, hfr7⟩
  wram_simp at h7_z h7_nz h7_mem
  wram_exec *
  have hz7_y : HoldsVec (dbase + S.dim) S.dim S.modulus z7.mem
      ((Polynomial.aeval S.toMatrix (f * h)).mulVec S.toRhs) :=
    h7_mem.symm ▸ holdsVec_frame hy (fun a ha => by
      simp only [Finset.mem_union, Block.mem_footprint, Block.Owns] at ha
      rcases ha with h1' | h2' <;> omega) hmod6
  exact ⟨by wram_simp [h7_mem, hmod6], by wram_simp [hz7_y], by wram_simp [h7_mem, h6_F],
    by wram_simp * [hfh_deg], by regs_frame, by regs_frame, by regs_frame, by regs_frame,
    by regs_frame, by regs_frame, by regs_frame, by regs_frame,
    by wram_simp [h7_le], by wram_simp [h7_mem]; exact h7_z, by wram_simp [h7_mem]; exact h7_nz⟩

private theorem exists_adaptive_factor {p n : ℕ} [Fact p.Prime]
    (A : Matrix (Fin n) (Fin n) (ZMod p)) (b : Fin n → ZMod p)
    {f : Polynomial (ZMod p)} {i₀ : Fin n}
    (hf_mon : f.Monic) (hf_dvd : f ∣ minpolyVec A b)
    (hi₀_nz : ((Polynomial.aeval A f).mulVec b) i₀ ≠ 0) :
    ∃ h : Polynomial (ZMod p), h.Monic ∧ 1 ≤ h.natDegree ∧ h.natDegree ≤ n - f.natDegree ∧
      (f * h) ∣ minpolyVec A b ∧
      ∀ g : Polynomial (ZMod p),
        AnnihilatesSeq (fun k => ((A ^ k) *ᵥ ((Polynomial.aeval A f).mulVec b)) i₀) g ↔ h ∣ g := by
  set yVec := (Polynomial.aeval A f).mulVec b
  let sSeq : ℕ → ZMod p := fun k => ((A ^ k) *ᵥ yVec) i₀
  have hprod_mv : f * minpolyVec A yVec = minpolyVec A b :=
    minpolyVec_mulVec_aeval A b hf_mon hf_dvd
  have hdeg_mv : f.natDegree + (minpolyVec A yVec).natDegree = (minpolyVec A b).natDegree := by
    rw [← hprod_mv, Polynomial.natDegree_mul hf_mon.ne_zero (minpolyVec_monic _ _).ne_zero]
  have hann_y : AnnihilatesSeq sSeq (minpolyVec A yVec) := fun t => by
    have hs_eq : ∀ k, sSeq k = (Pi.single i₀ (1 : ZMod p)) ⬝ᵥ ((A ^ k) *ᵥ yVec) :=
      fun k => by simp [sSeq, dotProduct, Pi.single_apply]
    simp_rw [hs_eq]
    rw [annihilatesSeq_of_mul_vec, aeval_minpolyVec_mulVec, mulVec_zero, dotProduct_zero]
  have hspec := minpolySeq_spec (minpolyVec_monic A yVec).ne_zero hann_y
  refine ⟨minpolySeq sSeq, hspec.1, ?_, ?_, ?_, hspec.2⟩
  · by_contra hlt
    have h0 : (minpolySeq sSeq).natDegree = 0 := (by omega)
    have hh1 : minpolySeq sSeq = 1 := Polynomial.eq_one_of_monic_natDegree_zero hspec.1 h0
    have hs0 := ((hspec.2 1).mpr (by rw [hh1])) 0
    simp only [Polynomial.natDegree_one] at hs0; exact hi₀_nz (by simpa [sSeq] using hs0)
  · have h1' := Polynomial.natDegree_le_of_dvd ((hspec.2 _).mp hann_y)
      (minpolyVec_monic _ _).ne_zero
    have h2' := natDegree_minpolyVec_le A b; omega
  · rw [← hprod_mv]; exact mul_dvd_mul_left f ((hspec.2 _).mp hann_y)

private theorem adaptiveRound_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    {f : Polynomial (ZMod S.modulus)} {i₀ : Fin S.dim}
    (hf_mon : f.Monic) (hf_dvd : f ∣ minpolyVec S.toMatrix S.toRhs)
    (hi₀_nz : ((Polynomial.aeval S.toMatrix f).mulVec S.toRhs) i₀ ≠ 0)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 32))
    {x : Data 32} (hcsr : HoldsCSR S x.mem)
    (hy : HoldsVec (CSR.dbase S.dim S.rows + S.dim) S.dim S.modulus x.mem
      ((Polynomial.aeval S.toMatrix f).mulVec S.toRhs))
    (hF : HoldsPoly (CSR.dbase S.dim S.rows + 6 * S.dim) f.natDegree S.modulus x.mem f)
    (h1 : x.regs 1 = f.natDegree) (h2 : x.regs 2 = S.modulus) (h3 : x.regs 3 = S.dim)
    (h4 : x.regs 4 = CSR.dbase S.dim S.rows) (h5 : x.regs 5 = CSR.dbase S.dim S.rows + S.dim)
    (h6 : x.regs 6 = CSR.dbase S.dim S.rows + 2 * S.dim)
    (h7 : x.regs 7 = CSR.dbase S.dim S.rows + 3 * S.dim)
    (h8 : x.regs 8 = CSR.dbase S.dim S.rows + 4 * S.dim)
    (h9 : x.regs 9 = i₀.val) :
    let dbase := CSR.dbase S.dim S.rows
    let Fmod := (Block.mk (dbase + S.dim) (9 * S.dim + 4)).footprint
    ∃ (h : Polynomial (ZMod S.modulus)) (z : Data 32),
      h.Monic ∧ 1 ≤ h.natDegree ∧ (f * h) ∣ minpolyVec S.toMatrix S.toRhs ∧
      ExecWithin w adaptiveRoundBody x z
        (h.natDegree * (2 * S.dim * (13 * CSR.m S.dim S.rows + 10 * S.dim + 24) +
          13 * CSR.m S.dim S.rows + 101 * S.dim + 9 * Nat.log 2 S.modulus + 282)) ∧
      Modifies Fmod x.mem z.mem ∧
      HoldsVec (dbase + S.dim) S.dim S.modulus z.mem
        ((Polynomial.aeval S.toMatrix (f * h)).mulVec S.toRhs) ∧
      HoldsPoly (dbase + 6 * S.dim) (f * h).natDegree S.modulus z.mem (f * h) ∧
      AdaptiveState S (f * h).natDegree z := by
  dsimp only
  set dbase := CSR.dbase S.dim S.rows
  let Fmod := (Block.mk (dbase + S.dim) (9 * S.dim + 4)).footprint
  obtain ⟨h, hh_mon, hh_deg_pos, hh_deg_le_M, hfh_dvd, hspec⟩ :=
    exists_adaptive_factor S.toMatrix S.toRhs hf_mon hf_dvd hi₀_nz
  have hd_lt_n : f.natDegree < S.dim :=
    Nat.lt_of_sub_pos (lt_of_lt_of_le (Nat.zero_lt_of_lt hh_deg_pos) hh_deg_le_M)
  have hh_deg_le_n : h.natDegree ≤ S.dim := hh_deg_le_M.trans (Nat.sub_le _ _)
  have hfh_le_n : f.natDegree + h.natDegree ≤ S.dim :=
    Nat.add_comm _ _ ▸ Nat.add_le_of_le_sub hd_lt_n.le hh_deg_le_M
  obtain ⟨⟨ha1, ha2, ha3, ha4, ha5⟩, ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩, ⟨hc1, hc2, hc3, hc4⟩⟩ :
      (dbase + 2 * S.dim + 4 * S.dim ≤ dbase + 2 * S.dim + (8 * S.dim + 4) ∧
        dbase + 2 * S.dim ≤ dbase + 7 * S.dim + 1 ∧
        dbase + 7 * S.dim + 1 + (3 * S.dim + 3) ≤ dbase + 2 * S.dim + (8 * S.dim + 4) ∧
        dbase + 2 * S.dim + 4 * S.dim ≤ dbase + 6 * S.dim ∧
        dbase + 6 * S.dim + f.natDegree + 1 ≤ dbase + 7 * S.dim + 1) ∧
      (dbase + S.dim + S.dim ≤ dbase + 2 * S.dim ∧ dbase + S.dim + 3 * S.dim ≤ dbase + 6 * S.dim ∧
        dbase + S.dim + 3 * S.dim ≤ dbase + 7 * S.dim + 1 ∧ dbase + S.dim ≤ dbase + 2 * S.dim ∧
        dbase + 2 * S.dim + (8 * S.dim + 4) ≤ dbase + S.dim + (9 * S.dim + 4) ∧
        dbase + S.dim + 3 * S.dim ≤ dbase + S.dim + (9 * S.dim + 4)) ∧
      (dbase + S.dim ≤ dbase + 6 * S.dim ∧
        dbase + 6 * S.dim + (f.natDegree + h.natDegree + 1) ≤ dbase + S.dim + (9 * S.dim + 4) ∧
        dbase + S.dim ≤ dbase + 9 * S.dim + 3 ∧
        dbase + 9 * S.dim + 3 + (f.natDegree + h.natDegree + 1) ≤
          dbase + S.dim + (9 * S.dim + 4)) := by omega
  obtain ⟨z2, he1, hseq2, hmod12, h2_0, h2_1, h2_2, h2_3⟩ :=
    adaptiveRoundSeq_exec S hd_lt_n hmod hspace hcsr hy h1 h2 h3 h4 h5 h6 h7 h8 h9
  obtain ⟨z3, he2, hmod23, hC3, h3_1, h3_2, h3_3, h3_5, h3_6, h3_7, h3_10, h3_17⟩ :=
    adaptiveRoundOnlyBM_exec S hd_lt_n hh_mon hh_deg_le_M hspec hmod hspace
      hseq2 h2_0 h2_1 h2_2 h2_3
  have hmod13 : Modifies (Block.mk (dbase + 2 * S.dim) (8 * S.dim + 4)).footprint x.mem z3.mem :=
    modifies_trans_self (modifies_bsub le_rfl ha1 hmod12) (modifies_bsub ha2 ha3 hmod23)
  have hF3 := holdsPoly_frame (holdsPoly_frame hF (block_disj_left_poly ha4) hmod12)
    (block_disj_right_poly ha5) hmod23
  have hcsr3 := holdsCSR_frame hcsr (block_disj_ge (Nat.le_add_right dbase _)) hmod13
  have hy3 := holdsVec_frame hy (block_disj_right hb1) hmod13
  obtain ⟨z5, he3, hmod35, hy5, h5_0, h5_1, h5_2, h5_3, h5_4, h5_5, h5_6, h5_7, h5_8, h5_10⟩ :=
    adaptiveRoundHorner_exec S hh_mon hh_deg_le_n hmod hspace
      hcsr3 hy3 hC3 h3_1 h3_2 h3_3 h3_5 h3_6 h3_7 h3_10 h3_17
  have hF5 := holdsPoly_frame hF3 (block_disj_left_poly hb2) hmod35
  have hC5 := holdsPoly_frame hC3 (block_disj_left_poly hb3) hmod35
  obtain ⟨z7, he4, hmod57, hy7, hF7, hrest⟩ :=
    adaptiveRoundUpdate_exec S hf_mon hh_mon hfh_le_n hmod hspace
      hy5 hF5 hC5 h5_0 h5_1 h5_2 h5_3 h5_4 h5_5 h5_6 h5_7 h5_8 h5_10
  have hmod_all : Modifies Fmod x.mem z7.mem :=
    modifies_trans_self
      (modifies_trans_self (modifies_bsub hb4 hb5 hmod13) (modifies_bsub le_rfl hb6 hmod35))
      (modifies_union_bsub hc1 hc2 hc3 hc4 hmod57)
  refine ⟨h, z7, hh_mon, hh_deg_pos, hfh_dvd, ?_, hmod_all, hy7, hF7, hrest⟩
  exact (he1.seq (he2.seq (he3.seq he4))).mono (adaptive_round_time_arith (n := S.dim)
    (m := CSR.m S.dim S.rows) (dF := f.natDegree) (r := h.natDegree)
    (lg := Nat.log 2 S.modulus) hh_deg_pos hfh_le_n)

private theorem adaptivePostLoop_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    (hn_pos : 0 < S.dim) (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 32))
    {x : Data 32} (hcsr : HoldsCSR S x.mem)
    (hb : HoldsVec (CSR.dbase S.dim S.rows) S.dim S.modulus x.mem S.toRhs)
    (hF : HoldsPoly (CSR.dbase S.dim S.rows + 6 * S.dim)
      (minpolyVec S.toMatrix S.toRhs).natDegree S.modulus x.mem (minpolyVec S.toMatrix S.toRhs))
    (h1 : x.regs 1 = (minpolyVec S.toMatrix S.toRhs).natDegree)
    (h2 : x.regs 2 = S.modulus) (h3 : x.regs 3 = S.dim) (h4 : x.regs 4 = CSR.dbase S.dim S.rows)
    (h6 : x.regs 6 = CSR.dbase S.dim S.rows + 2 * S.dim)
    (h7 : x.regs 7 = CSR.dbase S.dim S.rows + 3 * S.dim)
    (h10 : x.regs 10 = CSR.dbase S.dim S.rows + 6 * S.dim) :
    ∃ y, ExecWithin w adaptivePostLoop x y
        (((minpolyVec S.toMatrix S.toRhs).natDegree - 1) *
            (13 * CSR.m S.dim S.rows + 21 * S.dim + 27) +
          8 * (minpolyVec S.toMatrix S.toRhs).natDegree + 13 * S.dim +
          9 * Nat.log 2 S.modulus + 75) ∧
      Modifies ((Block.mk (CSR.dbase S.dim S.rows + 2 * S.dim) (2 * S.dim)).footprint ∪
        (Block.mk (CSR.dbase S.dim S.rows + 7 * S.dim + 1) (S.dim + 1)).footprint) x.mem y.mem ∧
      y.regs rDeg = (minpolyVec S.toMatrix S.toRhs).natDegree ∧
      y.regs rStatus = adaptiveKrylovStatus S ∧
      HoldsVec (CSR.dbase S.dim S.rows + 2 * S.dim) S.dim S.modulus y.mem (adaptiveKrylovVec S) ∧
      HoldsPoly (CSR.dbase S.dim S.rows + 6 * S.dim) (minpolyVec S.toMatrix S.toRhs).natDegree
        S.modulus y.mem (minpolyVec S.toMatrix S.toRhs) ∧
      decodePoly S y = minpolyVec S.toMatrix S.toRhs ∧
      ((minpolyVec S.toMatrix S.toRhs).coeff 0 ≠ 0 →
        y.regs rStatus = 1 ∧ S.toMatrix *ᵥ decodeVec S y = S.toRhs) ∧
      ((minpolyVec S.toMatrix S.toRhs).coeff 0 = 0 →
        y.regs rStatus = 2 ∧ decodeVec S y ≠ 0 ∧ S.toMatrix *ᵥ decodeVec S y = 0) := by
  set dbase := CSR.dbase S.dim S.rows
  set f := minpolyVec S.toMatrix S.toRhs
  let Fpost := (Block.mk (dbase + 2 * S.dim) (2 * S.dim)).footprint ∪
    (Block.mk (dbase + 7 * S.dim + 1) (S.dim + 1)).footprint
  have hf_mon : f.Monic := minpolyVec_monic S.toMatrix S.toRhs
  have hd_le : f.natDegree ≤ S.dim := natDegree_minpolyVec_le S.toMatrix S.toRhs
  by_cases hd0 : f.natDegree = 0
  · have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf_mon hd0
    have hb0 : S.toRhs = 0 := by
      simpa only [show minpolyVec S.toMatrix S.toRhs = 1 from hf1, map_one, one_mulVec] using
        aeval_minpolyVec_mulVec S.toMatrix S.toRhs
    wram_exec * [adaptivePostLoop, h1.trans hd0]
    wram_call (callVecZero (len := S.dim) (dstBase := dbase + 2 * S.dim) (hmod.of_le (by nlinarith))
      (hspace.of_le (by omega)) (by wram_simp) (by wram_simp)) with z1 ⟨hz1_z, hmod1, hfr1⟩
    wram_simp at hz1_z hmod1
    wram_exec *
    have hF1 := holdsPoly_frame hF (block_disj_left_poly (by omega)) hmod1
    have hx0 : HoldsVec (dbase + 2 * S.dim) S.dim S.modulus z1.mem 0 :=
      fun i => by simpa using hz1_z i.val i.isLt
    exact ⟨by simpa using modifies_subset (Finset.subset_union_left.trans'
        (block_subset_of_le le_rfl (by omega))) hmod1,
      by regs_frame,
      by simp [adaptiveKrylovStatus, show minpolyVec S.toMatrix S.toRhs = 1 from hf1],
      by simpa [adaptiveKrylovVec, show minpolyVec S.toMatrix S.toRhs = 1 from hf1,
        Polynomial.divX_one] using hx0, by simpa using hF1,
      decodePoly_eq_of_holdsPoly (by regs_frame) (by simpa using hF1),
      fun _ => ⟨by wram_simp, by
        rw [show decodeVec S (z1.set rStatus 1) = decodeVec S z1 from rfl,
          decodeVec_eq_of_holdsVec hx0, mulVec_zero, hb0]⟩,
      fun hc0 => by simp [hf1] at hc0⟩
  · have hd_pos : 1 ≤ f.natDegree := by omega
    obtain ⟨hf_1n, hf_2n, -, -, -, -, hf_7n, hf_7n1, -, -, -, -, h2n_eq, -, -, -, h7n1_eq, -, -⟩ :=
      layout_fits_10n dbase S.dim (hspace.of_le (by omega))
    obtain ⟨hf_3n, hf_4n, hf_5n, hf_6n, h6n_eq⟩ :=
      layout_fits_6n_chain dbase S.dim (hspace.of_le (by omega))
    wram_exec * [adaptivePostLoop, show x.regs 1 ≠ 0 by rw [h1]; exact hd0, h7n1_eq]
    wram_call (call11 (by decide : 7 ≤ 21) (revCopyCode_exec (d := f.natDegree)
      (srcBase := dbase + 6 * S.dim) (dstBase := dbase + 7 * S.dim + 1) (hmod.of_le (by nlinarith))
      (hspace.of_le (by omega)) (hspace.of_le (by omega)) (Or.inr (by omega)) hF
      (c11 11 (by wram_simp)) (c11 12 (by wram_simp)) (c11 13 (by wram_simp))))
      with z1 ⟨⟨h1_C, hmod1⟩, hfr1⟩
    wram_simp at h1_C hmod1
    have hF_z1 := holdsPoly_frame hF (block_disj_right_poly (by omega)) hmod1
    have hf_dm1 : Fits w (f.natDegree - 1) := hspace.of_le (by omega)
    wram_exec * [h7n1_eq]
    wram_call (hornerRevCode_exec S (inBase := dbase) (outBase := dbase + 2 * S.dim)
      (tmpBase := dbase + 3 * S.dim) (cBase := dbase + 7 * S.dim + 1) (K := f.natDegree - 1)
      (by simpa [revPoly_coeff] using hf_mon.leadingCoeff) hmod (hspace.of_le (by omega))
      (hspace.of_le (by omega)) (hspace.of_le (by omega)) (hspace.of_le (by omega))
      (hspace.of_le (by omega)) (hspace.of_le (by omega)) (by omega) (by omega)
      (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (holdsCSR_frame hcsr (block_disj_ge (by omega)) hmod1)
      (holdsVec_frame hb (block_disj_right (by omega)) hmod1) (fun j hj => h1_C j (by omega))
      (by regs_frame) (by regs_frame) (by regs_frame) (by wram_simp) (by wram_simp)
      (by wram_simp) (by wram_simp)) with z2 ⟨hz2_x, hmod2, -, h2_1, h2_2, h2_3, h2_4⟩
    wram_simp at h2_1 h2_4 hmod2
    rw [show revPoly (f.natDegree - 1) (revPoly f.natDegree f) = f.divX by
      rw [← revPoly_divX hd_pos, revPoly_revPoly le_rfl]] at hz2_x
    have hmod2_b := modifies_union_bsub (b := dbase + 2 * S.dim) (l := 2 * S.dim)
      le_rfl (by omega) (by omega) (by omega) hmod2
    have hF_z2 := holdsPoly_frame hF_z1 (block_disj_left_poly (by omega)) hmod2_b
    have hmod_12 : Modifies Fpost x.mem z2.mem :=
      modifies_trans_self (modifies_subset (Finset.subset_union_right.trans'
        (block_subset_of_le le_rfl (by omega))) hmod1)
        (modifies_subset Finset.subset_union_left hmod2_b)
    have hf0_val : z2.mem (dbase + 6 * S.dim) = (f.coeff 0).val := by
      simpa using hF_z2.2 0 (Nat.zero_le _)
    by_cases hc0 : f.coeff 0 = 0
    · wram_exec * [h2n_eq, h6n_eq, show z2.mem (dbase + 6 * S.dim) = 0 by simpa [hc0] using hf0_val]
      refine ⟨by simpa using hmod_12, by regs_frame,
        by wram_simp [adaptiveKrylovStatus, hc0, f],
        by simpa [adaptiveKrylovVec, hc0, f] using hz2_x, by simpa using hF_z2,
        decodePoly_eq_of_holdsPoly (by regs_frame) (by simpa using hF_z2),
        fun hne => absurd hc0 hne, fun _ => ?_⟩
      obtain ⟨hz_ne, hAz⟩ := (krylov_solvable_iff S.toMatrix S.toRhs).2 hc0
      exact ⟨by wram_simp, decodeVec_eq_of_holdsVec hz2_x ▸ hz_ne,
        decodeVec_eq_of_holdsVec hz2_x ▸ hAz⟩
    · wram_exec * [h2n_eq, h6n_eq, hf0_val, (ZMod.val_ne_zero _).mpr hc0]
      wram_call (wiedemannPostBMScale_exec S hc0 hmod (hspace.of_le (by omega)) hz2_x
        (by wram_simp [h2_2]) (by wram_simp [h2_3]) (by wram_simp; rfl) (by wram_simp [hf0_val]))
        with z4 ⟨h4_x, hmod4, hfr4⟩
      wram_simp at h4_x hmod4
      have hF_z4 := holdsPoly_frame hF_z2 (block_disj_left_poly (by omega)) hmod4
      wram_exec *
      refine ⟨by simpa using modifies_trans_self hmod_12 (modifies_subset
          (Finset.subset_union_left.trans' (block_subset_of_le le_rfl (by omega))) hmod4),
        by regs_frame, by wram_simp [adaptiveKrylovStatus, hc0, f],
        by simpa [adaptiveKrylovVec, hc0, f] using h4_x, by simpa using hF_z4,
        decodePoly_eq_of_holdsPoly (by regs_frame) (by simpa using hF_z4),
        fun _ => ⟨by wram_simp, ?_⟩, fun h0 => absurd h0 hc0⟩
      rw [show decodeVec S (z4.set rStatus 1) = decodeVec S z4 from rfl,
        decodeVec_eq_of_holdsVec h4_x, mulVec_smul,
        mulVec_aeval_divX_eq S.toMatrix S.toRhs (aeval_minpolyVec_mulVec S.toMatrix S.toRhs),
        smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hc0), one_smul]

private theorem packAdaptiveOutput_exec {w status : ℕ} (S : SparseModPSystem)
    [Fact S.modulus.Prime] {xVec : Fin S.dim → ZMod S.modulus}
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 32))
    {x : Data 32} (hcsr : HoldsCSR S x.mem)
    (hx : HoldsVec (CSR.dbase S.dim S.rows + 2 * S.dim) S.dim S.modulus x.mem xVec)
    (hF : HoldsPoly (CSR.dbase S.dim S.rows + 6 * S.dim)
      (minpolyVec S.toMatrix S.toRhs).natDegree S.modulus x.mem (minpolyVec S.toMatrix S.toRhs))
    (hst : x.regs rStatus = status) (_hst_le : status ≤ 2)
    (hdeg : x.regs rDeg = (minpolyVec S.toMatrix S.toRhs).natDegree) :
    let dbase := CSR.dbase S.dim S.rows
    let f := minpolyVec S.toMatrix S.toRhs
    let outBase := dbase + 7 * S.dim + 1
    ∃ y, ExecWithin w packAdaptiveOutput x y (6 * S.dim + 6 * f.natDegree + 48) ∧
      Modifies (Block.mk outBase (S.dim + f.natDegree + 4)).footprint x.mem y.mem ∧
      y.regs rStatus = status ∧ y.regs rDeg = f.natDegree ∧ y.regs rOut = outBase ∧
      HoldsVec (dbase + 2 * S.dim) S.dim S.modulus y.mem xVec ∧
      HoldsPoly (dbase + 6 * S.dim) f.natDegree S.modulus y.mem f ∧
      outputList y.mem (y.regs rOut) =
        status :: f.natDegree ::
          ((List.finRange S.dim).map (fun i => (xVec i).val) ++
            (List.range (f.natDegree + 1)).map (fun j => (f.coeff j).val)) := by
  dsimp only
  obtain ⟨hfit_1, -, hfit_3, hfit_4, hmem1, hmem_m, hdbase_eq, hfit_n3, hfit_2m, hfit_2mn,
    hfit_db⟩ := csr_dbase_layout S hcsr hmod (hspace.of_le (by omega))
  set dbase := CSR.dbase S.dim S.rows
  set f := minpolyVec S.toMatrix S.toRhs
  set outBase := dbase + 7 * S.dim + 1
  have hd_le : f.natDegree ≤ S.dim := natDegree_minpolyVec_le S.toMatrix S.toRhs
  obtain ⟨hf_1n, hf_2n, -, -, -, -, hf_7n, hf_7n1, -, -, -, -, h2n_eq, -, -, -, h7n1_eq, -, -⟩ :=
    layout_fits_10n dbase S.dim (hspace.of_le (by omega))
  obtain ⟨hfit_6n_3, hfit_6n_4, hfit_6n_5, hfit_6n_6, h6n_chain⟩ :=
    layout_fits_6n_chain dbase S.dim (hspace.of_le (by omega))
  have hfit_nd : Fits w (S.dim + f.natDegree) := hspace.of_le (by omega)
  have hfit_nd3 : Fits w (S.dim + f.natDegree + 3) := hspace.of_le (by omega)
  have hfit_o1 : Fits w (outBase + 1) := hspace.of_le (by dsimp only [outBase]; omega)
  have hfit_o2 : Fits w (outBase + 1 + 1) := hspace.of_le (by dsimp only [outBase]; omega)
  have hfit_o3 : Fits w (outBase + 2 + 1) := hspace.of_le (by dsimp only [outBase]; omega)
  have hfit_d1 : Fits w (f.natDegree + 1) := hspace.of_le (by omega)
  have hfit_o3n : Fits w (outBase + 3 + S.dim) := hspace.of_le (by dsimp only [outBase]; omega)
  wram_exec * [packAdaptiveOutput, hmem1, hmem_m, hdbase_eq, h2n_eq, h6n_chain, h7n1_eq,
    show dbase + 7 * S.dim + 1 = outBase from rfl, show outBase + 1 + 1 = outBase + 2 by omega,
    show outBase + 2 + 1 = outBase + 3 by omega]
  set m0 := Function.update x.mem outBase (S.dim + f.natDegree + 3)
  set m1 := Function.update m0 (outBase + 1) status
  set m2 := Function.update m1 (outBase + 2) f.natDegree
  have hw012 : Modifies (Block.mk outBase (S.dim + f.natDegree + 4)).footprint x.mem m2 :=
    modifies_trans_self (modifies_trans_self (Modifies.write_of_owns ⟨by omega, by omega⟩ _)
      (Modifies.write_of_owns ⟨by omega, by omega⟩ _))
      (Modifies.write_of_owns ⟨by omega, by omega⟩ _)
  wram_call (callVecCopy (len := S.dim) (srcBase := dbase + 2 * S.dim) (dstBase := outBase + 3)
    hfit_1 (hspace.of_le (by omega)) (hspace.of_le (by dsimp only [outBase]; omega))
    (Or.inr (by dsimp only [outBase]; omega)) (by wram_simp) (by wram_simp) (by wram_simp))
    with z1 ⟨hcop1, hmod1, hfr1⟩
  wram_simp at hcop1 hmod1
  wram_exec *
  wram_call (callVecCopy (len := f.natDegree + 1) (srcBase := dbase + 6 * S.dim)
    (dstBase := outBase + 3 + S.dim) hfit_1 (hspace.of_le (by omega))
    (hspace.of_le (by dsimp only [outBase]; omega)) (Or.inr (by dsimp only [outBase]; omega))
    (by wram_simp) (by wram_simp) (by wram_simp)) with y ⟨hcop2, hmod2, hfr2⟩
  wram_simp at hcop2 hmod2
  have hmod01 : Modifies (Block.mk outBase (S.dim + f.natDegree + 4)).footprint x.mem z1.mem :=
    modifies_trans_self hw012 (modifies_bsub (by omega) (by omega) hmod1)
  have hmod_all : Modifies (Block.mk outBase (S.dim + f.natDegree + 4)).footprint x.mem y.mem :=
    modifies_trans_self hmod01 (modifies_bsub (by omega) (by omega) hmod2)
  have hy_out : y.regs rOut = outBase := by regs_frame
  refine ⟨by wram_simp; omega, hmod_all, by regs_frame, by regs_frame, hy_out,
    holdsVec_frame hx (block_disj_right (by dsimp only [outBase]; omega)) hmod_all,
    holdsPoly_frame hF (block_disj_right_poly (by dsimp only [outBase]; omega)) hmod_all, ?_⟩
  rw [hy_out, outputList_eq_iff]
  refine ⟨?_, fun ⟨idx, hidx⟩ => ?_⟩
  · rw [hmod2 _ (block_not_mem (by omega)), hmod1 _ (block_not_mem (by omega)),
      Function.update_of_ne (by dsimp only [outBase]; omega),
      Function.update_of_ne (by dsimp only [outBase]; omega), Function.update_self]
    simp only [List.length_cons, List.length_append, List.length_map,
      List.length_finRange, List.length_range]
    dsimp only [f]
    omega
  · cases idx with
    | zero =>
      dsimp only [Block.read]
      rw [show outBase + 1 + 0 = outBase + 1 by omega,
        hmod2 _ (block_not_mem (by omega)), hmod1 _ (block_not_mem (by omega)),
        Function.update_of_ne (by dsimp only [outBase]; omega), Function.update_self]
      rfl
    | succ i1 =>
      cases i1 with
      | zero =>
        dsimp only [Block.read]
        rw [show outBase + 1 + 1 = outBase + 2 by omega,
          hmod2 _ (block_not_mem (by omega)), hmod1 _ (block_not_mem (by omega)),
          Function.update_self]
        rfl
      | succ k =>
        have hk_lt : k < S.dim + (f.natDegree + 1) := by
          simp only [List.length_cons, List.length_append, List.length_map,
            List.length_finRange, List.length_range] at hidx
          omega
        dsimp only [Block.read]
        change y.mem (outBase + 1 + (k + 2)) =
          ((List.finRange S.dim).map (fun i => (xVec i).val) ++
            (List.range (f.natDegree + 1)).map (fun j => (f.coeff j).val))[k]'(by simp; omega)
        by_cases hkn : k < S.dim
        · rw [List.getElem_append_left (by simp [hkn])]
          simp only [List.getElem_map, List.getElem_finRange]
          rw [show outBase + 1 + (k + 2) = outBase + 3 + k by omega,
            hmod2 _ (block_not_mem (by omega)), hcop1 k hkn]
          wram_simp
          exact hx ⟨k, hkn⟩
        · have hj : k - S.dim < f.natDegree + 1 := by omega
          rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_range]
          rw [show outBase + 1 + (k + 2) = outBase + 3 + S.dim + (k - S.dim) by omega,
            hcop2 (k - S.dim) hj, hmod01 _ (block_not_mem (by dsimp only [outBase]; omega)),
            hF.2 (k - S.dim) (Nat.lt_succ_iff.mp hj)]

private theorem adaptiveKrylovCore_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    (hcan : S.IsCanonical) (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 32)) :
    let dbase := CSR.dbase S.dim S.rows
    let x₀ : Data 32 := Data.init (encodeAdaptiveInput S)
    let f := minpolyVec S.toMatrix S.toRhs
    ∃ y, ExecWithin w adaptiveKrylovCore x₀ y
      (adaptiveKrylovTime S.dim (CSR.m S.dim S.rows) f.natDegree S.modulus -
        (6 * S.dim + 6 * f.natDegree + 48)) ∧
      Modifies (Block.mk dbase (10 * S.dim + 32)).footprint x₀.mem y.mem ∧
      HoldsCSR S y.mem ∧
      y.regs rDeg = f.natDegree ∧
      y.regs rStatus = adaptiveKrylovStatus S ∧
      HoldsVec (dbase + 2 * S.dim) S.dim S.modulus y.mem (adaptiveKrylovVec S) ∧
      HoldsPoly (dbase + 6 * S.dim) f.natDegree S.modulus y.mem f ∧
      decodePoly S y = f ∧
      (f.coeff 0 ≠ 0 → y.regs rStatus = 1 ∧ S.toMatrix *ᵥ decodeVec S y = S.toRhs) ∧
      (f.coeff 0 = 0 → y.regs rStatus = 2 ∧ decodeVec S y ≠ 0 ∧
        S.toMatrix *ᵥ decodeVec S y = 0) := by
  dsimp only
  have hcsr0 := holdsCSR_init_adaptive S hcan
  have hb0 := holdsVec_rhs_init_adaptive S hcan
  obtain ⟨hfit_1, hfit_2, hfit_3, hfit_4, hmem1, hmem_m, hdbase_eq, hf_n3, hf_2m, hf_2mn,
    hf_db⟩ := csr_dbase_layout S hcsr0 hmod (hspace.of_le (by omega))
  have hmem2 := mem_two_init_adaptive S
  set dbase := CSR.dbase S.dim S.rows
  set x₀ : Data 32 := Data.init (encodeAdaptiveInput S)
  set f := minpolyVec S.toMatrix S.toRhs
  by_cases hn0 : S.dim = 0
  · have hmv1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero (minpolyVec_monic _ _)
      (Nat.le_zero.mp (hn0 ▸ natDegree_minpolyVec_le S.toMatrix S.toRhs))
    wram_exec * [adaptiveKrylovCore, hmem2, hmem1, hn0,
      show x₀.mem 3 = CSR.m S.dim S.rows by simpa only [hn0, zero_add] using hmem_m,
      show CSR.m S.dim S.rows + CSR.m S.dim S.rows + 4 = dbase by simpa [hn0] using hdbase_eq]
    have hw : Modifies (Block.mk dbase (10 * S.dim + 32)).footprint x₀.mem
        (Function.update x₀.mem dbase 1) := Modifies.write_of_owns ⟨by omega, by omega⟩ _
    have hF0 : HoldsPoly (dbase + 6 * S.dim) f.natDegree S.modulus (Function.update x₀.mem dbase 1)
        f := ⟨le_rfl, fun j hj => by
      simpa [Nat.le_zero.mp (by simpa [hmv1] using hj), hn0, hmv1] using (ZMod.val_one _).symm⟩
    exact ⟨by simp only [hmv1, Polynomial.natDegree_one, adaptiveKrylovTime, spmvTime]; omega,
      by simpa using hw, holdsCSR_frame hcsr0 (block_disj_ge le_rfl) (by simpa using hw),
      by simp [rDeg, hmv1], by simp [adaptiveKrylovStatus, show minpolyVec _ _ = 1 from hmv1],
      fun i => Fin.elim0 (hn0 ▸ i), by simpa using hF0, decodePoly_eq_of_holdsPoly
        (by simp [rDeg, hmv1]) (by simpa using hF0),
      fun _ => ⟨by wram_simp, funext fun i => Fin.elim0 (hn0 ▸ i)⟩, fun h => by simp [hmv1] at h⟩
  · obtain ⟨hf_1n, hf_2n, hf_3n, hf_4n, hf_5n, hf_6n, -, -, -, -, -, -, h2n_eq, h3n_eq, h4n_eq,
      h6n_eq, -, -, -⟩ := layout_fits_10n dbase S.dim (hspace.of_le (by omega))
    wram_exec * [adaptiveKrylovCore, hmem2, hmem1, hn0, hmem_m, hdbase_eq,
      h2n_eq, h3n_eq, h4n_eq, h6n_eq]
    wram_call (callVecCopy (len := S.dim) (srcBase := dbase) (dstBase := dbase + S.dim) hfit_1 hf_1n
      (hspace.of_le (by omega)) (Or.inr (by omega)) (by wram_simp) (by wram_simp) (by wram_simp))
      with z1 ⟨hcop1, hmod1, hfr1⟩
    wram_simp at hcop1 hmod1
    wram_exec *
    wram_call (callFindNonzero (n := S.dim) (aBase := dbase + S.dim) hfit_1 (hspace.of_le
      (by omega)) (by wram_simp) (by wram_simp)) with z2 ⟨h2_le, h2_z, h2_nz, h2_mem, hfr2⟩
    wram_simp at h2_z h2_nz h2_mem
    wram_exec *
    let Bunit : ℕ := 2 * S.dim * (13 * CSR.m S.dim S.rows + 10 * S.dim + 24) +
      13 * CSR.m S.dim S.rows + 101 * S.dim + 9 * Nat.log 2 S.modulus + 284
    let I (g : Polynomial (ZMod S.modulus)) (z : Data 32) : Prop :=
      g.Monic ∧ g ∣ f ∧ HoldsCSR S z.mem ∧ HoldsVec dbase S.dim S.modulus z.mem S.toRhs ∧
      HoldsVec (dbase + S.dim) S.dim S.modulus z.mem
        ((Polynomial.aeval S.toMatrix g).mulVec S.toRhs) ∧
      HoldsPoly (dbase + 6 * S.dim) g.natDegree S.modulus z.mem g ∧
      Modifies (Block.mk (dbase + S.dim) (9 * S.dim + 4)).footprint x₀.mem z.mem ∧
      AdaptiveState S g.natDegree z
    refine WP.of_loop_potential_state I (fun g => (f.natDegree - g.natDegree) * Bunit)
      ?_ (s := 1) ?_ ?_
    · rintro g z ⟨hg_mon, hg_dvd, hzcsr, hzb, hzy, hzF, hzm,
        hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, -, hr9_le, hz_z, hz_nz⟩ hc
      have hi0_lt : z.regs 9 < S.dim := by simpa only [Cond.holds_lt, hr3] using hc
      obtain ⟨h, z', hh_mon, hh_pos, hgh_dvd, he, hmod_r, hy', hF', hrest⟩ :=
        adaptiveRound_exec S (i₀ := ⟨z.regs 9, hi0_lt⟩) hg_mon hg_dvd
          (fun h0 => hz_nz hi0_lt (by simpa [h0, dbase] using hzy ⟨z.regs 9, hi0_lt⟩))
          hmod hspace hzcsr hzy hzF hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 rfl
      have hgh_deg := Polynomial.natDegree_mul hg_mon.ne_zero hh_mon.ne_zero
      have hgh_le : (g * h).natDegree ≤ f.natDegree :=
        Polynomial.natDegree_le_of_dvd hgh_dvd (minpolyVec_monic _ _).ne_zero
      refine ⟨g * h, z', _, he, ⟨hg_mon.mul hh_mon, hgh_dvd,
        holdsCSR_frame hzcsr (block_disj_ge (by omega)) hmod_r, holdsVec_frame hzb (block_disj_right
          (by omega)) hmod_r, hy', hF', modifies_trans_self hzm hmod_r, hrest⟩, ?_⟩
      rw [show f.natDegree - g.natDegree = h.natDegree + (f.natDegree - (g * h).natDegree) by omega,
        Nat.add_mul]
      exact Nat.add_le_add_right (by simp only [Bunit, Nat.mul_add]; omega) _
    · have hm0 : Modifies (Block.mk (dbase + S.dim) (9 * S.dim + 4)).footprint x₀.mem z2.mem :=
        h2_mem.symm ▸ modifies_trans_self (Modifies.write_of_owns ⟨by omega, by omega⟩ _)
          (modifies_bsub le_rfl (by omega) hmod1)
      refine ⟨Polynomial.monic_one, one_dvd _, holdsCSR_frame hcsr0 (block_disj_ge (by omega)) hm0,
        holdsVec_frame hb0 (block_disj_right (by omega)) hm0, fun i => by
          simpa [h2_mem, hcop1 i.val i.isLt, Function.update_of_ne
            (show dbase + i.val ≠ dbase + 6 * S.dim by omega)] using hb0 i,
        ⟨by simp, fun j hj => by
          simpa [Nat.le_zero.mp (by simpa using hj), h2_mem,
            hmod1 (dbase + 6 * S.dim) (block_not_mem (by omega))] using (ZMod.val_one _).symm⟩,
        by simpa using hm0, by wram_simp * [Polynomial.natDegree_one], by regs_frame, by regs_frame,
        by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame,
        by wram_simp [h2_le], by simpa [h2_mem] using h2_z, by simpa [h2_mem] using h2_nz⟩
    · rintro g z ⟨hg_mon, hg_dvd, hzcsr, hzb, hzy, hzF, hzm,
        hr1, hr2, hr3, hr4, -, hr6, hr7, -, hr10, hr9_le, hz_z, -⟩ hstop
      have hg_eq : g = f := Polynomial.eq_of_monic_of_associated hg_mon (minpolyVec_monic _ _)
        (associated_of_dvd_dvd hg_dvd <| (aeval_mulVec_eq_zero_iff S.toMatrix S.toRhs g).mp <|
          funext fun i => (ZMod.val_eq_zero _).mp <| hzy i ▸ hz_z i.val
            (i.isLt.trans_le (not_lt.mp (by simpa only [Cond.holds_lt, hr3] using hstop))))
      subst hg_eq
      wram_call (adaptivePostLoop_exec S (Nat.pos_of_ne_zero hn0) hmod hspace hzcsr hzb hzF hr1 hr2
        hr3 hr4 hr6 hr7 hr10) with y ⟨hmod_p, hy_deg, hy_st, hy_vec, hy_F, hdec_p, hnz_c0, hz_c0⟩
      have hmod_all := modifies_trans_self
        (modifies_bsub (b2 := dbase) (l2 := 10 * S.dim + 32) (by omega) (by omega) hzm)
        (modifies_union_bsub (by omega) (by omega) (by omega) (by omega) hmod_p)
      refine ⟨?_, hmod_all, holdsCSR_frame hcsr0 (block_disj_ge le_rfl) hmod_all,
        hy_deg, hy_st, hy_vec, hy_F, hdec_p, hnz_c0, hz_c0⟩
      simpa only [Bunit, Polynomial.natDegree_one, Nat.sub_zero] using adaptive_time_arith
        (Nat.pos_of_ne_zero hn0) (natDegree_minpolyVec_le _ _) prime_one_le_log2

/-- **Unconditional Deterministic Coordinate-Adaptive Krylov Solver (`O(n + m)` Space,
`O((d + 1) n (n + m) + (d + 1) log p)` Time, Zero Randomness).** Starts from standard
`Data.init (encodeAdaptiveInput S)` (all registers initially `0`, `mem 0 = input.length`) under
word-width bounds `Fits w (p^2 + p + 4)` and `Fits w (CSR.dbase n rows + 10 * n + 32)`, computes
`minpolyVec S.toMatrix S.toRhs` (with exact degree `y.regs rDeg` and canonical `< p` coefficients
and solution/kernel vector entries) across all prime characteristics `p ≥ 2` (including `p = 2`),
packs the length-prefixed canonical output list `adaptiveKrylovOutput S` at `rOut`, and solves
every nonsingular sparse system (or returns a certified nonzero kernel vector when
`(minpolyVec).coeff 0 = 0`) within `adaptiveKrylovTime` instructions
(`O((n + 1) n (n + m) + (n + 1) log p)` worst-case at `d = n`, trading worst-case time for
`O(n + m)` space and small-`d` sensitivity). -/
theorem adaptiveKrylovCode_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    (hcan : S.IsCanonical) (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 32)) :
    let f := minpolyVec S.toMatrix S.toRhs
    ∃ y, ExecWithin w adaptiveKrylovCode (Data.init (encodeAdaptiveInput S)) y
      (adaptiveKrylovTime S.dim (CSR.m S.dim S.rows) f.natDegree S.modulus) ∧
      Modifies (Block.mk (CSR.dbase S.dim S.rows) (10 * S.dim + 32)).footprint
        (Data.init (encodeAdaptiveInput S) : Data 32).mem y.mem ∧
      y.regs rOut = CSR.dbase S.dim S.rows + 7 * S.dim + 1 ∧
      outputList y.mem (y.regs rOut) = adaptiveKrylovOutput S ∧
      y.regs rDeg = f.natDegree ∧
      decodePoly S y = f ∧
      (∀ i : Fin S.dim, y.mem (CSR.dbase S.dim S.rows + 2 * S.dim + i.val) < S.modulus) ∧
      (∀ j ≤ f.natDegree, y.mem (CSR.dbase S.dim S.rows + 6 * S.dim + j) < S.modulus) ∧
      (f.coeff 0 ≠ 0 → y.regs rStatus = 1 ∧ S.toMatrix *ᵥ decodeVec S y = S.toRhs) ∧
      (f.coeff 0 = 0 → y.regs rStatus = 2 ∧ decodeVec S y ≠ 0 ∧
        S.toMatrix *ᵥ decodeVec S y = 0) := by
  intro f
  have hd_le : f.natDegree ≤ S.dim := natDegree_minpolyVec_le S.toMatrix S.toRhs
  have hst_le : adaptiveKrylovStatus S ≤ 2 := by unfold adaptiveKrylovStatus; split_ifs <;> omega
  obtain ⟨z, he1, hmod1, hcsr1, hdeg1, hst1, hx1, hF1, -, hnz1, hz1⟩ :=
    adaptiveKrylovCore_exec S hcan hmod hspace
  obtain ⟨y, he2, hmod2, hy_st, hy_deg, hy_out, hy_x, hy_F, hy_list⟩ :=
    packAdaptiveOutput_exec S hmod hspace hcsr1 hx1 hF1 hst1 hst_le hdeg1
  have hge : 6 * S.dim + 6 * f.natDegree + 48 ≤
      adaptiveKrylovTime S.dim (CSR.m S.dim S.rows) f.natDegree S.modulus := by
    unfold adaptiveKrylovTime spmvTime
    have h1 : 6 * S.dim + 6 * f.natDegree + 48 ≤ 96 * S.dim + 380 := by omega
    omega
  have hdec_eq : decodeVec S y = decodeVec S z := by
    rw [decodeVec_eq_of_holdsVec hy_x, decodeVec_eq_of_holdsVec hx1]
  refine ⟨y, (he1.seq he2).mono (by dsimp only [f] at hge ⊢; omega),
    modifies_trans_self hmod1 (modifies_bsub (by omega) (by dsimp only [f] at hd_le; omega) hmod2),
    hy_out, hy_list, hy_deg, decodePoly_eq_of_holdsPoly hy_deg hy_F,
    fun i => by rw [hy_x i]; exact ZMod.val_lt _,
    fun j hj => by rw [hy_F.2 j hj]; exact ZMod.val_lt _,
    fun hc0 => by
      obtain ⟨hs1, hsol⟩ := hnz1 hc0
      exact ⟨by omega, hdec_eq ▸ hsol⟩,
    fun hc0 => by
      obtain ⟨hs2, hne, hker⟩ := hz1 hc0
      exact ⟨by omega, hdec_eq ▸ hne, hdec_eq ▸ hker⟩⟩

/-- **Compiled Coordinate-Adaptive Krylov Solver (`ExecutesList` from `State.init`).**
Halts within `adaptiveKrylovTime n m d p + 1 = O((d + 1) n (n + m) + (d + 1) log p)` instructions
(including the final `halt`) returning `adaptiveKrylovOutput S` as a length-prefixed canonical
`< p` array. -/
theorem adaptiveKrylovProgram_executesList {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    (hcan : S.IsCanonical) (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 32)) :
    ∃ steps ≤ adaptiveKrylovTime S.dim (CSR.m S.dim S.rows)
        (minpolyVec S.toMatrix S.toRhs).natDegree S.modulus + 1,
      ExecutesList w adaptiveKrylovProgram (State.init (encodeAdaptiveInput S))
        (adaptiveKrylovOutput S) steps := by
  have hd_le : (minpolyVec S.toMatrix S.toRhs).natDegree ≤ S.dim :=
    natDegree_minpolyVec_le S.toMatrix S.toRhs
  obtain ⟨y, ⟨steps, hsteps, hexec⟩, -, hy_out, hy_list, -, -, -, -, -, -⟩ :=
    adaptiveKrylovCode_exec S hcan hmod hspace
  have hfit_out : Fits w (y.regs rOut + (outputList y.mem (y.regs rOut)).length) := by
    rw [hy_list, hy_out]
    simp only [adaptiveKrylovOutput, List.length_cons, List.length_append, List.length_map,
      List.length_finRange, List.length_range]
    exact hspace.of_le (by omega)
  refine ⟨steps + 1, Nat.add_le_add_right hsteps 1, ?_⟩
  have hex := hexec.executesList rOut hfit_out
  rwa [hy_list] at hex

/-- Fixed-program `Program.ComputesListInTime` certificate for unconditional deterministic
coordinate-adaptive Krylov solving (`O((d + 1) n (n + m) + (d + 1) log p)` time, `O(n + m)` space).
-/
theorem adaptiveKrylovProgram_computesListInTime :
    adaptiveKrylovProgram.ComputesListInTime
      (fun _ (inst : PrimeSparseSystem) => encodeAdaptiveInput inst.system)
      (fun inst _ =>
        haveI : Fact inst.system.modulus.Prime := ⟨inst.modulusPrime⟩
        adaptiveKrylovTime inst.system.dim (CSR.m inst.system.dim inst.system.rows)
          (minpolyVec inst.system.toMatrix inst.system.toRhs).natDegree inst.system.modulus + 1)
      (fun inst w =>
        inst.system.IsCanonical ∧
        Fits w (inst.system.modulus * inst.system.modulus + inst.system.modulus + 4) ∧
        Fits w (CSR.dbase inst.system.dim inst.system.rows + 10 * inst.system.dim + 32))
      (fun inst =>
        haveI : Fact inst.system.modulus.Prime := ⟨inst.modulusPrime⟩
        adaptiveKrylovOutput inst.system) := by
  rintro inst w ⟨hcan, hmod, hspace⟩ _
  have : Fact inst.system.modulus.Prime := ⟨inst.modulusPrime⟩
  obtain ⟨steps, hle, hex⟩ := adaptiveKrylovProgram_executesList inst.system hcan hmod hspace
  exact ⟨steps, hex, hle⟩

/-- `adaptiveKrylovProgram` does not read the machine word width (`width%`). -/
theorem not_readsWidth_adaptiveKrylovProgram : ¬ adaptiveKrylovProgram.ReadsWidth := by
  apply Code.not_readsWidth_program
  decide +kernel

/-- `adaptiveKrylovProgram` is deterministic (`rand`-free). -/
theorem isRandFree_adaptiveKrylovProgram : adaptiveKrylovProgram.IsRandFree := by
  rw [adaptiveKrylovProgram, Code.isRandFree_program]
  decide +kernel

end Cslib.Algorithms.WordRAM.SparseLinearAlgebra

