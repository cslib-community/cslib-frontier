/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity
public import CslibFrontier.Computability.Circuit.Arithmetic.Rigidity
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Nth
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import CslibFrontier.Computability.Circuit.Linearize
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic and Transcendental Matrix Rigidity (Besicovitch 1940, Lokam 2006)

This module proves quadratic lower bounds on matrix rigidity over `ℝ` and `ℂ` for matrices of
square roots of distinct primes ([Lokam2006]; [Lokam2009], Section 2.4), exact rigidity
`(n - r) ^ 2` for matrices of algebraically independent entries ([Valiant1977, Section 6];
[Lokam2009]), and an explicit-entry algebraic unconditional `Ω(n log log n)` lower bound over `ℝ`
and `ℂ` consuming Valiant's logarithmic-depth linear-circuit criterion
(`Cslib.Circuits.Circuit.Computes.mul_log_log_lt_size`, complementing
`CslibFrontier/Computability/Circuit/Arithmetic/Rigidity.lean`):

1. **Besicovitch's linear independence theorem (`Cslib.linearIndependent_prod_sqrt_primes`,
   [Besicovitch1940]):** For any finite family of distinct primes `p : Fin m → ℕ`, the `2 ^ m`
   square-root products `T ↦ ∏ i ∈ T, √(p i)` are linearly independent over `ℚ` in `ℝ` (and hence
   in any extension field `K` with `[Algebra ℝ K]`, including `ℂ`), proved elementarily via
   explicit basis sign-flip automorphisms and `p`-adic valuation parity.
2. **Lokam's quadratic rigidity lower bound (`Matrix.le_rigidity_sqrtPrimeMatrix`, [Lokam2006]):**
   For the `n × n` matrix `Matrix.sqrtPrimeMatrix K n` with `(i, j)`-entry `√(p_{i n + j})` over
   any field `K` with `[Algebra ℝ K]` (in particular `ℝ` and `ℂ`),
   `n ^ 2 - 16 * n * r ≤ (Matrix.sqrtPrimeMatrix K n).rigidity r` for every `n, r : ℕ`.
   The proof uses elementary bihomogeneous monomial counting over `ℚ[X, Y]` (`d = n r`,
   `((2 d - 1).choose d) ^ 2 ≤ 2 ^ (4 d - 4) < 16 ^ d ≤ (16 d).choose d`) and rank-nullity to
   derive a contradiction with Besicovitch's theorem.
3. **Exact transcendental rigidity (`Matrix.rigidity_eq_sq_sub_of_algebraicIndependent`,
   [Valiant1977, Section 6]; [Lokam2009]):** If the `n ^ 2` entries of
   `X : Matrix (Fin n) (Fin n) L` are algebraically independent over a subfield `K`, then
   `X.rigidity r = (n - r) ^ 2` for every `r : ℕ` (matching `Matrix.rigidity_le_sq_sub`
   identically), proved via Schur-complement Cramer's-rule generation and `trdeg_le_cardinalMk`.
4. **Unconditional `Ω(n log log n)` logarithmic-depth linear- and polynomial-circuit lower bounds
   (`Cslib.Circuits.mul_log_log_lt_size_sqrtPrimeMatrix`,
   `Cslib.Circuits.mul_log_log_lt_size_sqrtPrimeMatrix_of_isPolynomial`):** Instantiating
   `Computes.mul_log_log_lt_size` at `e = 32, k = 2` yields
   `n * (Nat.log 2 (Nat.log 2 n) + 1) < 64 * (Nat.log 2 (4 * C) + 1) * c.size` for every `16 ≤ n`,
   `1 ≤ C`, and every fan-in-`2` affine or polynomial circuit over `ℝ` or `ℂ` of depth
   `≤ C * Nat.log 2 n` computing `Matrix.sqrtPrimeMatrix K n`.

## Scope

`Matrix.sqrtPrimeMatrix K n` is `noncomputable` (defined via `Real.sqrt` and `Nat.nth`) and has
irrational algebraic entries (unbounded rational bit complexity); this module formalizes Lokam's
quadratic rigidity and an explicit-entry unconditional `Ω(n log log n)` linear-circuit lower bound
over `ℝ` and `ℂ` (and any `[Algebra ℝ K]`), and does not resolve
Valiant's open problem for polynomial-time explicit matrices over
finite fields or `ℚ`. (`CauchySpikyRank.lean` residual roadmap:
Lokam's `Ω(2 ^ (n / 2))` spiky-rank lower bound for `Matrix.sqrtPrimeMatrix`).

## Main definitions

* `Matrix.sqrtPrimeMatrix`: the `n × n` matrix with `(i, j)`-entry `√(p_{i n + j})` (with entry
  unfolding lemma `Matrix.sqrtPrimeMatrix_apply`).

## Main results

* `Cslib.linearIndependent_prod_sqrt_primes`: Besicovitch's theorem on `ℚ`-linear independence of
  square-root products of distinct primes.
* `Matrix.le_rigidity_sqrtPrimeMatrix`: `n ^ 2 - 16 * n * r ≤ (sqrtPrimeMatrix K n).rigidity r`.
* `Matrix.rigidity_eq_sq_sub_of_algebraicIndependent`: `X.rigidity r = (n - r) ^ 2`.
* `Cslib.Circuits.mul_log_log_lt_size_sqrtPrimeMatrix`,
  `Cslib.Circuits.mul_log_log_lt_size_sqrtPrimeMatrix_of_isPolynomial`: unconditional
  `Ω(n log log n)` logarithmic-depth affine and polynomial circuit lower bounds for
  `Matrix.sqrtPrimeMatrix K n`.

## References

* [A. S. Besicovitch, *On the Linear Independence of Fractional Powers of
  Integers*][Besicovitch1940]
* [S. V. Lokam, *Quadratic Lower Bounds on Matrix Rigidity*][Lokam2006]
* [S. V. Lokam, *Complexity Lower Bounds using Linear Algebra*][Lokam2009], Section 2.4
* [L. G. Valiant, *Graph-theoretic arguments in low-level complexity*][Valiant1977], Section 6
-/

public section

open Finset

/-! ### Section 1: Besicovitch's linear independence of square roots of distinct primes -/

namespace Cslib

private theorem prod_sqrt_mul_prod_sqrt {m : ℕ} (q : Fin m → ℕ) (T₁ T₂ : Finset (Fin m)) :
    (∏ i ∈ T₁, Real.sqrt (q i)) * (∏ i ∈ T₂, Real.sqrt (q i)) =
      ((∏ i ∈ T₁ ∩ T₂, q i : ℕ) : ℝ) * ∏ i ∈ symmDiff T₁ T₂, Real.sqrt (q i) := by
  have h1 : T₁ = (T₁ \ T₂) ∪ (T₁ ∩ T₂) := (Finset.sdiff_union_inter T₁ T₂).symm
  have h2 : T₂ = (T₂ \ T₁) ∪ (T₁ ∩ T₂) := by
    rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter T₂ T₁).symm
  have hd1 : Disjoint (T₁ \ T₂) (T₁ ∩ T₂) := Finset.disjoint_sdiff_inter T₁ T₂
  have hd2 : Disjoint (T₂ \ T₁) (T₁ ∩ T₂) := by
    rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter T₂ T₁
  have hd3 : Disjoint (T₁ \ T₂) (T₂ \ T₁) :=
    Finset.disjoint_left.mpr fun a ha hb => (Finset.mem_sdiff.mp hb).2 (Finset.mem_sdiff.mp ha).1
  have hsym : symmDiff T₁ T₂ = (T₁ \ T₂) ∪ (T₂ \ T₁) := rfl
  have hp1 : ∏ i ∈ T₁, Real.sqrt (q i) =
      (∏ i ∈ T₁ \ T₂, Real.sqrt (q i)) * ∏ i ∈ T₁ ∩ T₂, Real.sqrt (q i) := by
    conv_lhs => rw [h1]
    exact Finset.prod_union hd1
  have hp2 : ∏ i ∈ T₂, Real.sqrt (q i) =
      (∏ i ∈ T₂ \ T₁, Real.sqrt (q i)) * ∏ i ∈ T₁ ∩ T₂, Real.sqrt (q i) := by
    conv_lhs => rw [h2]
    exact Finset.prod_union hd2
  rw [hp1, hp2, hsym, Finset.prod_union hd3]
  have hinter : (∏ i ∈ T₁ ∩ T₂, Real.sqrt (q i)) * (∏ i ∈ T₁ ∩ T₂, Real.sqrt (q i)) =
      ((∏ i ∈ T₁ ∩ T₂, q i : ℕ) : ℝ) := by
    rw [← Finset.prod_mul_distrib, Nat.cast_prod]
    exact Finset.prod_congr rfl fun i _ => Real.mul_self_sqrt (Nat.cast_nonneg _)
  rw [← hinter]
  ring

private theorem span_prod_sqrt_sum_repr {m : ℕ} {q : Fin m → ℕ}
    (hli : LinearIndependent ℚ fun T : Finset (Fin m) => ∏ i ∈ T, Real.sqrt (q i))
    (x : Submodule.span ℚ (Set.range fun T : Finset (Fin m) => ∏ i ∈ T, Real.sqrt (q i))) :
    (x : ℝ) = ∑ T, ((Module.Basis.span hli).repr x T : ℝ) * ∏ i ∈ T, Real.sqrt (q i) := by
  let Ksub := Submodule.span ℚ (Set.range fun T : Finset (Fin m) => ∏ i ∈ T, Real.sqrt (q i))
  have hb_val (T : Finset (Fin m)) : ((Module.Basis.span hli T : Ksub) : ℝ) =
      ∏ i ∈ T, Real.sqrt (q i) :=
    congrArg Subtype.val (Module.Basis.span_apply hli T)
  have h := congrArg Ksub.subtype ((Module.Basis.span hli).sum_repr x).symm
  simpa only [map_sum, map_smul, Submodule.coe_subtype, hb_val, Rat.smul_def] using h

private theorem mul_mem_span_prod_sqrt {m : ℕ} {q : Fin m → ℕ}
    (hli : LinearIndependent ℚ fun T : Finset (Fin m) => ∏ i ∈ T, Real.sqrt (q i))
    {x y : ℝ}
    (hx : x ∈ Submodule.span ℚ (Set.range fun T : Finset (Fin m) => ∏ i ∈ T, Real.sqrt (q i)))
    (hy : y ∈ Submodule.span ℚ (Set.range fun T : Finset (Fin m) => ∏ i ∈ T, Real.sqrt (q i))) :
    x * y ∈ Submodule.span ℚ (Set.range fun T : Finset (Fin m) => ∏ i ∈ T, Real.sqrt (q i)) := by
  let basis : Finset (Fin m) → ℝ := fun T => ∏ i ∈ T, Real.sqrt (q i)
  let b := Module.Basis.span hli
  have hx' : x = ∑ T, (b.repr ⟨x, hx⟩ T : ℝ) * basis T := span_prod_sqrt_sum_repr hli ⟨x, hx⟩
  have hy' : y = ∑ T, (b.repr ⟨y, hy⟩ T : ℝ) * basis T := span_prod_sqrt_sum_repr hli ⟨y, hy⟩
  rw [hx', hy', Finset.sum_mul]
  refine Submodule.sum_mem _ fun T₁ _ => ?_
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun T₂ _ => ?_
  have hprod :
      ((b.repr ⟨x, hx⟩ T₁ : ℝ) * basis T₁) * ((b.repr ⟨y, hy⟩ T₂ : ℝ) * basis T₂) =
      ((b.repr ⟨x, hx⟩ T₁ * b.repr ⟨y, hy⟩ T₂ * (∏ i ∈ T₁ ∩ T₂, q i : ℕ) : ℚ) •
        basis (symmDiff T₁ T₂)) := by
    rw [Rat.smul_def, Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast]
    have h := prod_sqrt_mul_prod_sqrt q T₁ T₂
    dsimp only [basis] at h ⊢
    calc ((b.repr ⟨x, hx⟩ T₁ : ℝ) * ∏ i ∈ T₁, Real.sqrt (q i)) *
          ((b.repr ⟨y, hy⟩ T₂ : ℝ) * ∏ i ∈ T₂, Real.sqrt (q i))
        = (b.repr ⟨x, hx⟩ T₁ : ℝ) * (b.repr ⟨y, hy⟩ T₂ : ℝ) *
          ((∏ i ∈ T₁, Real.sqrt (q i)) * (∏ i ∈ T₂, Real.sqrt (q i))) := by ring
      _ = (b.repr ⟨x, hx⟩ T₁ : ℝ) * (b.repr ⟨y, hy⟩ T₂ : ℝ) *
          (((∏ i ∈ T₁ ∩ T₂, q i : ℕ) : ℝ) * ∏ i ∈ symmDiff T₁ T₂, Real.sqrt (q i)) := by rw [h]
      _ = _ := by ring
  rw [hprod]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨symmDiff T₁ T₂, rfl⟩)

private theorem sqrt_prime_not_mem_span {m : ℕ} {q : Fin m → ℕ} {p : ℕ}
    (hq : ∀ i, Nat.Prime (q i)) (hp : Nat.Prime p) (hqp : ∀ i, q i ≠ p)
    (hli : LinearIndependent ℚ fun T : Finset (Fin m) => ∏ i ∈ T, Real.sqrt (q i)) :
    Real.sqrt p ∉ Submodule.span ℚ
      (Set.range fun T : Finset (Fin m) => ∏ i ∈ T, Real.sqrt (q i)) := by
  intro hmem
  let basis : Finset (Fin m) → ℝ := fun T => ∏ i ∈ T, Real.sqrt (q i)
  let Ksub : Submodule ℚ ℝ := Submodule.span ℚ (Set.range basis)
  let b : Module.Basis (Finset (Fin m)) ℚ Ksub := Module.Basis.span hli
  have hb_val (T : Finset (Fin m)) : (b T : ℝ) = basis T :=
    congrArg Subtype.val (Module.Basis.span_apply hli T)
  -- Each basis sign-flip `σ k` preserves multiplication in `ℝ`
  let σ (k : Fin m) : Ksub →ₗ[ℚ] Ksub :=
    b.constr ℚ fun T => (if k ∈ T then (-1 : ℚ) else 1) • b T
  have hσ_basis (k : Fin m) (T : Finset (Fin m)) :
      ((σ k (b T) : Ksub) : ℝ) = (if k ∈ T then (-1 : ℝ) else 1) * basis T := by
    have h1 : σ k (b T) = (if k ∈ T then (-1 : ℚ) else 1) • b T :=
      Module.Basis.constr_basis b ℚ _ T
    rw [h1, SetLike.val_smul, hb_val, Rat.smul_def]
    by_cases hk : k ∈ T <;> simp [hk]
  have hmul_mem : ∀ x y : Ksub, (x : ℝ) * (y : ℝ) ∈ Ksub := fun x y =>
    mul_mem_span_prod_sqrt hli x.property y.property
  have hσ_mul (k : Fin m) (x y : Ksub) :
      ((σ k ⟨(x : ℝ) * (y : ℝ), hmul_mem x y⟩ : Ksub) : ℝ) =
        ((σ k x : Ksub) : ℝ) * ((σ k y : Ksub) : ℝ) := by
    have hbas (T₁ T₂ : Finset (Fin m)) :
        ((σ k ⟨(b T₁ : ℝ) * (b T₂ : ℝ), hmul_mem (b T₁) (b T₂)⟩ : Ksub) : ℝ) =
          ((σ k (b T₁) : Ksub) : ℝ) * ((σ k (b T₂) : Ksub) : ℝ) := by
      have heq : (⟨(b T₁ : ℝ) * (b T₂ : ℝ), hmul_mem (b T₁) (b T₂)⟩ : Ksub) =
          ((∏ i ∈ T₁ ∩ T₂, q i : ℕ) : ℚ) • b (symmDiff T₁ T₂) := by
        apply Subtype.ext
        simp only [hb_val, SetLike.val_smul, Rat.smul_def, Rat.cast_natCast]
        exact prod_sqrt_mul_prod_sqrt q T₁ T₂
      rw [heq, map_smul, SetLike.val_smul, Rat.smul_def, Rat.cast_natCast,
        hσ_basis, hσ_basis, hσ_basis]
      have hsign : (if k ∈ symmDiff T₁ T₂ then (-1 : ℝ) else 1) =
          (if k ∈ T₁ then (-1 : ℝ) else 1) * (if k ∈ T₂ then (-1 : ℝ) else 1) := by
        simp only [Finset.mem_symmDiff]
        by_cases h1 : k ∈ T₁ <;> by_cases h2 : k ∈ T₂ <;> simp [h1, h2]
      have hpm := prod_sqrt_mul_prod_sqrt q T₁ T₂
      dsimp only [basis] at hpm ⊢
      rw [hsign]
      calc ((∏ i ∈ T₁ ∩ T₂, q i : ℕ) : ℝ) *
            (((if k ∈ T₁ then (-1 : ℝ) else 1) * (if k ∈ T₂ then (-1 : ℝ) else 1)) *
              ∏ i ∈ symmDiff T₁ T₂, Real.sqrt (q i))
          = ((if k ∈ T₁ then (-1 : ℝ) else 1) * (if k ∈ T₂ then (-1 : ℝ) else 1)) *
            (((∏ i ∈ T₁ ∩ T₂, q i : ℕ) : ℝ) * ∏ i ∈ symmDiff T₁ T₂, Real.sqrt (q i)) := by ring
        _ = ((if k ∈ T₁ then (-1 : ℝ) else 1) * (if k ∈ T₂ then (-1 : ℝ) else 1)) *
            ((∏ i ∈ T₁, Real.sqrt (q i)) * (∏ i ∈ T₂, Real.sqrt (q i))) := by rw [← hpm]
        _ = _ := by ring
    have hexp : (⟨(x : ℝ) * (y : ℝ), hmul_mem x y⟩ : Ksub) =
        ∑ T₁, ∑ T₂, (b.repr x T₁ * b.repr y T₂) •
          ⟨(b T₁ : ℝ) * (b T₂ : ℝ), hmul_mem (b T₁) (b T₂)⟩ := by
      apply Subtype.ext
      change Ksub.subtype ⟨(x : ℝ) * (y : ℝ), hmul_mem x y⟩ =
        Ksub.subtype (∑ T₁, ∑ T₂, (b.repr x T₁ * b.repr y T₂) •
          ⟨(b T₁ : ℝ) * (b T₂ : ℝ), hmul_mem (b T₁) (b T₂)⟩)
      have hx_s : (x : ℝ) = ∑ T₁, (b.repr x T₁ : ℝ) * (b T₁ : ℝ) := by
        have h := congrArg Ksub.subtype (b.sum_repr x).symm
        simpa only [map_sum, map_smul, Submodule.coe_subtype, Rat.smul_def] using h
      have hy_s : (y : ℝ) = ∑ T₂, (b.repr y T₂ : ℝ) * (b T₂ : ℝ) := by
        have h := congrArg Ksub.subtype (b.sum_repr y).symm
        simpa only [map_sum, map_smul, Submodule.coe_subtype, Rat.smul_def] using h
      simp only [map_sum, map_smul, Submodule.coe_subtype, Rat.smul_def, Rat.cast_mul]
      rw [hx_s, hy_s, Finset.sum_mul]
      refine Finset.sum_congr rfl fun T₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T₂ _ => by ring
    change Ksub.subtype (σ k ⟨(x : ℝ) * (y : ℝ), hmul_mem x y⟩) =
      Ksub.subtype (σ k x) * Ksub.subtype (σ k y)
    rw [hexp]
    have hσx : ((σ k x : Ksub) : ℝ) = ∑ T₁, (b.repr x T₁ : ℝ) * ((σ k (b T₁) : Ksub) : ℝ) := by
      have h := congrArg (Ksub.subtype.comp (σ k)) (b.sum_repr x).symm
      simpa only [LinearMap.comp_apply, map_sum, map_smul, Submodule.coe_subtype, Rat.smul_def]
        using h
    have hσy : ((σ k y : Ksub) : ℝ) = ∑ T₂, (b.repr y T₂ : ℝ) * ((σ k (b T₂) : Ksub) : ℝ) := by
      have h := congrArg (Ksub.subtype.comp (σ k)) (b.sum_repr y).symm
      simpa only [LinearMap.comp_apply, map_sum, map_smul, Submodule.coe_subtype, Rat.smul_def]
        using h
    simp only [map_sum, map_smul, Submodule.coe_subtype, Rat.smul_def, Rat.cast_mul, hbas]
    rw [hσx, hσy, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T₂ _ => by ring
  let x : Ksub := ⟨Real.sqrt p, hmem⟩
  let a : Finset (Fin m) → ℚ := fun T => b.repr x T
  have hx_eq : Real.sqrt p = ∑ T, (a T : ℝ) * basis T := by
    have h := congrArg Ksub.subtype (b.sum_repr x).symm
    simpa only [map_sum, map_smul, Submodule.coe_subtype, hb_val, Rat.smul_def] using h
  -- Every `σ k` fixes `x ^ 2 = p`, so `σ k x = ± x`
  have huniq : ∀ T₁ T₂, a T₁ ≠ 0 → a T₂ ≠ 0 → T₁ = T₂ := by
    intro T₁ T₂ h1 h2
    ext k
    have hxsq : (⟨(x : ℝ) * (x : ℝ), hmul_mem x x⟩ : Ksub) = (p : ℚ) • b ∅ := by
      apply Subtype.ext
      simp only [x, Real.mul_self_sqrt (Nat.cast_nonneg p), SetLike.val_smul, hb_val,
        basis, Finset.prod_empty, Rat.smul_def, Rat.cast_natCast, mul_one]
    have hσsq : ((σ k x : Ksub) : ℝ) ^ 2 = (x : ℝ) ^ 2 := by
      rw [sq, sq, ← hσ_mul k x x, hxsq, map_smul, SetLike.val_smul, Rat.smul_def,
        Rat.cast_natCast, hσ_basis]
      simp [basis, x, Real.mul_self_sqrt (Nat.cast_nonneg p)]
    have hpm : σ k x = x ∨ σ k x = -x := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hσsq with hpos | hneg
      · exact Or.inl (Subtype.ext hpos)
      · exact Or.inr (Subtype.ext hneg)
    have hcoeff (T : Finset (Fin m)) :
        b.repr (σ k x) T = (if k ∈ T then (-1 : ℚ) else 1) * a T := by
      have h1' : σ k x = ∑ U, ((if k ∈ U then (-1 : ℚ) else 1) * a U) • b U := by
        conv_lhs => rw [← b.sum_repr x]
        simp only [map_sum, map_smul, σ, Module.Basis.constr_basis, smul_smul, mul_comm, a]
      rw [h1', map_sum]
      change (Finsupp.applyAddHom T)
        (∑ U, b.repr (((if k ∈ U then (-1 : ℚ) else 1) * a U) • b U)) = _
      rw [map_sum]
      simp only [Finsupp.applyAddHom_apply, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
        Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    rcases hpm with hpos | hneg
    · have hc1 : (if k ∈ T₁ then (-1 : ℚ) else 1) * a T₁ = a T₁ := by
        rw [← hcoeff, hpos]
      have hc2 : (if k ∈ T₂ then (-1 : ℚ) else 1) * a T₂ = a T₂ := by
        rw [← hcoeff, hpos]
      have hk1 : k ∉ T₁ := by
        intro hmem1; simp only [hmem1, ↓reduceIte, neg_one_mul] at hc1
        exact h1 (by linarith)
      have hk2 : k ∉ T₂ := by
        intro hmem2; simp only [hmem2, ↓reduceIte, neg_one_mul] at hc2
        exact h2 (by linarith)
      simp [hk1, hk2]
    · have hc1 : (if k ∈ T₁ then (-1 : ℚ) else 1) * a T₁ = -a T₁ := by
        rw [← hcoeff, hneg, map_neg, Finsupp.coe_neg, Pi.neg_apply]
      have hc2 : (if k ∈ T₂ then (-1 : ℚ) else 1) * a T₂ = -a T₂ := by
        rw [← hcoeff, hneg, map_neg, Finsupp.coe_neg, Pi.neg_apply]
      have hk1 : k ∈ T₁ := by
        by_contra hmem1; simp only [hmem1, ↓reduceIte, one_mul] at hc1
        exact h1 (by linarith)
      have hk2 : k ∈ T₂ := by
        by_contra hmem2; simp only [hmem2, ↓reduceIte, one_mul] at hc2
        exact h2 (by linarith)
      simp [hk1, hk2]
  -- Extract the unique nonzero term `T₀`
  have hex : ∃ T₀, a T₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : Real.sqrt p = 0 := by simp [hx_eq, hall]
    have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp.pos
    exact (Real.sqrt_pos.mpr hp0).ne' h0
  obtain ⟨T₀, hT₀⟩ := hex
  have hsingle : Real.sqrt p = (a T₀ : ℝ) * basis T₀ := by
    rw [hx_eq, Finset.sum_eq_single T₀ (fun T _ hT => by
      have : a T = 0 := by by_contra hne; exact hT (huniq T T₀ hne hT₀)
      simp [this]) (fun h => absurd (Finset.mem_univ T₀) h)]
  have hsq_real : (p : ℝ) = ((a T₀) ^ 2 * (∏ i ∈ T₀, q i : ℕ) : ℚ) := by
    have h1 := congrArg (fun t : ℝ => t ^ 2) hsingle
    rw [Real.sq_sqrt (Nat.cast_nonneg p), mul_pow] at h1
    have h2 : basis T₀ ^ 2 = ((∏ i ∈ T₀, q i : ℕ) : ℝ) := by
      rw [sq, prod_sqrt_mul_prod_sqrt, Finset.inter_self, symmDiff_self, Finset.bot_eq_empty,
        Finset.prod_empty, mul_one]
    rw [h2] at h1
    simpa [Rat.cast_pow, Rat.cast_mul, Rat.cast_natCast] using h1
  have hsq_rat : (p : ℚ) = (a T₀) ^ 2 * (∏ i ∈ T₀, q i : ℕ) :=
    Rat.cast_injective (α := ℝ) (by simpa using hsq_real)
  -- Clear denominators and compare `p`-adic valuations
  have hnat : p * (a T₀).den ^ 2 = (a T₀).num.natAbs ^ 2 * ∏ i ∈ T₀, q i := by
    have hmul : (p : ℚ) * ((a T₀).den : ℚ) ^ 2 =
        ((a T₀).num : ℚ) ^ 2 * ((∏ i ∈ T₀, q i : ℕ) : ℚ) := by
      rw [hsq_rat]
      have ha : (a T₀) * ((a T₀).den : ℚ) = (a T₀).num := Rat.mul_den_eq_num (a T₀)
      calc (a T₀) ^ 2 * ↑(∏ i ∈ T₀, q i) * ↑(a T₀).den ^ 2
          = ((a T₀) * ↑(a T₀).den) ^ 2 * ↑(∏ i ∈ T₀, q i) := by ring
        _ = _ := by rw [ha]
    have hnum_sq : ((a T₀).num : ℚ) ^ 2 = ((a T₀).num.natAbs ^ 2 : ℕ) := by
      rw [Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]
    rw [hnum_sq] at hmul
    exact_mod_cast hmul
  have hprod_ne : (∏ i ∈ T₀, q i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (hq i).ne_zero
  have hnum_ne : (a T₀).num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hT₀)
  have hval := congrArg (fun n : ℕ => n.factorization p) hnat
  rw [Nat.factorization_mul hp.ne_zero (pow_ne_zero 2 (a T₀).den_pos.ne'),
    Nat.factorization_mul (pow_ne_zero 2 hnum_ne) hprod_ne,
    Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply,
    hp.factorization_self, Nat.factorization_pow, Nat.factorization_pow,
    Finsupp.coe_smul, Finsupp.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    at hval
  have hprod_val : (∏ i ∈ T₀, q i).factorization p = 0 := by
    rw [Nat.factorization_prod (fun i _ => (hq i).ne_zero)]
    change (Finsupp.applyAddHom p) (∑ i ∈ T₀, (q i).factorization) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [(hq i).factorization, hqp i]
  rw [hprod_val, add_zero] at hval
  omega

/-- **Besicovitch's theorem** ([Besicovitch1940]): for any finite family of distinct primes
`p : Fin m → ℕ`, the `2 ^ m` square-root products `T ↦ ∏ i ∈ T, √(p i)` are linearly independent
over `ℚ` in `ℝ`. -/
theorem linearIndependent_prod_sqrt_primes {m : ℕ} {p : Fin m → ℕ}
    (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p) :
    LinearIndependent ℚ fun T : Finset (Fin m) => ∏ i ∈ T, Real.sqrt (p i) := by
  induction m with
  | zero =>
    rw [linearIndependent_iff']
    intro s g hsum T hT
    have hT0 : T = ∅ := Subsingleton.elim T ∅
    subst hT0
    have hs : s = {∅} := by
      ext v
      simp [Subsingleton.elim v ∅, hT]
    subst hs
    simpa [Rat.smul_def] using hsum
  | succ m ih =>
    let q : Fin m → ℕ := fun i => p i.castSucc
    have hq : ∀ i, Nat.Prime (q i) := fun i => hp i.castSucc
    have hq_inj : Function.Injective q := hinj.comp (Fin.castSucc_injective m)
    have hli_m := ih hq hq_inj
    have hqp : ∀ i, q i ≠ p (Fin.last m) := fun i h =>
      Fin.castSucc_ne_last i (hinj h)
    have hnotmem := sqrt_prime_not_mem_span hq (hp (Fin.last m)) hqp hli_m
    let basis : Finset (Fin m) → ℝ := fun T => ∏ i ∈ T, Real.sqrt (q i)
    let Ksub : Submodule ℚ ℝ := Submodule.span ℚ (Set.range basis)
    -- Every nonzero element of `Ksub` has a multiplicative inverse in `Ksub`
    have hmul_mem : ∀ x y : Ksub, (x : ℝ) * (y : ℝ) ∈ Ksub := fun x y =>
      mul_mem_span_prod_sqrt hli_m x.property y.property
    have h1_mem : (1 : ℝ) ∈ Ksub := by
      have : (1 : ℝ) = basis ∅ := by simp [basis]
      rw [this]; exact Submodule.subset_span ⟨∅, rfl⟩
    have hinv_mem : ∀ v : Ksub, (v : ℝ) ≠ 0 → ∃ w : Ksub, (v : ℝ) * (w : ℝ) = 1 := by
      intro v hv
      have : FiniteDimensional ℚ Ksub := Module.Finite.of_basis (Module.Basis.span hli_m)
      let mulV : Ksub →ₗ[ℚ] Ksub :=
        { toFun := fun w => ⟨(v : ℝ) * (w : ℝ), hmul_mem v w⟩
          map_add' := fun w₁ w₂ => Subtype.ext (by simp [mul_add])
          map_smul' := fun c w => Subtype.ext (by simp [Rat.smul_def]; ring) }
      have hinjV : Function.Injective mulV := by
        intro w₁ w₂ h
        have h' : (v : ℝ) * (w₁ : ℝ) = (v : ℝ) * (w₂ : ℝ) := congrArg Subtype.val h
        exact Subtype.ext (mul_left_cancel₀ hv h')
      obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.mp hinjV ⟨1, h1_mem⟩
      exact ⟨w, congrArg Subtype.val hw⟩
    rw [linearIndependent_iff']
    intro s g hsum
    -- Split `s` into subsets not containing `Fin.last m` vs. containing `Fin.last m`
    let lift0 (T : Finset (Fin m)) : Finset (Fin (m + 1)) := T.map Fin.castSuccEmb
    let lift1 (T : Finset (Fin m)) : Finset (Fin (m + 1)) :=
      insert (Fin.last m) (T.map Fin.castSuccEmb)
    let c0 (T : Finset (Fin m)) : ℚ := if lift0 T ∈ s then g (lift0 T) else 0
    let c1 (T : Finset (Fin m)) : ℚ := if lift1 T ∈ s then g (lift1 T) else 0
    have hsplit : (∑ U ∈ s, g U • ∏ i ∈ U, Real.sqrt (p i)) =
        (∑ T : Finset (Fin m), c0 T • basis T) +
          Real.sqrt (p (Fin.last m)) * (∑ T : Finset (Fin m), c1 T • basis T) := by
      have hfull : (∑ U ∈ s, g U • ∏ i ∈ U, Real.sqrt (p i)) =
          ∑ U : Finset (Fin (m + 1)), (if U ∈ s then g U else 0) • ∏ i ∈ U, Real.sqrt (p i) := by
        rw [← Finset.sum_subset (Finset.subset_univ s)]
        · refine Finset.sum_congr rfl fun U hU => by simp [hU]
        · intro U _ hU; simp [hU]
      rw [hfull, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun U : Finset (Fin (m + 1)) => Fin.last m ∉ U)]
      congr 1
      · refine (Finset.sum_nbij lift0 (fun T _ => by simp [lift0])
          (fun T₁ _ T₂ _ h => Finset.map_injective Fin.castSuccEmb h) (fun U hU => ?_)
          (fun T _ => by simp [c0, lift0, basis, q])).symm
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hU
        refine ⟨Finset.univ.filter fun i : Fin m => i.castSucc ∈ U, Finset.mem_univ _, ?_⟩
        ext j
        refine Fin.lastCases (by simp [lift0, hU]) (fun i => by simp [lift0]) j
      · rw [Finset.mul_sum]
        refine (Finset.sum_nbij lift1 (fun T _ => by simp [lift1])
          (fun T₁ _ T₂ _ h => by
            have h1 : Fin.last m ∉ T₁.map Fin.castSuccEmb := by simp
            have h2 : Fin.last m ∉ T₂.map Fin.castSuccEmb := by simp
            have hmap : T₁.map Fin.castSuccEmb = T₂.map Fin.castSuccEmb := by
              have := congrArg (fun A => A.erase (Fin.last m)) h
              simpa [lift1, h1, h2] using this
            exact Finset.map_injective Fin.castSuccEmb hmap)
          (fun U hU => ?_) (fun T _ => ?_)).symm
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hU
          refine ⟨Finset.univ.filter fun i : Fin m => i.castSucc ∈ U, Finset.mem_univ _, ?_⟩
          ext j
          refine Fin.lastCases (by simp [lift1, hU]) (fun i => by simp [lift1]) j
        · have hnot : Fin.last m ∉ T.map Fin.castSuccEmb := by simp
          simp only [c1, lift1, Finset.prod_insert hnot, Finset.prod_map, Fin.castSuccEmb_apply,
            Rat.smul_def, basis, q]
          ring
    rw [hsplit] at hsum
    let u : Ksub := ⟨∑ T, c0 T • basis T,
      Submodule.sum_mem _ fun T _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨T, rfl⟩)⟩
    let v : Ksub := ⟨∑ T, c1 T • basis T,
      Submodule.sum_mem _ fun T _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨T, rfl⟩)⟩
    have hv0 : (v : ℝ) = 0 := by
      by_contra hvne
      obtain ⟨w, hw⟩ := hinv_mem v hvne
      have hsq : Real.sqrt (p (Fin.last m)) = -(u : ℝ) * (w : ℝ) := by
        have h1 : Real.sqrt (p (Fin.last m)) * (v : ℝ) = -(u : ℝ) := by linarith
        calc Real.sqrt (p (Fin.last m))
            = Real.sqrt (p (Fin.last m)) * ((v : ℝ) * (w : ℝ)) := by rw [hw, mul_one]
          _ = (Real.sqrt (p (Fin.last m)) * (v : ℝ)) * (w : ℝ) := by ring
          _ = -(u : ℝ) * (w : ℝ) := by rw [h1]
      have hmem' : Real.sqrt (p (Fin.last m)) ∈ Ksub := by
        rw [hsq, neg_mul]
        exact Submodule.neg_mem _ (hmul_mem u w)
      exact hnotmem hmem'
    have hu0 : (u : ℝ) = 0 := by
      have : (u : ℝ) + Real.sqrt (p (Fin.last m)) * (v : ℝ) = 0 := hsum
      rw [hv0, mul_zero, add_zero] at this
      exact this
    have hc0_zero : ∀ T, c0 T = 0 := fun T =>
      linearIndependent_iff'.mp hli_m Finset.univ c0 hu0 T (Finset.mem_univ T)
    have hc1_zero : ∀ T, c1 T = 0 := fun T =>
      linearIndependent_iff'.mp hli_m Finset.univ c1 hv0 T (Finset.mem_univ T)
    intro U hU
    let T : Finset (Fin m) := Finset.univ.filter fun i : Fin m => i.castSucc ∈ U
    by_cases hlast : Fin.last m ∈ U
    · have hUeq : U = lift1 T := by
        ext j
        refine Fin.lastCases (by simp [lift1, hlast]) (fun i => by simp [lift1, T]) j
      have h := hc1_zero T
      simpa [c1, ← hUeq, hU] using h
    · have hUeq : U = lift0 T := by
        ext j
        refine Fin.lastCases (by simp [lift0, hlast]) (fun i => by simp [lift0, T]) j
      have h := hc0_zero T
      simpa [c0, ← hUeq, hU] using h

end Cslib

/-! ### Section 2: Lokam's quadratic rigidity lower bound for `√(p_{ij})` -/

namespace Matrix

/-- The `n × n` matrix of square roots of the first `n ^ 2` distinct primes, embedded into any
`ℝ`-algebra `K` (in particular `ℝ` and `ℂ`) ([Lokam2006]; [Lokam2009], Section 2.4). -/
noncomputable def sqrtPrimeMatrix (K : Type*) [Semiring K] [Algebra ℝ K] (n : ℕ) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => algebraMap ℝ K (Real.sqrt (Nat.nth Nat.Prime (i.val * n + j.val)))

/-- Entry unfolding lemma for `Matrix.sqrtPrimeMatrix`. -/
theorem sqrtPrimeMatrix_apply (K : Type*) [Semiring K] [Algebra ℝ K] (n : ℕ) (i j : Fin n) :
    sqrtPrimeMatrix K n i j =
      algebraMap ℝ K (Real.sqrt (Nat.nth Nat.Prime (i.val * n + j.val))) := by
  rfl

private theorem choose_two_mul_sub_one_le (d : ℕ) (hd : 1 ≤ d) :
    (2 * d - 1).choose d ≤ 2 ^ (2 * d - 2) := by
  have hsym : (2 * d - 1).choose (d - 1) = (2 * d - 1).choose d := by
    have h := Nat.choose_symm (n := 2 * d - 1) (k := d) (by omega)
    rw [show 2 * d - 1 - d = d - 1 by omega] at h
    exact h
  have hsum : (2 * d - 1).choose (d - 1) + (2 * d - 1).choose d ≤
      ∑ j ∈ Finset.range ((2 * d - 1) + 1), (2 * d - 1).choose j := by
    have hsub : ({d - 1, d} : Finset ℕ) ⊆ Finset.range ((2 * d - 1) + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_range]
      omega
    have hne : d - 1 ≠ d := by omega
    calc (2 * d - 1).choose (d - 1) + (2 * d - 1).choose d
        = ∑ j ∈ ({d - 1, d} : Finset ℕ), (2 * d - 1).choose j := (Finset.sum_pair hne).symm
      _ ≤ ∑ j ∈ Finset.range ((2 * d - 1) + 1), (2 * d - 1).choose j :=
          Finset.sum_le_sum_of_subset hsub
  rw [Nat.sum_range_choose, hsym, ← two_mul] at hsum
  have hpow : 2 ^ (2 * d - 1) = 2 * 2 ^ (2 * d - 2) := by
    rw [show 2 * d - 1 = (2 * d - 2) + 1 by omega, pow_succ, mul_comm]
  rw [hpow] at hsum
  exact Nat.le_of_mul_le_mul_left hsum two_pos

/-- **Lokam's quadratic rigidity lower bound for `Matrix.sqrtPrimeMatrix`** ([Lokam2006];
[Lokam2009], Section 2.4): over any field `K` extending `ℝ` (in particular `ℝ` and `ℂ`),
`n ^ 2 - 16 * n * r ≤ (Matrix.sqrtPrimeMatrix K n).rigidity r` for every `n, r : ℕ`. -/
theorem le_rigidity_sqrtPrimeMatrix (K : Type*) [Field K] [Algebra ℝ K] (n r : ℕ) :
    n ^ 2 - 16 * n * r ≤ (sqrtPrimeMatrix K n).rigidity r := by
  classical
  by_cases hr0 : r = 0
  · subst hr0
    rw [mul_zero, Nat.sub_zero, rigidity_zero, diffCount_eq_card_filter]
    have hall : (Finset.univ.filter fun p : Fin n × Fin n =>
        sqrtPrimeMatrix K n p.1 p.2 ≠ (0 : Matrix (Fin n) (Fin n) K) p.1 p.2) = Finset.univ := by
      ext ⟨i, j⟩
      refine ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simp only [sqrtPrimeMatrix, Matrix.of_apply, Matrix.zero_apply]
      have hp : Nat.Prime (Nat.nth Nat.Prime (i.val * n + j.val)) :=
        Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
      have hpos : (0 : ℝ) < Real.sqrt (Nat.nth Nat.Prime (i.val * n + j.val)) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.2 hp.pos)
      exact (map_ne_zero_iff (algebraMap ℝ K) (RingHom.injective _)).mpr hpos.ne'
    rw [hall, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
  by_cases hbig : n ≤ 16 * r
  · have h0 : n ^ 2 - 16 * n * r = 0 := by
      have : n ^ 2 ≤ 16 * n * r := by nlinarith
      omega
    rw [h0]; exact Nat.zero_le _
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr0
  have hn_pos : 1 ≤ n := by omega
  let d : ℕ := n * r
  have hd_pos : 1 ≤ d := Nat.mul_pos hn_pos hr_pos
  obtain ⟨B, hBrank, hBdiff⟩ := exists_rigidity_eq (sqrtPrimeMatrix K n) r
  set S : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p => sqrtPrimeMatrix K n p.1 p.2 = B p.1 p.2 with hSdef
  have hcomp : #S + (sqrtPrimeMatrix K n).rigidity r = n ^ 2 := by
    rw [← hBdiff, diffCount_eq_card_filter]
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n × Fin n)))
      (p := fun p => sqrtPrimeMatrix K n p.1 p.2 = B p.1 p.2)
    simpa [hSdef, sq] using h
  -- Enough to show `#S < 16 * d`
  suffices hSlt : #S < 16 * d by
    have : 16 * n * r = 16 * d := by ring
    omega
  by_contra hSge
  push Not at hSge
  -- Rank-`≤ r` factorization `B = C * D` padded to inner dimension `r`
  obtain ⟨C₀, D₀, hCD₀⟩ := B.exists_eq_mul_rank
  let C : Matrix (Fin n) (Fin r) K := Matrix.of fun i k =>
    if hk : k.val < B.rank then C₀ i ⟨k.val, hk⟩ else 0
  let D : Matrix (Fin r) (Fin n) K := Matrix.of fun k j =>
    if hk : k.val < B.rank then D₀ ⟨k.val, hk⟩ j else 0
  have hBCD : B = C * D := by
    ext i j
    rw [hCD₀, Matrix.mul_apply, Matrix.mul_apply]
    have hsub : (Finset.univ : Finset (Fin B.rank)).map (Fin.castLEEmb hBrank) ⊆ Finset.univ :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [C, D, k.isLt]
    · intro k _ hk
      have hge : ¬ k.val < B.rank := fun hlt => hk (Finset.mem_map.mpr
        ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [C, D, hge]
  -- Bihomogeneous polynomials in `2 * d` variables `(X_{i, k}, Y_{k, j})` over `ℚ`
  let Var := (Fin n × Fin r) ⊕ (Fin r × Fin n)
  let polyEntry (e : Fin n × Fin n) : MvPolynomial Var ℚ :=
    ∑ k : Fin r, MvPolynomial.X (Sum.inl (e.1, k)) * MvPolynomial.X (Sum.inr (k, e.2))
  let Dom := {T : Finset (Fin n × Fin n) // T ⊆ S ∧ #T = d}
  let polyProd (T : Dom) : MvPolynomial Var ℚ := ∏ e ∈ T.val, polyEntry e
  let isBihom (ν : Var →₀ ℕ) : Prop :=
    (∑ p : Fin n × Fin r, ν (Sum.inl p) = d) ∧ (∑ q : Fin r × Fin n, ν (Sum.inr q) = d)
  have hsupp_prod : ∀ (T : Finset (Fin n × Fin n)) (ν : Var →₀ ℕ),
      ν ∈ (∏ e ∈ T, polyEntry e).support →
      (∑ p : Fin n × Fin r, ν (Sum.inl p) = #T) ∧ (∑ q : Fin r × Fin n, ν (Sum.inr q) = #T) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro ν hν
      simp only [Finset.prod_empty, MvPolynomial.support_one, Finset.mem_singleton] at hν
      subst hν
      simp
    | @insert e T he ih =>
      intro ν hν
      rw [Finset.prod_insert he] at hν
      obtain ⟨ν₁, hν₁, ν₂, hν₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hν)
      have h2 := ih ν₂ hν₂
      have h1 : (∑ p : Fin n × Fin r, ν₁ (Sum.inl p) = 1) ∧
          (∑ q : Fin r × Fin n, ν₁ (Sum.inr q) = 1) := by
        obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hν₁)
        have hmon : MvPolynomial.X (Sum.inl (e.1, k)) * MvPolynomial.X (Sum.inr (k, e.2)) =
            (MvPolynomial.monomial (Finsupp.single (Sum.inl (e.1, k)) 1 +
              Finsupp.single (Sum.inr (k, e.2)) 1) (1 : ℚ) : MvPolynomial Var ℚ) := by
          rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
        rw [hmon, MvPolynomial.support_monomial] at hk
        simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hk
        subst hk
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
          add_zero, zero_add]
        constructor
        · rw [Finset.sum_eq_single (e.1, k) (fun p _ hp => ite_eq_right fun h =>
            hp (Sum.inl.inj h).symm) (by simp)]
          simp
        · rw [Finset.sum_eq_single (k, e.2) (fun q _ hq => ite_eq_right fun h =>
            hq (Sum.inr.inj h).symm) (by simp)]
          simp
      simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib,
        Finset.card_insert_of_notMem he]
      omega
  -- Finite-dimensional codomain of bihomogeneous monomials via `Sym`
  let LMon := Sym (Fin n × Fin r) d
  let RMon := Sym (Fin r × Fin n) d
  have hLcard : Fintype.card LMon = (2 * d - 1).choose d := by
    rw [Sym.card_sym_eq_multichoose, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Nat.multichoose_eq]
    congr 1; omega
  have hRcard : Fintype.card RMon = (2 * d - 1).choose d := by
    rw [Sym.card_sym_eq_multichoose, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      mul_comm r n, Nat.multichoose_eq]
    congr 1; omega
  let splitMon (ν : Var →₀ ℕ) (hν : isBihom ν) : LMon × RMon :=
    (⟨(Finsupp.equivFunOnFinite.symm fun p => ν (Sum.inl p)).toMultiset, by
        rw [Finsupp.card_toMultiset, Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact hν.1⟩,
     ⟨(Finsupp.equivFunOnFinite.symm fun q => ν (Sum.inr q)).toMultiset, by
        rw [Finsupp.card_toMultiset, Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact hν.2⟩)
  let mkMon (lr : LMon × RMon) : Var →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (Sum.elim (fun p => lr.1.val.count p) (fun q => lr.2.val.count q))
  have hmk_split (ν : Var →₀ ℕ) (hν : isBihom ν) : mkMon (splitMon ν hν) = ν := by
    ext v; cases v <;> simp [mkMon, splitMon, Finsupp.count_toMultiset]
  -- Linear map `Ψ : (Dom → ℚ) →ₗ[ℚ] (LMon × RMon → ℚ)` recording bihomogeneous coefficients
  let Ψ : (Dom → ℚ) →ₗ[ℚ] (LMon × RMon → ℚ) :=
    { toFun := fun c lr => MvPolynomial.lcoeff ℚ (mkMon lr) (∑ T : Dom, c T • polyProd T)
      map_add' := fun c₁ c₂ => by
        ext lr
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
      map_smul' := fun a c => by
        ext lr
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, map_smul,
          RingHom.id_apply] }
  -- Compare dimensions: `finrank (LMon × RMon → ℚ) < finrank (Dom → ℚ)`
  have hdom_card : Fintype.card Dom = (#S).choose d := by
    let eDom : Dom ≃ ↥(S.powersetCard d) :=
      { toFun := fun T => ⟨T.val, Finset.mem_powersetCard.mpr T.property⟩
        invFun := fun T => ⟨T.val, Finset.mem_powersetCard.mp T.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr eDom, Fintype.card_coe, Finset.card_powersetCard]
  have hlt_dim : Module.finrank ℚ (LMon × RMon → ℚ) < Module.finrank ℚ (Dom → ℚ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_prod, hdom_card]
    have hcod_le : Fintype.card LMon * Fintype.card RMon ≤ 2 ^ (4 * d - 4) := by
      have h1 := choose_two_mul_sub_one_le d hd_pos
      calc Fintype.card LMon * Fintype.card RMon
          ≤ (2 * d - 1).choose d * (2 * d - 1).choose d :=
            Nat.mul_le_mul hLcard.le hRcard.le
        _ ≤ 2 ^ (2 * d - 2) * 2 ^ (2 * d - 2) := Nat.mul_le_mul h1 h1
        _ = 2 ^ (4 * d - 4) := by rw [← pow_add]; congr 1; omega
    have h16_lt : 2 ^ (4 * d - 4) < 16 ^ d := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
      exact Nat.pow_lt_pow_right one_lt_two (by omega)
    have hpow_le : 16 ^ d ≤ (#S).choose d := by
      have h1 := Nat.pow_mul_choose_le_choose_mul (q := 16) (by decide) d d
      rw [Nat.choose_self, mul_one] at h1
      exact h1.trans (Nat.choose_le_choose d hSge)
    exact (hcod_le.trans_lt h16_lt).trans_le hpow_le
  -- Extract nonzero kernel element `c ≠ 0`
  have hker_nontriv : LinearMap.ker Ψ ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective Ψ := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_nontriv
  -- Every coefficient of `∑ T, c T • polyProd T` vanishes, so the polynomial itself is `0`!
  have hpoly_zero : (∑ T : Dom, c T • polyProd T) = 0 := by
    ext ν
    rw [AddMonoidAlgebra.coeff_zero]
    by_cases hsupp : ν ∈ (∑ T : Dom, c T • polyProd T).support
    · obtain ⟨T, _, hT⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hsupp)
      have hT' : ν ∈ (polyProd T).support := by
        by_contra hnot
        rw [MvPolynomial.notMem_support_iff] at hnot
        rw [MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_smul_apply, hnot, smul_zero] at hT
        exact hT rfl
      have hbi : isBihom ν := by
        have h := hsupp_prod T.val ν hT'
        simpa [isBihom, T.property.2] using h
      have h0 := congrFun (LinearMap.mem_ker.mp hc_mem) (splitMon ν hbi)
      simpa [Ψ, MvPolynomial.lcoeff_apply, hmk_split ν hbi] using h0
    · exact MvPolynomial.notMem_support_iff.mp hsupp
  -- Evaluate `hpoly_zero` at `(C, D)` over `K` via `MvPolynomial.eval₂Hom`
  let qToK : ℚ →+* K := (algebraMap ℝ K).comp (algebraMap ℚ ℝ)
  let ev : MvPolynomial Var ℚ →+* K :=
    MvPolynomial.eval₂Hom qToK (Sum.elim (fun p : Fin n × Fin r => C p.1 p.2)
      (fun q : Fin r × Fin n => D q.1 q.2))
  have hev_entry (e : Fin n × Fin n) (he : e ∈ S) :
      ev (polyEntry e) = sqrtPrimeMatrix K n e.1 e.2 := by
    simp only [ev, polyEntry, map_sum, map_mul, MvPolynomial.eval₂Hom_X', Sum.elim_inl,
      Sum.elim_inr]
    have hBe : B e.1 e.2 = ∑ k : Fin r, C e.1 k * D k e.2 := by
      rw [hBCD, Matrix.mul_apply]
    rw [← hBe]
    exact ((Finset.mem_filter.mp he).2).symm
  have hev_zero :
      ∑ T : Dom, qToK (c T) * ∏ e ∈ T.val, sqrtPrimeMatrix K n e.1 e.2 = 0 := by
    have h0 := congrArg ev hpoly_zero
    rw [map_zero, map_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval₂Hom_C]
    dsimp only [polyProd]
    rw [map_prod]
    congr 1
    exact Finset.prod_congr rfl fun e he => (hev_entry e (T.property.1 he)).symm
  -- Contradict Besicovitch's linear independence lifted through `algebraMap ℝ K`
  let idxEquiv : Fin (n * n) ≃ Fin n × Fin n :=
    { toFun := fun t => (⟨t.val / n, Nat.div_lt_of_lt_mul t.isLt⟩,
        ⟨t.val % n, Nat.mod_lt _ hn_pos⟩)
      invFun := fun p => ⟨p.1.val * n + p.2.val, by
        have h1 : p.1.val + 1 ≤ n := p.1.isLt
        have h2 : p.2.val < n := p.2.isLt
        nlinarith⟩
      left_inv := fun t => Fin.ext (by
        dsimp only; rw [mul_comm, Nat.div_add_mod])
      right_inv := fun p => Prod.ext
        (Fin.ext (by
          dsimp only
          rw [mul_comm _ n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt p.2.isLt, add_zero]))
        (Fin.ext (by
          dsimp only
          rw [mul_comm _ n, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt])) }
  let primes : Fin (n * n) → ℕ := fun t => Nat.nth Nat.Prime t.val
  have hprimes : ∀ t, Nat.Prime (primes t) := fun t =>
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime t.val
  have hprimes_inj : Function.Injective primes := fun t₁ t₂ h =>
    Fin.ext ((Nat.nth_injective Nat.infinite_setOfPred_prime) h)
  have hli_real := Cslib.linearIndependent_prod_sqrt_primes hprimes hprimes_inj
  let cExt : Finset (Fin (n * n)) → ℚ := fun U =>
    if h : U.map idxEquiv.toEmbedding ⊆ S ∧ #(U.map idxEquiv.toEmbedding) = d then
      c ⟨U.map idxEquiv.toEmbedding, h⟩
    else 0
  have hsum_real_K :
      algebraMap ℝ K (∑ U : Finset (Fin (n * n)), cExt U • ∏ t ∈ U, Real.sqrt (primes t)) = 0 := by
    rw [map_sum]
    have hbi : ∑ T : Dom, qToK (c T) * ∏ e ∈ T.val, sqrtPrimeMatrix K n e.1 e.2 =
        ∑ U : Finset (Fin (n * n)),
          algebraMap ℝ K (cExt U • ∏ t ∈ U, Real.sqrt (primes t)) := by
      let filt := Finset.univ.filter fun U : Finset (Fin (n * n)) =>
        U.map idxEquiv.toEmbedding ⊆ S ∧ #(U.map idxEquiv.toEmbedding) = d
      have hsub_eq :
          (∑ U ∈ filt, algebraMap ℝ K (cExt U • ∏ t ∈ U, Real.sqrt (primes t))) =
          ∑ U : Finset (Fin (n * n)),
            algebraMap ℝ K (cExt U • ∏ t ∈ U, Real.sqrt (primes t)) := by
        refine Finset.sum_subset (Finset.subset_univ filt) fun U _ hU => ?_
        have hnot : ¬ (U.map idxEquiv.toEmbedding ⊆ S ∧ #(U.map idxEquiv.toEmbedding) = d) := by
          simpa [filt] using hU
        have h0 : cExt U = 0 := dite_eq_right hnot
        rw [h0, zero_smul, map_zero]
      rw [← hsub_eq]
      refine Finset.sum_nbij (fun T : Dom => T.val.map idxEquiv.symm.toEmbedding)
        (fun T _ => by
          simp only [filt, Finset.mem_filter, Finset.mem_univ, true_and]
          have hmap : (T.val.map idxEquiv.symm.toEmbedding).map idxEquiv.toEmbedding = T.val := by
            ext e; simp
          rw [hmap]; exact T.property)
        (fun T₁ _ T₂ _ h => Subtype.ext (Finset.map_injective idxEquiv.symm.toEmbedding h))
        (fun U hU => by
          simp only [filt, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hU
          refine ⟨⟨U.map idxEquiv.toEmbedding, hU⟩, Finset.mem_univ _, ?_⟩
          ext t; simp)
        (fun T _ => by
          have hmap : (T.val.map idxEquiv.symm.toEmbedding).map idxEquiv.toEmbedding = T.val := by
            ext e; simp
          have hcond : (T.val.map idxEquiv.symm.toEmbedding).map idxEquiv.toEmbedding ⊆ S ∧
              #((T.val.map idxEquiv.symm.toEmbedding).map idxEquiv.toEmbedding) = d := by
            rw [hmap]; exact T.property
          have hc : cExt (T.val.map idxEquiv.symm.toEmbedding) = c T := by
            dsimp only [cExt]
            rw [dite_eq_left hcond]
            congr 1; exact Subtype.ext hmap
          rw [hc, Rat.smul_def, map_mul, map_prod, Finset.prod_map]
          rfl)
    rw [← hbi]
    exact hev_zero
  have hsum_real : ∑ U : Finset (Fin (n * n)), cExt U • ∏ t ∈ U, Real.sqrt (primes t) = 0 :=
    (map_eq_zero_iff (algebraMap ℝ K) (RingHom.injective _)).mp hsum_real_K
  have hall0 := linearIndependent_iff'.mp hli_real Finset.univ cExt hsum_real
  apply hc_ne
  ext T
  have h := hall0 (T.val.map idxEquiv.symm.toEmbedding) (Finset.mem_univ _)
  have hmap : (T.val.map idxEquiv.symm.toEmbedding).map idxEquiv.toEmbedding = T.val := by
    ext e; simp
  simpa [cExt, hmap, T.property] using h

/-! ### Section 3: Exact rigidity `(n - r) ^ 2` for algebraically independent matrices -/

private theorem exists_schur_factorization {L : Type*} [Field L] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) L) :
    ∃ (f g : Fin B.rank → Fin n) (M' : Matrix (Fin B.rank) (Fin B.rank) L),
      Function.Injective f ∧ Function.Injective g ∧
      B.submatrix f g * M' = 1 ∧ M' * B.submatrix f g = 1 ∧
      B = B.submatrix id g * M' * B.submatrix f id := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' L B.row
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hκ : Fintype.card κ = B.rank := by
    rw [← finrank_span_eq_card hli, hspan, B.finrank_span_range_row]
  let e₁ : Fin B.rank ≃ κ := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hκ])
  let f : Fin B.rank → Fin n := a ∘ e₁
  have hf : Function.Injective f := ha.comp e₁.injective
  have hli_f : LinearIndependent L (B.submatrix f id).row := hli.comp e₁ e₁.injective
  have hspan_f : Submodule.span L (Set.range (B.submatrix f id).row) =
      Submodule.span L (Set.range B.row) := by
    rw [← hspan]
    congr 1
    ext v
    simp only [Set.mem_range, f, Function.comp_apply]
    refine ⟨fun ⟨k, hk⟩ => ⟨e₁ k, hk⟩, fun ⟨k, hk⟩ => ⟨e₁.symm k, ?_⟩⟩
    have hrow : (B.submatrix (a ∘ e₁) id).row (e₁.symm k) = B.row (a k) := by
      ext j; simp
    rw [hrow]
    exact hk
  have hf_rank : (B.submatrix f id).rank = B.rank :=
    hli_f.rank_matrix.trans (Fintype.card_fin B.rank)
  obtain ⟨κ', b, hb, hspan', hli'⟩ := exists_linearIndependent' L (B.submatrix f id).col
  have : Finite κ' := Finite.of_injective b hb
  have := Fintype.ofFinite κ'
  have hκ' : Fintype.card κ' = B.rank := by
    rw [← finrank_span_eq_card hli', hspan', finrank_span_range_col, hf_rank]
  let e₂ : Fin B.rank ≃ κ' := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hκ'])
  let g : Fin B.rank → Fin n := b ∘ e₂
  have hg : Function.Injective g := hb.comp e₂.injective
  obtain ⟨M', hMM'⟩ := exists_mul_eq_one_of_rank_eq_card <|
    (rank_transpose (B.submatrix f g)).symm.trans (hli'.comp e₂ e₂.injective).rank_matrix
  have hM'M : M' * B.submatrix f g = 1 := mul_eq_one_comm.mp hMM'
  -- Express every row of `B` as a linear combination of the rows of `B.submatrix f id`
  have hrow_ex (i : Fin n) :
      ∃ w : Fin B.rank → L, ∑ k : Fin B.rank, w k • (B.submatrix f id).row k = B.row i := by
    have hmem : B.row i ∈ Submodule.span L (Set.range (B.submatrix f id).row) := by
      rw [hspan_f]; exact Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
    exact ⟨fun k => c k, by simpa [Finsupp.sum_fintype] using hc⟩
  choose w hw using hrow_ex
  let W : Matrix (Fin n) (Fin B.rank) L := Matrix.of w
  have hWB : B = W * B.submatrix f id := by
    ext i j
    have hij := congrFun (hw i) j
    simpa [W, Matrix.mul_apply, Matrix.row, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      hij.symm
  have hW_eq : W = B.submatrix id g * M' := by
    have h1 : B.submatrix id g = W * B.submatrix f g := by
      ext i k
      have := congrFun₂ hWB i (g k)
      simpa [Matrix.mul_apply] using this
    calc W = W * 1 := (Matrix.mul_one W).symm
      _ = W * (B.submatrix f g * M') := by rw [hMM']
      _ = (W * B.submatrix f g) * M' := (Matrix.mul_assoc _ _ _).symm
      _ = B.submatrix id g * M' := by rw [← h1]
  exact ⟨f, g, M', hf, hg, hMM', hM'M, hWB.trans (by rw [hW_eq])⟩

private theorem mul_two_mul_sub_add_sq_sub (n r : ℕ) (hr : r ≤ n) :
    r * (2 * n - r) + (n - r) ^ 2 = n ^ 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [show 2 * (r + d) - r = r + 2 * d by omega, Nat.add_sub_cancel_left]
  ring

private theorem mul_add_sub_mul_add_sq_sub (n k : ℕ) (hk : k ≤ n) :
    k * n + (n - k) * k + (n - k) ^ 2 = n ^ 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  ring

/-- **Exact transcendental rigidity** ([Valiant1977, Section 6]; [Lokam2009]): if the `n ^ 2`
entries of `X : Matrix (Fin n) (Fin n) L` are algebraically independent over a subfield `K`, then
`X.rigidity r = (n - r) ^ 2` for every `r : ℕ` (matching `Matrix.rigidity_le_sq_sub` exactly). -/
theorem rigidity_eq_sq_sub_of_algebraicIndependent {K L : Type*} [Field K] [Field L] [Algebra K L]
    {n : ℕ} {X : Matrix (Fin n) (Fin n) L}
    (hX : AlgebraicIndependent K fun p : Fin n × Fin n => X p.1 p.2) (r : ℕ) :
    X.rigidity r = (n - r) ^ 2 := by
  classical
  refine le_antisymm (by simpa using X.rigidity_le_sq_sub r) ?_
  by_cases hr : r ≤ n
  swap
  · have h0 : n - r = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hr)
    simp [h0]
  obtain ⟨B, hBrank, hBdiff⟩ := exists_rigidity_eq X r
  obtain ⟨f, g, M', hf, hg, hMM', hM'M, hSchur⟩ := exists_schur_factorization B
  let k := B.rank
  have hk_le_r : k ≤ r := hBrank
  have hk_le_n : k ≤ n := hk_le_r.trans hr
  -- Collect the `≤ k * (2 * n - k)` generators: rows `f` and remaining entries of columns `g`
  let rowGens : Finset L := Finset.univ.image fun p : Fin k × Fin n => B (f p.1) p.2
  let colGens : Finset L :=
    ((Finset.univ.filter fun i : Fin n => i ∉ Finset.univ.image f) ×ˢ
      (Finset.univ : Finset (Fin k))).image fun p => B p.1 (g p.2)
  let gens : Finset L := rowGens ∪ colGens
  have hgens_card : #gens ≤ r * (2 * n - r) := by
    have h1 : #rowGens ≤ k * n :=
      Finset.card_image_le.trans (by simp)
    have hcomp_card : #(Finset.univ.filter fun i : Fin n => i ∉ Finset.univ.image f) = n - k := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i => i ∈ Finset.univ.image f)
      have himg : #(Finset.univ.filter fun i : Fin n => i ∈ Finset.univ.image f) = k := by
        have heq : (Finset.univ.filter fun i : Fin n => i ∈ Finset.univ.image f) =
            Finset.univ.image f := by ext i; simp
        rw [heq, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
      rw [himg, Finset.card_univ, Fintype.card_fin] at h
      omega
    have h2 : #colGens ≤ (n - k) * k :=
      Finset.card_image_le.trans (by rw [Finset.card_product, hcomp_card]; simp)
    have h3 : #gens ≤ k * n + (n - k) * k := (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
    have hmono : k * n + (n - k) * k ≤ r * (2 * n - r) := by
      have h1 := mul_add_sub_mul_add_sq_sub n k hk_le_n
      have h2 := mul_two_mul_sub_add_sq_sub n r hr
      have h3 : (n - r) ^ 2 ≤ (n - k) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    exact h3.trans hmono
  -- Every entry of `B` lies in the subfield `F₀ := IntermediateField.adjoin K (gens : Set L)`
  let F₀ : IntermediateField K L := IntermediateField.adjoin K (gens : Set L)
  have hrow_mem (a : Fin k) (j : Fin n) : B (f a) j ∈ F₀ :=
    IntermediateField.subset_adjoin K (gens : Set L) (Finset.mem_coe.mpr (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(a, j), Finset.mem_univ _, rfl⟩)))
  have hcol_mem (i : Fin n) (b : Fin k) : B i (g b) ∈ F₀ := by
    by_cases hi : i ∈ Finset.univ.image f
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hi
      exact hrow_mem a (g b)
    · exact IntermediateField.subset_adjoin K (gens : Set L) (Finset.mem_coe.mpr
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, b), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, Finset.mem_univ _⟩, rfl⟩)))
  let δ : L := (B.submatrix f g).det
  have hδ_ne : δ ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hMM'
    rw [Matrix.det_mul, Matrix.det_one] at h1
    change δ * M'.det = 1 at h1
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hδ_mem : δ ∈ F₀ := by
    rw [show δ = ∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ a : Fin k, B (f (σ a)) (g a) from
      Matrix.det_apply _]
    exact sum_mem fun σ _ => zsmul_mem (prod_mem fun a _ => hrow_mem (σ a) (g a)) _
  have hM'_eq : M' = δ⁻¹ • (B.submatrix f g).adjugate := by
    have hmul : (B.submatrix f g) * (δ⁻¹ • (B.submatrix f g).adjugate) = 1 := by
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hδ_ne, one_smul]
    calc M' = M' * 1 := (Matrix.mul_one _).symm
      _ = M' * ((B.submatrix f g) * (δ⁻¹ • (B.submatrix f g).adjugate)) := by rw [hmul]
      _ = (M' * B.submatrix f g) * (δ⁻¹ • (B.submatrix f g).adjugate) :=
          (Matrix.mul_assoc _ _ _).symm
      _ = δ⁻¹ • (B.submatrix f g).adjugate := by rw [hM'M, Matrix.one_mul]
  have hadj_mem (a b : Fin k) : (B.submatrix f g).adjugate a b ∈ F₀ := by
    rw [Matrix.adjugate_apply, Matrix.det_apply]
    refine sum_mem fun σ _ => zsmul_mem (prod_mem fun c _ => ?_) _
    simp only [Matrix.updateRow_apply]
    split_ifs
    · simp only [Pi.single_apply]
      split_ifs
      · exact one_mem F₀
      · exact zero_mem F₀
    · exact hrow_mem (σ c) (g c)
  have hB_mem (i j : Fin n) : B i j ∈ F₀ := by
    rw [hSchur, Matrix.mul_apply]
    refine sum_mem fun a _ => mul_mem ?_ (hrow_mem a j)
    rw [Matrix.mul_apply]
    refine sum_mem fun b _ => mul_mem (hcol_mem i b) ?_
    rw [hM'_eq, Matrix.smul_apply, smul_eq_mul]
    exact mul_mem (inv_mem hδ_mem) (hadj_mem b a)
  -- `F₀` is algebraic over `Algebra.adjoin K gensF₀`, so `trdeg K F₀ ≤ #gens`
  let gensF₀ : Set F₀ := Set.range fun x : gens =>
    (⟨x.val, IntermediateField.subset_adjoin K (gens : Set L) x.property⟩ : F₀)
  have htop : IntermediateField.adjoin K gensF₀ = (⊤ : IntermediateField K F₀) := by
    rw [eq_top_iff]
    intro y _
    have hy : (y : L) ∈ IntermediateField.map F₀.val (IntermediateField.adjoin K gensF₀) := by
      have hle : F₀ ≤ IntermediateField.map F₀.val (IntermediateField.adjoin K gensF₀) := by
        rw [IntermediateField.adjoin_le_iff]
        intro z hz
        exact ⟨⟨z, IntermediateField.subset_adjoin K (gens : Set L) hz⟩,
          IntermediateField.subset_adjoin K gensF₀ ⟨⟨z, hz⟩, rfl⟩, rfl⟩
      exact hle y.property
    obtain ⟨w, hw, hweq⟩ := hy
    have : w = y := Subtype.ext hweq
    rwa [← this]
  have halg_top : Algebra.IsAlgebraic (IntermediateField.adjoin K gensF₀) F₀ := by
    constructor
    intro y
    have hy : y ∈ IntermediateField.adjoin K gensF₀ := by rw [htop]; trivial
    refine ⟨Polynomial.X - Polynomial.C ⟨y, hy⟩, Polynomial.X_sub_C_ne_zero _, ?_⟩
    simp
  have halg : Algebra.IsAlgebraic (Algebra.adjoin K gensF₀) F₀ :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp halg_top
  -- Conclude `#S ≤ trdeg K F₀ ≤ #gens ≤ r * (2 * n - r)`
  set S : Finset (Fin n × Fin n) := Finset.univ.filter fun p => X p.1 p.2 = B p.1 p.2 with hSdef
  have hS_indep : AlgebraicIndependent K fun p : S => (⟨X p.val.1 p.val.2, by
      rw [(Finset.mem_filter.mp p.property).2]; exact hB_mem p.val.1 p.val.2⟩ : F₀) := by
    have hcomp : AlgebraicIndependent K fun p : S => X p.val.1 p.val.2 :=
      hX.comp Subtype.val Subtype.val_injective
    exact AlgebraicIndependent.of_comp F₀.val hcomp
  have hS_le_gens : #S ≤ #gens := by
    have h1 := hS_indep.lift_cardinalMk_le_trdeg
    have h2 : Algebra.trdeg K F₀ ≤ Cardinal.mk gensF₀ :=
      Algebra.IsAlgebraic.trdeg_le_cardinalMk K gensF₀
    have h3 : Cardinal.mk gensF₀ ≤ Cardinal.mk gens := Cardinal.mk_range_le
    have h12 := h1.trans (Cardinal.lift_le.mpr (h2.trans h3))
    simpa [Cardinal.mk_fintype, Cardinal.lift_natCast] using h12
  have hS_le : #S ≤ r * (2 * n - r) := hS_le_gens.trans hgens_card
  have hcomp : #S + X.rigidity r = n ^ 2 := by
    rw [← hBdiff, diffCount_eq_card_filter]
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n × Fin n)))
      (p := fun p => X p.1 p.2 = B p.1 p.2)
    simpa [hSdef, sq] using h
  have hident := mul_two_mul_sub_add_sq_sub n r hr
  omega

end Matrix

/-! ### Section 4: Unconditional `Ω(n log log n)` consumer of `Arithmetic/Rigidity` -/

namespace Cslib.Circuits

open scoped Matrix

private theorem sqrtPrimeMatrix_valiant_hyp (K : Type*) [Field K] [Algebra ℝ K]
    {n : ℕ} (hn : 16 ≤ n) :
    n * 2 ^ (Nat.log 2 n / 2) < (Matrix.sqrtPrimeMatrix K n).rigidity (n / 32) := by
  have hrig := Matrix.le_rigidity_sqrtPrimeMatrix K n (n / 32)
  have hpow : (2 ^ (Nat.log 2 n / 2)) ^ 2 ≤ n := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right two_pos (Nat.div_mul_le_self (Nat.log 2 n) 2)).trans
      (Nat.pow_log_le_self 2 (by omega))
  have hhalf : n * n / 2 ≤ n ^ 2 - 16 * n * (n / 32) := by
    have h1 : 16 * (n / 32) ≤ n / 2 := by omega
    have h2 : 16 * n * (n / 32) ≤ n * (n / 2) := by
      calc 16 * n * (n / 32) = n * (16 * (n / 32)) := by ring
        _ ≤ n * (n / 2) := Nat.mul_le_mul_left n h1
    have h3 : n * n / 2 + n * (n / 2) ≤ n ^ 2 := by
      have : n * (n / 2) ≤ n * n / 2 := Nat.mul_div_le_mul_div_assoc n n 2
      rw [sq]
      omega
    omega
  have hstrict : n * 2 ^ (Nat.log 2 n / 2) < n * n / 2 := by
    have h2lt : 2 * 2 ^ (Nat.log 2 n / 2) + 1 ≤ n := by
      set q := 2 ^ (Nat.log 2 n / 2)
      have hq2 : q * q ≤ n := by simpa [sq] using hpow
      nlinarith
    have hmul : 2 * (n * 2 ^ (Nat.log 2 n / 2)) + 1 < n * n := by
      calc 2 * (n * 2 ^ (Nat.log 2 n / 2)) + 1
          < n * (2 * 2 ^ (Nat.log 2 n / 2) + 1) := by nlinarith
        _ ≤ n * n := Nat.mul_le_mul_left n h2lt
    omega
  exact hstrict.trans_le (hhalf.trans hrig)

/-- **Unconditional `Ω(n log log n)` logarithmic-depth affine circuit lower bound for
`Matrix.sqrtPrimeMatrix`** ([Valiant1977, Section 6], [Lokam2006]): over any field `K` extending
`ℝ` (in particular `ℝ` and `ℂ`), for every `16 ≤ n` and `1 ≤ C`, every fan-in-`2` affine circuit of
depth `≤ C * Nat.log 2 n` computing `Matrix.sqrtPrimeMatrix K n` has
`n * (Nat.log 2 (Nat.log 2 n) + 1) < 64 * (Nat.log 2 (4 * C) + 1) * c.size`. -/
theorem mul_log_log_lt_size_sqrtPrimeMatrix (K : Type*) [Field K] [Algebra ℝ K]
    {n C : ℕ} (hn : 16 ≤ n) (hC : 1 ≤ C)
    {c : Circuit (affineSignature K) n n}
    (hc : c.Computes (affineInterpretation K) ((Matrix.sqrtPrimeMatrix K n) *ᵥ ·))
    (hfan : c.FanInAtMost 2) (hdepth : c.depth ≤ C * Nat.log 2 n) :
    n * (Nat.log 2 (Nat.log 2 n) + 1) < 64 * (Nat.log 2 (4 * C) + 1) * c.size := by
  have hlog : 2 * 2 ≤ Nat.log 2 n := by
    have h4 : Nat.log 2 16 = 4 := by decide
    have := Nat.log_mono_right (b := 2) hn
    omega
  have h := hc.mul_log_log_lt_size (C := C) (k := 2) (e := 32) (by omega) (by decide) (by decide)
    hlog (sqrtPrimeMatrix_valiant_hyp K hn) hfan hdepth
  simpa [mul_comm, mul_left_comm, mul_assoc] using h

/-- **Unconditional `Ω(n log log n)` logarithmic-depth polynomial circuit lower bound for
`Matrix.sqrtPrimeMatrix`**: the same lower bound holds for every fan-in-`2` circuit with polynomial
gates (`+, ×`, constants) over any field `K` extending `ℝ`, by linearization. -/
theorem mul_log_log_lt_size_sqrtPrimeMatrix_of_isPolynomial (K : Type*) [Field K] [Algebra ℝ K]
    {σ : Signature} {I : Interpretation σ K} (hI : I.IsPolynomial)
    {n C : ℕ} (hn : 16 ≤ n) (hC : 1 ≤ C) {c : Circuit σ n n}
    (hc : c.Computes I ((Matrix.sqrtPrimeMatrix K n) *ᵥ ·))
    (hfan : c.FanInAtMost 2) (hdepth : c.depth ≤ C * Nat.log 2 n) :
    n * (Nat.log 2 (Nat.log 2 n) + 1) < 64 * (Nat.log 2 (4 * C) + 1) * c.size := by
  have : Infinite K := Infinite.of_injective (algebraMap ℝ K) (RingHom.injective _)
  obtain ⟨c', hsize, -, hfan', hdepth', hc'⟩ := hc.exists_affine hI
  rw [← hsize]
  exact mul_log_log_lt_size_sqrtPrimeMatrix K hn hC hc' ((hfan' 2).2 hfan)
    (hdepth' ▸ hdepth)

end Cslib.Circuits
