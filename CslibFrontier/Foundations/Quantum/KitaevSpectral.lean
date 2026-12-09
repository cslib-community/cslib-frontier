/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.JordanProjectors
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Chebyshev

/-!
# Kitaev's Geometrical Lemma, Path-Laplacian Gap, and Clock-Space Soundness

This module formalizes the spectral lower-bound machinery underlying Kitaev's circuit-to-Hamiltonian
clock construction ([KitaevShenVyalyi2002], Section 14.4, Lemma 14.4):

1. **Kitaev's Geometrical Lemma** (`ProjectorPair.norm_sq_P0_add_P1_le`,
   `ProjectorPair.kitaev_geometrical_lemma`, `ProjectorPair.kitaev_geometrical_lemma_of_norm_mul`):
   for orthogonal projections `P0, P1` on a complex Hilbert space whose range angle satisfies
   `‖⟪P0 ψ, P1 ψ⟫_ℂ‖ ≤ c * ‖P0 ψ‖ * ‖P1 ψ‖` (in particular, when `‖P1 (P0 u)‖ ≤ c * ‖u‖`),
   every state `ψ` obeys `‖P0 ψ‖² + ‖P1 ψ‖² ≤ (1 + c) * ‖ψ‖²` and hence
   `(1 - c) * ‖ψ‖² ≤ ‖(1 - P0) ψ‖² + ‖(1 - P1) ψ‖²`.
2. **Vector-Valued Path-Laplacian Spectral Gap** (`pathMean`, `pathLaplacian_var_le`,
   `pathLaplacian_spectral_gap`): an elementary telescoping Cauchy–Schwarz bound showing that any
   sequence `v : Fin (T + 1) → V` in a complex inner product space satisfies
   `(1 / (T + 1)²) * ∑ i, ‖v i - pathMean v‖² ≤ (1 / 2) * ∑ k : Fin T, ‖v k.succ - v k.castSucc‖²`.
3. **Combined Kitaev Clock-Space Soundness** (`kitaev_clock_soundness`): combining the geometrical
   lemma on clock-register histories with the path-Laplacian gap yields the `Ω((1 - √s) / (T + 1)³)`
   ground-energy lower bound for history-state Hamiltonians with endpoint projections `P0, P1`
   satisfying `‖P1 (P0 φ)‖ ≤ √s * ‖φ‖`.

## Main definitions

* `Cslib.Quantum.pathMean`: uniform average `(T + 1)⁻¹ • ∑ t, v t` of a path `v : Fin (T + 1) → V`.

## Main results

* `Cslib.Quantum.ProjectorPair.norm_sq_P0_add_P1_le`: `‖P0 ψ‖² + ‖P1 ψ‖² ≤ (1 + c) * ‖ψ‖²`.
* `Cslib.Quantum.ProjectorPair.kitaev_geometrical_lemma`:
  `(1 - c) * ‖ψ‖² ≤ ‖(1 - P0) ψ‖² + ‖(1 - P1) ψ‖²` ([KitaevShenVyalyi2002], Lemma 14.4).
* `Cslib.Quantum.ProjectorPair.kitaev_geometrical_lemma_of_norm_mul`: operator-norm corollary of
  Kitaev's geometrical lemma.
* `Cslib.Quantum.pathLaplacian_var_le`, `Cslib.Quantum.pathLaplacian_spectral_gap`: elementary
  `Ω(1 / (T + 1)²)` Poincaré / path-Laplacian spectral gap in any complex inner product space.
* `Cslib.Quantum.kitaev_clock_soundness`: combined `((1 - √s) / (2 (T + 1)³)) * ∑ ‖v t‖²` lower
  bound for Kitaev clock-space Hamiltonians.

## References

* [A. Yu. Kitaev, A. H. Shen, M. N. Vyalyi, *Classical and Quantum Computation*]
  [KitaevShenVyalyi2002], Section 14.4, Lemma 14.4.
-/

public section

namespace Cslib.Quantum

open Finset
open scoped InnerProductSpace

/-! ### Elementary inner-product helpers -/

section Helpers

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private theorem re_inner_self_eq_norm_sq (x : V) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  change ((‖x‖ : ℂ) ^ 2).re = ‖x‖ ^ 2
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

private theorem norm_add_sq_eq (x y : V) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 := by
  have h := congrArg Complex.re (inner_add_add_self (𝕜 := ℂ) x y)
  simp only [re_inner_self_eq_norm_sq, Complex.add_re] at h
  have hre : (⟪y, x⟫_ℂ).re = (⟪x, y⟫_ℂ).re := by
    rw [← inner_conj_symm x y, Complex.conj_re]
  linarith

private theorem norm_sub_sq_eq (x y : V) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 := by
  have h := norm_add_sq_eq x (-y)
  rw [← sub_eq_add_neg, norm_neg, inner_neg_right, Complex.neg_re] at h
  linarith

/-- Finite-sum Cauchy–Schwarz inequality for complex inner products. -/
private theorem sq_norm_sum_inner_le {ι : Type*} [Fintype ι] (a b : ι → V) :
    ‖∑ t : ι, ⟪a t, b t⟫_ℂ‖ ^ 2 ≤ (∑ t : ι, ‖a t‖ ^ 2) * (∑ t : ι, ‖b t‖ ^ 2) := by
  have h1 : ‖∑ t : ι, ⟪a t, b t⟫_ℂ‖ ≤ ∑ t : ι, ‖a t‖ * ‖b t‖ :=
    (norm_sum_le univ _).trans
      (Finset.sum_le_sum fun t _ => norm_inner_le_norm (a t) (b t))
  have h2 : ‖∑ t : ι, ⟪a t, b t⟫_ℂ‖ ^ 2 ≤ (∑ t : ι, ‖a t‖ * ‖b t‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  exact h2.trans (Finset.sum_mul_sq_le_sq_mul_sq univ (fun t => ‖a t‖) (fun t => ‖b t‖))

/-- Abstract 5-line Cauchy–Schwarz geometrical lemma for finite-sum vector projections:
if `u, w` satisfy the orthogonal-projection identities `∑ Re ⟪v t, u t⟫ = ∑ ‖u t‖²` and
`∑ Re ⟪v t, w t⟫ = ∑ ‖w t‖²` together with the overlap bound
`‖∑ ⟪u t, w t⟫‖² ≤ c² (∑ ‖u t‖²) (∑ ‖w t‖²)` for `c ≥ 0`, then
`(1 - c) ∑ ‖v t‖² ≤ ∑ ‖v t - u t‖² + ∑ ‖v t - w t‖²`. -/
private theorem sum_geometrical_lemma {ι : Type*} [Fintype ι]
    (v u w : ι → V) {c : ℝ} (hc : 0 ≤ c)
    (hu : ∑ t : ι, (⟪v t, u t⟫_ℂ).re = ∑ t : ι, ‖u t‖ ^ 2)
    (hw : ∑ t : ι, (⟪v t, w t⟫_ℂ).re = ∑ t : ι, ‖w t‖ ^ 2)
    (hcross : ‖∑ t : ι, ⟪u t, w t⟫_ℂ‖ ^ 2 ≤
      c ^ 2 * (∑ t : ι, ‖u t‖ ^ 2) * (∑ t : ι, ‖w t‖ ^ 2)) :
    (1 - c) * ∑ t : ι, ‖v t‖ ^ 2 ≤
      ∑ t : ι, ‖v t - u t‖ ^ 2 + ∑ t : ι, ‖v t - w t‖ ^ 2 := by
  set Sv : ℝ := ∑ t : ι, ‖v t‖ ^ 2
  set Su : ℝ := ∑ t : ι, ‖u t‖ ^ 2
  set Sw : ℝ := ∑ t : ι, ‖w t‖ ^ 2
  have hSu0 : 0 ≤ Su := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSw0 : 0 ≤ Sw := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSv0 : 0 ≤ Sv := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdiff_u : ∑ t : ι, ‖v t - u t‖ ^ 2 = Sv - Su := by
    simp_rw [norm_sub_sq_eq]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hu]
    ring
  have hdiff_w : ∑ t : ι, ‖v t - w t‖ ^ 2 = Sv - Sw := by
    simp_rw [norm_sub_sq_eq]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw]
    ring
  have hre_cross : 2 * (∑ t : ι, (⟪u t, w t⟫_ℂ).re) ≤ c * (Su + Sw) := by
    have hre_le : ∑ t : ι, (⟪u t, w t⟫_ℂ).re ≤ ‖∑ t : ι, ⟪u t, w t⟫_ℂ‖ := by
      rw [← Complex.re_sum]
      exact Complex.re_le_norm _
    have hnorm_le : ‖∑ t : ι, ⟪u t, w t⟫_ℂ‖ ≤ c * (Real.sqrt Su * Real.sqrt Sw) := by
      have hrhs0 : 0 ≤ c * (Real.sqrt Su * Real.sqrt Sw) := by positivity
      have hsq : ‖∑ t : ι, ⟪u t, w t⟫_ℂ‖ ^ 2 ≤ (c * (Real.sqrt Su * Real.sqrt Sw)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hSu0, Real.sq_sqrt hSw0]
        linarith
      nlinarith [norm_nonneg (∑ t : ι, ⟪u t, w t⟫_ℂ)]
    have hamgm : 2 * (Real.sqrt Su * Real.sqrt Sw) ≤ Su + Sw := by
      nlinarith [sq_nonneg (Real.sqrt Su - Real.sqrt Sw), Real.sq_sqrt hSu0, Real.sq_sqrt hSw0]
    nlinarith
  have hsum_add : ∑ t : ι, ‖u t + w t‖ ^ 2 ≤ (1 + c) * (Su + Sw) := by
    simp_rw [norm_add_sq_eq]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have hcs : (Su + Sw) ^ 2 ≤ Sv * ∑ t : ι, ‖u t + w t‖ ^ 2 := by
    have hre_eq : Su + Sw = (∑ t : ι, ⟪v t, u t + w t⟫_ℂ).re := by
      rw [Complex.re_sum]
      simp_rw [inner_add_right, Complex.add_re]
      rw [Finset.sum_add_distrib, hu, hw]
    have hre_le : Su + Sw ≤ ‖∑ t : ι, ⟪v t, u t + w t⟫_ℂ‖ := by
      rw [hre_eq]
      exact Complex.re_le_norm _
    have hpow : (Su + Sw) ^ 2 ≤ ‖∑ t : ι, ⟪v t, u t + w t⟫_ℂ‖ ^ 2 :=
      pow_le_pow_left₀ (by linarith) hre_le 2
    exact hpow.trans (sq_norm_sum_inner_le v (fun t => u t + w t))
  have hmain : Su + Sw ≤ (1 + c) * Sv := by
    by_cases h0 : Su + Sw = 0
    · rw [h0]; nlinarith
    · have hpos : 0 < Su + Sw := lt_of_le_of_ne (by linarith) (Ne.symm h0)
      have hsq : (Su + Sw) ^ 2 ≤ (1 + c) * Sv * (Su + Sw) := by
        calc (Su + Sw) ^ 2
            ≤ Sv * ∑ t : ι, ‖u t + w t‖ ^ 2 := hcs
          _ ≤ Sv * ((1 + c) * (Su + Sw)) := mul_le_mul_of_nonneg_left hsum_add hSv0
          _ = (1 + c) * Sv * (Su + Sw) := by ring
      nlinarith
  linarith

end Helpers

/-! ### Kitaev's Geometrical Lemma -/

namespace ProjectorPair

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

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

private theorem inner_self_P0 (π : ProjectorPair H) (ψ : H) :
    ⟪ψ, π.P0 ψ⟫_ℂ = ⟪π.P0 ψ, π.P0 ψ⟫_ℂ := by
  conv_lhs => rw [← π.P0_P0 ψ]
  rw [← π.inner_P0_left]

private theorem inner_self_P1 (π : ProjectorPair H) (ψ : H) :
    ⟪ψ, π.P1 ψ⟫_ℂ = ⟪π.P1 ψ, π.P1 ψ⟫_ℂ := by
  conv_lhs => rw [← π.P1_P1 ψ]
  rw [← π.inner_P1_left]

private theorem norm_sq_one_sub_P0 (π : ProjectorPair H) (ψ : H) :
    ‖(1 - π.P0) ψ‖ ^ 2 = ‖ψ‖ ^ 2 - ‖π.P0 ψ‖ ^ 2 := by
  change ‖ψ - π.P0 ψ‖ ^ 2 = _
  rw [norm_sub_sq_eq, π.inner_self_P0, re_inner_self_eq_norm_sq]
  ring

private theorem norm_sq_one_sub_P1 (π : ProjectorPair H) (ψ : H) :
    ‖(1 - π.P1) ψ‖ ^ 2 = ‖ψ‖ ^ 2 - ‖π.P1 ψ‖ ^ 2 := by
  change ‖ψ - π.P1 ψ‖ ^ 2 = _
  rw [norm_sub_sq_eq, π.inner_self_P1, re_inner_self_eq_norm_sq]
  ring

/-- **Kitaev's projection sum bound** ([KitaevShenVyalyi2002], Lemma 14.4):
if orthogonal projections `P0, P1` satisfy `‖⟪P0 ψ, P1 ψ⟫_ℂ‖ ≤ c * ‖P0 ψ‖ * ‖P1 ψ‖` with `0 ≤ c`,
then `‖P0 ψ‖² + ‖P1 ψ‖² ≤ (1 + c) * ‖ψ‖²` for every `ψ`. -/
theorem norm_sq_P0_add_P1_le (π : ProjectorPair H) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ψ : H, ‖⟪π.P0 ψ, π.P1 ψ⟫_ℂ‖ ≤ c * ‖π.P0 ψ‖ * ‖π.P1 ψ‖) (ψ : H) :
    ‖π.P0 ψ‖ ^ 2 + ‖π.P1 ψ‖ ^ 2 ≤ (1 + c) * ‖ψ‖ ^ 2 := by
  set A : ℝ := ‖π.P0 ψ‖ ^ 2 + ‖π.P1 ψ‖ ^ 2
  have hA0 : 0 ≤ A := by positivity
  have hre_inner : (⟪ψ, π.P0 ψ + π.P1 ψ⟫_ℂ).re = A := by
    rw [inner_add_right, Complex.add_re, π.inner_self_P0, π.inner_self_P1,
      re_inner_self_eq_norm_sq, re_inner_self_eq_norm_sq]
  have hcs : A ^ 2 ≤ ‖ψ‖ ^ 2 * ‖π.P0 ψ + π.P1 ψ‖ ^ 2 := by
    have hle : A ≤ ‖ψ‖ * ‖π.P0 ψ + π.P1 ψ‖ := by
      calc A = (⟪ψ, π.P0 ψ + π.P1 ψ⟫_ℂ).re := hre_inner.symm
        _ ≤ ‖⟪ψ, π.P0 ψ + π.P1 ψ⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖ψ‖ * ‖π.P0 ψ + π.P1 ψ‖ := norm_inner_le_norm ψ (π.P0 ψ + π.P1 ψ)
    calc A ^ 2 ≤ (‖ψ‖ * ‖π.P0 ψ + π.P1 ψ‖) ^ 2 := pow_le_pow_left₀ hA0 hle 2
      _ = ‖ψ‖ ^ 2 * ‖π.P0 ψ + π.P1 ψ‖ ^ 2 := mul_pow _ _ 2
  have hsum : ‖π.P0 ψ + π.P1 ψ‖ ^ 2 ≤ (1 + c) * A := by
    rw [norm_add_sq_eq]
    have hre : (⟪π.P0 ψ, π.P1 ψ⟫_ℂ).re ≤ c * ‖π.P0 ψ‖ * ‖π.P1 ψ‖ :=
      (Complex.re_le_norm _).trans (h ψ)
    have hamgm : 2 * (‖π.P0 ψ‖ * ‖π.P1 ψ‖) ≤ ‖π.P0 ψ‖ ^ 2 + ‖π.P1 ψ‖ ^ 2 := by
      nlinarith [sq_nonneg (‖π.P0 ψ‖ - ‖π.P1 ψ‖)]
    nlinarith
  by_cases hA : A = 0
  · rw [hA]; positivity
  · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
    have hsq : A ^ 2 ≤ (1 + c) * ‖ψ‖ ^ 2 * A := by
      calc A ^ 2 ≤ ‖ψ‖ ^ 2 * ‖π.P0 ψ + π.P1 ψ‖ ^ 2 := hcs
        _ ≤ ‖ψ‖ ^ 2 * ((1 + c) * A) := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
        _ = (1 + c) * ‖ψ‖ ^ 2 * A := by ring
    nlinarith

/-- **Kitaev's Geometrical Lemma** ([KitaevShenVyalyi2002], Lemma 14.4):
if orthogonal projections `P0, P1` satisfy `‖⟪P0 ψ, P1 ψ⟫_ℂ‖ ≤ c * ‖P0 ψ‖ * ‖P1 ψ‖` with `0 ≤ c`,
then `(1 - c) * ‖ψ‖² ≤ ‖(1 - P0) ψ‖² + ‖(1 - P1) ψ‖²` for every `ψ`. -/
theorem kitaev_geometrical_lemma (π : ProjectorPair H) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ψ : H, ‖⟪π.P0 ψ, π.P1 ψ⟫_ℂ‖ ≤ c * ‖π.P0 ψ‖ * ‖π.P1 ψ‖) (ψ : H) :
    (1 - c) * ‖ψ‖ ^ 2 ≤ ‖(1 - π.P0) ψ‖ ^ 2 + ‖(1 - π.P1) ψ‖ ^ 2 := by
  rw [π.norm_sq_one_sub_P0, π.norm_sq_one_sub_P1]
  linarith [π.norm_sq_P0_add_P1_le hc h ψ]

private theorem norm_inner_P0_P1_le_of_norm_mul (π : ProjectorPair H) {c : ℝ}
    (h : ∀ u : H, ‖π.P1 (π.P0 u)‖ ≤ c * ‖u‖) (φ : H) :
    ‖⟪π.P0 φ, π.P1 φ⟫_ℂ‖ ≤ c * ‖π.P0 φ‖ * ‖π.P1 φ‖ := by
  have hinner : ⟪π.P0 φ, π.P1 φ⟫_ℂ = ⟪π.P1 (π.P0 φ), π.P1 φ⟫_ℂ := by
    conv_lhs => rw [← π.P1_P1 φ]
    rw [← π.inner_P1_left]
  rw [hinner]
  have hP1P0 : ‖π.P1 (π.P0 φ)‖ ≤ c * ‖π.P0 φ‖ := by
    have h0 := h (π.P0 φ)
    rwa [π.P0_P0] at h0
  calc ‖⟪π.P1 (π.P0 φ), π.P1 φ⟫_ℂ‖
      ≤ ‖π.P1 (π.P0 φ)‖ * ‖π.P1 φ‖ := norm_inner_le_norm _ _
    _ ≤ (c * ‖π.P0 φ‖) * ‖π.P1 φ‖ := mul_le_mul_of_nonneg_right hP1P0 (norm_nonneg _)
    _ = c * ‖π.P0 φ‖ * ‖π.P1 φ‖ := by ring

/-- Operator-norm form of Kitaev's geometrical lemma ([KitaevShenVyalyi2002], Lemma 14.4):
if `‖P1 (P0 u)‖ ≤ c * ‖u‖` for all `u` with `0 ≤ c`, then
`(1 - c) * ‖ψ‖² ≤ ‖(1 - P0) ψ‖² + ‖(1 - P1) ψ‖²` for every `ψ`. -/
theorem kitaev_geometrical_lemma_of_norm_mul (π : ProjectorPair H) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u : H, ‖π.P1 (π.P0 u)‖ ≤ c * ‖u‖) (ψ : H) :
    (1 - c) * ‖ψ‖ ^ 2 ≤ ‖(1 - π.P0) ψ‖ ^ 2 + ‖(1 - π.P1) ψ‖ ^ 2 :=
  π.kitaev_geometrical_lemma hc (π.norm_inner_P0_P1_le_of_norm_mul h) ψ

end ProjectorPair

/-! ### Vector-Valued Path-Laplacian Spectral Gap -/

/-- Uniform path average `((T + 1) : ℂ)⁻¹ • ∑ t : Fin (T + 1), v t`. -/
@[expose] noncomputable def pathMean {V : Type*} [AddCommGroup V] [Module ℂ V] {T : ℕ}
    (v : Fin (T + 1) → V) : V :=
  (((T + 1 : ℝ) : ℂ)⁻¹) • ∑ t : Fin (T + 1), v t

section PathLaplacian

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private theorem sum_sub_pathMean {T : ℕ} (v : Fin (T + 1) → V) :
    ∑ t : Fin (T + 1), (v t - pathMean v) = 0 := by
  have hne : ((T : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (show (T + 1 : ℝ) ≠ 0 by positivity)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ]
  simp only [pathMean, smul_smul, Nat.cast_add, Nat.cast_one,
    Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
  rw [mul_inv_cancel₀ hne, one_smul, sub_self]

/-- Pairwise-difference variance identity:
`∑ i, ∑ j, ‖v i - v j‖² = 2 * (T + 1) * ∑ i, ‖v i - pathMean v‖²`. -/
private theorem sum_pair_norm_sub_sq {T : ℕ} (v : Fin (T + 1) → V) :
    ∑ i : Fin (T + 1), ∑ j : Fin (T + 1), ‖v i - v j‖ ^ 2 =
      2 * (T + 1 : ℝ) * ∑ i : Fin (T + 1), ‖v i - pathMean v‖ ^ 2 := by
  let x : Fin (T + 1) → V := fun i => v i - pathMean v
  have hxsum : ∑ i : Fin (T + 1), x i = 0 := sum_sub_pathMean v
  have hsub (i j : Fin (T + 1)) : v i - v j = x i - x j := by
    simp only [x, sub_sub_sub_cancel_right]
  have hcross : ∑ i : Fin (T + 1), ∑ j : Fin (T + 1), (⟪x i, x j⟫_ℂ).re = 0 := by
    have h1 :
        ∑ i : Fin (T + 1), ∑ j : Fin (T + 1), ⟪x i, x j⟫_ℂ = ⟪∑ i, x i, ∑ j, x j⟫_ℂ := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
    rw [hxsum, inner_zero_left] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.re_sum, Complex.zero_re] at hre
    exact hre
  calc ∑ i : Fin (T + 1), ∑ j : Fin (T + 1), ‖v i - v j‖ ^ 2
      = ∑ i : Fin (T + 1), ∑ j : Fin (T + 1),
          (‖x i‖ ^ 2 - 2 * (⟪x i, x j⟫_ℂ).re + ‖x j‖ ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hsub i j, norm_sub_sq_eq]
    _ = (∑ i : Fin (T + 1), ∑ _j : Fin (T + 1), ‖x i‖ ^ 2) -
          2 * (∑ i : Fin (T + 1), ∑ j : Fin (T + 1), (⟪x i, x j⟫_ℂ).re) +
          (∑ _i : Fin (T + 1), ∑ j : Fin (T + 1), ‖x j‖ ^ 2) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = 2 * (T + 1 : ℝ) * ∑ i : Fin (T + 1), ‖x i‖ ^ 2 := by
          rw [hcross]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one, ← Finset.mul_sum, mul_zero, sub_zero]
          ring

omit [InnerProductSpace ℂ V] in
/-- Telescoping identity along a path `v : Fin (T + 1) → V`. -/
private theorem sub_eq_sum_steps {T : ℕ} (v : Fin (T + 1) → V) :
    ∀ (d i : ℕ) (hd : i + d < T + 1),
      v ⟨i + d, hd⟩ - v ⟨i, by omega⟩ =
        ∑ k ∈ (univ : Finset (Fin T)).filter (fun k => i ≤ k.val ∧ k.val < i + d),
          (v k.succ - v k.castSucc)
  | 0, i, hd => by
    have hempty : (univ : Finset (Fin T)).filter (fun k => i ≤ k.val ∧ k.val < i + 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k _
      omega
    rw [hempty, Finset.sum_empty]
    simp only [Nat.add_zero, sub_self]
  | d + 1, i, hd => by
    have ih := sub_eq_sum_steps v d i (by omega)
    let k0 : Fin T := ⟨i + d, by omega⟩
    have hfilt :
        (univ : Finset (Fin T)).filter (fun k => i ≤ k.val ∧ k.val < i + (d + 1)) =
          insert k0 ((univ : Finset (Fin T)).filter (fun k => i ≤ k.val ∧ k.val < i + d)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, k0]
      omega
    have hk0_not_mem :
        k0 ∉ (univ : Finset (Fin T)).filter (fun k => i ≤ k.val ∧ k.val < i + d) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, k0]
      omega
    rw [hfilt, Finset.sum_insert hk0_not_mem, ← ih]
    have hsucc : k0.succ = ⟨i + (d + 1), hd⟩ := Fin.ext (by simp only [Fin.val_succ, k0]; omega)
    have hcast : k0.castSucc = ⟨i + d, by omega⟩ := Fin.ext rfl
    rw [hsucc, hcast]
    abel

omit [InnerProductSpace ℂ V] in
/-- Every pairwise squared difference along a path is bounded by `T` times the path energy. -/
private theorem norm_sub_sq_le_mul_energy {T : ℕ} (v : Fin (T + 1) → V) (i j : Fin (T + 1)) :
    ‖v i - v j‖ ^ 2 ≤ (T : ℝ) * ∑ k : Fin T, ‖v k.succ - v k.castSucc‖ ^ 2 := by
  have hle_of_le (a b : Fin (T + 1)) (hab : a.val ≤ b.val) :
      ‖v b - v a‖ ^ 2 ≤ (T : ℝ) * ∑ k : Fin T, ‖v k.succ - v k.castSucc‖ ^ 2 := by
    let S : Finset (Fin T) :=
      (univ : Finset (Fin T)).filter (fun k => a.val ≤ k.val ∧ k.val < b.val)
    have htele : v b - v a = ∑ k ∈ S, (v k.succ - v k.castSucc) := by
      have h := sub_eq_sum_steps v (b.val - a.val) a.val (by omega)
      have hb : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (T + 1)) = b :=
        Fin.ext (Nat.add_sub_of_le hab)
      have ha : (⟨a.val, by omega⟩ : Fin (T + 1)) = a := Fin.ext rfl
      have hS : (univ : Finset (Fin T)).filter
          (fun k => a.val ≤ k.val ∧ k.val < a.val + (b.val - a.val)) = S := by
        ext k
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [hb, ha, hS] at h
      exact h
    have hnorm : ‖v b - v a‖ ≤ ∑ k ∈ S, ‖v k.succ - v k.castSucc‖ := by
      rw [htele]
      exact norm_sum_le S _
    have hsq1 : ‖v b - v a‖ ^ 2 ≤ (∑ k ∈ S, ‖v k.succ - v k.castSucc‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hsq2 : (∑ k ∈ S, ‖v k.succ - v k.castSucc‖) ^ 2 ≤
        (S.card : ℝ) * ∑ k ∈ S, ‖v k.succ - v k.castSucc‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hcard : (S.card : ℝ) ≤ (T : ℝ) := by
      have hc : S.card ≤ (univ : Finset (Fin T)).card := Finset.card_le_card (Finset.subset_univ S)
      rw [Finset.card_univ, Fintype.card_fin] at hc
      exact_mod_cast hc
    have hsum_le : ∑ k ∈ S, ‖v k.succ - v k.castSucc‖ ^ 2 ≤
        ∑ k : Fin T, ‖v k.succ - v k.castSucc‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _
    have hS0 : 0 ≤ ∑ k ∈ S, ‖v k.succ - v k.castSucc‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc ‖v b - v a‖ ^ 2
        ≤ (S.card : ℝ) * ∑ k ∈ S, ‖v k.succ - v k.castSucc‖ ^ 2 := hsq1.trans hsq2
      _ ≤ (T : ℝ) * ∑ k ∈ S, ‖v k.succ - v k.castSucc‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcard hS0
      _ ≤ (T : ℝ) * ∑ k : Fin T, ‖v k.succ - v k.castSucc‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg T)
  rcases le_total i.val j.val with hij | hji
  · rw [norm_sub_rev]
    exact hle_of_le i j hij
  · exact hle_of_le j i hji

/-- **Path-Laplacian variance bound**: for any sequence `v : Fin (T + 1) → V` in a complex inner
product space, the total squared deviation from `pathMean v` is bounded by
`((T * (T + 1)) / 2)` times the path-Laplacian Dirichlet energy. -/
theorem pathLaplacian_var_le {T : ℕ} (v : Fin (T + 1) → V) :
    ∑ i : Fin (T + 1), ‖v i - pathMean v‖ ^ 2 ≤
      ((T * (T + 1) : ℝ) / 2) * ∑ k : Fin T, ‖v k.succ - v k.castSucc‖ ^ 2 := by
  set E : ℝ := ∑ k : Fin T, ‖v k.succ - v k.castSucc‖ ^ 2
  have hpair :
      ∑ i : Fin (T + 1), ∑ j : Fin (T + 1), ‖v i - v j‖ ^ 2 ≤
        ((T + 1 : ℝ) * (T + 1 : ℝ)) * ((T : ℝ) * E) := by
    calc ∑ i : Fin (T + 1), ∑ j : Fin (T + 1), ‖v i - v j‖ ^ 2
        ≤ ∑ _i : Fin (T + 1), ∑ _j : Fin (T + 1), ((T : ℝ) * E) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            norm_sub_sq_le_mul_energy v i j
      _ = ((T + 1 : ℝ) * (T + 1 : ℝ)) * ((T : ℝ) * E) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]
          ring
  rw [sum_pair_norm_sub_sq v] at hpair
  have hpos : (0 : ℝ) < T + 1 := by positivity
  nlinarith

/-- **Vector-valued path-Laplacian spectral gap `Ω(1 / (T + 1)²)`**:
for any sequence `v : Fin (T + 1) → V` in a complex inner product space,
`(1 / (T + 1)²) * ∑ i, ‖v i - pathMean v‖² ≤ (1 / 2) * ∑ k : Fin T, ‖v k.succ - v k.castSucc‖²`. -/
theorem pathLaplacian_spectral_gap {T : ℕ} (v : Fin (T + 1) → V) :
    ((1 : ℝ) / ((T + 1 : ℝ) ^ 2)) * ∑ i : Fin (T + 1), ‖v i - pathMean v‖ ^ 2 ≤
      (1 / 2 : ℝ) * ∑ k : Fin T, ‖v k.succ - v k.castSucc‖ ^ 2 := by
  set E : ℝ := ∑ k : Fin T, ‖v k.succ - v k.castSucc‖ ^ 2
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpos : (0 : ℝ) < (T + 1 : ℝ) ^ 2 := by positivity
  have hvar := pathLaplacian_var_le v
  have h1 :
      ((1 : ℝ) / ((T + 1 : ℝ) ^ 2)) * ∑ i : Fin (T + 1), ‖v i - pathMean v‖ ^ 2 ≤
        ((1 : ℝ) / ((T + 1 : ℝ) ^ 2)) * (((T * (T + 1) : ℝ) / 2) * E) :=
    mul_le_mul_of_nonneg_left hvar (by positivity)
  have hcoeff : ((1 : ℝ) / ((T + 1 : ℝ) ^ 2)) * ((T * (T + 1) : ℝ) / 2) ≤ (1 / 2 : ℝ) := by
    have hT1 : (0 : ℝ) < T + 1 := by positivity
    rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc ((1 : ℝ) / ((T + 1 : ℝ) ^ 2)) * ∑ i : Fin (T + 1), ‖v i - pathMean v‖ ^ 2
      ≤ ((1 : ℝ) / ((T + 1 : ℝ) ^ 2)) * (((T * (T + 1) : ℝ) / 2) * E) := h1
    _ = (((1 : ℝ) / ((T + 1 : ℝ) ^ 2)) * ((T * (T + 1) : ℝ) / 2)) * E := by ring
    _ ≤ (1 / 2 : ℝ) * E := mul_le_mul_of_nonneg_right hcoeff hE0

end PathLaplacian

/-! ### Combined Kitaev Clock-Space Soundness Theorem -/

/-- **Combined Kitaev Clock-Space Soundness Theorem** ([KitaevShenVyalyi2002], Section 14.4):
for orthogonal endpoint projections `P0, P1` on a complex Hilbert space `V` satisfying the
soundness bound `‖P1 (P0 φ)‖ ≤ √s * ‖φ‖` (`0 ≤ s ≤ 1`) and any clock horizon `1 ≤ T`, every
history vector `v : Fin (T + 1) → V` satisfies
`((1 - √s) / (2 * (T + 1)³)) * ∑ t, ‖v t‖² ≤ ‖(1 - P0) (v 0)‖² + ‖(1 - P1) (v T)‖² +
(1 / 2) * ∑ k, ‖v k.succ - v k.castSucc‖²`. -/
theorem kitaev_clock_soundness {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (π : ProjectorPair V) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hsound : ∀ φ : V, ‖π.P1 (π.P0 φ)‖ ≤ Real.sqrt s * ‖φ‖)
    {T : ℕ} (hT : 1 ≤ T) (v : Fin (T + 1) → V) :
    ((1 - Real.sqrt s) / (2 * ((T + 1 : ℝ) ^ 3))) * ∑ t : Fin (T + 1), ‖v t‖ ^ 2 ≤
      ‖(1 - π.P0) (v ⟨0, Nat.zero_lt_succ T⟩)‖ ^ 2 +
      ‖(1 - π.P1) (v (Fin.last T))‖ ^ 2 +
      (1 / 2 : ℝ) * ∑ k : Fin T, ‖v k.succ - v k.castSucc‖ ^ 2 := by
  let t0 : Fin (T + 1) := ⟨0, Nat.zero_lt_succ T⟩
  let tT : Fin (T + 1) := Fin.last T
  have ht0_ne_tT : t0 ≠ tT := by
    intro heq
    have hval := congrArg Fin.val heq
    simp only [t0, tT, Fin.val_last] at hval
    omega
  have hT_ne_zero : T ≠ 0 := by omega
  let m : V := pathMean v
  let u : Fin (T + 1) → V := fun _ => m
  let w : Fin (T + 1) → V := fun t =>
    if t.val = 0 then π.P0 (v t) else if t.val = T then π.P1 (v t) else v t
  let uTilde : Fin (T + 1) → V := fun t =>
    if t.val = 0 then π.P0 m else if t.val = T then π.P1 m else m
  -- Projection identity for `u`: `∑ Re ⟪v t, u t⟫ = ∑ ‖u t‖²`
  have hu : ∑ t : Fin (T + 1), (⟪v t, u t⟫_ℂ).re = ∑ t : Fin (T + 1), ‖u t‖ ^ 2 := by
    have hinner : ∑ t : Fin (T + 1), ⟪v t, u t⟫_ℂ = ∑ t : Fin (T + 1), ⟪u t, u t⟫_ℂ := by
      have hsum_v : ∑ t : Fin (T + 1), v t = ((T + 1 : ℝ) : ℂ) • m := by
        have hne : ((T + 1 : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (show (T + 1 : ℝ) ≠ 0 by positivity)
        simp only [m, pathMean, smul_smul, mul_inv_cancel₀ hne, one_smul]
      calc ∑ t : Fin (T + 1), ⟪v t, u t⟫_ℂ
          = ⟪∑ t : Fin (T + 1), v t, m⟫_ℂ := by simp only [u, sum_inner]
        _ = ⟪((T + 1 : ℝ) : ℂ) • m, m⟫_ℂ := by rw [hsum_v]
        _ = ((T + 1 : ℝ) : ℂ) * ⟪m, m⟫_ℂ := by rw [inner_smul_left, Complex.conj_ofReal]
        _ = ∑ _t : Fin (T + 1), ⟪m, m⟫_ℂ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_add, Nat.cast_one, Complex.ofReal_add, Complex.ofReal_natCast,
              Complex.ofReal_one]
    have hre := congrArg Complex.re hinner
    simp only [Complex.re_sum, re_inner_self_eq_norm_sq] at hre
    exact hre
  -- Projection identity for `w`: `∑ Re ⟪v t, w t⟫ = ∑ ‖w t‖²`
  have hw : ∑ t : Fin (T + 1), (⟪v t, w t⟫_ℂ).re = ∑ t : Fin (T + 1), ‖w t‖ ^ 2 := by
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h0 : t.val = 0
    · simp only [w, h0, ↓reduceIte, π.inner_self_P0, re_inner_self_eq_norm_sq]
    · by_cases hlast : t.val = T
      · simp only [w, hlast, hT_ne_zero, ↓reduceIte, π.inner_self_P1, re_inner_self_eq_norm_sq]
      · simp only [w, h0, hlast, ↓reduceIte, re_inner_self_eq_norm_sq]
  -- Evaluate `∑ ‖v t - w t‖²` at the two endpoints `t0` and `tT`
  have hdiff_w :
      ∑ t : Fin (T + 1), ‖v t - w t‖ ^ 2 =
        ‖(1 - π.P0) (v t0)‖ ^ 2 + ‖(1 - π.P1) (v tT)‖ ^ 2 := by
    have hsum :
        ∑ t : Fin (T + 1), ‖v t - w t‖ ^ 2 =
          ‖v t0 - w t0‖ ^ 2 + ‖v tT - w tT‖ ^ 2 := by
      refine Finset.sum_eq_add t0 tT ht0_ne_tT ?_
        (fun h => absurd (Finset.mem_univ t0) h)
        (fun h => absurd (Finset.mem_univ tT) h)
      intro t _ ⟨ht0, htT⟩
      have h0val : t.val ≠ 0 := fun hv => ht0 (Fin.ext hv)
      have hTval : t.val ≠ T := fun hv => htT (Fin.ext (by simp only [tT, Fin.val_last]; exact hv))
      simp only [w, h0val, hTval, ↓reduceIte, sub_self, norm_zero, zero_pow two_ne_zero]
    rw [hsum]
    have hw0 : v t0 - w t0 = (1 - π.P0) (v t0) := by
      simp only [w, t0, ↓reduceIte]
      rfl
    have hwT : v tT - w tT = (1 - π.P1) (v tT) := by
      simp only [w, tT, Fin.val_last, hT_ne_zero, ↓reduceIte]
      rfl
    rw [hw0, hwT]
  -- Cross-term bound: `‖∑ ⟪u t, w t⟫‖² ≤ ((T + √s) / (T + 1)) * (∑ ‖u t‖²) * (∑ ‖w t‖²)`
  have hsqrt_nonneg : 0 ≤ Real.sqrt s := Real.sqrt_nonneg s
  have hsqrt_le_one : Real.sqrt s ≤ 1 := by
    have hsq : (Real.sqrt s) ^ 2 ≤ 1 ^ 2 := by
      rw [Real.sq_sqrt hs0, one_pow]
      exact hs1
    nlinarith
  have hP0P1_le : ‖π.P0 m‖ ^ 2 + ‖π.P1 m‖ ^ 2 ≤ (1 + Real.sqrt s) * ‖m‖ ^ 2 :=
    π.norm_sq_P0_add_P1_le hsqrt_nonneg (π.norm_inner_P0_P1_le_of_norm_mul hsound) m
  have hsum_u : ∑ t : Fin (T + 1), ‖u t‖ ^ 2 = (T + 1 : ℝ) * ‖m‖ ^ 2 := by
    simp only [u, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
  have hsum_uTilde_eq :
      ∑ t : Fin (T + 1), ‖uTilde t‖ ^ 2 =
        ‖π.P0 m‖ ^ 2 + ‖π.P1 m‖ ^ 2 + ((T : ℝ) - 1) * ‖m‖ ^ 2 := by
    have hdiff_sum :
        ∑ t : Fin (T + 1), (‖uTilde t‖ ^ 2 - ‖m‖ ^ 2) =
          (‖uTilde t0‖ ^ 2 - ‖m‖ ^ 2) + (‖uTilde tT‖ ^ 2 - ‖m‖ ^ 2) := by
      refine Finset.sum_eq_add t0 tT ht0_ne_tT ?_
        (fun h => absurd (Finset.mem_univ t0) h)
        (fun h => absurd (Finset.mem_univ tT) h)
      intro t _ ⟨ht0, htT⟩
      have h0val : t.val ≠ 0 := fun hv => ht0 (Fin.ext hv)
      have hTval : t.val ≠ T := fun hv => htT (Fin.ext (by simp only [tT, Fin.val_last]; exact hv))
      simp only [uTilde, h0val, hTval, ↓reduceIte, sub_self]
    have hu0 : uTilde t0 = π.P0 m := by simp only [uTilde, t0, ↓reduceIte]
    have huT : uTilde tT = π.P1 m := by simp only [uTilde, tT, Fin.val_last, hT_ne_zero, ↓reduceIte]
    rw [Finset.sum_sub_distrib, hu0, huT] at hdiff_sum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one] at hdiff_sum
    linarith
  have hsum_uTilde_le :
      ∑ t : Fin (T + 1), ‖uTilde t‖ ^ 2 ≤
        (((T : ℝ) + Real.sqrt s) / (T + 1 : ℝ)) * ∑ t : Fin (T + 1), ‖u t‖ ^ 2 := by
    rw [hsum_uTilde_eq, hsum_u]
    have hT1 : (T + 1 : ℝ) ≠ 0 := by positivity
    have hrhs : (((T : ℝ) + Real.sqrt s) / (T + 1 : ℝ)) * ((T + 1 : ℝ) * ‖m‖ ^ 2) =
        ((T : ℝ) + Real.sqrt s) * ‖m‖ ^ 2 := by
      field_simp [hT1]
    rw [hrhs]
    linarith
  have hinner_uw : ∑ t : Fin (T + 1), ⟪u t, w t⟫_ℂ = ∑ t : Fin (T + 1), ⟪uTilde t, w t⟫_ℂ := by
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h0 : t.val = 0
    · simp only [u, w, uTilde, h0, ↓reduceIte]
      conv_lhs => rw [← π.P0_P0 (v t)]
      rw [← π.inner_P0_left]
    · by_cases hlast : t.val = T
      · simp only [u, w, uTilde, hlast, hT_ne_zero, ↓reduceIte]
        conv_lhs => rw [← π.P1_P1 (v t)]
        rw [← π.inner_P1_left]
      · simp only [u, w, uTilde, h0, hlast, ↓reduceIte]
  set r : ℝ := ((T : ℝ) + Real.sqrt s) / (T + 1 : ℝ)
  have hr0 : 0 ≤ r := by positivity
  set c : ℝ := Real.sqrt r
  have hc0 : 0 ≤ c := Real.sqrt_nonneg r
  have hcross :
      ‖∑ t : Fin (T + 1), ⟪u t, w t⟫_ℂ‖ ^ 2 ≤
        c ^ 2 * (∑ t : Fin (T + 1), ‖u t‖ ^ 2) * (∑ t : Fin (T + 1), ‖w t‖ ^ 2) := by
    rw [hinner_uw, Real.sq_sqrt hr0]
    have hSw0 : 0 ≤ ∑ t : Fin (T + 1), ‖w t‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact (sq_norm_sum_inner_le uTilde w).trans (mul_le_mul_of_nonneg_right hsum_uTilde_le hSw0)
  -- Apply the 5-line geometrical lemma to `(v, u, w)`
  have hgeom :
      (1 - c) * ∑ t : Fin (T + 1), ‖v t‖ ^ 2 ≤
        ∑ t : Fin (T + 1), ‖v t - u t‖ ^ 2 + ∑ t : Fin (T + 1), ‖v t - w t‖ ^ 2 :=
    sum_geometrical_lemma v u w hc0 hu hw hcross
  -- Elementary bound `1 - √(1 - x) ≥ x / 2` for `x = (1 - √s) / (T + 1)`
  have h1sub_c : (1 - Real.sqrt s) / (2 * (T + 1 : ℝ)) ≤ 1 - c := by
    have hT1 : (0 : ℝ) < T + 1 := by positivity
    set x : ℝ := (1 - Real.sqrt s) / (T + 1 : ℝ)
    have hx0 : 0 ≤ x := div_nonneg (by linarith) hT1.le
    have hx1 : x ≤ 1 := by
      rw [div_le_one hT1]
      have hTreal : (1 : ℝ) ≤ T := by exact_mod_cast hT
      linarith
    have hr_eq : r = 1 - x := by
      simp only [r, x]
      field_simp [hT1.ne']
      ring
    have hc_le : c ≤ 1 - x / 2 := by
      have hsq : c ^ 2 ≤ (1 - x / 2) ^ 2 := by
        rw [Real.sq_sqrt hr0, hr_eq]
        nlinarith
      nlinarith
    have hx_half : (1 - Real.sqrt s) / (2 * (T + 1 : ℝ)) = x / 2 := by
      simp only [x]
      rw [div_div, mul_comm (T + 1 : ℝ) 2]
    linarith
  have hSv0 : 0 ≤ ∑ t : Fin (T + 1), ‖v t‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hstep1 :
      ((1 - Real.sqrt s) / (2 * (T + 1 : ℝ))) * ∑ t : Fin (T + 1), ‖v t‖ ^ 2 ≤
        ∑ t : Fin (T + 1), ‖v t - pathMean v‖ ^ 2 +
          (‖(1 - π.P0) (v t0)‖ ^ 2 + ‖(1 - π.P1) (v tT)‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right h1sub_c hSv0
    rw [← hdiff_w]
    exact hmul.trans hgeom
  -- Scale by `1 / (T + 1)² ≤ 1` and combine with `pathLaplacian_spectral_gap`
  have hT1_pos : (0 : ℝ) < (T + 1 : ℝ) ^ 2 := by positivity
  have hinv_le_one : (1 : ℝ) / ((T + 1 : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one hT1_pos]
    nlinarith
  have hscaled :
      ((1 : ℝ) / ((T + 1 : ℝ) ^ 2)) *
          (((1 - Real.sqrt s) / (2 * (T + 1 : ℝ))) * ∑ t : Fin (T + 1), ‖v t‖ ^ 2) ≤
        ((1 : ℝ) / ((T + 1 : ℝ) ^ 2)) * ∑ t : Fin (T + 1), ‖v t - pathMean v‖ ^ 2 +
          ((1 : ℝ) / ((T + 1 : ℝ) ^ 2)) *
            (‖(1 - π.P0) (v t0)‖ ^ 2 + ‖(1 - π.P1) (v tT)‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hstep1 (by positivity : 0 ≤ (1 : ℝ) / ((T + 1 : ℝ) ^ 2))
    conv_rhs at hmul => rw [mul_add]
    exact hmul
  have hlhs_eq :
      ((1 : ℝ) / ((T + 1 : ℝ) ^ 2)) *
          (((1 - Real.sqrt s) / (2 * (T + 1 : ℝ))) * ∑ t : Fin (T + 1), ‖v t‖ ^ 2) =
        ((1 - Real.sqrt s) / (2 * ((T + 1 : ℝ) ^ 3))) * ∑ t : Fin (T + 1), ‖v t‖ ^ 2 := by
    have hT1 : (T + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hT1]
  have hend_le :
      ((1 : ℝ) / ((T + 1 : ℝ) ^ 2)) *
          (‖(1 - π.P0) (v t0)‖ ^ 2 + ‖(1 - π.P1) (v tT)‖ ^ 2) ≤
        ‖(1 - π.P0) (v t0)‖ ^ 2 + ‖(1 - π.P1) (v tT)‖ ^ 2 := by
    have hnonneg : 0 ≤ ‖(1 - π.P0) (v t0)‖ ^ 2 + ‖(1 - π.P1) (v tT)‖ ^ 2 := by positivity
    calc ((1 : ℝ) / ((T + 1 : ℝ) ^ 2)) *
            (‖(1 - π.P0) (v t0)‖ ^ 2 + ‖(1 - π.P1) (v tT)‖ ^ 2)
        ≤ 1 * (‖(1 - π.P0) (v t0)‖ ^ 2 + ‖(1 - π.P1) (v tT)‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hinv_le_one hnonneg
      _ = ‖(1 - π.P0) (v t0)‖ ^ 2 + ‖(1 - π.P1) (v tT)‖ ^ 2 := one_mul _
  have hgap := pathLaplacian_spectral_gap v
  linarith

end Cslib.Quantum
