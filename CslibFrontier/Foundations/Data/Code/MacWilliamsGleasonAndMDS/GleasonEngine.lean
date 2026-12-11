/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.MacWilliams
public import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.SelfDual
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Rat.Defs
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unified Gleason Existence and Rational Algebraic Independence Engine

This module provides the shared algebraic engine underlying Gleason's invariant-ring theorems for
Type I, Type II, and Type III self-dual codes without importing `Real`:

1. **Unified existence (`gleason_exists_unified`):** Given a MacWilliams eigenpolynomial `ψ_poly`
   of degree `≤ d₀` and step factor `φ_poly = X^s (1 - X^s)^s` of degree `≤ d₀ * r_step`, every
   MacWilliams eigenpolynomial `p` of degree `≤ d₀ * m` supported on `s ℕ` has homogenization in
   `ℤ[homog d₀ ψ_poly, homog (d₀ * r_step) φ_poly]` (and equals `p(0) · ψ_poly^m` when
   `m < r_step`).
2. **Rational algebraic independence and uniqueness (`gleason_aeval_rat_injective`,
   `gleason_existsUnique_from_exists`):** Shows injectivity of `ℚ[U, V] → ℚ[X, Y]` sending
   `(U, V) ↦ (ψ, φ)` by evaluating at `(X, Y) = (T, S · T)` in `ℚ[S][T]` and inspecting the
   minimum `φ`-degree term in a homogeneous slice, lifting integer existence to uniqueness over
   both `ℤ` and `ℚ`.

## Main results

* `Cslib.Code.MacWilliamsGleason.gleason_exists_unified`: strong-induction existence theorem for
  homogeneous MacWilliams eigenpolynomials supported on `s ℕ`.
* `Cslib.Code.MacWilliamsGleason.gleason_aeval_rat_injective`: algebraic independence of a pair
  of weighted homogeneous generators over `ℚ`.
* `Cslib.Code.MacWilliamsGleason.gleason_existsUnique_from_exists`: upgrades integer existence and
  rational injectivity to unique polynomial representations over both `ℤ` and `ℚ`.

## Implementation notes

At each induction step of `gleason_exists_unified`, subtracting `p(0) · ψ^m` cancels the constant
term, `gleason_factor_phi` factors out `X^s (1 - X^s)^s`, `gleason_quotient_deg_bound` drops the
degree by `d₀ * r_step`, and `macwPoly_quot_of_mul` cancels the eigenpolynomial factor to obtain
the MacWilliams equation for the quotient.

## References

* A. M. Gleason, *Weight polynomials of self-dual codes and the MacWilliams identities*, Actes
  Congr. Intern. Math. Nice (1970/1971).
* [F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977].
-/

assert_not_exists Real

public section

namespace Cslib.Code.MacWilliamsGleason

open Finset

/-! ### Polynomial divisibility and `X^s`-composition helpers -/

private theorem dvd_of_pow_dvd_comp_pow {s : ℕ} (hs : 1 ≤ s) (h : Polynomial ℤ) :
    ∀ r : ℕ,
      (Polynomial.X - 1 : Polynomial ℚ) ^ r ∣
        (h.map (Int.castRingHom ℚ)).comp (Polynomial.X ^ s) →
      (Polynomial.X - 1 : Polynomial ℤ) ^ r ∣ h
  | 0, _ => by simp only [pow_zero, one_dvd]
  | r + 1, hdvd => by
      have hdvd_r :
          (Polynomial.X - 1 : Polynomial ℚ) ^ r ∣
            (h.map (Int.castRingHom ℚ)).comp (Polynomial.X ^ s) :=
        dvd_trans (pow_dvd_pow _ (Nat.le_succ r)) hdvd
      rcases dvd_of_pow_dvd_comp_pow hs h r hdvd_r with ⟨h₀, rfl⟩
      have hcomp :
          (((Polynomial.X - 1 : Polynomial ℤ) ^ r * h₀).map (Int.castRingHom ℚ)).comp
            (Polynomial.X ^ s) =
          (Polynomial.X - 1 : Polynomial ℚ) ^ r *
            ((∑ j ∈ range s, (Polynomial.X : Polynomial ℚ) ^ j) ^ r *
              (h₀.map (Int.castRingHom ℚ)).comp (Polynomial.X ^ s)) := by
        have hstep :
            (((Polynomial.X - 1 : Polynomial ℤ) ^ r * h₀).map (Int.castRingHom ℚ)).comp
              (Polynomial.X ^ s) =
            ((Polynomial.X : Polynomial ℚ) ^ s - 1) ^ r *
              (h₀.map (Int.castRingHom ℚ)).comp (Polynomial.X ^ s) := by
          simp [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp]
        rw [hstep, ← mul_geom_sum (Polynomial.X : Polynomial ℚ) s, mul_pow, mul_assoc]
      rw [hcomp, pow_succ] at hdvd
      have hne : (Polynomial.X - 1 : Polynomial ℚ) ^ r ≠ 0 := by
        have h1 : (Polynomial.X - 1 : Polynomial ℚ) = Polynomial.X - Polynomial.C 1 := by simp
        rw [h1]
        exact pow_ne_zero r (Polynomial.X_sub_C_ne_zero 1)
      have hdvd1 := (mul_dvd_mul_iff_left hne).mp hdvd
      have h1_rat : (Polynomial.X - 1 : Polynomial ℚ) = Polynomial.X - Polynomial.C 1 := by simp
      rw [h1_rat] at hdvd1
      have hroot := Polynomial.dvd_iff_isRoot.mp hdvd1
      rw [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_finsetSum] at hroot
      have hsum1 : (∑ j ∈ range s, ((Polynomial.X : Polynomial ℚ) ^ j).eval 1) = (s : ℚ) := by
        simp
      rw [hsum1, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
        mul_eq_zero] at hroot
      have hs_ne : ((s : ℚ) ^ r) ≠ 0 := pow_ne_zero r (by positivity)
      have heval_rat : (h₀.map (Int.castRingHom ℚ)).eval 1 = 0 := hroot.resolve_left hs_ne
      have heval_int : h₀.eval 1 = 0 := by
        have hcast : ((h₀.eval 1 : ℤ) : ℚ) = 0 := by
          simpa [Polynomial.eval_map_apply] using heval_rat
        exact Int.cast_eq_zero.mp hcast
      have hdvd_h0 : (Polynomial.X - 1 : Polynomial ℤ) ∣ h₀ := by
        have h1_int : (Polynomial.X - 1 : Polynomial ℤ) = Polynomial.X - Polynomial.C 1 := by simp
        rw [h1_int]
        exact Polynomial.dvd_iff_isRoot.mpr heval_int
      rw [pow_succ]
      exact mul_dvd_mul_left _ hdvd_h0

private theorem coeff_comp_X_pow (p : Polynomial ℤ) {s : ℕ} (hs : 1 ≤ s) (w : ℕ) :
    (p.comp (Polynomial.X ^ s)).coeff w = if s ∣ w then p.coeff (w / s) else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      rw [Polynomial.add_comp, Polynomial.coeff_add, ihp, ihq, Polynomial.coeff_add]
      split_ifs <;> ring
  | monomial n a =>
      have hmon : Polynomial.monomial n a = Polynomial.C a * Polynomial.X ^ n :=
        Polynomial.C_mul_X_pow_eq_monomial.symm
      rw [hmon, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.X_comp, ← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hsw : s ∣ w
      · by_cases h1 : w = s * n
        · have h2 : w / s = n := by rw [h1, Nat.mul_div_cancel_left n (by omega)]
          have hite1 : (if w = s * n then (1 : ℤ) else 0) = 1 := by simp only [h1, ↓reduceIte]
          rw [hite1]
          simp only [hsw, h2, ↓reduceIte]
        · have h2 : ¬ w / s = n := fun h2 => h1 (by rw [← h2, Nat.mul_div_cancel' hsw])
          simp only [hsw, h1, h2, ↓reduceIte]
      · have h1 : ¬ w = s * n := fun h1 => hsw ⟨n, h1⟩
        simp only [hsw, h1, ↓reduceIte, mul_zero]

/-- Any polynomial of degree at most `N` supported on multiples of `s ≥ 1` factors as `h(X^s)`
with `h(0) = g(0)`. -/
private theorem exists_comp_X_pow_of_coeff_supp_dvd {N s : ℕ} (hs : 1 ≤ s) {g : Polynomial ℤ}
    (hg_deg : ∀ w > N, g.coeff w = 0) (hg_supp : ∀ w, g.coeff w ≠ 0 → s ∣ w) :
    ∃ h : Polynomial ℤ, g = h.comp (Polynomial.X ^ s) ∧ h.coeff 0 = g.coeff 0 := by
  let h : Polynomial ℤ :=
    ∑ r ∈ range (N / s + 1), Polynomial.C (g.coeff (s * r)) * Polynomial.X ^ r
  refine ⟨h, ?_, ?_⟩
  · ext w
    rw [coeff_comp_X_pow h hs w]
    split_ifs with hsw
    · dsimp [h]
      rw [Polynomial.finsetSum_coeff]
      by_cases hle : w ≤ N
      · rw [sum_eq_single (w / s)]
        · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one, Nat.mul_div_cancel' hsw]
        · intro j _ hj
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hj.symm, mul_zero]
        · exact fun hnot =>
            absurd (mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle))) hnot
      · rw [hg_deg w (by omega), eq_comm]
        refine sum_eq_zero fun j _ => ?_
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        split_ifs with heq
        · rw [← heq, Nat.mul_div_cancel' hsw, hg_deg w (by omega), mul_one]
        · exact mul_zero _
    · exact by_contra fun hne => hsw (hg_supp w hne)
  · dsimp [h]
    rw [Polynomial.finsetSum_coeff, sum_eq_single 0]
    · simp
    · intro j _ hj0
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hj0.symm, mul_zero]
    · exact fun hnot => absurd (mem_range.mpr (Nat.zero_lt_succ _)) hnot

private theorem coeff_pow_supp_dvd {s : ℕ} {ψ : Polynomial ℤ}
    (hψ_supp : ∀ w, ψ.coeff w ≠ 0 → s ∣ w) : ∀ k w, (ψ ^ k).coeff w ≠ 0 → s ∣ w
  | 0, w, hw => by
    rw [pow_zero, Polynomial.coeff_one] at hw
    split_ifs at hw with hw0
    · exact hw0 ▸ dvd_zero s
    · exact absurd rfl hw
  | k + 1, w, hw => by
    rw [pow_succ, Polynomial.coeff_mul] at hw
    rcases exists_ne_zero_of_sum_ne_zero hw with ⟨x, hx_mem, hx_ne⟩
    exact (mem_antidiagonal.mp hx_mem) ▸
      dvd_add (coeff_pow_supp_dvd hψ_supp k x.fst (left_ne_zero_of_mul hx_ne))
        (hψ_supp x.snd (right_ne_zero_of_mul hx_ne))

/-! ### MacWilliams eigenpolynomial factoring and degree descent -/

private theorem macwPoly_pow_eq (q : ℤ) (d₀ eig : ℕ) {ψ : Polynomial ℤ}
    (hψ_deg : ∀ w > d₀, ψ.coeff w = 0)
    (hψ_macw : Polynomial.C (eig : ℤ) * ψ = macwPoly q d₀ ψ) :
    ∀ m, Polynomial.C ((eig ^ m : ℕ) : ℤ) * ψ ^ m = macwPoly q (d₀ * m) (ψ ^ m)
  | 0 => by
    unfold macwPoly
    simp
  | k + 1 => by
    have hmul : d₀ * (k + 1) = d₀ * k + d₀ := by ring
    rw [hmul, pow_succ ψ k, macwPoly_mul q (coeff_pow_gt hψ_deg k) hψ_deg,
      ← macwPoly_pow_eq q d₀ eig hψ_deg hψ_macw k, ← hψ_macw, pow_succ, Nat.cast_mul, map_mul]
    ring

/-- Cancels a nonzero MacWilliams eigenpolynomial factor `φ` from `macwPoly (N₁ + N₂) (φ * f)`. -/
private theorem macwPoly_quot_of_mul {q c₁ c₂ : ℤ} {N₁ N₂ : ℕ} {φ f : Polynomial ℤ}
    (hc₁ : c₁ ≠ 0) (hφ0 : φ ≠ 0)
    (hφ_deg : ∀ w > N₁, φ.coeff w = 0) (hf_deg : ∀ w > N₂, f.coeff w = 0)
    (hφ_macw : Polynomial.C c₁ * φ = macwPoly q N₁ φ)
    (hprod_macw : Polynomial.C (c₁ * c₂) * (φ * f) = macwPoly q (N₁ + N₂) (φ * f)) :
    Polynomial.C c₂ * f = macwPoly q N₂ f := by
  rw [macwPoly_mul q hφ_deg hf_deg, ← hφ_macw, map_mul] at hprod_macw
  refine mul_left_cancel₀ (mul_ne_zero (Polynomial.C_ne_zero.mpr hc₁) hφ0) ?_
  calc Polynomial.C c₁ * φ * (Polynomial.C c₂ * f)
      = Polynomial.C c₁ * Polynomial.C c₂ * (φ * f) := by ring
    _ = Polynomial.C c₁ * φ * macwPoly q N₂ f := hprod_macw

/-- Factoring `X^s * (1 - X^s)^s` out of a MacWilliams eigenpolynomial `g` with `g(0) = 0` and
support in `s ℕ`. -/
private theorem gleason_factor_phi {q : ℤ} {N s c : ℕ} (hs : 1 ≤ s) (hc : 1 ≤ c)
    {g : Polynomial ℤ} (hg_deg : ∀ w > N, g.coeff w = 0)
    (hg_supp : ∀ w, g.coeff w ≠ 0 → s ∣ w) (hg_zero : g.coeff 0 = 0)
    (hg_macw : Polynomial.C (c : ℤ) * g = macwPoly q N g) :
    ∃ f₀ : Polynomial ℤ, g = (Polynomial.X ^ s * (1 - Polynomial.X ^ s) ^ s) *
      f₀.comp (Polynomial.X ^ s) := by
  -- Write `g = h(X^s)` with `h(0) = 0`.
  obtain ⟨h, hg_eq_comp, hh0⟩ := exists_comp_X_pow_of_coeff_supp_dvd hs hg_deg hg_supp
  -- Every nonzero term of `macwPoly q N g` has `w ≥ s`, so `(1 - X)^s ∣ c · g`.
  have hdvd_1mX : (1 - Polynomial.X : Polynomial ℤ) ^ s ∣ Polynomial.C (c : ℤ) * g := by
    rw [hg_macw]
    unfold macwPoly
    refine dvd_sum fun w _ => ?_
    by_cases hw0 : g.coeff w = 0
    · simp only [hw0, map_zero, zero_mul, dvd_zero]
    · have hws : s ≤ w := by
        rcases hg_supp w hw0 with ⟨r, rfl⟩
        rcases eq_or_ne r 0 with rfl | hr0
        · simp only [Nat.mul_zero, hg_zero, not_true_eq_false] at hw0
        · exact le_mul_of_one_le_right (Nat.zero_le s) (Nat.pos_of_ne_zero hr0)
      have hpow_w : (1 - Polynomial.X : Polynomial ℤ) ^ w =
          (1 - Polynomial.X) ^ s * (1 - Polynomial.X) ^ (w - s) := by
        rw [← pow_add, Nat.add_sub_of_le hws]
      rw [hpow_w]
      exact ⟨Polynomial.C (g.coeff w) * (1 + Polynomial.C (q - 1) * Polynomial.X) ^ (N - w) *
        (1 - Polynomial.X) ^ (w - s), by ring⟩
  -- Cancel the nonzero constant `c` over `ℚ[X]` and descend `(X - 1)^s ∣ h` back to `ℤ[X]`.
  have hdvd_rat : (Polynomial.X - 1 : Polynomial ℚ) ^ s ∣
      (h.map (Int.castRingHom ℚ)).comp (Polynomial.X ^ s) := by
    rcases hdvd_1mX with ⟨u, hu⟩
    rw [hg_eq_comp] at hu
    have hmap : Polynomial.C (c : ℚ) * (h.map (Int.castRingHom ℚ)).comp (Polynomial.X ^ s) =
        (1 - Polynomial.X : Polynomial ℚ) ^ s * u.map (Int.castRingHom ℚ) := by
      simpa [Polynomial.map_comp] using congrArg (Polynomial.map (Int.castRingHom ℚ)) hu
    have h1mX : (1 - Polynomial.X : Polynomial ℚ) ^ s = (-1) ^ s * (Polynomial.X - 1) ^ s := by
      have h1 : (1 - Polynomial.X : Polynomial ℚ) = (-1) * (Polynomial.X - 1) := by ring
      rw [h1, mul_pow]
    rw [h1mX] at hmap
    have hc_inv : (c : ℚ) ≠ 0 := by positivity
    refine ⟨Polynomial.C (c : ℚ)⁻¹ * ((-1) ^ s * u.map (Int.castRingHom ℚ)), ?_⟩
    calc (h.map (Int.castRingHom ℚ)).comp (Polynomial.X ^ s)
        = Polynomial.C (c : ℚ)⁻¹ * (Polynomial.C (c : ℚ) *
            (h.map (Int.castRingHom ℚ)).comp (Polynomial.X ^ s)) := by
          rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc_inv, Polynomial.C_1, one_mul]
      _ = Polynomial.C (c : ℚ)⁻¹ *
            ((-1) ^ s * (Polynomial.X - 1) ^ s * u.map (Int.castRingHom ℚ)) :=
          congrArg (Polynomial.C (c : ℚ)⁻¹ * ·) hmap
      _ = (Polynomial.X - 1) ^ s * (Polynomial.C (c : ℚ)⁻¹ *
            ((-1) ^ s * u.map (Int.castRingHom ℚ))) := by ring
  rcases dvd_of_pow_dvd_comp_pow hs h s hdvd_rat with ⟨u₀, hu₀⟩
  let u : Polynomial ℤ := (-1) ^ s * u₀
  have hu : h = (1 - Polynomial.X : Polynomial ℤ) ^ s * u := by
    have hX1 : (Polynomial.X - 1 : Polynomial ℤ) ^ s = (-1) ^ s * (1 - Polynomial.X) ^ s := by
      have h1 : (Polynomial.X - 1 : Polynomial ℤ) = (-1) * (1 - Polynomial.X) := by ring
      rw [h1, mul_pow]
    rw [hu₀, hX1]
    dsimp [u]
    ring
  -- Since `h(0) = 0` and `(1 - 0)^s = 1`, `X` divides `u`; substitute `X^s` to conclude.
  have hu0 : u.IsRoot 0 := by
    have heval0 : h.eval 0 = 0 := by rw [← Polynomial.coeff_zero_eq_eval_zero, hh0, hg_zero]
    rw [Polynomial.IsRoot]
    simpa [hu] using heval0
  rcases Polynomial.dvd_iff_isRoot.mpr hu0 with ⟨f₀, hf₀⟩
  rw [map_zero, sub_zero] at hf₀
  refine ⟨f₀, ?_⟩
  rw [hg_eq_comp, hu, hf₀]
  simp [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp]
  ring

private theorem gleason_phi_natDegree {s : ℕ} (hs : 1 ≤ s) :
    (Polynomial.X ^ s * (1 - Polynomial.X ^ s) ^ s : Polynomial ℤ) ≠ 0 ∧
      (Polynomial.X ^ s * (1 - Polynomial.X ^ s) ^ s : Polynomial ℤ).natDegree = s + s * s := by
  have h1mXs : (1 - Polynomial.X ^ s : Polynomial ℤ) =
      Polynomial.C (-1) * (Polynomial.X ^ s - Polynomial.C 1) := by simp
  have hmon :
      (Polynomial.X ^ s * (Polynomial.X ^ s - Polynomial.C 1) ^ s : Polynomial ℤ).Monic :=
    (Polynomial.monic_X_pow s).mul ((Polynomial.monic_X_pow_sub_C 1 (by omega)).pow s)
  have hnd_mon :
      (Polynomial.X ^ s * (Polynomial.X ^ s - Polynomial.C 1) ^ s : Polynomial ℤ).natDegree =
        s + s * s := by
    rw [(Polynomial.monic_X_pow s).natDegree_mul
      ((Polynomial.monic_X_pow_sub_C 1 (by omega)).pow s), Polynomial.natDegree_X_pow,
      (Polynomial.monic_X_pow_sub_C 1 (by omega)).natDegree_pow,
      Polynomial.natDegree_X_pow_sub_C 1, mul_comm]
  have hφ_eq : (Polynomial.X ^ s * (1 - Polynomial.X ^ s) ^ s : Polynomial ℤ) =
      Polynomial.C ((-1 : ℤ) ^ s) *
        (Polynomial.X ^ s * (Polynomial.X ^ s - Polynomial.C 1) ^ s) := by
    rw [h1mXs, mul_pow, ← map_pow]
    ring
  have hc_ne : ((-1 : ℤ) ^ s) ≠ 0 := pow_ne_zero s (by decide)
  refine ⟨fun hz => ?_, by rw [hφ_eq, Polynomial.natDegree_C_mul hc_ne, hnd_mon]⟩
  have hc_top := congrArg (fun u => u.coeff (s + s * s)) hz
  rw [hφ_eq, Polynomial.coeff_C_mul, ← hnd_mon, ← Polynomial.leadingCoeff,
    hmon.leadingCoeff, mul_one, Polynomial.coeff_zero] at hc_top
  exact hc_ne hc_top

private theorem macwPoly_two_top_coeff_eq_eval_one {N s : ℕ} (heven_s : Even s)
    {g : Polynomial ℤ} (hg_deg : ∀ w > N, g.coeff w = 0)
    (hg_supp : ∀ w, g.coeff w ≠ 0 → s ∣ w) :
    (macwPoly 2 N g).coeff N = g.eval 1 := by
  unfold macwPoly
  rw [Polynomial.finsetSum_coeff]
  have h21 : (1 + Polynomial.C ((2 : ℤ) - 1) * Polynomial.X : Polynomial ℤ) =
      Polynomial.X + Polynomial.C 1 := by
    have hsub : (2 : ℤ) - 1 = 1 := by decide
    rw [hsub, map_one, one_mul, add_comm]
  have h1m : (1 - Polynomial.X : Polynomial ℤ) =
      Polynomial.C (-1) * (Polynomial.X - Polynomial.C 1) := by simp
  have hev : g.eval 1 = ∑ w ∈ range (N + 1), g.coeff w := by
    conv_lhs =>
      rw [Polynomial.as_sum_range_C_mul_X_pow' g
        (Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hg_deg))]
    rw [Polynomial.eval_finsetSum]
    exact sum_congr rfl fun _ _ => by simp
  rw [hev]
  refine sum_congr rfl fun w hw => ?_
  have hw' : w ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hw)
  rw [mul_assoc, Polynomial.coeff_C_mul]
  by_cases hgw : g.coeff w = 0
  · simp only [hgw, zero_mul]
  · have hmon1 : ((Polynomial.X + Polynomial.C 1 : Polynomial ℤ) ^ (N - w)).Monic :=
      (Polynomial.monic_X_add_C 1).pow _
    have hmon2 : ((Polynomial.X - Polynomial.C 1 : Polynomial ℤ) ^ w).Monic :=
      (Polynomial.monic_X_sub_C 1).pow _
    have heven_w : Even w := even_iff_two_dvd.mpr
      (dvd_trans (even_iff_two_dvd.mp heven_s) (hg_supp w hgw))
    have hpow_even :
        (1 - Polynomial.X : Polynomial ℤ) ^ w = (Polynomial.X - Polynomial.C 1) ^ w := by
      rw [h1m, mul_pow, ← map_pow, heven_w.neg_one_pow, map_one, one_mul]
    rw [h21, hpow_even]
    have hprod_nd : (((Polynomial.X + Polynomial.C 1 : Polynomial ℤ) ^ (N - w) *
        (Polynomial.X - Polynomial.C 1) ^ w)).natDegree = N := by
      rw [hmon1.natDegree_mul hmon2, (Polynomial.monic_X_add_C 1).natDegree_pow,
        Polynomial.natDegree_X_add_C, (Polynomial.monic_X_sub_C 1).natDegree_pow,
        Polynomial.natDegree_X_sub_C, mul_one, mul_one, Nat.sub_add_cancel hw']
    have hlc : (((Polynomial.X + Polynomial.C 1 : Polynomial ℤ) ^ (N - w) *
        (Polynomial.X - Polynomial.C 1) ^ w)).coeff N = 1 := by
      have h := (hmon1.mul hmon2).leadingCoeff
      rwa [Polynomial.leadingCoeff, hprod_nd] at h
    rw [hlc, mul_one]

/-- Degree bound on the quotient `f` after factoring out `X^s (1 - X^s)^s` in Gleason's theorem. -/
private theorem gleason_quotient_deg_bound {q : ℤ} {d₀ r_step s eig m : ℕ} (hs : 1 ≤ s)
    (heig : 1 ≤ eig) (hm_pos : 1 ≤ m) {g f : Polynomial ℤ} (hf0 : f ≠ 0)
    (hg_fact : g = Polynomial.X ^ s * (1 - Polynomial.X ^ s) ^ s * f)
    (hg_deg : ∀ w > d₀ * m, g.coeff w = 0) (hg_supp : ∀ w, g.coeff w ≠ 0 → s ∣ w)
    (hg_macw : Polynomial.C ((eig ^ m : ℕ) : ℤ) * g = macwPoly q (d₀ * m) g)
    (h_gap : d₀ * r_step = s + s * s ∨
      (q = 2 ∧ Even s ∧ s ∣ d₀ ∧ s ≤ d₀ ∧ d₀ * r_step ≤ s + s * s + s)) :
    d₀ * r_step + f.natDegree ≤ d₀ * m := by
  have hφ_props := gleason_phi_natDegree hs
  have hg_nd : g.natDegree = (s + s * s) + f.natDegree := by
    rw [hg_fact, Polynomial.natDegree_mul hφ_props.left hf0, hφ_props.right]
  rcases h_gap with hgap_eq | ⟨hq2, heven_s, hsdvd, hs_le_d0, hgap_le⟩
  · have hg_le := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hg_deg
    omega
  · have hg_eval1 : g.eval 1 = 0 := by
      rw [hg_fact]
      simp [zero_pow (by omega : s ≠ 0)]
    have hg_top : g.coeff (d₀ * m) = 0 := by
      have htop := congrArg (fun u => u.coeff (d₀ * m)) hg_macw
      rw [hq2, Polynomial.coeff_C_mul,
        macwPoly_two_top_coeff_eq_eval_one heven_s hg_deg hg_supp, hg_eval1] at htop
      exact (mul_eq_zero.mp htop).resolve_left (Nat.cast_ne_zero.mpr (pow_ne_zero m (by omega)))
    have hg_le : g.natDegree ≤ d₀ * m - s :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun w hw => by
        by_cases hw_lt : w < d₀ * m
        · by_contra hne
          rcases hg_supp w hne with ⟨r₁, rfl⟩
          rcases dvd_mul_of_dvd_left hsdvd m with ⟨r₂, hr₂⟩
          rw [hr₂] at hw_lt hw
          have hr_lt : r₁ < r₂ := Nat.lt_of_mul_lt_mul_left hw_lt
          have hmul : s * (r₁ + 1) ≤ s * r₂ := Nat.mul_le_mul_left s hr_lt
          have hadd : s * (r₁ + 1) = s * r₁ + s := by ring
          omega
        · rcases eq_or_lt_of_le (Nat.not_lt.mp hw_lt) with rfl | hgt
          · exact hg_top
          · exact hg_deg w hgt
    have hsd0m : s ≤ d₀ * m := le_trans hs_le_d0 (Nat.le_mul_of_pos_right d₀ hm_pos)
    omega

private theorem macwPoly_sub_C_mul (q : ℤ) (N : ℕ) (a : ℤ) (p r : Polynomial ℤ) :
    macwPoly q N (p - Polynomial.C a * r) =
      macwPoly q N p - Polynomial.C a * macwPoly q N r := by
  sum_ring [macwPoly, Polynomial.coeff_sub, Polynomial.coeff_C_mul, map_sub, map_mul]

/-- Unified strong-induction existence theorem for Gleason's invariant rings (Type I, II, III). -/
theorem gleason_exists_unified (q : ℤ) (d₀ r_step s eig : ℕ)
    (hd₀ : 1 ≤ d₀) (hs : 1 ≤ s) (heig : 1 ≤ eig)
    (ψ_poly : Polynomial ℤ)
    (hψ_deg : ∀ w > d₀, ψ_poly.coeff w = 0)
    (hψ_supp : ∀ w, ψ_poly.coeff w ≠ 0 → s ∣ w)
    (hψ_zero : ψ_poly.coeff 0 = 1)
    (hψ_macw : Polynomial.C (eig : ℤ) * ψ_poly = macwPoly q d₀ ψ_poly)
    (hφ_deg : s + s * s ≤ d₀ * r_step)
    (hφ_macw : Polynomial.C ((eig ^ r_step : ℕ) : ℤ) *
        (Polynomial.X ^ s * (1 - Polynomial.X ^ s) ^ s) =
      macwPoly q (d₀ * r_step) (Polynomial.X ^ s * (1 - Polynomial.X ^ s) ^ s))
    (h_gap : d₀ * r_step = s + s * s ∨
      (q = 2 ∧ Even s ∧ s ∣ d₀ ∧ s ≤ d₀ ∧ d₀ * r_step ≤ s + s * s + s)) :
    ∀ (m : ℕ) (p : Polynomial ℤ),
      (∀ w > d₀ * m, p.coeff w = 0) →
      (∀ w, p.coeff w ≠ 0 → s ∣ w) →
      Polynomial.C ((eig ^ m : ℕ) : ℤ) * p = macwPoly q (d₀ * m) p →
      (∃ P : MvPolynomial (Fin 2) ℤ,
        homog (d₀ * m) p =
          MvPolynomial.aeval
            ![homog d₀ ψ_poly,
              homog (d₀ * r_step) (Polynomial.X ^ s * (1 - Polynomial.X ^ s) ^ s)] P) ∧
      (m < r_step → p = Polynomial.C (p.coeff 0) * ψ_poly ^ m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro p hp_deg hp_supp hp_macw
    rcases eq_or_ne m 0 with rfl | hm_ne
    · -- Base case `m = 0`: `p` is constant.
      refine ⟨⟨MvPolynomial.C (p.coeff 0), by simp [homog]⟩, fun _ => ?_⟩
      rw [pow_zero, mul_one]
      simpa using Polynomial.as_sum_range_C_mul_X_pow' p
        (Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hp_deg))
    · -- Inductive step `m ≥ 1`: cancel `p(0)` via `p(0) · ψ^m` and factor out `φ`.
      have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm_ne
      let φ_poly : Polynomial ℤ := Polynomial.X ^ s * (1 - Polynomial.X ^ s) ^ s
      have hψm_deg : ∀ w > d₀ * m, (ψ_poly ^ m).coeff w = 0 := coeff_pow_gt hψ_deg m
      have hψm_macw := macwPoly_pow_eq q d₀ eig hψ_deg hψ_macw m
      let g : Polynomial ℤ := p - Polynomial.C (p.coeff 0) * ψ_poly ^ m
      have hg_deg (w : ℕ) (hw : w > d₀ * m) : g.coeff w = 0 := by
        simp [g, hp_deg w hw, hψm_deg w hw]
      have hg_supp (w : ℕ) (hw : g.coeff w ≠ 0) : s ∣ w := by
        simp only [g, Polynomial.coeff_sub, Polynomial.coeff_C_mul] at hw
        by_cases hw1 : p.coeff w ≠ 0
        · exact hp_supp w hw1
        · rw [not_not.mp hw1, zero_sub, neg_ne_zero] at hw
          exact coeff_pow_supp_dvd hψ_supp m w (right_ne_zero_of_mul hw)
      have hg_zero : g.coeff 0 = 0 := by
        have hψm0 : (ψ_poly ^ m).coeff 0 = 1 := by
          rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
            ← Polynomial.coeff_zero_eq_eval_zero, hψ_zero, one_pow]
        simp [g, hψm0]
      have hg_macw : Polynomial.C ((eig ^ m : ℕ) : ℤ) * g = macwPoly q (d₀ * m) g := by
        dsimp only [g]
        rw [macwPoly_sub_C_mul, ← hp_macw, ← hψm_macw]
        ring
      obtain ⟨f₀, hg_fact⟩ := gleason_factor_phi hs (Nat.one_le_pow m eig heig) hg_deg hg_supp
        hg_zero hg_macw
      let f : Polynomial ℤ := f₀.comp (Polynomial.X ^ s)
      by_cases hf0 : f = 0
      · -- Quotient vanishes: `p = p(0) · ψ^m`.
        have hg0 : g = 0 := by
          calc g = φ_poly * f := hg_fact
            _ = 0 := by rw [hf0, mul_zero]
        have hp_eq : p = Polynomial.C (p.coeff 0) * ψ_poly ^ m := sub_eq_zero.mp hg0
        refine ⟨⟨MvPolynomial.C (p.coeff 0) * MvPolynomial.X 0 ^ m, ?_⟩, fun _ => hp_eq⟩
        conv_lhs => rw [hp_eq]
        rw [homog_C_mul, homog_pow hψ_deg m]
        simp
      · -- Nonzero quotient `f`: verify degree, support, and MacWilliams invariance, then recurse.
        have hφ_props := gleason_phi_natDegree hs
        have hdf_bound : d₀ * r_step + f.natDegree ≤ d₀ * m :=
          gleason_quotient_deg_bound hs heig hm_pos hf0 hg_fact hg_deg hg_supp hg_macw h_gap
        have hr_le_m : r_step ≤ m := Nat.le_of_mul_le_mul_left (by omega) hd₀
        have hr_pos : 1 ≤ r_step := by nlinarith
        have hf_deg : ∀ w > d₀ * (m - r_step), f.coeff w = 0 := by
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.mp ?_
          rw [Nat.mul_sub_left_distrib]
          omega
        have hf_supp (w : ℕ) (hw : f.coeff w ≠ 0) : s ∣ w := by
          rw [coeff_comp_X_pow f₀ hs w] at hw
          split_ifs at hw with hsw
          · exact hsw
          · exact absurd rfl hw
        have hφ_deg' : ∀ w > d₀ * r_step, φ_poly.coeff w = 0 :=
          Polynomial.natDegree_le_iff_coeff_eq_zero.mp (hφ_props.right ▸ hφ_deg)
        have hdm : d₀ * m = d₀ * r_step + d₀ * (m - r_step) := by
          rw [← Nat.mul_add, Nat.add_sub_of_le hr_le_m]
        have heig_prod :
            ((eig ^ m : ℕ) : ℤ) =
              ((eig ^ r_step : ℕ) : ℤ) * ((eig ^ (m - r_step) : ℕ) : ℤ) := by
          rw [← Nat.cast_mul, ← pow_add, Nat.add_sub_of_le hr_le_m]
        have hf_macw : Polynomial.C ((eig ^ (m - r_step) : ℕ) : ℤ) * f =
            macwPoly q (d₀ * (m - r_step)) f :=
          macwPoly_quot_of_mul (Nat.cast_ne_zero.mpr (pow_ne_zero r_step (by omega)))
            hφ_props.left hφ_deg' hf_deg hφ_macw (by rwa [← heig_prod, ← hdm, ← hg_fact])
        rcases (ih (m - r_step) (Nat.sub_lt hm_pos hr_pos) f hf_deg hf_supp hf_macw).left with
          ⟨P₀, hP₀⟩
        refine ⟨⟨MvPolynomial.C (p.coeff 0) * MvPolynomial.X 0 ^ m +
          MvPolynomial.X 1 * P₀, ?_⟩, fun hlt => absurd hlt (not_lt_of_ge hr_le_m)⟩
        have hp_decomp : p = Polynomial.C (p.coeff 0) * ψ_poly ^ m + φ_poly * f :=
          eq_add_of_sub_eq' hg_fact
        calc homog (d₀ * m) p
            = homog (d₀ * m) (Polynomial.C (p.coeff 0) * ψ_poly ^ m) +
                homog (d₀ * r_step + d₀ * (m - r_step)) (φ_poly * f) := by
              conv_lhs => rw [hp_decomp]
              rw [homog_add, ← hdm]
          _ = MvPolynomial.C (p.coeff 0) * homog d₀ ψ_poly ^ m +
                homog (d₀ * r_step) φ_poly *
                  MvPolynomial.aeval ![homog d₀ ψ_poly, homog (d₀ * r_step) φ_poly] P₀ := by
              rw [homog_C_mul, homog_pow hψ_deg m, homog_mul hφ_deg' hf_deg, hP₀]
          _ = MvPolynomial.aeval ![homog d₀ ψ_poly, homog (d₀ * r_step) φ_poly]
                (MvPolynomial.C (p.coeff 0) * MvPolynomial.X 0 ^ m + MvPolynomial.X 1 * P₀) := by
              simp

/-! ### Rational algebraic independence and uniqueness -/

private theorem evST_aeval_expand {d_ψ d_φ s : ℕ} (ψ φ : MvPolynomial (Fin 2) ℤ)
    (ψ_T g_T : Polynomial ℚ) (Δ : MvPolynomial (Fin 2) ℚ)
    (hψ_ev : MvPolynomial.aeval (R := ℚ)
        (![Polynomial.X, Polynomial.C Polynomial.X * Polynomial.X] :
          Fin 2 → Polynomial (Polynomial ℚ))
        (MvPolynomial.map (Int.castRingHom ℚ) ψ) =
      Polynomial.C ψ_T * Polynomial.X ^ d_ψ)
    (hφ_ev : MvPolynomial.aeval (R := ℚ)
        (![Polynomial.X, Polynomial.C Polynomial.X * Polynomial.X] :
          Fin 2 → Polynomial (Polynomial ℚ))
        (MvPolynomial.map (Int.castRingHom ℚ) φ) =
      Polynomial.C (Polynomial.X ^ s * g_T) * Polynomial.X ^ d_φ) :
    MvPolynomial.aeval (R := ℚ)
        (![Polynomial.X, Polynomial.C Polynomial.X * Polynomial.X] :
          Fin 2 → Polynomial (Polynomial ℚ))
        (MvPolynomial.aeval
          ![MvPolynomial.map (Int.castRingHom ℚ) ψ, MvPolynomial.map (Int.castRingHom ℚ) φ] Δ) =
      ∑ m ∈ Δ.support,
        Polynomial.C (Polynomial.C (Δ.coeff m) * ψ_T ^ m 0 *
          (Polynomial.X ^ s * g_T) ^ m 1) * Polynomial.X ^ (d_ψ * m 0 + d_φ * m 1) := by
  classical
  conv_lhs =>
    rw [MvPolynomial.as_sum Δ]
    simp only [map_sum]
  refine sum_congr rfl fun m _ => ?_
  have hmon :
      MvPolynomial.aeval (R := ℚ)
          (![Polynomial.X, Polynomial.C Polynomial.X * Polynomial.X] :
            Fin 2 → Polynomial (Polynomial ℚ))
          (MvPolynomial.aeval
            ![MvPolynomial.map (Int.castRingHom ℚ) ψ, MvPolynomial.map (Int.castRingHom ℚ) φ]
            (MvPolynomial.monomial m (Δ.coeff m))) =
        Polynomial.C (Polynomial.C (Δ.coeff m)) *
          (Polynomial.C ψ_T * Polynomial.X ^ d_ψ) ^ m 0 *
            (Polynomial.C (Polynomial.X ^ s * g_T) * Polynomial.X ^ d_φ) ^ m 1 := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two]
    simp [hψ_ev, hφ_ev, mul_assoc]
  rw [hmon, pow_add]
  simp only [map_mul, map_pow, pow_mul]
  ring

/-- Algebraic independence over `ℚ` of two homogeneous bivariate generators `(ψ, φ)` of degrees
`(d_ψ, d_φ)` whose dehomogenizations have constant term `1` and vanishing order `s ≥ 1`. -/
theorem gleason_aeval_rat_injective (d_ψ d_φ s : ℕ) (hd_ψ : 1 ≤ d_ψ) (hs : 1 ≤ s)
    (ψ φ : MvPolynomial (Fin 2) ℤ)
    (ψ_T g_T : Polynomial ℚ)
    (hψ_zero : ψ_T.coeff 0 = 1) (hg_zero : g_T.coeff 0 = 1)
    (hψ_ev : MvPolynomial.aeval (R := ℚ)
        (![Polynomial.X, Polynomial.C Polynomial.X * Polynomial.X] :
          Fin 2 → Polynomial (Polynomial ℚ))
        (MvPolynomial.map (Int.castRingHom ℚ) ψ) =
      Polynomial.C ψ_T * Polynomial.X ^ d_ψ)
    (hφ_ev : MvPolynomial.aeval (R := ℚ)
        (![Polynomial.X, Polynomial.C Polynomial.X * Polynomial.X] :
          Fin 2 → Polynomial (Polynomial ℚ))
        (MvPolynomial.map (Int.castRingHom ℚ) φ) =
      Polynomial.C (Polynomial.X ^ s * g_T) * Polynomial.X ^ d_φ) :
    Function.Injective
      (MvPolynomial.aeval (R := ℚ)
        ![MvPolynomial.map (Int.castRingHom ℚ) ψ,
          MvPolynomial.map (Int.castRingHom ℚ) φ]) := by
  classical
  intro Q₁ Q₂ hQ
  by_contra hne
  let Δ : MvPolynomial (Fin 2) ℚ := Q₁ - Q₂
  have hΔ_aeval : MvPolynomial.aeval
      ![MvPolynomial.map (Int.castRingHom ℚ) ψ, MvPolynomial.map (Int.castRingHom ℚ) φ] Δ = 0 := by
    simp only [Δ, map_sub, hQ, sub_self]
  -- Evaluate at `(X, Y) = (T, S * T)` and isolate a weighted homogeneous slice `S_D`.
  let evST : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial (Polynomial ℚ) :=
    MvPolynomial.aeval ![Polynomial.X, Polynomial.C Polynomial.X * Polynomial.X]
  have hev0 : evST (MvPolynomial.aeval
      ![MvPolynomial.map (Int.castRingHom ℚ) ψ, MvPolynomial.map (Int.castRingHom ℚ) φ] Δ) = 0 := by
    rw [hΔ_aeval, map_zero]
  rcases MvPolynomial.support_nonempty.mpr (sub_ne_zero.mpr hne) with ⟨m₀, hm₀⟩
  let D : ℕ := d_ψ * m₀ 0 + d_φ * m₀ 1
  let S_D := Δ.support.filter fun m => d_ψ * m 0 + d_φ * m 1 = D
  rcases S_D.exists_min_image (fun m => m 1) ⟨m₀, mem_filter.mpr ⟨hm₀, rfl⟩⟩ with
    ⟨m_min, hm_min_SD, hm_min_le⟩
  rw [evST_aeval_expand ψ φ ψ_T g_T Δ hψ_ev hφ_ev] at hev0
  have hcoeffD := congrArg (fun P => P.coeff D) hev0
  rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hcoeffD
  have hcoeffD' :
      (∑ m ∈ S_D,
        Polynomial.C (Δ.coeff m) * ψ_T ^ m 0 * (Polynomial.X ^ s * g_T) ^ m 1) = 0 := by
    rw [← hcoeffD, sum_filter]
    refine sum_congr rfl fun m _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with h1 h2 h3
    · rw [mul_one]
    · exact absurd h1.symm h2
    · exact absurd h3.symm h1
    · rw [mul_zero]
  -- Extract `[S^{s * m_min 1}]`: only `m_min` contributes, forcing `Δ.coeff m_min = 0`.
  have hcoeff_sb := congrArg (fun p => p.coeff (s * m_min 1)) hcoeffD'
  rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff, sum_eq_single m_min] at hcoeff_sb
  · have hrew : Polynomial.C (Δ.coeff m_min) * ψ_T ^ m_min 0 * (Polynomial.X ^ s * g_T) ^ m_min 1 =
        Polynomial.X ^ (s * m_min 1) *
          (Polynomial.C (Δ.coeff m_min) * (ψ_T ^ m_min 0 * g_T ^ m_min 1)) := by
      rw [mul_pow, ← pow_mul]
      ring
    rw [hrew, Polynomial.coeff_X_pow_mul'] at hcoeff_sb
    simp only [le_refl, ↓reduceIte, Nat.sub_self, Polynomial.coeff_C_mul] at hcoeff_sb
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero,
      ← Polynomial.coeff_zero_eq_eval_zero, hψ_zero, hg_zero, one_pow, one_pow,
      mul_one, mul_one] at hcoeff_sb
    exact (MvPolynomial.mem_support_iff.mp (mem_filter.mp hm_min_SD).left) hcoeff_sb
  · intro m hm_SD hm_ne
    have hle : m_min 1 ≤ m 1 := hm_min_le m hm_SD
    have hlt : m_min 1 < m 1 := by
      refine lt_of_le_of_ne hle fun heq1 => hm_ne ?_
      have hD1 := (mem_filter.mp hm_min_SD).right
      have hD2 := (mem_filter.mp hm_SD).right
      rw [heq1] at hD1
      have hm0_eq : m_min 0 = m 0 := by
        have : d_ψ * m_min 0 = d_ψ * m 0 := by omega
        exact Nat.eq_of_mul_eq_mul_left hd_ψ this
      refine Finsupp.ext (Fin.forall_fin_two.mpr ⟨hm0_eq.symm, heq1.symm⟩)
    have hslt : s * m_min 1 < s * m 1 := Nat.mul_lt_mul_of_pos_left hlt hs
    have hrew :
        Polynomial.C (Δ.coeff m) * ψ_T ^ m 0 * (Polynomial.X ^ s * g_T) ^ m 1 =
          Polynomial.X ^ (s * m 1) *
            (Polynomial.C (Δ.coeff m) * ψ_T ^ m 0 * g_T ^ m 1) := by
      rw [mul_pow, ← pow_mul]
      ring
    have hnle : ¬ s * m 1 ≤ s * m_min 1 := not_le_of_gt hslt
    rw [hrew, Polynomial.coeff_X_pow_mul']
    simp only [hnle, ↓reduceIte]
  · intro hnot
    exact absurd hm_min_SD hnot

/-- Lifts integer polynomial existence plus rational injectivity to unique representations over both
`ℤ` and `ℚ`. -/
theorem gleason_existsUnique_from_exists
    {W ψ φ : MvPolynomial (Fin 2) ℤ}
    (hex : ∃ P : MvPolynomial (Fin 2) ℤ, W = MvPolynomial.aeval ![ψ, φ] P)
    (hinj : Function.Injective
      (MvPolynomial.aeval (R := ℚ)
        ![MvPolynomial.map (Int.castRingHom ℚ) ψ,
          MvPolynomial.map (Int.castRingHom ℚ) φ])) :
    (∃! P : MvPolynomial (Fin 2) ℤ, W = MvPolynomial.aeval ![ψ, φ] P) ∧
    (∃! Q : MvPolynomial (Fin 2) ℚ,
      MvPolynomial.map (Int.castRingHom ℚ) W =
        MvPolynomial.aeval
          ![MvPolynomial.map (Int.castRingHom ℚ) ψ,
            MvPolynomial.map (Int.castRingHom ℚ) φ] Q) := by
  rcases hex with ⟨P, hP⟩
  have hmap_aeval : ∀ R : MvPolynomial (Fin 2) ℤ,
      MvPolynomial.map (Int.castRingHom ℚ) (MvPolynomial.aeval ![ψ, φ] R) =
        MvPolynomial.aeval
          ![MvPolynomial.map (Int.castRingHom ℚ) ψ,
            MvPolynomial.map (Int.castRingHom ℚ) φ]
          (MvPolynomial.map (Int.castRingHom ℚ) R) := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C a =>
        simp only [MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C, MvPolynomial.map_C]
    | add p q hp hq =>
        simp only [map_add, hp, hq]
    | mul_X p i hp =>
        revert i
        refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
        · simp [hp]
        · simp [hp]
  refine ⟨⟨P, hP, fun P' hP' => ?_⟩,
    ⟨MvPolynomial.map (Int.castRingHom ℚ) P, ?_, fun Q' hQ' => ?_⟩⟩
  · refine MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (hinj ?_)
    rw [← hmap_aeval, ← hmap_aeval, ← hP', ← hP]
  · rw [hP, hmap_aeval]
  · refine hinj ?_
    rw [← hQ', hP, hmap_aeval]

end Cslib.Code.MacWilliamsGleason
