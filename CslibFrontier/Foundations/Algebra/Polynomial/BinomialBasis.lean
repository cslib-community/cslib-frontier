/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, binomial polynomial basis)

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.Ring

/-!
# Falling-factorial binomial polynomial basis `C(X, t)`

Defines the univariate binomial basis polynomial
`Polynomial.binomPoly K t = C ((t.factorial : ℕ) : K)⁻¹ * descPochhammer K t` over a field `K`
together with its degree, leading coefficient, natural-number evaluation (`C(m, t)`), Pascal and
shift recurrences, and basis expansion theorem (`Polynomial.exists_coeffs_eq_sum_binomPoly`).

## Main definitions

* `Polynomial.binomPoly`: the `t`-th falling-factorial binomial basis polynomial
  `(X * (X - 1) * … * (X - t + 1)) / t!` in `K[X]`.

## Main results

* `Polynomial.natDegree_binomPoly_le`, `Polynomial.natDegree_binomPoly`: degree bounds and exact
  degree in characteristic zero.
* `Polynomial.coeff_binomPoly_self`, `Polynomial.leadingCoeff_binomPoly`: top coefficient `(t!)⁻¹`.
* `Polynomial.eval_binomPoly_natCast`, `Polynomial.eval_binomPoly_natCast_of_charZero`:
  evaluation at `m : ℕ` gives `m.choose t`.
* `Polynomial.X_mul_binomPoly`, `Polynomial.X_mul_binomPoly_comp_sub_one`,
  `Polynomial.binomPoly_comp_add_one`: shift and Pascal recurrences in characteristic zero.
* `Polynomial.exists_coeffs_eq_sum_binomPoly`: every polynomial of degree at most `s` expands in
  the binomial basis `{binomPoly K t | t ≤ s}` when `1, …, s` are nonzero in `K`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Polynomial

/-- The `t`-th falling-factorial binomial basis polynomial `(X * (X - 1) * … * (X - t + 1)) / t!`
in `K[X]`. When `1, …, t` are nonzero in `K`, evaluating at `m : ℕ` yields `C(m, t)`. -/
@[expose] noncomputable def binomPoly (K : Type*) [Field K] (t : ℕ) : K[X] :=
  C ((t.factorial : ℕ) : K)⁻¹ * descPochhammer K t

@[simp] theorem binomPoly_zero (K : Type*) [Field K] : binomPoly K 0 = 1 := by
  simp [binomPoly]

@[simp] theorem binomPoly_one (K : Type*) [Field K] : binomPoly K 1 = X := by
  simp [binomPoly]

theorem natDegree_binomPoly_le (K : Type*) [Field K] (t : ℕ) :
    (binomPoly K t).natDegree ≤ t := by
  unfold binomPoly
  exact (natDegree_C_mul_le _ _).trans (descPochhammer_natDegree K t).le

theorem coeff_binomPoly_self (K : Type*) [Field K] (t : ℕ) :
    (binomPoly K t).coeff t = ((t.factorial : ℕ) : K)⁻¹ := by
  have hmon : (descPochhammer K t).coeff t = 1 := by
    have h := (monic_descPochhammer K t).leadingCoeff
    rwa [leadingCoeff, descPochhammer_natDegree] at h
  rw [binomPoly, coeff_C_mul, hmon, mul_one]

theorem natDegree_binomPoly {K : Type*} [Field K] [CharZero K] (t : ℕ) :
    (binomPoly K t).natDegree = t := by
  have hne : (((t.factorial : ℕ) : K)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t))
  rw [binomPoly, natDegree_C_mul hne, descPochhammer_natDegree]

theorem leadingCoeff_binomPoly {K : Type*} [Field K] [CharZero K] (t : ℕ) :
    (binomPoly K t).leadingCoeff = ((t.factorial : ℕ) : K)⁻¹ := by
  rw [leadingCoeff, natDegree_binomPoly, coeff_binomPoly_self]

theorem eval_binomPoly_zero {K : Type*} [Field K] (t : ℕ) :
    (binomPoly K t).eval 0 = if t = 0 then 1 else 0 := by
  rw [binomPoly, eval_mul, eval_C, descPochhammer_eval_zero]
  cases t <;> simp

private theorem cast_factorial_ne_zero {K : Type*} [Field K] {t : ℕ}
    (ht : ∀ j : ℕ, 0 < j → j ≤ t → (j : K) ≠ 0) :
    ((t.factorial : ℕ) : K) ≠ 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact mul_ne_zero (ht (t + 1) (Nat.succ_pos t) le_rfl)
      (ih fun j hj0 hjt => ht j hj0 (Nat.le_succ_of_le hjt))

theorem eval_binomPoly_natCast {K : Type*} [Field K] {t : ℕ}
    (ht : ∀ j : ℕ, 0 < j → j ≤ t → (j : K) ≠ 0) (m : ℕ) :
    (binomPoly K t).eval (m : K) = ((m.choose t : ℕ) : K) := by
  have hfac_ne : ((t.factorial : ℕ) : K) ≠ 0 := cast_factorial_ne_zero ht
  rw [binomPoly, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc,
    inv_mul_cancel₀ hfac_ne, one_mul]

theorem eval_binomPoly_natCast_of_charZero {K : Type*} [Field K] [CharZero K] (t m : ℕ) :
    (binomPoly K t).eval (m : K) = ((m.choose t : ℕ) : K) :=
  eval_binomPoly_natCast (fun _ hj0 _ => Nat.cast_ne_zero.mpr hj0.ne') m

theorem eval_binomPoly_one {K : Type*} [Field K] [CharZero K] (t : ℕ) :
    (binomPoly K t).eval 1 = if t ≤ 1 then 1 else 0 := by
  rw [← Nat.cast_one, eval_binomPoly_natCast_of_charZero]
  rcases t with _ | _ | t <;> simp [Nat.choose_eq_zero_of_lt]

private theorem factorial_inv_mul_succ {K : Type*} [Field K] [CharZero K] (t : ℕ) :
    (((t + 1).factorial : ℕ) : K)⁻¹ * ((t : K) + 1) = ((t.factorial : ℕ) : K)⁻¹ := by
  have ht1 : (t : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero t
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ ht1, mul_one]

theorem X_mul_binomPoly {K : Type*} [Field K] [CharZero K] (t : ℕ) :
    X * binomPoly K t =
      C ((t : K) + 1) * binomPoly K (t + 1) + C (t : K) * binomPoly K t := by
  have hdesc : X * descPochhammer K t =
      descPochhammer K (t + 1) + C (t : K) * descPochhammer K t := by
    rw [descPochhammer_succ_right, C_eq_natCast]
    ring
  calc X * binomPoly K t
      = C ((t.factorial : ℕ) : K)⁻¹ * (X * descPochhammer K t) := by rw [binomPoly]; ring
    _ = C ((t.factorial : ℕ) : K)⁻¹ * descPochhammer K (t + 1) +
          C (t : K) * binomPoly K t := by
        rw [hdesc, binomPoly]; ring
    _ = C ((t : K) + 1) * binomPoly K (t + 1) + C (t : K) * binomPoly K t := by
        congr 1
        rw [binomPoly, ← mul_assoc, ← C_mul, mul_comm ((t : K) + 1) _, factorial_inv_mul_succ]

theorem X_mul_binomPoly_comp_sub_one {K : Type*} [Field K] [CharZero K] (t : ℕ) :
    X * (binomPoly K t).comp (X - 1) = C ((t : K) + 1) * binomPoly K (t + 1) := by
  calc X * (binomPoly K t).comp (X - 1)
      = C ((t.factorial : ℕ) : K)⁻¹ * (X * (descPochhammer K t).comp (X - 1)) := by
        rw [binomPoly, mul_comp, C_comp]; ring
    _ = C ((t.factorial : ℕ) : K)⁻¹ * descPochhammer K (t + 1) := by
        rw [← descPochhammer_succ_left]
    _ = C ((t : K) + 1) * binomPoly K (t + 1) := by
        rw [binomPoly, ← mul_assoc, ← C_mul, mul_comm ((t : K) + 1) _, factorial_inv_mul_succ]

theorem binomPoly_comp_add_one {K : Type*} [Field K] [CharZero K] (t : ℕ) :
    (binomPoly K (t + 1)).comp (X + 1) = binomPoly K (t + 1) + binomPoly K t := by
  have hsub := congrArg (fun p : K[X] => p.comp (X + 1)) (descPochhammer_succ_comp_X_sub_one K t)
  have hcancel : (X - 1 : K[X]).comp (X + 1) = X := by
    rw [sub_comp, X_comp, one_comp]; ring
  have hct : ((t : K[X]) + 1).comp (X + 1) = C ((t : K) + 1) := by
    rw [add_comp, natCast_comp, one_comp, C_add, C_eq_natCast, C_1]
  rw [comp_assoc, hcancel, comp_X, sub_comp, smul_eq_mul, mul_comp, hct, comp_assoc, hcancel,
    comp_X] at hsub
  have hcomp : (descPochhammer K (t + 1)).comp (X + 1) =
      descPochhammer K (t + 1) + C ((t : K) + 1) * descPochhammer K t :=
    eq_add_of_sub_eq hsub.symm
  rw [binomPoly, binomPoly, mul_comp, C_comp, hcomp, mul_add, ← mul_assoc, ← C_mul,
    factorial_inv_mul_succ]

/-- Every polynomial `f : K[X]` of degree at most `s`, where `1, …, s` are nonzero in `K`, expands
in the binomial basis `{binomPoly K t | t ≤ s}` [FranklWilson1981] [Frankl1990]. -/
theorem exists_coeffs_eq_sum_binomPoly {K : Type*} [Field K] :
    ∀ (s : ℕ) (f : K[X]), f.natDegree ≤ s → (∀ j : ℕ, 0 < j → j ≤ s → (j : K) ≠ 0) →
      ∃ c : ℕ → K, f = ∑ t ∈ Finset.range (s + 1), C (c t) * binomPoly K t := by
  intro s
  induction s with
  | zero =>
    intro f hdeg _
    refine ⟨fun _ => f.coeff 0, ?_⟩
    rw [Finset.sum_range_one, binomPoly_zero, mul_one, ← eq_C_of_natDegree_le_zero hdeg]
  | succ s ih =>
    intro f hdeg hs
    have hfac_ne : (((s + 1).factorial : ℕ) : K) ≠ 0 := cast_factorial_ne_zero hs
    let a : K := f.coeff (s + 1) * (((s + 1).factorial : ℕ) : K)
    let g : K[X] := f - C a * binomPoly K (s + 1)
    have hg_deg : g.natDegree ≤ s := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hn) with hns | hgt
      · subst hns
        simp only [g, coeff_sub, coeff_C_mul, coeff_binomPoly_self, a]
        rw [mul_assoc, mul_inv_cancel₀ hfac_ne, mul_one, sub_self]
      · have hfn : f.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hgt)
        have hbn : (binomPoly K (s + 1)).coeff n = 0 :=
          coeff_eq_zero_of_natDegree_lt ((natDegree_binomPoly_le K (s + 1)).trans_lt hgt)
        simp [g, hfn, hbn]
    obtain ⟨c', hc'⟩ := ih g hg_deg fun j hj0 hjs => hs j hj0 (Nat.le_succ_of_le hjs)
    refine ⟨fun t => if t = s + 1 then a else c' t, ?_⟩
    rw [Finset.sum_range_succ]
    have hsum :
        ∑ t ∈ Finset.range (s + 1), C (if t = s + 1 then a else c' t) * binomPoly K t = g := by
      rw [hc']
      refine Finset.sum_congr rfl fun t ht => ?_
      have hne : t ≠ s + 1 := (Finset.mem_range.mp ht).ne
      simp [hne]
    simp only [hsum, ↓reduceIte, g]
    ring

end Polynomial
