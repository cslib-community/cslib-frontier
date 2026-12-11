/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, large-characteristic predicate)

public import CslibFrontier.Init
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Logic.Embedding.Basic
import Mathlib.Algebra.Field.Rat

/-!
# Rings of characteristic zero or large positive characteristic

This module defines `CharZeroOrGt R N` (`ringChar R = 0 ∨ N < ringChar R`), unifying
characteristic-zero arguments with positive-characteristic arguments whose degree or node bound
`N` lies strictly below the characteristic.

## Main definitions

* `CharZeroOrGt`: `ringChar R = 0 ∨ N < ringChar R`.
* `CharZeroOrGt.natNodes`: canonical embedding `Fin (r + 1) ↪ R` sending `j ↦ (j : R)` for `r ≤ N`.

## Main results

* `CharZeroOrGt.of_charZero`, `CharZeroOrGt.mono`: constructors and monotonicity.
* `CharZeroOrGt.natCast_ne_zero`: `(k : R) ≠ 0` for `1 ≤ k ≤ N`.
* `CharZeroOrGt.factorial_ne_zero`: `(m.factorial : R) ≠ 0` for `m ≤ N` in a nontrivial ring
  without zero divisors.
* `CharZeroOrGt.natCast_eq_imp_eq`: injectivity of `Nat.cast` on `{0, …, N}`.
* `CharZeroOrGt.natNodes_apply`: evaluation equation `(h.natNodes hr) j = (j : R)`.
-/

public section

/-- A semiring `R` has characteristic zero or positive characteristic strictly exceeding `N`. -/
@[expose] def CharZeroOrGt (R : Type*) [Semiring R] (N : ℕ) : Prop :=
  ringChar R = 0 ∨ N < ringChar R

namespace CharZeroOrGt

/-- Every characteristic-zero semiring satisfies `CharZeroOrGt R N` for all `N`. -/
theorem of_charZero (R : Type*) [Semiring R] [CharZero R] (N : ℕ) :
    CharZeroOrGt R N :=
  Or.inl (ringChar.eq R 0)

/-- Monotonicity of `CharZeroOrGt` in the threshold `N`. -/
theorem mono {R : Type*} [Semiring R] {M N : ℕ} (h : CharZeroOrGt R N) (hMN : M ≤ N) :
    CharZeroOrGt R M :=
  h.imp id fun hlt => lt_of_le_of_lt hMN hlt

/-- Every positive integer `k ≤ N` has nonzero image in `R` under `CharZeroOrGt R N`. -/
theorem natCast_ne_zero {R : Type*} [Semiring R] {N k : ℕ} (h : CharZeroOrGt R N)
    (hk1 : 1 ≤ k) (hkN : k ≤ N) : (k : R) ≠ 0 := by
  intro hk0
  have hdvd : ringChar R ∣ k := (ringChar.spec R k).1 hk0
  rcases h with h0 | hlt
  · rw [h0, zero_dvd_iff] at hdvd
    omega
  · exact Nat.not_dvd_of_pos_of_lt (by omega) (lt_of_le_of_lt hkN hlt) hdvd

/-- Every factorial `m!` with `m ≤ N` has nonzero image in `R` under `CharZeroOrGt R N`. -/
theorem factorial_ne_zero {R : Type*} [Semiring R] [NoZeroDivisors R] [Nontrivial R]
    {N m : ℕ} (h : CharZeroOrGt R N) (hm : m ≤ N) : (m.factorial : R) ≠ 0 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact mul_ne_zero (h.natCast_ne_zero (Nat.succ_pos k) hm) (ih (Nat.le_of_succ_le hm))

/-- Injectivity of `Nat.cast : ℕ → R` on `{a : ℕ | a ≤ N}` under `CharZeroOrGt R N`. -/
theorem natCast_eq_imp_eq {R : Type*} [Ring R] {N a b : ℕ} (h : CharZeroOrGt R N)
    (ha : a ≤ N) (hb : b ≤ N) (hab : (a : R) = (b : R)) : a = b := by
  by_contra hne
  wlog hlt : a < b generalizing a b
  · exact this hb ha hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have hsub : ((b - a : ℕ) : R) = 0 := by
    rw [Nat.cast_sub hlt.le, sub_eq_zero]
    exact hab.symm
  exact h.natCast_ne_zero (by omega) (by omega) hsub

/-- Under `CharZeroOrGt R N`, the natural numbers `0, 1, …, r` (`r ≤ N`) inject into `R`. -/
@[expose] def natNodes {R : Type*} [Ring R] {N r : ℕ} (h : CharZeroOrGt R N) (hr : r ≤ N) :
    Fin (r + 1) ↪ R where
  toFun j := (j : R)
  inj' _ _ hab := Fin.ext (h.natCast_eq_imp_eq (by omega) (by omega) hab)

/-- Evaluation equation for `CharZeroOrGt.natNodes`. -/
@[simp] theorem natNodes_apply {R : Type*} [Ring R] {N r : ℕ} (h : CharZeroOrGt R N)
    (hr : r ≤ N) (j : Fin (r + 1)) : h.natNodes hr j = (j : R) :=
  rfl

/-- Concrete witnesses for `CharZeroOrGt` in characteristic `0` (`ℚ`) and prime characteristic
`101 > 100`. -/
private example (N : ℕ) : CharZeroOrGt ℚ N := of_charZero ℚ N

private example (F : Type*) [Field F] [CharP F 101] : CharZeroOrGt F 100 :=
  Or.inr (by rw [ringChar.eq F 101]; omega)

end CharZeroOrGt
