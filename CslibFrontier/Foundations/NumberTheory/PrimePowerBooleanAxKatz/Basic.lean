/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Core Definitions for Prime-Power Boolean Ax–Katz and Fleck–Weisman Sums

This module defines Boolean cube evaluation, Hamming weights, alternating and Walsh-character
Boolean common-zero sums, binary Walsh–Fourier polynomial sums, and Fleck–Weisman alternating
binomial sums, strictly without `Real` or analytic imports.

## Main definitions

* `Cslib.NumberTheory.BooleanAxKatz.boolPoint`: embeds `Fin n → Bool` into `{0, 1}ⁿ ⊆ Rⁿ`.
* `Cslib.NumberTheory.BooleanAxKatz.evalOnBool`: evaluates a multivariate polynomial at
  `boolPoint x`.
* `Cslib.NumberTheory.BooleanAxKatz.boolCubeWeight`: Hamming weight of a Boolean vector.
* `Cslib.NumberTheory.BooleanAxKatz.signedBoolZeroSum`: alternating Boolean common-zero sum.
* `Cslib.NumberTheory.BooleanAxKatz.charBoolZeroSum`: Walsh-character Boolean common-zero sum.
* `Cslib.NumberTheory.BooleanAxKatz.polyWalshSum`: Walsh–Fourier sum of a `ZMod 2` polynomial.
* `Cslib.NumberTheory.BooleanAxKatz.fleckSum`: Fleck–Weisman alternating binomial residue sum.

## Implementation notes

All core definitions are marked `@[expose]` so downstream algebraic and divisibility proofs can
unfold them transparently across module boundaries while preserving `assert_not_exists Real`.
-/

assert_not_exists Real

public section

namespace Cslib.NumberTheory.BooleanAxKatz

open Finset MvPolynomial

/-! ### Boolean evaluation, Hamming weight, and signed / character zero sums -/

/-- Embeds a Boolean vector `x : Fin n → Bool` into `{0, 1}ⁿ ⊆ Rⁿ`. -/
@[expose] def boolPoint {R : Type*} [Zero R] [One R] {n : ℕ} (x : Fin n → Bool) : Fin n → R :=
  fun v => if x v then 1 else 0

/-- Evaluates `P : MvPolynomial (Fin n) R` at the `{0, 1}`-point corresponding to `x`. -/
@[expose] noncomputable def evalOnBool {R : Type*} [CommSemiring R] {n : ℕ}
    (P : MvPolynomial (Fin n) R) (x : Fin n → Bool) : R :=
  eval (boolPoint x) P

/-- Hamming weight `#{v : Fin n | x v = true}` of a Boolean vector `x`. -/
@[expose] def boolCubeWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (univ.filter fun v : Fin n => x v = true).card

/-- Alternating Boolean common-zero sum `∑ x, (-1) ^ wt(x) * 1[∀ i, P i x = 0]` in `ℤ`. -/
@[expose] noncomputable def signedBoolZeroSum {n r : ℕ} {m : Fin r → ℕ}
    (P : ∀ i : Fin r, MvPolynomial (Fin n) (ZMod (m i))) : ℤ :=
  ∑ x : Fin n → Bool,
    (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) *
      (if ∀ i : Fin r, evalOnBool (P i) x = 0 then 1 else 0)

/-- Walsh-character Boolean common-zero sum `∑ x, (-1) ^ #(S ∩ x) * 1[∀ i, P i x = 0]` in `ℤ`. -/
@[expose] noncomputable def charBoolZeroSum {n r : ℕ} {m : Fin r → ℕ}
    (P : ∀ i : Fin r, MvPolynomial (Fin n) (ZMod (m i))) (S : Finset (Fin n)) : ℤ :=
  ∑ x : Fin n → Bool,
    (if (S.filter fun v => x v = true).card % 2 = 0 then (1 : ℤ) else -1) *
      (if ∀ i : Fin r, evalOnBool (P i) x = 0 then 1 else 0)

/-- Walsh–Fourier sum `∑ x : Fin n → Bool, (-1) ^ (P(x) + #(S ∩ x))` of a `ZMod 2` polynomial. -/
@[expose] noncomputable def polyWalshSum {n : ℕ}
    (P : MvPolynomial (Fin n) (ZMod 2)) (S : Finset (Fin n)) : ℤ :=
  ∑ x : Fin n → Bool,
    if decide (evalOnBool P x ≠ 0) != decide ((S.filter fun v => x v = true).card % 2 = 1) then
      (-1 : ℤ)
    else 1

/-- The Fleck–Weisman alternating binomial sum `∑_{w ≤ m, w ≡ c (mod q)} (-1) ^ w * C(m, w)`. -/
@[expose] def fleckSum (q m c : ℕ) : ℤ :=
  ∑ w ∈ (range (m + 1)).filter (fun w => w % q = c % q),
    (if w % 2 = 0 then (1 : ℤ) else -1) * (m.choose w : ℤ)

end Cslib.NumberTheory.BooleanAxKatz
