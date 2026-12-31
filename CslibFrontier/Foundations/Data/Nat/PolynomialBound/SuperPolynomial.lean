/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate (addition to `Cslib/Foundations/Data/Nat/PolynomialBound.lean`)

public import Cslib.Foundations.Data.Nat.PolynomialBound
import CslibFrontier.Foundations.Data.Nat.Asymptotics

/-!
# Superpolynomial growth bounds

A natural-valued function `s : ℕ → ℕ` is superpolynomial (`Cslib.SuperPolynomial s`, written
`s(n) = n^{ω(1)}`) when it eventually dominates every fixed power `n ^ d`, equivalently every
`Cslib.PolynomiallyBounded` function (`superPolynomial_iff_forall_polynomiallyBounded`).
Exponential growth `2 ^ n` is superpolynomial (`superPolynomial_two_pow`), and no polynomially
bounded function is superpolynomial (`not_superPolynomial_of_polynomiallyBounded`).

## Main definitions

* `Cslib.SuperPolynomial`: a growth bound eventually exceeding every fixed monomial `n ^ d`.

## Main results

* `Cslib.superPolynomial_iff_forall_polynomiallyBounded`: characterization via
  `Cslib.PolynomiallyBounded`.
* `Cslib.superPolynomial_two_pow`: `2 ^ n` is superpolynomial.
* `Cslib.not_superPolynomial_of_polynomiallyBounded`: polynomially bounded functions are not
  superpolynomial.
* `Cslib.superPolynomial_tsub`, `Cslib.superPolynomial_min`: closure under subtracting a
  polynomially bounded function and pointwise minimum.
-/

public section

namespace Cslib

/-- A natural-valued growth bound `s` is superpolynomial (`s(n) = n^{ω(1)}`) when it eventually
dominates every fixed monomial `n ^ d`. -/
@[expose] def SuperPolynomial (s : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, (· ^ d) ≤ᶠ[Filter.atTop] s

/-- A function is superpolynomial iff it eventually dominates every polynomially bounded
function. -/
theorem superPolynomial_iff_forall_polynomiallyBounded {s : ℕ → ℕ} :
    SuperPolynomial s ↔ ∀ p : ℕ → ℕ, PolynomiallyBounded p → p ≤ᶠ[Filter.atTop] s := by
  constructor
  · intro hs p ⟨d, hd⟩
    exact hd.trans (hs d)
  · intro h d
    exact h (· ^ d) ⟨d, Filter.EventuallyLE.rfl⟩

/-- Exponential growth `2 ^ n` is superpolynomial. -/
theorem superPolynomial_two_pow : SuperPolynomial (fun n => 2 ^ n) := fun d =>
  (Nat.eventually_mul_pow_le_pow 1 d one_lt_two).mono fun _ h => by simpa only [one_mul] using h

/-- No polynomially bounded function is superpolynomial. -/
theorem not_superPolynomial_of_polynomiallyBounded {p : ℕ → ℕ} (hp : PolynomiallyBounded p) :
    ¬ SuperPolynomial p := by
  intro hs
  obtain ⟨d, hd⟩ := hp
  have hlt : ∀ᶠ n : ℕ in Filter.atTop, n ^ (d + 1) ≤ n ^ d := (hs (d + 1)).trans hd
  obtain ⟨n, hn2, hle⟩ := (hlt.and (Filter.eventually_ge_atTop 2)).exists
  have hstrict : n ^ d < n ^ (d + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

/-- Subtracting a polynomially bounded function from a superpolynomial function remains
superpolynomial. -/
theorem superPolynomial_tsub {s p : ℕ → ℕ} (hs : SuperPolynomial s)
    (hp : PolynomiallyBounded p) : SuperPolynomial (fun n => s n - p n) := by
  intro d
  obtain ⟨k, hk⟩ := hp
  let e : ℕ := max d k + 1
  filter_upwards [hs e, hk, Filter.eventually_ge_atTop 2] with n hse hnk hn2
  have h1 : n ^ d ≤ n ^ max d k := Nat.pow_le_pow_right (by omega) (le_max_left d k)
  have h2 : n ^ k ≤ n ^ max d k := Nat.pow_le_pow_right (by omega) (le_max_right d k)
  have h3 : n ^ max d k + n ^ max d k ≤ n ^ e := by
    have : 2 * n ^ max d k ≤ n * n ^ max d k := Nat.mul_le_mul_right _ hn2
    simpa [e, Nat.pow_succ, two_mul, Nat.mul_comm] using this
  omega

/-- Pointwise minimum of two superpolynomial functions is superpolynomial. -/
theorem superPolynomial_min {s₁ s₂ : ℕ → ℕ} (h₁ : SuperPolynomial s₁)
    (h₂ : SuperPolynomial s₂) : SuperPolynomial (fun n => min (s₁ n) (s₂ n)) := fun d =>
  ((h₁ d).and (h₂ d)).mono fun _ ⟨ha, hb⟩ => le_min ha hb

end Cslib
