/-
Copyright (c) 2026 OpenAI, Aviv Bar Natan, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Aviv Bar Natan, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Envelope
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Init
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Polynomial bounds in a variable base

Further closure rules for `Turing.MultiTapeTM.PolyBounded size u`, and its comparison with the
exponent form `u a ≤ size a ^ k` that bounds in a size `size a ≥ 2` often take.

`PolyBounded` holds for any larger size function (`grow`), for products over a fixed finite
index set (`prod`), and for sums of polynomially many polynomially bounded terms (`sum_of_card`).
For exponents, `of_two_pow` recovers a bound on `u` from one on `2 ^ u`, `two_pow_add` adds
exponents, and `two_pow_clog` rounds a polynomially bounded function up to a power of two;
`two_pow_clog` is a `@[growth_poly]` closure rule. Products of polynomially many factors are not
covered: `2 ^ n` is one and is not polynomially bounded.

`of_le_pow` and `exists_le_pow` translate between `PolyBounded size u` and
`∃ k, ∀ a, u a ≤ size a ^ k`; the second direction needs `2 ≤ size a`, which lets a coefficient be
absorbed into the exponent. With `size n = n + 2` on `ℕ`, the exponent form is
`Cslib.PolynomiallyBounded`.

## Main results

* `Turing.MultiTapeTM.PolyBounded.sum_of_card`: a sum of polynomially many bounded terms.
* `Turing.MultiTapeTM.PolyBounded.two_pow_clog`: rounding up to a power of two.
* `Turing.MultiTapeTM.PolyBounded.exists_le_pow`: a bound by a fixed power of a size `≥ 2`.

## References

* openai/math at revision `3344da59991ed94f9ba711217b29c1d760badfa6`, modules
  `OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail.Compact` (`Phase.Poly`) and
  `OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Cardinality` (`Rounds.SphereScale.Poly`, the
  case `size d = d + 2`)
-/

public section

namespace Turing.MultiTapeTM.PolyBounded

variable {α ι : Type*} {size : α → ℕ} {u v : α → ℕ}

/-- A polynomial bound in a size function is one in any larger size function. -/
theorem grow {size' : α → ℕ} (h : PolyBounded size u) (hs : ∀ a, size a ≤ size' a) :
    PolyBounded size' u := by
  obtain ⟨c, d, hu⟩ := h.exists_le
  exact of_forall_le c d fun a => (hu a).trans
    (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right (hs a) 1) d))

/-- A fixed finite product of polynomial bounds is polynomial in the same input size. -/
theorem prod (s : Finset ι) {u : ι → α → ℕ} (hu : ∀ i ∈ s, PolyBounded size (u i)) :
    PolyBounded size fun a => ∏ i ∈ s, u i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (size := size) 1
  | @insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using
      (hu i (Finset.mem_insert_self i s)).mul (ih fun j hj => hu j (Finset.mem_insert_of_mem hj))

/-- **Sums of polynomially many terms.** If the number of terms is polynomially bounded and every
term is below a polynomially bounded `b`, the sum is polynomially bounded. -/
theorem sum_of_card {T : α → Finset ι} {u : α → ι → ℕ} {b : α → ℕ}
    (hT : PolyBounded size fun a => (T a).card) (hb : PolyBounded size b)
    (hu : ∀ a, ∀ i ∈ T a, u a i ≤ b a) : PolyBounded size fun a => ∑ i ∈ T a, u a i :=
  (hT.mul hb).mono fun a => by simpa using Finset.sum_le_card_nsmul (T a) (u a) (b a) (hu a)

/-- An exponent is below its power of two. -/
theorem of_two_pow (h : PolyBounded size fun a => 2 ^ u a) : PolyBounded size u :=
  h.mono fun _ => Nat.lt_two_pow_self.le

/-- Polynomially bounded powers of two may have their exponents added. -/
theorem two_pow_add (hu : PolyBounded size fun a => 2 ^ u a)
    (hv : PolyBounded size fun a => 2 ^ v a) : PolyBounded size fun a => 2 ^ (u a + v a) := by
  simpa only [pow_add] using hu.mul hv

/-- **Rounding up to a power of two.** `2 ^ Nat.clog 2 n ≤ 2 * n + 1`, so rounding a polynomially
bounded function up to a power of two keeps it polynomially bounded. -/
@[growth_poly]
theorem two_pow_clog (h : PolyBounded size u) :
    PolyBounded size fun a => 2 ^ Nat.clog 2 (u a) := by
  refine (((const 2).mul h).add (const 1)).mono fun a => ?_
  rcases Nat.lt_or_ge 1 (u a) with hu | hu
  · obtain ⟨c, hc⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.clog_pos (by decide : 1 < 2) hu).ne'
    have := Nat.pow_pred_clog_lt_self 2 hu
    rw [hc, Nat.pred_eq_sub_one, Nat.add_one_sub_one] at this
    rw [hc, pow_succ]
    omega
  · simp [Nat.clog_of_right_le_one hu]

/-- A bound by a fixed power of the size is a polynomial bound. -/
theorem of_le_pow (k : ℕ) (h : ∀ a, u a ≤ size a ^ k) : PolyBounded size u :=
  of_forall_le 1 k fun a => (h a).trans
    ((Nat.pow_le_pow_left (Nat.le_succ _) k).trans_eq (Nat.one_mul _).symm)

/-- For a size that is at least `2`, a polynomial bound is a bound by a fixed power of the size:
the coefficient is absorbed into the exponent. -/
theorem exists_le_pow (h : PolyBounded size u) (hs : ∀ a, 2 ≤ size a) :
    ∃ k, ∀ a, u a ≤ size a ^ k := by
  obtain ⟨K, hK⟩ := h.exists_le_self_pow
  refine ⟨K + K, fun a => (hK a (by have := hs a; omega)).trans ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (Nat.lt_pow_self (hs a)).le

end Turing.MultiTapeTM.PolyBounded
