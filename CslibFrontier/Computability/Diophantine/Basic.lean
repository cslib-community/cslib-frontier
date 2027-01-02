/-
Copyright (c) 2027 Anthropic, PBC, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Computability.Primrec.List

import Mathlib.Tactic.Ring

/-!
# Hilbert's tenth problem, as a decision problem

An instance of **Hilbert's tenth problem** (over the natural numbers) is a polynomial with integer
coefficients in the unknowns `x₀, x₁, …`; the question is whether it has a zero in natural numbers
[Matiyasevich1993, Chapter 1]. A polynomial is given to an algorithm as the list of its terms
(`IntPolynomial`): the pair `(c, l)` is the term `c · ∏_{i ∈ l} xᵢ`, the list `l` naming each
unknown once for each factor. Every polynomial of `MvPolynomial ℕ ℤ` has such a presentation
(`IntPolynomial.exists_eval_eq`).

The undecidability of this problem is the theorem of Davis, Putnam, Robinson and Matiyasevich
[Matiyasevich1993], which is not formalized here: reductions from it are stated with the
hypothesis `¬ComputablePred IntPolynomial.HasNatZero`.

## Main definitions

* `Cslib.Diophantine.IntPolynomial`: a polynomial with integer coefficients, as a list of terms,
  with its `Primcodable` encoding.
* `Cslib.Diophantine.IntPolynomial.eval`: its value at a vector of natural numbers.
* `Cslib.Diophantine.IntPolynomial.HasNatZero`: it has a zero in natural numbers.

## Main results

* `Cslib.Diophantine.IntPolynomial.exists_eval_eq`: every polynomial in `MvPolynomial ℕ ℤ` has a
  presentation as a list of terms.

## References

* [Y. V. Matiyasevich, *Hilbert's Tenth Problem*][Matiyasevich1993]
-/

public section

namespace Cslib.Diophantine

/-- A polynomial with integer coefficients in the unknowns `x₀, x₁, …`, written as a list of
terms. The pair `(c, l)` stands for the term `c · ∏_{i ∈ l} xᵢ`. -/
structure IntPolynomial where
  /-- The terms `(c, l)`, standing for `c · ∏_{i ∈ l} xᵢ`. -/
  terms : List (ℤ × List ℕ)

namespace IntPolynomial

/-- The value of the polynomial at the vector `x` of natural numbers. -/
@[expose] def eval (p : IntPolynomial) (x : ℕ → ℕ) : ℤ :=
  (p.terms.map fun t => t.1 * (((t.2.map x).prod : ℕ) : ℤ)).sum

/-- The polynomial has a zero in natural numbers. This is the set of yes-instances of Hilbert's
tenth problem. -/
@[expose] def HasNatZero (p : IntPolynomial) : Prop := ∃ x : ℕ → ℕ, p.eval x = 0

/-- The polynomial `x₀² − 4` has the zero `x₀ = 2`, and `x₀² + 1` has no zero. -/
private example : HasNatZero ⟨[(1, [0, 0]), (-4, [])]⟩ := ⟨fun _ => 2, by simp [eval]⟩

private example : ¬HasNatZero ⟨[(1, [0, 0]), (1, [])]⟩ := fun ⟨x, hx⟩ => by
  simp only [eval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons,
    List.sum_nil] at hx
  omega

/-- Every polynomial of `MvPolynomial ℕ ℤ` is given by a list of terms. -/
theorem exists_eval_eq (f : MvPolynomial ℕ ℤ) :
    ∃ p : IntPolynomial, ∀ x : ℕ → ℕ, p.eval x = MvPolynomial.eval (fun i => (x i : ℤ)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨⟨[(a, [])]⟩, fun x => by simp [eval]⟩
  | add f g hf hg =>
    obtain ⟨p, hp⟩ := hf
    obtain ⟨q, hq⟩ := hg
    exact ⟨⟨p.terms ++ q.terms⟩, fun x => by simp [eval, ← hp, ← hq]⟩
  | mul_X f i hf =>
    obtain ⟨p, hp⟩ := hf
    refine ⟨⟨p.terms.map fun t => (t.1, i :: t.2)⟩, fun x => ?_⟩
    simp only [map_mul, MvPolynomial.eval_X, ← hp, eval, List.map_map, Function.comp_def,
      List.map_cons, List.prod_cons, Nat.cast_mul, ← List.sum_map_mul_right]
    exact congrArg List.sum (List.map_congr_left fun t _ => by ring)

/-- Polynomials as lists of terms. -/
def equivList : IntPolynomial ≃ List (ℤ × List ℕ) where
  toFun p := p.terms
  invFun l := ⟨l⟩

instance : Primcodable IntPolynomial := Primcodable.ofEquiv _ equivList

theorem primrec_terms : Primrec IntPolynomial.terms := Primrec.of_equiv (e := equivList)

end IntPolynomial

end Cslib.Diophantine
