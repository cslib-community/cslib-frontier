/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.RingTheory.DicksonLemmaBuchbergerGroebnerAndHilbertPolynomial.Buchberger
import Mathlib.Data.List.Dedup

/-!
# Checking sparse rational remainders

This library algorithm accepts unsorted terms with repeated exponents. It computes the
support after cancellation and searches for a monomial divisible by a supplied leading
monomial. The caller supplies just the leading exponents of the nonzero divisors.

## Main results

* `mem_support_iff` relates the executable support to the polynomial it represents.
* `findReducible?_spec` certifies a witness on success and characterizes a failed
  search by the algebraic normal remainder predicate. This checks reducedness alone,
  independently of ideal membership or the Gröbner basis property.
-/

public section

namespace Cslib.Algorithms.Lean.Groebner

open Cslib.RingTheory.BuchbergerGroebner

variable {n : ℕ}

/-- A dense vector of powers in the fixed variable order. -/
abbrev Exponent (n : ℕ) := Fin n → ℕ

/-- One summand of a sparse rational polynomial. -/
structure Term (n : ℕ) where
  /-- Power of each variable. -/
  powers : Exponent n
  /-- Signed coefficient, possibly zero. -/
  coeff : ℚ

/-- Interpret a term list by adding its monomials. -/
noncomputable def denote : List (Term n) → MvPolynomial (Fin n) ℚ
  | [] => 0
  | t :: ts => MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm t.powers) t.coeff + denote ts

/-- The empty term list represents the zero polynomial. -/
@[simp] theorem denote_nil : denote ([] : List (Term n)) = 0 := by rw [denote]

/-- Prepending a term adds its monomial to the represented polynomial. -/
@[simp] theorem denote_cons (t : Term n) (ts : List (Term n)) :
    denote (t :: ts) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm t.powers) t.coeff + denote ts := by
  rw [denote]

/-- Sum all contributions at one exponent. -/
def coefficient (a : Exponent n) : List (Term n) → ℚ
  | [] => 0
  | t :: ts => (if a = t.powers then t.coeff else 0) + coefficient a ts

/-- Coefficient extraction agrees with the sum of monomials. -/
theorem coefficient_eq (a : Fin n →₀ ℕ) (ts : List (Term n)) :
    coefficient a ts = (denote ts).coeff a := by
  induction ts with
  | nil => simp [coefficient]
  | cons t ts ih =>
    rw [coefficient, denote_cons, AddMonoidAlgebra.coeff_add, add_apply,
      MvPolynomial.coeff_monomial, ih]
    simp only [Equiv.eq_symm_apply]
    rfl

/-- Distinct exponents with nonzero total coefficient. -/
def support (ts : List (Term n)) : List (Exponent n) :=
  (ts.map Term.powers).dedup.filter fun a => decide (coefficient a ts ≠ 0)

/-- Even with repetitions and cancellations, the scan finds exactly the support. -/
theorem mem_support_iff (a : Fin n →₀ ℕ) (ts : List (Term n)) :
    (⇑a) ∈ support ts ↔ a ∈ (denote ts).support := by
  rw [support, List.mem_filter, List.mem_dedup, decide_eq_true_eq,
    MvPolynomial.mem_support_iff, ← coefficient_eq]
  refine and_iff_right_of_imp fun h => ?_
  contrapose h
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [coefficient, ite_eq_right h.1, ih h.2, zero_add]

/-- Find an exponent still divisible by one of the listed leading monomials. -/
def findReducible? (heads : List (Exponent n)) (ts : List (Term n)) : Option (Exponent n) :=
  (support ts).find? fun a => heads.any fun b => decide (∀ i, b i ≤ a i)

/-- Given exactly the leading exponents of the nonzero divisors, the search either
certifies normality or returns a monomial in the actual support and guarantees a
nonzero divisor whose leading monomial divides it. -/
theorem findReducible?_spec (ord : MonomialOrder (Fin n)) (G : Finset (MvPolynomial (Fin n) ℚ))
    (heads : List (Exponent n)) (ts : List (Term n))
    (hh : ∀ b, b ∈ heads ↔ ∃ g ∈ G, g ≠ 0 ∧ ⇑(ord.degree g) = b) :
    match findReducible? heads ts with
    | none => IsNormalRem ord G (denote ts)
    | some a => Finsupp.equivFunOnFinite.symm a ∈ (denote ts).support ∧
        ∃ g ∈ G, g ≠ 0 ∧ ord.degree g ≤ Finsupp.equivFunOnFinite.symm a := by
  unfold findReducible?
  split
  next h =>
    intro a ha g hg hne hle
    exact List.find?_eq_none.mp h a ((mem_support_iff a ts).mpr ha)
      (List.any_eq_true.mpr ⟨_, (hh _).mpr ⟨g, hg, hne, rfl⟩, decide_eq_true hle⟩)
  next a h =>
    refine ⟨(mem_support_iff _ ts).mp (List.mem_of_find?_eq_some h), ?_⟩
    have hit := List.find?_some h
    obtain ⟨b, hb, hle⟩ := List.any_eq_true.mp hit
    obtain ⟨g, hg, hne, rfl⟩ := (hh b).mp hb
    have hdiv := of_decide_eq_true hle
    exact ⟨g, hg, hne, hdiv⟩

end Cslib.Algorithms.Lean.Groebner
