/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.SumEqOne

/-!
# Support-weighted linear functionals for Nullstellensatz lower bounds

Given a weight function `w : Finset V → R` depending only on the variable support of a monomial,
`Cslib.Logic.PL.NS.supportEval w` defines the `R`-linear functional on `MvPolynomial V R` mapping
each monomial `monomial μ c` to `c * w μ.support`. Because multiplication by `X v ^ 2` and `X v`
produce identical supports, `supportEval w` automatically annihilates every ideal multiple of a
Boolean axiom `boolAxiom v * P` (`supportEval_boolAxiom_mul`), annihilates `X u * X v * P` whenever
`w` vanishes on supports containing both `u` and `v` (`supportEval_X_mul_X_mul_eq_zero`), and
annihilates `sumEqOnePoly s v * P` up to degree `< D` whenever `w` satisfies the design balance
equation on variable sets of size `< D` (`supportEval_sumEqOnePoly_mul_eq_zero`).

This shared design-functional infrastructure powers both the tight Nullstellensatz degree lower
bound for `Lonely` (`Nullstellensatz.Lonely`) and the matching-factorial Nullstellensatz degree
lower bound for `algFPHP` (`Nullstellensatz.FunctionalPigeonhole`).

## Main definitions

* `Cslib.Logic.PL.NS.supportEval`: the `R`-linear functional weighting each monomial by its
  variable support.

## Main results

* `Cslib.Logic.PL.NS.supportEval_monomial`, `Cslib.Logic.PL.NS.supportEval_one`: evaluation on
  monomials and `1`.
* `Cslib.Logic.PL.NS.supportEval_boolAxiom_mul`: vanishing on ideal multiples of Boolean axioms.
* `Cslib.Logic.PL.NS.supportEval_X_mul_X_mul_eq_zero`: vanishing on conflict-axiom multiples.
* `Cslib.Logic.PL.NS.supportEval_sumEqOnePoly_mul_eq_zero`: vanishing on low-degree multiples of
  sum-to-one axioms under the design balance equation.
-/

public section

namespace Cslib.Logic.PL.NS

open MvPolynomial Cslib.Logic.PL.Algebraic

variable {V R : Type*} [CommRing R]

/-- The `R`-linear functional on `MvPolynomial V R` assigning weight `w μ.support` to each
monomial `monomial μ c`. -/
noncomputable def supportEval (w : Finset V → R) : MvPolynomial V R →ₗ[R] R :=
  (Finsupp.lsum R fun μ : V →₀ ℕ => (LinearMap.id (R := R) (M := R)).smulRight (w μ.support)).comp
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- `supportEval w` evaluates `monomial μ c` to `c * w μ.support`. -/
@[simp] theorem supportEval_monomial (w : Finset V → R) (μ : V →₀ ℕ) (c : R) :
    supportEval w (monomial μ c) = c * w μ.support := by
  simp [supportEval, monomial, AddMonoidAlgebra.lsingle]

/-- `supportEval w` evaluates `1` to `w ∅`. -/
@[simp] theorem supportEval_one (w : Finset V → R) :
    supportEval w (1 : MvPolynomial V R) = w ∅ := by
  rw [show (1 : MvPolynomial V R) = monomial 0 1 from rfl, supportEval_monomial, one_mul,
    Finsupp.support_zero]

/-- Every support-weighted linear functional vanishes on multiples of the Boolean axioms
`X v ^ 2 - X v`. -/
theorem supportEval_boolAxiom_mul (w : Finset V → R) (v : V) (P : MvPolynomial V R) :
    supportEval w (boolAxiom v * P) = 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial μ c =>
    have hmul : boolAxiom v * monomial μ c =
        monomial (Finsupp.single v 2 + μ) c - monomial (Finsupp.single v 1 + μ) c := by
      rw [boolAxiom, sq, sub_mul, mul_assoc, X, monomial_mul_monomial, one_mul,
        monomial_mul_monomial, one_mul, ← add_assoc, ← Finsupp.single_add]
    rw [hmul, map_sub, supportEval_monomial, supportEval_monomial,
      Finsupp.support_add_eq_union, Finsupp.support_add_eq_union,
      Finsupp.support_single _ (by decide : (2 : ℕ) ≠ 0),
      Finsupp.support_single _ one_ne_zero, sub_self]
  | add p q hp hq => rw [mul_add, map_add, hp, hq, add_zero]

/-- If `w` vanishes on every variable set containing both `u` and `v`, then `supportEval w` vanishes
on every multiple of `X u * X v`. -/
theorem supportEval_X_mul_X_mul_eq_zero {w : Finset V → R} {u v : V}
    (h : ∀ S : Finset V, u ∈ S → v ∈ S → w S = 0) (P : MvPolynomial V R) :
    supportEval w (X u * X v * P) = 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial μ c =>
    have hmul : X u * X v * monomial μ c =
        monomial (Finsupp.single u 1 + (Finsupp.single v 1 + μ)) c := by
      rw [X, X, mul_assoc, monomial_mul_monomial, one_mul, monomial_mul_monomial, one_mul]
    rw [hmul, supportEval_monomial, Finsupp.support_add_eq_union, Finsupp.support_add_eq_union,
      Finsupp.support_single _ one_ne_zero, Finsupp.support_single _ one_ne_zero,
      Finset.singleton_union, Finset.singleton_union,
      h _ (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
      mul_zero]
  | add p q hp hq => rw [mul_add, map_add, hp, hq, add_zero]

/-- If `w` satisfies the design balance equation `w S = ∑ j ∈ s, w (insert (v j) S)` on every
variable set `S` of cardinality strictly less than `D`, then `supportEval w` vanishes on
`sumEqOnePoly s v * P` for every polynomial `P` of total degree strictly less than `D`. -/
theorem supportEval_sumEqOnePoly_mul_eq_zero {ι : Type*} [DecidableEq V]
    {w : Finset V → R} {s : Finset ι} {v : ι → V} {D : ℕ}
    (hbal : ∀ S : Finset V, S.card < D → w S = ∑ j ∈ s, w (insert (v j) S))
    {P : MvPolynomial V R} (hdeg : P.totalDegree < D) :
    supportEval w (sumEqOnePoly s v * P) = 0 := by
  classical
  rw [P.as_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun μ hμ => ?_
  have hmul : sumEqOnePoly s v * monomial μ (P.coeff μ) =
      monomial μ (P.coeff μ) - ∑ j ∈ s, monomial (Finsupp.single (v j) 1 + μ) (P.coeff μ) := by
    rw [sumEqOnePoly, sub_mul, one_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by simp only [X, monomial_mul_monomial, one_mul]
  have hcard : μ.support.card < D := by
    have hle : μ.support.card ≤ μ.degree := by
      simpa [Finsupp.degree_apply] using
        Finset.sum_le_sum fun u hu => Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hu)
    exact lt_of_le_of_lt (hle.trans (MvPolynomial.le_totalDegree hμ)) hdeg
  rw [hmul, map_sub, map_sum, supportEval_monomial]
  have hsum : ∑ j ∈ s, supportEval w (monomial (Finsupp.single (v j) 1 + μ) (P.coeff μ)) =
      P.coeff μ * ∑ j ∈ s, w (insert (v j) μ.support) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [supportEval_monomial, Finsupp.support_add_eq_union,
      Finsupp.support_single _ one_ne_zero, Finset.singleton_union]
  rw [hsum, ← hbal μ.support hcard, sub_self]

end Cslib.Logic.PL.NS
