/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.Boolean

/-!
# Support-weighted linear functionals for Nullstellensatz lower bounds

Given a weight function `w : Finset V → R` depending only on the variable support of a monomial,
`Cslib.Logic.PL.NS.supportEval w` defines the `R`-linear functional on `MvPolynomial V R` mapping
each monomial `monomial μ c` to `c * w μ.support`. Because multiplication by `X v ^ 2` and `X v`
produce identical supports, `supportEval w` automatically annihilates every ideal multiple of a
Boolean axiom `boolAxiom v * P` (`supportEval_boolAxiom_mul`), and annihilates `X u * X v * P`
whenever `w` vanishes on supports containing both `u` and `v` (`supportEval_X_mul_X_mul_eq_zero`).

This shared design-functional infrastructure powers both the tight Nullstellensatz degree lower
bound for `Lonely` (`Nullstellensatz.Lonely`) and the matching-factorial Nullstellensatz degree
lower bound for `algFPHP` (`Nullstellensatz.FunctionalPigeonhole`).

## Main definitions

* `Cslib.Logic.PL.NS.supportEval`: the `R`-linear functional weighting each monomial by its
  variable support.

## Main results

* `Cslib.Logic.PL.NS.supportEval_monomial`, `Cslib.Logic.PL.NS.supportEval_one`: evaluation on
  monomials and `1`.
* `Cslib.Logic.PL.NS.support_add_single_eq`: inserting a nonzero power of a variable adds it to the
  exponent support.
* `Cslib.Logic.PL.NS.supportEval_boolAxiom_mul`: vanishing on ideal multiples of Boolean axioms.
* `Cslib.Logic.PL.NS.supportEval_X_mul_X_mul_eq_zero`: vanishing on conflict-axiom multiples.
* `Cslib.Logic.PL.NS.card_support_le_degree`: support cardinality is at most monomial degree.
-/

public section

namespace Cslib.Logic.PL.NS

open MvPolynomial Cslib.Logic.PL.Algebraic

variable {V R : Type*} [CommRing R]

/-- The `R`-linear functional on `MvPolynomial V R` assigning weight `w μ.support` to each
monomial `monomial μ c`. -/
noncomputable def supportEval (w : Finset V → R) : MvPolynomial V R →ₗ[R] R where
  toFun p := ∑ μ ∈ p.support, p.coeff μ * w μ.support
  map_add' p q := by
    classical
    have hsub (r : MvPolynomial V R) (hr : r.support ⊆ p.support ∪ q.support) :
        ∑ μ ∈ r.support, r.coeff μ * w μ.support =
          ∑ μ ∈ p.support ∪ q.support, r.coeff μ * w μ.support :=
      Finset.sum_subset hr fun μ _ h => by rw [notMem_support_iff.mp h, zero_mul]
    rw [hsub (p + q) support_add, hsub p Finset.subset_union_left,
      hsub q Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => by
      rw [show (p + q).coeff μ = p.coeff μ + q.coeff μ from (lcoeff R μ).map_add p q, add_mul]
  map_smul' r p := by
    classical
    rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    have hsub : (r • p).support ⊆ p.support := fun μ hμ => by
      rw [mem_support_iff] at hμ ⊢
      intro h0
      exact hμ (by simp [h0])
    rw [Finset.sum_subset hsub fun μ _ h => by rw [notMem_support_iff.mp h, zero_mul]]
    refine Finset.sum_congr rfl fun μ _ => by
      rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_assoc]

/-- `supportEval w` evaluates `monomial μ c` to `c * w μ.support`. -/
@[simp] theorem supportEval_monomial (w : Finset V → R) (μ : V →₀ ℕ) (c : R) :
    supportEval w (monomial μ c) = c * w μ.support := by
  classical
  dsimp only [supportEval, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_subset support_monomial_subset fun s _ h => by
    rw [notMem_support_iff.mp h, zero_mul], Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

/-- `supportEval w` evaluates `1` to `w ∅`. -/
@[simp] theorem supportEval_one (w : Finset V → R) :
    supportEval w (1 : MvPolynomial V R) = w ∅ := by
  rw [show (1 : MvPolynomial V R) = monomial 0 1 from rfl, supportEval_monomial, one_mul,
    Finsupp.support_zero]

/-- Adding a nonzero exponent `k` at variable `v` inserts `v` into the support of `μ`. -/
theorem support_add_single_eq [DecidableEq V] {k : ℕ} (hk : k ≠ 0) (v : V) (μ : V →₀ ℕ) :
    (Finsupp.single v k + μ).support = insert v μ.support := by
  ext u
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert]
  by_cases hvu : v = u
  · subst hvu
    simp only [↓reduceIte, true_or, iff_true]
    omega
  · simp [hvu, eq_comm]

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
      support_add_single_eq (by decide), support_add_single_eq one_ne_zero, sub_self]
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
    rw [hmul, supportEval_monomial, support_add_single_eq one_ne_zero,
      support_add_single_eq one_ne_zero,
      h _ (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
      mul_zero]
  | add p q hp hq => rw [mul_add, map_add, hp, hq, add_zero]

/-- The number of variables in a monomial's support is at most its total degree. -/
theorem card_support_le_degree (μ : V →₀ ℕ) : μ.support.card ≤ μ.degree := by
  change μ.support.card ≤ μ.sum fun _ k => k
  rw [Finsupp.sum]
  calc μ.support.card = ∑ _v ∈ μ.support, 1 := by simp
    _ ≤ ∑ v ∈ μ.support, μ v := Finset.sum_le_sum fun v hv =>
        Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hv)

end Cslib.Logic.PL.NS
