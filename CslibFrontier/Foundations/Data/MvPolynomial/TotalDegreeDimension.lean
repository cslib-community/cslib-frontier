/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Data.Sym.Card
import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dimension of the total-degree filtration

Add a slack coordinate to count exponent vectors of total degree at most `N` as
multisets of cardinality `N`. This gives both the dimension of a filtered space
and an explicit indexing for the monomials in the degree bound for circuits.

## Main definitions

* `MvPolynomial.boundedExpEquivSym` indexes bounded exponent vectors by multisets.

## Main results

* `MvPolynomial.finrank_restrictTotalDegree_fin` computes the dimension over a field.
-/

public section

namespace MvPolynomial

open Module

private def slackEquiv (h N : ℕ) :
    {f : Fin h → ℕ // ∑ i, f i ≤ N} ≃ {g : Fin (h + 1) → ℕ // ∑ i, g i = N} where
  toFun f := ⟨Fin.cons (N - ∑ i, f.val i) f.val, by
    rw [Fin.sum_univ_succ]
    simpa using Nat.sub_add_cancel f.property⟩
  invFun g := ⟨Fin.tail g.val, by
    have hg := g.property
    rw [Fin.sum_univ_succ] at hg
    change ∑ i : Fin h, g.val i.succ ≤ N
    omega⟩
  left_inv f := by ext i; simp
  right_inv g := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have hg := g.property
      rw [Fin.sum_univ_succ] at hg
      simp only [Fin.cons_zero]
      change N - ∑ i : Fin h, g.val i.succ = g.val 0
      omega
    · rfl

/-- A slack coordinate identifies bounded exponent vectors with multisets of fixed size. -/
noncomputable def boundedExpEquivSym (h N : ℕ) :
    {f : Fin h → ℕ // ∑ i, f i ≤ N} ≃ Sym (Fin (h + 1)) N :=
  (slackEquiv h N).trans (Sym.equivNatSumOfFintype (Fin (h + 1)) N).symm

/-- The dimension of the polynomials in `h` variables of total degree at most `N`. -/
theorem finrank_restrictTotalDegree_fin (K : Type*) [Field K] (h N : ℕ) :
    finrank K (restrictTotalDegree (Fin h) K N) = (N + h).choose h := by
  classical
  rw [restrictTotalDegree, Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)]
  let e := (Finsupp.equivFunOnFinite (α := Fin h) (M := ℕ)).subtypeEquiv
    (p := fun f => (f.sum fun _ n => n) ≤ N) (q := fun f => ∑ i, f i ≤ N)
    (fun f => by simp [Finsupp.sum_fintype])
  change Nat.card {f : Fin h →₀ ℕ // (f.sum fun _ n => n) ≤ N} = _
  rw [Nat.card_congr (e.trans (boundedExpEquivSym h N)), Nat.card_eq_fintype_card,
    Sym.card_sym_eq_choose]
  simp only [Fintype.card_fin]
  rw [show h + 1 + N - 1 = N + h by omega, Nat.choose_symm_add]

end MvPolynomial
