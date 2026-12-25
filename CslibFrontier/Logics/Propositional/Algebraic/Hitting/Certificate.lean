/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/
module
-- upstream: candidate
public import CslibFrontier.Logics.Propositional.Algebraic.Hitting.Cost
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Proof
import CslibFrontier.Tactic.TotalDegree
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Nullstellensatz certificates for the parts of a hitting refutation

A hitting refutation `1 = ∑ w_i · χ_{D_i}` becomes a Nullstellensatz refutation over twin variables
in two parts. The first part writes each term `w_i · ∏_{l ∈ D_i} X l.negate` as the clause
polynomial of the input clause `K` that `D_i` weakens times the polynomial
`w_i · ∏_{l ∈ D_i ∖ K} X l.negate` (`Cslib.Logic.PL.Hitting.exists_clause_certificate`). The second
part multiplies the complementarity axioms by given polynomials
(`Cslib.Logic.PL.Hitting.exists_comp_certificate`). Both give certificates for
`Cslib.Logic.PL.NS.IsProof` from `Cslib.Logic.PL.CNF.toPCRPolys` with explicit bounds on size and
degree, and the coefficients of the multipliers of the clause polynomials are sums of weights of
the terms. The coefficient cost (`Cslib.Logic.PL.Hitting.coeffCost`) of the certificates is
bounded as well.

## Main results

* `Cslib.Logic.PL.Hitting.exists_clause_certificate`: a certificate for `∑ w_i · χ̂_{D_i}`, of
  size at most the number of terms and degree at most the largest width.
* `Cslib.Logic.PL.Hitting.exists_comp_certificate`: a certificate for `∑_k u_k · Q_k`, where
  `u_k = x_k + x̄_k - 1`.

## References

* [G. Braulov, Y. Filmus, A. V. Smal, *Hitting is Nullstellensatz in disguise*,
  arXiv:2612.37676, Corollary 3.2][BraulovFilmusSmal2026]
-/

public section

namespace Cslib.Logic.PL.Hitting

open MvPolynomial Cslib.BitString

section Complementarity

variable {V : Type*} [DecidableEq V] {R : Type*} [CommRing R] [Nontrivial R]

/-- The complementarity axiom has two monomials, so it is not a clause polynomial. -/
private theorem complementAxiom_ne_toPCRPoly (k : V) (K : Clause V) :
    (PCR.complementAxiom k : MvPolynomial (Literal V) R) ≠ K.toPCRPoly R := by
  intro h
  have h1 := Clause.card_support_toPCRPoly_le (R := R) K
  rw [← h] at h1
  have hne : (Finsupp.single (k, true) 1 : Literal V →₀ ℕ) ≠ Finsupp.single (k, false) 1 := by
    simp [Finsupp.single_eq_single_iff]
  have hm1 : Finsupp.single (k, true) 1 ∈
      (PCR.complementAxiom k : MvPolynomial (Literal V) R).support := by
    rw [mem_support_iff]
    simp [PCR.complementAxiom, coeff_X, coeff_one, hne]
  have hm2 : Finsupp.single (k, false) 1 ∈
      (PCR.complementAxiom k : MvPolynomial (Literal V) R).support := by
    rw [mem_support_iff]
    simp [PCR.complementAxiom, coeff_X, coeff_one, hne.symm]
  exact hne (Finset.card_le_one.1 h1 _ hm1 _ hm2)

end Complementarity

section ClauseTerms

variable {V : Type*} [DecidableEq V] {R : Type*} [CommRing R]

/-- The distinct literals of a weakening `D` of `K` are those of `K` and those of `D` not in `K`. -/
private theorem toFinset_eq_union {K D : Clause V} (h : ∀ l ∈ K, l ∈ D) :
    D.toFinset = K.toFinset ∪ (D.filter fun l => l ∉ K).toFinset := by
  ext l
  simp only [List.mem_toFinset, Finset.mem_union, List.mem_filter, decide_eq_true_eq]
  constructor
  · intro hl
    by_cases hlK : l ∈ K
    · exact Or.inl hlK
    · exact Or.inr ⟨hl, hlK⟩
  · rintro (hl | ⟨hl, -⟩)
    · exact h l hl
    · exact hl

private theorem disjoint_toFinset_filter (K D : Clause V) :
    Disjoint K.toFinset (D.filter fun l => l ∉ K).toFinset := by
  rw [Finset.disjoint_left]
  intro l hl hl'
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hl hl'
  exact hl'.2 hl

/-- A weakening `D` of `K` has the clause polynomial of `K` as a factor, the other factor being the
clause polynomial of the literals of `D` not in `K`. -/
private theorem toPCRPoly_eq_mul {K D : Clause V} (h : ∀ l ∈ K, l ∈ D) :
    D.toPCRPoly R = K.toPCRPoly R * Clause.toPCRPoly (D.filter fun l => l ∉ K) R := by
  rw [Clause.toPCRPoly_eq_prod, Clause.toPCRPoly_eq_prod, Clause.toPCRPoly_eq_prod,
    toFinset_eq_union h, Finset.prod_union (disjoint_toFinset_filter K D)]

/-- The clause polynomial is a monomial with coefficient `1`. -/
private theorem toPCRPoly_eq_monomial (K : Clause V) :
    K.toPCRPoly R = monomial (∑ l ∈ K.toFinset, Finsupp.single l.negate 1) 1 := by
  rw [monomial_sum_one]
  exact Finset.prod_congr rfl fun l _ => rfl

private theorem width_eq_add {K D : Clause V} (h : ∀ l ∈ K, l ∈ D) :
    D.width = K.width + Clause.width (D.filter fun l => l ∉ K) := by
  unfold Clause.width
  rw [toFinset_eq_union h, Finset.card_union_of_disjoint (disjoint_toFinset_filter K D)]

end ClauseTerms

section Certificates

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]

/-- **The clause part.** The sum `∑ w_i · χ̂_{D_i}` of the terms of a list, each a weakening of an
input clause of `φ` of width at most `W`, has a Nullstellensatz certificate from
`φ.toPCRPolys R` with at most one monomial per term and degree at most `W`. If every weight lies in
the subsemiring `A`, the coefficients of the multipliers of the clause polynomials lie in `A`. -/
theorem exists_clause_certificate (φ : CNF V) {W : ℕ} (A : Subsemiring R) :
    ∀ L : List (R × Clause V),
      (∀ w D, (w, D) ∈ L → ∃ K ∈ φ, ∀ l ∈ K, l ∈ D) → (∀ w D, (w, D) ∈ L → D.width ≤ W) →
      (∀ w D, (w, D) ∈ L → w ∈ A) →
      ∃ P : Fin (φ.toPCRPolys R).length → MvPolynomial (Literal V) R,
        NS.IsProof (φ.toPCRPolys R) P (L.map fun ⟨w, D⟩ => C w * D.toPCRPoly R).sum ∧
        NS.size (φ.toPCRPolys R) P ≤ L.length ∧ NS.degree (φ.toPCRPolys R) P ≤ W ∧
        (∀ i, (∃ K ∈ φ, (φ.toPCRPolys R).get i = K.toPCRPoly R) → ∀ m, (P i).coeff m ∈ A) ∧
        ∀ ν : R → ℕ, ν 0 = 0 → (∀ a b, ν (a + b) ≤ ν a + ν b) →
          coeffCost ν P ≤ (L.map fun ⟨w, _⟩ => ν w).sum := by
  intro L
  induction L with
  | nil =>
    intro _ _ _
    refine ⟨fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using NS.IsProof.zero (φ.toPCRPolys R)
    · simp [NS.size_zero]
    · simp [NS.degree_zero]
    · intro i _ m
      simp
    · intro ν _ _
      simp [coeffCost, polyCost_zero]
  | cons t L ih =>
    obtain ⟨w, D⟩ := t
    intro hweak hW hA
    obtain ⟨P', hP', hs', hd', hc', hν'⟩ := ih
      (fun w' D' h => hweak w' D' (List.mem_cons_of_mem _ h))
      (fun w' D' h => hW w' D' (List.mem_cons_of_mem _ h))
      (fun w' D' h => hA w' D' (List.mem_cons_of_mem _ h))
    obtain ⟨K, hK, hKD⟩ := hweak w D List.mem_cons_self
    obtain ⟨i0, hi0⟩ := List.mem_iff_get.1 (CNF.toPCRPoly_mem_toPCRPolys (R := R) hK)
    set p : MvPolynomial (Literal V) R := C w * Clause.toPCRPoly (D.filter fun l => l ∉ K) R with hp
    have hsingle := NS.IsProof.single_mul (φ.toPCRPolys R) i0 p
    rw [hi0] at hsingle
    have hmul : K.toPCRPoly R * p = C w * D.toPCRPoly R := by
      rw [hp, toPCRPoly_eq_mul hKD]
      ring
    have hP := hsingle.add hP'
    have hpmono : p = monomial (∑ l ∈ (D.filter fun l => l ∉ K).toFinset,
        Finsupp.single l.negate 1) w := by
      rw [hp, toPCRPoly_eq_monomial, C_mul_monomial, mul_one]
    refine ⟨fun i =>
      (Pi.single i0 p : Fin (φ.toPCRPolys R).length → MvPolynomial (Literal V) R) i + P' i,
      ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons]
      rw [← hmul]
      exact hP
    · refine (NS.size_add_le _ _ _).trans ?_
      rw [NS.size_single, hi0]
      have h1 := Clause.card_support_toPCRPoly_le (R := R) K
      have h2 : p.support.card ≤ 1 := by
        rw [hpmono]
        exact (Finset.card_le_card support_monomial_subset).trans (by simp)
      have := Nat.mul_le_mul h1 h2
      simp only [List.length_cons]
      omega
    · refine (NS.degree_add_le _ _ _).trans (max_le ((NS.degree_single_le _ i0 p).trans ?_) hd')
      rw [hi0]
      have h0 := Clause.totalDegree_toPCRPoly_le (R := R) K
      have h3 : p.totalDegree ≤ Clause.width (D.filter fun l => l ∉ K) := by
        rw [hp]
        total_degree [Clause.totalDegree_toPCRPoly_le]
      have h4 := width_eq_add hKD
      have h5 := hW w D List.mem_cons_self
      omega
    · intro i hi m
      simp only [AddMonoidAlgebra.coeff_add]
      refine A.add_mem ?_ (hc' i hi m)
      by_cases hii : i = i0
      · subst hii
        rw [Pi.single_eq_same, hpmono, coeff_monomial]
        split_ifs
        · exact hA w D List.mem_cons_self
        · exact A.zero_mem
      · rw [Pi.single_eq_of_ne hii]
        simp
    · intro ν h0 hadd
      refine (coeffCost_add_le h0 hadd
        (Pi.single i0 p : Fin (φ.toPCRPolys R).length → MvPolynomial (Literal V) R) P').trans ?_
      rw [coeffCost_single, List.map_cons, List.sum_cons]
      refine Nat.add_le_add ?_ (hν' ν h0 hadd)
      rw [hpmono]
      exact polyCost_monomial_le _ _

/-- **The complementarity part.** Multiplying the complementarity axioms `x_k + x̄_k - 1` by the
polynomials of tables `Q k` has a Nullstellensatz certificate from `φ.toPCRPolys R`, of size at
most three times the total sparsity and degree at most one more than the degree of the tables,
and with zero multipliers for the clause polynomials. -/
theorem exists_comp_certificate [Nontrivial R] (φ : CNF V) (Q : V → PartialAssignment V → R)
    {d : ℕ} (hd : ∀ k c, Q k c ≠ 0 → c.support.card ≤ d) :
    ∃ P : Fin (φ.toPCRPolys R).length → MvPolynomial (Literal V) R,
      NS.IsProof (φ.toPCRPolys R) P (∑ k, PCR.complementAxiom k * toPoly (Q k)) ∧
      NS.size (φ.toPCRPolys R) P ≤ 3 * ∑ k, sparsity (Q k) ∧
      NS.degree (φ.toPCRPolys R) P ≤ 1 + d ∧
      (∀ i, (∃ K ∈ φ, (φ.toPCRPolys R).get i = K.toPCRPoly R) → P i = 0) ∧
      ∀ (ν : R → ℕ), ν 0 = 0 → (∀ a b, ν (a + b) ≤ ν a + ν b) → ∀ {M : ℕ},
        (∀ k c, Q k c ≠ 0 → ν (Q k c) ≤ M) → coeffCost ν P ≤ M * ∑ k, sparsity (Q k) := by
  have hidx : ∀ k, ∃ i, (φ.toPCRPolys R).get i = PCR.complementAxiom k := fun k =>
    List.mem_iff_get.1 (CNF.axioms_subset_toPCRPolys φ (PCR.complementAxiom_mem_axioms k))
  choose idx hidx using hidx
  refine ⟨fun i => ∑ k,
      (Pi.single (idx k) (toPoly (Q k)) :
        Fin (φ.toPCRPolys R).length → MvPolynomial (Literal V) R) i, ?_, ?_, ?_, ?_, ?_⟩
  · refine NS.IsProof.sum (F := φ.toPCRPolys R) Finset.univ
      (P := fun k => Pi.single (idx k) (toPoly (Q k)))
      (q := fun k => PCR.complementAxiom k * toPoly (Q k)) fun k _ => ?_
    have := NS.IsProof.single_mul (φ.toPCRPolys R) (idx k) (toPoly (Q k))
    rwa [hidx k] at this
  · refine (NS.size_sum_le _ _ _).trans ?_
    calc ∑ k, NS.size (φ.toPCRPolys R) (Pi.single (idx k) (toPoly (Q k)))
        ≤ ∑ k, 3 * sparsity (Q k) := Finset.sum_le_sum fun k _ => by
          rw [NS.size_single, hidx k]
          exact Nat.mul_le_mul (PCR.card_support_complementAxiom_le k) (card_support_toPoly_le _)
      _ = 3 * ∑ k, sparsity (Q k) := by rw [Finset.mul_sum]
  · refine NS.degree_sum_le _ _ _ fun k _ => (NS.degree_single_le _ _ _).trans ?_
    rw [hidx k]
    have h1 := totalDegree_toPoly_le (Q := Q k) (d := d) fun c hc => hd k c hc
    have h2 := PCR.totalDegree_complementAxiom_le (R := R) k
    omega
  · rintro i ⟨K, -, hK⟩
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : i = idx k
    · exfalso
      subst hik
      exact complementAxiom_ne_toPCRPoly k K ((hidx k).symm.trans hK)
    · exact Pi.single_eq_of_ne hik _
  · intro ν h0 hadd M hM
    refine (coeffCost_sum_le h0 hadd Finset.univ fun k =>
      (Pi.single (idx k) (toPoly (Q k)) :
        Fin (φ.toPCRPolys R).length → MvPolynomial (Literal V) R)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [coeffCost_single]
    exact polyCost_toPoly_le h0 hadd (Q k) (hM k)

end Certificates

end Cslib.Logic.PL.Hitting
