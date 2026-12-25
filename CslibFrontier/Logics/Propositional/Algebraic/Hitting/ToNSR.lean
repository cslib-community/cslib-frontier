/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/
module
-- upstream: candidate
public import CslibFrontier.Logics.Propositional.Algebraic.Hitting.Certificate
import CslibFrontier.Logics.Propositional.Algebraic.Hitting.Decomposition

/-!
# From weighted hitting refutations to Nullstellensatz refutations over twin variables

A weighted hitting refutation of `φ` with `s` terms and width `W` gives a Nullstellensatz refutation
from `φ.toPCRPolys R` (the clause polynomials, the complementarity axioms and the Boolean axioms) of
size at most `3 * (s + 1) ^ 2` and degree at most `(3 * W + 2) / 2`. The multipliers of the clause
polynomials have coefficients that are sums of the weights, so they lie in any subsemiring that
contains all the weights. This is the size, degree and positivity part of Corollary 3.2 of
[Braulov, Filmus, Smal][BraulovFilmusSmal2026]; the bound `s + 1` on the magnitude of each
coefficient, which the corollary also states, is not proved here.

The proof writes `1 - ∑ w_i · χ̂_{D_i}` as a table of coefficients on partial assignments
(`Cslib.Logic.PL.Hitting.termTable`) that vanishes at every valid assignment, applies the splitting
lemma `Cslib.Logic.PL.Hitting.exists_dual_decomposition` to express it through the complementarity
axioms, and writes each `w_i · χ̂_{D_i}` as a multiple of the clause polynomial of the input clause
that `D_i` weakens (`Cslib.Logic.PL.Hitting.exists_clause_certificate`).

## Main results

* `Cslib.Logic.PL.Hitting.exists_nsr_of_isWeightedRefutation`: a weighted hitting refutation gives
  a Nullstellensatz refutation over twin variables with explicit size and degree (a step of
  Corollary 3.2).
* `Cslib.Logic.PL.Hitting.exists_nsr_cost_of_isWeightedRefutation`: the same with a bound on the
  cost of the coefficients for every subadditive cost (unary, binary or monomial-count size).

## References

* [G. Braulov, Y. Filmus, A. V. Smal, *Hitting is Nullstellensatz in disguise*,
  arXiv:2612.37676, Corollary 3.2][BraulovFilmusSmal2026]
-/

public section

namespace Cslib.Logic.PL.Hitting

open MvPolynomial Cslib.BitString CNF.Sparsification

section

variable {V : Type*} [DecidableEq V]

/-- Dropping the terms whose clause is a tautology does not change the weighted number of
falsified terms, since a tautology is never falsified. -/
private theorem weightSum_filter {R : Type*} [AddMonoid R] (L : List (R × Clause V))
    (σ : V → Bool) :
    weightSum (L.filter fun ⟨_, D⟩ => !Clause.isTautology D) σ = weightSum L σ := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    obtain ⟨w, D⟩ := t
    cases hD : Clause.isTautology D
    · simp only [weightSum, List.filter_cons, hD, Bool.not_false, ↓reduceIte, List.map_cons,
        List.sum_cons] at ih ⊢
      rw [ih]
    · have := eval_eq_true_of_isTautology hD σ
      simp only [weightSum, List.filter_cons, hD, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons, this, zero_add] at ih ⊢
      exact ih

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommRing R] [Nontrivial R]

/-- The size, degree and positivity parts of **Corollary 3.2** of
[Braulov, Filmus, Smal][BraulovFilmusSmal2026], with a bound on the cost of the coefficients in
place of the bound `s + 1` on their magnitude: a step of that corollary.

A weighted hitting refutation of `φ` over `R` with `s` terms, each of width at most
`W`, gives a Nullstellensatz refutation over twin variables of size at most `3 * (s + 1) ^ 2` and
of degree at most `(3 * W + 2) / 2`. If all weights lie in a subsemiring `A` of `R`, the
multipliers of the clause polynomials have all coefficients in `A`.

For a subadditive cost `ν` of coefficients with `ν 0 = 0`, the `ν`-cost of the multipliers is at
most the `ν`-cost of the weights plus `M * (s + 1) ^ 2`, where `M` bounds `ν` on the elements of a
seminorm `μ` at most `μ 1` plus the sum of the `μ` of the weights. With `R = ℤ`, `μ = ν = |·|` this
is the unary size, with `μ = |·|` and `ν` a bit length the binary size, and over a finite field
with `ν` the indicator of nonzero elements (and `μ = 0`) the number of monomials. -/
theorem exists_nsr_cost_of_isWeightedRefutation {φ : CNF V} {L : List (R × Clause V)}
    (hL : IsWeightedRefutation φ L) {W : ℕ} (hW : ∀ w D, (w, D) ∈ L → D.width ≤ W)
    (A : Subsemiring R) (hA : ∀ w D, (w, D) ∈ L → w ∈ A) (μ : AddGroupSeminorm R)
    (ν : R → ℕ) (h0 : ν 0 = 0) (hadd : ∀ a b, ν (a + b) ≤ ν a + ν b) {M : ℕ}
    (hM : ∀ x, μ x ≤ μ 1 + (L.map fun ⟨w, _⟩ => μ w).sum → ν x ≤ M) :
    ∃ P : Fin (φ.toPCRPolys R).length → MvPolynomial (Literal V) R,
      NS.IsProof (φ.toPCRPolys R) P 1 ∧ NS.size (φ.toPCRPolys R) P ≤ 3 * (L.length + 1) ^ 2 ∧
      2 * NS.degree (φ.toPCRPolys R) P ≤ 3 * W + 2 ∧
      (∀ i, (∃ K ∈ φ, (φ.toPCRPolys R).get i = K.toPCRPoly R) → ∀ m, (P i).coeff m ∈ A) ∧
      coeffCost ν P ≤ (L.map fun ⟨w, _⟩ => ν w).sum + M * (L.length + 1) ^ 2 := by
  obtain ⟨L', hL'⟩ : ∃ L', L' = L.filter fun ⟨_, D⟩ => !Clause.isTautology D := ⟨_, rfl⟩
  have hmem : ∀ w D, (w, D) ∈ L' → (w, D) ∈ L ∧ Clause.isTautology D = false := by
    intro w D h
    simpa [hL'] using h
  have hlen : L'.length ≤ L.length := hL' ▸ List.length_filter_le _ _
  have hws : ∀ σ, weightSum L' σ = 1 := fun σ => by
    rw [hL', weightSum_filter]
    exact hL.weightSum_eq_one σ
  have hnt : ∀ w D, (w, D) ∈ L' → Clause.isTautology D = false := fun w D h => (hmem w D h).2
  obtain ⟨P0, hP0⟩ : ∃ P0 : PartialAssignment V → R,
      P0 = Pi.single PartialAssignment.empty 1 - termTable L' := ⟨_, rfl⟩
  have hvan : Vanishes P0 := fun σ => by
    rw [hP0, val_sub, val_single, val_termTable hnt, hws]
    simp
  have hdeg0 : ∀ c, P0 c ≠ 0 → c.support.card ≤ W := by
    intro c hc
    by_cases hce : c = PartialAssignment.empty
    · simp [hce]
    · rw [hP0, Pi.sub_apply, Pi.single_eq_of_ne hce, zero_sub, neg_ne_zero] at hc
      obtain ⟨w, D, hmemD, rfl⟩ := ne_zero_termTable hc
      rw [card_support_cubeOf (hnt w D hmemD)]
      exact hW w D (hmem w D hmemD).1
  have hsp0 : sparsity P0 ≤ L.length + 1 := by
    have h1 := sparsity_sub_le (Pi.single PartialAssignment.empty 1 : PartialAssignment V → R)
      (termTable L')
    have h2 := sparsity_single_le (PartialAssignment.empty : PartialAssignment V) (1 : R)
    have h3 := sparsity_termTable_le (L := L')
    rw [hP0]
    omega
  obtain ⟨Q, hid, -, hspQ, hdegQ, hnuQ⟩ := exists_dual_decomposition (S := Finset.univ) (P := P0)
    (d := W) (fun c _ v hv => absurd (Finset.mem_univ v) hv) hvan hdeg0
  have hid' : toPoly P0 = 1 - (L'.map fun ⟨w, D⟩ => C w * D.toPCRPoly R).sum := by
    rw [hP0, toPoly_sub, toPoly_single, toPoly_termTable hnt]
    simp [cubePoly]
  have hl1 : l1 μ P0 ≤ μ 1 + (L.map fun ⟨w, _⟩ => μ w).sum := by
    rw [hP0]
    refine (l1_sub_le μ _ _).trans (add_le_add (l1_single_le μ _ _) ?_)
    refine (l1_termTable_le μ L').trans ?_
    rw [hL']
    exact List.Sublist.sum_le_sum (List.Sublist.map _ List.filter_sublist) fun a ha => by
      obtain ⟨⟨w, D⟩, -, rfl⟩ := List.mem_map.1 ha
      exact apply_nonneg μ w
  have hQM : ∀ k c, Q k c ≠ 0 → ν (Q k c) ≤ M := fun k c _ =>
    hM _ ((hnuQ μ k (Finset.mem_univ k) c).trans hl1)
  obtain ⟨P1, hP1, hs1, hd1, hc1, hν1⟩ := exists_clause_certificate φ A L'
    (fun w D h => hL.weakens w D (hmem w D h).1) (fun w D h => hW w D (hmem w D h).1)
    (fun w D h => hA w D (hmem w D h).1)
  obtain ⟨P2, hP2, hs2, hd2, hc2, hν2⟩ := exists_comp_certificate φ Q (d := 3 * W / 2)
    (fun k c hc => by have := hdegQ k (Finset.mem_univ k) c hc; omega)
  have hsum : (L'.map fun ⟨w, D⟩ => C w * D.toPCRPoly R).sum +
      ∑ k, PCR.complementAxiom k * toPoly (Q k) = 1 := by
    have e : ∑ k, PCR.complementAxiom k * toPoly (Q k) =
        ∑ k, toPoly (Q k) * (X (k, true) + X (k, false) - 1) :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [e, ← hid, hid']
    ring
  have hspm : ∑ k, sparsity (Q k) + (L.length + 1) ≤ (L.length + 1) ^ 2 := by
    nlinarith [Nat.zero_le (sparsity P0)]
  refine ⟨fun i => P1 i + P2 i, ?_, ?_, ?_, ?_, ?_⟩
  · have := hP1.add hP2
    rwa [hsum] at this
  · refine (NS.size_add_le _ _ _).trans ?_
    generalize (L.length + 1) ^ 2 = t at hspm ⊢
    omega
  · have h := NS.degree_add_le (φ.toPCRPolys R) P1 P2
    have h2 : NS.degree (φ.toPCRPolys R) (fun i => P1 i + P2 i) ≤ 1 + 3 * W / 2 :=
      h.trans (max_le (hd1.trans (by omega)) hd2)
    omega
  · intro i hi m
    change (P1 i + P2 i).coeff m ∈ A
    rw [hc2 i hi, add_zero]
    exact hc1 i hi m
  · refine (coeffCost_add_le h0 hadd P1 P2).trans (Nat.add_le_add ?_ ?_)
    · refine (hν1 ν h0 hadd).trans ?_
      rw [hL']
      exact List.Sublist.sum_le_sum (List.Sublist.map _ List.filter_sublist)
        fun a _ => Nat.zero_le a
    · exact (hν2 ν h0 hadd hQM).trans
        (Nat.mul_le_mul_left M ((Nat.le_add_right _ _).trans hspm))

/-- The size, degree and positivity parts of **Corollary 3.2** of
[Braulov, Filmus, Smal][BraulovFilmusSmal2026], for weighted hitting refutations: this is a step of
that corollary, which also bounds the magnitude of each coefficient by `s + 1` (not proved here;
`Cslib.Logic.PL.Hitting.exists_nsr_cost_of_isWeightedRefutation` bounds the cost of the
coefficients instead).

A weighted hitting refutation of `φ` over `R` with `s` terms, each of width at most `W`, gives a
Nullstellensatz refutation over twin variables of size at most `3 * (s + 1) ^ 2` and of degree at
most `(3 * W + 2) / 2`. If all weights lie in a subsemiring `A` of `R`, the multipliers of the
clause polynomials have all coefficients in `A`. -/
theorem exists_nsr_of_isWeightedRefutation {φ : CNF V} {L : List (R × Clause V)}
    (hL : IsWeightedRefutation φ L) {W : ℕ} (hW : ∀ w D, (w, D) ∈ L → D.width ≤ W)
    (A : Subsemiring R) (hA : ∀ w D, (w, D) ∈ L → w ∈ A) :
    ∃ P : Fin (φ.toPCRPolys R).length → MvPolynomial (Literal V) R,
      NS.IsProof (φ.toPCRPolys R) P 1 ∧ NS.size (φ.toPCRPolys R) P ≤ 3 * (L.length + 1) ^ 2 ∧
      2 * NS.degree (φ.toPCRPolys R) P ≤ 3 * W + 2 ∧
      ∀ i, (∃ K ∈ φ, (φ.toPCRPolys R).get i = K.toPCRPoly R) → ∀ m, (P i).coeff m ∈ A := by
  obtain ⟨P, h1, h2, h3, h4, -⟩ := exists_nsr_cost_of_isWeightedRefutation hL hW A hA
    (0 : AddGroupSeminorm R) (fun _ => 0) rfl (fun _ _ => Nat.zero_le _) (M := 0)
    fun _ _ => le_rfl
  exact ⟨P, h1, h2, h3, h4⟩

end

end Cslib.Logic.PL.Hitting
