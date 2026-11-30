/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.SparseCompleteness.Clauses

/-!
# Sparse completeness projections

[OpenAI, Lemma 3.4][OpenAI2026HamiltonianPermanent] projects the Hamiltonian cycle polynomial onto
the value of every weighted Boolean verifier, at an order linear in its size and with each variable
on a single arc. This file proves that projection for Boolean circuits of fan-in two
(`Cslib.Circuits.Circuit.exists_hamiltonianCycleSum_labels`): encode the circuit by exactly-one
clauses (`Cslib.Circuits.SparseCompleteness.Encoding.formula`) and lay the clauses out on the graph
of the paper (`Cslib.Circuits.SparseCompleteness.Spec.matrix`), whose Hamiltonian cycle sum is the
value of the clauses (`Cslib.Circuits.SparseCompleteness.Spec.hamiltonianCycleSum_matrix`). The
weights are left symbolic, in any commutative semiring, and each labels one arc. The lemma's degree
bound and its permanent part are not proved here.

## Main results

* `Cslib.Circuits.Circuit.exists_hamiltonianCycleSum_labels`: arc labels of order at most
  `148 (s + G + L + 1)` with the weighted sum of the circuit as Hamiltonian cycle sum.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Lemma 3.4][OpenAI2026HamiltonianPermanent]
-/

public section

universe u

namespace Cslib.Circuits

open Finset SparseCompleteness

/-- **Sparse completeness projections** [OpenAI, Lemma 3.4][OpenAI2026HamiltonianPermanent]. For
every Boolean circuit of fan-in two on `G` guesses, with `s` gates, whose output `0` accepts and
whose outputs `1, …, L` are weighted, there are arc labels of order at most `148 (s + G + L + 1)`
— a weight `j`, the constant `1` or the constant `0` on each arc, each weight on exactly one arc —
whose Hamiltonian cycle sum, for every choice of the weights in every commutative semiring, is the
sum over the accepted guesses of the product of the weights of the true outputs. -/
theorem Circuit.exists_hamiltonianCycleSum_labels {G L : ℕ}
    (C : Circuit (fullSignature 2 Bool) G (L + 1)) :
    ∃ m ≤ 148 * (C.size + G + L + 1), ∃ lab : Fin m → Fin m → Fin L ⊕ Bool,
      (∀ p q p' q' j, lab p q = .inl j → lab p' q' = .inl j → p = p' ∧ q = q') ∧
      ∀ (R : Type u) [CommSemiring R] (w : Fin L → R),
        (Matrix.of fun p q =>
            Sum.elim w (fun e => if e then 1 else 0) (lab p q)).hamiltonianCycleSum =
          ∑ g, if C.eval fullInterpretation g 0 then
            ∏ j, (if C.eval fullInterpretation g j.succ then w j else 1) else 0 := by
  classical
  set Φ := Encoding.formula C
  set S := Φ.toSpec
  let e := Fintype.equivFin S.Vtx
  refine ⟨Fintype.card S.Vtx, Encoding.card_vtx_le C,
    fun p q => Spec.arcLabel (e.symm p) (e.symm q), ?_, fun R _ w => ?_⟩
  · intro p q p' q' j h h'
    obtain ⟨x, t, hi, ha, hb⟩ := Spec.arcLabel_eq_inl h
    obtain ⟨x', t', hi', ha', hb'⟩ := Spec.arcLabel_eq_inl h'
    have h1 := Φ.eq_of_item_eq_weight (p := ⟨x, t⟩) hi
    have h2 := Φ.eq_of_item_eq_weight (p := ⟨x', t'⟩) hi'
    have h12 : (⟨x, t⟩ : S.Occ) = ⟨x', t'⟩ := h1.trans h2.symm
    cases h12
    exact ⟨e.symm.injective (ha.trans ha'.symm), e.symm.injective (hb.trans hb'.symm)⟩
  · have hM : (Matrix.of fun p q => Sum.elim w (fun e => if e then (1 : R) else 0)
        (Spec.arcLabel (e.symm p) (e.symm q))) = (S.matrix w).submatrix e.symm e.symm := by
      ext p q
      exact (Spec.matrix_eq_arcLabel (S := S) w _ _).symm
    rw [hM, Matrix.hamiltonianCycleSum_submatrix_equiv]
    exact (Spec.hamiltonianCycleSum_matrix (S := S) w).trans
      ((Formula.value_toSpec Φ w).trans (Encoding.value_formula C w))

end Cslib.Circuits
