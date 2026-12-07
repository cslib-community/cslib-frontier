/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.HittingLemmas

/-!
# Tests for pairwise algebraic independence and simplex-grid hitting lemmas

Concrete checks for `algebraicIndependent_pair_of_linearIndependent`,
`svGen_pair_algebraicIndependent`, `svGen_coord_transcendental`, `zTotalDegree`,
`exists_simplex_eval_ne_zero`, and `isHittingSet_svHittingSet_of_aeval_ne_zero`.
-/

public section

namespace CslibFrontierTests.SumROABPPit.HittingLemmas

open Cslib.Circuits.Arithmetic Cslib.Circuits.Arithmetic.SumROABPPit MvPolynomial

/-- Sample evaluation points `(0, 1) : Fin 2 → ℚ`. -/
def sampleAlpha (i : Fin 2) : ℚ := (i : ℚ)

theorem sampleAlpha_injective : Function.Injective sampleAlpha := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [sampleAlpha]

example : AlgebraicIndependent ℚ
    ![(X 1 : MvPolynomial (Fin 2) ℚ) * Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℚ)
        (1 : Polynomial ℚ) + C 1,
      (X 1 : MvPolynomial (Fin 2) ℚ) * Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℚ)
        (Polynomial.X : Polynomial ℚ) + C 2] := by
  refine algebraicIndependent_pair_of_linearIndependent ?_ 1 2
  rw [Fintype.linearIndependent_iff]; intro g hg
  have h0 := congrArg (fun p : Polynomial ℚ => p.coeff 0) hg
  have h1 := congrArg (fun p : Polynomial ℚ => p.coeff 1) hg
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.coeff_one,
    Polynomial.coeff_X, Polynomial.coeff_zero] at h0 h1
  norm_num at h0 h1
  intro k; fin_cases k
  · exact h0
  · exact h1

example : AlgebraicIndependent ℚ ![svGen sampleAlpha 1 0, svGen sampleAlpha 1 1] :=
  svGen_pair_algebraicIndependent (K := 1) (by omega) sampleAlpha_injective (by decide)

example : Polynomial.aeval (svGen sampleAlpha 1 0) (Polynomial.X : Polynomial ℚ) ≠ 0 :=
  svGen_coord_transcendental (K := 1) (by omega) sampleAlpha_injective 0 Polynomial.X_ne_zero

example : ∃ (a : Fin 1 → ℚ) (e : Fin 1 → ℕ), (∀ j, a j ∈ ({0} : Finset ℚ)) ∧
    e ∈ simplexFinset 1 1 ∧
    MvPolynomial.eval (Sum.elim a (fun j => (e j : ℚ)))
      (X (Sum.inr 0) : MvPolynomial (Fin 1 ⊕ Fin 1) ℚ) ≠ 0 := by
  refine exists_simplex_eval_ne_zero (E := ℚ) (K := 1) (D_y := 0) (D_z := 1)
    (X_ne_zero _) (fun j => by rw [MvPolynomial.degreeOf_X_of_ne (by simp)]) ?_ (by decide)
    (fun x _ y _ h => Nat.cast_injective h)
  refine Finset.sup_le fun m hm => ?_
  rw [mem_support_iff, MvPolynomial.coeff_X] at hm
  split_ifs at hm with heq
  · subst heq; simp
  · exact absurd rfl hm

example : IsHittingSet (svHittingSet sampleAlpha 1 1 ({0, 1} : Finset ℚ) Nat.cast)
    (MvPolynomial.map (algebraMap ℚ ℚ) '' {(X 0 : MvPolynomial (Fin 2) ℚ)}) := by
  refine isHittingSet_svHittingSet_of_aeval_ne_zero (K := 1) (D := 1) (by decide)
    (fun x _ y _ h => Nat.cast_injective h) (fun f hf => ?_) (fun f hf _ => ?_)
  · rcases hf with rfl; exact (MvPolynomial.totalDegree_X (0 : Fin 2)).le
  · rcases hf with rfl
    have hne : svGen sampleAlpha 1 0 ≠ 0 := by
      simpa only [Polynomial.aeval_X] using
        svGen_coord_transcendental (K := 1) (by omega) sampleAlpha_injective 0
          (Polynomial.X_ne_zero (R := ℚ))
    simpa only [Algebra.algebraMap_self, MvPolynomial.map_id, RingHom.id_apply, aeval_X] using hne

end CslibFrontierTests.SumROABPPit.HittingLemmas
