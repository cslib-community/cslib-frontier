/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test)

import CslibFrontier.Logics.Propositional.Algebraic.IPS
import Mathlib.Data.Rat.Init

/-!
# Client tests for the Ideal Proof System (`IPS`)

Exercises the public surface of `CslibFrontier.Logics.Propositional.Algebraic.IPS` from a strict
`module` client using ordinary `import` (zero `import all`, zero `native_decide`):

* Concrete `IPS` algebraic circuit refutations over `ℤ` (a non-field commutative ring) under both
  the single-variable Boolean encoding (`CNF.not_satisfiable_of_ips`) and the twin-variable PCR
  encoding (`CNF.not_satisfiable_of_ips_pcr`).
* Negative soundness witness: `[X 0]` over `ℤ` has a common zero (`x ↦ 0`), so no `IPS` refutation
  exists in any size (`IPS.RefutableInSize.not_exists_common_zero`).
* Boundary witness for `IPS.exists_isProof_of_ns` where `F` includes a zero input polynomial paired
  with a high-degree nonzero multiplier `X 0 ^ 5`, plus field completeness over `ℚ`
  (`CNF.exists_ips_refutableInSize_iff`).
-/

-- Regression tests intentionally export no declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.Logics.Propositional.Algebraic.IPS

open Cslib.Circuits Cslib.Circuits.Arithmetic Cslib.Logic.PL
open Cslib.Logic.PL.Algebraic MvPolynomial

private def unsatCNF1 : CNF (Fin 1) := [[(0, true)], [(0, false)]]

/-- Helper: if two axioms in `F` sum to `1`, `X (Sum.inr i0) + X (Sum.inr i1)` gives a size-`3`,
degree-`1` `IPS` refutation of `F`. -/
private theorem ips_refute_sum_two {V R : Type*} [CommSemiring R]
    (F : List (MvPolynomial V R)) (i0 i1 : Fin F.length) (hsum : F.get i0 + F.get i1 = 1) :
    IPS.RefutableInSizeAndDegree F 3 1 := by
  have c0 : ComputedWithin (X (Sum.inr i0) : MvPolynomial (V ⊕ Fin F.length) R) 1 :=
    computedWithin_X (Sum.inr i0)
  have c1 : ComputedWithin (X (Sum.inr i1) : MvPolynomial (V ⊕ Fin F.length) R) 1 :=
    computedWithin_X (Sum.inr i1)
  obtain ⟨C, hCpoly, hCsize⟩ :=
    (IPS.exists_certificate_iff_computedWithin (X (Sum.inr i0) + X (Sum.inr i1)) 3).2 (c0.add c1)
  have hRef : IPS.IsRefutation F C := by
    refine ⟨?_, ?_⟩
    · rw [hCpoly, IPS.substZero, map_add, aeval_X, aeval_X, Sum.elim_inr, Sum.elim_inr,
        Pi.zero_apply, Pi.zero_apply, add_zero]
    · rw [hCpoly, IPS.substAxioms, map_add, aeval_X, aeval_X, Sum.elim_inr, Sum.elim_inr]
      exact hsum
  have hdeg : C.degree ≤ 1 := by
    unfold IPS.Certificate.degree
    rw [hCpoly]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · change (monomial (Finsupp.single (Sum.inr i0) 1) (1 : R)).totalDegree ≤ 1
      exact (totalDegree_monomial_le _ _).trans_eq (Finsupp.sum_single_index rfl)
    · change (monomial (Finsupp.single (Sum.inr i1) 1) (1 : R)).totalDegree ≤ 1
      exact (totalDegree_monomial_le _ _).trans_eq (Finsupp.sum_single_index rfl)
  exact ⟨C, hRef, hCsize, hdeg⟩

/-- Concrete Boolean-encoding `IPS` refutation over `ℤ` certifying `¬ unsatCNF1.Satisfiable`. -/
example : IPS.RefutableInSizeAndDegree
    (unsatCNF1.toBoolPolys ℤ ++ boolAxioms (Fin 1) ℤ) 3 1 ∧ ¬ unsatCNF1.Satisfiable := by
  have hlist : unsatCNF1.toBoolPolys ℤ ++ boolAxioms (Fin 1) ℤ =
      ((1 - X (0 : Fin 1)) * 1) :: ((1 - (1 - X 0)) * 1) :: boolAxioms (Fin 1) ℤ := by
    simp only [unsatCNF1, CNF.toBoolPolys, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, Clause.toBoolPoly_cons, Clause.toBoolPoly_nil, Literal.truthPoly,
      Bool.false_eq_true, ↓reduceIte]
  have hRSD : IPS.RefutableInSizeAndDegree
      (unsatCNF1.toBoolPolys ℤ ++ boolAxioms (Fin 1) ℤ) 3 1 := by
    rw [hlist]
    refine ips_refute_sum_two _ ⟨0, Nat.zero_lt_succ _⟩
      ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩ ?_
    dsimp only [List.get]
    rw [mul_one, mul_one, sub_sub_cancel, sub_add_cancel]
  exact ⟨hRSD, CNF.not_satisfiable_of_ips hRSD.refutableInSize⟩

/-- Helper: if three axioms in `F` satisfy `(F.get i0 + F.get i1) + (-1) * F.get i2 = 1`,
`(X (Sum.inr i0) + X (Sum.inr i1)) + C (-1) * X (Sum.inr i2)` gives a size-`7` `IPS` refutation. -/
private theorem ips_refute_three {V R : Type*} [CommRing R]
    (F : List (MvPolynomial V R)) (i0 i1 i2 : Fin F.length)
    (hcomb : (F.get i0 + F.get i1) + (-1) * F.get i2 = 1) :
    IPS.RefutableInSize F 7 := by
  have c0 : ComputedWithin (X (Sum.inr i0) : MvPolynomial (V ⊕ Fin F.length) R) 1 :=
    computedWithin_X (Sum.inr i0)
  have c1 : ComputedWithin (X (Sum.inr i1) : MvPolynomial (V ⊕ Fin F.length) R) 1 :=
    computedWithin_X (Sum.inr i1)
  have c2 : ComputedWithin (X (Sum.inr i2) : MvPolynomial (V ⊕ Fin F.length) R) 1 :=
    computedWithin_X (Sum.inr i2)
  have cm1 : ComputedWithin (C (-1 : R) : MvPolynomial (V ⊕ Fin F.length) R) 1 :=
    computedWithin_C (-1 : R)
  obtain ⟨C, hCpoly, hCsize⟩ :=
    (IPS.exists_certificate_iff_computedWithin
      ((X (Sum.inr i0) + X (Sum.inr i1)) + C (-1 : R) * X (Sum.inr i2)) 7).2
      ((c0.add c1).add (cm1.mul c2))
  have hRef : IPS.IsRefutation F C := by
    refine ⟨?_, ?_⟩
    · rw [hCpoly, IPS.substZero, map_add, map_add, map_mul, aeval_C, aeval_X, aeval_X, aeval_X,
        Sum.elim_inr, Sum.elim_inr, Sum.elim_inr, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply,
        mul_zero, add_zero, add_zero]
    · rw [hCpoly, IPS.substAxioms, map_add, map_add, map_mul, aeval_C, aeval_X, aeval_X, aeval_X,
        Sum.elim_inr, Sum.elim_inr, Sum.elim_inr, algebraMap_eq, C_neg, C_1]
      exact hcomb
  exact ⟨C, hRef, hCsize⟩

/-- Concrete twin-variable PCR-encoding `IPS` refutation over `ℤ`. -/
example : ¬ unsatCNF1.Satisfiable := by
  have huniv : (Finset.univ : Finset (Fin 1)).toList = [0] := by
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.toList_singleton]
  have hlist : unsatCNF1.toPCRPolys ℤ =
      X ((0 : Fin 1), false) :: X (0, true) :: PCR.complementAxiom 0 ::
        boolAxioms (Literal (Fin 1)) ℤ := by
    simp only [unsatCNF1, CNF.toPCRPolys, PCR.axioms, huniv, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append]
    simp [Clause.toPCRPoly, Std.Sat.Literal.negate]
  refine CNF.not_satisfiable_of_ips_pcr (R := ℤ) (s := 7) ?_
  rw [hlist]
  refine ips_refute_three _ ⟨0, Nat.zero_lt_succ _⟩
    ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
    ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))⟩ ?_
  dsimp only [List.get]
  unfold PCR.complementAxiom
  rw [neg_one_mul, neg_sub, add_comm (X (0, false)) (X (0, true)), add_sub_cancel]

/-- Negative soundness witness: `[X 0]` over `ℤ` has a common zero, so no `IPS` refutation exists
in any size. -/
example (s : ℕ) : ¬ IPS.RefutableInSize ([X (0 : Fin 1)] : List (MvPolynomial (Fin 1) ℤ)) s :=
  fun h => h.not_exists_common_zero ⟨fun _ => 0, by simp⟩

/-- Boundary test for `IPS.exists_isProof_of_ns`: `F` contains `0` paired with a high-degree
multiplier `X 0 ^ 5` (`0 * X 0 ^ 5 + X 0 * (-1) + (X 0 + 1) * 1 = 1`), exercising zero-input
filtering, plus field completeness over `ℚ`. -/
example :
    (∃ C : IPS.Certificate (Fin 1) ℤ 3,
      IPS.IsRefutation [0, X 0, X 0 + 1] C ∧
      ¬ ∃ x : Fin 1 → ℤ, ∀ f ∈ ([0, X 0, X 0 + 1] : List (MvPolynomial (Fin 1) ℤ)),
        MvPolynomial.eval x f = 0) ∧
    (∃ s, IPS.RefutableInSize (unsatCNF1.toBoolPolys ℚ ++ boolAxioms (Fin 1) ℚ) s) := by
  let F : List (MvPolynomial (Fin 1) ℤ) := [0, X 0, X 0 + 1]
  let P : Fin F.length → MvPolynomial (Fin 1) ℤ := ![X 0 ^ 5, -1, 1]
  have hNS : NS.IsProof F P 1 := by
    change ∑ i : Fin 3, F.get i * P i = 1
    rw [Fin.sum_univ_three]
    change (0 : MvPolynomial (Fin 1) ℤ) * X 0 ^ 5 + X 0 * (-1) + (X 0 + 1) * 1 = 1
    rw [zero_mul, zero_add, mul_neg_one, mul_one, neg_add_cancel_left]
  obtain ⟨C, hC, -, -⟩ := IPS.exists_isProof_of_ns hNS
  refine ⟨⟨C, hC, IPS.IsRefutation.not_exists_common_zero hC⟩,
    CNF.exists_ips_refutableInSize_iff.2 fun ⟨σ, hσ⟩ => ?_⟩
  simp only [unsatCNF1, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_mk, Bool.or_false, Bool.and_true] at hσ
  cases σ 0 <;> simp at hσ

end CslibFrontierTests.Logics.Propositional.Algebraic.IPS
