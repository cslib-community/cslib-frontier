/-
Copyright (c) 2026 Samuel Schlesinger, Swarat Chaudhuri, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Swarat Chaudhuri, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Algebraic.IPS
import CslibFrontier.Logics.Propositional.Algebraic.IPS.ExtendedFrege
import CslibFrontier.Logics.Propositional.Algebraic.IPS.PolynomialCalculus
import CslibFrontier.Logics.Propositional.Algebraic.IPS.Syzygy
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! # Tests for the Ideal Proof System (IPS), simulations, and syzygies -/

set_option linter.privateModule false

/-! ## Logics/Propositional/Algebraic/IPS.lean -/

section
-- Regression tests intentionally export no declarations.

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
end

/-! ## Logics/Propositional/Algebraic/IPS/ExtendedFrege.lean -/

section
-- Regression tests intentionally export no declarations.

namespace CslibFrontierTests.Logics.Propositional.Algebraic.IPS.ExtendedFrege

open Cslib.Logic.PL Cslib.Logic.PL.Algebraic Frege.Formula

/-! ### 1. Explicit `EF` refutation with `ext`, `ax`, `mp`, `hyp` over `ℤ` and `ZMod 2` -/

private def unitUnsatCNF : CNF (Fin 2) := [[(0, true)], [(0, false)]]

private theorem ef_refutation_unitUnsat :
    ∃ s, EF.RefutableInSize (unitUnsatCNF.map Clause.toFormula) s := by
  let Γ := unitUnsatCNF.map Clause.toFormula
  let v0 : Frege.Formula (Fin 2) := var 0
  let v1 : Frege.Formula (Fin 2) := var 1
  let hpos : Frege.Formula (Fin 2) := imp (Proposition.neg v0) ⊥
  let hneg : Frege.Formula (Fin 2) := imp v0 ⊥
  let extLine : Frege.Formula (Fin 2) := Frege.Formula.iff v1 (.and v0 v0)
  let dneLine : Frege.Formula (Fin 2) := imp (Proposition.neg (Proposition.neg v0)) v0
  have h1 : EF.IsProof Γ ⊥ [hpos] :=
    EF.IsProof.nil.hyp (List.mem_map.2 ⟨[(0, true)], by simp [unitUnsatCNF], rfl⟩)
  have h2 : EF.IsProof Γ ⊥ [hneg, hpos] :=
    h1.hyp (List.mem_map.2 ⟨[(0, false)], by simp [unitUnsatCNF], rfl⟩)
  have h3 : EF.IsProof Γ ⊥ [extLine, hneg, hpos] :=
    h2.ext (v := (1 : Fin 2)) (ψ := .and v0 v0)
      (by simp [v0, Proposition.atoms])
      (by
        intro γ hγ
        simp only [Γ, unitUnsatCNF, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hγ
        rcases hγ with rfl | rfl <;>
          simp [Clause.toFormula, Frege.Formula.imps, Literal.negFormula, var, Proposition.atoms])
      (by simp [Proposition.atoms])
      (by
        intro χ hχ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
        rcases hχ with rfl | rfl <;>
          simp [hneg, hpos, v0, Proposition.atoms])
  have h4 : EF.IsProof Γ ⊥ [dneLine, extLine, hneg, hpos] :=
    h3.ax (Frege.IsAxiom.dne v0)
  have h5 : EF.IsProof Γ ⊥ [v0, dneLine, extLine, hneg, hpos] :=
    h4.mp (ψ := hpos) (by simp) (by simp [dneLine, hpos, Proposition.neg])
  have h6 : EF.IsProof Γ ⊥ [⊥, v0, dneLine, extLine, hneg, hpos] :=
    h5.mp (ψ := v0) (by simp) (by simp [hneg])
  exact ⟨Frege.proofSize _, _, h6, List.mem_cons_self, le_rfl⟩

example :
    (∃ s, IPS.RefutableInLinearSize (unitUnsatCNF.toBoolPolys ℤ ++ boolAxioms (Fin 2) ℤ) s) ∧
    ¬ unitUnsatCNF.Satisfiable := by
  obtain ⟨s, hs⟩ := ef_refutation_unitUnsat
  have hnd : ∀ c ∈ unitUnsatCNF, c.Nodup := by
    intro c hc
    simp only [unitUnsatCNF, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp
  have hips := CNF.ips_refutableInLinearSize_of_ef_of_nodup (R := ℤ) hnd hs
  exact ⟨⟨23 * s, hips⟩, CNF.not_satisfiable_of_ips hips.refutableInSize⟩

example :
    ∃ s, IPS.RefutableInLinearSize
      (unitUnsatCNF.toBoolPolys (ZMod 2) ++ boolAxioms (Fin 2) (ZMod 2)) s := by
  obtain ⟨s, hs⟩ := ef_refutation_unitUnsat
  exact ⟨_, CNF.ips_refutableInLinearSize_of_ef hs⟩

example :
    ∃ s d, IPS.RefutableInLinearSizeAndDegree
      (unitUnsatCNF.toBoolPolys ℤ ++ boolAxioms (Fin 2) ℤ) s d := by
  let Γ := unitUnsatCNF.map Clause.toFormula
  let v0 : Frege.Formula (Fin 2) := var 0
  let hpos : Frege.Formula (Fin 2) := imp (Proposition.neg v0) ⊥
  let hneg : Frege.Formula (Fin 2) := imp v0 ⊥
  let dneLine : Frege.Formula (Fin 2) := imp (Proposition.neg (Proposition.neg v0)) v0
  have h1 : Frege.IsProof Γ [hpos] :=
    Frege.IsProof.nil.hyp (List.mem_map.2 ⟨[(0, true)], by simp [unitUnsatCNF], rfl⟩)
  have h2 : Frege.IsProof Γ [hneg, hpos] :=
    h1.hyp (List.mem_map.2 ⟨[(0, false)], by simp [unitUnsatCNF], rfl⟩)
  have h3 : Frege.IsProof Γ [dneLine, hneg, hpos] := h2.ax (Frege.IsAxiom.dne v0)
  have h4 : Frege.IsProof Γ [v0, dneLine, hneg, hpos] :=
    h3.mp (φ := hpos) (by simp) (by simp [dneLine, hpos, Proposition.neg])
  have h5 : Frege.IsProof Γ [⊥, v0, dneLine, hneg, hpos] :=
    h4.mp (φ := v0) (by simp) (by simp [hneg])
  have hnd : ∀ c ∈ unitUnsatCNF, c.Nodup := by
    intro c hc
    simp only [unitUnsatCNF, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp
  exact ⟨_, _, CNF.ips_refutableInLinearSizeAndDegree_of_frege_of_nodup hnd h5 List.mem_cons_self⟩

/-! ### 2. Duplicate-literal CNF refutation over `ℤ` and `ZMod 2` -/

private def dupUnsatCNF : CNF (Fin 1) := [[(0, true), (0, true)], [(0, false)]]

private theorem frege_refutation_dupUnsat :
    ∃ L, Frege.IsProof (dupUnsatCNF.map Clause.toFormula) L ∧ (⊥ : Frege.Formula (Fin 1)) ∈ L := by
  let Γ := dupUnsatCNF.map Clause.toFormula
  let v0 : Frege.Formula (Fin 1) := var 0
  let hpos : Frege.Formula (Fin 1) := imp (Proposition.neg v0) ⊥
  let hneg : Frege.Formula (Fin 1) := imp v0 ⊥
  let dneLine : Frege.Formula (Fin 1) := imp (Proposition.neg (Proposition.neg v0)) v0
  have h1 : Frege.IsProof Γ [hpos] :=
    Frege.IsProof.nil.hyp
      (List.mem_map.2 ⟨[(0, true), (0, true)], by simp [dupUnsatCNF], by decide⟩)
  have h2 : Frege.IsProof Γ [hneg, hpos] :=
    h1.hyp (List.mem_map.2 ⟨[(0, false)], by simp [dupUnsatCNF], rfl⟩)
  have h3 : Frege.IsProof Γ [dneLine, hneg, hpos] :=
    h2.ax (Frege.IsAxiom.dne v0)
  have h4 : Frege.IsProof Γ [v0, dneLine, hneg, hpos] :=
    h3.mp (φ := hpos) (by simp) (by simp [dneLine, hpos, Proposition.neg])
  have h5 : Frege.IsProof Γ [⊥, v0, dneLine, hneg, hpos] :=
    h4.mp (φ := v0) (by simp) (by simp [hneg])
  exact ⟨_, h5, List.mem_cons_self⟩

example :
    ∃ s d, IPS.RefutableInLinearSizeAndDegree
      (dupUnsatCNF.toBoolPolys ℤ ++ boolAxioms (Fin 1) ℤ) s d := by
  obtain ⟨L, hL, hbot⟩ := frege_refutation_dupUnsat
  exact ⟨_, _, CNF.ips_refutableInLinearSizeAndDegree_of_frege hL hbot⟩

example :
    ∃ s, IPS.RefutableInLinearSize
      (dupUnsatCNF.toBoolPolys (ZMod 2) ++ boolAxioms (Fin 1) (ZMod 2)) s := by
  obtain ⟨L, hL, hbot⟩ := frege_refutation_dupUnsat
  exact ⟨_, CNF.ips_refutableInLinearSize_of_ef ⟨L, hL.toEF ⊥, hbot, le_rfl⟩⟩

/-! ### 3. Concrete proposition arithmetization and duplicate-clause witnesses -/

example :
    MvPolynomial.eval (Cslib.BitString.bitPoint (fun _ : Fin 1 => true))
      ((Proposition.imp (.atom 0) ⊥).falsityPoly ℤ) = 1 ∧
    ((Clause.toFormula ([(0, true), (0, true)] : Clause (Fin 1))).falsityPoly ℤ) =
      Clause.toBoolPoly ℤ [(0, true)] := by
  refine ⟨?_, ?_⟩
  · rw [Proposition.eval_falsityPoly]
    decide
  · rw [Clause.falsityPoly_toFormula]
    rfl

end CslibFrontierTests.Logics.Propositional.Algebraic.IPS.ExtendedFrege
end

/-! ## Logics/Propositional/Algebraic/IPS/PolynomialCalculus.lean -/

section
-- Regression tests intentionally export no declarations.

namespace CslibFrontierTests.Logics.Propositional.Algebraic.IPS.PolynomialCalculus

open MvPolynomial Cslib.Logic.PL

/-- Concrete `PC` refutation of `[X 0 * X 1 - 1, X 0]` over `ℤ` exercising `mem`, `mulVar`,
`linear`, and zero-line stripping (`PC.IsProof.exists_nonzero`): the 5-line proof has a `0` line
and `PC.size ≤ 5`, compiling into an `IPS_LIN` refutation of node size `≤ 25` and degree `≤ 5`. -/
example :
    IPS.RefutableInLinearSizeAndDegree
      ([X 0 * X 1 - 1, X 0] : List (MvPolynomial (Fin 2) ℤ)) 25 5 := by
  let F : List (MvPolynomial (Fin 2) ℤ) := [X 0 * X 1 - 1, X 0]
  have h1 : PC.IsProof F [X 0] := PC.IsProof.nil.mem (by simp [F])
  have h2 : PC.IsProof F [X 0 * X 1 - 1, X 0] := h1.mem (by simp [F])
  have h3 : PC.IsProof F [X 1 * X 0, X 0 * X 1 - 1, X 0] :=
    h2.mulVar 1 (List.mem_cons_of_mem _ List.mem_cons_self)
  have h4 : PC.IsProof F [0, X 1 * X 0, X 0 * X 1 - 1, X 0] := by
    have hlin := h3.linear (0 : ℤ) 0 List.mem_cons_self List.mem_cons_self
    simpa using hlin
  have h5 : PC.IsProof F [1, 0, X 1 * X 0, X 0 * X 1 - 1, X 0] := by
    have hlin := h4.linear (1 : ℤ) (-1 : ℤ)
      (List.mem_cons_of_mem _ List.mem_cons_self)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have heq : C (1 : ℤ) * (X 1 * X 0 : MvPolynomial (Fin 2) ℤ) +
        C (-1 : ℤ) * (X 0 * X 1 - 1) = 1 := by
      simp [mul_comm]
    rwa [heq] at hlin
  have hs_mon : ∀ (m : Fin 2 →₀ ℕ), (monomial m (1 : ℤ)).support.card ≤ 1 := fun m =>
    (Finset.card_le_card support_monomial_subset).trans_eq (Finset.card_singleton _)
  have hs1 : (1 : MvPolynomial (Fin 2) ℤ).support.card ≤ 1 := hs_mon 0
  have hsx0 : (X 0 : MvPolynomial (Fin 2) ℤ).support.card ≤ 1 := hs_mon (Finsupp.single 0 1)
  have hsx10 : (X 1 * X 0 : MvPolynomial (Fin 2) ℤ).support.card ≤ 1 := by
    rw [X, X, monomial_mul_monomial, one_mul]
    exact hs_mon _
  have hsax : (X 0 * X 1 - 1 : MvPolynomial (Fin 2) ℤ).support.card ≤ 2 := by
    rw [sub_eq_add_neg, X, X, monomial_mul_monomial, one_mul]
    refine (Finset.card_le_card support_add).trans ((Finset.card_union_le _ _).trans ?_)
    rw [support_neg]
    have hprod := hs_mon (Finsupp.single 0 1 + Finsupp.single 1 1)
    omega
  have hsize : PC.size ([1, 0, X 1 * X 0, X 0 * X 1 - 1, X 0] : List (MvPolynomial (Fin 2) ℤ)) ≤
      5 := by
    simp only [PC.size_cons, PC.size_nil, support_zero, Finset.card_empty]
    omega
  exact IPS.RefutableInLinearSizeAndDegree.of_pc_size ⟨_, h5, List.mem_cons_self, hsize⟩

/-- Twin-variable `PCR` refutation of the unsatisfiable 2-clause CNF `[[(0, true)], [(0, false)]]`
over `ℤ`, compiled directly into `IPS_LIN` via `IPS.RefutableInLinearSizeAndDegree.of_pc_size` and
certifying unsatisfiability. -/
example :
    let φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]
    (∃ s d, IPS.RefutableInLinearSizeAndDegree (φ.toPCRPolys ℤ) s d) ∧ ¬ φ.Satisfiable := by
  intro φ
  let F := φ.toPCRPolys ℤ
  have hmem_pos : (X ((0 : Fin 1), false) : MvPolynomial (Literal (Fin 1)) ℤ) ∈ F := by
    have : Clause.toPCRPoly [(0, true)] ℤ = X ((0 : Fin 1), false) := by
      simp [Clause.toPCRPoly, Std.Sat.Literal.negate]
    rw [← this]
    exact List.mem_append_left _ (List.mem_map.2 ⟨[(0, true)], by simp [φ], rfl⟩)
  have hmem_neg : (X ((0 : Fin 1), true) : MvPolynomial (Literal (Fin 1)) ℤ) ∈ F := by
    have : Clause.toPCRPoly [(0, false)] ℤ = X ((0 : Fin 1), true) := by
      simp [Clause.toPCRPoly, Std.Sat.Literal.negate]
    rw [← this]
    exact List.mem_append_left _ (List.mem_map.2 ⟨[(0, false)], by simp [φ], rfl⟩)
  have hmem_comp :
      (X ((0 : Fin 1), true) + X ((0 : Fin 1), false) - 1 :
        MvPolynomial (Literal (Fin 1)) ℤ) ∈ F :=
    List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨0, by simp, rfl⟩))
  have h1 : PC.IsProof F [X (0, false)] := PC.IsProof.nil.mem hmem_pos
  have h2 : PC.IsProof F [X (0, true), X (0, false)] := h1.mem hmem_neg
  have h3 : PC.IsProof F [X (0, true) + X (0, false) - 1, X (0, true), X (0, false)] :=
    h2.mem hmem_comp
  have h4 : PC.IsProof F
      [X (0, true) + X (0, false), X (0, true) + X (0, false) - 1, X (0, true), X (0, false)] := by
    have hlin := h3.linear (1 : ℤ) 1
      (List.mem_cons_of_mem _ List.mem_cons_self)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simpa using hlin
  have h5 : PC.IsProof F
      [1, X (0, true) + X (0, false), X (0, true) + X (0, false) - 1,
        X (0, true), X (0, false)] := by
    have hlin := h4.linear (1 : ℤ) (-1 : ℤ) List.mem_cons_self
      (List.mem_cons_of_mem _ List.mem_cons_self)
    have heq : C (1 : ℤ) * (X ((0 : Fin 1), true) + X (0, false)) +
        C (-1 : ℤ) * (X (0, true) + X (0, false) - 1) = 1 := by
      simp
    rwa [heq] at hlin
  have hips := IPS.RefutableInLinearSizeAndDegree.of_pc_size ⟨_, h5, List.mem_cons_self, le_rfl⟩
  exact ⟨⟨_, _, hips⟩, CNF.not_satisfiable_of_ips_pcr hips.refutableInLinearSize.refutableInSize⟩

/-- Positive and negative boundary witnesses for `IPS.IsLinearInAxioms`: closed under input-variable
multiplication and linear combinations, while ruling out both axiom-degree-`0` (`1`, `X (inl 0)`)
and axiom-degree-`2` (`X (inr 0) * X (inr 1)`) polynomials. -/
example :
    IPS.IsLinearInAxioms
      (X (Sum.inl 0) * X (Sum.inr 0) + C (2 : ℤ) * X (Sum.inr 1) :
        MvPolynomial (Fin 1 ⊕ Fin 2) ℤ) ∧
    ¬ IPS.IsLinearInAxioms (1 : MvPolynomial (Fin 1 ⊕ Fin 2) ℤ) ∧
    ¬ IPS.IsLinearInAxioms (X (Sum.inl 0) : MvPolynomial (Fin 1 ⊕ Fin 2) ℤ) ∧
    ¬ IPS.IsLinearInAxioms
      (X (Sum.inr 0) * X (Sum.inr 1) : MvPolynomial (Fin 1 ⊕ Fin 2) ℤ) := by
  refine ⟨((IPS.isLinearInAxioms_X_inr 0).X_inl_mul 0).add
      ((IPS.isLinearInAxioms_X_inr 1).C_mul 2), ?_, ?_, ?_⟩
  · intro h
    have h0 : (0 : Fin 1 ⊕ Fin 2 →₀ ℕ) ∈ (1 : MvPolynomial (Fin 1 ⊕ Fin 2) ℤ).support := by
      rw [mem_support_iff, coeff_one]
      simp
    have := h 0 h0
    simp at this
  · intro h
    have hx : Finsupp.single (Sum.inl 0 : Fin 1 ⊕ Fin 2) 1 ∈
        (X (Sum.inl 0) : MvPolynomial (Fin 1 ⊕ Fin 2) ℤ).support := by
      rw [mem_support_iff, coeff_X]
      simp
    have := h _ hx
    simp at this
  · intro h
    let d : Fin 1 ⊕ Fin 2 →₀ ℕ :=
      Finsupp.single (Sum.inr 0) 1 + Finsupp.single (Sum.inr 1) 1
    have hmem : d ∈ (X (Sum.inr 0) * X (Sum.inr 1) : MvPolynomial (Fin 1 ⊕ Fin 2) ℤ).support := by
      rw [X, X, monomial_mul_monomial, one_mul, mem_support_iff, coeff_monomial]
      simp [d]
    have hsum := h d hmem
    simp [d, Fin.sum_univ_two, Finsupp.single_apply] at hsum

/-- `[Nontrivial R]` is necessary in `IPS.RefutableInLinearSizeAndDegree.of_pc_size`: over `PUnit`,
`[0]` admits a size-`0` `PC` refutation (`1 = 0`), whereas no `IPS.Certificate` has size `0`. -/
example :
    PC.RefutableInSize ([0] : List (MvPolynomial (Fin 1) PUnit)) 0 ∧
    ¬ IPS.RefutableInSize ([0] : List (MvPolynomial (Fin 1) PUnit)) 0 := by
  refine ⟨⟨[0], PC.IsProof.nil.mem List.mem_cons_self,
      Subsingleton.elim (1 : MvPolynomial (Fin 1) PUnit) 0 ▸ List.mem_cons_self,
      by simp [PC.size]⟩, ?_⟩
  rintro ⟨C, -, hsz⟩
  have hzero : C.inputCount = 0 ∧ C.circuit.size = 0 := by
    unfold IPS.Certificate.size at hsz
    omega
  cases h : C.circuit.outputs 0 with
  | input i =>
    have := i.isLt
    omega
  | gate g =>
    have := g.isLt
    omega

end CslibFrontierTests.Logics.Propositional.Algebraic.IPS.PolynomialCalculus
end

/-! ## Logics/Propositional/Algebraic/IPS/Syzygy.lean -/

section
-- Regression tests intentionally export no declarations.

namespace CslibFrontierTests.IPSSyzygy

open MvPolynomial Cslib.Logic.PL Cslib.BitString Cslib.Circuits.Arithmetic

/-! ### 1. Syzygy coset and finite generation on `[X 0, 1 - X 0]` over `ℚ` -/

example :
    let F : List (MvPolynomial (Fin 1) ℚ) := [X 0, 1 - X 0]
    let G₀ : Fin F.length → MvPolynomial (Fin 1) ℚ := ![1, 1]
    let S : Fin F.length → MvPolynomial (Fin 1) ℚ := ![1 - X 0, -X 0]
    NS.IsProof F G₀ 1 ∧
      S ∈ IPS.syzygySubmodule F ∧
      NS.IsProof F (G₀ + S) 1 ∧
      (IPS.syzygySubmodule F).FG ∧
      (IPS.zeroCertificateIdeal F).FG := by
  let F : List (MvPolynomial (Fin 1) ℚ) := [X 0, 1 - X 0]
  let G₀ : Fin F.length → MvPolynomial (Fin 1) ℚ := ![1, 1]
  let S : Fin F.length → MvPolynomial (Fin 1) ℚ := ![1 - X 0, -X 0]
  have hG₀ : NS.IsProof F G₀ 1 := by
    simp [NS.IsProof, F, G₀, Fin.sum_univ_two]
  have hS : S ∈ IPS.syzygySubmodule F := by
    simp only [IPS.mem_syzygySubmodule_iff]
    change ∑ i : Fin 2, F.get i * S i = 0
    rw [Fin.sum_univ_two]
    simp [F, S]
    ring
  have hadd : NS.IsProof F (G₀ + S) 1 :=
    (IPS.ns_isProof_iff_sub_mem_syzygySubmodule hG₀).2
      (by simpa only [add_sub_cancel_left] using hS)
  exact ⟨hG₀, hS, hadd, IPS.syzygySubmodule_fg F, IPS.zeroCertificateIdeal_fg F⟩

/-- Concrete nonlinear zero-certificate `y₀ * (y₁ - (1 - x₀))` lies in `zeroCertificateIdeal` and
therefore in `placeholderIdeal ⊓ axiomRelationIdeal`. -/
example :
    let F : List (MvPolynomial (Fin 1) ℚ) := [X 0, 1 - X 0]
    let Z : MvPolynomial (Fin 1 ⊕ Fin F.length) ℚ :=
      X (Sum.inr 0) * (X (Sum.inr 1) - (1 - X (Sum.inl 0)))
    Z ∈ IPS.zeroCertificateIdeal F ∧
      Z ∈ IPS.placeholderIdeal (Fin 1) ℚ F.length ⊓ IPS.axiomRelationIdeal F := by
  let F : List (MvPolynomial (Fin 1) ℚ) := [X 0, 1 - X 0]
  let Z : MvPolynomial (Fin 1 ⊕ Fin F.length) ℚ :=
    X (Sum.inr 0) * (X (Sum.inr 1) - (1 - X (Sum.inl 0)))
  have hZ : Z ∈ IPS.zeroCertificateIdeal F := by
    rw [IPS.mem_zeroCertificateIdeal_iff]
    constructor
    · simp [Z, IPS.substZero]
    · simp [Z, F, IPS.substAxioms]
  exact ⟨hZ, (IPS.zeroCertificateIdeal_eq_inf F) ▸ hZ⟩

/-- Weakening via `RefutableInLinearSize.append_right`: adjoining `boolAxioms` preserves the
`IPS_LIN` refutation size budget on `[X 0, 1 - X 0]` over `ℚ`. -/
example :
    let F : List (MvPolynomial (Fin 1) ℚ) := [X 0, 1 - X 0]
    IPS.RefutableInLinearSize (F ++ Algebraic.boolAxioms (Fin 1) ℚ) 9 := by
  let F : List (MvPolynomial (Fin 1) ℚ) := [X 0, 1 - X 0]
  let G₀ : Fin F.length → MvPolynomial (Fin 1) ℚ := ![1, 1]
  have hG₀ : NS.IsProof F G₀ 1 := by
    simp [NS.IsProof, F, G₀, Fin.sum_univ_two]
  have hcw : ComputedWithin (IPS.linearLift G₀) 9 := by
    have h1 : ∀ i : Fin F.length, ComputedWithin (G₀ i) 1 := fun i => by
      fin_cases i <;> simpa [G₀] using computedWithin_C (σ := Fin 1) (1 : ℚ)
    exact IPS.computedWithin_linearLift h1
  have href : IPS.RefutableInLinearSize F 9 :=
    (IPS.refutableInLinearSize_iff_exists_syzygy hG₀ 9).2
      ⟨0, Submodule.zero_mem _, by simpa only [add_zero] using hcw⟩
  exact href.append_right

/-! ### 2. Geometric `IPS`: positive witness and separation from general `IPS` -/

/-- `P(y₀, y₁) = 1 - y₀ - y₁` is a geometric `IPS` refutation of `[X 0, 1 - X 0]` over `ℚ`. -/
example :
    IPS.IsGeometricRefutationPoly ([X 0, 1 - X 0] : List (MvPolynomial (Fin 1) ℚ))
      (1 - X 0 - X 1) := by
  constructor
  · simp
  · simp

private theorem eval_aeval_zero_X (P : MvPolynomial (Fin 2) ℚ) (t : ℚ) :
    (MvPolynomial.aeval ![0, Polynomial.X] P).eval t = MvPolynomial.eval ![0, t] P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ ih₁ ih₂ => simp only [map_add, Polynomial.eval_add, ih₁, ih₂]
  | mul_X p₁ i ih => fin_cases i <;> simp [ih]

/-- Separation of geometric `IPS` from `IPS_LIN` [GrochowPitassi2018]: `[x y - 1, x² y]` over `ℚ`
admits a Hilbert-like `IPS` refutation `(-1 - x y) y₀ + y y₁` (hence has no common zero), yet
admits **no** geometric `IPS` refutation polynomial over `ℚ`. -/
example :
    let F : List (MvPolynomial (Fin 2) ℚ) := [X 0 * X 1 - 1, X 0 ^ 2 * X 1]
    (∃ G : Fin F.length → MvPolynomial (Fin 2) ℚ, NS.IsProof F G 1) ∧
      ∀ P : MvPolynomial (Fin F.length) ℚ, ¬ IPS.IsGeometricRefutationPoly F P := by
  let F : List (MvPolynomial (Fin 2) ℚ) := [X 0 * X 1 - 1, X 0 ^ 2 * X 1]
  refine ⟨⟨![-1 - X 0 * X 1, X 1], ?_⟩, fun P hP => ?_⟩
  · simp only [NS.IsProof]
    change ∑ i : Fin 2, F.get i * (![-1 - X 0 * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) ℚ) i = 1
    rw [Fin.sum_univ_two]
    simp [F]
    ring
  · let q : Polynomial ℚ := MvPolynomial.aeval ![0, Polynomial.X] P
    have hq_root : ∀ t : ℚ, t ≠ 0 → q.eval t = 0 := by
      intro t ht
      rw [eval_aeval_zero_X P t]
      have hmem : P ∈ IPS.geometricSyzygyIdeal F := IPS.mem_geometricSyzygyIdeal_iff.2 hP.2
      have him := IPS.eval_eq_zero_of_mem_geometricSyzygyIdeal hmem ![t, t⁻¹]
      have hvec :
          (fun i : Fin F.length => MvPolynomial.eval ![t, t⁻¹] (F.get i)) = ![0, t] := by
        funext i
        fin_cases i
        · simp only [F, List.get_eq_getElem, List.getElem_cons_zero, map_sub, map_mul, eval_X,
            map_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          exact sub_eq_zero.2 (mul_inv_cancel₀ ht)
        · simp only [F, List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero,
            map_mul, map_pow, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          rw [sq, mul_assoc, mul_inv_cancel₀ ht, mul_one]
          rfl
      rwa [hvec] at him
    have hq_zero : q = 0 := by
      by_contra hne
      let S : Finset ℚ := (Finset.range (q.roots.card + 1)).image (fun k : ℕ => ((k + 1 : ℕ) : ℚ))
      have hS_sub : S ⊆ q.roots.toFinset := by
        intro t ht
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 ht
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
        exact hq_root _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero k))
      have hS_card : S.card = q.roots.card + 1 := by
        rw [Finset.card_image_of_injective _ (fun a b h => by
              exact Nat.succ.inj (Nat.cast_injective h)),
          Finset.card_range]
      have hle : q.roots.card + 1 ≤ q.roots.card := by
        calc q.roots.card + 1 = S.card := hS_card.symm
          _ ≤ q.roots.toFinset.card := Finset.card_le_card hS_sub
          _ ≤ q.roots.card := Multiset.toFinset_card_le q.roots
      omega
    have h0 : MvPolynomial.eval (0 : Fin F.length → ℚ) P = 0 := by
      have h0eq : (0 : Fin F.length → ℚ) = ![0, 0] := by
        funext i
        fin_cases i <;> rfl
      rw [h0eq, ← eval_aeval_zero_X P 0]
      change q.eval 0 = 0
      rw [hq_zero, Polynomial.eval_zero]
    exact one_ne_zero (hP.1.symm.trans h0)

/-! ### 3. Duplicate-literal boundary witness for `toBoolPoly_dvd_indicatorPoly_iff` -/

/-- A clause with a repeated literal `[(0, true), (0, true)]` yields `(1 - X 0)^2`, which does not
divide `indicatorPoly (fun _ => false) = 1 - X 0` in `MvPolynomial (Fin 1) ℚ` (confirming that
`c.Nodup` is not redundant without `boolAxioms`). -/
example :
    ¬ (Clause.toBoolPoly ℚ ([((0 : Fin 1), true), ((0 : Fin 1), true)] : Clause (Fin 1)) ∣
        (indicatorPoly (fun _ : Fin 1 => false) : MvPolynomial (Fin 1) ℚ)) := by
  rintro ⟨q, hq⟩
  have h1 : (indicatorPoly (fun _ : Fin 1 => false) : MvPolynomial (Fin 1) ℚ) = 1 - X 0 := by
    simp [indicatorPoly]
  have h2 : Clause.toBoolPoly ℚ ([((0 : Fin 1), true), ((0 : Fin 1), true)] : Clause (Fin 1)) =
      (1 - X 0) ^ 2 := by
    simp [Clause.toBoolPoly_cons, Literal.truthPoly, sq]
  rw [h1, h2] at hq
  have hne : (1 - X 0 : MvPolynomial (Fin 1) ℚ) ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval (0 : Fin 1 → ℚ)) h0
    simp at this
  have hq' : (1 - X 0 : MvPolynomial (Fin 1) ℚ) * 1 = (1 - X 0) * ((1 - X 0) * q) := by
    simpa only [mul_one, sq, mul_assoc] using hq
  have hunit := mul_left_cancel₀ hne hq'
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin 1 => (1 : ℚ))) hunit
  simp at hev

/-! ### 4. Greedy Boolean-cube refutation over `ℤ` (without Boolean axioms) and `VNP` family -/

/-- Over the non-field ring `ℤ`, `IPS.greedyCertificatePoly` refutes `[[(0, true)], [(0, false)]]`
without adjoining `boolAxioms`. -/
example :
    let φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]
    IPS.IsLinearInAxioms (IPS.greedyCertificatePoly (R := ℤ) φ) ∧
      IPS.substAxioms (φ.toBoolPolys ℤ) (IPS.greedyCertificatePoly (R := ℤ) φ) = 1 := by
  let φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]
  have hnd : ∀ c ∈ φ, c.Nodup := by
    intro c hc
    simp only [φ, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp
  have hunsat : ¬ φ.Satisfiable := by
    rintro ⟨σ, hσ⟩
    cases h : σ 0 <;> simp [φ, CNF.eval, Clause.eval, Literal.eval, h] at hσ
  exact ⟨IPS.isLinearInAxioms_greedyCertificatePoly φ,
    IPS.substAxioms_greedyCertificatePoly_eq_one hnd hunsat⟩

/-- Non-vacuity witness for `CNF.greedyCertificateFamily_mem_VNP` on a family of unsatisfiable
duplicate-free CNFs on `n + 1` variables. -/
example :
    CNF.greedyCertificateFamily ℚ
        (fun n => ([[(⟨0, Nat.zero_lt_succ n⟩, true)], [(⟨0, Nat.zero_lt_succ n⟩, false)]] :
          CNF (Fin (n + 1)))) ∈
      VNP ℚ := by
  refine CNF.greedyCertificateFamily_mem_VNP ℚ _ ?_ ?_ ?_
  · refine ⟨2, Filter.eventually_atTop.2 ⟨2, fun n hn => ?_⟩⟩
    dsimp only
    calc n + 1 ≤ 2 * n := by omega
      _ ≤ n * n := Nat.mul_le_mul_right n hn
      _ = n ^ 2 := (sq n).symm
  · refine ⟨2, Filter.eventually_atTop.2 ⟨2, fun n hn => ?_⟩⟩
    dsimp only [List.length_cons, List.length_nil]
    calc 2 ≤ 2 * 2 := by decide
      _ ≤ n * n := Nat.mul_le_mul hn hn
      _ = n ^ 2 := (sq n).symm
  · intro n c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp

end CslibFrontierTests.IPSSyzygy
end
