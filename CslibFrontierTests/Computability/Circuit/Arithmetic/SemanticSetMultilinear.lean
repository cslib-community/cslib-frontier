/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Arithmetic.SemanticSetMultilinear
import CslibFrontier.Foundations.Data.MvPolynomial.SetMultilinearProjection
import Mathlib.Algebra.Field.ZMod

set_option linter.privateModule false

/-!
# Tests for `CslibFrontier.Computability.Circuit.Arithmetic.SemanticSetMultilinear`

Concrete witnesses over `ZMod 2` and `ZMod 3` exercising:
* strict separation between `SPFormula.IsSemSetMultilinear` and `SPFormula.IsSetMultilinear`;
* characteristic-free normalization (`SPFormula.IsSemSetMultilinear.exists_isSetMultilinear`);
* nonzero product block splitting (`MvPolynomial.IsSetMultilinear.blockSplits_of_prod`);
* sum flattening (`SPFormula.IsSemSetMultilinear.flatten`) and simple-circuit unfolding
  (`SPCircuit.IsSemSetMultilinear.toSPFormula`);
* non-vacuous instantiation of `SPFormula.IsSemSetMultilinear.two_rpow_le_nodeCount_of_imm` on
  `immFormula` over `ZMod 2`.
-/

namespace CslibFrontierTests.SemanticSetMultilinear

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

/-- `1 * x₀ + 0 * x₁` over `ZMod 2`: semantically set-multilinear on `{0}`, but not syntactically
set-multilinear on `{0}` when `x₀` and `x₁` lie in distinct blocks `0` and `1`. -/
private noncomputable def semNotSyn : SPFormula (ZMod 2) 2 :=
  SPFormula.add ![1, 0] ![.input 0, .input 1]

private theorem polynomial_semNotSyn : semNotSyn.polynomial = X 0 := by
  rw [semNotSyn, SPFormula.polynomial_add, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, one_mul, map_zero, zero_mul,
    add_zero, SPFormula.polynomial_input]

private theorem isSemSetMultilinear_semNotSyn : semNotSyn.IsSemSetMultilinear id := by
  refine ⟨⟨{0}, ?_⟩, fun j => by fin_cases j <;> trivial⟩
  change MvPolynomial.IsSetMultilinear id {0} semNotSyn.polynomial
  rw [polynomial_semNotSyn]
  exact isSetMultilinear_X id 0

/-- `semNotSyn` is not syntactically set-multilinear on `{0}`: its second child lies in block `1`.
-/
example : ¬ semNotSyn.IsSetMultilinear id {0} := by
  intro h
  cases h with
  | add _ _ _ hchild =>
    have hpoly : MvPolynomial.IsSetMultilinear id {0} (X 1 : MvPolynomial (Fin 2) (ZMod 2)) :=
      (hchild 1).isSetMultilinear_polynomial
    have hproj : smProj id {1} (X 1 : MvPolynomial (Fin 2) (ZMod 2)) = 0 :=
      hpoly.smProj_eq_zero (by decide)
    have hself : smProj id {1} (X 1 : MvPolynomial (Fin 2) (ZMod 2)) = X 1 :=
      (isSetMultilinear_X id 1).smProj_eq_self
    have hx0 : (X 1 : MvPolynomial (Fin 2) (ZMod 2)) = 0 := hself.symm.trans hproj
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (1 : ZMod 2))) hx0
    simp only [eval_X, map_zero, one_ne_zero] at hev

/-- Normalization over `ZMod 2` produces a syntactically set-multilinear formula on `{0}` computing
`X 0` without increasing `nodeCount` or `productDepth`. -/
example : ∃ G : SPFormula (ZMod 2) 2,
    G.IsSetMultilinear id {0} ∧ G.polynomial = X 0 ∧ G.nodeCount ≤ 3 ∧ G.productDepth = 0 := by
  have hpoly : MvPolynomial.IsSetMultilinear id {0} semNotSyn.polynomial := by
    rw [polynomial_semNotSyn]
    exact isSetMultilinear_X id 0
  obtain ⟨G, hGsm, hGp, hGn, hGd⟩ := isSemSetMultilinear_semNotSyn.exists_isSetMultilinear hpoly
  have hnc : semNotSyn.nodeCount = 3 := by
    simp only [semNotSyn, SPFormula.add, Formula.nodeCount_gate, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Formula.nodeCount_input]
  have hpd : semNotSyn.productDepth = 0 := by
    rw [semNotSyn, SPFormula.productDepth_add]
    exact Nat.le_zero.mp (Finset.sup_le fun j _ => by fin_cases j <;> rfl)
  exact ⟨G, hGsm, hGp.trans polynomial_semNotSyn, hnc ▸ hGn, Nat.le_zero.mp (hpd ▸ hGd)⟩

/-- Sum flattening preserves semantic set-multilinearity on `semNotSyn`. -/
example : semNotSyn.flatten.IsSemSetMultilinear id :=
  isSemSetMultilinear_semNotSyn.flatten

/-- Block-set partitioning on a nonzero product `X 0 * X 1` over `ZMod 2`. -/
example : Pairwise (Function.onFun Disjoint (fun j : Fin 2 => ({j} : Finset (Fin 2)))) ∧
    Finset.univ.biUnion (fun j : Fin 2 => ({j} : Finset (Fin 2))) = Finset.univ := by
  have hprod : MvPolynomial.IsSetMultilinear (id : Fin 2 → Fin 2) Finset.univ
      (∏ j : Fin 2, (X j : MvPolynomial (Fin 2) (ZMod 2))) := by
    rw [Fin.prod_univ_two]
    simpa only [id_eq, show ({0} : Finset (Fin 2)) ∪ {1} = Finset.univ by decide] using
      (isSetMultilinear_X (K := ZMod 2) id 0).mul (isSetMultilinear_X id 1)
        (by decide : Disjoint ({0} : Finset (Fin 2)) {1})
  have hne : (∏ j : Fin 2, (X j : MvPolynomial (Fin 2) (ZMod 2))) ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (1 : ZMod 2))) h0
    simp only [map_prod, eval_X, Finset.prod_const_one, map_zero, one_ne_zero] at hev
  exact MvPolynomial.IsSetMultilinear.blockSplits_of_prod hprod hne fun j => isSetMultilinear_X id j

/-- Concrete semantically set-multilinear simple circuit over `ZMod 3` computing `X 0 * X 1`. -/
private def prodCircuit : SPCircuit (ZMod 3) 2 :=
  ⟨(Program.empty.gate ⟨SigmaPiOp.mul 2, ![Wire.input 0, Wire.input 1]⟩ :
    Program (sigmaPiSignature (ZMod 3)) 2 1), fun _ => Wire.gate 0⟩

example : prodCircuit.IsSemSetMultilinear id ∧ prodCircuit.toSPFormula.IsSemSetMultilinear id := by
  have hC : prodCircuit.IsSemSetMultilinear id := by
    intro w
    cases w with
    | input i =>
      refine ⟨{i}, ?_⟩
      rw [Program.wireFormula_input, SPFormula.polynomial_input]
      exact isSetMultilinear_X id i
    | gate k =>
      fin_cases k
      refine ⟨Finset.univ, ?_⟩
      change MvPolynomial.IsSetMultilinear id Finset.univ
        (∏ j : Fin 2, (X j : MvPolynomial (Fin 2) (ZMod 3)))
      rw [Fin.prod_univ_two]
      have huniv : ({id (0 : Fin 2)} ∪ {id (1 : Fin 2)} : Finset (Fin 2)) = Finset.univ := by
        decide
      rw [← huniv]
      exact (isSetMultilinear_X (K := ZMod 3) id 0).mul (isSetMultilinear_X id 1) (by decide)
  exact ⟨hC, hC.toSPFormula⟩

/-- Non-vacuous instantiation of `SPFormula.IsSemSetMultilinear.two_rpow_le_nodeCount_of_imm` on
`immFormula` over `ZMod 2` at `d = 0, k = 0, n = 1, Δ = 1`. -/
example :
    (2 : ℝ) ^ ((0 : ℝ) * ((0 : ℝ) ^ (1 / (2 ^ 1 - 1 : ℝ)) / 20 - 1 / 2)) ≤
      (immFormula (ZMod 2) 1 0).nodeCount := by
  simpa only [Nat.cast_zero] using
    (isSetMultilinear_immFormula (K := ZMod 2) 1 (d := 0)).toSemSetMultilinear
      |>.two_rpow_le_nodeCount_of_imm (immVarEquiv 1 0) (k := 0) (Δ := 1) (by omega) (by decide)
        (by omega) (productDepth_immFormula_le 1) (rename_polynomial_immFormula 1)

end CslibFrontierTests.SemanticSetMultilinear
