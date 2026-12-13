/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT
public import Mathlib.Algebra.Field.ZMod

/-!
# Strict-`module` tests for `Noncommutative.RazShpilkaPIT`

Exercises `basisReduce`, layered `NoncommABP` PIT/equivalence and Nisan-optimal minimization,
non-commutative formula PIT/equivalence (including non-commutativity `x₀ x₁ ≠ x₁ x₀`), and
`ZMod 2` `P`-membership theorems through the public API only.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT

open FreeAlgebra Cslib.Circuits Cslib.Circuits.Arithmetic

/-- Concrete layered ABP over `ZMod 2` computing `x₀ * x₁` with widths `[1, 1, 1]`. -/
def abpX0X1 : NoncommABP (ZMod 2) (Fin 2) 2 where
  width | _ => 1
  width_zero := rfl
  width_deg := rfl
  weight
    | 0, 0 => Matrix.of fun _ _ => 1
    | 1, 1 => Matrix.of fun _ _ => 1
    | _, _ => 0

/-- Redundant layered ABP over `ZMod 2` computing `x₀ * x₁` with widths `[1, 2, 1]`. -/
def abpX0X1Redundant : NoncommABP (ZMod 2) (Fin 2) 2 where
  width
    | 0 => 1
    | 1 => 2
    | _ => 1
  width_zero := rfl
  width_deg := rfl
  weight
    | 0, 0 => Matrix.of fun _ j => if j = 0 then 1 else 0
    | 1, 1 => Matrix.of fun i _ => if i = 0 then 1 else 0
    | _, _ => 0

/-- Zero layered ABP over `ZMod 2` of degree `2`. -/
def abpZero : NoncommABP (ZMod 2) (Fin 2) 2 where
  width | _ => 1
  width_zero := rfl
  width_deg := rfl
  weight _ _ := 0

private theorem sum_fin_one {M : Type*} [AddCommMonoid M] {w : ℕ} (hw : w = 1) (f : Fin w → M) :
    ∑ i : Fin w, f i = f ⟨0, by omega⟩ := by
  refine Finset.sum_eq_single (⟨0, by omega⟩ : Fin w) ?_ (fun h => absurd (Finset.mem_univ _) h)
  intro j _ hj
  exact absurd (Fin.ext (by have := j.isLt; omega)) hj

private theorem sum_fin_two {M : Type*} [AddCommMonoid M] {w : ℕ} (hw : w = 2) (f : Fin w → M) :
    ∑ i : Fin w, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  let e : Fin w ≃ Fin 2 := finCongr hw
  rw [Fintype.sum_equiv e f (fun i => f (e.symm i)) (fun i => by simp), Fin.sum_univ_two]
  rfl

private theorem abpX0X1_poly : abpX0X1.polynomial = ι (ZMod 2) 0 * ι (ZMod 2) 1 := by
  have hw2 : abpX0X1.width 2 = 1 := rfl
  have hw1 : abpX0X1.width 1 = 1 := rfl
  have hw0 : abpX0X1.width 0 = 1 := rfl
  rw [NoncommABP.polynomial, sum_fin_one hw2, NoncommABP.pre_succ, sum_fin_one hw1,
    NoncommABP.pre_succ, sum_fin_one hw0, NoncommABP.pre_zero, one_mul]
  simp [NoncommABP.edge, abpX0X1, Fin.sum_univ_two]

private theorem abpX0X1Redundant_poly :
    abpX0X1Redundant.polynomial = ι (ZMod 2) 0 * ι (ZMod 2) 1 := by
  have hw2 : abpX0X1Redundant.width 2 = 1 := rfl
  have hw1 : abpX0X1Redundant.width 1 = 2 := rfl
  have hw0 : abpX0X1Redundant.width 0 = 1 := rfl
  rw [NoncommABP.polynomial, sum_fin_one hw2, NoncommABP.pre_succ, sum_fin_two hw1,
    NoncommABP.pre_succ, NoncommABP.pre_succ, sum_fin_one hw0, sum_fin_one hw0,
    NoncommABP.pre_zero, one_mul, one_mul]
  simp [NoncommABP.edge, abpX0X1Redundant, Fin.sum_univ_two]

private theorem abpZero_poly : abpZero.polynomial = 0 := by
  have hw2 : abpZero.width 2 = 1 := rfl
  have hw1 : abpZero.width 1 = 1 := rfl
  rw [NoncommABP.polynomial, sum_fin_one hw2, NoncommABP.pre_succ, sum_fin_one hw1]
  simp [NoncommABP.edge, abpZero]

private theorem x0x1_ne_zero : ι (ZMod 2) (0 : Fin 2) * ι (ZMod 2) 1 ≠ 0 := by
  intro h
  have hc := congrArg (coeff (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1)) h
  rw [coeff_mul_mul_of_isHomogeneous _ _ _ (by simpa using isHomogeneous_ι (0 : Fin 2)),
    coeff_ι, coeff_ι, Finsupp.single_eq_same, Finsupp.single_eq_same, mul_one, map_zero] at hc
  exact one_ne_zero hc

/-- `basisReduce` extracts linearly independent pivots and exact coordinates over `ZMod 2`. -/
theorem test_basisReduce :
    basisReduce (K := ZMod 2) 2 [[1, 0], [0, 1], [1, 1]] = ([0, 1], [[1], [0, 1], [1, 1]]) := by
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  have hstep1 : basisReduceStep (K := ZMod 2) 2 ⟨[], []⟩ ([1, 0], 0) =
      ⟨[⟨0, 0, [1, 0], [1]⟩], [[1]]⟩ := by
    simp [basisReduceStep, reduceOneRow, List.range_succ, h1]
  have hstep2 : basisReduceStep (K := ZMod 2) 2 ⟨[⟨0, 0, [1, 0], [1]⟩], [[1]]⟩ ([0, 1], 1) =
      ⟨[⟨0, 0, [1, 0], [1]⟩, ⟨1, 1, [0, 1], [0, 1]⟩], [[1], [0, 1]]⟩ := by
    simp [basisReduceStep, reduceOneRow, vecSubScale, vecAddScale, List.range_succ, List.find?, h1]
  have hstep3 : basisReduceStep (K := ZMod 2) 2
      ⟨[⟨0, 0, [1, 0], [1]⟩, ⟨1, 1, [0, 1], [0, 1]⟩], [[1], [0, 1]]⟩ ([1, 1], 2) =
      ⟨[⟨0, 0, [1, 0], [1]⟩, ⟨1, 1, [0, 1], [0, 1]⟩], [[1], [0, 1], [1, 1]]⟩ := by
    simp [basisReduceStep, reduceOneRow, vecSubScale, vecAddScale, List.range_succ, List.find?]
  have hfold : ([([1, 0], 0), ([0, 1], 1), ([1, 1], 2)] : List (List (ZMod 2) × ℕ)).foldl
      (basisReduceStep 2) ⟨[], []⟩ =
      ⟨[⟨0, 0, [1, 0], [1]⟩, ⟨1, 1, [0, 1], [0, 1]⟩], [[1], [0, 1], [1, 1]]⟩ := by
    rw [List.foldl_cons, hstep1, List.foldl_cons, hstep2, List.foldl_cons, hstep3, List.foldl_nil]
  have hzip : ([[(1 : ZMod 2), 0], [0, 1], [1, 1]]).zipIdx =
      [([1, 0], 0), ([0, 1], 1), ([1, 1], 2)] := rfl
  rw [basisReduce, hzip, hfold]
  rfl

/-- Concrete Raz–Shpilka PIT and equivalence checks on layered `NoncommABP`s over `ZMod 2`. -/
theorem test_layered_pit_and_equiv :
    razShpilkaIsZero abpX0X1 = false ∧
      razShpilkaIsZero abpZero = true ∧
      razShpilkaEquiv abpX0X1 abpX0X1Redundant = true := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Bool.eq_false_iff, ne_eq, razShpilkaIsZero_eq_true_iff, abpX0X1_poly]
    exact x0x1_ne_zero
  · rw [razShpilkaIsZero_eq_true_iff]
    exact abpZero_poly
  · rw [razShpilkaEquiv_eq_true_iff, abpX0X1_poly, abpX0X1Redundant_poly]

/-- Constructive minimization strictly compresses `abpX0X1Redundant` from size `4` to size `3`. -/
theorem test_minimize_compresses :
    (minimizeNoncommABP abpX0X1Redundant).polynomial = abpX0X1Redundant.polynomial ∧
      (minimizeNoncommABP abpX0X1Redundant).size ≤ 3 := by
  refine ⟨minimizeNoncommABP_polynomial abpX0X1Redundant, ?_⟩
  have hleast := (minimizeNoncommABP_isLeast_size abpX0X1Redundant).2
  have hmem : abpX0X1.size ∈
      {s : ℕ | ∃ B : NoncommABP (ZMod 2) (Fin 2) 2,
        B.polynomial = abpX0X1Redundant.polynomial ∧ B.size = s} :=
    ⟨abpX0X1, abpX0X1_poly.trans abpX0X1Redundant_poly.symm, rfl⟩
  have hsz : abpX0X1.size = 3 := by simp [NoncommABP.size, abpX0X1]
  exact (hleast hmem).trans (by omega)

/-- Non-commutative formula PIT/equivalence separates `x₀ * x₁` from `x₁ * x₀` and equates
`(x₀ + x₁) * x₀` with `x₀ * x₀ + x₁ * x₀` over `ZMod 2`. -/
theorem test_formula_equiv :
    let x0 : Formula (arithSignature (ZMod 2)) 2 := .input 0
    let x1 : Formula (arithSignature (ZMod 2)) 2 := .input 1
    let f01 : Formula (arithSignature (ZMod 2)) 2 := .gate .mul ![x0, x1]
    let f10 : Formula (arithSignature (ZMod 2)) 2 := .gate .mul ![x1, x0]
    let fDistL : Formula (arithSignature (ZMod 2)) 2 := .gate .mul ![.gate .add ![x0, x1], x0]
    let fDistR : Formula (arithSignature (ZMod 2)) 2 :=
      .gate .add ![.gate .mul ![x0, x0], .gate .mul ![x1, x0]]
    razShpilkaFormulaEquiv f01 f10 = false ∧
      razShpilkaFormulaEquiv fDistL fDistR = true := by
  intro x0 x1 f01 f10 fDistL fDistR
  constructor
  · rw [Bool.eq_false_iff, ne_eq, razShpilkaFormulaEquiv_eq_true_iff]
    intro heq
    have hcoeff := congrArg (coeff (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1)) heq
    have hL : coeff (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1) f01.noncommPolynomial = 1 := by
      simp only [f01, x0, x1, Formula.noncommPolynomial_mul, Formula.noncommPolynomial_input,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [coeff_mul_mul_of_isHomogeneous _ _ _ (by simpa using isHomogeneous_ι (0 : Fin 2)),
        coeff_ι, coeff_ι, Finsupp.single_eq_same, Finsupp.single_eq_same, mul_one]
    have hR : coeff (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1) f10.noncommPolynomial = 0 := by
      simp only [f10, x0, x1, Formula.noncommPolynomial_mul, Formula.noncommPolynomial_input,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [coeff_mul_mul_of_isHomogeneous _ _ _ (by simpa using isHomogeneous_ι (1 : Fin 2)),
        coeff_ι, Finsupp.single_eq_of_ne (fun h => by
          have := FreeMonoid.of_injective h
          exact absurd this (by decide)), zero_mul]
    rw [hL, hR] at hcoeff
    exact one_ne_zero hcoeff
  · rw [razShpilkaFormulaEquiv_eq_true_iff]
    simp only [fDistL, fDistR, x0, x1, Formula.noncommPolynomial_mul, Formula.noncommPolynomial_add,
      Formula.noncommPolynomial_input, Matrix.cons_val_zero, Matrix.cons_val_one, add_mul]

/-- Serialized layered-ABP PIT over `ZMod 2` accepts `abpZero`, rejects `abpX0X1`, and all six
serialized PIT/equivalence languages lie in `Cslib.Complexity.P`. -/
theorem test_mem_P_zmod2 :
    NoncommABPData.ofNoncommABP abpZero ∈ NoncommABPPIT 2 ∧
      NoncommABPData.ofNoncommABP abpX0X1 ∉ NoncommABPPIT 2 ∧
      NoncommABPPIT 2 ∈ Cslib.Complexity.P (encNoncommABPData 2) ∧
      NoncommABPEquiv 2 ∈ Cslib.Complexity.P (encNoncommABPPairData 2) ∧
      GeneralNoncommABPPIT 2 ∈ Cslib.Complexity.P (encGeneralNoncommABPData 2) ∧
      GeneralNoncommABPEquiv 2 ∈ Cslib.Complexity.P (encGeneralNoncommABPPairData 2) ∧
      NoncommFormulaPIT 2 ∈ Cslib.Complexity.P (encNoncommFormula 2) ∧
      NoncommFormulaEquiv 2 ∈ Cslib.Complexity.P (encNoncommFormulaPair 2) := by
  refine ⟨⟨NoncommABPData.ofNoncommABP_wellFormed abpZero, ?_⟩, fun h => ?_,
    noncommABPPIT_mem_P 2, noncommABPEquiv_mem_P 2, generalNoncommABPPIT_mem_P 2,
    generalNoncommABPEquiv_mem_P 2, noncommFormulaPIT_mem_P 2, noncommFormulaEquiv_mem_P 2⟩
  · exact (NoncommABPData.polynomial_toNoncommABP_ofNoncommABP abpZero).trans abpZero_poly
  · exact x0x1_ne_zero (by
      rw [← abpX0X1_poly, ← NoncommABPData.polynomial_toNoncommABP_ofNoncommABP]
      exact h.2)

end CslibFrontierTests.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT
