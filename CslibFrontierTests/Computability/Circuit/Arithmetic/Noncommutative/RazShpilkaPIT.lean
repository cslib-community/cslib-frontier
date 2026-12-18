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
both `ZMod 2` and `ℚ` `P`-membership theorems through the public API only.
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

private def ratZeroABP : NoncommABPRatData where
  numVars := 2
  degree := 2
  widths := [1, 2, 1]
  weights :=
    [ [ [[(1 : ℚ) / 2, -1 / 2]], [[0, 0]] ],
      [ [[0], [0]], [[1], [1]] ] ]

private def ratX0X1ABP : NoncommABPRatData where
  numVars := 2
  degree := 2
  widths := [1, 1, 1]
  weights := [ [ [[(1 : ℚ) / 2]], [[0]] ], [ [[0]], [[1]] ] ]

private def ratX1X0ABP : NoncommABPRatData where
  numVars := 2
  degree := 2
  widths := [1, 1, 1]
  weights := [ [ [[0]], [[(1 : ℚ) / 2]] ], [ [[1]], [[0]] ] ]

private def ratGeneralZeroABP : GeneralNoncommABPRatData where
  numVars := 2
  inner := 2
  constRows := [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]
  varMats :=
    [ [[0, 1 / 2, -1 / 2, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
      [[0, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 0, 0]] ]

private def ratGeneralX0X1ABP : GeneralNoncommABPRatData where
  numVars := 2
  inner := 1
  constRows := [[0, 0, 0], [0, 0, 0], [0, 0, 0]]
  varMats :=
    [ [[0, 1 / 2, 0], [0, 0, 0], [0, 0, 0]],
      [[0, 0, 0], [0, 0, 1], [0, 0, 0]] ]

private def ratGeneralX1X0ABP : GeneralNoncommABPRatData where
  numVars := 2
  inner := 1
  constRows := [[0, 0, 0], [0, 0, 0], [0, 0, 0]]
  varMats :=
    [ [[0, 0, 0], [0, 0, 1], [0, 0, 0]],
      [[0, 1 / 2, 0], [0, 0, 0], [0, 0, 0]] ]

private def ratGeneralConstX0ABP : GeneralNoncommABPRatData where
  numVars := 2
  inner := 1
  constRows := [[0, 1 / 2, 0], [0, 0, 0], [0, 0, 0]]
  varMats :=
    [ [[0, 0, 0], [0, 0, 1], [0, 0, 0]],
      [[0, 0, 0], [0, 0, 0], [0, 0, 0]] ]

private def ratGeneralDirectX0ABP : GeneralNoncommABPRatData where
  numVars := 2
  inner := 0
  constRows := [[0, 0], [0, 0]]
  varMats :=
    [ [[0, 1 / 2], [0, 0]],
      [[0, 0], [0, 0]] ]

private theorem ratZeroABP_wellFormed : ratZeroABP.WellFormed :=
  ⟨rfl, rfl, rfl, rfl, fun k hk => by
    have hk2 : k < 2 := hk
    rcases k with _ | _ | k
    · decide
    · decide
    · omega⟩

private theorem ratX0X1ABP_wellFormed : ratX0X1ABP.WellFormed :=
  ⟨rfl, rfl, rfl, rfl, fun k hk => by
    have hk2 : k < 2 := hk
    rcases k with _ | _ | k
    · decide
    · decide
    · omega⟩

private theorem ratX1X0ABP_wellFormed : ratX1X0ABP.WellFormed :=
  ⟨rfl, rfl, rfl, rfl, fun k hk => by
    have hk2 : k < 2 := hk
    rcases k with _ | _ | k
    · decide
    · decide
    · omega⟩

private theorem upperTri_three {M : List (List ℚ)} (hlen : M.length = 3)
    (hrow : ∀ r ∈ M, r.length = 3)
    (h00 : (M.getD 0 []).getD 0 0 = 0)
    (h10 : (M.getD 1 []).getD 0 0 = 0) (h11 : (M.getD 1 []).getD 1 0 = 0)
    (h20 : (M.getD 2 []).getD 0 0 = 0) (h21 : (M.getD 2 []).getD 1 0 = 0)
    (h22 : (M.getD 2 []).getD 2 0 = 0) :
    RatUpperTriMat 3 M := by
  refine ⟨hlen, hrow, fun i j hi hji => ?_⟩
  rcases i with _ | _ | _ | i
  · obtain rfl : j = 0 := by omega
    exact h00
  · rcases j with _ | _ | j
    · exact h10
    · exact h11
    · omega
  · rcases j with _ | _ | _ | j
    · exact h20
    · exact h21
    · exact h22
    · omega
  · omega

private theorem upperTri_four {M : List (List ℚ)} (hlen : M.length = 4)
    (hrow : ∀ r ∈ M, r.length = 4)
    (h00 : (M.getD 0 []).getD 0 0 = 0)
    (h10 : (M.getD 1 []).getD 0 0 = 0) (h11 : (M.getD 1 []).getD 1 0 = 0)
    (h20 : (M.getD 2 []).getD 0 0 = 0) (h21 : (M.getD 2 []).getD 1 0 = 0)
    (h22 : (M.getD 2 []).getD 2 0 = 0)
    (h30 : (M.getD 3 []).getD 0 0 = 0) (h31 : (M.getD 3 []).getD 1 0 = 0)
    (h32 : (M.getD 3 []).getD 2 0 = 0) (h33 : (M.getD 3 []).getD 3 0 = 0) :
    RatUpperTriMat 4 M := by
  refine ⟨hlen, hrow, fun i j hi hji => ?_⟩
  rcases i with _ | _ | _ | _ | i
  · obtain rfl : j = 0 := by omega
    exact h00
  · rcases j with _ | _ | j
    · exact h10
    · exact h11
    · omega
  · rcases j with _ | _ | _ | j
    · exact h20
    · exact h21
    · exact h22
    · omega
  · rcases j with _ | _ | _ | _ | j
    · exact h30
    · exact h31
    · exact h32
    · exact h33
    · omega
  · omega

private theorem upperTri_two {M : List (List ℚ)} (hlen : M.length = 2)
    (hrow : ∀ r ∈ M, r.length = 2)
    (h00 : (M.getD 0 []).getD 0 0 = 0)
    (h10 : (M.getD 1 []).getD 0 0 = 0) (h11 : (M.getD 1 []).getD 1 0 = 0) :
    RatUpperTriMat 2 M := by
  refine ⟨hlen, hrow, fun i j hi hji => ?_⟩
  rcases i with _ | _ | i
  · obtain rfl : j = 0 := by omega
    exact h00
  · rcases j with _ | _ | j
    · exact h10
    · exact h11
    · omega
  · omega

private theorem ratGeneralZeroABP_wellFormed : ratGeneralZeroABP.WellFormed := by
  refine ⟨upperTri_four rfl (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    rfl, fun M hM => ?_⟩
  simp only [ratGeneralZeroABP, List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl | rfl
  · exact upperTri_four rfl (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact upperTri_four rfl (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem ratGeneralX0X1ABP_wellFormed : ratGeneralX0X1ABP.WellFormed := by
  refine ⟨upperTri_three rfl (by decide) rfl rfl rfl rfl rfl rfl, rfl, fun M hM => ?_⟩
  simp only [ratGeneralX0X1ABP, List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl | rfl
  · exact upperTri_three rfl (by decide) rfl rfl rfl rfl rfl rfl
  · exact upperTri_three rfl (by decide) rfl rfl rfl rfl rfl rfl

private theorem ratGeneralX1X0ABP_wellFormed : ratGeneralX1X0ABP.WellFormed := by
  refine ⟨upperTri_three rfl (by decide) rfl rfl rfl rfl rfl rfl, rfl, fun M hM => ?_⟩
  simp only [ratGeneralX1X0ABP, List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl | rfl
  · exact upperTri_three rfl (by decide) rfl rfl rfl rfl rfl rfl
  · exact upperTri_three rfl (by decide) rfl rfl rfl rfl rfl rfl

private theorem ratGeneralConstX0ABP_wellFormed : ratGeneralConstX0ABP.WellFormed := by
  refine ⟨upperTri_three rfl (by decide) rfl rfl rfl rfl rfl rfl, rfl, fun M hM => ?_⟩
  simp only [ratGeneralConstX0ABP, List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl | rfl
  · exact upperTri_three rfl (by decide) rfl rfl rfl rfl rfl rfl
  · exact upperTri_three rfl (by decide) rfl rfl rfl rfl rfl rfl

private theorem ratGeneralDirectX0ABP_wellFormed : ratGeneralDirectX0ABP.WellFormed := by
  refine ⟨upperTri_two rfl (by decide) rfl rfl rfl, rfl, fun M hM => ?_⟩
  simp only [ratGeneralDirectX0ABP, List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl | rfl
  · exact upperTri_two rfl (by decide) rfl rfl rfl
  · exact upperTri_two rfl (by decide) rfl rfl rfl

private theorem ratX0X1_poly :
    NoncommABP.polynomial (K := ℚ) (X := Fin 2) (d := 2) ratX0X1ABP.toNoncommABP =
      ((1 / 2 : ℚ) • (ι ℚ (0 : Fin 2) * ι ℚ 1)) := by
  let A : NoncommABP ℚ (Fin 2) 2 := ratX0X1ABP.toNoncommABP
  change A.polynomial = _
  have hw2 : A.width 2 = 1 := rfl
  have hw1 : A.width 1 = 1 := rfl
  have hw0 : A.width 0 = 1 := rfl
  rw [NoncommABP.polynomial, sum_fin_one hw2, NoncommABP.pre_succ, sum_fin_one hw1,
    NoncommABP.pre_succ, sum_fin_one hw0, NoncommABP.pre_zero, one_mul]
  simp [A, NoncommABP.edge, ratX0X1ABP, NoncommABPRatData.toNoncommABP, Fin.sum_univ_two]

private theorem ratX1X0_poly :
    NoncommABP.polynomial (K := ℚ) (X := Fin 2) (d := 2) ratX1X0ABP.toNoncommABP =
      ((1 / 2 : ℚ) • (ι ℚ (1 : Fin 2) * ι ℚ 0)) := by
  let A : NoncommABP ℚ (Fin 2) 2 := ratX1X0ABP.toNoncommABP
  change A.polynomial = _
  have hw2 : A.width 2 = 1 := rfl
  have hw1 : A.width 1 = 1 := rfl
  have hw0 : A.width 0 = 1 := rfl
  rw [NoncommABP.polynomial, sum_fin_one hw2, NoncommABP.pre_succ, sum_fin_one hw1,
    NoncommABP.pre_succ, sum_fin_one hw0, NoncommABP.pre_zero, one_mul]
  simp [A, NoncommABP.edge, ratX1X0ABP, NoncommABPRatData.toNoncommABP, Fin.sum_univ_two]

private theorem ratZeroABP_poly : ratZeroABP.toNoncommABP.polynomial = 0 := by
  let A : NoncommABP ℚ (Fin 2) 2 := ratZeroABP.toNoncommABP
  change A.polynomial = 0
  have hw2 : A.width 2 = 1 := rfl
  have hw1 : A.width 1 = 2 := rfl
  have hw0 : A.width 0 = 1 := rfl
  rw [NoncommABP.polynomial, sum_fin_one hw2, NoncommABP.pre_succ, sum_fin_two hw1,
    NoncommABP.pre_succ, NoncommABP.pre_succ, sum_fin_one hw0, sum_fin_one hw0,
    NoncommABP.pre_zero, one_mul, one_mul]
  suffices hcancel : (1 / 2 : ℚ) • (ι ℚ (0 : Fin 2) * ι ℚ 1) +
      (-1 / 2 : ℚ) • (ι ℚ (0 : Fin 2) * ι ℚ 1) = 0 by
    simpa [A, NoncommABP.edge, ratZeroABP, NoncommABPRatData.toNoncommABP,
      Fin.sum_univ_two] using hcancel
  rw [← add_smul]
  norm_num

private theorem ratGeneralZeroABP_poly : ratGeneralZeroABP.toGeneralNoncommABP.polynomial = 0 := by
  let G : GeneralNoncommABP ℚ (Fin 2) := ratGeneralZeroABP.toGeneralNoncommABP
  change G.polynomial = 0
  let E : Matrix (Fin 4) (Fin 4) (FreeAlgebra ℚ (Fin 2)) :=
    GeneralNoncommABP.edgeMatrix (R := ℚ) (X := Fin 2) G
  have hpoly : G.polynomial = (∑ r ∈ Finset.range 4, E ^ r) 0 (Fin.last 3) := rfl
  have hE : ∀ i j : Fin 4, E i j =
      GeneralNoncommABP.edge (R := ℚ) (X := Fin 2) G ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩ :=
    fun _ _ => rfl
  rw [hpoly, Matrix.sum_apply, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, pow_succ, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_four,
    hE, GeneralNoncommABP.edge, G, ratGeneralZeroABP, GeneralNoncommABPRatData.toGeneralNoncommABP,
    Fin.sum_univ_two]
  suffices hcancel : (1 / 2 : ℚ) • (ι ℚ (0 : Fin 2) * ι ℚ 1) +
      (-1 / 2 : ℚ) • (ι ℚ (0 : Fin 2) * ι ℚ 1) = 0 by
    simpa using hcancel
  rw [← add_smul]
  norm_num

private theorem ratGeneralX0X1_poly :
    GeneralNoncommABP.polynomial (R := ℚ) (X := Fin 2) ratGeneralX0X1ABP.toGeneralNoncommABP =
      ((1 / 2 : ℚ) • (ι ℚ (0 : Fin 2) * ι ℚ 1)) := by
  let E : Matrix (Fin 3) (Fin 3) (FreeAlgebra ℚ (Fin 2)) :=
    GeneralNoncommABP.edgeMatrix (R := ℚ) (X := Fin 2) ratGeneralX0X1ABP.toGeneralNoncommABP
  have hpoly :
      GeneralNoncommABP.polynomial (R := ℚ) (X := Fin 2) ratGeneralX0X1ABP.toGeneralNoncommABP =
        (∑ r ∈ Finset.range 3, E ^ r) 0 (Fin.last 2) := rfl
  have hE : ∀ i j : Fin 3, E i j =
      GeneralNoncommABP.edge (R := ℚ) (X := Fin 2)
        ratGeneralX0X1ABP.toGeneralNoncommABP ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩ :=
    fun _ _ => rfl
  rw [hpoly, Matrix.sum_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, hE, GeneralNoncommABP.edge,
    ratGeneralX0X1ABP, GeneralNoncommABPRatData.toGeneralNoncommABP, Fin.sum_univ_two]

private theorem ratGeneralX1X0_poly :
    GeneralNoncommABP.polynomial (R := ℚ) (X := Fin 2) ratGeneralX1X0ABP.toGeneralNoncommABP =
      ((1 / 2 : ℚ) • (ι ℚ (1 : Fin 2) * ι ℚ 0)) := by
  let E : Matrix (Fin 3) (Fin 3) (FreeAlgebra ℚ (Fin 2)) :=
    GeneralNoncommABP.edgeMatrix (R := ℚ) (X := Fin 2) ratGeneralX1X0ABP.toGeneralNoncommABP
  have hpoly :
      GeneralNoncommABP.polynomial (R := ℚ) (X := Fin 2) ratGeneralX1X0ABP.toGeneralNoncommABP =
        (∑ r ∈ Finset.range 3, E ^ r) 0 (Fin.last 2) := rfl
  have hE : ∀ i j : Fin 3, E i j =
      GeneralNoncommABP.edge (R := ℚ) (X := Fin 2)
        ratGeneralX1X0ABP.toGeneralNoncommABP ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩ :=
    fun _ _ => rfl
  rw [hpoly, Matrix.sum_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, hE, GeneralNoncommABP.edge,
    ratGeneralX1X0ABP, GeneralNoncommABPRatData.toGeneralNoncommABP, Fin.sum_univ_two]

private theorem half_x0x1_ne_zero :
    ((1 / 2 : ℚ) • (ι ℚ (0 : Fin 2) * ι ℚ 1)) ≠ 0 := by
  intro h0
  have hc := congrArg (coeff (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1)) h0
  rw [map_smul, coeff_mul_mul_of_isHomogeneous _ _ _
    (by simpa using isHomogeneous_ι (0 : Fin 2)), coeff_ι, coeff_ι, Finsupp.single_eq_same,
    Finsupp.single_eq_same, mul_one, smul_eq_mul, mul_one, map_zero] at hc
  norm_num at hc

private theorem half_x0x1_ne_half_x1x0 :
    ((1 / 2 : ℚ) • (ι ℚ (0 : Fin 2) * ι ℚ 1)) ≠ ((1 / 2 : ℚ) • (ι ℚ (1 : Fin 2) * ι ℚ 0)) := by
  intro heq
  have hc := congrArg (coeff (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1)) heq
  rw [map_smul, map_smul,
    coeff_mul_mul_of_isHomogeneous _ _ _ (by simpa using isHomogeneous_ι (0 : Fin 2)),
    coeff_mul_mul_of_isHomogeneous _ _ _ (by simpa using isHomogeneous_ι (1 : Fin 2)),
    coeff_ι, coeff_ι, coeff_ι, Finsupp.single_eq_same, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (fun h => absurd (FreeMonoid.of_injective h) (by decide)),
    mul_one, zero_mul, smul_eq_mul, mul_one, smul_zero] at hc
  norm_num at hc

private theorem ratGeneralConstX0_poly :
    GeneralNoncommABP.polynomial (R := ℚ) (X := Fin 2) ratGeneralConstX0ABP.toGeneralNoncommABP =
      ((1 / 2 : ℚ) • ι ℚ (0 : Fin 2)) := by
  let E : Matrix (Fin 3) (Fin 3) (FreeAlgebra ℚ (Fin 2)) :=
    GeneralNoncommABP.edgeMatrix (R := ℚ) (X := Fin 2) ratGeneralConstX0ABP.toGeneralNoncommABP
  have hpoly :
      GeneralNoncommABP.polynomial (R := ℚ) (X := Fin 2) ratGeneralConstX0ABP.toGeneralNoncommABP =
        (∑ r ∈ Finset.range 3, E ^ r) 0 (Fin.last 2) := rfl
  have hE : ∀ i j : Fin 3, E i j =
      GeneralNoncommABP.edge (R := ℚ) (X := Fin 2)
        ratGeneralConstX0ABP.toGeneralNoncommABP ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩ :=
    fun _ _ => rfl
  rw [hpoly, Matrix.sum_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, hE, GeneralNoncommABP.edge,
    ratGeneralConstX0ABP, GeneralNoncommABPRatData.toGeneralNoncommABP, Fin.sum_univ_two,
    Algebra.smul_def]

private theorem ratGeneralDirectX0_poly :
    GeneralNoncommABP.polynomial (R := ℚ) (X := Fin 2) ratGeneralDirectX0ABP.toGeneralNoncommABP =
      ((1 / 2 : ℚ) • ι ℚ (0 : Fin 2)) := by
  let E : Matrix (Fin 2) (Fin 2) (FreeAlgebra ℚ (Fin 2)) :=
    GeneralNoncommABP.edgeMatrix (R := ℚ) (X := Fin 2) ratGeneralDirectX0ABP.toGeneralNoncommABP
  have hpoly :
      GeneralNoncommABP.polynomial (R := ℚ) (X := Fin 2)
          ratGeneralDirectX0ABP.toGeneralNoncommABP =
        (∑ r ∈ Finset.range 2, E ^ r) 0 (Fin.last 1) := rfl
  have hE : ∀ i j : Fin 2, E i j =
      GeneralNoncommABP.edge (R := ℚ) (X := Fin 2)
        ratGeneralDirectX0ABP.toGeneralNoncommABP ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩ :=
    fun _ _ => rfl
  rw [hpoly, Matrix.sum_apply, Finset.sum_range_succ, Finset.sum_range_one]
  simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, hE, GeneralNoncommABP.edge,
    ratGeneralDirectX0ABP, GeneralNoncommABPRatData.toGeneralNoncommABP]

private theorem layered_pair_not_mem_of_eq {P : NoncommABPRatPairData}
    {L R : NoncommABPRatData} (hL : P.lhs = L) (hR : P.rhs = R)
    (hne : ¬ HEq L.toNoncommABP.polynomial R.toNoncommABP.polynomial) :
    P ∉ NoncommABPEquivRat := by
  intro h
  have h1 : HEq L.toNoncommABP.polynomial P.lhs.toNoncommABP.polynomial := by
    cases hL
    rfl
  have h3 : HEq P.rhs.toNoncommABP.polynomial R.toNoncommABP.polynomial := by
    cases hR
    rfl
  exact hne (h1.trans ((heq_of_eq h.2.2).trans h3))

private theorem general_pair_mem_of_eq {P : GeneralNoncommABPRatPairData}
    {L R : GeneralNoncommABPRatData} (hL : P.lhs = L) (hR : P.rhs = R)
    (hLwf : L.WellFormed) (hRwf : R.WellFormed)
    (heq : HEq L.toGeneralNoncommABP.polynomial R.toGeneralNoncommABP.polynomial) :
    P ∈ GeneralNoncommABPEquivRat := by
  have h1 : HEq P.lhs.toGeneralNoncommABP.polynomial L.toGeneralNoncommABP.polynomial := by
    cases hL
    rfl
  have h3 : HEq R.toGeneralNoncommABP.polynomial P.rhs.toGeneralNoncommABP.polynomial := by
    cases hR
    rfl
  exact ⟨hL ▸ hLwf, hR ▸ hRwf, eq_of_heq (h1.trans (heq.trans h3))⟩

private theorem general_pair_not_mem_of_eq {P : GeneralNoncommABPRatPairData}
    {L R : GeneralNoncommABPRatData} (hL : P.lhs = L) (hR : P.rhs = R)
    (hne : ¬ HEq L.toGeneralNoncommABP.polynomial R.toGeneralNoncommABP.polynomial) :
    P ∉ GeneralNoncommABPEquivRat := by
  intro h
  have h1 : HEq L.toGeneralNoncommABP.polynomial P.lhs.toGeneralNoncommABP.polynomial := by
    cases hL
    rfl
  have h3 : HEq P.rhs.toGeneralNoncommABP.polynomial R.toGeneralNoncommABP.polynomial := by
    cases hR
    rfl
  exact hne (h1.trans ((heq_of_eq h.2.2).trans h3))

/-- Serialized layered and general ABP PIT/equivalence over `ℚ` accept cancelling and
constant-edge-equivalent rational fixtures, reject well-formed non-zero / non-commutative ones,
and all four languages lie in `Cslib.Complexity.P`. -/
theorem test_rat_mem_P :
    (∃ A, A ∈ NoncommABPPITRat) ∧
      (∃ A, A.WellFormed ∧ A ∉ NoncommABPPITRat) ∧
      (∃ P, P ∈ NoncommABPEquivRat) ∧
      (∃ P, P.lhs.WellFormed ∧ P.rhs.WellFormed ∧ P ∉ NoncommABPEquivRat) ∧
      (∃ G, G ∈ GeneralNoncommABPPITRat) ∧
      (∃ G, G.WellFormed ∧ G ∉ GeneralNoncommABPPITRat) ∧
      (∃ P, P ∈ GeneralNoncommABPEquivRat) ∧
      (∃ P, P.lhs.WellFormed ∧ P.rhs.WellFormed ∧ P ∉ GeneralNoncommABPEquivRat) ∧
      NoncommABPPITRat ∈ Cslib.Complexity.P encNoncommABPRatData ∧
      NoncommABPEquivRat ∈ Cslib.Complexity.P encNoncommABPRatPairData ∧
      GeneralNoncommABPPITRat ∈ Cslib.Complexity.P encGeneralNoncommABPRatData ∧
      GeneralNoncommABPEquivRat ∈ Cslib.Complexity.P encGeneralNoncommABPRatPairData := by
  let zeroPair : NoncommABPRatPairData :=
    ⟨2, 2, [1, 2, 1], ratZeroABP.weights, [1, 1, 1],
      [ [ [[(0 : ℚ)]], [[0]] ], [ [[0]], [[0]] ] ]⟩
  let negLayeredPair : NoncommABPRatPairData :=
    ⟨2, 2, [1, 1, 1], ratX0X1ABP.weights, [1, 1, 1], ratX1X0ABP.weights⟩
  let posGenPair : GeneralNoncommABPRatPairData :=
    ⟨2, 1, ratGeneralConstX0ABP.constRows, ratGeneralConstX0ABP.varMats,
      0, ratGeneralDirectX0ABP.constRows, ratGeneralDirectX0ABP.varMats⟩
  let negGenPair : GeneralNoncommABPRatPairData :=
    ⟨2, 1, ratGeneralX0X1ABP.constRows, ratGeneralX0X1ABP.varMats,
      1, ratGeneralX1X0ABP.constRows, ratGeneralX1X0ABP.varMats⟩
  have hpairZ : zeroPair ∈ NoncommABPEquivRat := by
    refine ⟨ratZeroABP_wellFormed, ⟨rfl, rfl, rfl, rfl, fun k hk => by
        have hk2 : k < 2 := hk
        rcases k with _ | _ | k
        · decide
        · decide
        · omega⟩, ?_⟩
    change ratZeroABP.toNoncommABP.polynomial = zeroPair.rhs.toNoncommABP.polynomial
    let B : NoncommABP ℚ (Fin 2) 2 := zeroPair.rhs.toNoncommABP
    have hB : B.polynomial = 0 := by
      have hw2 : B.width 2 = 1 := rfl
      have hw1 : B.width 1 = 1 := rfl
      rw [NoncommABP.polynomial, sum_fin_one hw2, NoncommABP.pre_succ, sum_fin_one hw1]
      simp [B, NoncommABP.edge, zeroPair, NoncommABPRatPairData.rhs, NoncommABPRatData.toNoncommABP]
    exact ratZeroABP_poly.trans hB.symm
  have hpairGenConst : posGenPair ∈ GeneralNoncommABPEquivRat :=
    general_pair_mem_of_eq (L := ratGeneralConstX0ABP) (R := ratGeneralDirectX0ABP) rfl rfl
      ratGeneralConstX0ABP_wellFormed ratGeneralDirectX0ABP_wellFormed
      (heq_of_eq (ratGeneralConstX0_poly.trans ratGeneralDirectX0_poly.symm))
  have hnegLayered : negLayeredPair ∉ NoncommABPEquivRat :=
    layered_pair_not_mem_of_eq (L := ratX0X1ABP) (R := ratX1X0ABP) rfl rfl fun h =>
      half_x0x1_ne_half_x1x0 (by
        have h2 : NoncommABP.polynomial (K := ℚ) (X := Fin 2) (d := 2) ratX0X1ABP.toNoncommABP =
            NoncommABP.polynomial (K := ℚ) (X := Fin 2) (d := 2) ratX1X0ABP.toNoncommABP :=
          eq_of_heq h
        rw [ratX0X1_poly, ratX1X0_poly] at h2
        exact h2)
  have hnegGen : negGenPair ∉ GeneralNoncommABPEquivRat :=
    general_pair_not_mem_of_eq (L := ratGeneralX0X1ABP) (R := ratGeneralX1X0ABP) rfl rfl fun h =>
      half_x0x1_ne_half_x1x0 (by
        have h2 : GeneralNoncommABP.polynomial (R := ℚ) (X := Fin 2)
              ratGeneralX0X1ABP.toGeneralNoncommABP =
            GeneralNoncommABP.polynomial (R := ℚ) (X := Fin 2)
              ratGeneralX1X0ABP.toGeneralNoncommABP := eq_of_heq h
        rw [ratGeneralX0X1_poly, ratGeneralX1X0_poly] at h2
        exact h2)
  refine ⟨⟨ratZeroABP, ratZeroABP_wellFormed, ratZeroABP_poly⟩,
    ⟨ratX0X1ABP, ratX0X1ABP_wellFormed, fun h => half_x0x1_ne_zero ?_⟩,
    ⟨zeroPair, hpairZ⟩,
    ⟨negLayeredPair, ratX0X1ABP_wellFormed, ratX1X0ABP_wellFormed, hnegLayered⟩,
    ⟨ratGeneralZeroABP, ratGeneralZeroABP_wellFormed, ratGeneralZeroABP_poly⟩,
    ⟨ratGeneralX0X1ABP, ratGeneralX0X1ABP_wellFormed, fun h => half_x0x1_ne_zero ?_⟩,
    ⟨posGenPair, hpairGenConst⟩,
    ⟨negGenPair, ratGeneralX0X1ABP_wellFormed, ratGeneralX1X0ABP_wellFormed, hnegGen⟩,
    noncommABPPITRat_mem_P, noncommABPEquivRat_mem_P,
    generalNoncommABPPITRat_mem_P, generalNoncommABPEquivRat_mem_P⟩
  · have h2 : NoncommABP.polynomial (K := ℚ) (X := Fin 2) (d := 2)
        ratX0X1ABP.toNoncommABP = 0 := h.2
    rw [ratX0X1_poly] at h2
    exact h2
  · have h2 : GeneralNoncommABP.polynomial (R := ℚ) (X := Fin 2)
        ratGeneralX0X1ABP.toGeneralNoncommABP = 0 := h.2
    rw [ratGeneralX0X1_poly] at h2
    exact h2

end CslibFrontierTests.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT
