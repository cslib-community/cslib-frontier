/-
Copyright (c) 2026 Anton Kovsharov, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Foundations.Combinatorics.ReplacementCounting
import CslibFrontier.Foundations.Combinatorics.ReplacementDesignBridge
import CslibFrontier.Foundations.Combinatorics.SharedSummaries
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-!
# Concrete and boundary tests for replacement designs and counting assembly

Exercises `Cslib.ReplacementCounting.subsetPairCount`, `intMeasurementBox`, `Design`,
`targetPolynomial`, restricted-slice measurement-fiber factorization, and confluent Hermite jet
recovery on concrete nonvacuous instances and boundary cases.
-/

namespace CslibFrontierTests.ReplacementCounting

open Finset Cslib Cslib.ReplacementCounting
open scoped BigOperators

/-! ### 1. Concrete subset-pair counts and weighted binomial inequalities -/

/-- Exact values on `n = 3`: `C_0 = 1`, strict truncation `C_1 = 7 < 27`, `C_2 = 19`, `C_3 = 27`. -/
example :
    subsetPairCount 3 0 = 1 ∧ subsetPairCount 3 1 = 7 ∧
      subsetPairCount 3 2 = 19 ∧ subsetPairCount 3 3 = 27 := by decide

/-- Concrete subset-pair enumeration on `Fin 3` at truncation `q = 1` has cardinality `7`. -/
example : #{p : Finset (Fin 3) × Finset (Fin 3) | #p.1 ≤ 1 ∧ p.2 ⊆ p.1} = 7 := by
  rw [card_subsetPairs_eq_subsetPairCount]; decide

/-- Concrete check of equation (3.15) at `η = 1 / 2` (`R = 1, Q = 2`), `n = 3`, `q = 1`. -/
example :
    ((1 / 2 : ℝ) ^ 1 * (subsetPairCount 3 1 : ℝ) ≤ (1 + 2 * (1 / 2 : ℝ)) ^ 3) ∧
      ((subsetPairCount 3 1 : ℝ) ≤ (1 / (1 / 2 : ℝ)) ^ 1 * (1 + 2 * (1 / 2 : ℝ)) ^ 3) ∧
      ((subsetPairCount 3 1 : ℝ) ≤ ((2 : ℝ) / 1) ^ 1 * (1 + 2 * ((1 : ℝ) / 2)) ^ 3) :=
  ⟨pow_mul_subsetPairCount_le (by norm_num) (by norm_num) 3 1,
    subsetPairCount_le_one_div_pow_mul (by norm_num) (by norm_num) 3 1,
    by simpa only [Nat.cast_one, Nat.cast_ofNat] using
      subsetPairCount_le_ratio_pow (R := 1) (Q := 2) (le_refl 1) (by decide) 3 1⟩

/-- Necessity of `η ≤ 1` in `pow_mul_subsetPairCount_le`: for `η = 2`, `n = 1`, `q = 2`,
`η ^ q * C_q = 4 * 3 = 12 > 5 = (1 + 2 * η) ^ n`. -/
example : ¬ ((2 : ℝ) ^ 2 * (subsetPairCount 1 2 : ℝ) ≤ (1 + 2 * (2 : ℝ)) ^ 1) := by
  rw [show subsetPairCount 1 2 = 3 by decide]; norm_num

/-! ### 2. Signed integer measurement boxes -/

/-- A signed 1-row matrix `(2, -2)` of `ℓ₁`-norm `4` maps Boolean inputs into `[-4, 4]` (size `9`),
realizing negative (`-2`) and positive (`2`) boundary summaries. -/
def signedRow : Fin 1 → Fin 2 → ℤ := fun _ => ![2, -2]

private theorem signedRow_l1 (k : Fin 1) : (∑ i : Fin 2, (signedRow k i).natAbs) ≤ 4 := by
  fin_cases k; decide

example :
    #(intMeasurementBox 4 1) = 9 ∧
      (fun k => ∑ i : Fin 2, signedRow k i * BitString.bitVal ℤ (![false, true] i)) ∈
        intMeasurementBox 4 1 ∧
      (∑ i : Fin 2, signedRow 0 i * BitString.bitVal ℤ (![false, true] i)) = -2 ∧
      (∑ i : Fin 2, signedRow 0 i * BitString.bitVal ℤ (![true, false] i)) = 2 :=
  ⟨by simp only [card_intMeasurementBox]; norm_num,
    boolean_mulVec_mem_intMeasurementBox signedRow_l1 ![false, true], by decide, by decide⟩

/-! ### 3. Concrete `r = 2, Q = 2, R = 1` replacement design with quadratic `H(T)` -/

/-- Two unary factors on `Fin 2`: factor `0` reads `x_0`, factor `1` reads `x_1`. -/
def twoScope (f : Fin 2) (_ : Unit) : Fin 2 := f

/-- Number of measurement rows per `(t, g)`: `1` when `t = g` and `0` otherwise. -/
def twoNumRows (t g : Fin 2) : ℕ := if t = g then 1 else 0

/-- Measurement matrices of `ℓ₁`-norm `1`: `C_{0,0}` measures `x_0` and `C_{1,1}` measures `x_1`. -/
def twoMatrix (t g : Fin 2) (_ : Fin (twoNumRows t g)) (i : Fin 2) : ℤ :=
  if t = g ∧ i = g then 1 else 0

/-- Degree-1 replacement rows: `P_0() = (1 + T, 0)` and `P_1() = (T, 1 + T)`. -/
noncomputable def twoRow (f : Fin 2) (_ : Unit) (i : Fin 2) : Polynomial ℚ :=
  match f, i with
  | ⟨0, _⟩, ⟨0, _⟩ => 1 + Polynomial.X
  | ⟨0, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩ => Polynomial.X
  | ⟨1, _⟩, ⟨1, _⟩ => 1 + Polynomial.X

/-- Concrete `(r = 2, τ = 1/2, D = 1)` replacement design at `Q = 2` nodes `![1, 2]` with `R = 1`.
-/
noncomputable def twoGroupDesign :
    Design (Fin 2) (univ : Finset (Fin 2)) (fun _ => Unit) twoScope 2 2 1 1 (1 / 2) where
  two_le_r := le_refl 2
  one_le_D := le_refl 1
  one_le_R := le_refl 1
  R_lt_Q := by decide
  τ_pos := by norm_num
  τ_le_half := le_refl _
  nodes := ![1, 2]
  nodes_injective := by decide
  nodes_ne_zero t := by fin_cases t <;> decide
  varGroup _ i := i
  card_varGroup_le t g := by fin_cases t <;> fin_cases g <;> decide
  factorGroup f t :=
    match f, t with
    | ⟨0, _⟩, _ => 0
    | ⟨1, _⟩, ⟨0, _⟩ => 1
    | ⟨1, _⟩, ⟨1, _⟩ => 0
  numRows := twoNumRows
  sum_numRows_le t := by fin_cases t <;> norm_num [twoNumRows, Fin.sum_univ_two]
  matrix := twoMatrix
  matrix_support t g k i hne := by
    simp only [twoMatrix]
    split_ifs with h
    · exact absurd h.2 hne
    · rfl
  row_l1_le t g k := by fin_cases t <;> fin_cases g <;> fin_cases k <;> decide
  row := twoRow
  row_eval_zero f _ v i := by
    fin_cases v
    fin_cases f <;> fin_cases i <;>
      simp only [twoRow, twoScope, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
        Polynomial.eval_zero, add_zero, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        one_ne_zero, zero_ne_one]
  row_natDegree_le f _ v i := by
    fin_cases v
    have h1X : (1 + Polynomial.X : Polynomial ℚ).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      simp only [Polynomial.natDegree_one, Polynomial.natDegree_X]; omega
    fin_cases f <;> fin_cases i
    · exact h1X
    · simp only [twoRow, Polynomial.natDegree_zero, Nat.zero_le]
    · simp only [twoRow, Polynomial.natDegree_X, le_refl]
    · exact h1X
  kernel_zero t f _ v g hne ξ hsupp hmeas := by
    fin_cases v
    fin_cases f <;> fin_cases t <;> fin_cases g
    all_goals try exact absurd rfl hne
    · rw [Fin.sum_univ_two, hsupp 0 (by decide)]
      simp only [twoRow, mul_zero, Polynomial.eval_zero, zero_mul, add_zero]
    · rw [Fin.sum_univ_two, hsupp 0 (by decide)]
      simp only [twoRow, mul_zero, Polynomial.eval_zero, zero_mul, add_zero]
    · have hm := hmeas ⟨0, by decide⟩
      rw [Fin.sum_univ_two, hsupp 1 (by decide)] at hm ⊢
      norm_num [twoMatrix] at hm; rw [hm, mul_zero, mul_zero, add_zero]
    · have hm := hmeas ⟨0, by decide⟩
      rw [Fin.sum_univ_two, hsupp 0 (by decide)] at hm ⊢
      norm_num [twoMatrix] at hm; rw [hm, mul_zero, mul_zero, add_zero]

/-- Conjunction factors `Φ_0(y) = y` and `Φ_1(y) = y`, counting `{x ∈ {0,1}^2 | x_0 ∧ x_1}`. -/
noncomputable def andFactors (_ : Fin 2) : MvPolynomial Unit ℚ := MvPolynomial.X ()

private theorem totalDegree_lifted_andFactors :
    (liftedFactorProduct (univ : Finset (Fin 2)) andFactors).totalDegree ≤ 2 := by
  refine (totalDegree_liftedFactorProduct_le _ _).trans ?_
  rw [Fin.sum_univ_two]; simp only [andFactors, MvPolynomial.totalDegree_X]; decide

private theorem univ_fin2_bool :
    (univ : Finset (Fin 2 → Bool)) =
      {![false, false], ![false, true], ![true, false], ![true, true]} := by decide

/-- On `{0, 1}^2`, `targetSum` for `x_0 * x_1` equals `1`. -/
theorem targetSum_andFactors_eq_one :
    targetSum (univ : Finset (Fin 2)) twoScope andFactors = 1 := by
  unfold targetSum andFactors twoScope
  rw [univ_fin2_bool]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  norm_num [Fin.prod_univ_two, BitString.bitVal]

/-- `twoGroupDesign.targetPoly andFactors` equals `1 + 4T + 3T^2`, evaluating to `1` at `0`, `8` at
`1`, and `21` at `2` with exact `natDegree = 2 = d * R`. -/
example :
    (twoGroupDesign.targetPoly andFactors).eval 0 = 1 ∧
      (twoGroupDesign.targetPoly andFactors).eval 1 = 8 ∧
      (twoGroupDesign.targetPoly andFactors).eval 2 = 21 ∧
      (twoGroupDesign.targetPoly andFactors).natDegree = 2 := by
  have h0 : (twoGroupDesign.targetPoly andFactors).eval 0 = 1 := by
    rw [twoGroupDesign.eval_zero_targetPoly, targetSum_andFactors_eq_one]
  have hpoly : twoGroupDesign.targetPoly andFactors =
      1 + Polynomial.C 4 * Polynomial.X + Polynomial.C 3 * Polynomial.X ^ 2 := by
    unfold Design.targetPoly targetPolynomial andFactors replacementEval Design.rowIn
      twoGroupDesign twoRow
    rw [univ_fin2_bool]
    repeat rw [sum_insert (by decide)]
    rw [sum_singleton]
    simp only [Fin.prod_univ_two, Fin.sum_univ_two, Fin.isValue, MvPolynomial.eval₂_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      BitString.bitVal_false, BitString.bitVal_true, map_zero, map_one,
      Polynomial.map_add, Polynomial.map_one, Polynomial.map_X, Polynomial.map_zero,
      map_ofNat]
    ring
  refine ⟨h0, ?_, ?_, ?_⟩
  · rw [hpoly]; norm_num
  · rw [hpoly]; norm_num
  · refine le_antisymm (twoGroupDesign.natDegree_targetPoly_le andFactors
      totalDegree_lifted_andFactors) ?_
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [hpoly]
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow, ↓reduceIte, OfNat.ofNat_ne_zero]
    norm_num

/-- **End-to-end Hermite jet recovery**: `targetSum = 1` is recovered from the canonical order-`2`
Taylor jets (`jetOrder (2 * 1) 2 = 2`) at `nodes = ![1, 2]`. -/
example :
    ((Polynomial.hermiteMatrix twoGroupDesign.nodes (jetOrder (2 * 1) 2)).det : ℚ)⁻¹ •
      (((Polynomial.hermiteMatrix twoGroupDesign.nodes (jetOrder (2 * 1) 2)).map
          (Int.cast : ℤ → ℚ)).updateCol
        (⟨0, twoGroupDesign.Q_pos⟩, ⟨0, jetOrder_pos _ _⟩)
        (Polynomial.taylorJet (fun i => (twoGroupDesign.nodes i : ℚ)) (jetOrder (2 * 1) 2)
          (twoGroupDesign.targetPoly andFactors))).det = 1 := by
  rw [← twoGroupDesign.targetSum_eq_of_taylorJet_jetOrder ℚ andFactors
    totalDegree_lifted_andFactors, targetSum_andFactors_eq_one]

/-- Exact Lemma 3.2 two-pass local-cube scan count on `twoGroupDesign` at node `0`:
`2 * (2 * 1 + 1)^1 * (2^1 + 2^1) = 24`. -/
example :
    2 * #(twoGroupDesign.measurementBox 0) *
      (∑ g : Fin 2, Fintype.card (twoGroupDesign.LocalCube 0 g)) = 24 := by
  rw [twoGroupDesign.two_mul_card_measurementBox_mul_sum_card_localCube 0]
  have hg0 : #(twoGroupDesign.groupSet 0 0) = 1 := by decide
  have hg1 : #(twoGroupDesign.groupSet 0 1) = 1 := by decide
  rw [Fin.sum_univ_two, Fin.sum_univ_two, hg0, hg1]
  norm_num [twoGroupDesign, twoNumRows]

/-- Valid unrestricted representative selector for `twoGroupDesign` at node `t = 0`:
picks `false` on the unmeasured group `1` (violating `x_1 = true` when `E = {1}`) and decodes the
single bit on group `0` from `y 0 0`. -/
def nodeZeroRep (y : ∀ g : Fin 2, Fin (twoGroupDesign.numRows 0 g) → ℤ)
    (_ : ∀ g, ∃ u : twoGroupDesign.LocalCube 0 g, twoGroupDesign.localMeasure 0 g u = y g)
    (g : Fin 2) : twoGroupDesign.LocalCube 0 g :=
  match g with
  | ⟨0, _⟩ => fun _ => decide (y 0 ⟨0, by decide⟩ = 1)
  | ⟨1, _⟩ => fun _ => false

private theorem nodeZeroRep_valid (y : ∀ g : Fin 2, Fin (twoGroupDesign.numRows 0 g) → ℤ)
    (hy : ∀ g, ∃ u : twoGroupDesign.LocalCube 0 g, twoGroupDesign.localMeasure 0 g u = y g)
    (g : Fin 2) : twoGroupDesign.localMeasure 0 g (nodeZeroRep y hy g) = y g := by
  fin_cases g
  · obtain ⟨u, hu⟩ := hy 0
    funext k
    fin_cases k
    have hu0 := congrFun hu ⟨0, by decide⟩
    have hcard : (univ : Finset {i : Fin 2 // twoGroupDesign.varGroup 0 i = 0}) =
        {⟨0, rfl⟩} := by decide
    rw [Design.localMeasure, hcard, sum_singleton] at hu0 ⊢
    change twoMatrix 0 0 ⟨0, by decide⟩ 0 * BitString.bitVal ℤ (u ⟨0, rfl⟩) =
      y 0 ⟨0, by decide⟩ at hu0
    change twoMatrix 0 0 ⟨0, by decide⟩ 0 *
      BitString.bitVal ℤ (decide (y 0 ⟨0, by decide⟩ = 1)) = y 0 ⟨0, by decide⟩
    norm_num [twoMatrix] at hu0 ⊢
    cases h : u ⟨0, rfl⟩ <;>
      simp only [h, BitString.bitVal_false, BitString.bitVal_true] at hu0 <;>
      rw [← hu0] <;> decide
  · funext k; exact Fin.elim0 k

/-- Representative `nodeZeroRep` lies outside `restrictedLocalCube 0 {1} 1` (since it picks
`false` on group `1`), yet `sum_restricted_shiftedFactor_eq_sum_measurement_fibers` still computes
the exact restricted Taylor-shifted sum on `{x | x_1 = true}`. -/
example :
    nodeZeroRep (fun g k => match g with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => Fin.elim0 k)
        (fun g => by
          fin_cases g
          · refine ⟨fun _ => true, funext fun k => ?_⟩; fin_cases k; decide
          · exact ⟨fun _ => false, funext fun k => Fin.elim0 k⟩) 1 ∉
      twoGroupDesign.restrictedLocalCube 0 {1} 1 ∧
    (∑ y ∈ twoGroupDesign.measurementBox 0,
        SharedSummaries.fiberContribution (twoGroupDesign.localMeasure 0)
          (twoGroupDesign.restrictedLocalCube 0 {1})
          (twoGroupDesign.groupedFactor (twoGroupDesign.shiftedFactorEval andFactors 0 {0}) 0)
          nodeZeroRep y).eval 0 = 6 := by
  refine ⟨?_, ?_⟩
  · intro hmem
    have h1 := (mem_filter.mp hmem).2 ⟨1, rfl⟩ (mem_singleton_self 1)
    simp only [nodeZeroRep, Bool.false_eq_true] at h1
  · rw [← twoGroupDesign.sum_restricted_shiftedFactor_eq_sum_measurement_fibers andFactors 0 {1}
      {0} nodeZeroRep nodeZeroRep_valid]
    trans (∑ x ∈ ({![false, true], ![true, true]} : Finset (Fin 2 → Bool)),
        ∏ f ∈ univ, twoGroupDesign.shiftedFactorEval andFactors 0 {0} f
          (fun v => twoGroupDesign.evalRow 0 f v x)).eval 0
    · congr 2; decide
    · rw [sum_insert (by decide), sum_singleton, Polynomial.eval_add]
      simp only [Fin.prod_univ_two, Fin.isValue, Design.shiftedFactorEval, andFactors,
        MvPolynomial.eval₂_X, sum_singleton, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_sub, Polynomial.taylor_eval, zero_add, sub_self,
        add_zero]
      norm_num [Design.evalRow, Design.evalRowRat, twoGroupDesign, twoRow,
        Fin.sum_univ_two, BitString.bitVal]

/-! ### 4. Boundary and degenerate cases -/

/-- Empty factor set `s = ∅`: every Boolean assignment contributes `1`, so `targetSum = 2 ^ n`. -/
example :
    targetSum (ι := Fin 3) (F := Fin 0) (A := ℚ) (κ := fun _ => Unit)
      ∅ (fun f => f.elim0) (fun f => f.elim0) = 8 := by
  simp only [targetSum, prod_empty, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul]
  norm_num

/-- Empty variable set `ι = Fin 0`: there is a single empty Boolean assignment `Fin.elim0`. -/
example :
    targetSum (ι := Fin 0) (F := Fin 1) (A := ℚ) (κ := fun _ => Fin 0)
      {0} (fun _ v => v.elim0) (fun _ => MvPolynomial.C 7) = 7 := by
  simp only [targetSum, prod_singleton, MvPolynomial.eval_C, sum_const, card_univ,
    Fintype.card_fun, Fintype.card_fin, pow_zero, nsmul_eq_mul]
  norm_num

/-- Zero ring `ZMod 1`: `eval_zero_targetPolynomial` holds without `[Nontrivial A]`. -/
example :
    (targetPolynomial (ι := Fin 1) (F := Fin 1) (A := ZMod 1) (κ := fun _ => Unit)
      {0} (fun _ => MvPolynomial.X ()) (fun _ _ _ => 1)).eval 0 =
    targetSum (ι := Fin 1) (F := Fin 1) (A := ZMod 1) (κ := fun _ => Unit)
      {0} (fun _ _ => 0) (fun _ => MvPolynomial.X ()) :=
  eval_zero_targetPolynomial _ _ _ _ fun _ _ _ _ => Subsingleton.elim _ _

end CslibFrontierTests.ReplacementCounting

/-! ## Consolidated tests from `Combinatorics/ReplacementDesignBridge.lean` -/

/-!
# Tests for `CslibFrontier.Foundations.Combinatorics.ReplacementDesignBridge`

Concrete smoke tests and nonvacuous witnesses for `nodeInt`, `ReplacementDesign.toCountingDesign`,
`threeTermExponent`, `Design.domainExaminationBound_le_mul_exp_threeTermExponent`, and
`exists_countingDesign_of_scopes`.
-/

noncomputable section

namespace Cslib.LinearAlgebra.ReplacementDesignBridgeTests

open Finset Matrix Polynomial
open scoped BigOperators
open Cslib.BalancedSchedules Cslib.ReplacementCounting

/-- Concrete check of `nodeInt` values `{1, 2, 3}` on `Fin 3` and their rational casts to
`nodePoint`. -/
example :
    nodeInt (0 : Fin 3) = 1 ∧
      nodeInt (1 : Fin 3) = 2 ∧
      nodeInt (2 : Fin 3) = 3 ∧
      (∀ t : Fin 3, (nodeInt t : ℚ) = nodePoint t) := by
  refine ⟨by decide, by decide, by decide, cast_nodeInt_rat⟩

/-- Singleton-scope family on `Fin n`, where factor `f : Fin n` has scope `{f}` (`b = 1, w = 1,
M = n`). -/
def singletonScope (n : ℕ) (f : Fin n) : Finset (Fin n) :=
  {f}

theorem sum_card_singletonScope (n : ℕ) :
    (∑ f : Fin n, #(singletonScope n f)) = n := by
  simp [singletonScope]

theorem var_deg_singletonScope (n : ℕ) (v : Fin n) :
    #{f : Fin n | v ∈ singletonScope n f} ≤ 1 := by
  have hEq : univ.filter (fun f : Fin n => v ∈ singletonScope n f) = {v} := by
    ext f
    simp [singletonScope, eq_comm]
  rw [hEq, card_singleton]

/-- Nonvacuous singleton-scope fixture on `n = 16384` variables (`b = 1, w = 1, M = 16384`) at
`Q = 3, r = 2, A₀ = 0, R = 2, τ = 1 / 2` exercising `exists_countingDesign_of_scopes`,
`toCountingDesign`, Lemma 4.6 denominator clearing, and the `ℓ₁` coefficient norm bound. -/
theorem exists_countingDesign_singletonScope {n : ℕ} (hn : n = 16384) (s : Finset (Fin n)) :
    ∃ D : ReplacementDesign (singletonScope n) 3 2 0 2 (1 / 2),
      Nonempty
        (Design (Fin n) s (fun f => {v : Fin n // v ∈ singletonScope n f})
          (fun _ v => v.val) 2 3 2 (2 ^ (2 * 3)) ((1 / 2 : ℚ) : ℝ)) ∧
      D.h * 2 ^ (2 * 3) ≤ 2 * ∑ f : Fin n, #(singletonScope n f) ∧
      (∀ (f : Fin n) (v : {v : Fin n // v ∈ singletonScope n f}) (i : Fin n),
        (varReplacementRowScaledInt 3 2 0 2 D.place (scopeVarOf (singletonScope n)) ⟨f, v⟩ i).map
            (Int.castRingHom ℚ) =
          (commonDenom 3 2 : ℚ) •
            (D.toCountingDesign s (by decide) (by decide) (by decide)
              (by norm_num) (by norm_num)).row f v i) ∧
      (∀ (f : Fin n) (v : {v : Fin n // v ∈ singletonScope n f}),
        (∑ i : Fin n,
          ((varReplacementRowScaledInt 3 2 0 2 D.place
            (scopeVarOf (singletonScope n)) ⟨f, v⟩ i).coeffNorm1 : ℤ)) ≤
          (commonDenom 3 2 : ℤ) * (1 + (1 + 2 ^ 3) * (2 : ℤ) * (4 * (3 : ℤ)) ^ (2 - 1))) := by
  have hcard : #(measurementIndices 3 2 0 2) = 10 := by
    rw [card_measurementIndices_eq]
    decide
  obtain ⟨D, hM, hhD, _, hmap, hnorm⟩ :=
    exists_countingDesign_of_scopes (singletonScope n) s
      (Q := 3) (r := 2) (A₀ := 0) (R := 2) (b := 1) (w := 1) (τ := 1 / 2)
      (by omega) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by omega)
      (var_deg_singletonScope n)
      (fun f => by simp [singletonScope])
      (by rw [sum_card_singletonScope, one_mul])
      (by rw [sum_card_singletonScope]; omega)
      (by omega)
      (by rw [binomTailProb_eq_div 3 2 0 2 (by decide), hcard]; norm_num)
  exact ⟨D, hM, hhD, hmap, hnorm⟩

/-- End-to-end check that the induced `Design` on `singletonScope n` (`n = 16384`) recovers
`targetSum` at `T = 0`, satisfies the sharpened `d * (R - 1)` degree bound, and satisfies the
three-term exponential domain-examination bound of equation (3.16). -/
example {n : ℕ} (hn : n = 16384) (s : Finset (Fin n))
    (Φ : ∀ f : Fin n, MvPolynomial {v : Fin n // v ∈ singletonScope n f} ℚ)
    {d : ℕ} (hd : (liftedFactorProduct s Φ).totalDegree ≤ d)
    (hd_lin : (d : ℝ) ≤ 1 * (Fintype.card (Fin n) : ℝ)) :
    ∃ (D : ReplacementDesign (singletonScope n) 3 2 0 2 (1 / 2)),
      let M := D.toCountingDesign s (by decide) (by decide) (by decide)
        (by norm_num) (by norm_num)
      (M.targetPoly Φ).eval 0 =
        targetSum s (fun f (v : {v : Fin n // v ∈ singletonScope n f}) => v.val) Φ ∧
      (M.targetPoly Φ).natDegree ≤ d * 1 ∧
      0 < threeTermExponent 2 3 2 (2 ^ (2 * 3)) ((1 / 2 : ℚ) : ℝ) ∧
      (∑ t : Fin 3,
          (#{p : Finset (Fin n) × Finset (Fin n) | #p.1 ≤ (d * 2) / 3 ∧ p.2 ⊆ p.1} : ℝ) *
            (2 * (#(M.measurementBox t) : ℝ) *
              ∑ g : Fin 2, (Fintype.card (M.LocalCube t g) : ℝ))) ≤
        2 * ((3 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) *
          Real.exp ((1 + 4) * (Fintype.card (Fin n) : ℝ) *
            threeTermExponent 2 3 2 (2 ^ (2 * 3)) ((1 / 2 : ℚ) : ℝ)) := by
  obtain ⟨D, _, _, _, _⟩ := exists_countingDesign_singletonScope hn s
  let M := D.toCountingDesign s (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  exact ⟨D, M.eval_zero_targetPoly Φ,
    D.toCountingDesign_natDegree_targetPoly_le_mul_pred s (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) Φ hd,
    M.threeTermExponent_pos,
    M.domainExaminationBound_div_le_mul_exp_threeTermExponent (by norm_num : (0 : ℝ) ≤ 1) hd_lin⟩

end Cslib.LinearAlgebra.ReplacementDesignBridgeTests

/-! ## Consolidated tests from `Combinatorics/SharedSummaries.lean` -/

/-! # Shared-summary finite identity boundary cases

The representatives below are deliberately OUTSIDE the restricted local fibers. The full
measurement box also includes impossible tuples. No efficient representative oracle is asserted.
-/

namespace SharedSummariesTests

open Finset Cslib.SharedSummaries
open scoped BigOperators

/-- A zero-row measurement: both Boolean states have the same summary. -/
def zeroMeasure (_ : Bool) (_ : Bool) : Bool := false

/-- Choose false in every unrestricted fiber, ignoring restrictions. -/
def falseRepresentative (_y : Bool → Bool)
    (_ : ∀ g, ∃ u, zeroMeasure g u = _y g) : Bool → Bool := fun _ => false

/-- A different unrestricted representative, also valid when the tuple is realizable. -/
def trueRepresentative (_y : Bool → Bool)
    (_ : ∀ g, ∃ u, zeroMeasure g u = _y g) : Bool → Bool := fun _ => true

private theorem false_valid (y : Bool → Bool) (hy : ∀ g, ∃ u, zeroMeasure g u = y g)
    (g : Bool) : zeroMeasure g (falseRepresentative y hy g) = y g := by
  obtain ⟨u, hu⟩ := hy g
  exact hu

private theorem true_valid (y : Bool → Bool) (hy : ∀ g, ∃ u, zeroMeasure g u = y g)
    (g : Bool) : zeroMeasure g (trueRepresentative y hy g) = y g := by
  obtain ⟨u, hu⟩ := hy g
  exact hu

/-- A weighted local factor: the two groups assign weights three and two to their true states. -/
def weight (g : Bool) (x : Bool → Bool) : ℤ := if x g then (if g then 2 else 3) else 5

private theorem weight_locality (g : Bool) (x x' : Bool → Bool)
    (_ : ∀ h, zeroMeasure h (x h) = zeroMeasure h (x' h)) (hx : x g = x' g) :
    weight g x = weight g x' := by simp only [weight, hx]

-- The unrestricted representative is false, while the only permitted state is true.
example : falseRepresentative (fun _ => false) (by intro g; exact ⟨false, rfl⟩) false ∉
    ({true} : Finset Bool) := by decide

/-- Both local restrictions are nonempty although their chosen representatives violate them. -/
theorem restricted_contribution :
    fiberContribution zeroMeasure (fun _ => {true}) weight falseRepresentative
      (fun _ => false) = 6 := by
  norm_num [fiberContribution, zeroMeasure, falseRepresentative, weight, Fintype.prod_bool]

-- The whole supplied box contains this unrealizable tuple: it contributes zero, not an oracle.
example : fiberContribution zeroMeasure (fun _ => univ) weight falseRepresentative
    (fun _ => true) = 0 := by
  simp [fiberContribution, zeroMeasure]

-- An empty restricted fiber contributes zero even though every unrestricted fiber is nonempty.
example : fiberContribution zeroMeasure (fun g => if g then ∅ else {true}) weight
    falseRepresentative (fun _ => false) = 0 := by
  norm_num [fiberContribution, zeroMeasure, falseRepresentative, weight, Fintype.prod_bool]

-- Switching unrestricted representatives preserves the same concrete weighted answer.
example : fiberContribution zeroMeasure (fun _ => {true}) weight trueRepresentative
    (fun _ => false) = 6 := by
  rw [← fiberContribution_eq zeroMeasure (fun _ => {true}) weight weight_locality
    falseRepresentative trueRepresentative false_valid true_valid]
  exact restricted_contribution

-- All four measurement tuples are enumerated, although only the all-false tuple is realizable.
example : (∑ y ∈ Fintype.piFinset (fun _ : Bool => (univ : Finset Bool)),
    fiberContribution zeroMeasure (fun _ => {true}) weight falseRepresentative y) = 6 := by
  rw [← sum_prod_eq_sum_measurement_fibers zeroMeasure (fun _ => univ)
    (fun _ _ => mem_univ _) (fun _ => {true}) weight weight_locality
    falseRepresentative false_valid]
  simp [Fintype.piFinset_singleton, weight]

-- Zero measurement rows do not delete free Boolean choices: two groups still have four tuples.
example : (∑ y ∈ Fintype.piFinset (fun _ : Bool => (univ : Finset Bool)),
    fiberContribution zeroMeasure (fun _ => univ) (fun _ _ => (1 : ℤ)) falseRepresentative y) =
    4 := by
  rw [← sum_prod_eq_sum_measurement_fibers zeroMeasure (fun _ => univ)
    (fun _ _ => mem_univ _) (fun _ => univ) (fun _ _ => (1 : ℤ))
    (fun _ _ _ _ _ => rfl) falseRepresentative false_valid]
  calc
    _ = ∏ g : Bool, ∑ _u ∈ (univ : Finset Bool), (1 : ℤ) :=
      (Finset.prod_univ_sum (fun _ : Bool => (univ : Finset Bool))
        (fun (_ : Bool) (_ : Bool) => (1 : ℤ))).symm
    _ = 4 := by norm_num [Fintype.prod_bool]

-- With no groups there is one empty assignment and the product is one, not zero.
example : fiberContribution (G := Fin 0) (X := fun _ => Bool) (Y := fun _ => Bool)
    (fun _ b => b) (fun _ => univ) (fun _ _ => (1 : ℤ))
    (fun _ _ i => i.elim0) (fun i => i.elim0) = 1 := by
  simp [fiberContribution]

/-- A genuinely coupled factor without fiber locality; locality cannot simply be omitted. -/
def coupled (_ : Bool) (x : Bool → Bool) : ℤ := if x false = x true then 1 else 0

example : ¬(∀ g (x x' : Bool → Bool),
    (∀ h, zeroMeasure h (x h) = zeroMeasure h (x' h)) →
    x g = x' g → coupled g x = coupled g x') := by
  intro h
  have hbad := h false (fun _ => false) id (fun _ => rfl) rfl
  norm_num [coupled] at hbad

/-- With identity measurements, a valid representative is the measurement tuple itself. -/
def identityRepresentative (y : Bool → Bool) (_ : ∀ g : Bool, ∃ u : Bool, u = y g) :
    Bool → Bool := y

-- Factors really may depend on the OTHER group through its shared summary. Two equal-bit
-- assignments contribute one; the two unequal assignments contribute zero.
example : (∑ y ∈ Fintype.piFinset (fun _ : Bool => (univ : Finset Bool)),
    fiberContribution (fun (_ : Bool) (u : Bool) => u) (fun _ => univ) coupled
      identityRepresentative y) = 2 := by
  rw [← sum_prod_eq_sum_measurement_fibers (fun (_ : Bool) (u : Bool) => u)
    (fun _ => univ) (fun _ _ => mem_univ _) (fun _ => univ) coupled
    (fun g _ _ hm _ => congrArg (coupled g) (funext hm)) identityRepresentative
    (fun _ _ _ => rfl)]
  decide

-- An empty local state type gives an unrealizable tuple. No Inhabited assumption is hidden.
example : fiberContribution (G := Unit) (X := fun _ => Fin 0) (Y := fun _ => Unit)
    (fun _ _ => ()) (fun _ => ∅) (fun _ _ => (1 : ℤ))
    (fun _ hy _ => (hy ()).choose) (fun _ => ()) = 0 := by
  simp [fiberContribution]

-- The rational kernel bridge permits dependence on the other group's first coordinate,
-- while zero-summary shifts can change its second coordinate freely.
example (x x' : Bool → ℚ × ℚ) (hm : ∀ g, (x g).1 = (x' g).1)
    (hg : x false = x' false) :
    (x false).2 + (x false).1 + (x true).1 =
      (x' false).2 + (x' false).1 + (x' true).1 := by
  apply fiber_locality_of_kernel_shifts (V := fun _ : Bool => ℚ × ℚ) (W := fun _ => ℚ)
    (fun _ => LinearMap.fst ℚ ℚ ℚ)
    (fun g y => (y g).2 + (y false).1 + (y true).1) ?_ false x x' hm hg
  intro g j hj base delta hdelta
  change delta.1 = 0 at hdelta
  cases g <;> cases j <;> simp_all

end SharedSummariesTests
