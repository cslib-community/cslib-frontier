/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuitOps
public import CslibFrontier.Foundations.Algebra.LargeChar
import CslibFrontier.Computability.Circuit.Arithmetic.Factorization.ParameterizedRootPoly
import CslibFrontier.Computability.Circuit.Arithmetic.FormulaInterpolation
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Rat.Init -- shake: keep
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Constant-Depth and Formula Closure Under Polynomial Factorization

This module establishes constant-depth and formula closure under multivariate polynomial
factorization in zero or large characteristic (`CharZeroOrGt F ((d + 2) ^ 5)`) inside
`namespace Cslib.Circuits.Arithmetic`, proved under standard Lean axioms. Combining valid
affine preprocessing, Hasse multiplicity reduction, parameterized implicit power-series root
truncation (`paramRootPoly`), and the Andrews--Wigderson rational symmetric gadget shows that
unbounded-fan-in formulas (`SPFormula`), unbounded-fan-in circuits (`SPCircuit`), and binary-gate
arithmetic formulas (`Formula (arithSignature F)`) are closed under arbitrary multivariate factors
over the base field `F` itself with constant additive depth overhead and polynomial size blowup.

## Main definitions

* `Cslib.Circuits.Arithmetic.factorClosureFormulaCost`: polynomial size factor for formula
  closure under factorization.
* `Cslib.Circuits.Arithmetic.factorClosureCircuitCost`: polynomial wire-size factor for
  constant-depth circuit closure under factorization.

## Main results

* `Cslib.Circuits.Arithmetic.exists_spFormula_of_dvd`,
  `Cslib.Circuits.Arithmetic.exists_spCircuit_of_dvd`,
  `Cslib.Circuits.Arithmetic.exists_arithFormula_of_dvd`: exact closure of `SPFormula`,
  `SPCircuit`, and binary `Formula` under multivariate factorization in zero or large
  characteristic.

## References

* [R. Andrews and A. Wigderson, *Constant-depth arithmetic circuits for linear algebra
  problems*][AndrewsWigderson2024].
* [C.-N. Chou, M. Kumar, and N. Solomon, *Closure results for polynomial
  factorization*][ChouKumarSolomon2019].
* [H. Furstenberg, *Algebraic functions over finite fields*][Furstenberg1967].
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial Cslib.RingTheory.PowerSeries Cslib.Circuits

/-! ### Exact constant-depth and formula closure in zero or large characteristic -/

section LargeCharClosure

/-- Polynomial node-count factor for constant-depth formula closure under factorization. -/
@[expose] def factorClosureFormulaCost (d : ℕ) : ℕ :=
  (d + 4) ^ 78

/-- Polynomial wire-size factor for constant-depth circuit closure under factorization. -/
@[expose] def factorClosureCircuitCost (d n : ℕ) : ℕ :=
  (d + n + 5) ^ 84

private theorem circuit_ws_quad_bounds (d n m : ℕ) (hmd : m ≤ d) :
    let R := d + n + 5
    let R_w := 2 * d ^ 2 + 3 * d
    let D_z := (2 * d + 1) * d + 1
    n * (4 * n + 9) + (n + 1) ≤ 5 * R ^ 2 ∧
    (n + 2) ^ 2 ≤ R ^ 2 ∧
    (n + 1) * (3 * n + 7) + (n + 1) ≤ 5 * R ^ 2 ∧
    R_w + 1 ≤ 2 * R ^ 2 ∧
    (n + 1) ^ 2 + n ≤ 2 * R ^ 2 ∧
    (R_w + 1) + n + 1 ≤ 3 * R ^ 2 ∧
    (n + 1) ^ 2 ≤ R ^ 2 ∧
    D_z + 1 ≤ 2 * R ^ 2 ∧
    (D_z + 1) + n + 1 ≤ 3 * R ^ 2 ∧
    m + D_z + 3 ≤ R ^ 3 ∧
    (m + 1) + 2 * (D_z + 1) ≤ 5 * R ^ 2 ∧
    d ^ 2 + 1 ≤ R ^ 2 ∧
    (d ^ 2 + 1) + n + 1 ≤ 2 * R ^ 2 ∧
    n * (3 * n + 4) + n ≤ 4 * R ^ 2 := by
  dsimp only
  have hR2 : (d + n + 5) ^ 2 = d ^ 2 + 2 * d * n + n ^ 2 + 10 * d + 10 * n + 25 := by ring
  have hR3 : (d + n + 5) ^ 3 = (d + n) ^ 3 + 15 * (d + n) ^ 2 + 75 * (d + n) + 125 := by ring
  have hd_dn : d ^ 2 ≤ (d + n) ^ 2 := Nat.pow_le_pow_left (Nat.le_add_right d n) 2
  have hDz : (2 * d + 1) * d + 1 = 2 * d ^ 2 + d + 1 := by ring
  have h1 : n * (4 * n + 9) = 4 * n ^ 2 + 9 * n := by ring
  have h2 : (n + 2) ^ 2 = n ^ 2 + 4 * n + 4 := by ring
  have h3 : (n + 1) * (3 * n + 7) = 3 * n ^ 2 + 10 * n + 7 := by ring
  have h4 : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  have h5 : n * (3 * n + 4) = 3 * n ^ 2 + 4 * n := by ring
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, ?_, by omega, by omega, by omega, by omega⟩
  rw [hDz, hR3]
  omega

/-! #### Formula construction for an irreducible factor -/

private noncomputable def evalGAtFormula {F : Type*} [Field F] {n : ℕ} (d : ℕ)
    (nodes_d : Fin (d + 1) ↪ F) (nodes_Rw : Fin (2 * d ^ 2 + 3 * d + 1) ↪ F)
    (h₁ : Polynomial F) (F_H : SPFormula F (n + 1)) (z₀ : F) : SPFormula F n :=
  let F_Hz₀ := SPFormula.substFormula (shiftLastInputFormula z₀) F_H
  let F_dHz₀ := SPFormula.hasseDerivLastNodes nodes_d 1 F_Hz₀
  let F_rem := SPFormula.add ![h₁.eval z₀, -1] ![.input (Fin.last n), F_Hz₀]
  let F_msum := SPFormula.sumOn (Icc 1 (2 * d)) (fun m' => h₁.eval z₀ ^ (2 * d - m')) fun m' =>
    SPFormula.coeffLastNodes nodes_Rw (m' - 1)
      (SPFormula.mul ![F_dHz₀, SPFormula.prodOn (range m') fun _ => F_rem])
  SPFormula.add ![1, h₁.eval z₀ ^ (2 * d + 1) * z₀]
    ![SPFormula.subsetLowPartNodes nodes_Rw univ d F_msum, SPFormula.const 1]

private theorem subsetDegree_evalGAt_sum_le {F : Type*} [CommRing F] {n d : ℕ}
    {H_z₀ : MvPolynomial (Fin (n + 1)) F} {c : F}
    (hmul_deg_all : ∀ m' ∈ Icc 1 (2 * d),
      (MvPolynomial.pderiv (Fin.last n) H_z₀ *
        (MvPolynomial.C c * MvPolynomial.X (Fin.last n) - H_z₀) ^ m').totalDegree ≤
        2 * d ^ 2 + 3 * d)
    {P : MvPolynomial (Fin n) F}
    (hP : P = ∑ m' ∈ Icc 1 (2 * d), MvPolynomial.C (c ^ (2 * d - m')) *
      (lastVariableEquiv F n (MvPolynomial.pderiv (Fin.last n) H_z₀ *
        (MvPolynomial.C c * MvPolynomial.X (Fin.last n) - H_z₀) ^ m')).coeff (m' - 1)) :
    ∀ s ∈ P.support, subsetDegree univ s ≤ 2 * d ^ 2 + 3 * d := by
  intro s hs
  rw [subsetDegree_univ]
  refine (le_totalDegree hs).trans (hP ▸ totalDegree_finsetSum_le fun m' hm' => ?_)
  have hdeg_c := (totalDegree_coeff_lastVariableEquiv_le _ (m' - 1)).trans (hmul_deg_all m' hm')
  total_degree

private theorem polynomial_evalGAtFormula {F : Type*} [Field F] {n d : ℕ}
    (nodes_d : Fin (d + 1) ↪ F) (nodes_Rw : Fin (2 * d ^ 2 + 3 * d + 1) ↪ F)
    {H : MvPolynomial (Fin (n + 1)) F} (hH_deg : H.totalDegree ≤ d)
    {F_H : SPFormula F (n + 1)} (hF_H_poly : F_H.polynomial = H) (z₀ : F) :
    (evalGAtFormula d nodes_d nodes_Rw (specZeroPoly H).derivative F_H z₀).polynomial =
      (paramRootPoly d H).eval (MvPolynomial.C z₀) := by
  set h₁ := (specZeroPoly H).derivative
  obtain ⟨hHz₀_deg, hmul_deg_all, halg_eq⟩ := evalGAt_algebraic_spec hH_deg z₀
  rw [← halg_eq]
  set H_z₀ := aeval (Fin.lastCases (X (Fin.last n) + C z₀) fun i => X i.castSucc) H
  dsimp only [evalGAtFormula]
  set F_Hz₀ := SPFormula.substFormula (shiftLastInputFormula z₀) F_H
  set F_dHz₀ := SPFormula.hasseDerivLastNodes nodes_d 1 F_Hz₀
  set F_rem := SPFormula.add ![h₁.eval z₀, -1] ![.input (Fin.last n), F_Hz₀]
  set F_msum := SPFormula.sumOn (Icc 1 (2 * d)) (fun m' => h₁.eval z₀ ^ (2 * d - m')) fun m' =>
    SPFormula.coeffLastNodes nodes_Rw (m' - 1)
      (SPFormula.mul ![F_dHz₀, SPFormula.prodOn (range m') fun _ => F_rem])
  have hHz₀_poly : F_Hz₀.polynomial = H_z₀ := by
    rw [SPFormula.polynomial_substFormula, hF_H_poly]
    exact congrArg (fun g => aeval g H) (funext fun k => polynomial_shiftLastInputFormula z₀ k)
  have hdHz₀_poly : F_dHz₀.polynomial = MvPolynomial.pderiv (Fin.last n) H_z₀ := by
    rw [← polyHasseDerivLast_one]
    apply (lastVariableEquiv F n).injective
    rw [SPFormula.lastVariableEquiv_hasseDerivLastNodes nodes_d 1
        (hHz₀_poly ▸ (degreeOf_le_totalDegree _ _).trans hHz₀_deg),
      hHz₀_poly, lastVariableEquiv_polyHasseDerivLast]
  have hterm_m (m' : ℕ) (hm' : m' ∈ Icc 1 (2 * d)) :
      (SPFormula.coeffLastNodes nodes_Rw (m' - 1)
        (SPFormula.mul ![F_dHz₀, SPFormula.prodOn (range m') fun _ => F_rem])).polynomial =
      (lastVariableEquiv F n (MvPolynomial.pderiv (Fin.last n) H_z₀ *
        (MvPolynomial.C (h₁.eval z₀) * MvPolynomial.X (Fin.last n) - H_z₀) ^ m')).coeff
          (m' - 1) := by
    have hmul_p : (SPFormula.mul ![F_dHz₀, SPFormula.prodOn (range m') fun _ => F_rem]).polynomial =
        MvPolynomial.pderiv (Fin.last n) H_z₀ *
          (MvPolynomial.C (h₁.eval z₀) * MvPolynomial.X (Fin.last n) - H_z₀) ^ m' := by
      simp [F_rem, Fin.prod_univ_two, SPFormula.polynomial_prodOn, hdHz₀_poly, hHz₀_poly,
        sub_eq_add_neg]
    rw [SPFormula.polynomial_coeffLastNodes nodes_Rw
      (hmul_p ▸ (degreeOf_le_totalDegree _ _).trans (hmul_deg_all m' hm')), hmul_p]
  have hmsum_poly : F_msum.polynomial = ∑ m' ∈ Icc 1 (2 * d),
      MvPolynomial.C (h₁.eval z₀ ^ (2 * d - m')) *
        (lastVariableEquiv F n (MvPolynomial.pderiv (Fin.last n) H_z₀ *
          (MvPolynomial.C (h₁.eval z₀) * MvPolynomial.X (Fin.last n) - H_z₀) ^ m')).coeff
            (m' - 1) := by
    rw [SPFormula.polynomial_sumOn]
    exact sum_congr rfl fun m' hm' => by rw [hterm_m m' hm']
  have hmsum_deg := subsetDegree_evalGAt_sum_le hmul_deg_all hmsum_poly
  rw [SPFormula.polynomial_add, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [SPFormula.polynomial_subsetLowPartNodes nodes_Rw univ hmsum_deg d, subsetLowPart_univ,
    SPFormula.polynomial_const, map_one, one_mul, mul_one, hmsum_poly, add_comm]

private theorem productDepth_evalGAtFormula_le {F : Type*} [Field F] {n d : ℕ}
    (nodes_d : Fin (d + 1) ↪ F) (nodes_Rw : Fin (2 * d ^ 2 + 3 * d + 1) ↪ F)
    (h₁ : Polynomial F) (F_H : SPFormula F (n + 1)) (z₀ : F) :
    (evalGAtFormula d nodes_d nodes_Rw h₁ F_H z₀).productDepth ≤ F_H.productDepth + 2 := by
  dsimp only [evalGAtFormula]
  rw [SPFormula.productDepth_add]
  refine Finset.sup_le (Fin.forall_fin_two.mpr ⟨fun _ => ?_, fun _ => by simp⟩)
  dsimp only [Matrix.cons_val_zero]
  refine (SPFormula.productDepth_subsetLowPartNodes_le _ _ _ _).trans ?_
  refine SPFormula.productDepth_sumOn_le _ fun m' _ => ?_
  refine (SPFormula.productDepth_coeffLastNodes_le _ _ _).trans ?_
  rw [SPFormula.productDepth_mul]
  refine Nat.add_le_add_right
    (Finset.sup_le (Fin.forall_fin_two.mpr ⟨fun _ => ?_, fun _ => ?_⟩)) 1
  · dsimp only [Matrix.cons_val_zero]
    refine (SPFormula.productDepth_hasseDerivLastNodes_le _ _ _).trans ?_
    exact (SPFormula.productDepth_substFormula_le (B := 0)
      (fun k => (productDepth_shiftLastInputFormula z₀ k).le) _).trans (by omega)
  · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    refine SPFormula.productDepth_prodOn_le (p := F_H.productDepth) fun _ _ => ?_
    rw [SPFormula.productDepth_add]
    refine Finset.sup_le (Fin.forall_fin_two.mpr ⟨fun _ => by simp, fun _ => ?_⟩)
    dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    exact (SPFormula.productDepth_substFormula_le (B := 0)
      (fun k => (productDepth_shiftLastInputFormula z₀ k).le) _).trans (by omega)

private theorem nodeCount_evalGAtFormula_le {F : Type*} [Field F] {n d : ℕ}
    (nodes_d : Fin (d + 1) ↪ F) (nodes_Rw : Fin (2 * d ^ 2 + 3 * d + 1) ↪ F)
    (h₁ : Polynomial F) {F_H : SPFormula F (n + 1)} {k : ℕ} (hk1 : 1 ≤ k)
    (hF_H_nc : F_H.nodeCount ≤ 13 * (d + 4) * k) (z₀ : F) :
    (evalGAtFormula d nodes_d nodes_Rw h₁ F_H z₀).nodeCount ≤ (d + 4) ^ 14 * k := by
  have hRw_le : (2 * d ^ 2 + 3 * d) + 1 ≤ 2 * (d + 4) ^ 2 := by nlinarith
  generalize hM_def : d + 4 = M at hRw_le hF_H_nc ⊢
  have hM4 : 4 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hd1_M : d + 1 ≤ M := by omega
  have hIcc_M : #(Icc 1 (2 * d)) ≤ 2 * M := by simp; omega
  have hm_2M : ∀ m' ∈ Icc 1 (2 * d), m' ≤ 2 * M := fun m' hm' => by
    have := (mem_Icc.mp hm').2; omega
  clear hM_def
  set F_Hz₀ := SPFormula.substFormula (shiftLastInputFormula z₀) F_H
  set F_dHz₀ := SPFormula.hasseDerivLastNodes nodes_d 1 F_Hz₀
  set F_rem := SPFormula.add ![h₁.eval z₀, -1] ![.input (Fin.last n), F_Hz₀]
  have hHz₀_nc : F_Hz₀.nodeCount ≤ 39 * M * k := by
    have := SPFormula.nodeCount_substFormula_le (S := 3)
      (fun idx => nodeCount_shiftLastInputFormula_le z₀ idx) (by omega) F_H
    linarith
  have hdHz₀_nc : F_dHz₀.nodeCount ≤ 120 * M ^ 2 * k := by
    have h1 := SPFormula.nodeCount_hasseDerivLastNodes_le nodes_d 1 F_Hz₀
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hd1_M) hHz₀_nc
    have h1M2 : 1 ≤ M ^ 2 * k := (Nat.one_le_pow 2 M hM1).trans (Nat.le_mul_of_pos_right _ hk1)
    linarith [show (3 * M) * (39 * M * k) = 117 * M ^ 2 * k by ring]
  have hrem_nc : F_rem.nodeCount ≤ 41 * M * k := by
    have h1 : F_rem.nodeCount = 1 + F_Hz₀.nodeCount + 1 := by
      simp [F_rem, SPFormula.add, Formula.nodeCount_gate, Fin.sum_univ_two]
    have h1M : 1 ≤ M * k := hM1.trans (Nat.le_mul_of_pos_right _ hk1)
    linarith
  have hterm_nc : ∀ m' ∈ Icc 1 (2 * d),
      (SPFormula.coeffLastNodes nodes_Rw (m' - 1)
        (SPFormula.mul ![F_dHz₀, SPFormula.prodOn (range m') fun _ => F_rem])).nodeCount ≤
      450 * M ^ 4 * k := by
    intro m' hm'
    refine (SPFormula.nodeCount_coeffLastNodes_le _ _ _).trans ?_
    have hmul_nc : (SPFormula.mul ![F_dHz₀,
        SPFormula.prodOn (range m') fun _ => F_rem]).nodeCount ≤ 204 * M ^ 2 * k := by
      rw [SPFormula.mul, Formula.nodeCount_gate, Fin.sum_univ_two]
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [SPFormula.nodeCount_prodOn, sum_const, card_range, smul_eq_mul]
      have hp := Nat.mul_le_mul (hm_2M m' hm') hrem_nc
      have h1M2 : 1 ≤ M ^ 2 * k := (Nat.one_le_pow 2 M hM1).trans (Nat.le_mul_of_pos_right _ hk1)
      linarith [show (2 * M) * (41 * M * k) = 82 * M ^ 2 * k by ring]
    have hmul_out := Nat.mul_le_mul hRw_le hmul_nc
    have h1M4 : 1 ≤ M ^ 4 * k := (Nat.one_le_pow 4 M hM1).trans (Nat.le_mul_of_pos_right _ hk1)
    linarith [show (2 * M ^ 2) * (204 * M ^ 2 * k) = 408 * M ^ 4 * k by ring]
  let F_msum : SPFormula F n := SPFormula.sumOn (Icc 1 (2 * d))
    (fun m' => h₁.eval z₀ ^ (2 * d - m')) fun m' =>
      SPFormula.coeffLastNodes nodes_Rw (m' - 1)
        (SPFormula.mul ![F_dHz₀, SPFormula.prodOn (range m') fun _ => F_rem])
  have hmsum_nc : F_msum.nodeCount ≤ 901 * M ^ 5 * k := by
    rw [show F_msum = _ from rfl, SPFormula.nodeCount_sumOn]
    have hs : ∑ m' ∈ Icc 1 (2 * d),
        (SPFormula.coeffLastNodes nodes_Rw (m' - 1)
          (SPFormula.mul ![F_dHz₀, SPFormula.prodOn (range m') fun _ => F_rem])).nodeCount ≤
        (2 * M) * (450 * M ^ 4 * k) := by
      calc _ ≤ ∑ _m' ∈ Icc 1 (2 * d), (450 * M ^ 4 * k) := sum_le_sum hterm_nc
        _ = #(Icc 1 (2 * d)) * (450 * M ^ 4 * k) := by rw [sum_const, smul_eq_mul]
        _ ≤ (2 * M) * (450 * M ^ 4 * k) := Nat.mul_le_mul_right _ hIcc_M
    have h1M5 : 1 ≤ M ^ 5 * k := (Nat.one_le_pow 5 M hM1).trans (Nat.le_mul_of_pos_right _ hk1)
    linarith [show (2 * M) * (450 * M ^ 4 * k) = 900 * M ^ 5 * k by ring]
  dsimp only [evalGAtFormula]
  rw [SPFormula.add, Formula.nodeCount_gate, Fin.sum_univ_two]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  change (SPFormula.subsetLowPartNodes nodes_Rw univ d F_msum).nodeCount +
      (SPFormula.const (n := n) (1 : F)).nodeCount + 1 ≤ M ^ 14 * k
  have hsub := SPFormula.nodeCount_subsetLowPartNodes_le nodes_Rw univ d F_msum
  have hconst1 : (SPFormula.const (n := n) (1 : F)).nodeCount = 1 := by
    simp [SPFormula.const, Formula.nodeCount_gate]
  have hmul_sub := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hRw_le) hmsum_nc
  have hM7_14 : 5409 * M ^ 7 ≤ M ^ 14 := by
    have h7 : 5409 ≤ M ^ 7 := le_trans (by norm_num : 5409 ≤ 4 ^ 7) (Nat.pow_le_pow_left hM4 7)
    calc 5409 * M ^ 7 ≤ M ^ 7 * M ^ 7 := Nat.mul_le_mul_right _ h7
      _ = M ^ 14 := by rw [← pow_add]
  have h1_7 : 3 ≤ 3 * (M ^ 7 * k) :=
    Nat.le_mul_of_pos_right 3 (Nat.mul_pos (Nat.pow_pos (by omega)) hk1)
  linarith [Nat.mul_le_mul_right k hM7_14,
    show (3 * (2 * M ^ 2)) * (901 * M ^ 5 * k) + 3 * (M ^ 7 * k) = 5409 * M ^ 7 * k by ring]

private theorem exists_spFormula_of_irred_dvd {F : Type*} [Field F] {n d : ℕ}
    (hchar : CharZeroOrGt F ((d + 2) ^ 5))
    {f h : MvPolynomial (Fin n) F} (hf0 : f ≠ 0) (hd : f.totalDegree ≤ d)
    (hh_irr : Irreducible h) (hm1 : 1 ≤ h.totalDegree) (hh_dvd : h ∣ f)
    (F_in : SPFormula F n) (hF_in : F_in.polynomial = f) :
    ∃ F_out : SPFormula F n,
      F_out.polynomial = h ∧
      F_out.productDepth ≤ F_in.productDepth + 7 ∧
      F_out.nodeCount ≤ (d + 4) ^ 76 * F_in.nodeCount := by
  classical
  have hchar_bounds := charZeroOrGt_le_pow5 d
  obtain ⟨e, a, b, c_m, c_den, hmd, _he1, _hed, _hc_m, _hc_den_ne, hPf_deg, hH_deg,
    hspec_deg, hDden_deg, hPhim_deg, hrec_h⟩ :=
    exists_irreducible_preproc_data hchar hf0 hd hh_irr hm1 hh_dvd
  set m := h.totalDegree
  set P_f := preprocPoly a b f
  set H := polyHasseDerivLast (e - 1) P_f
  set h₀ := specZeroPoly (C c_m⁻¹ * preprocPoly a b h)
  set h₁ := (specZeroPoly H).derivative
  let D_z := (2 * d + 1) * d + 1
  let D_den := h₁ ^ (2 * d + 1)
  let R_w := 2 * d ^ 2 + 3 * d
  let nodes_d := hchar.natNodes (r := d) hchar_bounds.1
  let nodes_Rw := hchar.natNodes (r := R_w) hchar_bounds.2.2.1
  let nodes_Dz := hchar.natNodes (r := D_z) hchar_bounds.2.2.2.1
  let nodes_d2 := hchar.natNodes (r := d ^ 2) hchar_bounds.2.2.2.2.1
  have hchar_aw : CharZeroOrGt F (max (m ^ 2) (m ^ 2 * D_z + m)) :=
    hchar.mono (hchar_bounds.2.2.2.2.2 m hmd)
  let F_Pf : SPFormula F (n + 1) := SPFormula.substFormula (preprocInputFormula a b) F_in
  have hF_Pf_poly : F_Pf.polynomial = P_f := by
    rw [SPFormula.polynomial_substFormula, hF_in]
    exact congrArg (fun g => aeval g f) (funext fun i => polynomial_preprocInputFormula a b i)
  let F_H : SPFormula F (n + 1) := SPFormula.hasseDerivLastNodes nodes_d (e - 1) F_Pf
  have hF_H_poly : F_H.polynomial = H := by
    dsimp only [H]
    apply (lastVariableEquiv F n).injective
    rw [SPFormula.lastVariableEquiv_hasseDerivLastNodes nodes_d (e - 1)
      (hF_Pf_poly ▸ (degreeOf_le_totalDegree _ _).trans hPf_deg), hF_Pf_poly,
      lastVariableEquiv_polyHasseDerivLast]
  let evalGAt := evalGAtFormula d nodes_d nodes_Rw h₁ F_H
  let gF : Fin (D_z + 1) → SPFormula F n := fun s =>
    SPFormula.interpScalar nodes_Dz s.val fun j => evalGAt (nodes_Dz j)
  let aF : Fin (m + 1) → SPFormula F n := fun r => SPFormula.const (h₀.coeff r.val)
  let hF : Fin (D_z + 1) → SPFormula F n := fun s => SPFormula.const (D_den.coeff s.val)
  let F_aw : SPFormula F n := awGeneralFormula m D_z hchar_aw aF gF hF m
  have hF_aw_poly : F_aw.polynomial =
      (awPhiPoly F m D_z (fun r => MvPolynomial.C (h₀.coeff r))
        (fun s => (paramRootPoly d H).coeff s)
        (fun s => MvPolynomial.C (D_den.coeff s))).coeff m := by
    rw [polynomial_awGeneralFormula]
    obtain ⟨hG_deg, _⟩ := natDegree_paramRootPoly_le hH_deg
    have ha_eq : (fun r => if hr : r < m + 1 then (aF ⟨r, hr⟩).polynomial else 0) =
        fun r => MvPolynomial.C (h₀.coeff r) := by
      funext r; split_ifs with hr
      · rfl
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (hspec_deg.le.trans_lt (Nat.le_of_not_lt hr)), map_zero]
    have hg_eq' : (fun s => if hs : s < D_z + 1 then (gF ⟨s, hs⟩).polynomial else 0) =
        fun s => (paramRootPoly d H).coeff s := by
      funext s; split_ifs with hs
      · exact SPFormula.polynomial_interpScalar nodes_Dz s hG_deg fun j =>
          polynomial_evalGAtFormula nodes_d nodes_Rw hH_deg hF_H_poly (nodes_Dz j)
      · symm
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (hG_deg.trans_lt (Nat.le_of_not_lt hs))
    have hh_eq : (fun s => if hs : s < D_z + 1 then (hF ⟨s, hs⟩).polynomial else 0) =
        fun s => MvPolynomial.C (D_den.coeff s) := by
      funext s; split_ifs with hs
      · rfl
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (hDden_deg.trans_lt (Nat.le_of_not_lt hs)), map_zero]
    rw [ha_eq, hg_eq', hh_eq]
  let F_tr : SPFormula F n := SPFormula.subsetLowPartNodes nodes_d2 univ d F_aw
  let F_scaled : SPFormula F n := SPFormula.add ![(-1 : F) ^ m * c_m * c_den⁻¹] ![F_tr]
  let F_j : SPFormula F n :=
    SPFormula.substFormula (SPFormula.affineInput id (fun _ => 1) (-b)) F_scaled
  refine ⟨F_j, ?_, ?_, ?_⟩
  · have haw_deg : ∀ s ∈ F_aw.polynomial.support, subsetDegree univ s ≤ d ^ 2 := by
      intro s hs
      rw [subsetDegree_univ]
      refine (le_totalDegree hs).trans ?_
      rw [hF_aw_poly]
      exact hPhim_deg
    rw [SPFormula.polynomial_substFormula]
    have hsc_poly : F_scaled.polynomial =
        MvPolynomial.C ((-1 : F) ^ m * c_m * c_den⁻¹) * truncateTotalDegree d F_aw.polynomial := by
      simp [F_scaled, F_tr, SPFormula.polynomial_subsetLowPartNodes nodes_d2 univ haw_deg d,
        subsetLowPart_univ]
    rw [hsc_poly, hF_aw_poly, ← hrec_h, MvPolynomial.shift]
    exact congrArg (fun g => aeval g _)
      (funext fun i => by simp [SPFormula.polynomial_affineInput])
  · have hFH_pd : F_H.productDepth ≤ F_in.productDepth :=
      (SPFormula.productDepth_hasseDerivLastNodes_le _ _ _).trans
        ((SPFormula.productDepth_substFormula_le (B := 0)
          (fun i => (productDepth_preprocInputFormula a b i).le) _).trans (by omega))
    refine (SPFormula.productDepth_substFormula_le (B := 0)
      (fun i => (SPFormula.productDepth_affineInput _ _ _ i).le) _).trans ?_
    rw [add_zero, show F_scaled = _ from rfl, SPFormula.productDepth_add]
    refine Finset.sup_le fun idx _ => ?_
    fin_cases idx
    dsimp only [Matrix.cons_val_zero]
    refine (SPFormula.productDepth_subsetLowPartNodes_le _ _ _ _).trans ?_
    refine (productDepth_awGeneralFormula_le m D_z hchar_aw (Δ := F_in.productDepth + 2)
      (fun _ => Nat.zero_le _) (fun s => SPFormula.productDepth_interpScalar_le _ _ fun j =>
        (productDepth_evalGAtFormula_le nodes_d nodes_Rw h₁ F_H (nodes_Dz j)).trans (by omega))
      (fun _ => Nat.zero_le _) m).trans (by omega)
  · have hDz_M : D_z + 1 ≤ 2 * (d + 4) ^ 2 := by dsimp only [D_z]; nlinarith
    have hbase : m + D_z + 3 ≤ (d + 4) ^ 3 := by
      have hexp : (d + 4) ^ 3 = d ^ 3 + 12 * d ^ 2 + 48 * d + 64 := by ring
      have hDz_eq : D_z = 2 * d ^ 2 + d + 1 := by dsimp only [D_z]; ring
      linarith [Nat.zero_le (d ^ 3)]
    have hd2_M : 3 * (d ^ 2 + 1) ≤ 3 * (d + 4) ^ 2 := by nlinarith
    have hFin1 : 1 ≤ F_in.nodeCount := Formula.nodeCount_pos F_in
    have hF_Pf_nc : F_Pf.nodeCount ≤ 4 * F_in.nodeCount := by
      have := SPFormula.nodeCount_substFormula_le (S := 4)
        (fun i => (nodeCount_preprocInputFormula a b i).le) (by omega) F_in
      linarith
    have hF_H_nc : F_H.nodeCount ≤ 13 * (d + 4) * F_in.nodeCount := by
      have h1 := SPFormula.nodeCount_hasseDerivLastNodes_le nodes_d (e - 1) F_Pf
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left 3 (by omega : d + 1 ≤ d + 4)) hF_Pf_nc
      have h1M : 1 ≤ (d + 4) * F_in.nodeCount :=
        (by omega : 1 ≤ d + 4).trans (Nat.le_mul_of_pos_right _ hFin1)
      linarith [show (3 * (d + 4)) * (4 * F_in.nodeCount) =
        12 * (d + 4) * F_in.nodeCount by ring]
    have hevalG_nc : ∀ z₀, (evalGAt z₀).nodeCount ≤ (d + 4) ^ 14 * F_in.nodeCount :=
      nodeCount_evalGAtFormula_le nodes_d nodes_Rw h₁ hFin1 hF_H_nc
    generalize hM_def : d + 4 = M at hDz_M hbase hd2_M hevalG_nc ⊢
    have hM4 : 4 ≤ M := by omega
    have hM1 : 1 ≤ M := by omega
    clear hM_def
    have hgF_nc (s : Fin (D_z + 1)) : (gF s).nodeCount ≤ M ^ 17 * F_in.nodeCount := by
      refine (SPFormula.nodeCount_interpScalar_le nodes_Dz s.val fun j =>
        hevalG_nc (nodes_Dz j)).trans ?_
      have h3M : 3 * M ^ 16 ≤ M ^ 17 :=
        (Nat.mul_le_mul_right _ (by omega : 3 ≤ M)).trans_eq (by rw [← pow_succ'])
      have h1_16 : 1 ≤ M ^ 16 * F_in.nodeCount :=
        (Nat.one_le_pow 16 M hM1).trans (Nat.le_mul_of_pos_right _ hFin1)
      linarith [Nat.mul_le_mul_right (M ^ 14 * F_in.nodeCount) hDz_M,
        Nat.mul_le_mul_right F_in.nodeCount h3M,
        show (2 * M ^ 2) * (M ^ 14 * F_in.nodeCount) + M ^ 16 * F_in.nodeCount =
          3 * M ^ 16 * F_in.nodeCount by ring]
    have haw_cost : awUniversalCost m D_z ≤ M ^ 55 := by
      calc awUniversalCost m D_z ≤ 4 * (M ^ 3) ^ 18 :=
            Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hbase 18)
        _ ≤ M * (M ^ 3) ^ 18 := Nat.mul_le_mul_right _ hM4
        _ = M ^ 55 := by rw [← pow_mul, ← pow_succ']
    have hF_aw_nc : F_aw.nodeCount ≤ M ^ 72 * F_in.nodeCount := by
      have hS1 : 1 ≤ M ^ 17 * F_in.nodeCount :=
        (Nat.one_le_pow 17 M hM1).trans (Nat.le_mul_of_pos_right _ hFin1)
      refine (nodeCount_awGeneralFormula_le m D_z hchar_aw
        (fun _ => by
          rw [show aF _ = SPFormula.const _ from rfl, SPFormula.nodeCount_const]; exact hS1)
        hgF_nc
        (fun _ => by
          rw [show hF _ = SPFormula.const _ from rfl, SPFormula.nodeCount_const]; exact hS1)
        m).trans ?_
      calc awUniversalCost m D_z * (M ^ 17 * F_in.nodeCount)
          ≤ M ^ 55 * (M ^ 17 * F_in.nodeCount) := Nat.mul_le_mul_right _ haw_cost
        _ = M ^ 72 * F_in.nodeCount := by rw [← mul_assoc, ← pow_add]
    have hF_tr_nc : F_tr.nodeCount ≤ 4 * M ^ 74 * F_in.nodeCount := by
      refine (SPFormula.nodeCount_subsetLowPartNodes_le nodes_d2 univ d F_aw).trans ?_
      have hmul := Nat.mul_le_mul hd2_M hF_aw_nc
      have h1_74 : 1 ≤ M ^ 74 * F_in.nodeCount :=
        (Nat.one_le_pow 74 M hM1).trans (Nat.le_mul_of_pos_right _ hFin1)
      linarith [show (3 * M ^ 2) * (M ^ 72 * F_in.nodeCount) + M ^ 74 * F_in.nodeCount =
        4 * M ^ 74 * F_in.nodeCount by ring]
    have hF_sc_nc : F_scaled.nodeCount ≤ 5 * M ^ 74 * F_in.nodeCount := by
      have h1 : F_scaled.nodeCount = F_tr.nodeCount + 1 := by
        simp [F_scaled, SPFormula.add, Formula.nodeCount_gate]
      have h1_74 : 1 ≤ M ^ 74 * F_in.nodeCount :=
        (Nat.one_le_pow 74 M hM1).trans (Nat.le_mul_of_pos_right _ hFin1)
      linarith
    refine (SPFormula.nodeCount_substFormula_le (S := 3)
      (fun i => (SPFormula.nodeCount_affineInput _ _ _ i).le) (by omega) F_scaled).trans ?_
    have h15 : 15 * M ^ 74 ≤ M ^ 76 :=
      (Nat.mul_le_mul_right _ (le_trans (by norm_num : 15 ≤ 4 ^ 2)
        (Nat.pow_le_pow_left hM4 2))).trans_eq (by rw [← pow_add])
    calc F_scaled.nodeCount * 3 ≤ (5 * M ^ 74 * F_in.nodeCount) * 3 :=
          Nat.mul_le_mul_right 3 hF_sc_nc
      _ = 15 * M ^ 74 * F_in.nodeCount := by ring
      _ ≤ M ^ 76 * F_in.nodeCount := Nat.mul_le_mul_right _ h15

/-- **Constant-depth `SPFormula` closure under multivariate factorization** in zero or large
characteristic (`CharZeroOrGt F ((d + 2) ^ 5)`). -/
theorem exists_spFormula_of_dvd {F : Type*} [Field F] {n d : ℕ}
    (hchar : CharZeroOrGt F ((d + 2) ^ 5))
    {f g : MvPolynomial (Fin n) F} (hf0 : f ≠ 0) (hd : f.totalDegree ≤ d) (hdvd : g ∣ f)
    (F_in : SPFormula F n) (hF_in : F_in.polynomial = f) :
    ∃ F_out : SPFormula F n,
      F_out.polynomial = g ∧
      F_out.productDepth ≤ F_in.productDepth + 9 ∧
      F_out.nodeCount ≤ factorClosureFormulaCost d * F_in.nodeCount := by
  classical
  have hg0 : g ≠ 0 := fun h0 => hf0 (zero_dvd_iff.mp (h0 ▸ hdvd))
  obtain ⟨c_g, k_irr, hs, _, hk_le, hg_eq, hhs⟩ := exists_prod_irreducible_of_ne_zero hg0
  have hg_deg : g.totalDegree ≤ d := by
    obtain ⟨u, rfl⟩ := hdvd
    rw [MvPolynomial.totalDegree_mul_of_isDomain hg0 (right_ne_zero_of_mul hf0)] at hd
    omega
  choose F_irr hF_irr_poly hF_irr_pdepth hF_irr_nc using fun j : Fin k_irr =>
    let ⟨hh_irr, hm1, hh_dvd_g⟩ := hhs j
    exists_spFormula_of_irred_dvd hchar hf0 hd hh_irr hm1 (hh_dvd_g.trans hdvd) F_in hF_in
  let F_prod : SPFormula F n := SPFormula.prodOn univ F_irr
  let F_out : SPFormula F n := SPFormula.add ![c_g] ![F_prod]
  refine ⟨F_out, ?_, ?_, ?_⟩
  · simp [F_out, F_prod, SPFormula.polynomial_prodOn, hF_irr_poly, ← hg_eq]
  · rw [show F_out = _ from rfl, SPFormula.productDepth_add]
    refine Finset.sup_le fun idx _ => ?_
    fin_cases idx
    dsimp only [Matrix.cons_val_zero]
    exact (SPFormula.productDepth_prodOn_le (p := F_in.productDepth + 7)
      fun j _ => hF_irr_pdepth j).trans (by omega)
  · rw [factorClosureFormulaCost]
    have hk_M : k_irr ≤ d := hk_le.trans hg_deg
    generalize hM_def : d + 4 = M at hF_irr_nc ⊢
    have hM4 : 4 ≤ M := by omega
    have hM1 : 1 ≤ M := by omega
    have hd1_M : d + 1 ≤ M := by omega
    clear hM_def
    have hFin1 : 1 ≤ F_in.nodeCount := Formula.nodeCount_pos F_in
    have hout_eq : F_out.nodeCount = (∑ j : Fin k_irr, (F_irr j).nodeCount) + 2 := by
      simp [F_out, F_prod, SPFormula.add, SPFormula.nodeCount_prodOn, Formula.nodeCount_gate]
    rw [hout_eq]
    have hsum : ∑ j : Fin k_irr, (F_irr j).nodeCount ≤ d * (M ^ 76 * F_in.nodeCount) := by
      calc _ ≤ ∑ _j : Fin k_irr, (M ^ 76 * F_in.nodeCount) := sum_le_sum fun j _ => hF_irr_nc j
        _ = k_irr * (M ^ 76 * F_in.nodeCount) := by rw [sum_const, card_fin, smul_eq_mul]
        _ ≤ d * (M ^ 76 * F_in.nodeCount) := Nat.mul_le_mul_right _ hk_M
    have h2 : 2 ≤ M ^ 76 * F_in.nodeCount := by
      have h4_76 : 4 ≤ M ^ 76 :=
        le_trans (by omega : 4 ≤ 4 ^ 1)
          ((Nat.pow_le_pow_left hM4 1).trans (Nat.pow_le_pow_right hM1 (by omega)))
      exact (by omega : 2 ≤ 4).trans (h4_76.trans (Nat.le_mul_of_pos_right _ hFin1))
    calc (∑ j : Fin k_irr, (F_irr j).nodeCount) + 2
        ≤ d * (M ^ 76 * F_in.nodeCount) + M ^ 76 * F_in.nodeCount := Nat.add_le_add hsum h2
      _ = (d + 1) * M ^ 76 * F_in.nodeCount := by ring
      _ ≤ M * M ^ 76 * F_in.nodeCount :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd1_M)
      _ ≤ M ^ 78 * F_in.nodeCount := by
          rw [← pow_succ']
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hM1 (by omega))

/-! #### Circuit construction for an irreducible factor -/

private noncomputable def evalGAtCircuit {F : Type*} [Field F] {n : ℕ} (d : ℕ)
    (nodes_d : Fin (d + 1) ↪ F) (nodes_Rw : Fin (2 * d ^ 2 + 3 * d + 1) ↪ F)
    (h₁ : Polynomial F) (C_H : SPCircuit F (n + 1)) (z₀ : F) : SPCircuit F n :=
  let C_Hz₀ := SPCircuit.substCircuit (shiftLastInputCircuit z₀) C_H
  let C_dHz₀ := SPCircuit.hasseDerivLastNodes nodes_d 1 C_Hz₀
  let C_rem := SPCircuit.add ![h₁.eval z₀, -1] ![SPCircuit.input (Fin.last n), C_Hz₀]
  let C_msum := SPCircuit.sumOn (Icc 1 (2 * d)) (fun m' => h₁.eval z₀ ^ (2 * d - m')) fun m' =>
    SPCircuit.coeffLastNodes nodes_Rw (m' - 1)
      (SPCircuit.mul ![C_dHz₀, SPCircuit.prodOn (range m') fun _ => C_rem])
  SPCircuit.add ![1, h₁.eval z₀ ^ (2 * d + 1) * z₀]
    ![SPCircuit.subsetLowPartNodes nodes_Rw univ d C_msum, SPCircuit.const 1]

private theorem polynomial_evalGAtCircuit {F : Type*} [Field F] {n d : ℕ}
    (nodes_d : Fin (d + 1) ↪ F) (nodes_Rw : Fin (2 * d ^ 2 + 3 * d + 1) ↪ F)
    {H : MvPolynomial (Fin (n + 1)) F} (hH_deg : H.totalDegree ≤ d)
    {C_H : SPCircuit F (n + 1)} (hC_H_poly : C_H.polynomial = H) (z₀ : F) :
    (evalGAtCircuit d nodes_d nodes_Rw (specZeroPoly H).derivative C_H z₀).polynomial =
      (paramRootPoly d H).eval (MvPolynomial.C z₀) := by
  set h₁ := (specZeroPoly H).derivative
  obtain ⟨hHz₀_deg, hmul_deg_all, halg_eq⟩ := evalGAt_algebraic_spec hH_deg z₀
  rw [← halg_eq]
  set H_z₀ := aeval (Fin.lastCases (X (Fin.last n) + C z₀) fun i => X i.castSucc) H
  dsimp only [evalGAtCircuit]
  set C_Hz₀ := SPCircuit.substCircuit (shiftLastInputCircuit z₀) C_H
  set C_dHz₀ := SPCircuit.hasseDerivLastNodes nodes_d 1 C_Hz₀
  set C_rem := SPCircuit.add ![h₁.eval z₀, -1] ![SPCircuit.input (Fin.last n), C_Hz₀]
  set C_msum := SPCircuit.sumOn (Icc 1 (2 * d)) (fun m' => h₁.eval z₀ ^ (2 * d - m')) fun m' =>
    SPCircuit.coeffLastNodes nodes_Rw (m' - 1)
      (SPCircuit.mul ![C_dHz₀, SPCircuit.prodOn (range m') fun _ => C_rem])
  have hHz₀_poly : C_Hz₀.polynomial = H_z₀ := by
    rw [SPCircuit.polynomial_substCircuit, hC_H_poly]
    exact congrArg (fun g => aeval g H) (funext fun k => polynomial_shiftLastInputCircuit z₀ k)
  have hdHz₀_poly : C_dHz₀.polynomial = MvPolynomial.pderiv (Fin.last n) H_z₀ := by
    rw [← polyHasseDerivLast_one]
    apply (lastVariableEquiv F n).injective
    rw [SPCircuit.lastVariableEquiv_hasseDerivLastNodes nodes_d 1
        (hHz₀_poly ▸ (degreeOf_le_totalDegree _ _).trans hHz₀_deg),
      hHz₀_poly, lastVariableEquiv_polyHasseDerivLast]
  have hterm_m (m' : ℕ) (hm' : m' ∈ Icc 1 (2 * d)) :
      (SPCircuit.coeffLastNodes nodes_Rw (m' - 1)
        (SPCircuit.mul ![C_dHz₀, SPCircuit.prodOn (range m') fun _ => C_rem])).polynomial =
      (lastVariableEquiv F n (MvPolynomial.pderiv (Fin.last n) H_z₀ *
        (MvPolynomial.C (h₁.eval z₀) * MvPolynomial.X (Fin.last n) - H_z₀) ^ m')).coeff
          (m' - 1) := by
    have hmul_p : (SPCircuit.mul ![C_dHz₀, SPCircuit.prodOn (range m') fun _ => C_rem]).polynomial =
        MvPolynomial.pderiv (Fin.last n) H_z₀ *
          (MvPolynomial.C (h₁.eval z₀) * MvPolynomial.X (Fin.last n) - H_z₀) ^ m' := by
      simp [C_rem, Fin.prod_univ_two, SPCircuit.polynomial_prodOn, hdHz₀_poly, hHz₀_poly,
        sub_eq_add_neg]
    rw [SPCircuit.polynomial_coeffLastNodes nodes_Rw
      (hmul_p ▸ (degreeOf_le_totalDegree _ _).trans (hmul_deg_all m' hm')), hmul_p]
  have hmsum_poly : C_msum.polynomial = ∑ m' ∈ Icc 1 (2 * d),
      MvPolynomial.C (h₁.eval z₀ ^ (2 * d - m')) *
        (lastVariableEquiv F n (MvPolynomial.pderiv (Fin.last n) H_z₀ *
          (MvPolynomial.C (h₁.eval z₀) * MvPolynomial.X (Fin.last n) - H_z₀) ^ m')).coeff
            (m' - 1) := by
    rw [SPCircuit.polynomial_sumOn]
    exact sum_congr rfl fun m' hm' => by rw [hterm_m m' hm']
  have hmsum_deg := subsetDegree_evalGAt_sum_le hmul_deg_all hmsum_poly
  rw [SPCircuit.polynomial_add, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [SPCircuit.polynomial_subsetLowPartNodes nodes_Rw univ hmsum_deg d, subsetLowPart_univ,
    SPCircuit.polynomial_const, map_one, one_mul, mul_one, hmsum_poly, add_comm]

private theorem productDepth_evalGAtCircuit_le {F : Type*} [Field F] {n d : ℕ}
    (nodes_d : Fin (d + 1) ↪ F) (nodes_Rw : Fin (2 * d ^ 2 + 3 * d + 1) ↪ F)
    (h₁ : Polynomial F) (C_H : SPCircuit F (n + 1)) (z₀ : F) :
    (evalGAtCircuit d nodes_d nodes_Rw h₁ C_H z₀).productDepth ≤ C_H.productDepth + 2 := by
  dsimp only [evalGAtCircuit]
  refine SPCircuit.productDepth_add_le _ _
    (Fin.forall_fin_two.mpr ⟨?_, by simp [SPCircuit.productDepth_const]⟩)
  dsimp only [Matrix.cons_val_zero]
  refine (SPCircuit.productDepth_subsetLowPartNodes_le _ _ _ _).trans ?_
  refine SPCircuit.productDepth_sumOn_le _ fun m' _ => ?_
  refine (SPCircuit.productDepth_coeffLastNodes_le _ _ _).trans ?_
  refine SPCircuit.productDepth_mul_le _ (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · dsimp only [Matrix.cons_val_zero]
    refine (SPCircuit.productDepth_hasseDerivLastNodes_le _ _ _).trans ?_
    exact (SPCircuit.productDepth_substCircuit_le (B := 0)
      (fun k => (productDepth_shiftLastInputCircuit z₀ k).le) _).trans (by omega)
  · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    refine SPCircuit.productDepth_prodOn_le (Δ := C_H.productDepth) fun _ _ => ?_
    refine SPCircuit.productDepth_add_le _ _
      (Fin.forall_fin_two.mpr ⟨by simp [SPCircuit.productDepth_input], ?_⟩)
    dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    exact (SPCircuit.productDepth_substCircuit_le (B := 0)
      (fun k => (productDepth_shiftLastInputCircuit z₀ k).le) _).trans (by omega)

private theorem depth_evalGAtCircuit_le {F : Type*} [Field F] {n d : ℕ}
    (nodes_d : Fin (d + 1) ↪ F) (nodes_Rw : Fin (2 * d ^ 2 + 3 * d + 1) ↪ F)
    (h₁ : Polynomial F) (C_H : SPCircuit F (n + 1)) (z₀ : F) :
    (evalGAtCircuit d nodes_d nodes_Rw h₁ C_H z₀).depth ≤ C_H.depth + 13 := by
  have hHz₀_d : (SPCircuit.substCircuit (shiftLastInputCircuit z₀) C_H).depth ≤ C_H.depth + 2 :=
    SPCircuit.depth_substCircuit_le (fun k => depth_shiftLastInputCircuit_le z₀ k) C_H
  have hdHz₀_d : (SPCircuit.hasseDerivLastNodes nodes_d 1
      (SPCircuit.substCircuit (shiftLastInputCircuit z₀) C_H)).depth ≤ C_H.depth + 5 :=
    (SPCircuit.depth_hasseDerivLastNodes_le _ _ _).trans (by omega)
  have hrem_d : (SPCircuit.add ![h₁.eval z₀, -1]
      ![SPCircuit.input (Fin.last n),
        SPCircuit.substCircuit (shiftLastInputCircuit z₀) C_H]).depth ≤ C_H.depth + 3 :=
    SPCircuit.depth_add_le _ _ (Fin.forall_fin_two.mpr
      ⟨by simp [SPCircuit.depth_input], by simpa using hHz₀_d⟩)
  dsimp only [evalGAtCircuit]
  refine SPCircuit.depth_add_le (D := C_H.depth + 12) _ _
    (Fin.forall_fin_two.mpr ⟨?_, by simp [SPCircuit.depth_const]⟩)
  dsimp only [Matrix.cons_val_zero]
  refine (SPCircuit.depth_subsetLowPartNodes_le _ _ _ _).trans
    ((Nat.add_le_add_right (m := C_H.depth + 9) ?_ 3).trans (by omega))
  refine SPCircuit.depth_sumOn_le (D := C_H.depth + 8) _ fun m' _ => ?_
  refine (SPCircuit.depth_coeffLastNodes_le _ _ _).trans
    ((Nat.add_le_add_right (m := C_H.depth + 6) ?_ 2).trans (by omega))
  refine SPCircuit.depth_mul_le (D := C_H.depth + 5) _ (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · dsimp only [Matrix.cons_val_zero]; exact hdHz₀_d
  · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    exact (SPCircuit.depth_prodOn_le (D := C_H.depth + 3) fun _ _ => hrem_d).trans (by omega)

private theorem wireSize_evalGAtCircuit_le {F : Type*} [Field F] {n d : ℕ}
    (nodes_d : Fin (d + 1) ↪ F) (nodes_Rw : Fin (2 * d ^ 2 + 3 * d + 1) ↪ F)
    (h₁ : Polynomial F) {C_H : SPCircuit F (n + 1)} {w : ℕ} (hw1 : 1 ≤ w)
    (hC_H_ws : SPCircuit.wireSize C_H ≤ 14 * (d + n + 5) ^ 3 * w) (z₀ : F) :
    SPCircuit.wireSize (evalGAtCircuit d nodes_d nodes_Rw h₁ C_H z₀) ≤ (d + n + 5) ^ 16 * w := by
  have hquad := circuit_ws_quad_bounds d n d le_rfl
  dsimp only at hquad
  let R_w := 2 * d ^ 2 + 3 * d
  generalize hR_def : d + n + 5 = R at hquad hC_H_ws ⊢
  obtain ⟨_, hn2_R2, hnR2, hRw_le, hn1_R2, hRwn_R2, hn1_sq_R2, _, _, _, _, _, _, _⟩ := hquad
  have hR5 : 5 ≤ R := by omega
  have hR1 : 1 ≤ R := by omega
  have hd1_R : d + 1 ≤ R := by omega
  have h2n5_R : 2 * n + 5 ≤ 3 * R := by omega
  have h2Rn2 : 2 * d + n + 2 ≤ 3 * R := by omega
  have hn4_R : n + 4 ≤ R := by omega
  have hIcc_R : #(Icc 1 (2 * d)) ≤ 2 * R := by simp; omega
  have hIccn_R : #(Icc 1 (2 * d)) + n + 1 ≤ 2 * R := by simp; omega
  have h2n4_R : 2 * n + 4 ≤ 2 * R := by omega
  have hm2_all : ∀ m' ∈ Icc 1 (2 * d), m' ≤ 2 * R := fun m' hm' => by
    have := (mem_Icc.mp hm').2; omega
  clear hR_def
  set C_Hz₀ := SPCircuit.substCircuit (shiftLastInputCircuit z₀) C_H
  set C_dHz₀ := SPCircuit.hasseDerivLastNodes nodes_d 1 C_Hz₀
  set C_rem := SPCircuit.add ![h₁.eval z₀, -1] ![SPCircuit.input (Fin.last n), C_Hz₀]
  have hHz₀_ws : SPCircuit.wireSize C_Hz₀ ≤ 19 * R ^ 3 * w := by
    have h1 := SPCircuit.wireSize_substCircuit_le (shiftLastInputCircuit z₀) C_H
    have hs : ∑ k : Fin (n + 1), SPCircuit.wireSize (shiftLastInputCircuit z₀ k) ≤
        (n + 1) * (3 * n + 7) := by
      calc _ ≤ ∑ _k : Fin (n + 1), (3 * n + 7) :=
            sum_le_sum fun k _ => wireSize_shiftLastInputCircuit_le z₀ k
        _ = (n + 1) * (3 * n + 7) := by rw [sum_const, card_fin, smul_eq_mul]
    have hnR : (n + 1) * (3 * n + 7) + (n + 1) ≤ 5 * R ^ 3 * w :=
      (hnR2.trans (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right hR1 (by omega)))).trans
        (Nat.le_mul_of_pos_right _ hw1)
    linarith
  have hdHz₀_ws : SPCircuit.wireSize C_dHz₀ ≤ 27 * R ^ 4 * w := by
    have h1 := SPCircuit.wireSize_hasseDerivLastNodes_le nodes_d 1 C_Hz₀
    have hn2 : 6 * (n + 2) ^ 2 ≤ 6 * R ^ 3 * w :=
      ((Nat.mul_le_mul_left 6 hn2_R2).trans
        (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_right hR1 (by omega)))).trans
          (Nat.le_mul_of_pos_right _ hw1)
    have hmul := Nat.mul_le_mul hd1_R
      (show SPCircuit.wireSize C_Hz₀ + 6 * (n + 2) ^ 2 ≤ 25 * R ^ 3 * w by linarith)
    have h2R : 2 * R ≤ 2 * R ^ 4 * w :=
      (Nat.mul_le_mul_left 2
        (by simpa using Nat.pow_le_pow_right hR1 (by omega : 1 ≤ 4))).trans
          (Nat.le_mul_of_pos_right _ hw1)
    linarith [show R * (25 * R ^ 3 * w) = 25 * R ^ 4 * w by ring]
  have hrem_ws : SPCircuit.wireSize C_rem ≤ 22 * R ^ 3 * w := by
    have h1 := SPCircuit.wireSize_add_le ![h₁.eval z₀, -1] ![SPCircuit.input (Fin.last n), C_Hz₀]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      SPCircuit.wireSize_input] at h1
    have h3R3 : 2 * n + 5 ≤ 3 * R ^ 3 * w :=
      (h2n5_R.trans (Nat.mul_le_mul_left 3
        (by simpa using Nat.pow_le_pow_right hR1 (by omega : 1 ≤ 3)))).trans
          (Nat.le_mul_of_pos_right _ hw1)
    linarith
  have hterm_ws : ∀ m' ∈ Icc 1 (2 * d),
      SPCircuit.wireSize (SPCircuit.coeffLastNodes nodes_Rw (m' - 1)
        (SPCircuit.mul ![C_dHz₀, SPCircuit.prodOn (range m') fun _ => C_rem])) ≤
      160 * R ^ 6 * w := by
    intro m' hm'
    refine (SPCircuit.wireSize_coeffLastNodes_le _ _ _).trans ?_
    have hprod_ws : (SPCircuit.prodOn (range m') fun _ => C_rem).wireSize ≤ 46 * R ^ 4 * w := by
      refine (SPCircuit.wireSize_prodOn_le _ _).trans ?_
      rw [sum_const, card_range, smul_eq_mul]
      have hp := Nat.mul_le_mul (hm2_all m' hm') hrem_ws
      have hm_d : m' ≤ 2 * d := (mem_Icc.mp hm').2
      have h3R4 : m' + n + 2 ≤ 2 * R ^ 4 * w := by
        have hle3 : m' + n + 2 ≤ 3 * R := (Nat.add_le_add_right
          (Nat.add_le_add_right hm_d n) 2).trans h2Rn2
        have h3_2R4 : 3 * R ≤ 2 * R ^ 4 := by
          have h3_2R2 : 3 ≤ 2 * R ^ 3 :=
            le_trans (by norm_num : 3 ≤ 2 * 5 ^ 3)
              (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hR5 3))
          calc 3 * R ≤ (2 * R ^ 3) * R := Nat.mul_le_mul_right R h3_2R2
            _ = 2 * R ^ 4 := by ring
        exact (hle3.trans h3_2R4).trans (Nat.le_mul_of_pos_right _ hw1)
      linarith [show (2 * R) * (22 * R ^ 3 * w) = 44 * R ^ 4 * w by ring]
    have hmul_ws : SPCircuit.wireSize (SPCircuit.mul ![C_dHz₀,
        SPCircuit.prodOn (range m') fun _ => C_rem]) ≤ 75 * R ^ 4 * w := by
      have h1 := SPCircuit.wireSize_mul_le ![C_dHz₀, SPCircuit.prodOn (range m') fun _ => C_rem]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
      have hn4 : n + 4 ≤ 2 * R ^ 4 * w := by
        calc n + 4 ≤ R := hn4_R
          _ ≤ R ^ 4 := by simpa using Nat.pow_le_pow_right hR1 (by omega : 1 ≤ 4)
          _ ≤ 2 * R ^ 4 := by omega
          _ ≤ 2 * R ^ 4 * w := Nat.le_mul_of_pos_right _ hw1
      linarith
    have hn2 : (n + 1) ^ 2 + n ≤ 2 * R ^ 4 * w :=
      (hn1_R2.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hR1 (by omega)))).trans
        (Nat.le_mul_of_pos_right _ hw1)
    have hmul_out := Nat.mul_le_mul hRw_le
      (show (SPCircuit.mul ![C_dHz₀, SPCircuit.prodOn (range m') fun _ => C_rem]).wireSize +
        (n + 1) ^ 2 + n ≤ 77 * R ^ 4 * w by linarith)
    have htail : (2 * d ^ 2 + 3 * d + 1) + n + 1 ≤ 6 * R ^ 6 * w :=
      ((hRwn_R2.trans (Nat.mul_le_mul_right _ (by omega : 3 ≤ 6))).trans
        (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_right hR1 (by omega)))).trans
          (Nat.le_mul_of_pos_right _ hw1)
    linarith [show (2 * R ^ 2) * (77 * R ^ 4 * w) = 154 * R ^ 6 * w by ring]
  let C_msum : SPCircuit F n := SPCircuit.sumOn (Icc 1 (2 * d))
    (fun m' => h₁.eval z₀ ^ (2 * d - m')) fun m' =>
      SPCircuit.coeffLastNodes nodes_Rw (m' - 1)
        (SPCircuit.mul ![C_dHz₀, SPCircuit.prodOn (range m') fun _ => C_rem])
  have hmsum_ws : SPCircuit.wireSize C_msum ≤ 322 * R ^ 7 * w := by
    refine (SPCircuit.wireSize_sumOn_le _ _ _).trans ?_
    have hs : ∑ m' ∈ Icc 1 (2 * d),
        SPCircuit.wireSize (SPCircuit.coeffLastNodes nodes_Rw (m' - 1)
          (SPCircuit.mul ![C_dHz₀, SPCircuit.prodOn (range m') fun _ => C_rem])) ≤
        (2 * R) * (160 * R ^ 6 * w) := by
      calc _ ≤ ∑ _m' ∈ Icc 1 (2 * d), (160 * R ^ 6 * w) := sum_le_sum hterm_ws
        _ = #(Icc 1 (2 * d)) * (160 * R ^ 6 * w) := by rw [sum_const, smul_eq_mul]
        _ ≤ (2 * R) * (160 * R ^ 6 * w) := Nat.mul_le_mul_right _ hIcc_R
    have htail : #(Icc 1 (2 * d)) + n + 1 ≤ 2 * R ^ 7 * w :=
      (hIccn_R.trans (Nat.mul_le_mul_left 2
        (by simpa using Nat.pow_le_pow_right hR1 (by omega : 1 ≤ 7)))).trans
          (Nat.le_mul_of_pos_right _ hw1)
    linarith [show (2 * R) * (160 * R ^ 6 * w) = 320 * R ^ 7 * w by ring]
  have hsub_ws : SPCircuit.wireSize (SPCircuit.subsetLowPartNodes nodes_Rw univ d C_msum) ≤
      655 * R ^ 9 * w := by
    refine (SPCircuit.wireSize_subsetLowPartNodes_le _ _ _ _).trans ?_
    have hn2 : 4 * (n + 1) ^ 2 ≤ 4 * R ^ 7 * w :=
      ((Nat.mul_le_mul_left 4 hn1_sq_R2).trans
        (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right hR1 (by omega)))).trans
          (Nat.le_mul_of_pos_right _ hw1)
    have hmul := Nat.mul_le_mul hRw_le (Nat.add_le_add hmsum_ws hn2)
    have htail : (2 * d ^ 2 + 3 * d + 1) + n + 1 ≤ 3 * R ^ 9 * w :=
      (hRwn_R2.trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right hR1 (by omega)))).trans
        (Nat.le_mul_of_pos_right _ hw1)
    linarith [show (2 * R ^ 2) * (322 * R ^ 7 * w + 4 * R ^ 7 * w) = 652 * R ^ 9 * w by ring]
  change SPCircuit.wireSize (SPCircuit.add ![1, h₁.eval z₀ ^ (2 * d + 1) * z₀]
    ![SPCircuit.subsetLowPartNodes nodes_Rw univ d C_msum, SPCircuit.const 1]) ≤ R ^ 16 * w
  have h1 := SPCircuit.wireSize_add_le ![1, h₁.eval z₀ ^ (2 * d + 1) * z₀]
    ![SPCircuit.subsetLowPartNodes nodes_Rw univ d C_msum, SPCircuit.const 1]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    SPCircuit.wireSize_const] at h1
  have h660 : 660 * R ^ 9 ≤ R ^ 16 :=
    (Nat.mul_le_mul_right _ (le_trans (by norm_num : 660 ≤ 5 ^ 7)
      (Nat.pow_le_pow_left hR5 7))).trans_eq (by rw [← pow_add])
  have htail : 2 * n + 4 ≤ 5 * R ^ 9 * w :=
    ((h2n4_R.trans (Nat.mul_le_mul_right R (by omega : 2 ≤ 5))).trans
      (Nat.mul_le_mul_left 5
        (by simpa using Nat.pow_le_pow_right hR1 (by omega : 1 ≤ 9)))).trans
          (Nat.le_mul_of_pos_right _ hw1)
  linarith [Nat.mul_le_mul_right w h660]

private theorem wireSize_factorIrred_tail_le {F : Type*} [Field F] {n d m : ℕ} (hmd : m ≤ d)
    (nodes_d2 : Fin (d ^ 2 + 1) ↪ F) (b : Fin n → F) (scale : F)
    {C_aw : SPCircuit F n} {w : ℕ} (hw1 : 1 ≤ w)
    (hC_aw_ws : SPCircuit.wireSize C_aw ≤ (d + n + 5) ^ 78 * w) :
    SPCircuit.wireSize (SPCircuit.substCircuit (SPCircuit.affineInput id (fun _ => 1) (-b))
      (SPCircuit.add ![scale] ![SPCircuit.subsetLowPartNodes nodes_d2 univ d C_aw])) ≤
      (d + n + 5) ^ 82 * w := by
  have hquad := circuit_ws_quad_bounds d n m hmd
  dsimp only at hquad
  generalize hR_def : d + n + 5 = R at hquad hC_aw_ws ⊢
  obtain ⟨_, _, _, _, _, _, hn1_sq_R2, _, _, _, _, hd2_R2, hd2n_R2, haff_R2⟩ := hquad
  have hR5 : 5 ≤ R := by omega
  have hR1 : 1 ≤ R := by omega
  have hn2_R : n + 2 ≤ R := by omega
  clear hR_def
  set C_tr := SPCircuit.subsetLowPartNodes nodes_d2 univ d C_aw
  set C_scaled := SPCircuit.add ![scale] ![C_tr]
  have htr_step := SPCircuit.wireSize_subsetLowPartNodes_le nodes_d2 univ d C_aw
  change SPCircuit.wireSize C_tr ≤ _ at htr_step
  have hsc_step := SPCircuit.wireSize_add_le ![scale] ![C_tr]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at hsc_step
  change SPCircuit.wireSize C_scaled ≤ _ at hsc_step
  have hj_step := SPCircuit.wireSize_substCircuit_le
    (SPCircuit.affineInput id (fun _ => (1 : F)) (-b)) C_scaled
  generalize SPCircuit.wireSize C_aw = ws_aw at hC_aw_ws htr_step
  generalize SPCircuit.wireSize C_tr = ws_tr at htr_step hsc_step
  generalize SPCircuit.wireSize C_scaled = ws_sc at hsc_step hj_step
  have hC_tr_ws : ws_tr ≤ 3 * R ^ 80 * w := by
    have hn2 : 4 * (n + 1) ^ 2 ≤ R ^ 78 * w := by
      have h4_3 : 4 * R ^ 2 ≤ R ^ 3 :=
        (Nat.mul_le_mul_right _ (by omega : 4 ≤ R)).trans_eq (by rw [← pow_succ'])
      exact (((Nat.mul_le_mul_left 4 hn1_sq_R2).trans h4_3).trans
        (Nat.pow_le_pow_right hR1 (by omega))).trans (Nat.le_mul_of_pos_right _ hw1)
    have hmul := Nat.mul_le_mul hd2_R2 (Nat.add_le_add hC_aw_ws hn2)
    have htail : (d ^ 2 + 1) + n + 1 ≤ R ^ 80 * w := by
      have h2_3 : 2 * R ^ 2 ≤ R ^ 3 :=
        (Nat.mul_le_mul_right _ (by omega : 2 ≤ R)).trans_eq (by rw [← pow_succ'])
      exact ((hd2n_R2.trans h2_3).trans (Nat.pow_le_pow_right hR1 (by omega))).trans
        (Nat.le_mul_of_pos_right _ hw1)
    have hm2 : R ^ 2 * (R ^ 78 * w + R ^ 78 * w) = 2 * R ^ 80 * w := by ring
    calc ws_tr ≤ (d ^ 2 + 1) * (ws_aw + 4 * (n + 1) ^ 2) + ((d ^ 2 + 1) + n + 1) :=
          htr_step.trans_eq (by ring)
      _ ≤ R ^ 2 * (R ^ 78 * w + R ^ 78 * w) + R ^ 80 * w := Nat.add_le_add hmul htail
      _ = 3 * R ^ 80 * w := by rw [hm2]; ring
  have hC_sc_ws : ws_sc ≤ 4 * R ^ 80 * w := by
    have hn2_80 : n + 2 ≤ R ^ 80 * w :=
      (hn2_R.trans (by simpa using Nat.pow_le_pow_right hR1 (by omega : 1 ≤ 80))).trans
        (Nat.le_mul_of_pos_right _ hw1)
    calc ws_sc ≤ ws_tr + (n + 2) := hsc_step.trans_eq (by ring)
      _ ≤ 3 * R ^ 80 * w + R ^ 80 * w := Nat.add_le_add hC_tr_ws hn2_80
      _ = 4 * R ^ 80 * w := by ring
  have haff : (∑ i : Fin n, (SPCircuit.affineInput id (fun _ => (1 : F)) (-b) i).wireSize) + n ≤
      R ^ 80 * w := by
    have hs : ∑ i : Fin n, SPCircuit.wireSize (SPCircuit.affineInput id (fun _ => (1 : F)) (-b) i) ≤
        n * (3 * n + 4) := by
      calc _ ≤ ∑ _i : Fin n, (3 * n + 4) :=
            sum_le_sum fun i _ => SPCircuit.wireSize_affineInput_le _ _ _ i
        _ = n * (3 * n + 4) := by rw [sum_const, card_fin, smul_eq_mul]
    have h4_3 : 4 * R ^ 2 ≤ R ^ 3 :=
      (Nat.mul_le_mul_right _ (by omega : 4 ≤ R)).trans_eq (by rw [← pow_succ'])
    exact ((Nat.add_le_add_right hs n).trans haff_R2).trans
      ((h4_3.trans (Nat.pow_le_pow_right hR1 (by omega))).trans (Nat.le_mul_of_pos_right _ hw1))
  have h5_82 : 5 * R ^ 80 * w ≤ R ^ 82 * w :=
    Nat.mul_le_mul_right _
      (((Nat.mul_le_mul_right _ hR5).trans_eq (by rw [← pow_succ'])).trans
        (Nat.pow_le_pow_right hR1 (by omega)))
  calc _ ≤ ws_sc +
        ((∑ i : Fin n, (SPCircuit.affineInput id (fun _ => (1 : F)) (-b) i).wireSize) + n) :=
          hj_step.trans_eq (by ring)
    _ ≤ 4 * R ^ 80 * w + R ^ 80 * w := Nat.add_le_add hC_sc_ws haff
    _ = 5 * R ^ 80 * w := by ring
    _ ≤ R ^ 82 * w := h5_82

private theorem exists_spCircuit_of_irred_dvd {F : Type*} [Field F] {n d : ℕ}
    (hchar : CharZeroOrGt F ((d + 2) ^ 5))
    {f h : MvPolynomial (Fin n) F} (hf0 : f ≠ 0) (hd : f.totalDegree ≤ d)
    (hh_irr : Irreducible h) (hm1 : 1 ≤ h.totalDegree) (hh_dvd : h ∣ f)
    (C_in : SPCircuit F n) (hC_in : C_in.polynomial = f) :
    ∃ C_out : SPCircuit F n,
      C_out.polynomial = h ∧
      C_out.productDepth ≤ C_in.productDepth + 7 ∧
      C_out.depth ≤ C_in.depth + 40 ∧
      SPCircuit.wireSize C_out ≤ (d + n + 5) ^ 82 * SPCircuit.wireSize C_in := by
  classical
  have hchar_bounds := charZeroOrGt_le_pow5 d
  obtain ⟨e, a, b, c_m, c_den, hmd, _he1, _hed, _hc_m, _hc_den_ne, hPf_deg, hH_deg,
    hspec_deg, hDden_deg, hPhim_deg, hrec_h⟩ :=
    exists_irreducible_preproc_data hchar hf0 hd hh_irr hm1 hh_dvd
  set m := h.totalDegree
  set P_f := preprocPoly a b f
  set H := polyHasseDerivLast (e - 1) P_f
  set h₀ := specZeroPoly (C c_m⁻¹ * preprocPoly a b h)
  set h₁ := (specZeroPoly H).derivative
  let D_z := (2 * d + 1) * d + 1
  let D_den := h₁ ^ (2 * d + 1)
  let R_w := 2 * d ^ 2 + 3 * d
  let nodes_d := hchar.natNodes (r := d) hchar_bounds.1
  let nodes_Rw := hchar.natNodes (r := R_w) hchar_bounds.2.2.1
  let nodes_Dz := hchar.natNodes (r := D_z) hchar_bounds.2.2.2.1
  let nodes_d2 := hchar.natNodes (r := d ^ 2) hchar_bounds.2.2.2.2.1
  have hchar_aw : CharZeroOrGt F (max (m ^ 2) (m ^ 2 * D_z + m)) :=
    hchar.mono (hchar_bounds.2.2.2.2.2 m hmd)
  let C_Pf : SPCircuit F (n + 1) := SPCircuit.substCircuit (preprocInputCircuit a b) C_in
  have hC_Pf_poly : C_Pf.polynomial = P_f := by
    rw [SPCircuit.polynomial_substCircuit, hC_in]
    exact congrArg (fun g => aeval g f) (funext fun i => polynomial_preprocInputCircuit a b i)
  let C_H : SPCircuit F (n + 1) := SPCircuit.hasseDerivLastNodes nodes_d (e - 1) C_Pf
  have hC_H_poly : C_H.polynomial = H := by
    dsimp only [H]
    apply (lastVariableEquiv F n).injective
    rw [SPCircuit.lastVariableEquiv_hasseDerivLastNodes nodes_d (e - 1)
      (hC_Pf_poly ▸ (degreeOf_le_totalDegree _ _).trans hPf_deg), hC_Pf_poly,
      lastVariableEquiv_polyHasseDerivLast]
  let evalGAt := evalGAtCircuit d nodes_d nodes_Rw h₁ C_H
  let gC : Fin (D_z + 1) → SPCircuit F n := fun s =>
    SPCircuit.interpScalar nodes_Dz s.val fun j => evalGAt (nodes_Dz j)
  let aC : Fin (m + 1) → SPCircuit F n := fun r => SPCircuit.const (h₀.coeff r.val)
  let hC : Fin (D_z + 1) → SPCircuit F n := fun s => SPCircuit.const (D_den.coeff s.val)
  let C_aw : SPCircuit F n := awGeneralCircuit m D_z hchar_aw aC gC hC m
  have hC_aw_poly : C_aw.polynomial =
      (awPhiPoly F m D_z (fun r => MvPolynomial.C (h₀.coeff r))
        (fun s => (paramRootPoly d H).coeff s)
        (fun s => MvPolynomial.C (D_den.coeff s))).coeff m := by
    rw [polynomial_awGeneralCircuit]
    obtain ⟨hG_deg, _⟩ := natDegree_paramRootPoly_le hH_deg
    have hconst_eq {k : ℕ} (p : Polynomial F) (hp : p.natDegree ≤ k) :
        (fun i => if hi : i < k + 1 then (SPCircuit.const (n := n) (p.coeff i)).polynomial else 0) =
          fun i => MvPolynomial.C (p.coeff i) := by
      funext i
      split_ifs with hi
      · exact SPCircuit.polynomial_const _
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt (Nat.le_of_not_lt hi)), map_zero]
    have hg_eq' : (fun s => if hs : s < D_z + 1 then (gC ⟨s, hs⟩).polynomial else 0) =
        fun s => (paramRootPoly d H).coeff s := by
      funext s
      split_ifs with hs
      · exact SPCircuit.polynomial_interpScalar nodes_Dz s hG_deg fun j =>
          polynomial_evalGAtCircuit nodes_d nodes_Rw hH_deg hC_H_poly (nodes_Dz j)
      · symm
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (hG_deg.trans_lt (Nat.le_of_not_lt hs))
    rw [hconst_eq h₀ hspec_deg.le, hg_eq', hconst_eq D_den hDden_deg]
  let C_tr : SPCircuit F n := SPCircuit.subsetLowPartNodes nodes_d2 univ d C_aw
  let C_scaled : SPCircuit F n := SPCircuit.add ![(-1 : F) ^ m * c_m * c_den⁻¹] ![C_tr]
  let C_j : SPCircuit F n :=
    SPCircuit.substCircuit (SPCircuit.affineInput id (fun _ => 1) (-b)) C_scaled
  refine ⟨C_j, ?_, ?_, ?_, ?_⟩
  · have haw_deg : ∀ s ∈ C_aw.polynomial.support, subsetDegree univ s ≤ d ^ 2 := by
      intro s hs
      rw [subsetDegree_univ]
      exact (le_totalDegree hs).trans (hC_aw_poly.symm ▸ hPhim_deg)
    rw [SPCircuit.polynomial_substCircuit]
    have hsc_poly : C_scaled.polynomial =
        MvPolynomial.C ((-1 : F) ^ m * c_m * c_den⁻¹) * truncateTotalDegree d C_aw.polynomial := by
      simp [C_scaled, C_tr, SPCircuit.polynomial_subsetLowPartNodes nodes_d2 univ haw_deg d,
        subsetLowPart_univ]
    rw [hsc_poly, hC_aw_poly, ← hrec_h, MvPolynomial.shift]
    exact congrArg (fun g => aeval g _)
      (funext fun i => by simp [SPCircuit.polynomial_affineInput])
  · have hCH_pd : C_H.productDepth ≤ C_in.productDepth :=
      (SPCircuit.productDepth_hasseDerivLastNodes_le _ _ _).trans
        ((SPCircuit.productDepth_substCircuit_le (B := 0)
          (fun i => (productDepth_preprocInputCircuit a b i).le) _).trans (by omega))
    refine (SPCircuit.productDepth_substCircuit_le (B := 0)
      (fun i => (SPCircuit.productDepth_affineInput _ _ _ i).le) _).trans ?_
    rw [add_zero]
    refine SPCircuit.productDepth_add_le _ _ fun idx => ?_
    fin_cases idx
    dsimp only [Matrix.cons_val_zero]
    refine (SPCircuit.productDepth_subsetLowPartNodes_le _ _ _ _).trans ?_
    refine (productDepth_awGeneralCircuit_le m D_z hchar_aw (Δ := C_in.productDepth + 2)
      (fun _ => (SPCircuit.productDepth_const _).le.trans (Nat.zero_le _))
      (fun s => SPCircuit.productDepth_interpScalar_le _ _ fun j =>
        (productDepth_evalGAtCircuit_le nodes_d nodes_Rw h₁ C_H (nodes_Dz j)).trans (by omega))
      (fun _ => (SPCircuit.productDepth_const _).le.trans (Nat.zero_le _)) m).trans (by omega)
  · have hPf_d : C_Pf.depth ≤ C_in.depth + 2 :=
      SPCircuit.depth_substCircuit_le (fun i => depth_preprocInputCircuit_le a b i) C_in
    have hH_d : C_H.depth ≤ C_in.depth + 5 :=
      (SPCircuit.depth_hasseDerivLastNodes_le _ _ _).trans (by omega)
    have hgC_d (s : Fin (D_z + 1)) : (gC s).depth ≤ C_in.depth + 19 :=
      SPCircuit.depth_interpScalar_le _ _ fun j =>
        (depth_evalGAtCircuit_le nodes_d nodes_Rw h₁ C_H (nodes_Dz j)).trans (by omega)
    have hconst_d : ∀ c : F, (SPCircuit.const (n := n) c).depth ≤ C_in.depth + 19 := fun _ =>
      (SPCircuit.depth_const _).le.trans (by omega)
    have haw_d : C_aw.depth ≤ C_in.depth + 34 :=
      depth_awGeneralCircuit_le m D_z hchar_aw (D := C_in.depth + 19)
        (fun _ => hconst_d _) hgC_d (fun _ => hconst_d _) m
    have htr_d : C_tr.depth ≤ C_in.depth + 37 :=
      (SPCircuit.depth_subsetLowPartNodes_le _ _ _ _).trans (by omega)
    have hsc_d : C_scaled.depth ≤ C_in.depth + 38 :=
      SPCircuit.depth_add_le (D := C_in.depth + 37) _ _ fun idx => by
        fin_cases idx
        exact htr_d
    exact (SPCircuit.depth_substCircuit_le (fun i => SPCircuit.depth_affineInput_le _ _ _ i)
      C_scaled).trans (by omega)
  · have hW1 : 1 ≤ SPCircuit.wireSize C_in := SPCircuit.wireSize_pos C_in
    have hquad := circuit_ws_quad_bounds d n m hmd
    dsimp only at hquad
    change _ ∧ _ ∧ _ ∧ R_w + 1 ≤ _ ∧ _ ∧ (R_w + 1) + n + 1 ≤ _ ∧ _ ∧
      D_z + 1 ≤ _ ∧ (D_z + 1) + n + 1 ≤ _ ∧ m + D_z + 3 ≤ _ ∧
      (m + 1) + 2 * (D_z + 1) ≤ _ ∧ _ at hquad
    have hC_H_ws : SPCircuit.wireSize C_H ≤ 14 * (d + n + 5) ^ 3 * SPCircuit.wireSize C_in := by
      have ⟨hnR1, hn2_R2, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hquad
      generalize hR_def : d + n + 5 = R at hnR1 hn2_R2 ⊢
      have hR1 : 1 ≤ R := by omega
      have hd1_R : d + 1 ≤ R := by omega
      have hn2_R : n + 2 ≤ R := by omega
      clear hR_def
      have hC_Pf_ws : SPCircuit.wireSize C_Pf ≤ 6 * R ^ 2 * SPCircuit.wireSize C_in := by
        have h1 := SPCircuit.wireSize_substCircuit_le (preprocInputCircuit a b) C_in
        have hs : ∑ i : Fin n, (preprocInputCircuit a b i).wireSize ≤ n * (4 * n + 9) := by
          calc _ ≤ ∑ _i : Fin n, (4 * n + 9) :=
            sum_le_sum fun i _ => wireSize_preprocInputCircuit_le a b i
            _ = n * (4 * n + 9) := by rw [sum_const, card_fin, smul_eq_mul]
        have h5R2 : 5 * R ^ 2 ≤ 5 * R ^ 2 * C_in.wireSize := Nat.le_mul_of_pos_right _ hW1
        have h1R2 : C_in.wireSize ≤ R ^ 2 * C_in.wireSize := by
          simpa using Nat.mul_le_mul_right C_in.wireSize (Nat.one_le_pow 2 R hR1)
        linarith
      have h1 := SPCircuit.wireSize_hasseDerivLastNodes_le nodes_d (e - 1) C_Pf
      have hn2 : 6 * (n + 2) ^ 2 ≤ 6 * R ^ 2 * C_in.wireSize :=
        (Nat.mul_le_mul_left 6 hn2_R2).trans (Nat.le_mul_of_pos_right _ hW1)
      have hmul := Nat.mul_le_mul hd1_R
        (show C_Pf.wireSize + 6 * (n + 2) ^ 2 ≤ 12 * R ^ 2 * C_in.wireSize by linarith)
      have h2R : 2 * R ≤ 2 * R ^ 3 * C_in.wireSize :=
        (Nat.mul_le_mul_left 2 (by simpa using Nat.pow_le_pow_right hR1 (by omega : 1 ≤ 3))).trans
          (Nat.le_mul_of_pos_right _ hW1)
      linarith [show R * (12 * R ^ 2 * C_in.wireSize) = 12 * R ^ 3 * C_in.wireSize by ring]
    have hevalG_ws : ∀ z₀, (evalGAt z₀).wireSize ≤ (d + n + 5) ^ 16 * C_in.wireSize :=
      wireSize_evalGAtCircuit_le nodes_d nodes_Rw h₁ hW1 hC_H_ws
    have hC_aw_ws : C_aw.wireSize ≤ (d + n + 5) ^ 78 * C_in.wireSize := by
      obtain ⟨_, _, _, _, _, _, _, hDz_R, hDzn_R2, hbase, hK_R, _, _, _⟩ := hquad
      generalize hR_def : d + n + 5 = R at hDz_R hDzn_R2 hbase hK_R hevalG_ws ⊢
      have hR5 : 5 ≤ R := by omega
      have hR1 : 1 ≤ R := by omega
      have hn1_R : n + 1 ≤ R := by omega
      have hn_R : n ≤ R := by omega
      clear hR_def
      have hgC_ws (s : Fin (D_z + 1)) : (gC s).wireSize ≤ R ^ 19 * C_in.wireSize := by
        refine (SPCircuit.wireSize_interpScalar_le nodes_Dz s.val fun j =>
          hevalG_ws (nodes_Dz j)).trans ?_
        have hmul := Nat.mul_le_mul_right (R ^ 16 * C_in.wireSize) hDz_R
        have htail : (D_z + 1) + n + 1 ≤ 3 * R ^ 18 * C_in.wireSize :=
          (hDzn_R2.trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right hR1 (by omega)))).trans
            (Nat.le_mul_of_pos_right _ hW1)
        have h5R : 5 * R ^ 18 ≤ R ^ 19 :=
          (Nat.mul_le_mul_right _ hR5).trans_eq (by rw [← pow_succ'])
        linarith [Nat.mul_le_mul_right C_in.wireSize h5R,
          show (2 * R ^ 2) * (R ^ 16 * C_in.wireSize) = 2 * R ^ 18 * C_in.wireSize by ring]
      have hconst_ws : ∀ c : F, (SPCircuit.const (n := n) c).wireSize ≤ R ^ 19 * C_in.wireSize :=
        fun _ => (SPCircuit.wireSize_const _).le.trans
          ((hn1_R.trans (by simpa using Nat.pow_le_pow_right hR1 (by omega : 1 ≤ 19))).trans
            (Nat.le_mul_of_pos_right _ hW1))
      have haw_cost : awUniversalCost m D_z ≤ R ^ 55 := by
        calc awUniversalCost m D_z ≤ 4 * (R ^ 3) ^ 18 :=
              Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hbase 18)
          _ ≤ R * (R ^ 3) ^ 18 := Nat.mul_le_mul_right _ (by omega)
          _ = R ^ 55 := by rw [← pow_mul, ← pow_succ']
      refine (wireSize_awGeneralCircuit_le m D_z hchar_aw
        (fun _ => hconst_ws _) hgC_ws (fun _ => hconst_ws _) m).trans ?_
      have ht1 : ((m + 1) + 2 * (D_z + 1)) * (R ^ 19 * C_in.wireSize) ≤ R ^ 55 * C_in.wireSize := by
        have h5_22 : 5 * R ^ 21 ≤ R ^ 22 :=
          (Nat.mul_le_mul_right _ hR5).trans_eq (by rw [← pow_succ'])
        have h1 : (5 * R ^ 2) * (R ^ 19 * C_in.wireSize) ≤ R ^ 22 * C_in.wireSize :=
          (show (5 * R ^ 2) * (R ^ 19 * C_in.wireSize) = 5 * R ^ 21 * C_in.wireSize by
            ring).le.trans (Nat.mul_le_mul_right _ h5_22)
        exact ((Nat.mul_le_mul_right _ hK_R).trans h1).trans
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hR1 (by omega)))
      have hn_55 : n ≤ R ^ 55 * C_in.wireSize :=
        (hn_R.trans (by simpa using Nat.pow_le_pow_right hR1 (by omega : 1 ≤ 55))).trans
          (Nat.le_mul_of_pos_right _ hW1)
      have h5_78 : 5 * R ^ 55 ≤ R ^ 78 :=
        ((Nat.mul_le_mul_right _ hR5).trans_eq (by rw [← pow_succ'])).trans
          (Nat.pow_le_pow_right hR1 (by omega))
      have haw_w : 3 * awUniversalCost m D_z ≤ 3 * R ^ 55 * C_in.wireSize :=
        (Nat.mul_le_mul_left 3 haw_cost).trans (Nat.le_mul_of_pos_right _ hW1)
      calc ((m + 1) + 2 * (D_z + 1)) * (R ^ 19 * C_in.wireSize) + 3 * awUniversalCost m D_z + n
          ≤ R ^ 55 * C_in.wireSize + 3 * R ^ 55 * C_in.wireSize + R ^ 55 * C_in.wireSize :=
            Nat.add_le_add (Nat.add_le_add ht1 haw_w) hn_55
        _ = 5 * R ^ 55 * C_in.wireSize := by ring
        _ ≤ R ^ 78 * C_in.wireSize := Nat.mul_le_mul_right _ h5_78
    exact wireSize_factorIrred_tail_le hmd nodes_d2 b ((-1 : F) ^ m * c_m * c_den⁻¹) hW1 hC_aw_ws

/-- **Constant-depth `SPCircuit` closure under multivariate factorization** in zero or large
characteristic (`CharZeroOrGt F ((d + 2) ^ 5)`). -/
theorem exists_spCircuit_of_dvd {F : Type*} [Field F] {n d : ℕ}
    (hchar : CharZeroOrGt F ((d + 2) ^ 5))
    {f g : MvPolynomial (Fin n) F} (hf0 : f ≠ 0) (hd : f.totalDegree ≤ d) (hdvd : g ∣ f)
    (C_in : SPCircuit F n) (hC_in : C_in.polynomial = f) :
    ∃ C_out : SPCircuit F n,
      C_out.polynomial = g ∧
      C_out.productDepth ≤ C_in.productDepth + 9 ∧
      C_out.depth ≤ C_in.depth + 42 ∧
      SPCircuit.wireSize C_out ≤ factorClosureCircuitCost d n * SPCircuit.wireSize C_in := by
  classical
  have hg0 : g ≠ 0 := fun h0 => hf0 (zero_dvd_iff.mp (h0 ▸ hdvd))
  obtain ⟨c_g, k_irr, hs, _, hk_le, hg_eq, hhs⟩ := exists_prod_irreducible_of_ne_zero hg0
  have hg_deg : g.totalDegree ≤ d := by
    obtain ⟨u, rfl⟩ := hdvd
    rw [MvPolynomial.totalDegree_mul_of_isDomain hg0 (right_ne_zero_of_mul hf0)] at hd
    omega
  choose C_irr hC_irr_poly hC_irr_pdepth hC_irr_depth hC_irr_ws using fun j : Fin k_irr =>
    let ⟨hh_irr, hm1, hh_dvd_g⟩ := hhs j
    exists_spCircuit_of_irred_dvd hchar hf0 hd hh_irr hm1 (hh_dvd_g.trans hdvd) C_in hC_in
  let C_prod : SPCircuit F n := SPCircuit.prodOn univ C_irr
  let C_out : SPCircuit F n := SPCircuit.add ![c_g] ![C_prod]
  refine ⟨C_out, ?_, ?_, ?_, ?_⟩
  · simp [C_out, C_prod, SPCircuit.polynomial_prodOn, hC_irr_poly, ← hg_eq]
  · refine SPCircuit.productDepth_add_le _ _ fun idx => ?_
    fin_cases idx; dsimp only [Matrix.cons_val_zero]
    exact (SPCircuit.productDepth_prodOn_le (Δ := C_in.productDepth + 7)
      fun j _ => hC_irr_pdepth j).trans (by omega)
  · refine SPCircuit.depth_add_le (D := C_in.depth + 41) _ _ fun idx => ?_
    fin_cases idx; dsimp only [Matrix.cons_val_zero]
    exact SPCircuit.depth_prodOn_le (D := C_in.depth + 40) fun j _ => hC_irr_depth j
  · rw [factorClosureCircuitCost]
    have hk_d : k_irr ≤ d := hk_le.trans hg_deg
    generalize hR_def : d + n + 5 = R at hC_irr_ws ⊢
    have hR1 : 1 ≤ R := by omega
    have htail_R : k_irr + 2 * n + 3 ≤ 2 * R := by omega
    have hd2_R : d + 2 ≤ R := by omega
    clear hR_def
    have hW1 : 1 ≤ SPCircuit.wireSize C_in := SPCircuit.wireSize_pos C_in
    have h1 := SPCircuit.wireSize_add_le ![c_g] ![C_prod]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at h1
    change SPCircuit.wireSize C_out ≤ _ at h1
    have h2 := SPCircuit.wireSize_prodOn_le univ C_irr
    have hsum : ∑ j ∈ (univ : Finset (Fin k_irr)), SPCircuit.wireSize (C_irr j) ≤
        d * (R ^ 82 * SPCircuit.wireSize C_in) := by
      calc _ ≤ ∑ _j ∈ (univ : Finset (Fin k_irr)), (R ^ 82 * SPCircuit.wireSize C_in) :=
            sum_le_sum fun j _ => hC_irr_ws j
        _ = k_irr * (R ^ 82 * SPCircuit.wireSize C_in) := by
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ d * (R ^ 82 * SPCircuit.wireSize C_in) := Nat.mul_le_mul_right _ hk_d
    rw [card_univ, Fintype.card_fin] at h2
    have htail : k_irr + 2 * n + 3 ≤ 2 * R ^ 82 * SPCircuit.wireSize C_in :=
      (htail_R.trans (Nat.mul_le_mul_left 2
        (by simpa using Nat.pow_le_pow_right hR1 (by omega : 1 ≤ 82)))).trans
          (Nat.le_mul_of_pos_right _ hW1)
    have hd2 : (d + 2) * R ^ 82 ≤ R ^ 84 :=
      ((Nat.mul_le_mul_right _ hd2_R).trans_eq (by rw [← pow_succ'])).trans
        (Nat.pow_le_pow_right hR1 (by omega))
    linarith [Nat.mul_le_mul_right (SPCircuit.wireSize C_in) hd2,
      show d * (R ^ 82 * SPCircuit.wireSize C_in) + 2 * R ^ 82 * SPCircuit.wireSize C_in =
        (d + 2) * R ^ 82 * SPCircuit.wireSize C_in by ring]

/-- **Binary arithmetic `Formula` closure under multivariate factorization** in zero or large
characteristic (`CharZeroOrGt F ((d + 2) ^ 5)`). -/
theorem exists_arithFormula_of_dvd {F : Type*} [Field F] {n d : ℕ}
    (hchar : CharZeroOrGt F ((d + 2) ^ 5))
    {f g : MvPolynomial (Fin n) F} (hf0 : f ≠ 0) (hd : f.totalDegree ≤ d) (hdvd : g ∣ f)
    (F_in : Formula (arithSignature F) n) (hF_in : Formula.arithPoly F_in = f) :
    ∃ F_out : Formula (arithSignature F) n,
      Formula.arithPoly F_out = g ∧
      F_out.nodeCount ≤ 5 * factorClosureFormulaCost d * F_in.nodeCount := by
  obtain ⟨F_sp, hpoly, -, hnc⟩ := exists_spFormula_of_dvd hchar hf0 hd hdvd
    (arithFormulaToSPFormula F_in)
    ((polynomial_arithFormulaToSPFormula F_in).trans hF_in)
  refine ⟨spFormulaToArithFormula F_sp,
    (arithPoly_spFormulaToArithFormula F_sp).trans hpoly, ?_⟩
  rw [nodeCount_arithFormulaToSPFormula] at hnc
  exact (nodeCount_spFormulaToArithFormula_le F_sp).trans
    ((Nat.mul_le_mul_left 5 hnc).trans_eq (by ring))

end LargeCharClosure


section SanityChecks

private example :
    let C_in : SPCircuit ℚ 2 :=
      SPCircuit.mul ![SPCircuit.add ![1, -1] ![SPCircuit.input 0, SPCircuit.input 1],
        SPCircuit.add ![1, 1] ![SPCircuit.input 0, SPCircuit.input 1]]
    ∃ C_out : SPCircuit ℚ 2,
      C_out.polynomial = MvPolynomial.X 0 - MvPolynomial.X 1 ∧
      C_out.productDepth ≤ C_in.productDepth + 9 ∧
      C_out.depth ≤ C_in.depth + 42 := by
  intro C_in
  have hpoly : C_in.polynomial =
      (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X 1) * (MvPolynomial.X 0 + MvPolynomial.X 1) := by
    simp [C_in, SPCircuit.polynomial_mul, SPCircuit.polynomial_add, SPCircuit.polynomial_input,
      Fin.prod_univ_two, Fin.sum_univ_two, sub_eq_add_neg]
  have hf0 : C_in.polynomial ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℚ)) h0
    rw [hpoly] at this
    norm_num at this
  have hdeg : C_in.polynomial.totalDegree ≤ 2 := by
    rw [hpoly]
    total_degree
  obtain ⟨C_out, hp, hpd, hdep, _⟩ := exists_spCircuit_of_dvd (CharZeroOrGt.of_charZero ℚ _) hf0
    hdeg (hpoly ▸ dvd_mul_right _ _) C_in rfl
  exact ⟨C_out, hp, hpd, hdep⟩

private example {F : Type*} [Field F] [CharP F 1031] {n : ℕ} {f g : MvPolynomial (Fin n) F}
    (hf0 : f ≠ 0) (hd : f.totalDegree ≤ 2) (hdvd : g ∣ f)
    (F_in : SPFormula F n) (hF_in : F_in.polynomial = f) :
    ∃ F_out : SPFormula F n,
      F_out.polynomial = g ∧
      F_out.productDepth ≤ F_in.productDepth + 9 ∧
      F_out.nodeCount ≤ factorClosureFormulaCost 2 * F_in.nodeCount :=
  exists_spFormula_of_dvd (Or.inr (by rw [ringChar.eq F 1031]; omega)) hf0 hd hdvd F_in hF_in

end SanityChecks

end Cslib.Circuits.Arithmetic
