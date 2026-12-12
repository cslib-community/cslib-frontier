/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Formula
public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit
public import CslibFrontier.Foundations.Algebra.LargeChar
import CslibFrontier.Computability.Circuit.Arithmetic.Factorization.ParameterizedRootPoly
import CslibFrontier.Computability.Circuit.Arithmetic.FormulaInterpolation
import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuitOps
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Rat.Init -- shake: keep
import Mathlib.FieldTheory.Finite.Basic -- shake: keep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime -- shake: keep
import Mathlib.Tactic.Ring

/-!
# Constant-Depth and Formula Closure Under Polynomial Factorization

This module provides an original self-contained formalization of constant-depth and formula closure
under multivariate polynomial factorization in zero or large characteristic
(`CharZeroOrGt F ((d + 2) ^ 5)`) inside `namespace Cslib.Circuits.Arithmetic`, tracking `#14351`
and inspired by [AndrewsWigderson2024], [ChouKumarSolomon2019], and [Furstenberg1967]. Internal
theorem and page locators were not verified against the primary texts, the explicit polynomial
size-blowup bounds (`factorClosureFormulaCost`, `factorClosureCircuitCost`) and characteristic
threshold `(d + 2) ^ 5` are unoptimized original bounds, and positive-characteristic constant-depth
factorization closure remains open on `#14351`.

Combining valid affine preprocessing, Hasse multiplicity reduction, parameterized implicit
power-series root truncation (`paramRootPoly`), and the Andrews--Wigderson rational symmetric
gadget shows that unbounded-fan-in formulas (`SPFormula`), unbounded-fan-in circuits (`SPCircuit`),
and binary-gate arithmetic formulas (`Formula (arithSignature F)`) are closed under arbitrary
multivariate factors over the base field `F` itself with constant additive depth overhead and
polynomial size blowup.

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

/-! #### Arithmetic and power-domination helpers -/

private structure Pow5Bounds (d : ℕ) : Prop where
  le_d : d ≤ (d + 2) ^ 5
  le_preproc : 4 * d ^ 2 + 2 * d + 3 ≤ (d + 2) ^ 5
  le_Rw : 2 * d ^ 2 + 3 * d ≤ (d + 2) ^ 5
  le_Dz : (2 * d + 1) * d + 1 ≤ (d + 2) ^ 5
  le_d2 : d ^ 2 ≤ (d + 2) ^ 5
  le_aw : ∀ m ≤ d, max (m ^ 2) (m ^ 2 * ((2 * d + 1) * d + 1) + m) ≤ (d + 2) ^ 5

private theorem pow5Bounds (d : ℕ) : Pow5Bounds d := by
  have hexp : (d + 2) ^ 5 =
      d ^ 5 + 10 * d ^ 4 + 40 * d ^ 3 + 80 * d ^ 2 + 80 * d + 32 := by ring
  have h2d : (2 * d + 1) * d + 1 = 2 * d ^ 2 + d + 1 := by ring
  have h5 := Nat.zero_le (d ^ 5)
  have h4 := Nat.zero_le (d ^ 4)
  have h3 := Nat.zero_le (d ^ 3)
  have h2 := Nat.zero_le (d ^ 2)
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, fun m hm => ?_⟩
  have h1 : m ^ 2 * ((2 * d + 1) * d + 1) ≤ d ^ 2 * ((2 * d + 1) * d + 1) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm 2)
  have hrhs : d ^ 2 * ((2 * d + 1) * d + 1) + d = 2 * d ^ 4 + d ^ 3 + d ^ 2 + d := by ring
  exact max_le (by linarith [Nat.pow_le_pow_left hm 2]) (by linarith)

private theorem lift_pow_mul {a c c' R p q w : ℕ} (hR : 1 ≤ R) (hw : 1 ≤ w)
    (ha : a ≤ c * R ^ p) (hc : c ≤ c') (hpq : p ≤ q) : a ≤ c' * R ^ q * w :=
  (ha.trans (Nat.mul_le_mul hc (Nat.pow_le_pow_right hR hpq))).trans (Nat.le_mul_of_pos_right _ hw)

private theorem one_le_pow_mul {R w : ℕ} (p : ℕ) (hR : 1 ≤ R) (hw : 1 ≤ w) : 1 ≤ R ^ p * w :=
  (Nat.one_le_pow p R hR).trans (Nat.le_mul_of_pos_right _ hw)

private theorem absorb_const_pow {c b R p k q : ℕ} (hb : b ≤ R) (hc : c ≤ b ^ k)
    (hpq : p + k ≤ q) (hR : 1 ≤ R) : c * R ^ p ≤ R ^ q :=
  calc c * R ^ p ≤ R ^ k * R ^ p := Nat.mul_le_mul_right _ (hc.trans (Nat.pow_le_pow_left hb k))
    _ = R ^ (k + p) := (pow_add R k p).symm
    _ ≤ R ^ q := Nat.pow_le_pow_right hR (by omega)

private theorem mul_pow_le {a b c₁ c₂ c R p q r w : ℕ}
    (ha : a ≤ c₁ * R ^ p) (hb : b ≤ c₂ * R ^ q * w)
    (hc : c₁ * c₂ ≤ c := by norm_num) (hpq : p + q = r := by rfl) :
    a * b ≤ c * R ^ r * w := by
  subst hpq
  calc a * b ≤ (c₁ * R ^ p) * (c₂ * R ^ q * w) := Nat.mul_le_mul ha hb
    _ = (c₁ * c₂) * R ^ (p + q) * w := by rw [pow_add]; ring
    _ ≤ c * R ^ (p + q) * w := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)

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
    by omega, by rw [hDz, hR3]; omega, by omega, by omega, by omega, by omega⟩

/-! #### Shared `SPFormula`/`SPCircuit` factorization pipeline -/

private structure FactorOps.{u, v} (F : Type u) [Field F] (Repr : ℕ → Type v) where
  poly : ∀ {n}, Repr n → MvPolynomial (Fin n) F
  pDepth : ∀ {n}, Repr n → ℕ
  const : ∀ {n}, F → Repr n
  input : ∀ {n}, Fin n → Repr n
  add : ∀ {n k}, (Fin k → F) → (Fin k → Repr n) → Repr n
  mul : ∀ {n k}, (Fin k → Repr n) → Repr n
  sumOn : ∀ {n} {ι : Type}, Finset ι → (ι → F) → (ι → Repr n) → Repr n
  prodOn : ∀ {n} {ι : Type}, Finset ι → (ι → Repr n) → Repr n
  subst : ∀ {m n}, (Fin m → Repr n) → Repr m → Repr n
  preprocIn : ∀ {n}, (Fin n → F) → (Fin n → F) → Fin n → Repr (n + 1)
  shiftLastIn : ∀ {n}, F → Fin (n + 1) → Repr (n + 1)
  negShiftIn : ∀ {n}, (Fin n → F) → Fin n → Repr n
  hasseDerivLast : ∀ {n d}, (Fin (d + 1) ↪ F) → ℕ → Repr (n + 1) → Repr (n + 1)
  coeffLast : ∀ {n D}, (Fin (D + 1) ↪ F) → ℕ → Repr (n + 1) → Repr n
  subsetLowPartNodes : ∀ {n D}, (Fin (D + 1) ↪ F) → Finset (Fin n) → ℕ → Repr n → Repr n
  interpScalar : ∀ {n D}, (Fin (D + 1) ↪ F) → ℕ → (Fin (D + 1) → Repr n) → Repr n
  awGeneral : ∀ {n} (m D : ℕ), CharZeroOrGt F (max (m ^ 2) (m ^ 2 * D + m)) →
    (Fin (m + 1) → Repr n) → (Fin (D + 1) → Repr n) → (Fin (D + 1) → Repr n) → ℕ → Repr n
  poly_const : ∀ {n} (c : F), poly (const (n := n) c) = MvPolynomial.C c
  pDepth_const : ∀ {n} (c : F), pDepth (const (n := n) c) = 0
  poly_input : ∀ {n} (i : Fin n), poly (input i) = MvPolynomial.X i
  pDepth_input : ∀ {n} (i : Fin n), pDepth (input i) = 0
  poly_add : ∀ {n k} (c : Fin k → F) (xs : Fin k → Repr n),
    poly (add c xs) = ∑ i, MvPolynomial.C (c i) * poly (xs i)
  pDepth_add_le : ∀ {n k Δ} (c : Fin k → F) (xs : Fin k → Repr n),
    (∀ i, pDepth (xs i) ≤ Δ) → pDepth (add c xs) ≤ Δ
  poly_mul : ∀ {n k} (xs : Fin k → Repr n), poly (mul xs) = ∏ i, poly (xs i)
  pDepth_mul_le : ∀ {n k Δ} (xs : Fin k → Repr n),
    (∀ i, pDepth (xs i) ≤ Δ) → pDepth (mul xs) ≤ Δ + 1
  poly_sumOn : ∀ {n} {ι : Type} (s : Finset ι) (c : ι → F) (xs : ι → Repr n),
    poly (sumOn s c xs) = ∑ i ∈ s, MvPolynomial.C (c i) * poly (xs i)
  pDepth_sumOn_le : ∀ {n} {ι : Type} {Δ} (s : Finset ι) (c : ι → F) (xs : ι → Repr n),
    (∀ i ∈ s, pDepth (xs i) ≤ Δ) → pDepth (sumOn s c xs) ≤ Δ
  poly_prodOn : ∀ {n} {ι : Type} (s : Finset ι) (xs : ι → Repr n),
    poly (prodOn s xs) = ∏ i ∈ s, poly (xs i)
  pDepth_prodOn_le : ∀ {n} {ι : Type} {Δ} (s : Finset ι) (xs : ι → Repr n),
    (∀ i ∈ s, pDepth (xs i) ≤ Δ) → pDepth (prodOn s xs) ≤ Δ + 1
  poly_subst : ∀ {m n} (gs : Fin m → Repr n) (f : Repr m),
    poly (subst gs f) = aeval (fun i => poly (gs i)) (poly f)
  pDepth_subst_le : ∀ {m n B} (gs : Fin m → Repr n) (f : Repr m),
    (∀ i, pDepth (gs i) ≤ B) → pDepth (subst gs f) ≤ pDepth f + B
  poly_preprocIn : ∀ {n} (a b : Fin n → F) (i : Fin n),
    poly (preprocIn a b i) = X i.castSucc + C (a i) * X (Fin.last n) + C (b i)
  pDepth_preprocIn : ∀ {n} (a b : Fin n → F) (i : Fin n), pDepth (preprocIn a b i) = 0
  poly_shiftLastIn : ∀ {n} (z₀ : F) (k : Fin (n + 1)),
    poly (shiftLastIn z₀ k) = X k + C (Fin.lastCases z₀ 0 k)
  pDepth_shiftLastIn : ∀ {n} (z₀ : F) (k : Fin (n + 1)), pDepth (shiftLastIn z₀ k) = 0
  poly_negShiftIn : ∀ {n} (b : Fin n → F) (i : Fin n), poly (negShiftIn b i) = X i + C (-b i)
  pDepth_negShiftIn : ∀ {n} (b : Fin n → F) (i : Fin n), pDepth (negShiftIn b i) = 0
  lastVariableEquiv_hasseDerivLast : ∀ {n d} (nodes : Fin (d + 1) ↪ F) (k : ℕ) {f : Repr (n + 1)},
    (poly f).degreeOf (Fin.last n) ≤ d →
    lastVariableEquiv F n (poly (hasseDerivLast nodes k f)) =
      Polynomial.hasseDeriv k (lastVariableEquiv F n (poly f))
  pDepth_hasseDerivLast_le : ∀ {n d} (nodes : Fin (d + 1) ↪ F) (k : ℕ) (f : Repr (n + 1)),
    pDepth (hasseDerivLast nodes k f) ≤ pDepth f
  poly_coeffLast : ∀ {n D} (nodes : Fin (D + 1) ↪ F) (k : ℕ) {f : Repr (n + 1)},
    (poly f).degreeOf (Fin.last n) ≤ D →
    poly (coeffLast nodes k f) = (lastVariableEquiv F n (poly f)).coeff k
  pDepth_coeffLast_le : ∀ {n D} (nodes : Fin (D + 1) ↪ F) (k : ℕ) (f : Repr (n + 1)),
    pDepth (coeffLast nodes k f) ≤ pDepth f
  poly_subsetLowPartNodes : ∀ {n D} (nodes : Fin (D + 1) ↪ F) (S : Finset (Fin n)) {f : Repr n},
    (∀ s ∈ (poly f).support, subsetDegree S s ≤ D) → ∀ r,
    poly (subsetLowPartNodes nodes S r f) = subsetLowPart S r (poly f)
  pDepth_subsetLowPartNodes_le : ∀ {n D} (nodes : Fin (D + 1) ↪ F) (S : Finset (Fin n)) (r : ℕ)
    (f : Repr n), pDepth (subsetLowPartNodes nodes S r f) ≤ pDepth f
  poly_interpScalar : ∀ {n D} (nodes : Fin (D + 1) ↪ F) (s : ℕ) {fs : Fin (D + 1) → Repr n}
    {P : Polynomial (MvPolynomial (Fin n) F)}, P.natDegree ≤ D →
    (∀ j, poly (fs j) = P.eval (MvPolynomial.C (nodes j))) →
    poly (interpScalar nodes s fs) = P.coeff s
  pDepth_interpScalar_le : ∀ {n D Δ} (nodes : Fin (D + 1) ↪ F) (s : ℕ) {fs : Fin (D + 1) → Repr n},
    (∀ j, pDepth (fs j) ≤ Δ) → pDepth (interpScalar nodes s fs) ≤ Δ
  poly_awGeneral : ∀ {n} (m D : ℕ) (hchar : CharZeroOrGt F (max (m ^ 2) (m ^ 2 * D + m)))
    (a : Fin (m + 1) → Repr n) (g h : Fin (D + 1) → Repr n) (r : ℕ),
    poly (awGeneral m D hchar a g h r) = (awPhiPoly F m D
      (fun j => if hj : j < m + 1 then poly (a ⟨j, hj⟩) else 0)
      (fun s => if hs : s < D + 1 then poly (g ⟨s, hs⟩) else 0)
      (fun s => if hs : s < D + 1 then poly (h ⟨s, hs⟩) else 0)).coeff r
  pDepth_awGeneral_le : ∀ {n} (m D : ℕ) (hchar : CharZeroOrGt F (max (m ^ 2) (m ^ 2 * D + m)))
    {Δ : ℕ} {a : Fin (m + 1) → Repr n} {g h : Fin (D + 1) → Repr n},
    (∀ j, pDepth (a j) ≤ Δ) → (∀ s, pDepth (g s) ≤ Δ) → (∀ s, pDepth (h s) ≤ Δ) →
    ∀ r, pDepth (awGeneral m D hchar a g h r) ≤ Δ + 5

private noncomputable def spFormulaOps.{u} (F : Type u) [Field F] :
    FactorOps F (SPFormula F) where
  poly := SPFormula.polynomial
  pDepth := SPFormula.productDepth
  const := SPFormula.const
  input := .input
  add := SPFormula.add
  mul := SPFormula.mul
  sumOn := SPFormula.sumOn
  prodOn := SPFormula.prodOn
  subst := SPFormula.substFormula
  preprocIn := preprocInputFormula
  shiftLastIn := shiftLastInputFormula
  negShiftIn b := SPFormula.affineInput id (fun _ => 1) (-b)
  hasseDerivLast := SPFormula.hasseDerivLastNodes
  coeffLast := SPFormula.coeffLastNodes
  subsetLowPartNodes := SPFormula.subsetLowPartNodes
  interpScalar := SPFormula.interpScalar
  awGeneral := awGeneralFormula
  poly_const _ := by simp
  pDepth_const _ := by simp
  poly_input _ := by simp
  pDepth_input _ := by simp
  poly_add := SPFormula.polynomial_add
  pDepth_add_le c xs h := by rw [SPFormula.productDepth_add]; exact Finset.sup_le fun i _ => h i
  poly_mul := SPFormula.polynomial_mul
  pDepth_mul_le xs h := by
    rw [SPFormula.productDepth_mul]; exact Nat.add_le_add_right (Finset.sup_le fun i _ => h i) 1
  poly_sumOn s c xs := SPFormula.polynomial_sumOn s c xs
  pDepth_sumOn_le _ _ _ h := SPFormula.productDepth_sumOn_le _ h
  poly_prodOn s xs := SPFormula.polynomial_prodOn s xs
  pDepth_prodOn_le _ _ h := SPFormula.productDepth_prodOn_le h
  poly_subst := SPFormula.polynomial_substFormula
  pDepth_subst_le gs f h := SPFormula.productDepth_substFormula_le h f
  poly_preprocIn := polynomial_preprocInputFormula
  pDepth_preprocIn := productDepth_preprocInputFormula
  poly_shiftLastIn z₀ k := (polynomial_shiftLastInputFormula z₀ k).trans
    (Fin.lastCases (by simp) (fun i => by simp) k)
  pDepth_shiftLastIn := productDepth_shiftLastInputFormula
  poly_negShiftIn b i := by simp [SPFormula.polynomial_affineInput]
  pDepth_negShiftIn b i := SPFormula.productDepth_affineInput _ _ _ i
  lastVariableEquiv_hasseDerivLast := SPFormula.lastVariableEquiv_hasseDerivLastNodes
  pDepth_hasseDerivLast_le := SPFormula.productDepth_hasseDerivLastNodes_le
  poly_coeffLast nodes k _ hdeg := SPFormula.polynomial_coeffLastNodes nodes hdeg k
  pDepth_coeffLast_le := SPFormula.productDepth_coeffLastNodes_le
  poly_subsetLowPartNodes nodes S _ hdeg r := SPFormula.polynomial_subsetLowPartNodes nodes S hdeg r
  pDepth_subsetLowPartNodes_le := SPFormula.productDepth_subsetLowPartNodes_le
  poly_interpScalar nodes s _ _ hP hfs := SPFormula.polynomial_interpScalar nodes s hP hfs
  pDepth_interpScalar_le nodes s _ h := SPFormula.productDepth_interpScalar_le nodes s h
  poly_awGeneral := polynomial_awGeneralFormula
  pDepth_awGeneral_le m D hchar _ _ _ _ ha hg hh r :=
    productDepth_awGeneralFormula_le m D hchar ha hg hh r

private noncomputable def spCircuitOps.{u} (F : Type u) [Field F] :
    FactorOps F (SPCircuit F) where
  poly := SPCircuit.polynomial
  pDepth := SPCircuit.productDepth
  const := SPCircuit.const
  input := SPCircuit.input
  add := SPCircuit.add
  mul := SPCircuit.mul
  sumOn := SPCircuit.sumOn
  prodOn := SPCircuit.prodOn
  subst := SPCircuit.substCircuit
  preprocIn := preprocInputCircuit
  shiftLastIn := shiftLastInputCircuit
  negShiftIn b := SPCircuit.affineInput id (fun _ => 1) (-b)
  hasseDerivLast := SPCircuit.hasseDerivLastNodes
  coeffLast := SPCircuit.coeffLastNodes
  subsetLowPartNodes := SPCircuit.subsetLowPartNodes
  interpScalar := SPCircuit.interpScalar
  awGeneral := awGeneralCircuit
  poly_const := SPCircuit.polynomial_const
  pDepth_const := SPCircuit.productDepth_const
  poly_input := SPCircuit.polynomial_input
  pDepth_input := SPCircuit.productDepth_input
  poly_add := SPCircuit.polynomial_add
  pDepth_add_le := SPCircuit.productDepth_add_le
  poly_mul := SPCircuit.polynomial_mul
  pDepth_mul_le := SPCircuit.productDepth_mul_le
  poly_sumOn := SPCircuit.polynomial_sumOn
  pDepth_sumOn_le _ _ _ h := SPCircuit.productDepth_sumOn_le _ h
  poly_prodOn := SPCircuit.polynomial_prodOn
  pDepth_prodOn_le _ _ h := SPCircuit.productDepth_prodOn_le h
  poly_subst := SPCircuit.polynomial_substCircuit
  pDepth_subst_le gs f h := SPCircuit.productDepth_substCircuit_le h f
  poly_preprocIn := polynomial_preprocInputCircuit
  pDepth_preprocIn := productDepth_preprocInputCircuit
  poly_shiftLastIn z₀ k := (polynomial_shiftLastInputCircuit z₀ k).trans
    (Fin.lastCases (by simp) (fun i => by simp) k)
  pDepth_shiftLastIn := productDepth_shiftLastInputCircuit
  poly_negShiftIn b i := by simp [SPCircuit.polynomial_affineInput]
  pDepth_negShiftIn b i := SPCircuit.productDepth_affineInput _ _ _ i
  lastVariableEquiv_hasseDerivLast := SPCircuit.lastVariableEquiv_hasseDerivLastNodes
  pDepth_hasseDerivLast_le := SPCircuit.productDepth_hasseDerivLastNodes_le
  poly_coeffLast nodes k _ hdeg := SPCircuit.polynomial_coeffLastNodes nodes hdeg k
  pDepth_coeffLast_le := SPCircuit.productDepth_coeffLastNodes_le
  poly_subsetLowPartNodes nodes S _ hdeg r := SPCircuit.polynomial_subsetLowPartNodes nodes S hdeg r
  pDepth_subsetLowPartNodes_le := SPCircuit.productDepth_subsetLowPartNodes_le
  poly_interpScalar nodes s _ _ hP hfs := SPCircuit.polynomial_interpScalar nodes s hP hfs
  pDepth_interpScalar_le nodes s _ h := SPCircuit.productDepth_interpScalar_le nodes s h
  poly_awGeneral := polynomial_awGeneralCircuit
  pDepth_awGeneral_le m D hchar _ _ _ _ ha hg hh r :=
    productDepth_awGeneralCircuit_le m D hchar ha hg hh r

private noncomputable def evalGAt {F : Type*} [Field F] {Repr : ℕ → Type*} (ops : FactorOps F Repr)
    {n : ℕ} (d : ℕ) (nodes_d : Fin (d + 1) ↪ F) (nodes_Rw : Fin (2 * d ^ 2 + 3 * d + 1) ↪ F)
    (h₁ : Polynomial F) (R_H : Repr (n + 1)) (z₀ : F) : Repr n :=
  let R_Hz₀ := ops.subst (ops.shiftLastIn z₀) R_H
  let R_dHz₀ := ops.hasseDerivLast nodes_d 1 R_Hz₀
  let R_rem := ops.add ![h₁.eval z₀, -1] ![ops.input (Fin.last n), R_Hz₀]
  let R_msum := ops.sumOn (Icc 1 (2 * d)) (fun m' => h₁.eval z₀ ^ (2 * d - m')) fun m' =>
    ops.coeffLast nodes_Rw (m' - 1)
      (ops.mul ![R_dHz₀, ops.prodOn (range m') fun _ => R_rem])
  ops.add ![1, h₁.eval z₀ ^ (2 * d + 1) * z₀]
    ![ops.subsetLowPartNodes nodes_Rw univ d R_msum, ops.const 1]

private theorem poly_evalGAt {F : Type*} [Field F] {Repr : ℕ → Type*} (ops : FactorOps F Repr)
    {n d : ℕ} (nodes_d : Fin (d + 1) ↪ F) (nodes_Rw : Fin (2 * d ^ 2 + 3 * d + 1) ↪ F)
    {H : MvPolynomial (Fin (n + 1)) F} (hH_deg : H.totalDegree ≤ d)
    {R_H : Repr (n + 1)} (hR_H : ops.poly R_H = H) (z₀ : F) :
    ops.poly (evalGAt ops d nodes_d nodes_Rw (specZeroPoly H).derivative R_H z₀) =
      (paramRootPoly d H).eval (MvPolynomial.C z₀) := by
  set h₁ := (specZeroPoly H).derivative
  obtain ⟨hHz₀_deg, hmul_deg_all, halg_eq⟩ := evalGAt_algebraic_spec hH_deg z₀
  rw [← halg_eq]
  set H_z₀ := MvPolynomial.shift (Fin.lastCases z₀ 0) H
  dsimp only [evalGAt]
  set R_Hz₀ := ops.subst (ops.shiftLastIn z₀) R_H
  set R_dHz₀ := ops.hasseDerivLast nodes_d 1 R_Hz₀
  set R_rem := ops.add ![h₁.eval z₀, -1] ![ops.input (Fin.last n), R_Hz₀]
  set R_msum := ops.sumOn (Icc 1 (2 * d)) (fun m' => h₁.eval z₀ ^ (2 * d - m')) fun m' =>
    ops.coeffLast nodes_Rw (m' - 1)
      (ops.mul ![R_dHz₀, ops.prodOn (range m') fun _ => R_rem])
  have hHz₀_poly : ops.poly R_Hz₀ = H_z₀ := by
    rw [ops.poly_subst, hR_H,
      show H_z₀ = aeval (fun k => X k + C (Fin.lastCases z₀ 0 k)) H from rfl]
    exact congrArg (fun g => aeval g H) (funext fun k => ops.poly_shiftLastIn z₀ k)
  have hdHz₀_poly : ops.poly R_dHz₀ = MvPolynomial.pderiv (Fin.last n) H_z₀ := by
    rw [← polyHasseDerivLast_one]
    apply (lastVariableEquiv F n).injective
    rw [ops.lastVariableEquiv_hasseDerivLast nodes_d 1
        (hHz₀_poly ▸ (degreeOf_le_totalDegree _ _).trans hHz₀_deg),
      hHz₀_poly, lastVariableEquiv_polyHasseDerivLast]
  have hmsum_poly : ops.poly R_msum = ∑ m' ∈ Icc 1 (2 * d),
      MvPolynomial.C (h₁.eval z₀ ^ (2 * d - m')) *
        (lastVariableEquiv F n (MvPolynomial.pderiv (Fin.last n) H_z₀ *
          (MvPolynomial.C (h₁.eval z₀) * MvPolynomial.X (Fin.last n) - H_z₀) ^ m')).coeff
            (m' - 1) := by
    rw [ops.poly_sumOn]
    refine sum_congr rfl fun m' hm' => congrArg _ ?_
    have hmul_p : ops.poly (ops.mul ![R_dHz₀, ops.prodOn (range m') fun _ => R_rem]) =
        MvPolynomial.pderiv (Fin.last n) H_z₀ *
          (MvPolynomial.C (h₁.eval z₀) * MvPolynomial.X (Fin.last n) - H_z₀) ^ m' := by
      simp [R_rem, ops.poly_mul, ops.poly_prodOn, ops.poly_add, ops.poly_input,
        Fin.prod_univ_two, Fin.sum_univ_two, hdHz₀_poly, hHz₀_poly, sub_eq_add_neg]
    rw [ops.poly_coeffLast nodes_Rw (m' - 1) (hmul_p ▸ (degreeOf_le_totalDegree _ _).trans
      (hmul_deg_all m' hm')), hmul_p]
  have hmsum_deg : ∀ s ∈ (ops.poly R_msum).support, subsetDegree univ s ≤ 2 * d ^ 2 + 3 * d := by
    intro s hs
    rw [subsetDegree_univ]
    refine (le_totalDegree hs).trans (hmsum_poly ▸ totalDegree_finsetSum_le fun m' hm' => ?_)
    have hdeg_c := (totalDegree_coeff_lastVariableEquiv_le _ (m' - 1)).trans (hmul_deg_all m' hm')
    total_degree
  rw [ops.poly_add, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [ops.poly_subsetLowPartNodes nodes_Rw univ hmsum_deg d, subsetLowPart_univ,
    ops.poly_const, map_one, one_mul, mul_one, hmsum_poly, add_comm]

private theorem pDepth_evalGAt_le {F : Type*} [Field F] {Repr : ℕ → Type*} (ops : FactorOps F Repr)
    {n d : ℕ} (nodes_d : Fin (d + 1) ↪ F) (nodes_Rw : Fin (2 * d ^ 2 + 3 * d + 1) ↪ F)
    (h₁ : Polynomial F) (R_H : Repr (n + 1)) (z₀ : F) :
    ops.pDepth (evalGAt ops d nodes_d nodes_Rw h₁ R_H z₀) ≤ ops.pDepth R_H + 2 := by
  dsimp only [evalGAt]
  have hHz₀ : ops.pDepth (ops.subst (ops.shiftLastIn z₀) R_H) ≤ ops.pDepth R_H :=
    (ops.pDepth_subst_le (B := 0) _ _ fun k => (ops.pDepth_shiftLastIn z₀ k).le).trans (by omega)
  refine ops.pDepth_add_le _ _ (Fin.forall_fin_two.mpr ⟨?_, by simp [ops.pDepth_const]⟩)
  refine (ops.pDepth_subsetLowPartNodes_le _ _ _ _).trans <| ops.pDepth_sumOn_le _ _ _ fun m' _ =>
    (ops.pDepth_coeffLast_le _ _ _).trans <|
      ops.pDepth_mul_le _ (Fin.forall_fin_two.mpr
        ⟨(ops.pDepth_hasseDerivLast_le _ _ _).trans (hHz₀.trans (by omega)),
         ops.pDepth_prodOn_le (Δ := ops.pDepth R_H) _ _ fun _ _ =>
           ops.pDepth_add_le _ _ (Fin.forall_fin_two.mpr
             ⟨by simp [ops.pDepth_input], hHz₀⟩)⟩)

private noncomputable def irredFactor {F : Type*} [Field F] {Repr : ℕ → Type*}
    (ops : FactorOps F Repr) {n d m : ℕ}
    (hmd : m ≤ d) (hchar : CharZeroOrGt F ((d + 2) ^ 5))
    (e : ℕ) (a b : Fin n → F) (c_m c_den : F)
    (h₀ h₁ : Polynomial F) (R_in : Repr n) : Repr n :=
  let hb := pow5Bounds d
  let D_z := (2 * d + 1) * d + 1
  let D_den := h₁ ^ (2 * d + 1)
  let nodes_d := hchar.natNodes (r := d) hb.le_d
  let nodes_Rw := hchar.natNodes (r := 2 * d ^ 2 + 3 * d) hb.le_Rw
  let nodes_Dz := hchar.natNodes (r := D_z) hb.le_Dz
  let nodes_d2 := hchar.natNodes (r := d ^ 2) hb.le_d2
  let R_H := ops.hasseDerivLast nodes_d (e - 1) (ops.subst (ops.preprocIn a b) R_in)
  let gR : Fin (D_z + 1) → Repr n := fun s =>
    ops.interpScalar nodes_Dz s.val fun j =>
      evalGAt ops d nodes_d nodes_Rw h₁ R_H (nodes_Dz j)
  let R_aw := ops.awGeneral m D_z (hchar.mono (hb.le_aw m hmd))
    (fun r => ops.const (h₀.coeff r.val)) gR (fun s => ops.const (D_den.coeff s.val)) m
  ops.subst (ops.negShiftIn b)
    (ops.add ![(-1 : F) ^ m * c_m * c_den⁻¹] ![ops.subsetLowPartNodes nodes_d2 univ d R_aw])

private theorem poly_irredFactor {F : Type*} [Field F] {Repr : ℕ → Type*} (ops : FactorOps F Repr)
    {n d m : ℕ} (hmd : m ≤ d) (hchar : CharZeroOrGt F ((d + 2) ^ 5))
    (e : ℕ) (a b : Fin n → F) (c_m c_den : F) (R_in : Repr n)
    {h : MvPolynomial (Fin n) F}
    (hPf_deg : (preprocPoly a b (ops.poly R_in)).totalDegree ≤ d)
    (hH_deg : (polyHasseDerivLast (e - 1) (preprocPoly a b (ops.poly R_in))).totalDegree ≤ d)
    (hspec_deg : (specZeroPoly (C c_m⁻¹ * preprocPoly a b h)).natDegree = m)
    (hDden_deg : ((specZeroPoly (polyHasseDerivLast (e - 1)
      (preprocPoly a b (ops.poly R_in)))).derivative ^ (2 * d + 1)).natDegree ≤
      (2 * d + 1) * d + 1)
    (hPhim_deg : ((awPhiPoly F m ((2 * d + 1) * d + 1)
      (fun r => MvPolynomial.C ((specZeroPoly (C c_m⁻¹ * preprocPoly a b h)).coeff r))
      (fun s => (paramRootPoly d (polyHasseDerivLast (e - 1)
        (preprocPoly a b (ops.poly R_in)))).coeff s)
      (fun s => MvPolynomial.C (((specZeroPoly (polyHasseDerivLast (e - 1)
        (preprocPoly a b (ops.poly R_in)))).derivative ^ (2 * d + 1)).coeff s))).coeff
        m).totalDegree ≤ d ^ 2)
    (hrec_h : MvPolynomial.shift (-b)
      (MvPolynomial.C ((-1 : F) ^ m * c_m * c_den⁻¹) * truncateTotalDegree d
        ((awPhiPoly F m ((2 * d + 1) * d + 1)
          (fun r => MvPolynomial.C ((specZeroPoly (C c_m⁻¹ * preprocPoly a b h)).coeff r))
          (fun s => (paramRootPoly d (polyHasseDerivLast (e - 1)
            (preprocPoly a b (ops.poly R_in)))).coeff s)
          (fun s => MvPolynomial.C (((specZeroPoly (polyHasseDerivLast (e - 1)
            (preprocPoly a b (ops.poly R_in)))).derivative ^ (2 * d + 1)).coeff s))).coeff m)) =
      h) :
    ops.poly (irredFactor ops hmd hchar e a b c_m c_den
      (specZeroPoly (C c_m⁻¹ * preprocPoly a b h))
      (specZeroPoly (polyHasseDerivLast (e - 1) (preprocPoly a b (ops.poly R_in)))).derivative
      R_in) = h := by
  dsimp only [irredFactor]
  set P_f := preprocPoly a b (ops.poly R_in)
  set H := polyHasseDerivLast (e - 1) P_f
  set h₀ := specZeroPoly (C c_m⁻¹ * preprocPoly a b h)
  set h₁ := (specZeroPoly H).derivative
  let D_z := (2 * d + 1) * d + 1
  let D_den := h₁ ^ (2 * d + 1)
  set R_H := ops.hasseDerivLast (hchar.natNodes (r := d) (pow5Bounds d).le_d)
    (e - 1) (ops.subst (ops.preprocIn a b) R_in)
  let gR : Fin (D_z + 1) → Repr n := fun s =>
    ops.interpScalar (hchar.natNodes (r := D_z) (pow5Bounds d).le_Dz) s.val fun j =>
      evalGAt ops d (hchar.natNodes (r := d) (pow5Bounds d).le_d)
        (hchar.natNodes (r := 2 * d ^ 2 + 3 * d) (pow5Bounds d).le_Rw) h₁ R_H
        (hchar.natNodes (r := D_z) (pow5Bounds d).le_Dz j)
  set R_aw := ops.awGeneral m D_z (hchar.mono ((pow5Bounds d).le_aw m hmd))
    (fun r => ops.const (h₀.coeff r.val)) gR (fun s => ops.const (D_den.coeff s.val)) m
  have hPf_poly : ops.poly (ops.subst (ops.preprocIn a b) R_in) = P_f := by
    rw [ops.poly_subst]
    exact congrArg (fun g => aeval g (ops.poly R_in)) (funext fun i => ops.poly_preprocIn a b i)
  have hH_poly : ops.poly R_H = H := by
    apply (lastVariableEquiv F n).injective
    rw [ops.lastVariableEquiv_hasseDerivLast _ (e - 1)
        (hPf_poly ▸ (degreeOf_le_totalDegree _ _).trans hPf_deg),
      hPf_poly, lastVariableEquiv_polyHasseDerivLast]
  have hconst_eq {k : ℕ} (p : Polynomial F) (hp : p.natDegree ≤ k) :
      (fun i => if hi : i < k + 1 then ops.poly (ops.const (n := n) (p.coeff i)) else 0) =
        fun i => MvPolynomial.C (p.coeff i) := by
    funext i; split_ifs with hi
    · exact ops.poly_const _
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt (Nat.le_of_not_lt hi)), map_zero]
  have hg_eq : (fun s => if hs : s < D_z + 1 then ops.poly (gR ⟨s, hs⟩) else 0) =
      fun s => (paramRootPoly d H).coeff s := by
    obtain ⟨hG_deg, _⟩ := natDegree_paramRootPoly_le hH_deg
    funext s; split_ifs with hs
    · exact ops.poly_interpScalar _ s hG_deg fun j => poly_evalGAt ops _ _ hH_deg hH_poly _
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (hG_deg.trans_lt (Nat.le_of_not_lt hs))).symm
  have haw_poly : ops.poly R_aw =
      (awPhiPoly F m D_z (fun r => MvPolynomial.C (h₀.coeff r))
        (fun s => (paramRootPoly d H).coeff s)
        (fun s => MvPolynomial.C (D_den.coeff s))).coeff m := by
    rw [ops.poly_awGeneral, hconst_eq h₀ hspec_deg.le, hg_eq, hconst_eq D_den hDden_deg]
  have haw_deg : ∀ s ∈ (ops.poly R_aw).support, subsetDegree univ s ≤ d ^ 2 := fun s hs => by
    rw [subsetDegree_univ]; exact (le_totalDegree hs).trans (haw_poly.symm ▸ hPhim_deg)
  rw [ops.poly_subst, ops.poly_add, Fin.sum_univ_one]
  simp only [Matrix.cons_val_zero]
  rw [ops.poly_subsetLowPartNodes _ univ haw_deg d, subsetLowPart_univ, haw_poly, ← hrec_h,
    MvPolynomial.shift]
  exact congrArg (fun g => aeval g _) (funext fun i => ops.poly_negShiftIn b i)

private theorem pDepth_irredFactor_le {F : Type*} [Field F] {Repr : ℕ → Type*}
    (ops : FactorOps F Repr) {n d m : ℕ} (hmd : m ≤ d) (hchar : CharZeroOrGt F ((d + 2) ^ 5))
    (e : ℕ) (a b : Fin n → F) (c_m c_den : F) (h₀ h₁ : Polynomial F) (R_in : Repr n) :
    ops.pDepth (irredFactor ops hmd hchar e a b c_m c_den h₀ h₁ R_in) ≤ ops.pDepth R_in + 7 := by
  dsimp only [irredFactor]
  have hH : ops.pDepth (ops.hasseDerivLast (hchar.natNodes (r := d) (pow5Bounds d).le_d) (e - 1)
      (ops.subst (ops.preprocIn a b) R_in)) ≤ ops.pDepth R_in :=
    (ops.pDepth_hasseDerivLast_le _ _ _).trans <|
      (ops.pDepth_subst_le (B := 0) _ _ fun i => (ops.pDepth_preprocIn a b i).le).trans (by omega)
  refine (ops.pDepth_subst_le (B := 0) _ _ fun i => (ops.pDepth_negShiftIn b i).le).trans ?_
  rw [add_zero]
  refine ops.pDepth_add_le _ _ (Fin.forall_fin_one.mpr ?_)
  refine (ops.pDepth_subsetLowPartNodes_le _ _ _ _).trans ?_
  exact (ops.pDepth_awGeneral_le m _ _ (Δ := ops.pDepth R_in + 2)
    (fun _ => (ops.pDepth_const _).le.trans (Nat.zero_le _))
    (fun s => ops.pDepth_interpScalar_le _ s.val fun j =>
      (pDepth_evalGAt_le ops _ _ h₁ _ _).trans (by omega))
    (fun _ => (ops.pDepth_const _).le.trans (Nat.zero_le _)) m).trans (by omega)

/-! #### Formula size bounds and closure -/

private theorem nodeCount_evalGAt_le {F : Type*} [Field F] {n d : ℕ}
    (nodes_d : Fin (d + 1) ↪ F) (nodes_Rw : Fin (2 * d ^ 2 + 3 * d + 1) ↪ F)
    (h₁ : Polynomial F) {F_H : SPFormula F (n + 1)} {k : ℕ} (hk1 : 1 ≤ k)
    (hF_H_nc : F_H.nodeCount ≤ 13 * (d + 4) * k) (z₀ : F) :
    (evalGAt (spFormulaOps F) d nodes_d nodes_Rw h₁ F_H z₀).nodeCount ≤ (d + 4) ^ 14 * k := by
  have hRw_le : (2 * d ^ 2 + 3 * d) + 1 ≤ 2 * (d + 4) ^ 2 := by nlinarith
  generalize hM_def : d + 4 = M at hRw_le hF_H_nc ⊢
  have hM4 : 4 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hIcc_M : #(Icc 1 (2 * d)) ≤ 2 * M ^ 1 := by simp; omega
  dsimp only [evalGAt, spFormulaOps]
  set F_Hz₀ := SPFormula.substFormula (shiftLastInputFormula z₀) F_H
  set F_dHz₀ := SPFormula.hasseDerivLastNodes nodes_d 1 F_Hz₀
  set F_rem := SPFormula.add ![h₁.eval z₀, -1] ![.input (Fin.last n), F_Hz₀]
  have hHz₀_nc : F_Hz₀.nodeCount ≤ 39 * M ^ 1 * k := by
    have := SPFormula.nodeCount_substFormula_le (S := 3)
      (fun idx => nodeCount_shiftLastInputFormula_le z₀ idx) (by omega) F_H
    linarith [show (13 * M * k) * 3 = 39 * M ^ 1 * k by ring]
  have hdHz₀_nc : F_dHz₀.nodeCount ≤ 120 * M ^ 2 * k := by
    have h1 := SPFormula.nodeCount_hasseDerivLastNodes_le nodes_d 1 F_Hz₀
    have hmul := mul_pow_le (c := 117) (r := 2)
      (show 3 * (d + 1) ≤ 3 * M ^ 1 by simp; omega) hHz₀_nc
    linarith [one_le_pow_mul 2 hM1 hk1]
  have hrem_nc : F_rem.nodeCount ≤ 41 * M ^ 1 * k := by
    have h1 : F_rem.nodeCount = 1 + F_Hz₀.nodeCount + 1 := by
      simp [F_rem, SPFormula.add, Formula.nodeCount_gate, Fin.sum_univ_two]
    linarith [one_le_pow_mul 1 hM1 hk1]
  have hterm_nc : ∀ m' ∈ Icc 1 (2 * d),
      (SPFormula.coeffLastNodes nodes_Rw (m' - 1)
        (SPFormula.mul ![F_dHz₀, SPFormula.prodOn (range m') fun _ => F_rem])).nodeCount ≤
      450 * M ^ 4 * k := fun m' hm' => by
    refine (SPFormula.nodeCount_coeffLastNodes_le _ _ _).trans ?_
    have hmul_nc : (SPFormula.mul ![F_dHz₀,
        SPFormula.prodOn (range m') fun _ => F_rem]).nodeCount ≤ 204 * M ^ 2 * k := by
      rw [SPFormula.mul, Formula.nodeCount_gate, Fin.sum_univ_two]
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [SPFormula.nodeCount_prodOn, sum_const, card_range, smul_eq_mul]
      have hm_le := (mem_Icc.mp hm').2
      have hp := mul_pow_le (c := 82) (r := 2) (show m' ≤ 2 * M ^ 1 by simp; omega) hrem_nc
      linarith [one_le_pow_mul 2 hM1 hk1]
    have hmul_out := mul_pow_le (c := 408) (r := 4) hRw_le hmul_nc
    linarith [one_le_pow_mul 4 hM1 hk1]
  set F_msum := SPFormula.sumOn (Icc 1 (2 * d)) (fun m' => h₁.eval z₀ ^ (2 * d - m')) fun m' =>
    SPFormula.coeffLastNodes nodes_Rw (m' - 1)
      (SPFormula.mul ![F_dHz₀, SPFormula.prodOn (range m') fun _ => F_rem])
  have hmsum_nc : F_msum.nodeCount ≤ 901 * M ^ 5 * k := by
    rw [show F_msum = _ from rfl, SPFormula.nodeCount_sumOn]
    have hs := ((sum_le_sum hterm_nc).trans_eq (by rw [sum_const, smul_eq_mul])).trans
      (mul_pow_le (c := 900) (r := 5) hIcc_M (le_refl (450 * M ^ 4 * k)))
    linarith [one_le_pow_mul 5 hM1 hk1]
  rw [SPFormula.add, Formula.nodeCount_gate, Fin.sum_univ_two]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsub := (SPFormula.nodeCount_subsetLowPartNodes_le nodes_Rw univ d F_msum).trans
    (Nat.add_le_add_right
      (mul_pow_le (c := 5406) (r := 7)
        (show 3 * (2 * d ^ 2 + 3 * d + 1) ≤ 6 * M ^ 2 by omega) hmsum_nc) 1)
  have hconst1 : (SPFormula.const (n := n) (1 : F)).nodeCount = 1 := by
    simp [SPFormula.const, Formula.nodeCount_gate]
  have hM7_14 := Nat.mul_le_mul_right k
    (absorb_const_pow hM4 (by norm_num : 5409 ≤ 4 ^ 7) (by omega : 7 + 7 ≤ 14) hM1)
  linarith [one_le_pow_mul 7 hM1 hk1]

private theorem nodeCount_irredFactor_le {F : Type*} [Field F] {n d m : ℕ}
    (hmd : m ≤ d) (hchar : CharZeroOrGt F ((d + 2) ^ 5))
    (e : ℕ) (a b : Fin n → F) (c_m c_den : F) (h₀ h₁ : Polynomial F) (F_in : SPFormula F n) :
    (irredFactor (spFormulaOps F) hmd hchar e a b c_m c_den h₀ h₁ F_in).nodeCount ≤
      (d + 4) ^ 76 * F_in.nodeCount := by
  dsimp only [irredFactor]
  let D_z := (2 * d + 1) * d + 1
  set nodes_d := hchar.natNodes (r := d) (pow5Bounds d).le_d
  set nodes_Rw := hchar.natNodes (r := 2 * d ^ 2 + 3 * d) (pow5Bounds d).le_Rw
  set nodes_Dz := hchar.natNodes (r := D_z) (pow5Bounds d).le_Dz
  set nodes_d2 := hchar.natNodes (r := d ^ 2) (pow5Bounds d).le_d2
  set F_Pf := SPFormula.substFormula (preprocInputFormula a b) F_in
  set F_H := SPFormula.hasseDerivLastNodes nodes_d (e - 1) F_Pf
  let gF : Fin (D_z + 1) → SPFormula F n := fun s =>
    SPFormula.interpScalar nodes_Dz s.val fun j =>
      evalGAt (spFormulaOps F) d nodes_d nodes_Rw h₁ F_H (nodes_Dz j)
  set F_aw := awGeneralFormula m D_z (hchar.mono ((pow5Bounds d).le_aw m hmd))
    (fun r => SPFormula.const (h₀.coeff r.val)) gF
    (fun s => SPFormula.const ((h₁ ^ (2 * d + 1)).coeff s.val)) m
  set F_tr := SPFormula.subsetLowPartNodes nodes_d2 univ d F_aw
  set F_sc := SPFormula.add ![(-1 : F) ^ m * c_m * c_den⁻¹] ![F_tr]
  have hDz_M : D_z + 1 ≤ 2 * (d + 4) ^ 2 := by dsimp only [D_z]; nlinarith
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
    linarith [one_le_pow_mul (R := d + 4) 1 (by omega) hFin1,
      show (3 * (d + 4)) * (4 * F_in.nodeCount) = 12 * (d + 4) * F_in.nodeCount by ring]
  have hevalG_nc : ∀ z₀, (evalGAt (spFormulaOps F) d nodes_d nodes_Rw h₁ F_H z₀).nodeCount ≤
      (d + 4) ^ 14 * F_in.nodeCount := nodeCount_evalGAt_le nodes_d nodes_Rw h₁ hFin1 hF_H_nc
  generalize hM_def : d + 4 = M at hDz_M hbase hd2_M hevalG_nc ⊢
  have hM4 : 4 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hgF_nc (s : Fin (D_z + 1)) : (gF s).nodeCount ≤ M ^ 17 * F_in.nodeCount := by
    have h1 := SPFormula.nodeCount_interpScalar_le nodes_Dz s.val fun j => hevalG_nc (nodes_Dz j)
    have h3M := Nat.mul_le_mul_right F_in.nodeCount
      (absorb_const_pow hM4 (by omega : 3 ≤ 4 ^ 1) (by omega : 16 + 1 ≤ 17) hM1)
    linarith [one_le_pow_mul 16 hM1 hFin1,
      show (D_z + 1) * (M ^ 14 * F_in.nodeCount) ≤ 2 * M ^ 16 * F_in.nodeCount from
        (Nat.mul_le_mul_right _ hDz_M).trans_eq (by ring)]
  have haw_cost : awUniversalCost m D_z ≤ M ^ 55 :=
    (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hbase 18)).trans <|
      (Nat.mul_le_mul_right _ hM4).trans_eq (by rw [← pow_mul, ← pow_succ'])
  have hF_aw_nc : F_aw.nodeCount ≤ M ^ 72 * F_in.nodeCount :=
    (nodeCount_awGeneralFormula_le m D_z _
      (fun _ => by simpa [SPFormula.nodeCount_const] using one_le_pow_mul 17 hM1 hFin1) hgF_nc
      (fun _ => by simpa [SPFormula.nodeCount_const] using one_le_pow_mul 17 hM1 hFin1) m).trans <|
      (Nat.mul_le_mul_right _ haw_cost).trans_eq (by rw [← mul_assoc, ← pow_add])
  have hF_tr_nc : F_tr.nodeCount ≤ 4 * M ^ 74 * F_in.nodeCount := by
    have h1 := SPFormula.nodeCount_subsetLowPartNodes_le nodes_d2 univ d F_aw
    have hmul := mul_pow_le (c := 3) (r := 74) hd2_M
      (show F_aw.nodeCount ≤ 1 * M ^ 72 * F_in.nodeCount by simpa using hF_aw_nc)
    linarith [one_le_pow_mul 74 hM1 hFin1]
  have hF_sc_nc : F_sc.nodeCount ≤ 5 * M ^ 74 * F_in.nodeCount := by
    have h1 : F_sc.nodeCount = F_tr.nodeCount + 1 := by
      simp [F_sc, SPFormula.add, Formula.nodeCount_gate]
    linarith [one_le_pow_mul 74 hM1 hFin1]
  change (SPFormula.substFormula (SPFormula.affineInput id (fun _ => (1 : F)) (-b))
    F_sc).nodeCount ≤ _
  refine (SPFormula.nodeCount_substFormula_le (S := 3)
    (fun i => (SPFormula.nodeCount_affineInput _ _ _ i).le) (by omega) F_sc).trans ?_
  have h15 := Nat.mul_le_mul_right F_in.nodeCount
    (absorb_const_pow hM4 (by norm_num : 15 ≤ 4 ^ 2) (by omega : 74 + 2 ≤ 76) hM1)
  linarith [Nat.mul_le_mul_right 3 hF_sc_nc]

/-- **Constant-depth `SPFormula` closure under multivariate factorization** in zero or large
characteristic (`CharZeroOrGt F ((d + 2) ^ 5)`). -/
theorem exists_spFormula_of_dvd {F : Type*} [Field F] {n d : ℕ}
    (hchar : CharZeroOrGt F ((d + 2) ^ 5))
    (F_in : SPFormula F n) (hf0 : F_in.polynomial ≠ 0) (hd : F_in.polynomial.totalDegree ≤ d)
    {g : MvPolynomial (Fin n) F} (hdvd : g ∣ F_in.polynomial) :
    ∃ F_out : SPFormula F n,
      F_out.polynomial = g ∧
      F_out.productDepth ≤ F_in.productDepth + 8 ∧
      F_out.nodeCount ≤ factorClosureFormulaCost d * F_in.nodeCount := by
  classical
  have hg0 : g ≠ 0 := fun h0 => hf0 (zero_dvd_iff.mp (h0 ▸ hdvd))
  obtain ⟨c_g, k_irr, hs, _, hk_le, hg_eq, hhs⟩ := exists_prod_irreducible_of_ne_zero hg0
  have hg_deg : g.totalDegree ≤ d := by
    obtain ⟨u, hu⟩ := hdvd
    rw [hu, MvPolynomial.totalDegree_mul_of_isDomain hg0 (right_ne_zero_of_mul (hu ▸ hf0))] at hd
    omega
  have h_irred : ∀ j : Fin k_irr, ∃ F_j : SPFormula F n,
      F_j.polynomial = hs j ∧ F_j.productDepth ≤ F_in.productDepth + 7 ∧
      F_j.nodeCount ≤ (d + 4) ^ 76 * F_in.nodeCount := fun j => by
    obtain ⟨e, a, b, c_m, c_den, hmd, -, -, -, -, hPf_deg, hH_deg, hspec_deg, hDden_deg,
      hPhim_deg, hrec_h⟩ := exists_irreducible_preproc_data
      (hchar.mono (pow5Bounds d).le_preproc) hf0 hd (hhs j).1 ((hhs j).2.2.trans hdvd)
    exact ⟨irredFactor (spFormulaOps F) hmd hchar e a b c_m c_den _ _ F_in,
      poly_irredFactor (spFormulaOps F) hmd hchar e a b c_m c_den F_in
        hPf_deg hH_deg hspec_deg hDden_deg hPhim_deg hrec_h,
      pDepth_irredFactor_le (spFormulaOps F) hmd hchar e a b c_m c_den _ _ F_in,
      nodeCount_irredFactor_le hmd hchar e a b c_m c_den _ _ F_in⟩
  choose F_irr hF_irr_poly hF_irr_pd hF_irr_nc using h_irred
  let F_out : SPFormula F n := SPFormula.add ![c_g] ![SPFormula.prodOn univ F_irr]
  refine ⟨F_out, by simp [F_out, SPFormula.polynomial_prodOn, hF_irr_poly, ← hg_eq], ?_, ?_⟩
  · rw [show F_out = _ from rfl, SPFormula.productDepth_add]
    exact Finset.sup_le (Fin.forall_fin_one.mpr fun _ =>
      (SPFormula.productDepth_prodOn_le (p := F_in.productDepth + 7) fun j _ => hF_irr_pd j))
  · rw [factorClosureFormulaCost]
    have hk_d : k_irr ≤ d := hk_le.trans hg_deg
    have hFin1 : 1 ≤ F_in.nodeCount := Formula.nodeCount_pos F_in
    generalize hM_def : d + 4 = M at hF_irr_nc ⊢
    have hM1 : 1 ≤ M := by omega
    have hout_eq : F_out.nodeCount = (∑ j : Fin k_irr, (F_irr j).nodeCount) + 2 := by
      simp [F_out, SPFormula.add, SPFormula.nodeCount_prodOn, Formula.nodeCount_gate]
    have hsum : ∑ j : Fin k_irr, (F_irr j).nodeCount ≤ d * (M ^ 76 * F_in.nodeCount) :=
      ((sum_le_sum fun j _ => hF_irr_nc j).trans_eq
        (by rw [sum_const, card_fin, smul_eq_mul])).trans (Nat.mul_le_mul_right _ hk_d)
    have h2 : 2 ≤ M ^ 76 * F_in.nodeCount := by
      simpa using lift_pow_mul hM1 hFin1 (by simp; omega : 2 ≤ 1 * M ^ 1) le_rfl (by omega : 1 ≤ 76)
    have hd1 : (d + 1) * M ^ 76 ≤ M ^ 78 :=
      ((Nat.mul_le_mul_right _ (by omega : d + 1 ≤ M)).trans_eq (by rw [← pow_succ'])).trans
        (Nat.pow_le_pow_right hM1 (by omega))
    linarith [Nat.mul_le_mul_right F_in.nodeCount hd1]

/-! #### Circuit depth, wire-size bounds, and closure -/

private theorem depth_evalGAt_le {F : Type*} [Field F] {n d : ℕ}
    (nodes_d : Fin (d + 1) ↪ F) (nodes_Rw : Fin (2 * d ^ 2 + 3 * d + 1) ↪ F)
    (h₁ : Polynomial F) (C_H : SPCircuit F (n + 1)) (z₀ : F) :
    (evalGAt (spCircuitOps F) d nodes_d nodes_Rw h₁ C_H z₀).depth ≤ C_H.depth + 13 := by
  dsimp only [evalGAt, spCircuitOps]
  have hHz₀_d : (SPCircuit.substCircuit (shiftLastInputCircuit z₀) C_H).depth ≤ C_H.depth + 2 :=
    SPCircuit.depth_substCircuit_le (fun k => depth_shiftLastInputCircuit_le z₀ k) C_H
  have hdHz₀_d := (SPCircuit.depth_hasseDerivLastNodes_le nodes_d 1
    (SPCircuit.substCircuit (shiftLastInputCircuit z₀) C_H)).trans (by omega : _ ≤ C_H.depth + 5)
  have hrem_d : (SPCircuit.add ![h₁.eval z₀, -1]
      ![SPCircuit.input (Fin.last n),
        SPCircuit.substCircuit (shiftLastInputCircuit z₀) C_H]).depth ≤ C_H.depth + 3 :=
    SPCircuit.depth_add_le _ _ (Fin.forall_fin_two.mpr
      ⟨by simp [SPCircuit.depth_input], by simpa using hHz₀_d⟩)
  refine SPCircuit.depth_add_le (D := C_H.depth + 12) _ _
    (Fin.forall_fin_two.mpr ⟨?_, by simp [SPCircuit.depth_const]⟩)
  refine (SPCircuit.depth_subsetLowPartNodes_le _ _ _ _).trans <|
    (Nat.add_le_add_right (m := C_H.depth + 9) ?_ 3).trans (by omega)
  refine SPCircuit.depth_sumOn_le (D := C_H.depth + 8) _ fun m' _ =>
    (SPCircuit.depth_coeffLastNodes_le _ _ _).trans <|
      (Nat.add_le_add_right (m := C_H.depth + 6) ?_ 2).trans (by omega)
  exact SPCircuit.depth_mul_le (D := C_H.depth + 5) _ (Fin.forall_fin_two.mpr
    ⟨hdHz₀_d, (SPCircuit.depth_prodOn_le (D := C_H.depth + 3) fun _ _ => hrem_d).trans (by omega)⟩)

private theorem depth_irredFactor_le {F : Type*} [Field F] {n d m : ℕ}
    (hmd : m ≤ d) (hchar : CharZeroOrGt F ((d + 2) ^ 5))
    (e : ℕ) (a b : Fin n → F) (c_m c_den : F) (h₀ h₁ : Polynomial F) (C_in : SPCircuit F n) :
    (irredFactor (spCircuitOps F) hmd hchar e a b c_m c_den h₀ h₁ C_in).depth ≤
      C_in.depth + 40 := by
  dsimp only [irredFactor]
  set nodes_d := hchar.natNodes (r := d) (pow5Bounds d).le_d
  set nodes_Rw := hchar.natNodes (r := 2 * d ^ 2 + 3 * d) (pow5Bounds d).le_Rw
  set nodes_Dz := hchar.natNodes (r := (2 * d + 1) * d + 1) (pow5Bounds d).le_Dz
  set nodes_d2 := hchar.natNodes (r := d ^ 2) (pow5Bounds d).le_d2
  set C_Pf := SPCircuit.substCircuit (preprocInputCircuit a b) C_in
  set C_H := SPCircuit.hasseDerivLastNodes nodes_d (e - 1) C_Pf
  let gC : Fin ((2 * d + 1) * d + 2) → SPCircuit F n := fun s =>
    SPCircuit.interpScalar nodes_Dz s.val fun j =>
      evalGAt (spCircuitOps F) d nodes_d nodes_Rw h₁ C_H (nodes_Dz j)
  set C_aw := awGeneralCircuit m ((2 * d + 1) * d + 1) (hchar.mono ((pow5Bounds d).le_aw m hmd))
    (fun r => SPCircuit.const (h₀.coeff r.val)) gC
    (fun s => SPCircuit.const ((h₁ ^ (2 * d + 1)).coeff s.val)) m
  set C_tr := SPCircuit.subsetLowPartNodes nodes_d2 univ d C_aw
  set C_sc := SPCircuit.add ![(-1 : F) ^ m * c_m * c_den⁻¹] ![C_tr]
  have hPf_d : C_Pf.depth ≤ C_in.depth + 2 :=
    SPCircuit.depth_substCircuit_le (fun i => depth_preprocInputCircuit_le a b i) C_in
  have hH_d : C_H.depth ≤ C_in.depth + 5 :=
    (SPCircuit.depth_hasseDerivLastNodes_le nodes_d (e - 1) C_Pf).trans (by omega)
  have hgC_d (s : Fin ((2 * d + 1) * d + 2)) : (gC s).depth ≤ C_in.depth + 19 :=
    SPCircuit.depth_interpScalar_le nodes_Dz s.val fun j =>
      (depth_evalGAt_le nodes_d nodes_Rw h₁ C_H (nodes_Dz j)).trans (by omega)
  have hconst_d : ∀ c : F, (SPCircuit.const (n := n) c).depth ≤ C_in.depth + 19 := fun _ =>
    (SPCircuit.depth_const _).le.trans (by omega)
  have haw_d : C_aw.depth ≤ C_in.depth + 34 := depth_awGeneralCircuit_le m _ _
    (D := C_in.depth + 19) (fun _ => hconst_d _) hgC_d (fun _ => hconst_d _) m
  have htr_d : C_tr.depth ≤ C_in.depth + 37 :=
    (SPCircuit.depth_subsetLowPartNodes_le nodes_d2 univ d C_aw).trans (by omega)
  have hsc_d : C_sc.depth ≤ C_in.depth + 38 :=
    SPCircuit.depth_add_le (D := C_in.depth + 37) _ _ (Fin.forall_fin_one.mpr htr_d)
  exact (SPCircuit.depth_substCircuit_le (fun i => SPCircuit.depth_affineInput_le _ _ _ i)
    C_sc).trans (by omega)

private theorem wireSize_evalGAt_le {F : Type*} [Field F] {n d : ℕ}
    (nodes_d : Fin (d + 1) ↪ F) (nodes_Rw : Fin (2 * d ^ 2 + 3 * d + 1) ↪ F)
    (h₁ : Polynomial F) {C_H : SPCircuit F (n + 1)} {w : ℕ} (hw1 : 1 ≤ w)
    (hC_H_ws : SPCircuit.wireSize C_H ≤ 14 * (d + n + 5) ^ 3 * w) (z₀ : F) :
    SPCircuit.wireSize (evalGAt (spCircuitOps F) d nodes_d nodes_Rw h₁ C_H z₀) ≤
      (d + n + 5) ^ 16 * w := by
  have hquad := circuit_ws_quad_bounds d n d le_rfl
  dsimp only at hquad
  generalize hR_def : d + n + 5 = R at hquad hC_H_ws ⊢
  obtain ⟨_, hn2_R2, hnR2, hRw_le, hn1_R2, hRwn_R2, hn1_sq_R2, _, _, _, _, _, _, _⟩ := hquad
  have hR5 : 5 ≤ R := by omega
  have hR1 : 1 ≤ R := by omega
  have hIcc_R : #(Icc 1 (2 * d)) ≤ 2 * R ^ 1 := by simp; omega
  have hIccn_R : #(Icc 1 (2 * d)) + n + 1 ≤ 2 * R ^ 1 := by simp; omega
  dsimp only [evalGAt, spCircuitOps]
  set C_Hz₀ := SPCircuit.substCircuit (shiftLastInputCircuit z₀) C_H
  set C_dHz₀ := SPCircuit.hasseDerivLastNodes nodes_d 1 C_Hz₀
  set C_rem := SPCircuit.add ![h₁.eval z₀, -1] ![SPCircuit.input (Fin.last n), C_Hz₀]
  have hHz₀_ws : C_Hz₀.wireSize ≤ 19 * R ^ 3 * w := by
    have h1 := SPCircuit.wireSize_substCircuit_le (shiftLastInputCircuit z₀) C_H
    have hs : ∑ k : Fin (n + 1), (shiftLastInputCircuit z₀ k).wireSize ≤ (n + 1) * (3 * n + 7) :=
      (sum_le_sum fun k _ => wireSize_shiftLastInputCircuit_le z₀ k).trans_eq
        (by rw [sum_const, card_fin, smul_eq_mul])
    linarith [lift_pow_mul hR1 hw1 hnR2 le_rfl (by omega : 2 ≤ 3)]
  have hdHz₀_ws : C_dHz₀.wireSize ≤ 27 * R ^ 4 * w := by
    have h1 := SPCircuit.wireSize_hasseDerivLastNodes_le nodes_d 1 C_Hz₀
    have hn2 := lift_pow_mul hR1 hw1 (Nat.mul_le_mul_left 6 hn2_R2) le_rfl (by omega : 2 ≤ 3)
    have hmul := mul_pow_le (c := 25) (r := 4) (show d + 1 ≤ 1 * R ^ 1 by simp; omega)
      (show C_Hz₀.wireSize + 6 * (n + 2) ^ 2 ≤ 25 * R ^ 3 * w by linarith)
    linarith [lift_pow_mul hR1 hw1 (show (d + 1) + n + 2 ≤ 2 * R ^ 1 by simp; omega)
      le_rfl (by omega : 1 ≤ 4)]
  have hrem_ws : C_rem.wireSize ≤ 22 * R ^ 3 * w := by
    have h1 := SPCircuit.wireSize_add_le ![h₁.eval z₀, -1] ![SPCircuit.input (Fin.last n), C_Hz₀]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      SPCircuit.wireSize_input] at h1
    linarith [lift_pow_mul hR1 hw1 (show 2 * n + 5 ≤ 3 * R ^ 1 by simp; omega)
      le_rfl (by omega : 1 ≤ 3)]
  have hterm_ws : ∀ m' ∈ Icc 1 (2 * d),
      (SPCircuit.coeffLastNodes nodes_Rw (m' - 1)
        (SPCircuit.mul ![C_dHz₀, SPCircuit.prodOn (range m') fun _ => C_rem])).wireSize ≤
      160 * R ^ 6 * w := fun m' hm' => by
    refine (SPCircuit.wireSize_coeffLastNodes_le _ _ _).trans ?_
    have hprod_ws : (SPCircuit.prodOn (range m') fun _ => C_rem).wireSize ≤ 46 * R ^ 4 * w := by
      refine (SPCircuit.wireSize_prodOn_le _ _).trans ?_
      rw [sum_const, card_range, smul_eq_mul]
      have hm_d := (mem_Icc.mp hm').2
      have hp := mul_pow_le (c := 44) (r := 4) (show m' ≤ 2 * R ^ 1 by simp; omega) hrem_ws
      have h3R4 := (show m' + n + 2 ≤ 3 * R ^ 1 by simp; omega).trans
        ((absorb_const_pow hR5 (by norm_num : 3 ≤ 5 ^ 1) (by omega : 1 + 1 ≤ 4) hR1).trans
          (Nat.le_mul_of_pos_right _ hw1))
      linarith
    have hmul_ws : (SPCircuit.mul ![C_dHz₀, SPCircuit.prodOn (range m') fun _ => C_rem]).wireSize ≤
        75 * R ^ 4 * w := by
      have h1 := SPCircuit.wireSize_mul_le ![C_dHz₀, SPCircuit.prodOn (range m') fun _ => C_rem]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
      linarith [lift_pow_mul hR1 hw1 (show n + 4 ≤ 2 * R ^ 1 by simp; omega)
        le_rfl (by omega : 1 ≤ 4)]
    have hn2 := lift_pow_mul hR1 hw1 hn1_R2 le_rfl (by omega : 2 ≤ 4)
    have hmul_out := mul_pow_le (c := 154) (r := 6) hRw_le
      (show _ + ((n + 1) ^ 2 + n) ≤ 77 * R ^ 4 * w by linarith)
    linarith [lift_pow_mul hR1 hw1 hRwn_R2 (by omega : 3 ≤ 6) (by omega : 2 ≤ 6)]
  set C_msum := SPCircuit.sumOn (Icc 1 (2 * d)) (fun m' => h₁.eval z₀ ^ (2 * d - m')) fun m' =>
    SPCircuit.coeffLastNodes nodes_Rw (m' - 1)
      (SPCircuit.mul ![C_dHz₀, SPCircuit.prodOn (range m') fun _ => C_rem])
  have hmsum_ws : C_msum.wireSize ≤ 322 * R ^ 7 * w := by
    refine (SPCircuit.wireSize_sumOn_le _ _ _).trans ?_
    have hs := ((sum_le_sum hterm_ws).trans_eq (by rw [sum_const, smul_eq_mul])).trans
      (mul_pow_le (c := 320) (r := 7) hIcc_R (le_refl (160 * R ^ 6 * w)))
    linarith [lift_pow_mul hR1 hw1 hIccn_R le_rfl (by omega : 1 ≤ 7)]
  have hsub_ws : (SPCircuit.subsetLowPartNodes nodes_Rw univ d C_msum).wireSize ≤
      655 * R ^ 9 * w := by
    refine (SPCircuit.wireSize_subsetLowPartNodes_le _ _ _ _).trans ?_
    have hn2 := lift_pow_mul hR1 hw1 (Nat.mul_le_mul_left 4 hn1_sq_R2) le_rfl (by omega : 2 ≤ 7)
    have hmul := mul_pow_le (c := 652) (r := 9) hRw_le
      (show C_msum.wireSize + 4 * (n + 1) ^ 2 ≤ 326 * R ^ 7 * w by linarith)
    linarith [lift_pow_mul hR1 hw1 hRwn_R2 le_rfl (by omega : 2 ≤ 9)]
  have h1 := SPCircuit.wireSize_add_le ![1, h₁.eval z₀ ^ (2 * d + 1) * z₀]
    ![SPCircuit.subsetLowPartNodes nodes_Rw univ d C_msum, SPCircuit.const 1]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    SPCircuit.wireSize_const] at h1
  have h660 := Nat.mul_le_mul_right w
    (absorb_const_pow hR5 (by norm_num : 660 ≤ 5 ^ 7) (by omega : 9 + 7 ≤ 16) hR1)
  linarith [lift_pow_mul hR1 hw1 (show 2 * n + 4 ≤ 5 * R ^ 1 by simp; omega)
    le_rfl (by omega : 1 ≤ 9)]

private theorem wireSize_irredFactor_le {F : Type*} [Field F] {n d m : ℕ}
    (hmd : m ≤ d) (hchar : CharZeroOrGt F ((d + 2) ^ 5))
    (e : ℕ) (a b : Fin n → F) (c_m c_den : F) (h₀ h₁ : Polynomial F) (C_in : SPCircuit F n) :
    SPCircuit.wireSize (irredFactor (spCircuitOps F) hmd hchar e a b c_m c_den h₀ h₁ C_in) ≤
      (d + n + 5) ^ 82 * SPCircuit.wireSize C_in := by
  dsimp only [irredFactor]
  let D_z := (2 * d + 1) * d + 1
  set nodes_d := hchar.natNodes (r := d) (pow5Bounds d).le_d
  set nodes_Rw := hchar.natNodes (r := 2 * d ^ 2 + 3 * d) (pow5Bounds d).le_Rw
  set nodes_Dz := hchar.natNodes (r := D_z) (pow5Bounds d).le_Dz
  set nodes_d2 := hchar.natNodes (r := d ^ 2) (pow5Bounds d).le_d2
  set C_Pf := SPCircuit.substCircuit (preprocInputCircuit a b) C_in
  set C_H := SPCircuit.hasseDerivLastNodes nodes_d (e - 1) C_Pf
  let gC : Fin (D_z + 1) → SPCircuit F n := fun s =>
    SPCircuit.interpScalar nodes_Dz s.val fun j =>
      evalGAt (spCircuitOps F) d nodes_d nodes_Rw h₁ C_H (nodes_Dz j)
  set C_aw := awGeneralCircuit m D_z (hchar.mono ((pow5Bounds d).le_aw m hmd))
    (fun r => SPCircuit.const (h₀.coeff r.val)) gC
    (fun s => SPCircuit.const ((h₁ ^ (2 * d + 1)).coeff s.val)) m
  set C_tr := SPCircuit.subsetLowPartNodes nodes_d2 univ d C_aw
  set C_sc := SPCircuit.add ![(-1 : F) ^ m * c_m * c_den⁻¹] ![C_tr]
  have hW1 : 1 ≤ C_in.wireSize := SPCircuit.wireSize_pos C_in
  have hquad := circuit_ws_quad_bounds d n m hmd
  dsimp only at hquad
  have hC_H_ws : C_H.wireSize ≤ 14 * (d + n + 5) ^ 3 * C_in.wireSize := by
    have ⟨hnR1, hn2_R2, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hquad
    generalize hR_def : d + n + 5 = R at hnR1 hn2_R2 ⊢
    have hR1 : 1 ≤ R := by omega
    have hPf : C_Pf.wireSize ≤ 6 * R ^ 2 * C_in.wireSize := by
      have h1 := SPCircuit.wireSize_substCircuit_le (preprocInputCircuit a b) C_in
      have hs : ∑ i : Fin n, (preprocInputCircuit a b i).wireSize ≤ n * (4 * n + 9) :=
        (sum_le_sum fun i _ => wireSize_preprocInputCircuit_le a b i).trans_eq
          (by rw [sum_const, card_fin, smul_eq_mul])
      have h1R2 : C_in.wireSize ≤ R ^ 2 * C_in.wireSize := by
        simpa using Nat.mul_le_mul_right C_in.wireSize (Nat.one_le_pow 2 R hR1)
      linarith [lift_pow_mul hR1 hW1 hnR1 le_rfl le_rfl]
    have h1 := SPCircuit.wireSize_hasseDerivLastNodes_le nodes_d (e - 1) C_Pf
    have hn2 := lift_pow_mul hR1 hW1 (Nat.mul_le_mul_left 6 hn2_R2) le_rfl le_rfl
    have hmul := mul_pow_le (c := 12) (r := 3) (show d + 1 ≤ 1 * R ^ 1 by simp; omega)
      (show C_Pf.wireSize + 6 * (n + 2) ^ 2 ≤ 12 * R ^ 2 * C_in.wireSize by linarith)
    linarith [lift_pow_mul hR1 hW1 (show (d + 1) + n + 2 ≤ 2 * R ^ 1 by simp; omega)
      le_rfl (by omega : 1 ≤ 3)]
  have hevalG_ws := wireSize_evalGAt_le nodes_d nodes_Rw h₁ hW1 hC_H_ws
  generalize hR_def : d + n + 5 = R at hquad hevalG_ws ⊢
  obtain ⟨_, _, _, _, _, _, hn1_sq_R2, hDz_R, hDzn_R2, hbase, hK_R, hd2_R2, hd2n_R2, haff_R2⟩ :=
    hquad
  have hR5 : 5 ≤ R := by omega
  have hR1 : 1 ≤ R := by omega
  have hgC_ws (s : Fin (D_z + 1)) : (gC s).wireSize ≤ R ^ 19 * C_in.wireSize := by
    refine (SPCircuit.wireSize_interpScalar_le nodes_Dz s.val fun j => hevalG_ws _).trans ?_
    have htail : (D_z + 1) + n + 1 ≤ 3 * R ^ 18 * C_in.wireSize :=
      lift_pow_mul hR1 hW1 hDzn_R2 le_rfl (by omega : 2 ≤ 18)
    have h5 := Nat.mul_le_mul_right C_in.wireSize
      (absorb_const_pow hR5 (by omega : 5 ≤ 5 ^ 1) (by omega : 18 + 1 ≤ 19) hR1)
    linarith [show (D_z + 1) * (R ^ 16 * C_in.wireSize) ≤ 2 * R ^ 18 * C_in.wireSize from
      (Nat.mul_le_mul_right _ hDz_R).trans_eq (by ring)]
  have hconst_ws : ∀ c : F, (SPCircuit.const (n := n) c).wireSize ≤ R ^ 19 * C_in.wireSize :=
    fun _ => (SPCircuit.wireSize_const _).le.trans <| by
      simpa using lift_pow_mul hR1 hW1 (show n + 1 ≤ 1 * R ^ 1 by simp; omega)
        le_rfl (by omega : 1 ≤ 19)
  have haw_cost : awUniversalCost m D_z ≤ R ^ 55 :=
    (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hbase 18)).trans <|
      (Nat.mul_le_mul_right _ (by omega : 4 ≤ R)).trans_eq (by rw [← pow_mul, ← pow_succ'])
  have hC_aw_ws : C_aw.wireSize ≤ R ^ 78 * C_in.wireSize := by
    refine (wireSize_awGeneralCircuit_le m D_z _
      (fun _ => hconst_ws _) hgC_ws (fun _ => hconst_ws _) m).trans ?_
    have ht1 : ((m + 1) + 2 * (D_z + 1)) * (R ^ 19 * C_in.wireSize) ≤ R ^ 55 * C_in.wireSize :=
      ((Nat.mul_le_mul_right _ hK_R).trans_eq (by ring)).trans <|
        Nat.mul_le_mul_right _
          (absorb_const_pow hR5 (by omega : 5 ≤ 5 ^ 1) (by omega : 21 + 1 ≤ 55) hR1)
    have hn_55 : n ≤ R ^ 55 * C_in.wireSize := by
      simpa using lift_pow_mul hR1 hW1 (show n ≤ 1 * R ^ 1 by simp; omega)
        le_rfl (by omega : 1 ≤ 55)
    have haw_w := (Nat.mul_le_mul_left 3 haw_cost).trans (Nat.le_mul_of_pos_right _ hW1)
    have h5 := Nat.mul_le_mul_right C_in.wireSize
      (absorb_const_pow hR5 (by omega : 5 ≤ 5 ^ 1) (by omega : 55 + 1 ≤ 78) hR1)
    linarith
  have hC_tr_ws : C_tr.wireSize ≤ 3 * R ^ 80 * C_in.wireSize := by
    refine (SPCircuit.wireSize_subsetLowPartNodes_le nodes_d2 univ d C_aw).trans ?_
    have hn2 : 4 * (n + 1) ^ 2 ≤ R ^ 78 * C_in.wireSize :=
      ((Nat.mul_le_mul_left 4 hn1_sq_R2).trans
        (absorb_const_pow hR5 (by omega : 4 ≤ 5 ^ 1) (by omega : 2 + 1 ≤ 78) hR1)).trans
        (Nat.le_mul_of_pos_right _ hW1)
    have hmul := Nat.mul_le_mul hd2_R2 (Nat.add_le_add hC_aw_ws hn2)
    have htail : (d ^ 2 + 1) + n + 1 ≤ R ^ 80 * C_in.wireSize :=
      (hd2n_R2.trans
        (absorb_const_pow hR5 (by omega : 2 ≤ 5 ^ 1) (by omega : 2 + 1 ≤ 80) hR1)).trans
        (Nat.le_mul_of_pos_right _ hW1)
    linarith [show R ^ 2 * (R ^ 78 * C_in.wireSize + R ^ 78 * C_in.wireSize) =
      2 * R ^ 80 * C_in.wireSize by ring]
  have hsc_ws : C_sc.wireSize ≤ 4 * R ^ 80 * C_in.wireSize := by
    have h1 := SPCircuit.wireSize_add_le ![(-1 : F) ^ m * c_m * c_den⁻¹] ![C_tr]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at h1
    have hn2 : n + 2 ≤ R ^ 80 * C_in.wireSize := by
      simpa using lift_pow_mul hR1 hW1 (show n + 2 ≤ 1 * R ^ 1 by simp; omega)
        le_rfl (by omega : 1 ≤ 80)
    linarith
  have hj := SPCircuit.wireSize_substCircuit_le (SPCircuit.affineInput id (fun _ => (1 : F)) (-b))
    C_sc
  have haff : (∑ i : Fin n, (SPCircuit.affineInput id (fun _ => (1 : F)) (-b) i).wireSize) + n ≤
      R ^ 80 * C_in.wireSize := by
    have hs : ∑ i : Fin n, (SPCircuit.affineInput id (fun _ => (1 : F)) (-b) i).wireSize ≤
        n * (3 * n + 4) :=
      (sum_le_sum fun i _ => SPCircuit.wireSize_affineInput_le _ _ _ i).trans_eq
        (by rw [sum_const, card_fin, smul_eq_mul])
    exact ((Nat.add_le_add_right hs n).trans haff_R2).trans <|
      (absorb_const_pow hR5 (by omega : 4 ≤ 5 ^ 1) (by omega : 2 + 1 ≤ 80) hR1).trans
        (Nat.le_mul_of_pos_right _ hW1)
  have h5 := Nat.mul_le_mul_right C_in.wireSize
    (absorb_const_pow hR5 (by omega : 5 ≤ 5 ^ 1) (by omega : 80 + 1 ≤ 82) hR1)
  change (SPCircuit.substCircuit (SPCircuit.affineInput id (fun _ => (1 : F)) (-b)) C_sc).wireSize ≤
    R ^ 82 * C_in.wireSize
  linarith

/-- **Constant-depth `SPCircuit` closure under multivariate factorization** in zero or large
characteristic (`CharZeroOrGt F ((d + 2) ^ 5)`). -/
theorem exists_spCircuit_of_dvd {F : Type*} [Field F] {n d : ℕ}
    (hchar : CharZeroOrGt F ((d + 2) ^ 5))
    (C_in : SPCircuit F n) (hf0 : C_in.polynomial ≠ 0) (hd : C_in.polynomial.totalDegree ≤ d)
    {g : MvPolynomial (Fin n) F} (hdvd : g ∣ C_in.polynomial) :
    ∃ C_out : SPCircuit F n,
      C_out.polynomial = g ∧
      C_out.productDepth ≤ C_in.productDepth + 8 ∧
      C_out.depth ≤ C_in.depth + 42 ∧
      SPCircuit.wireSize C_out ≤ factorClosureCircuitCost d n * SPCircuit.wireSize C_in := by
  classical
  have hg0 : g ≠ 0 := fun h0 => hf0 (zero_dvd_iff.mp (h0 ▸ hdvd))
  obtain ⟨c_g, k_irr, hs, _, hk_le, hg_eq, hhs⟩ := exists_prod_irreducible_of_ne_zero hg0
  have hg_deg : g.totalDegree ≤ d := by
    obtain ⟨u, hu⟩ := hdvd
    rw [hu, MvPolynomial.totalDegree_mul_of_isDomain hg0 (right_ne_zero_of_mul (hu ▸ hf0))] at hd
    omega
  have h_irred : ∀ j : Fin k_irr, ∃ C_j : SPCircuit F n,
      C_j.polynomial = hs j ∧ C_j.productDepth ≤ C_in.productDepth + 7 ∧
      C_j.depth ≤ C_in.depth + 40 ∧
      SPCircuit.wireSize C_j ≤ (d + n + 5) ^ 82 * SPCircuit.wireSize C_in := fun j => by
    obtain ⟨e, a, b, c_m, c_den, hmd, -, -, -, -, hPf_deg, hH_deg, hspec_deg, hDden_deg,
      hPhim_deg, hrec_h⟩ := exists_irreducible_preproc_data
      (hchar.mono (pow5Bounds d).le_preproc) hf0 hd (hhs j).1 ((hhs j).2.2.trans hdvd)
    exact ⟨irredFactor (spCircuitOps F) hmd hchar e a b c_m c_den _ _ C_in,
      poly_irredFactor (spCircuitOps F) hmd hchar e a b c_m c_den C_in
        hPf_deg hH_deg hspec_deg hDden_deg hPhim_deg hrec_h,
      pDepth_irredFactor_le (spCircuitOps F) hmd hchar e a b c_m c_den _ _ C_in,
      depth_irredFactor_le hmd hchar e a b c_m c_den _ _ C_in,
      wireSize_irredFactor_le hmd hchar e a b c_m c_den _ _ C_in⟩
  choose C_irr hC_irr_poly hC_irr_pd hC_irr_d hC_irr_ws using h_irred
  let C_prod : SPCircuit F n := SPCircuit.prodOn univ C_irr
  let C_out : SPCircuit F n := SPCircuit.add ![c_g] ![C_prod]
  refine ⟨C_out, by simp [C_out, C_prod, SPCircuit.polynomial_prodOn, hC_irr_poly, ← hg_eq],
    SPCircuit.productDepth_add_le _ _ (Fin.forall_fin_one.mpr
      (SPCircuit.productDepth_prodOn_le (Δ := C_in.productDepth + 7) fun j _ => hC_irr_pd j)),
    SPCircuit.depth_add_le (D := C_in.depth + 41) _ _ (Fin.forall_fin_one.mpr
      (SPCircuit.depth_prodOn_le (D := C_in.depth + 40) fun j _ => hC_irr_d j)), ?_⟩
  rw [factorClosureCircuitCost]
  have hk_d : k_irr ≤ d := hk_le.trans hg_deg
  have hW1 : 1 ≤ C_in.wireSize := SPCircuit.wireSize_pos C_in
  generalize hR_def : d + n + 5 = R at hC_irr_ws ⊢
  have hR1 : 1 ≤ R := by omega
  have h1 := SPCircuit.wireSize_add_le ![c_g] ![C_prod]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at h1
  have h2 := SPCircuit.wireSize_prodOn_le univ C_irr
  rw [card_univ, Fintype.card_fin] at h2
  have hsum : ∑ j ∈ (univ : Finset (Fin k_irr)), (C_irr j).wireSize ≤
      d * (R ^ 82 * C_in.wireSize) :=
    ((sum_le_sum fun j _ => hC_irr_ws j).trans_eq
      (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul])).trans
      (Nat.mul_le_mul_right _ hk_d)
  have htail := lift_pow_mul hR1 hW1 (show k_irr + 2 * n + 3 ≤ 2 * R ^ 1 by simp; omega)
    le_rfl (by omega : 1 ≤ 82)
  have hd2 : (d + 2) * R ^ 82 ≤ R ^ 84 :=
    ((Nat.mul_le_mul_right _ (by omega : d + 2 ≤ R)).trans_eq (by rw [← pow_succ'])).trans
      (Nat.pow_le_pow_right hR1 (by omega))
  linarith [Nat.mul_le_mul_right C_in.wireSize hd2]

/-- **Binary arithmetic `Formula` closure under multivariate factorization** in zero or large
characteristic (`CharZeroOrGt F ((d + 2) ^ 5)`). -/
theorem exists_arithFormula_of_dvd {F : Type*} [Field F] {n d : ℕ}
    (hchar : CharZeroOrGt F ((d + 2) ^ 5))
    (F_in : Formula (arithSignature F) n) (hf0 : Formula.arithPoly F_in ≠ 0)
    (hd : (Formula.arithPoly F_in).totalDegree ≤ d)
    {g : MvPolynomial (Fin n) F} (hdvd : g ∣ Formula.arithPoly F_in) :
    ∃ F_out : Formula (arithSignature F) n,
      Formula.arithPoly F_out = g ∧
      F_out.nodeCount ≤ 5 * factorClosureFormulaCost d * F_in.nodeCount := by
  have hp := polynomial_arithFormulaToSPFormula F_in
  obtain ⟨F_sp, hpoly, -, hnc⟩ := exists_spFormula_of_dvd hchar (arithFormulaToSPFormula F_in)
    (hp.symm ▸ hf0) (hp.symm ▸ hd) (hp.symm ▸ hdvd)
  refine ⟨spFormulaToArithFormula F_sp, (arithPoly_spFormulaToArithFormula F_sp).trans hpoly, ?_⟩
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
      C_out.productDepth ≤ C_in.productDepth + 8 ∧
      C_out.depth ≤ C_in.depth + 42 := by
  intro C_in
  have hpoly : C_in.polynomial =
      (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X 1) * (MvPolynomial.X 0 + MvPolynomial.X 1) := by
    simp [C_in, SPCircuit.polynomial_mul, SPCircuit.polynomial_add, SPCircuit.polynomial_input,
      Fin.prod_univ_two, Fin.sum_univ_two, sub_eq_add_neg]
  have hf0 : C_in.polynomial ≠ 0 := fun h0 => by
    have := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℚ)) h0
    rw [hpoly] at this; norm_num at this
  obtain ⟨C_out, hp, hpd, hdep, _⟩ := exists_spCircuit_of_dvd (d := 2)
    (CharZeroOrGt.of_charZero ℚ _) C_in hf0 (by rw [hpoly]; total_degree)
    (hpoly ▸ dvd_mul_right _ _)
  exact ⟨C_out, hp, hpd, hdep⟩

private example :
    let F_in : SPFormula (ZMod 1031) 2 :=
      SPFormula.mul ![SPFormula.add ![1, -1] ![.input 0, .input 1],
        SPFormula.add ![1, -1] ![.input 0, .input 1]]
    ∃ F_out : SPFormula (ZMod 1031) 2,
      F_out.polynomial = MvPolynomial.X 0 - MvPolynomial.X 1 ∧
      F_out.productDepth ≤ F_in.productDepth + 8 ∧
      F_out.nodeCount ≤ factorClosureFormulaCost 2 * F_in.nodeCount := by
  have : Fact (Nat.Prime 1031) := ⟨by norm_num⟩
  intro F_in
  have hpoly : F_in.polynomial = (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X 1) ^ 2 := by
    simp [F_in, Fin.prod_univ_two, Fin.sum_univ_two, sq, sub_eq_add_neg]
  have hf0 : F_in.polynomial ≠ 0 := fun h0 => by
    have := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ZMod 1031)) h0
    rw [hpoly] at this
    simp at this
  exact exists_spFormula_of_dvd (d := 2) (Or.inr (by rw [ZMod.ringChar_zmod_n]; norm_num)) F_in hf0
    (by rw [hpoly]; total_degree) (by rw [hpoly, sq]; exact dvd_mul_right _ _)

end SanityChecks

end Cslib.Circuits.Arithmetic
