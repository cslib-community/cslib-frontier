/-
Copyright (c) 2026 Aviv Bar Natan, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.FormulaOps
public import CslibFrontier.Foundations.Algebra.LargeChar
public import CslibFrontier.Foundations.Data.MvPolynomial.LastVariable
public import CslibFrontier.Foundations.Data.MvPolynomial.TruncateTotalDegree
public import Mathlib.Algebra.Polynomial.HasseDeriv
import CslibFrontier.Foundations.Data.MvPolynomial.LowDegreeRoot

/-!
# Interpolation of arithmetic formulas of unbounded fan-in

Over any field `K` with `r + 1` pairwise distinct evaluation nodes `nodes : Fin (r + 1) ↪ K`, a
coefficient of a univariate polynomial of degree at most `r` is a fixed linear combination of its
values at `nodes` (`Lagrange.coeff_eq_sum_coeff_basis_smul_eval`). For an unbounded-fan-in formula
`Cslib.Circuits.Arithmetic.SPFormula`, this yields general-node scalar interpolation
(`SPFormula.interpScalar`), last-variable coefficient extraction (`SPFormula.coeffLastNodes`),
arbitrary-characteristic Hasse differentiation (`SPFormula.hasseDerivLastNodes`), and
variable-subset low-degree truncation (`SPFormula.subsetLowPartNodes`) without increasing
product-depth [ChouKumarSolomon2019, Lemmas 4.10 and 4.11].

In characteristic zero, specializing `nodes` to the natural numbers `0, 1, …, r`
(`CharZeroOrGt.natNodes`) yields `SPFormula.coeffLast`, `SPFormula.derivLast`, and
`SPFormula.lowPartFormula`.

The explicit size bounds and arbitrary-node / subset-degree generalizations are original.

## Main definitions

* `Cslib.Circuits.Arithmetic.SPFormula.interpScalar`: scalar-node Lagrange interpolation from
  `D + 1` evaluation formulas indexed by `Fin (D + 1)`.
* `Cslib.Circuits.Arithmetic.SPFormula.coeffLastNodes`,
  `Cslib.Circuits.Arithmetic.SPFormula.coeffLast`: coefficient extraction in the last variable.
* `Cslib.Circuits.Arithmetic.SPFormula.hasseDerivLastNodes`,
  `Cslib.Circuits.Arithmetic.SPFormula.derivLast`: Hasse and classical derivatives in the last
  variable.
* `Cslib.Circuits.Arithmetic.SPFormula.subsetLowPartNodes`,
  `Cslib.Circuits.Arithmetic.SPFormula.lowPartFormula`: low-degree truncation in a variable subset
  or in total degree.

## Main results

* `Cslib.Circuits.Arithmetic.SPFormula.polynomial_interpScalar`,
  `Cslib.Circuits.Arithmetic.SPFormula.productDepth_interpScalar_le`,
  `Cslib.Circuits.Arithmetic.SPFormula.nodeCount_interpScalar_le`,
  `Cslib.Circuits.Arithmetic.SPFormula.depth_interpScalar_le`: scalar-node interpolation.
* `Cslib.Circuits.Arithmetic.SPFormula.polynomial_coeffLastNodes`,
  `Cslib.Circuits.Arithmetic.SPFormula.polynomial_coeffLast`: last-variable coefficient extraction.
* `Cslib.Circuits.Arithmetic.SPFormula.lastVariableEquiv_hasseDerivLastNodes`,
  `Cslib.Circuits.Arithmetic.SPFormula.lastVariableEquiv_derivLast`: last-variable Hasse and
  classical derivatives under the sharp bound `F.polynomial.degreeOf (Fin.last n) ≤ r`.
* `Cslib.Circuits.Arithmetic.SPFormula.polynomial_subsetLowPartNodes`,
  `Cslib.Circuits.Arithmetic.SPFormula.polynomial_lowPartFormula`: subset-degree and total-degree
  truncation.

## References

* [C.-N. Chou, M. Kumar, N. Solomon, *Closure Results for Polynomial
  Factorization*][ChouKumarSolomon2019], Lemma 4.10 (Interpolation) and Lemma 4.11 (Interpolation
  for Formulas), in the numbering of arXiv:1803.05933v1, §4.6
-/

public section

namespace Cslib.Circuits.Arithmetic.SPFormula

open Finset MvPolynomial

variable {K : Type*} [Field K] {n r D : ℕ}

/-! ### Scalar-node Lagrange interpolation -/

/-- Interpolate the `i`-th coefficient of a univariate polynomial over `MvPolynomial (Fin n) K`
from `D + 1` formulas `evalAt j` computing its values at distinct scalars
`nodes : Fin (D + 1) ↪ K`. -/
noncomputable def interpScalar (nodes : Fin (D + 1) ↪ K) (i : ℕ)
    (evalAt : Fin (D + 1) → SPFormula K n) : SPFormula K n :=
  sumOn univ (fun j : Fin (D + 1) => (Lagrange.basis univ nodes j).coeff i) evalAt

/-- **`interpScalar` computes `Q.coeff i`** when `Q.natDegree ≤ D` and `evalAt j` computes
`Q.eval (C (nodes j))` at the `D + 1` interpolation nodes. -/
theorem polynomial_interpScalar (nodes : Fin (D + 1) ↪ K) (i : ℕ)
    {evalAt : Fin (D + 1) → SPFormula K n} {Q : Polynomial (MvPolynomial (Fin n) K)}
    (hQdeg : Q.natDegree ≤ D)
    (heval : ∀ j : Fin (D + 1), (evalAt j).polynomial = Q.eval (C (nodes j))) :
    (interpScalar nodes i evalAt).polynomial = Q.coeff i := by
  have hlt : Q.natDegree < #(univ : Finset (Fin (D + 1))) := by
    rw [card_univ, Fintype.card_fin]
    exact Nat.lt_succ_of_le hQdeg
  rw [interpScalar, polynomial_sumOn,
    Lagrange.coeff_eq_sum_coeff_basis_smul_eval nodes.injective.injOn hlt i]
  refine sum_congr rfl fun j _ => ?_
  rw [heval, smul_eq_C_mul, algebraMap_eq]

/-- Scalar-node interpolation does not increase product-depth. -/
theorem productDepth_interpScalar_le (nodes : Fin (D + 1) ↪ K) (i : ℕ)
    {evalAt : Fin (D + 1) → SPFormula K n} {Δ : ℕ}
    (hΔ : ∀ j : Fin (D + 1), (evalAt j).productDepth ≤ Δ) :
    (interpScalar nodes i evalAt).productDepth ≤ Δ :=
  productDepth_sumOn_le _ fun j _ => hΔ j

/-- Scalar-node interpolation uses at most `(D + 1) * S + 1` nodes. -/
theorem nodeCount_interpScalar_le (nodes : Fin (D + 1) ↪ K) (i : ℕ)
    {evalAt : Fin (D + 1) → SPFormula K n} {S : ℕ}
    (hS : ∀ j : Fin (D + 1), (evalAt j).nodeCount ≤ S) :
    (interpScalar nodes i evalAt).nodeCount ≤ (D + 1) * S + 1 := by
  rw [interpScalar, nodeCount_sumOn]
  refine Nat.add_le_add_right ((sum_le_sum fun j _ => hS j).trans_eq ?_) 1
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- Scalar-node interpolation adds at most one to the formula depth. -/
theorem depth_interpScalar_le (nodes : Fin (D + 1) ↪ K) (i : ℕ)
    {evalAt : Fin (D + 1) → SPFormula K n} {B : ℕ}
    (hB : ∀ j : Fin (D + 1), (evalAt j).depth ≤ B) :
    (interpScalar nodes i evalAt).depth ≤ B + 1 :=
  depth_sumOn_le _ fun j _ => hB j

/-! ### Coefficients in the last variable -/

/-- Extract the coefficient of `y ^ i` in the last variable of an `SPFormula` using pairwise
distinct evaluation nodes `nodes : Fin (r + 1) ↪ K`. -/
noncomputable def coeffLastNodes (nodes : Fin (r + 1) ↪ K) (i : ℕ)
    (F : SPFormula K (n + 1)) : SPFormula K n :=
  interpScalar nodes i fun j => substFormula (constInput (Fin.lastCases (.inr (nodes j)) .inl)) F

/-- **`coeffLastNodes` computes the coefficient of `y ^ i` in the last variable**
[ChouKumarSolomon2019, Lemma 4.11] whenever `F.polynomial.degreeOf (Fin.last n) ≤ r`. -/
theorem polynomial_coeffLastNodes (nodes : Fin (r + 1) ↪ K) {F : SPFormula K (n + 1)}
    (hr : F.polynomial.degreeOf (Fin.last n) ≤ r) (i : ℕ) :
    (coeffLastNodes nodes i F).polynomial = (lastVariableEquiv K n F.polynomial).coeff i := by
  refine polynomial_interpScalar nodes i (Q := lastVariableEquiv K n F.polynomial)
    (by rwa [natDegree_lastVariableEquiv]) fun j => ?_
  rw [polynomial_substFormula, eval_lastVariableEquiv]
  congr 1
  ext k
  exact Fin.lastCases (by simp) (fun _ => by simp) k

/-- Taking a coefficient in the last variable does not increase product-depth. -/
theorem productDepth_coeffLastNodes_le (nodes : Fin (r + 1) ↪ K) (i : ℕ)
    (F : SPFormula K (n + 1)) :
    (coeffLastNodes nodes i F).productDepth ≤ F.productDepth :=
  productDepth_interpScalar_le nodes i fun _ =>
    productDepth_substFormula_le (B := 0) (fun k => (productDepth_constInput _ k).le) F

/-- Extracting a coefficient in the last variable uses at most `(r + 1) * F.nodeCount + 1` nodes. -/
theorem nodeCount_coeffLastNodes_le (nodes : Fin (r + 1) ↪ K) (i : ℕ)
    (F : SPFormula K (n + 1)) :
    (coeffLastNodes nodes i F).nodeCount ≤ (r + 1) * F.nodeCount + 1 :=
  nodeCount_interpScalar_le nodes i fun _ =>
    (nodeCount_substFormula_le (S := 1) (fun k => (nodeCount_constInput _ k).le) le_rfl F).trans_eq
      (mul_one _)

/-- In characteristic zero, the coefficient of `y ^ i` of a formula of degree at most `r` in its
last variable `y`, interpolated at the natural numbers `0, 1, …, r`. -/
@[expose] noncomputable def coeffLast [CharZero K] (i r : ℕ) (F : SPFormula K (n + 1)) :
    SPFormula K n :=
  coeffLastNodes ((CharZeroOrGt.of_charZero K r).natNodes le_rfl) i F

/-- **`coeffLast i r F` computes the coefficient of degree `i` in the last variable**
[ChouKumarSolomon2019, Lemma 4.11]: if `P`, a polynomial in one variable of degree at most `r`
over the polynomials in the other variables, takes at every constant `α` the value of the
polynomial of `F` with `α` substituted for its last variable, then `coeffLast i r F` computes
`P.coeff i`. -/
theorem polynomial_coeffLast [CharZero K] {F : SPFormula K (n + 1)}
    {P : Polynomial (MvPolynomial (Fin n) K)}
    (hP : ∀ α : K, aeval (Fin.lastCases (C α) X : Fin (n + 1) → MvPolynomial (Fin n) K)
      F.polynomial = P.eval (C α))
    {r : ℕ} (hr : P.natDegree ≤ r) (i : ℕ) : (coeffLast i r F).polynomial = P.coeff i := by
  rw [coeffLast, coeffLastNodes]
  refine polynomial_interpScalar _ i hr fun j => ?_
  rw [polynomial_substFormula, ← hP]
  congr 1
  ext k
  exact Fin.lastCases (by simp) (fun _ => by simp) k

/-- Taking a coefficient in the last variable does not increase the product-depth. -/
theorem productDepth_coeffLast_le [CharZero K] (i r : ℕ) (F : SPFormula K (n + 1)) :
    (coeffLast i r F).productDepth ≤ F.productDepth :=
  productDepth_coeffLastNodes_le _ i F

/-- The formula of a coefficient in the last variable has at most `(r + 1) * F.nodeCount + 1`
nodes: `r + 1` copies of `F` and a sum gate. -/
theorem nodeCount_coeffLast_le [CharZero K] (i r : ℕ) (F : SPFormula K (n + 1)) :
    (coeffLast i r F).nodeCount ≤ (r + 1) * F.nodeCount + 1 :=
  nodeCount_coeffLastNodes_le _ i F

/-! ### Hasse and classical derivatives in the last variable -/

/-- Input substitution `(x, y) ↦ (x, y + z)` for last-variable differentiation on `SPFormula`. -/
private def addLastVarFormula : Fin (n + 1) → SPFormula K (n + 2) :=
  Fin.lastCases (add ![1, 1] ![.input (Fin.last n).castSucc, .input (Fin.last (n + 1))])
    fun k => .input k.castSucc.castSucc

/-- `j`-th Hasse derivative in the last variable of an `SPFormula`, valid in arbitrary
characteristic via `[z ^ j] F(x, y + z)` at nodes `nodes : Fin (r + 1) ↪ K`. -/
noncomputable def hasseDerivLastNodes (nodes : Fin (r + 1) ↪ K) (j : ℕ)
    (F : SPFormula K (n + 1)) : SPFormula K (n + 1) :=
  coeffLastNodes nodes j (substFormula addLastVarFormula F)

/-- **`hasseDerivLastNodes` computes the `j`-th Hasse derivative in the last variable** under the
sharp degree hypothesis `F.polynomial.degreeOf (Fin.last n) ≤ r`. -/
theorem lastVariableEquiv_hasseDerivLastNodes (nodes : Fin (r + 1) ↪ K) (j : ℕ)
    {F : SPFormula K (n + 1)} (hr : F.polynomial.degreeOf (Fin.last n) ≤ r) :
    lastVariableEquiv K n (hasseDerivLastNodes nodes j F).polynomial =
      Polynomial.hasseDeriv j (lastVariableEquiv K n F.polynomial) := by
  have hlast : (addLastVarFormula (K := K) (n := n) (Fin.last n)).polynomial =
      X (Fin.last n).castSucc + X (Fin.last (n + 1)) := by
    simp [addLastVarFormula, Fin.sum_univ_two]
  have hcast : ∀ k : Fin n, (addLastVarFormula (K := K) (n := n) k.castSucc).polynomial =
      X k.castSucc.castSucc := fun _ => by simp [addLastVarFormula]
  rw [hasseDerivLastNodes, polynomial_coeffLastNodes nodes (by
      rw [polynomial_substFormula]
      exact (degreeOf_last_aeval_addLast_le hlast hcast F.polynomial).trans hr) j,
    polynomial_substFormula]
  exact lastVariableEquiv_coeff_of_addLast hlast hcast j F.polynomial

/-- Taking a Hasse derivative in the last variable does not increase product-depth. -/
theorem productDepth_hasseDerivLastNodes_le (nodes : Fin (r + 1) ↪ K) (j : ℕ)
    (F : SPFormula K (n + 1)) :
    (hasseDerivLastNodes nodes j F).productDepth ≤ F.productDepth := by
  refine (productDepth_coeffLastNodes_le nodes j _).trans ?_
  refine (productDepth_substFormula_le (B := 0) (fun i => ?_) F).trans_eq (add_zero _)
  refine Fin.lastCases ?_ (fun _ => by simp [addLastVarFormula]) i
  simp [addLastVarFormula, productDepth_add, Fin.forall_fin_two]

/-- Taking a Hasse derivative in the last variable uses at most `3 * (r + 1) * F.nodeCount + 1`
nodes. -/
theorem nodeCount_hasseDerivLastNodes_le (nodes : Fin (r + 1) ↪ K) (j : ℕ)
    (F : SPFormula K (n + 1)) :
    (hasseDerivLastNodes nodes j F).nodeCount ≤ 3 * (r + 1) * F.nodeCount + 1 := by
  refine (nodeCount_coeffLastNodes_le nodes j _).trans ?_
  have hsub : (substFormula addLastVarFormula F).nodeCount ≤ F.nodeCount * 3 :=
    nodeCount_substFormula_le
      (Fin.lastCases (by simp [addLastVarFormula, Fin.sum_univ_two])
        fun _ => by simp [addLastVarFormula])
      (by decide) F
  nlinarith

/-- In characteristic zero, the `j`-th classical derivative in the last variable of `F`:
`j!` times `hasseDerivLastNodes` at the nodes `0, 1, …, F.nodeCount`. -/
@[expose] noncomputable def derivLast [CharZero K] (j : ℕ) (F : SPFormula K (n + 1)) :
    SPFormula K (n + 1) :=
  add ![(j.factorial : K)]
    ![hasseDerivLastNodes ((CharZeroOrGt.of_charZero K F.nodeCount).natNodes le_rfl) j F]

/-- `derivLast j F` computes `Polynomial.derivative^[j]` in the last variable. -/
theorem lastVariableEquiv_derivLast [CharZero K] (j : ℕ) (F : SPFormula K (n + 1)) :
    lastVariableEquiv K n (derivLast j F).polynomial =
      Polynomial.derivative^[j] (lastVariableEquiv K n F.polynomial) := by
  have hr : F.polynomial.degreeOf (Fin.last n) ≤ F.nodeCount :=
    (degreeOf_le_totalDegree _ _).trans (totalDegree_polynomial_le_nodeCount F)
  rw [derivLast, polynomial_add, Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_zero,
    map_mul, lastVariableEquiv_C, lastVariableEquiv_hasseDerivLastNodes _ j hr,
    ← Polynomial.factorial_smul_hasseDeriv, LinearMap.smul_apply, nsmul_eq_mul, map_natCast,
    map_natCast]

/-- Taking a classical derivative in the last variable does not increase product-depth. -/
theorem productDepth_derivLast_le [CharZero K] (j : ℕ) (F : SPFormula K (n + 1)) :
    (derivLast j F).productDepth ≤ F.productDepth := by
  rw [derivLast, productDepth_add]
  refine Finset.sup_le fun i _ => ?_
  fin_cases i
  exact productDepth_hasseDerivLastNodes_le _ j F

/-- `derivLast j F` has at most `3 * (F.nodeCount + 1) * F.nodeCount + 2` nodes. -/
theorem nodeCount_derivLast_le [CharZero K] (j : ℕ) (F : SPFormula K (n + 1)) :
    (derivLast j F).nodeCount ≤ 3 * (F.nodeCount + 1) * F.nodeCount + 2 := by
  rw [derivLast, Formula.nodeCount_gate, Fin.sum_univ_one, Matrix.cons_val_zero]
  have := nodeCount_hasseDerivLastNodes_le
    ((CharZeroOrGt.of_charZero K F.nodeCount).natNodes le_rfl) j F
  omega

/-! ### Low-degree components in a variable subset or in total degree -/

/-- Extract the monomials of `S`-degree at most `d` from an `SPFormula` of `S`-degree at most `r`,
using distinct scaling nodes `nodes : Fin (r + 1) ↪ K`. -/
noncomputable def subsetLowPartNodes (nodes : Fin (r + 1) ↪ K) (S : Finset (Fin n)) (d : ℕ)
    (F : SPFormula K n) : SPFormula K n :=
  sumOn univ (fun j : Fin (r + 1) => ∑ i ∈ range (d + 1), (Lagrange.basis univ nodes j).coeff i)
    fun j => substFormula (affineInput id (fun k => if k ∈ S then nodes j else 1) 0) F

/-- **`subsetLowPartNodes` computes `subsetLowPart S d F.polynomial`**
[ChouKumarSolomon2019, Lemma 4.11] whenever every monomial of `F.polynomial` has `S`-degree at
most `r`. -/
theorem polynomial_subsetLowPartNodes (nodes : Fin (r + 1) ↪ K) (S : Finset (Fin n))
    {F : SPFormula K n} (hr : ∀ s ∈ F.polynomial.support, subsetDegree S s ≤ r) (d : ℕ) :
    (subsetLowPartNodes nodes S d F).polynomial = subsetLowPart S d F.polynomial := by
  rw [subsetLowPartNodes, polynomial_sumOn, subsetLowPart_eq_sum_lagrange_scale nodes S hr d]
  refine sum_congr rfl fun j _ => ?_
  simp [polynomial_substFormula, polynomial_affineInput]

/-- Taking the `S`-low-degree part does not increase product-depth. -/
theorem productDepth_subsetLowPartNodes_le (nodes : Fin (r + 1) ↪ K) (S : Finset (Fin n))
    (d : ℕ) (F : SPFormula K n) :
    (subsetLowPartNodes nodes S d F).productDepth ≤ F.productDepth :=
  productDepth_sumOn_le _ fun _ _ =>
    productDepth_substFormula_le (B := 0) (fun k => (productDepth_affineInput _ _ _ k).le) F

/-- Taking the `S`-low-degree part uses at most `3 * (r + 1) * F.nodeCount + 1` nodes. -/
theorem nodeCount_subsetLowPartNodes_le (nodes : Fin (r + 1) ↪ K) (S : Finset (Fin n))
    (d : ℕ) (F : SPFormula K n) :
    (subsetLowPartNodes nodes S d F).nodeCount ≤ 3 * (r + 1) * F.nodeCount + 1 := by
  rw [subsetLowPartNodes, nodeCount_sumOn]
  refine Nat.add_le_add_right ((sum_le_sum fun _ _ => nodeCount_substFormula_le (S := 3)
    (fun k => (nodeCount_affineInput _ _ _ k).le) (by decide) F).trans_eq ?_) 1
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- In characteristic zero, the sum of the homogeneous components of degree at most `d` of a
formula of total degree at most `r`, interpolated at the natural numbers `0, 1, …, r`. -/
@[expose] noncomputable def lowPartFormula [CharZero K] (d r : ℕ) (F : SPFormula K n) :
    SPFormula K n :=
  subsetLowPartNodes ((CharZeroOrGt.of_charZero K r).natNodes le_rfl) univ d F

/-- **`lowPartFormula d r F` computes the homogeneous components of degree at most `d`**
[ChouKumarSolomon2019, Lemma 4.11] of the polynomial of a formula `F` of total degree at most
`r`. -/
theorem polynomial_lowPartFormula [CharZero K] {F : SPFormula K n} {r : ℕ}
    (hr : F.polynomial.totalDegree ≤ r) (d : ℕ) :
    (lowPartFormula d r F).polynomial =
      ∑ k ∈ range (d + 1), homogeneousComponent k F.polynomial := by
  rw [lowPartFormula, polynomial_subsetLowPartNodes _ univ
    (fun s hs => (subsetDegree_univ s).symm ▸ (le_totalDegree hs).trans hr) d,
    subsetLowPart_univ, sum_homogeneousComponent_eq_truncateTotalDegree]

/-- Taking the homogeneous components of low degree does not increase the product-depth. -/
theorem productDepth_lowPartFormula_le [CharZero K] (d r : ℕ) (F : SPFormula K n) :
    (lowPartFormula d r F).productDepth ≤ F.productDepth :=
  productDepth_subsetLowPartNodes_le _ univ d F

/-- The formula of the homogeneous components of low degree has at most
`(r + 1) * (3 * F.nodeCount) + 1` nodes: `r + 1` copies of `F` with every input replaced by the
three nodes of a scaled input, and a sum gate. -/
theorem nodeCount_lowPartFormula_le [CharZero K] (d r : ℕ) (F : SPFormula K n) :
    (lowPartFormula d r F).nodeCount ≤ (r + 1) * (3 * F.nodeCount) + 1 :=
  (nodeCount_subsetLowPartNodes_le _ univ d F).trans_eq (by ring)

end Cslib.Circuits.Arithmetic.SPFormula
