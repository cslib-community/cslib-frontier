/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import CslibFrontier.Tactic.TotalDegree

/-!
# Window polynomials over `𝔽₂`

For a set `L` of coordinates, the number of ones of `x` on `L` is `weightOn L x`. On a window
`a ≤ weightOn L x ≤ a + D`, every function of the weight agrees with an `𝔽₂`-polynomial of total
degree at most `D` (`exists_window_poly`). This is the step "a function of the sum on a window of
width `D` is a degree-`D` polynomial" in the list approximation of `1hotSUM` of
[Chen, Tal, Wang, Lemma 5.1][ChenTalWang2026].

The proof writes the polynomial in the basis `e_j(x|_L) = C(weightOn L x, j)` of elementary
symmetric polynomials on `L`. The matrix `C(a + u, j)` (`u, j ≤ D`) is the product of the lower
unitriangular matrix `C(u, i)` and the upper unitriangular matrix `C(a, j - i)` (Vandermonde), so it
is invertible over every commutative ring.

## Main definitions

* `Cslib.Circuits.Boolean.ChenTalWang.weightOn`: number of ones of `x` on `L`.
* `Cslib.Circuits.Boolean.ChenTalWang.esymmOn`: elementary symmetric polynomial on `L`.

## Main results

* `Cslib.Circuits.Boolean.ChenTalWang.eval_esymmOn`: `e_j(x|_L) = C(weightOn L x, j)`.
* `Cslib.Circuits.Boolean.ChenTalWang.exists_window_poly`: functions of the weight on a window of
  width `D` are `𝔽₂`-polynomials of total degree at most `D`.

## References

* [L. Chen, A. Tal, Y. Wang, *ECCC TR26-039*, Lemma 5.1][ChenTalWang2026]
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.ChenTalWang

open Finset MvPolynomial Cslib.BitString

variable {m : ℕ}

/-- Number of ones of `x` on the coordinate set `L`. -/
def weightOn (L : Finset (Fin m)) (x : BitString m) : ℕ := #{i ∈ L | x i = true}

/-- Elementary symmetric polynomial of degree `j` in the variables of `L`. -/
noncomputable def esymmOn (L : Finset (Fin m)) (j : ℕ) : MvPolynomial (Fin m) (ZMod 2) :=
  ∑ S ∈ L.powersetCard j, ∏ i ∈ S, X i

theorem totalDegree_esymmOn_le (L : Finset (Fin m)) (j : ℕ) : (esymmOn L j).totalDegree ≤ j := by
  unfold esymmOn
  total_degree
  exact (mem_powersetCard.1 ‹_›).2.le

theorem eval_esymmOn (L : Finset (Fin m)) (j : ℕ) (x : BitString m) :
    eval (fun i => bitVal (ZMod 2) (x i)) (esymmOn L j) = ((weightOn L x).choose j : ZMod 2) := by
  classical
  unfold esymmOn weightOn
  simp only [map_sum, map_prod, eval_X]
  rw [← card_powersetCard, Finset.cast_card]
  rw [← sum_filter_add_sum_filter_not (L.powersetCard j) (fun S => S ⊆ {i ∈ L | x i = true})]
  have h0 : ∑ S ∈ (L.powersetCard j).filter (fun S => ¬ S ⊆ {i ∈ L | x i = true}),
      ∏ i ∈ S, bitVal (ZMod 2) (x i) = 0 := by
    refine sum_eq_zero fun S hS => ?_
    obtain ⟨hS1, hS2⟩ := mem_filter.1 hS
    have hSL := (mem_powersetCard.1 hS1).1
    obtain ⟨i, hi, hni⟩ := not_subset.1 hS2
    have hxi : x i ≠ true := fun h => hni (mem_filter.2 ⟨hSL hi, h⟩)
    exact prod_eq_zero hi (by simp [bitVal, hxi])
  have h1 : (L.powersetCard j).filter (fun S => S ⊆ {i ∈ L | x i = true})
      = ({i ∈ L | x i = true}).powersetCard j := by
    ext S
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h', h⟩
    · rintro ⟨h', h⟩; exact ⟨⟨h'.trans (filter_subset _ _), h⟩, h'⟩
  rw [h0, add_zero, h1]
  refine sum_congr rfl fun S hS => ?_
  have hS' := (mem_powersetCard.1 hS).1
  exact prod_eq_one fun i hi => by simp [bitVal, (mem_filter.1 (hS' hi)).2]

/-- The binomial matrix `C(a + u, j)` on a window of width `D`. -/
private noncomputable def binomMat (a D : ℕ) : Matrix (Fin (D + 1)) (Fin (D + 1)) (ZMod 2) :=
  fun u j => ((a + u).choose j : ZMod 2)

private theorem binomMat_eq_mul (a D : ℕ) :
    binomMat a D = (Matrix.of fun (u i : Fin (D + 1)) => ((u : ℕ).choose i : ZMod 2)) *
      Matrix.of fun (i j : Fin (D + 1)) =>
        if (i : ℕ) ≤ j then (a.choose (j - i) : ZMod 2) else 0 := by
  ext u j
  simp only [binomMat, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_zero]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i ≤ (j : ℕ) then
      ((u : ℕ).choose i : ZMod 2) * (a.choose (j - i) : ZMod 2) else 0), ← sum_filter]
  have hf : (range (D + 1)).filter (· ≤ (j : ℕ)) = range (j + 1) := by
    ext k; simp only [mem_filter, mem_range]; omega
  rw [hf, add_comm a, Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  rfl

private theorem binomMat_det (a D : ℕ) : IsUnit (binomMat a D).det := by
  rw [binomMat_eq_mul, Matrix.det_mul,
    Matrix.det_of_isLowerTriangular _ (fun i j (h : i < j) => by
      simp [Nat.choose_eq_zero_of_lt (show (i : ℕ) < j from h)]),
    Matrix.det_of_isUpperTriangular (fun i j (h : j < i) => by
      simp only [Matrix.of_apply, not_le.2 (Fin.lt_def.1 h), ite_false])]
  simp

/-- **Window lemma.** On the window `a ≤ weightOn L x ≤ a + D`, every function of the weight is an
`𝔽₂`-polynomial of total degree at most `D`. -/
theorem exists_window_poly (L : Finset (Fin m)) (g : ℕ → ZMod 2) (a D : ℕ) :
    ∃ p : MvPolynomial (Fin m) (ZMod 2), p.totalDegree ≤ D ∧ ∀ x : BitString m,
      a ≤ weightOn L x → weightOn L x ≤ a + D →
        eval (fun i => bitVal (ZMod 2) (x i)) p = g (weightOn L x) := by
  set M := binomMat a D
  set v : Fin (D + 1) → ZMod 2 := fun u => g (a + u)
  set c := Matrix.mulVec M⁻¹ v
  have hc : Matrix.mulVec M c = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (binomMat_det a D), Matrix.one_mulVec]
  refine ⟨∑ j : Fin (D + 1), C (c j) * esymmOn L j, ?_, ?_⟩
  · total_degree [totalDegree_esymmOn_le]
  · intro x h1 h2
    have hu : weightOn L x - a < D + 1 := by omega
    have := congrFun hc ⟨weightOn L x - a, hu⟩
    simp only [Matrix.mulVec, dotProduct, M, binomMat, v] at this
    rw [show a + (weightOn L x - a) = weightOn L x by omega] at this
    simp only [map_sum, map_mul, eval_C, eval_esymmOn]
    rw [← this]
    exact sum_congr rfl fun j _ => mul_comm _ _

end Cslib.Circuits.Boolean.ChenTalWang
