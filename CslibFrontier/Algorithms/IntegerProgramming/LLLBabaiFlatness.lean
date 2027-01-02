/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LatticeReduction.LLL
public import CslibFrontier.Algorithms.LatticeReduction.NearestPlane
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
public import CslibFrontier.Foundations.Analysis.Lattice.Minimum
public import Mathlib.Tactic.Matrix.OfLists

import CslibFrontier.Algorithms.LatticeReduction.LLLPolyTime
import CslibFrontier.Computability.Circuit.Rational.Runtime.Determinant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Int.DotProduct
import CslibFrontier.Computability.PolyTime.Rat.DotProduct
import CslibFrontier.Foundations.Analysis.InnerProductSpace.LeastSquares
import CslibFrontier.Foundations.Analysis.Lattice.Dual
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Probability.Gaussian.CoveringTransference
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Rational-target Babai rounding, LLL-Babai flatness dichotomy, and Banaszczyk flatness

Constructive LLL-Babai branching and flatness results for fixed-dimension ILP ([Schrijver1986],
Section 18.4, [Babai1986], [Banaszczyk1993], Theorem 2.2): `babaiRatTarget` (exact rational
nearest-plane rounding via `ratSolve` normal equations), `lllBabaiBranch` and
`lllBabaiBranch_dichotomy` (Lenstra's `2^{O(p^2)}` flatness dichotomy, linear bit-length growth,
and polytime), and `banaszczyk_ellipsoid_flatness` atop `minimum_mul_coveringRadius_dual_le`.

## References

* Builds directly on `Cslib.ForMathlib.ZLattice.minimum_mul_coveringRadius_dual_le` and
  `Cslib.ForMathlib.ZLattice.infDist_le_coveringRadius` by Abdulrahman Diaa in
  `CslibFrontier/Foundations/Probability/Gaussian/CoveringTransference.lean` and
  `CslibFrontier/Foundations/Analysis/Lattice/CoveringRadius.lean`
  (`https://github.com/cslib-community/cslib-frontier`, commit
  `afb58dcd35c298e971644d18891793a2574ce1ad`, Apache-2.0), as well as the `gramSchmidtProj`
  integration in `CslibFrontier/Algorithms/LatticeReduction/NearestPlane.lean`
  (commit `c0c1fc4d227a1a83bb9efb720f1188b9a596cea4`, Apache-2.0).
* Reuses `lllIntTableCols`, `IsReduced.norm_sq_gramSchmidt_chain`, `IsNearestPlane`,
  `ratToEuclidean`, `ZLattice.dualSubmodule_span_matrix_cols`, `ratSolve`, `ratMatrixInvViaSolve`,
  `rowDenomProd`, and `RowTable` encodings by Samuel Schlesinger (`LLLPolyTime.lean` commit
  `8562f1b798fe8434e3b922b363756270805093ad`, `Reduced.lean` commit
  `b708de3f5971d010271e5e7f8e562b4a2539e527`, `NearestPlane.lean` introduced in commit
  `de8c0f8c0d8782849a361a68b769b3f1ce61b17c` and renamed in
  `83901892d01d3a0deeb2815db6659d2b56f505a1`, `Dual.lean` commit
  `d63a66a98c18b5edcc1ce4ab3b0ffe707b2a69fe`, `BareissElimination.lean` and
  `CslibFrontier/Computability/PolyTime/LinearAlgebra/RationalElimination.lean` commit
  `fe8032b0d16ec1c784ce39dd8a3bcc5ba13b2022`, Apache-2.0; `Dual.lean` later extended by Phillipp
  Schoppmann in `2ac00ccd4a5346f65b6b4482d18b7c99b3e73d6e`).
* Reuses `ZLattice.minimum`, `ZLattice.minimum_pos`, and `ZLattice.exists_norm_eq_minimum` by Karn
  Seth (`CslibFrontier/Foundations/Analysis/Lattice/Minimum.lean`, commit
  `0ef58710332415fc6cec5f6f96f57956cb976a29`, Apache-2.0; refactored by Samuel Schlesinger in
  `866c7a39a54c5c32dbddc7ff0e71eaf0afb70314`), rational list sums by Edward Lockhart
  (`CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Rat/Sum.lean`, commit
  `16a275d9b6dca099ce7a0e928addb0f37d2b719d`, Apache-2.0), `Mathlib.Tactic.Matrix.ofLists`,
  `detRows` (OpenAI, Samuel Schlesinger, Karn Seth), rational multi-tape arithmetic (Christian
  Reitwiessner, Samuel Schlesinger), `RowTable` (OpenAI, Samuel Schlesinger, Karn Seth, Anton
  Kovsharov), `Cslib.ForMathlib.Matrix.gram_mulVec_eq_iff`
  (`CslibFrontier/Foundations/Analysis/InnerProductSpace/LeastSquares.lean`, commit
  `cd6fc2017e67a9c597dfee5df38a8642264116b0`, Apache-2.0) and signed-binary lengths (Brandon Weeks),
  and polynomial growth automation (Erik Demaine, Christian Reitwiessner, Samuel Schlesinger).
* [A. Schrijver, *Theory of Linear and Integer Programming*][Schrijver1986], Section 18.4,
  [L. Babai, *On Lovász' lattice reduction and the nearest lattice point problem*][Babai1986],
  [W. Banaszczyk, *New Bounds in Some Transference Theorems in the Geometry of
  Numbers*][Banaszczyk1993], Theorem 2.2, [O. Regev, *Lattices in Computer Science*][Regev2004].
-/

public section

namespace Cslib.Algorithms.IntegerProgramming

open Cslib Cslib.Algorithms.LatticeReduction Cslib.LinearAlgebra InnerProductSpace Matrix
open Mathlib.Tactic.Matrix Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped Cslib.LinearAlgebra.IntTable Cslib.LinearAlgebra.RatTable Matrix RealInnerProductSpace

attribute [local irreducible] encRat encIntBin encNat encUnary IntTable.enc RatTable.enc

/-! ### Part 0: Column-vector bridge and Lenstra half-width -/

/-- Column vectors of an integer matrix `B : Matrix (Fin d) (Fin d) ℤ` in `ℝᵈ`. -/
@[expose] noncomputable def realCols {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) :
    Fin d → EuclideanSpace ℝ (Fin d) :=
  fun j => WithLp.toLp 2 fun i => (B i j : ℝ)

/-- Coordinate projection of `realCols B j`. -/
@[simp, scoped grind =] theorem realCols_apply {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ)
    (j i : Fin d) : realCols B j i = (B i j : ℝ) := rfl

/-- Lenstra's LLL-Babai branching half-width `W(d) = 3 * d^2 * (d + 1) * 2^((d + 1) / 2)`. -/
@[expose] def lenstraHalfWidth (d : ℕ) : ℕ :=
  3 * d ^ 2 * (d + 1) * 2 ^ ((d + 1) / 2)

/-- `lenstraHalfWidth d` is positive for every `d > 0`. -/
theorem lenstraHalfWidth_pos {d : ℕ} (hd : 0 < d) : 0 < lenstraHalfWidth d := by
  unfold lenstraHalfWidth
  positivity

scoped grind_pattern lenstraHalfWidth_pos => lenstraHalfWidth d

/-! ### Shared linear-algebra, determinant, and Cramer helpers -/

private theorem tabulate_eq_ofMatrix {α : Type*} [Zero α] {m n : ℕ} (f : ℕ → ℕ → α)
    (M : Matrix (Fin m) (Fin n) α) (h : ∀ (i : Fin m) (j : Fin n), f i.val j.val = M i j) :
    RowTable.tabulate m n f = RowTable.ofMatrix M :=
  RowTable.eq_of_wellFormed_of_entry_eq (RowTable.wellFormed_tabulate m n f)
    (RowTable.wellFormed_ofMatrix M) rfl rfl fun r hr c hc =>
      (RowTable.entry_tabulate_of_lt f (hr : r < m) (hc : c < n)).trans
        ((h ⟨r, hr⟩ ⟨c, hc⟩).trans (RowTable.entry_ofMatrix_of_lt M (hr : r < m) (hc : c < n)).symm)

private theorem abs_rat_le_natAbs_num (q : ℚ) : |(q : ℝ)| ≤ (q.num.natAbs : ℝ) := by
  rw [Rat.cast_def, abs_div, abs_of_pos (Nat.cast_pos (α := ℝ).mpr q.pos)]
  exact (div_le_self (abs_nonneg _) (by exact_mod_cast q.pos)).trans_eq
    (by rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast])

private theorem abs_rat_le_two_pow {q : ℚ} {b : ℕ} (hq : q.num.natAbs.size ≤ b) :
    |(q : ℝ)| ≤ (2 : ℝ) ^ b := (abs_rat_le_natAbs_num q).trans <| by
  exact_mod_cast ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by omega) hq)).le

private theorem mul_factorial_lt_two_pow (d : ℕ) : d * d.factorial < 2 ^ ((d + 1) * d.size) :=
  ((Nat.mul_le_mul_left d (Nat.factorial_le_pow d)).trans_eq (pow_succ' d d).symm).trans_lt <|
    (Nat.pow_lt_pow_left (Nat.lt_size_self d) (Nat.succ_ne_zero d)).trans_eq (by
      rw [← pow_mul, mul_comm])

private theorem linearIndependent_realCols_of_det {d : ℕ} {B : Matrix (Fin d) (Fin d) ℤ}
    (hB : B.det ≠ 0) : LinearIndependent ℝ (realCols B) :=
  Fintype.linearIndependent_iff.2 fun c hc => by
  have hmv : B.map (Int.cast : ℤ → ℝ) *ᵥ c = 0 := funext fun i => by
    simpa [WithLp.ofLp_sum, Finset.sum_apply, Matrix.mulVec, dotProduct, mul_comm] using
      congrArg (fun v : EuclideanSpace ℝ (Fin d) => v i) hc
  have h0 := congrArg ((B.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ ·) hmv
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
      (((Int.castRingHom ℝ).map_det B).symm ▸ Int.cast_ne_zero.mpr hB)),
    Matrix.one_mulVec, Matrix.mulVec_zero] at h0
  exact congrFun h0

private theorem span_realCols_eq_top {d : ℕ} {B : Matrix (Fin d) (Fin d) ℤ} (hB : B.det ≠ 0) :
    Submodule.span ℝ (Set.range (realCols B)) = ⊤ := Submodule.eq_top_of_finrank_eq <| by
  rw [finrank_span_eq_card (linearIndependent_realCols_of_det hB), Fintype.card_fin,
    finrank_euclideanSpace_fin]

private theorem intToEuclidean_mulVec {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) (e : Fin d → ℤ) :
    intToEuclidean (B *ᵥ e) = ∑ j : Fin d, e j • realCols B j := PiLp.ext fun i => by
  simp [intToEuclidean_eq_ratToEuclidean, WithLp.ofLp_sum, Finset.sum_apply, Matrix.mulVec,
    dotProduct, mul_comm]

private theorem abs_det_le_fact_mul_pow {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ} {M : ℕ}
    (hA : ∀ i j : Fin d, (A i j).natAbs ≤ M) : A.det.natAbs ≤ d.factorial * M ^ d := by
  refine Int.ofNat_le.1 (Int.abs_eq_natAbs A.det ▸ Matrix.det_apply A ▸
    (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum (g := fun _ => ((M ^ d : ℕ) : ℤ))
      fun σ _ => (show |Equiv.Perm.sign σ • ∏ i : Fin d, A (σ i) i| = ∏ i : Fin d, |A (σ i) i| by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
          simp [h, Units.smul_def, Finset.abs_prod]) ▸
      (Finset.prod_le_prod₀ (g := fun _ => (M : ℤ)) (fun _ _ => abs_nonneg _) fun i _ =>
        Int.abs_eq_natAbs _ ▸ Int.ofNat_le.2 (hA (σ i) i)).trans_eq (by simp)).trans_eq
    (by simp [Fintype.card_perm]))

private theorem cramer_vec_size_le {d bX by_ : ℕ}
    {X : Matrix (Fin d) (Fin d) ℤ} {y z : Fin d → ℤ} (hX : X.det ≠ 0) (hXy : y = X *ᵥ z)
    (hbX : ∀ r c, (X r c).natAbs ≤ 2 ^ bX) (hby : ∀ r, (y r).natAbs ≤ 2 ^ by_) (r : Fin d) :
    (z r).natAbs.size ≤ d * bX + by_ + (d + 1) * d.size + 1 := by
  have hZ : X.det * z r = (X.adjugate *ᵥ y) r := (congrFun (by
    rw [hXy, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] :
      X.adjugate *ᵥ y = X.det • z) r).symm
  have hadj (k : Fin d) : (X.adjugate r k * y k).natAbs ≤ d.factorial * (2 ^ bX) ^ d * 2 ^ by_ :=
    Int.natAbs_mul _ _ ▸ Nat.mul_le_mul (Matrix.adjugate_apply X r k ▸
      abs_det_le_fact_mul_pow fun i j => by
        rcases eq_or_ne i k with rfl | hi
        · by_cases hj : j = r <;> simp [Matrix.updateRow_self, hj, Nat.one_le_two_pow]
        · simp [Matrix.updateRow_ne hi, hbX i j]) (hby k)
  have hle : (z r).natAbs ≤ d * (d.factorial * (2 ^ bX) ^ d * 2 ^ by_) :=
    ((Nat.le_mul_of_pos_left _ (Int.natAbs_pos.2 hX)).trans_eq (by rw [← Int.natAbs_mul, hZ])).trans
      ((Int.ofNat_le.1 <| by
        simpa only [Matrix.mulVec, dotProduct, Int.natCast_natAbs, Nat.cast_sum] using
          Finset.abs_sum_le_sum_abs (fun k : Fin d => X.adjugate r k * y k) Finset.univ).trans
        ((Finset.sum_le_sum fun k _ => hadj k).trans_eq (by simp)))
  refine Nat.size_le.2 (hle.trans_lt <| (show d * (d.factorial * (2 ^ bX) ^ d * 2 ^ by_) =
      (d * d.factorial) * 2 ^ (d * bX + by_) by
    rw [← pow_mul, mul_comm bX, pow_add]
    ring) ▸ (Nat.mul_lt_mul_of_pos_right (mul_factorial_lt_two_pow d) (by positivity)).trans <| by
    rw [← pow_add]
    exact Nat.pow_lt_pow_right (by omega) (by omega))

/-! ### Part 1: Rational-target Babai nearest-plane rounding -/

private def intTableNonsing (B : IntTable) : Bool :=
  decide (B.numRows = B.numCols) && decide (B.rows.length = B.numRows) &&
    B.rows.all (fun row => decide (row.length = B.numCols)) &&
    !decide (Cslib.Circuits.Rational.detRows B.rows = 0)

private def colInt (B : IntTable) (j : ℕ) : List ℤ :=
  (List.range B.numRows).map fun i => B.entry i j

private def babaiCoeff (B : IntTable) (r : List ℚ) (k : ℕ) : ℚ :=
  let d := B.numRows
  let G : RatTable := RowTable.tabulate (k + 1) (k + 1) fun u w =>
    (ListMatrix.dotProduct (α := ℤ) d (colInt B u) (colInt B w) : ℚ)
  let rhs : List ℚ := (List.range (k + 1)).map fun u =>
    ListMatrix.dotProduct d ((colInt B u).map (Int.cast : ℤ → ℚ)) r
  ((ratSolve ⟨G, rhs⟩).solution.getD []).getD k 0

private def babaiRem (B : IntTable) (t : List ℚ) (e : List ℤ) : List ℚ :=
  let s := e.length
  (List.range B.numRows).map fun i =>
    t.getD i 0 - ((List.range s).map fun l =>
      (e.getD l 0 : ℚ) * (B.entry i (B.numCols - s + l) : ℚ)).sum

private def babaiStep (B : IntTable) (t : List ℚ) (e : List ℤ) (k : ℕ) : List ℤ :=
  round (babaiCoeff B (babaiRem B t e) k) :: e

/-- Polynomial-time rational-target Babai nearest-plane rounding on the columns of a square
nonsingular integer table `B`: returns `e : List ℤ` of length `B.numCols` such that `B *ᵥ e`
satisfies `IsNearestPlane` for target `t`, or `List.replicate B.numCols 0` if invalid/singular. -/
def babaiRatTarget (B : IntTable) (t : List ℚ) : List ℤ :=
  if intTableNonsing B then ((List.range B.numCols).reverse).foldl (babaiStep B t) []
  else List.replicate B.numCols 0

private theorem length_foldl_babaiStep (B : IntTable) (t : List ℚ) (ks : List ℕ) :
    ∀ (e : List ℤ), (ks.foldl (babaiStep B t) e).length = e.length + ks.length :=
  ks.recOn (fun _ => (Nat.add_zero _).symm) fun _ _ ih e => by
    simp only [List.foldl_cons, ih, babaiStep, List.length_cons]
    omega

/-- `babaiRatTarget B t` unconditionally returns a list of length `B.numCols`. -/
@[simp, scoped grind =] theorem length_babaiRatTarget (B : IntTable) (t : List ℚ) :
    (babaiRatTarget B t).length = B.numCols := by
  unfold babaiRatTarget
  split_ifs
  exacts [(length_foldl_babaiStep B t _ []).trans (by simp), by simp]

private theorem intTableNonsing_iff (B : IntTable) : intTableNonsing B = true ↔
    B.numRows = B.numCols ∧ B.WellFormed ∧ Cslib.Circuits.Rational.detRows B.rows ≠ 0 := by
  simp only [intTableNonsing, RowTable.WellFormed, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true]
  tauto

private theorem intTableNonsing_ofMatrix {d : ℕ} {B : Matrix (Fin d) (Fin d) ℤ} :
    intTableNonsing (RowTable.ofMatrix B) = true ↔ B.det ≠ 0 := by
  rw [intTableNonsing_iff]
  have hdet := Cslib.Circuits.Rational.detRows_eq_det_of_rowEntry B
    (RowTable.wellFormed_ofMatrix B).1 fun i j => RowTable.entry_ofMatrix_of_lt B i.isLt j.isLt
  simp [RowTable.wellFormed_ofMatrix B, hdet]

/-- Fallback value of `babaiRatTarget` on singular integer matrices. -/
theorem babaiRatTarget_of_singular {d : ℕ} {B : Matrix (Fin d) (Fin d) ℤ} (hB : B.det = 0)
    (t : List ℚ) : babaiRatTarget (RowTable.ofMatrix B) t = List.replicate d 0 := by
  simp [babaiRatTarget, Bool.eq_false_iff.2 fun h => (intTableNonsing_ofMatrix.1 h) hB]

private theorem babaiCoeff_spec {d : ℕ} {B : Matrix (Fin d) (Fin d) ℤ} (hB : B.det ≠ 0)
    (r : List ℚ) (k : Fin d) :
    ⟪gramSchmidt ℝ (realCols B) k, ratToEuclidean fun i : Fin d => r.getD i.val 0⟫ =
      (babaiCoeff (RowTable.ofMatrix B) r k.val : ℝ) * ‖gramSchmidt ℝ (realCols B) k‖ ^ 2 := by
  have hlt (u : Fin (k.val + 1)) : u.val < d := Nat.lt_of_lt_of_le u.isLt k.isLt
  let bSub (u : Fin (k.val + 1)) := realCols B ⟨u.val, hlt u⟩
  let rE := ratToEuclidean fun i : Fin d => r.getD i.val 0
  let cB := colInt (RowTable.ofMatrix B)
  let G : Matrix (Fin (k.val + 1)) (Fin (k.val + 1)) ℚ :=
    Matrix.of fun u w => (ListMatrix.dotProduct (α := ℤ) d (cB u.val) (cB w.val) : ℚ)
  let rhs := (List.range (k.val + 1)).map fun u => ListMatrix.dotProduct d ((cB u).map Int.cast) r
  have hGR : (Rat.castHom ℝ).mapMatrix G = Matrix.gram ℝ bSub := Matrix.ext fun u w => by
    simp [G, bSub, cB, colInt, Matrix.gram_apply, PiLp.inner_apply, ListMatrix.dotProduct_eq,
      dotProduct, ofList_apply, RowTable.entry_ofMatrix_of_lt B _ (hlt _), mul_comm]
  have hGdet : G.det ≠ 0 := fun h0 => ((Finset.prod_pos fun u _ => pow_pos (norm_pos_iff.2
    (gramSchmidt_ne_zero u ((linearIndependent_realCols_of_det hB).comp (fun u : Fin (k.val + 1) =>
      ⟨u.val, hlt u⟩) fun _ _ h => Fin.ext (by simpa using h)))) 2).trans_eq
    (det_gram_eq_prod_norm_gramSchmidt_sq (𝕜 := ℝ) bSub).symm).ne' <| by
      rw [← hGR, ← (Rat.castHom ℝ).map_det G, h0, map_zero]
  let x := G⁻¹ *ᵥ fun u : Fin (k.val + 1) => rhs.getD u.val 0
  have hGx : G *ᵥ x = fun u => rhs.getD u.val 0 := (Matrix.mulVec_mulVec _ G G⁻¹).trans
    (Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hGdet) ▸ Matrix.one_mulVec _)
  have hsys : Matrix.gram ℝ bSub *ᵥ (fun u => (x u : ℝ)) = fun u => ⟪bSub u, rE⟫ := funext fun u =>
    hGR ▸ (by simpa [rhs, cB, colInt, bSub, rE, ListMatrix.dotProduct_eq, ofList_apply,
      Matrix.mulVec, dotProduct, PiLp.inner_apply, List.getD_eq_getElem?_getD, u.isLt,
      RowTable.entry_ofMatrix_of_lt B _ (hlt u), mul_comm] using
      congrArg (Rat.cast : ℚ → ℝ) (congrFun hGx u))
  have hortho : ⟪gramSchmidt ℝ (realCols B) k, rE - ∑ u, (x u : ℝ) • bSub u⟫ = 0 :=
    real_inner_comm (gramSchmidt ℝ (realCols B) k) _ ▸ LinearMap.mem_ker.1
      ((Submodule.span_le (p := LinearMap.ker (innerₗ (EuclideanSpace ℝ (Fin d))
        (rE - ∑ u, (x u : ℝ) • bSub u)))).2 (Set.image_subset_iff.2 fun j hj => by
        simpa only [Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, innerₗ_apply_apply, bSub,
          real_inner_comm] using ((Cslib.ForMathlib.Matrix.gram_mulVec_eq_iff (y := rE)).1 hsys)
          ⟨j.val, Nat.lt_succ_of_le hj⟩) (gramSchmidt_mem_span (𝕜 := ℝ) (realCols B) le_rfl))
  rw [inner_sub_right, sub_eq_zero, inner_sum, Finset.sum_eq_single_of_mem
    ⟨k.val, Nat.lt_succ_self _⟩ (Finset.mem_univ _) fun u _ hu => by simp [bSub, inner_smul_right,
      gramSchmidt_inv_triangular ℝ (realCols B) (show (⟨u.val, hlt u⟩ : Fin d) < k from
        Fin.lt_def.2 (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 u.isLt) fun h => hu (Fin.ext h)))]]
    at hortho
  dsimp only [babaiCoeff, RowTable.numRows_ofMatrix]
  rw [tabulate_eq_ofMatrix _ G fun _ _ => rfl, ratSolve_ofMatrix_eq_inv_mulVec G hGdet,
    Option.getD_some, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  simpa [x, rhs, bSub, rE, inner_smul_right, inner_gramSchmidt_self_right] using hortho

private theorem babaiFoldl_ortho {d : ℕ} {B : Matrix (Fin d) (Fin d) ℤ} (hB : B.det ≠ 0)
    (t : List ℚ) : ∀ s ≤ d, ∀ j : Fin d, d - s ≤ j.val →
      |⟪gramSchmidt ℝ (realCols B) j, ratToEuclidean fun i => (babaiRem (RowTable.ofMatrix B) t
        (((List.range d).reverse.take s).foldl (babaiStep (RowTable.ofMatrix B) t) [])).getD
          i.val 0⟫| ≤ ‖gramSchmidt ℝ (realCols B) j‖ ^ 2 / 2 :=
  fun s => s.recOn (fun _ j hj => (Nat.not_lt.2 ((Nat.sub_zero d).symm.trans_le hj) j.isLt).elim)
    fun s ih hs j hj => by
      set e := ((List.range d).reverse.take s).foldl (babaiStep (RowTable.ofMatrix B) t) []
      let kk : Fin d := ⟨d - 1 - s, by omega⟩
      let q := babaiCoeff (RowTable.ofMatrix B) (babaiRem (RowTable.ofMatrix B) t e) kk.val
      have he : e.length = s :=
        (length_foldl_babaiStep _ _ _ []).trans (by simp [Nat.min_eq_left (Nat.le_of_succ_le hs)])
      have hstep : ratToEuclidean (fun i : Fin d => (babaiRem (RowTable.ofMatrix B) t
          (round q :: e)).getD i.val 0) = ratToEuclidean (fun i : Fin d =>
            (babaiRem (RowTable.ofMatrix B) t e).getD i.val 0) - (round q : ℝ) • realCols B kk :=
        PiLp.ext fun i => by
          simp [babaiRem, he, List.range_succ_eq_map, List.getD_eq_getElem?_getD, i.isLt, kk,
            Function.comp_def, show d - (s + 1) = d - 1 - s by omega, show ∀ l, d - 1 - s + l.succ
              = d - s + l from fun _ => by omega, RowTable.entry_ofMatrix_of_lt B i.isLt
              (by omega : d - 1 - s < d)]
          ring
      rw [List.take_succ_eq_append_getElem (by simpa using hs), List.foldl_append, List.foldl_cons,
        List.foldl_nil, show (List.range d).reverse[s]'(by simpa using hs) = kk.val by simp [kk],
        babaiStep, hstep, inner_sub_right, inner_smul_right]
      rcases Nat.eq_or_lt_of_le (show d - 1 - s ≤ j.val by omega) with hjk | hjk
      · rw [show j = kk from Fin.ext hjk.symm, inner_gramSchmidt_self_right,
          RCLike.ofReal_real_eq_id, id_eq, babaiCoeff_spec hB _ kk, ← sub_mul, abs_mul,
          abs_of_nonneg (sq_nonneg ‖gramSchmidt ℝ (realCols B) kk‖)]
        nlinarith [show |(q : ℝ) - (round q : ℝ)| ≤ 1 / 2 by
          simpa [Rat.round_cast] using abs_sub_round (q : ℝ)]
      · rw [gramSchmidt_inv_triangular ℝ (realCols B) (Fin.mk_lt_mk.2 hjk), mul_zero, sub_zero]
        exact ih (Nat.le_of_succ_le hs) j (by omega)

/-- **Babai nearest-plane correctness for rational targets:** on every nonsingular square integer
matrix `B`, `babaiRatTarget (RowTable.ofMatrix B) t` outputs `e` with
`IsNearestPlane (realCols B) (ratToEuclidean t) (intToEuclidean (B *ᵥ e))`. -/
theorem babaiRatTarget_isNearestPlane {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) (hB : B.det ≠ 0)
    (t : List ℚ) : IsNearestPlane (realCols B) (ratToEuclidean fun i : Fin d => t.getD i.val 0)
      (intToEuclidean (B *ᵥ fun j : Fin d =>
        (babaiRatTarget (RowTable.ofMatrix B) t).getD j.val 0)) := by
  simp only [babaiRatTarget, intTableNonsing_ofMatrix.2 hB, ↓reduceIte, RowTable.numCols_ofMatrix]
  refine ⟨intToEuclidean_mulVec B _ ▸ Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), fun j => ?_⟩
  have h := (List.take_of_length_le (by simp : (List.range d).reverse.length ≤ d) ▸
    babaiFoldl_ortho hB t d le_rfl) j (by omega)
  set e := (List.range d).reverse.foldl (babaiStep (RowTable.ofMatrix B) t) []
  have hlen : e.length = d := (length_foldl_babaiStep _ _ _ []).trans (by simp)
  exact h.trans_eq' (congrArg (fun v => |⟪gramSchmidt ℝ (realCols B) j, v⟫|) <| PiLp.ext fun i => by
    simp [babaiRem, hlen, intToEuclidean_eq_ratToEuclidean, Matrix.mulVec, dotProduct,
      List.getD_eq_getElem?_getD, List.sum_map_range, mul_comm])

/-- **Babai linear-in-bit-length coefficient bound:** for fixed `d`, output coefficient bit-lengths
grow linearly in the basis bit-length `bB` and target exponent `bt`. -/
theorem babaiRatTarget_entry_size_le {d bB bt : ℕ} {B : Matrix (Fin d) (Fin d) ℤ}
    (hBsz : ∀ i j : Fin d, (B i j).natAbs.size ≤ bB) {t : List ℚ}
    (ht : ∀ i : Fin d, |(t.getD i.val 0 : ℝ)| ≤ (2 : ℝ) ^ bt) (j : ℕ) :
    ((babaiRatTarget (RowTable.ofMatrix B) t).getD j 0).natAbs.size ≤
      (d + 1) * bB + bt + (d + 2) * d.size + 2 := by
  by_cases hB : B.det = 0
  · rw [babaiRatTarget_of_singular hB]
    by_cases hj : j < d <;> simp [List.getD_eq_getElem?_getD, hj]
  by_cases hj : j < d
  · let e : Fin d → ℤ := fun l => (babaiRatTarget (RowTable.ofMatrix B) t).getD l.val 0
    have hBle (r c : Fin d) : (B r c).natAbs ≤ 2 ^ bB :=
      ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by omega) (hBsz r c))).le
    set err := (ratToEuclidean fun i : Fin d => t.getD i.val 0) - intToEuclidean (B *ᵥ e)
    have herr : ‖err‖ ≤ (d : ℝ) * (2 : ℝ) ^ bB := by
      have hsq : ‖err‖ ^ 2 ≤ ((d : ℝ) * (2 : ℝ) ^ bB) ^ 2 := by
        nth_rw 1 [← gramSchmidtProj_eq_self_of_mem_span (f := realCols B) (w := err)
          (span_realCols_eq_top hB ▸ Submodule.mem_top)]
        rw [norm_sq_gramSchmidtProj, mul_pow]
        refine (Finset.sum_le_sum (g := fun _ => (d : ℝ) * ((2 : ℝ) ^ bB) ^ 2) fun k _ =>
          ((div_le_iff₀ (pow_pos (norm_pos_iff.2 (gramSchmidt_ne_zero k
            (linearIndependent_realCols_of_det hB))) 2)).2 (sq_abs ⟪gramSchmidt ℝ (realCols B) k,
              err⟫ ▸ by nlinarith [(babaiRatTarget_isNearestPlane B hB t).abs_inner_le k,
                abs_nonneg ⟪gramSchmidt ℝ (realCols B) k, err⟫])).trans
            ((pow_le_pow_left₀ (norm_nonneg _) (norm_gramSchmidt_le ℝ (realCols B) k) 2).trans <|
              EuclideanSpace.norm_sq_eq (realCols B k) ▸ (Finset.sum_le_sum (g := fun _ =>
                ((2 : ℝ) ^ bB) ^ 2) fun i _ => by
                  rw [realCols_apply, Real.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs,
                    Int.cast_natCast]
                  exact_mod_cast Nat.pow_le_pow_left (hBle i k) 2).trans_eq (by simp))).trans_eq
          (by simp [sq, mul_assoc])
      nlinarith [norm_nonneg err, show (0 : ℝ) ≤ (d : ℝ) * (2 : ℝ) ^ bB by positivity]
    have hBe (i : Fin d) : ((B *ᵥ e) i).natAbs ≤ 2 ^ (bB + bt + d.size + 1) := by
      have hi : |((B *ᵥ e) i : ℝ) - (t.getD i.val 0 : ℝ)| ≤ (d : ℝ) * (2 : ℝ) ^ bB := by
        simpa only [err, PiLp.sub_apply, Real.norm_eq_abs, abs_sub_comm, ratToEuclidean_apply,
          intToEuclidean_eq_ratToEuclidean, Rat.cast_intCast] using
          (PiLp.norm_apply_le err i).trans herr
      exact_mod_cast (show (((B *ᵥ e) i).natAbs : ℝ) ≤ ((2 ^ (bB + bt + d.size + 1) : ℕ) : ℝ) by
        rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, Nat.cast_pow, Nat.cast_ofNat,
          add_assoc (bB + bt), pow_add, pow_succ]
        nlinarith [ht i, sub_add_cancel ((B *ᵥ e) i : ℝ) (t.getD i.val 0 : ℝ) ▸
            abs_add_le (((B *ᵥ e) i : ℝ) - (t.getD i.val 0 : ℝ)) (t.getD i.val 0 : ℝ),
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_add_left bt bB),
          mul_le_mul (show (d : ℝ) ≤ (2 : ℝ) ^ d.size by exact_mod_cast (Nat.lt_size_self d).le)
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_add_right bB bt))
            (by positivity) (by positivity),
          mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := d.size))
            (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (bB + bt))])
    exact (cramer_vec_size_le hB rfl hBle hBe ⟨j, hj⟩).trans (by linarith)
  · exact (List.getD_eq_default _ _ (((length_babaiRatTarget (RowTable.ofMatrix B) t).trans
      (RowTable.numCols_ofMatrix B)).symm ▸ Nat.le_of_not_lt hj)).symm ▸ Nat.zero_le _

/-! #### Polynomial-time certificates for `babaiStep` and `babaiRatTarget` -/

@[local fun_prop]
private theorem computableInPolyTime_intTableNonsing :
    ComputableInPolyTime intTableNonsing IntTable.enc encBool := by
  have _ := Cslib.Circuits.Rational.detRows_polytime
  polytime [intTableNonsing]

@[local fun_prop]
private theorem computableInPolyTime_babaiStep :
    ComputableInPolyTime
      (fun p : ((IntTable × List ℚ) × List ℤ) × ℕ => babaiStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd IntTable.enc (encList encRat)) (encList encIntBin)) encUnary)
      (encList encIntBin) := by
  let encS := encProd (encProd (encProd IntTable.enc (encList encRat)) (encList encIntBin)) encUnary
  have hG : ComputableInPolyTime (fun p : ((IntTable × List ℚ) × List ℤ) × ℕ =>
      RowTable.tabulate (p.2 + 1) (p.2 + 1) fun u w => (ListMatrix.dotProduct (α := ℤ)
        p.1.1.1.numRows (colInt p.1.1.1 u) (colInt p.1.1.1 w) : ℚ)) encS RatTable.enc := by
    polytime [RowTable.tabulate, colInt]
  have hrhs : ComputableInPolyTime (fun p : ((IntTable × List ℚ) × List ℤ) × ℕ =>
      (List.range (p.2 + 1)).map fun u => ListMatrix.dotProduct p.1.1.1.numRows
        ((colInt p.1.1.1 u).map (Int.cast : ℤ → ℚ)) (babaiRem p.1.1.1 p.1.1.2 p.1.2))
      encS (encList encRat) := by polytime [colInt, babaiRem]
  have hc := ComputableInPolyTime.optionGetDWithInput (LinearSolveResult.enc_solution_polyTime
    (ratSolve_computableInPolyTime.comp (LinearSystemInput.enc_mk_polyTime hG hrhs)))
    (ComputableInPolyTime.const [])
  polytime [babaiStep, babaiCoeff]

private theorem length_enc_babaiState {B : IntTable} {t : List ℚ} (hval : intTableNonsing B = true)
    {s : ℕ} (hs : s ≤ B.numCols) :
    let L := (encProd IntTable.enc (encList encRat) (B, t)).length
    (encList encIntBin (((List.range B.numCols).reverse.take s).foldl (babaiStep B t) [])).length ≤
      L * (2 * ((L + 1) * L + L + (L + 2) * L + 3) + 1) := by
  intro L
  obtain ⟨hsq, hwf, _⟩ := (intTableNonsing_iff B).1 hval
  have hBL := length_le_encProd_left IntTable.enc (encList encRat) (B, t)
  have hdL : B.numRows ≤ L := (IntTable.numRows_le_length_enc B).trans hBL
  have hBeq : B = RowTable.ofMatrix (ofLists B.numRows B.numRows B.rows) :=
    RowTable.eq_of_wellFormed_of_entry_eq hwf (RowTable.wellFormed_ofMatrix _) rfl hsq.symm
      fun r hr c hc => by
        rw [RowTable.entry_ofMatrix_of_lt _ hr (hsq ▸ hc), ofLists_apply, ofList_apply]
        rfl
  refine length_encList_le_mul encIntBin ((length_foldl_babaiStep _ _ _ []).trans_le <| by
    simp only [List.length_nil, zero_add, List.length_take, List.length_reverse, List.length_range]
    omega) fun z hz => ?_
  have hmem : ∀ (ks : List ℕ) (acc : List ℤ), z ∈ acc → z ∈ ks.foldl (babaiStep B t) acc :=
    fun ks => ks.recOn (fun _ h => h) fun _ _ ih _ h => ih _ (List.mem_cons_of_mem _ h)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (show z ∈ babaiRatTarget (RowTable.ofMatrix
      (ofLists B.numRows B.numRows B.rows)) t by
    rw [← hBeq, babaiRatTarget]
    simp only [hval, ↓reduceIte]
    exact List.take_append_drop s (List.range B.numCols).reverse ▸ List.foldl_append ▸ hmem _ _ hz)
  have hsz := List.getD_eq_getElem _ 0 hj ▸ babaiRatTarget_entry_size_le
    (B := ofLists B.numRows B.numRows B.rows) (fun i c => by
      simpa only [ofLists_apply, ofList_apply, RowTable.entry] using Nat.size_le.2
        ((IntTable.natAbs_entry_lt_two_pow_enc B i.val c.val).trans_le
          (Nat.pow_le_pow_right (by omega) hBL))) (fun i => (abs_rat_le_natAbs_num _).trans
      (by exact_mod_cast (list_getD_rat_bounds
        (length_le_encProd_right IntTable.enc (encList encRat) (B, t))).1)) j
  rw [length_encIntBin]
  nlinarith [Nat.mul_le_mul_right L (show B.numRows + 1 ≤ L + 1 by omega),
    Nat.mul_le_mul (show B.numRows + 2 ≤ L + 2 by omega) ((Nat.size_le_self B.numRows).trans hdL)]

/-- `babaiRatTarget` is unconditionally computable in deterministic polynomial time. -/
@[fun_prop] theorem computableInPolyTime_babaiRatTarget :
    ComputableInPolyTime (fun p : IntTable × List ℚ => babaiRatTarget p.1 p.2)
      (encProd IntTable.enc (encList encRat)) (encList encIntBin) := by
  let encIn := encProd IntTable.enc (encList encRat)
  have hfold : ComputableInPolyTime (fun p : IntTable × List ℚ =>
      ((List.range (if intTableNonsing p.1 then p.1.numCols else 0)).reverse).foldl
        (babaiStep p.1 p.2) []) encIn (encList encIntBin) :=
    (ComputableInPolyTime.foldlWith_spec (encP := encIn) (encA := encUnary)
      (encB := encList encIntBin) (par := id) (init := fun _ => [])
      (list := fun p => (List.range (if intTableNonsing p.1 then p.1.numCols else 0)).reverse)
      (step := fun p e k => babaiStep p.1 p.2 e k)
      (by fun_prop) (by polytime) (by polytime) computableInPolyTime_babaiStep
      (fun p consumed e => e = consumed.foldl (babaiStep p.1 p.2) []) (fun _ => rfl)
      (fun _ _ _ _ _ hinv => by
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hinv, id_eq])
      (by growth_poly : PolyBounded (fun p => (encIn p).length) (fun p => let L := (encIn p).length
        L * (2 * ((L + 1) * L + L + (L + 2) * L + 3) + 1)))
      (fun p consumed e hpre hinv => by
        rcases hv : intTableNonsing p.1
        · simp only [hv, Bool.false_eq_true, ↓reduceIte, List.range_zero, List.reverse_nil,
            List.prefix_nil] at hpre
          simp [hinv, hpre, encList_nil]
        · simp only [hv, ↓reduceIte] at hpre
          have hlen : consumed.length ≤ p.1.numCols := by simpa using hpre.length_le
          obtain ⟨t, ht⟩ := hpre
          rw [hinv, ← List.take_left (l₁ := consumed) (l₂ := t), ht]
          exact length_enc_babaiState hv hlen)).1
  exact ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.ite
    (computableInPolyTime_intTableNonsing.comp (ComputableInPolyTime.fst IntTable.enc _)) hfold
    (by polytime : ComputableInPolyTime (fun p : IntTable × List ℚ => List.replicate p.1.numCols 0)
      encIn (encList encIntBin))) fun p => congrArg (encList encIntBin) <| by
    by_cases hv : intTableNonsing p.1 = true <;> simp [babaiRatTarget, hv]

/-! ### Part 2: Lenstra's LLL-Babai branching step and sharp `2^{O(p^2)}` dichotomy -/

/-- Output of Lenstra's LLL-Babai branching step on `(origin, M_inv)`. -/
@[ext] structure LLLBabaiBranchResult where
  /-- Unimodular basis-change matrix `U ∈ GL_d(ℤ)` with `B' = B_int * U`. -/
  unimodular : IntTable
  /-- Inverse unimodular matrix `U⁻¹ ∈ GL_d(ℤ)` with `B_int = B' * U⁻¹`. -/
  unimodularInv : IntTable
  /-- Candidate integer point `z = U *ᵥ e ∈ ℤ^d` from Babai nearest-plane rounding. -/
  candidate : List ℤ
  /-- Lower endpoint `k_lo` of the last-coordinate branching interval. -/
  kLo : ℤ
  /-- Upper endpoint `k_hi` of the last-coordinate branching interval. -/
  kHi : ℤ
  deriving DecidableEq, Repr

namespace LLLBabaiBranchResult
/-- Multi-tape binary encoding of `LLLBabaiBranchResult`. -/
enc_structure enc : LLLBabaiBranchResult where
  unimodular : IntTable.enc,
  unimodularInv : IntTable.enc,
  candidate : (encList encIntBin),
  kLo : encIntBin,
  kHi : encIntBin
end LLLBabaiBranchResult

open scoped LLLBabaiBranchResult
attribute [local irreducible] LLLBabaiBranchResult.enc

private def tableDenomProd (M : RatTable) : ℕ :=
  rowDenomProd M.rows.flatten

private def scaleRatTableToInt (M : RatTable) (q : ℕ) : IntTable :=
  RowTable.tabulate M.numRows M.numCols fun i j => (M.entry i j * (q : ℚ)).num

private def intToRatTable (T : IntTable) : RatTable :=
  RowTable.tabulate T.numRows T.numCols fun i j => (T.entry i j : ℚ)

private def ratMulIntTable (A : RatTable) (B : IntTable) : IntTable :=
  RowTable.tabulate A.numRows B.numCols fun i j =>
    (ListMatrix.dotProduct A.numCols (A.rows.getD i [])
      ((List.range B.numRows).map fun r => (B.entry r j : ℚ))).num

private def ratTableSquareNonsing (M : RatTable) : Bool :=
  decide (0 < M.numRows) && decide (M.numRows = M.numCols) &&
    decide (M.rows.length = M.numRows) &&
    M.rows.all (fun row => decide (row.length = M.numCols)) &&
    !decide (Cslib.Circuits.Rational.detRows (scaleRatTableToInt M (tableDenomProd M)).rows = 0)

/-- Lenstra's LLL-Babai branching step on a rational simplex origin `origin` and inverse basis
`M_inv`: clears denominators `q` to `B_int = q * M_inv`, runs `lllIntTableCols`, recovers
unimodular `(U, U⁻¹)` via `ratMatrixInvViaSolve`, runs `babaiRatTarget` on
`q * (M_inv *ᵥ origin + (1/(d+1), ..., 1/(d+1)))`, and returns `(U, U⁻¹, z, kLo, kHi)` centered
at `e_{d-1}` with half-width `lenstraHalfWidth d`. -/
def lllBabaiBranch (origin : List ℚ) (M_inv : RatTable) : LLLBabaiBranchResult :=
  if ratTableSquareNonsing M_inv then
    let d := M_inv.numRows
    let q := tableDenomProd M_inv
    let B_int := scaleRatTableToInt M_inv q
    let B' := lllIntTableCols B_int
    let U := ratMulIntTable (ratMatrixInvViaSolve (intToRatTable B_int)) B'
    let Uinv := ratMulIntTable (ratMatrixInvViaSolve (intToRatTable B')) B_int
    let t_q := (List.range d).map fun i =>
      (q : ℚ) * (ListMatrix.dotProduct d (M_inv.rows.getD i []) origin +
        (1 : ℚ) / ((d + 1 : ℕ) : ℚ))
    let e := babaiRatTarget B' t_q
    let z := (List.range d).map fun i => ListMatrix.dotProduct d (U.rows.getD i []) e
    let center := e.getD (d - 1) 0
    let w : ℤ := (lenstraHalfWidth d : ℤ)
    ⟨U, Uinv, z, center - w, center + w⟩
  else
    ⟨RowTable.tabulate 0 0 fun _ _ => 0, RowTable.tabulate 0 0 fun _ _ => 0, [], 0, 0⟩

/-- Both unimodular tables returned by `lllBabaiBranch` are always `WellFormed`. -/
theorem lllBabaiBranch_wellFormed (origin : List ℚ) (M_inv : RatTable) :
    (lllBabaiBranch origin M_inv).unimodular.WellFormed ∧
      (lllBabaiBranch origin M_inv).unimodularInv.WellFormed := by
  unfold lllBabaiBranch
  split_ifs <;> exact ⟨RowTable.wellFormed_tabulate _ _ _, RowTable.wellFormed_tabulate _ _ _⟩

/-- Fallback value of `lllBabaiBranch` when `M_inv` has zero rows. -/
theorem lllBabaiBranch_of_zero_rows (origin : List ℚ) {M_inv : RatTable} (h0 : M_inv.numRows = 0) :
    lllBabaiBranch origin M_inv =
      ⟨RowTable.tabulate 0 0 fun _ _ => 0, RowTable.tabulate 0 0 fun _ _ => 0, [], 0, 0⟩ := by
  simp [lllBabaiBranch, ratTableSquareNonsing, h0]

private theorem scaleRatTableToInt_eq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℚ) :
    let T := RowTable.ofMatrix M
    let q := tableDenomProd T
    let B := ofLists d d (scaleRatTableToInt T q).rows
    scaleRatTableToInt T q = RowTable.ofMatrix B ∧
      (∀ i j : Fin d, (B i j : ℚ) = (q : ℚ) * M i j) ∧ (B.det : ℚ) = (q : ℚ) ^ d * M.det := by
  intro T q B
  have hB (i j : Fin d) : (B i j : ℚ) = (q : ℚ) * M i j := by
    have hwf := RowTable.wellFormed_ofMatrix M
    have hi : i.val < T.rows.length := hwf.1.symm ▸ i.isLt
    have hj : j.val < T.rows[i.val].length := (hwf.2 _ (List.getElem_mem hi)).symm ▸ j.isLt
    obtain ⟨k, hk⟩ : (T.entry i.val j.val).den ∣ q := (show T.entry i.val j.val =
        T.rows[i.val][j.val] by rw [RowTable.entry, List.getD_eq_getElem _ _ hi,
          List.getD_eq_getElem _ _ hj]) ▸ den_dvd_rowDenomProd
      (List.mem_flatten.2 ⟨T.rows[i.val], List.getElem_mem hi, List.getElem_mem hj⟩)
    rw [show B i j = (scaleRatTableToInt T q).entry i.val j.val by simp [B, RowTable.entry]]
    simpa only [scaleRatTableToInt, RowTable.numRows_ofMatrix, RowTable.numCols_ofMatrix,
      RowTable.entry_tabulate_of_lt _ i.isLt j.isLt, T,
      RowTable.entry_ofMatrix_of_lt M i.isLt j.isLt, mul_comm] using
      (show (((T.entry i.val j.val * (q : ℚ)).num : ℤ) : ℚ) = T.entry i.val j.val * (q : ℚ) by
        rw [show T.entry i.val j.val * (q : ℚ) = (((T.entry i.val j.val).num * (k : ℤ) : ℤ) : ℚ) by
          rw [show (q : ℚ) = ((T.entry i.val j.val).den : ℚ) * (k : ℚ) by exact_mod_cast hk,
            ← mul_assoc, Rat.mul_den_eq_num, Int.cast_mul, Int.cast_natCast], Rat.num_intCast])
  refine ⟨by
    simpa only [scaleRatTableToInt, T, RowTable.numRows_ofMatrix, RowTable.numCols_ofMatrix] using
      tabulate_eq_ofMatrix _ B fun i j => by
        rw [show B i j = (scaleRatTableToInt T q).entry i.val j.val by simp [B, RowTable.entry]]
        simp [scaleRatTableToInt, T, RowTable.entry_tabulate_of_lt _ i.isLt j.isLt], hB, by
    rw [show (B.det : ℚ) = ((Int.castRingHom ℚ).mapMatrix B).det from (Int.castRingHom ℚ).map_det B,
      show (Int.castRingHom ℚ).mapMatrix B = (q : ℚ) • M from Matrix.ext hB, Matrix.det_smul,
      Fintype.card_fin]⟩

private theorem ratTableSquareNonsing_ofMatrix {d : ℕ} {M : Matrix (Fin d) (Fin d) ℚ} :
    ratTableSquareNonsing (RowTable.ofMatrix M) = true ↔ 0 < d ∧ M.det ≠ 0 := by
  have hwf := RowTable.wellFormed_ofMatrix M
  obtain ⟨hscale, _, hBdet⟩ := scaleRatTableToInt_eq M
  set B := ofLists d d (scaleRatTableToInt (RowTable.ofMatrix M)
    (tableDenomProd (RowTable.ofMatrix M))).rows
  simp only [ratTableSquareNonsing, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    decide_eq_true_eq, decide_eq_false_iff_not, RowTable.numRows_ofMatrix,
    RowTable.numCols_ofMatrix, hwf.1, hscale ▸ Cslib.Circuits.Rational.detRows_eq_det_of_rowEntry B
      (RowTable.wellFormed_ofMatrix B).1 fun i j => RowTable.entry_ofMatrix_of_lt B i.isLt j.isLt]
  exact ⟨fun h => ⟨of_decide_eq_true h.1.1.1.1, fun h0 => h.2 (Int.cast_injective (α := ℚ)
      (by simp [hBdet, h0]))⟩, fun ⟨hd, hne⟩ => ⟨⟨⟨⟨decide_eq_true hd, trivial⟩, trivial⟩,
    fun r hr => decide_eq_true (hwf.2 r hr)⟩, fun h0 => hne <| (mul_eq_zero.1
      (hBdet.symm.trans (by simp [h0]))).resolve_left (pow_ne_zero d (Nat.cast_ne_zero.mpr
        (rowDenomProd_pos _).ne'))⟩⟩

/-- Dimensions and exact slice count of `lllBabaiBranch origin (RowTable.ofMatrix M_inv)` on a
nonsingular `d × d` rational matrix. -/
theorem lllBabaiBranch_dims {d : ℕ} (origin : List ℚ)
    {M_inv : Matrix (Fin d) (Fin d) ℚ} (hM : M_inv.det ≠ 0) :
    let res := lllBabaiBranch origin (RowTable.ofMatrix M_inv)
    res.unimodular.numRows = d ∧ res.unimodular.numCols = d ∧
      res.unimodularInv.numRows = d ∧ res.unimodularInv.numCols = d ∧
      res.candidate.length = d ∧ res.kHi - res.kLo = 2 * (lenstraHalfWidth d : ℤ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [lllBabaiBranch_of_zero_rows origin (RowTable.numRows_ofMatrix M_inv), lenstraHalfWidth]
  obtain ⟨hscale, _, _⟩ := scaleRatTableToInt_eq M_inv
  have hBwf := lllIntTableCols_wellFormed_ofMatrix (ofLists d d
    (scaleRatTableToInt (RowTable.ofMatrix M_inv) (tableDenomProd (RowTable.ofMatrix M_inv))).rows)
  simp only [lllBabaiBranch, ratTableSquareNonsing_ofMatrix.2 ⟨hd, hM⟩, ↓reduceIte,
    RowTable.numRows_ofMatrix, ratMulIntTable, ratMatrixInvViaSolve, intToRatTable,
    RowTable.numRows_tabulate, RowTable.numCols_tabulate, List.length_map, List.length_range]
  rw [hscale, hBwf.1, hBwf.2.1, RowTable.numRows_ofMatrix, RowTable.numCols_ofMatrix]
  exact ⟨rfl, rfl, rfl, rfl, trivial, by ring⟩

private theorem unimodular_of_span_cols_eq {d : ℕ} {B B' : Matrix (Fin d) (Fin d) ℤ}
    (hB : B.det ≠ 0) (hspan : Submodule.span ℤ (Set.range (realCols B')) =
      Submodule.span ℤ (Set.range (realCols B))) :
    ∃ U Uinv : Matrix (Fin d) (Fin d) ℤ,
      B' = B * U ∧ B = B' * Uinv ∧ U * Uinv = 1 ∧ Uinv * U = 1 ∧ |U.det| = 1 := by
  have hfactor (M₁ M₂ : Matrix (Fin d) (Fin d) ℤ)
      (h : ∀ j, realCols M₁ j ∈ Submodule.span ℤ (Set.range (realCols M₂))) :
      ∃ C : Matrix (Fin d) (Fin d) ℤ, M₁ = M₂ * C := by
    choose C hC using fun j => (Submodule.mem_span_range_iff_exists_fun ℤ).1 (h j)
    exact ⟨Matrix.of fun i j => C j i, Matrix.ext fun i j => Int.cast_injective (α := ℝ) <| by
      simpa [WithLp.ofLp_sum, Finset.sum_apply, Matrix.mul_apply, mul_comm] using
        (congrArg (fun v : EuclideanSpace ℝ (Fin d) => v i) (hC j)).symm⟩
  obtain ⟨U, hU⟩ := hfactor B' B fun j => hspan ▸ Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨Uinv, hUinv⟩ := hfactor B B' fun j => hspan.symm ▸ Submodule.subset_span ⟨j, rfl⟩
  have hUU : U * Uinv = 1 := Matrix.ext fun i j => Int.cast_injective (α := ℚ) <| by
    let f := Int.castRingHom ℚ
    have h2 := congrArg ((f.mapMatrix B)⁻¹ * ·) (show f.mapMatrix B * f.mapMatrix (U * Uinv) =
      f.mapMatrix B * 1 by rw [Matrix.mul_one, ← map_mul f.mapMatrix, ← Matrix.mul_assoc, ← hU,
        ← hUinv])
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
      ((RingHom.map_det f B) ▸ Int.cast_ne_zero.mpr hB)), Matrix.one_mul, Matrix.one_mul] at h2
    simpa [f, Matrix.one_apply] using congrFun (congrFun h2 i) j
  exact ⟨U, Uinv, hU, hUinv, hUU, mul_eq_one_comm.mp hUU, by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1
      (by rw [← Matrix.det_mul, hUU, Matrix.det_one] : U.det * Uinv.det = 1) with
      ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]⟩

private theorem ratMulIntTable_inv_eq {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℤ}
    (hA : A.det ≠ 0) (hAC : B = A * C) :
    ofLists d d (ratMulIntTable (ratMatrixInvViaSolve (intToRatTable (RowTable.ofMatrix A)))
      (RowTable.ofMatrix B)).rows = C := Matrix.ext fun i j => by
  let f := Int.castRingHom ℚ
  have hAQ : (f.mapMatrix A).det ≠ 0 := (f.map_det A) ▸ Int.cast_ne_zero.mpr hA
  have hC_eq : (f.mapMatrix A)⁻¹ * f.mapMatrix B = f.mapMatrix C := by
    rw [hAC, map_mul f.mapMatrix, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hAQ), Matrix.one_mul]
  rw [ofLists_apply, ofList_apply]
  change (ratMulIntTable (ratMatrixInvViaSolve (intToRatTable (RowTable.ofMatrix A)))
    (RowTable.ofMatrix B)).entry i.val j.val = C i j
  simp only [ratMulIntTable, ratMatrixInvViaSolve, intToRatTable, RowTable.numRows_tabulate,
    RowTable.numCols_tabulate, RowTable.numRows_ofMatrix, RowTable.numCols_ofMatrix,
    RowTable.entry_tabulate_of_lt _ i.isLt j.isLt, ListMatrix.dotProduct_eq, _root_.dotProduct,
    ofList_apply]
  exact ((congrArg Rat.num ((Finset.sum_congr rfl fun k _ => congrArg₂ (· * ·)
    (ratMatrixInvViaSolve_entry (f.mapMatrix A) hAQ _ rfl rfl (RowTable.wellFormed_tabulate _ _ _)
      (fun r c => by simp [f, RowTable.entry_tabulate_of_lt _ r.isLt c.isLt]) i k)
    (show ((List.range d).map fun r => ((RowTable.ofMatrix B).entry r j.val : ℚ)).getD k.val 0 =
      (B k j : ℚ) by simp [List.getD_eq_getElem?_getD, k.isLt, j.isLt])).trans
    (by simpa [Matrix.mul_apply] using congrFun (congrFun hC_eq i) j))).trans (Rat.num_intCast _))

private structure LLLBranchSpec {d : ℕ} (hd : 0 < d) (origin : List ℚ)
    (M_inv : Matrix (Fin d) (Fin d) ℚ) (q : ℕ) (B_int B' U Uinv : Matrix (Fin d) (Fin d) ℤ)
    (t_q : List ℚ) (e : Fin d → ℤ) : Prop where
  (q_pos : 0 < q) (q_eq : q = tableDenomProd (RowTable.ofMatrix M_inv))
  B_int_eq : ∀ i j : Fin d, (B_int i j : ℚ) = (q : ℚ) * M_inv i j
  (B_int_det : B_int.det ≠ 0) (B'_det : B'.det ≠ 0) (B'_abs_det : |B'.det| = |B_int.det|)
  (B'_red : IsReduced (3 / 4) (realCols B'))
  (B'_eq : B' = B_int * U) (B_int_eq' : B_int = B' * Uinv)
  (mul_inv : U * Uinv = 1) (inv_mul : Uinv * U = 1) (abs_det_U : |U.det| = 1)
  U_tab : ofLists d d (lllBabaiBranch origin (RowTable.ofMatrix M_inv)).unimodular.rows = U
  Uinv_tab :
    ofLists d d (lllBabaiBranch origin (RowTable.ofMatrix M_inv)).unimodularInv.rows = Uinv
  t_q_get : ∀ i : Fin d, t_q.getD i.val 0 =
    (q : ℚ) * ((M_inv *ᵥ fun j => origin.getD j.val 0) i + (1 : ℚ) / ((d + 1 : ℕ) : ℚ))
  e_eq : ∀ j : Fin d, e j = (babaiRatTarget (RowTable.ofMatrix B') t_q).getD j.val 0
  e_np : IsNearestPlane (realCols B') (ratToEuclidean fun i => t_q.getD i.val 0)
    (intToEuclidean (B' *ᵥ e))
  cand_eq : ∀ i : Fin d,
    (lllBabaiBranch origin (RowTable.ofMatrix M_inv)).candidate.getD i.val 0 = (U *ᵥ e) i
  kLo_eq : (lllBabaiBranch origin (RowTable.ofMatrix M_inv)).kLo =
    e ⟨d - 1, by omega⟩ - (lenstraHalfWidth d : ℤ)
  kHi_eq : (lllBabaiBranch origin (RowTable.ofMatrix M_inv)).kHi =
    e ⟨d - 1, by omega⟩ + (lenstraHalfWidth d : ℤ)

private theorem lllBranchCtx_exists {d : ℕ} (hd : 0 < d) (origin : List ℚ)
    {M_inv : Matrix (Fin d) (Fin d) ℚ} (hM : M_inv.det ≠ 0) :
    ∃ q B_int B' U Uinv t_q e, LLLBranchSpec hd origin M_inv q B_int B' U Uinv t_q e := by
  let q := tableDenomProd (RowTable.ofMatrix M_inv)
  obtain ⟨hscale, hB_eq, hdetQ⟩ := scaleRatTableToInt_eq M_inv
  let B_int := ofLists d d (scaleRatTableToInt (RowTable.ofMatrix M_inv) q).rows
  have hB_det : B_int.det ≠ 0 := fun h0 => mul_ne_zero (pow_ne_zero d
    (Nat.cast_ne_zero.mpr (rowDenomProd_pos _).ne')) hM (hdetQ.symm.trans (by simp [B_int, q, h0]))
  obtain ⟨B', hB'eq, hB'abs, hB'det, hB'span, hB'red, _⟩ :=
    lllIntTableCols_ofMatrix_spec B_int hB_det
  obtain ⟨U, Uinv, hB'U, hBUinv, hUU, hUinvU, hUdet⟩ := unimodular_of_span_cols_eq hB_det hB'span
  let Utab := ratMulIntTable (ratMatrixInvViaSolve (intToRatTable (RowTable.ofMatrix B_int)))
    (RowTable.ofMatrix B')
  let t_q := (List.range d).map fun i => (q : ℚ) * (ListMatrix.dotProduct d
    ((RowTable.ofMatrix M_inv).rows.getD i []) origin + (1 : ℚ) / ((d + 1 : ℕ) : ℚ))
  let e : Fin d → ℤ := fun j => (babaiRatTarget (RowTable.ofMatrix B') t_q).getD j.val 0
  have hres : lllBabaiBranch origin (RowTable.ofMatrix M_inv) = ⟨Utab, ratMulIntTable
      (ratMatrixInvViaSolve (intToRatTable (RowTable.ofMatrix B'))) (RowTable.ofMatrix B_int),
      (List.range d).map fun i => ListMatrix.dotProduct d (Utab.rows.getD i [])
        (babaiRatTarget (RowTable.ofMatrix B') t_q),
      e ⟨d - 1, by omega⟩ - (lenstraHalfWidth d : ℤ),
      e ⟨d - 1, by omega⟩ + (lenstraHalfWidth d : ℤ)⟩ := by
    rw [lllBabaiBranch]
    simp only [ratTableSquareNonsing_ofMatrix.2 ⟨hd, hM⟩, ↓reduceIte, RowTable.numRows_ofMatrix]
    rw [hscale, hB'eq]
  have hU_tab : ofLists d d (lllBabaiBranch origin (RowTable.ofMatrix M_inv)).unimodular.rows =
      U := hres.symm ▸ ratMulIntTable_inv_eq hB_det hB'U
  exact ⟨q, B_int, B', U, Uinv, t_q, e, ⟨rowDenomProd_pos _, rfl, hB_eq, hB_det, hB'det, hB'abs,
    hB'red, hB'U, hBUinv, hUU, hUinvU, hUdet, hU_tab, hres.symm ▸ ratMulIntTable_inv_eq hB'det
      hBUinv, fun i => by
      simp only [t_q, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt,
        Option.map_some, Option.getD_some, ListMatrix.dotProduct_eq, Matrix.mulVec,
        _root_.dotProduct, ofList_apply]
      exact congrArg (fun x => (q : ℚ) * (x + _)) (Finset.sum_congr rfl fun j _ =>
        congrArg (· * _) (RowTable.entry_ofMatrix_of_lt M_inv i.isLt j.isLt)),
    fun _ => rfl, babaiRatTarget_isNearestPlane B' hB'det t_q, fun i => by
      simp only [hres, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt,
        Option.map_some, Option.getD_some, ListMatrix.dotProduct_eq, Matrix.mulVec,
        _root_.dotProduct, ofList_apply]
      exact Finset.sum_congr rfl fun j _ => congrArg (· * _) <| by
        simpa only [hres, ofLists_apply, ofList_apply, List.getD_eq_getElem?_getD] using
          congrFun (congrFun hU_tab i) j, hres ▸ rfl, hres ▸ rfl⟩⟩

/-- **Unimodularity and last-coordinate alignment** of `lllBabaiBranch`: `U * U⁻¹ = 1`,
`U⁻¹ * U = 1`, `|det U| = 1`, and `(U⁻¹)_{d-1} ᵥ* U = e_{d-1}`. -/
theorem lllBabaiBranch_unimodular {d : ℕ} (hd : 0 < d) (origin : List ℚ)
    {M_inv : Matrix (Fin d) (Fin d) ℚ} (hM : M_inv.det ≠ 0) :
    let res := lllBabaiBranch origin (RowTable.ofMatrix M_inv)
    let U := ofLists d d res.unimodular.rows
    let Uinv := ofLists d d res.unimodularInv.rows
    U * Uinv = 1 ∧ Uinv * U = 1 ∧ |U.det| = 1 ∧
      Uinv ⟨d - 1, by omega⟩ ᵥ* U = Pi.single ⟨d - 1, by omega⟩ 1 := by
  obtain ⟨_, _, _, _, _, _, _, D⟩ := lllBranchCtx_exists hd origin hM
  refine ⟨D.U_tab.symm ▸ D.Uinv_tab.symm ▸ D.mul_inv, D.U_tab.symm ▸ D.Uinv_tab.symm ▸ D.inv_mul,
    D.U_tab.symm ▸ D.abs_det_U, funext fun j => ?_⟩
  rw [D.U_tab, D.Uinv_tab]
  simpa [Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
    using congrFun (congrFun D.inv_mul ⟨d - 1, by omega⟩) j

/-- **Sharp `3/4`-LLL last-Gram-Schmidt distance bound:** if `b : Fin d → E` is a `3/4`-reduced
basis of `E` (`d ≥ 1`) and `IsNearestPlane b x y`, then
`4 * ‖x - y‖² ≤ (2^d - 1) * ‖b*_{d-1}‖² < 2^d * ‖b*_{d-1}‖²` and
`‖x - y‖ * 2^{1 - d/2} < ‖b*_{d-1}‖`. -/
theorem isNearestPlane_norm_sq_lt_two_pow_mul_last {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {d : ℕ} (hd : 0 < d) {b : Fin d → E} (hli : LinearIndependent ℝ b)
    (hspan : Submodule.span ℝ (Set.range b) = ⊤) (hb : IsReduced (3 / 4) b) {x y : E}
    (hy : IsNearestPlane b x y) :
    4 * ‖x - y‖ ^ 2 ≤ ((2 ^ d - 1 : ℕ) : ℝ) * ‖gramSchmidt ℝ b ⟨d - 1, by omega⟩‖ ^ 2 ∧
      4 * ‖x - y‖ ^ 2 < (2 : ℝ) ^ d * ‖gramSchmidt ℝ b ⟨d - 1, by omega⟩‖ ^ 2 ∧
      ‖x - y‖ * (2 : ℝ) ^ (1 - (d : ℝ) / 2) < ‖gramSchmidt ℝ b ⟨d - 1, by omega⟩‖ := by
  have hgeom : ∑ j : Fin d, (2 : ℝ) ^ (d - 1 - j.val) = ((2 ^ d - 1 : ℕ) : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (2 : ℝ) ^ (d - 1 - j)) d,
      Finset.sum_range_reflect (fun i => (2 : ℝ) ^ i) d, geom_sum_eq (by norm_num),
      Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    ring
  have hle : 4 * ‖x - y‖ ^ 2 ≤ ((2 ^ d - 1 : ℕ) : ℝ) * ‖gramSchmidt ℝ b ⟨d - 1, by omega⟩‖ ^ 2 := by
    nth_rw 1 [← gramSchmidtProj_eq_self_of_mem_span (f := b) (w := x - y)
      (hspan ▸ Submodule.mem_top)]
    rw [norm_sq_gramSchmidtProj, Finset.mul_sum, ← hgeom, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have hterm : ⟪gramSchmidt ℝ b j, x - y⟫ ^ 2 / ‖gramSchmidt ℝ b j‖ ^ 2 ≤
        ‖gramSchmidt ℝ b j‖ ^ 2 / 4 :=
      (div_le_iff₀ (pow_pos (norm_pos_iff.2 (gramSchmidt_ne_zero j hli)) 2)).2
        (sq_abs ⟪gramSchmidt ℝ b j, x - y⟫ ▸ by
          nlinarith [hy.abs_inner_le j, abs_nonneg ⟪gramSchmidt ℝ b j, x - y⟫])
    have h1 := hb.norm_sq_gramSchmidt_chain (by norm_num) j (d - 1 - j.val) (by omega)
    rw [show (⟨j.val + (d - 1 - j.val), by omega⟩ : Fin d) = ⟨d - 1, by omega⟩ from
      Fin.ext (Nat.add_sub_of_le (Nat.le_sub_one_of_lt j.isLt)),
      show (4 : ℝ) / (4 * (3 / 4) - 1) = 2 by norm_num] at h1
    linarith
  have hlt : 4 * ‖x - y‖ ^ 2 < (2 : ℝ) ^ d * ‖gramSchmidt ℝ b ⟨d - 1, by omega⟩‖ ^ 2 :=
    hle.trans_lt (mul_lt_mul_of_pos_right (by
      rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      linarith) (pow_pos (norm_pos_iff.2 (gramSchmidt_ne_zero _ hli)) 2))
  refine ⟨hle, hlt, ?_⟩
  have hpow : ((2 : ℝ) ^ (1 - (d : ℝ) / 2)) ^ 2 = 4 / (2 : ℝ) ^ d := by
    rw [← Real.rpow_two, ← Real.rpow_mul zero_le_two, show (1 - (d : ℝ) / 2) * 2 = 2 - d by ring,
      Real.rpow_sub zero_lt_two, Real.rpow_natCast]
    norm_num
  nlinarith [norm_nonneg (gramSchmidt ℝ b ⟨d - 1, by omega⟩),
    mul_nonneg (norm_nonneg (x - y)) (Real.rpow_nonneg zero_le_two (1 - (d : ℝ) / 2)),
    show (‖x - y‖ * (2 : ℝ) ^ (1 - (d : ℝ) / 2)) ^ 2 < ‖gramSchmidt ℝ b ⟨d - 1, by omega⟩‖ ^ 2 by
      rw [mul_pow, hpow, mul_div_assoc', div_lt_iff₀ (by positivity)]
      linarith]

private theorem gramSchmidt_smul_family {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} (b : Fin d → E) {c : ℝ} (hc : c ≠ 0) (i : Fin d) :
    gramSchmidt ℝ (fun j => c • b j) i = c • gramSchmidt ℝ b i :=
  WellFoundedLT.induction (motive := fun k => gramSchmidt ℝ (fun j => c • b j) k =
      c • gramSchmidt ℝ b k) i fun i ih => by
    rw [gramSchmidt_def, gramSchmidt_def, smul_sub, Finset.smul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun j hj => by simp only [ih j (Finset.mem_Iio.1 hj),
      Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc), map_smul])

private theorem lllBranch_scale_norm {d q hd origin M_inv B_int B' U Uinv t_q e}
    (D : LLLBranchSpec (d := d) hd origin M_inv q B_int B' U Uinv t_q e) (x : Fin d → ℤ) :
    ‖intToEuclidean (B_int *ᵥ x) - ratToEuclidean (fun i => t_q.getD i.val 0)‖ = (q : ℝ) *
      ‖WithLp.toLp 2 (M_inv.map (Rat.cast : ℚ → ℝ) *ᵥ
        ((fun i => (x i : ℝ)) - fun i => (origin.getD i.val 0 : ℝ))) -
        WithLp.toLp 2 (fun _ : Fin d => (1 : ℝ) / ((d + 1 : ℕ) : ℝ))‖ := by
  rw [← Real.norm_of_nonneg (Nat.cast_nonneg q), ← norm_smul, funext D.t_q_get]
  exact congrArg norm (PiLp.ext fun i => by simp [intToEuclidean_eq_ratToEuclidean, Matrix.mulVec,
    dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_add, mul_assoc,
    sub_add_eq_sub_sub, fun j => (by exact_mod_cast D.B_int_eq i j :
      (B_int i j : ℝ) = (q : ℝ) * (M_inv i j : ℝ))])

/-- **Sharp Lenstra LLL-Babai Flatness Dichotomy:** for `B_2(p, r) ⊆ M_inv (P - v₀) ⊆ B_2(p, R)`
(`p = (1/(d+1), ..., 1/(d+1))`, `R ≤ 3 d^2 (d + 1) r`), either `res.candidate ∈ P ∩ ℤ^d`, or
`‖(M_inv * U)*_{d-1}‖ > r 2^{1 - d/2}` and `(Uinv *ᵥ x)_{d-1} ∈ [res.kLo, res.kHi]` on `P ∩ ℤ^d`. -/
theorem lllBabaiBranch_dichotomy {d : ℕ} (hd : 0 < d) (origin : List ℚ)
    {M_inv : Matrix (Fin d) (Fin d) ℚ} (hM : M_inv.det ≠ 0) {r R : ℝ} (hr : 0 < r)
    (hRatio : R ≤ ((3 * d ^ 2 * (d + 1) : ℕ) : ℝ) * r) {P : Set (Fin d → ℝ)}
    (hIn : ∀ x : Fin d → ℝ, ‖WithLp.toLp 2 (M_inv.map (Rat.cast : ℚ → ℝ) *ᵥ
      (x - fun i => (origin.getD i.val 0 : ℝ))) -
      WithLp.toLp 2 (fun _ : Fin d => (1 : ℝ) / ((d + 1 : ℕ) : ℝ))‖ < r → x ∈ P)
    (hOut : ∀ x ∈ P, ‖WithLp.toLp 2 (M_inv.map (Rat.cast : ℚ → ℝ) *ᵥ
      (x - fun i => (origin.getD i.val 0 : ℝ))) -
      WithLp.toLp 2 (fun _ : Fin d => (1 : ℝ) / ((d + 1 : ℕ) : ℝ))‖ ≤ R) :
    let res := lllBabaiBranch origin (RowTable.ofMatrix M_inv)
    (fun i : Fin d => (res.candidate.getD i.val 0 : ℝ)) ∈ P ∨
      (r * (2 : ℝ) ^ (1 - (d : ℝ) / 2) < ‖gramSchmidt ℝ (fun j : Fin d => WithLp.toLp 2 fun i =>
          (M_inv.map (Rat.cast : ℚ → ℝ) *
            (ofLists d d res.unimodular.rows).map (Int.cast : ℤ → ℝ))
            i j) ⟨d - 1, by omega⟩‖ ∧ ∀ x : Fin d → ℤ, (fun i => (x i : ℝ)) ∈ P →
          res.kLo ≤ (ofLists d d res.unimodularInv.rows *ᵥ x) ⟨d - 1, by omega⟩ ∧
          (ofLists d d res.unimodularInv.rows *ᵥ x) ⟨d - 1, by omega⟩ ≤ res.kHi) := by
  refine Classical.or_iff_not_imp_left.2 fun hmem => ?_
  obtain ⟨q, B_int, B', U, Uinv, t_q, e, D⟩ := lllBranchCtx_exists hd origin hM
  set last : Fin d := ⟨d - 1, by omega⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr D.q_pos
  have hli := linearIndependent_realCols_of_det D.B'_det
  set gLast := gramSchmidt ℝ (realCols B') last
  have hnp := isNearestPlane_norm_sq_lt_two_pow_mul_last hd hli
    (span_realCols_eq_top D.B'_det) D.B'_red D.e_np
  have hdist : (q : ℝ) * r ≤ ‖(ratToEuclidean fun i => t_q.getD i.val 0) -
      intToEuclidean (B' *ᵥ e)‖ := norm_sub_rev (intToEuclidean (B' *ᵥ e)) _ ▸
    (D.B'_eq.symm ▸ Matrix.mulVec_mulVec e B_int U ▸ lllBranch_scale_norm D (U *ᵥ e)) ▸
    mul_le_mul_of_nonneg_left (by_contra fun hlt => hmem
      (by simpa only [D.cand_eq] using hIn _ (lt_of_not_ge hlt))) hq_pos.le
  refine ⟨?_, fun x hx => ?_⟩
  · rw [D.U_tab, show (fun j : Fin d => WithLp.toLp 2 fun i => (M_inv.map (Rat.cast : ℚ → ℝ) *
        U.map (Int.cast : ℤ → ℝ)) i j) = fun j => (q : ℝ)⁻¹ • realCols B' j from funext fun j =>
      PiLp.ext fun i => by simp [D.B'_eq, Matrix.mul_apply, ← Finset.mul_sum, mul_assoc,
        fun k => (by exact_mod_cast D.B_int_eq i k : (B_int i k : ℝ) = (q : ℝ) * (M_inv i k : ℝ)),
        inv_mul_cancel_left₀ hq_pos.ne'], gramSchmidt_smul_family _ (inv_ne_zero hq_pos.ne'),
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq_pos), lt_inv_mul_iff₀ hq_pos]
    exact ((mul_le_mul_of_nonneg_right hdist (Real.rpow_nonneg zero_le_two _)).trans_lt
      hnp.2.2).trans_eq' (by ring)
  · have hgs_pos : 0 < ‖gLast‖ := norm_pos_iff.2 (gramSchmidt_ne_zero last hli)
    have hlast (v : Fin d → ℤ) : ⟪gLast, intToEuclidean (B' *ᵥ v)⟫ = (v last : ℝ) * ‖gLast‖ ^ 2 :=
      (intToEuclidean_mulVec B' v).symm ▸ inner_gramSchmidt_sum_zsmul (realCols B') v
        fun j hj => (Nat.not_lt.2 (Nat.le_sub_one_of_lt j.isLt) (Fin.lt_def.1 hj)).elim
    have hnum : |((Uinv *ᵥ x) last : ℝ) - (e last : ℝ)| * ‖gLast‖ ^ 2 ≤
        ‖gLast‖ * ((q : ℝ) * R) + ‖gLast‖ ^ 2 / 2 := by
      nth_rw 1 [← abs_of_pos (pow_pos hgs_pos 2)]
      rw [← abs_mul, sub_mul, ← hlast, ← hlast, ← inner_sub_right, ← sub_add_sub_cancel
        (intToEuclidean (B' *ᵥ (Uinv *ᵥ x))) (ratToEuclidean fun i => t_q.getD i.val 0),
        inner_add_right]
      exact (abs_add_le _ _).trans (add_le_add ((Real.norm_eq_abs _ ▸ norm_inner_le_norm (𝕜 := ℝ)
        gLast _).trans (mul_le_mul_of_nonneg_left ((Matrix.mulVec_mulVec x B' Uinv ▸
          D.B_int_eq'.symm ▸ lllBranch_scale_norm D x) ▸ mul_le_mul_of_nonneg_left (hOut _ hx)
          hq_pos.le) hgs_pos.le)) (D.e_np.abs_inner_le last))
    have hW : 2 * ((q : ℝ) * R) < ((lenstraHalfWidth d : ℤ) : ℝ) * ‖gLast‖ := by
      have h2r : 2 * ((q : ℝ) * r) < (2 : ℝ) ^ ((d + 1) / 2) * ‖gLast‖ := by
        nlinarith [hnp.2.1, sq_le_sq₀ (by positivity) (norm_nonneg _) |>.2 hdist,
          mul_le_mul_of_nonneg_right ((pow_mul (2 : ℝ) _ 2).symm ▸ pow_le_pow_right₀
            (by norm_num : (1 : ℝ) ≤ 2) (by omega : d ≤ ((d + 1) / 2) * 2)) (sq_nonneg ‖gLast‖),
          mul_nonneg (pow_nonneg zero_le_two ((d + 1) / 2)) hgs_pos.le]
      push_cast [lenstraHalfWidth] at hRatio ⊢
      nlinarith [mul_le_mul_of_nonneg_left hRatio hq_pos.le, mul_lt_mul_of_pos_left h2r
        (by positivity : (0 : ℝ) < 3 * (d : ℝ) ^ 2 * ((d : ℝ) + 1))]
    have hab : |(Uinv *ᵥ x) last - e last| ≤ lenstraHalfWidth d := Int.lt_add_one_iff.1 <| by
      exact_mod_cast lt_of_mul_lt_mul_right (show |((Uinv *ᵥ x) last : ℝ) - (e last : ℝ)| *
        ‖gLast‖ ^ 2 < (((lenstraHalfWidth d : ℤ) : ℝ) + 1) * ‖gLast‖ ^ 2 by
        nlinarith [mul_lt_mul_of_pos_left hW hgs_pos, sq_pos_of_pos hgs_pos,
          show (0 : ℝ) ≤ ((lenstraHalfWidth d : ℤ) : ℝ) by positivity]) (sq_nonneg _)
    exact D.Uinv_tab.symm ▸ D.kLo_eq.symm ▸ D.kHi_eq.symm ▸
      ⟨by linarith [(abs_le.1 hab).1], by linarith [(abs_le.1 hab).2]⟩

/-! #### Determinant entry bound, linear bit-length growth, and polytime for `lllBabaiBranch` -/

/-- **Determinant-controlled entry bound for `3/4`-LLL-reduced integer bases:** every entry of a
nonsingular `3/4`-reduced `d × d` integer column basis `B'` satisfies
`|B' i j| ≤ d * |det B'| * 2 ^ (d * d)`. -/
theorem reduced_entry_le_of_det {d : ℕ} {B' : Matrix (Fin d) (Fin d) ℤ} (hB' : B'.det ≠ 0)
    (hred : IsReduced (3 / 4) (realCols B')) (i j : Fin d) :
    (B' i j).natAbs ≤ d * B'.det.natAbs * 2 ^ (d * d) := by
  have hd : 0 < d := Nat.pos_of_ne_zero fun h0 => (h0 ▸ i).elim0
  let j0 : Fin d := ⟨0, hd⟩
  have h0_ge : (1 : ℝ) ≤ ‖gramSchmidt ℝ (realCols B') j0‖ ^ 2 := by
    rw [Cslib.ForMathlib.InnerProductSpace.gramSchmidt_mk_zero, EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs, sq_abs] using (show (1 : ℝ) ≤ ((∑ r : Fin d, B' r j0 ^ 2 : ℤ) : ℝ)
      by exact_mod_cast Int.add_one_le_iff.2 (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ =>
        sq_nonneg _) fun h0 => (linearIndependent_realCols_of_det hB').ne_zero j0
        (PiLp.ext fun r => by simp [sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
          sq_nonneg _).1 h0.symm r (Finset.mem_univ r))])))
  have hlow (l : Fin d) : (1 : ℝ) / (2 : ℝ) ^ d ≤ ‖gramSchmidt ℝ (realCols B') l‖ ^ 2 := by
    have hch := hred.norm_sq_gramSchmidt_chain (by norm_num) j0 l.val (by simp [j0, l.isLt])
    rw [show (⟨0 + l.val, by simp [l.isLt]⟩ : Fin d) = l from Fin.ext (by simp),
      show (4 : ℝ) / (4 * (3 / 4) - 1) = 2 by norm_num] at hch
    exact (div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ (by norm_num)
      l.isLt.le)).trans ((div_le_iff₀ (by positivity)).2 (by linarith))
  have hgram : (Matrix.gram ℝ (realCols B')).det = (B'.det.natAbs : ℝ) ^ 2 := by
    rw [show Matrix.gram ℝ (realCols B') = (Int.castRingHom ℝ).mapMatrix (B'ᵀ * B') from Matrix.ext
        fun u w => by simp [Matrix.gram_apply, Matrix.mul_apply, PiLp.inner_apply, mul_comm],
      ← RingHom.map_det, eq_intCast, Matrix.det_mul, Matrix.det_transpose, Int.cast_mul, ← sq,
      ← sq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hgs_le (l : Fin d) : ‖gramSchmidt ℝ (realCols B') l‖ ^ 2 ≤
      (B'.det.natAbs : ℝ) ^ 2 * (2 : ℝ) ^ (d * d) := by
    have hprod : (1 : ℝ) / (2 : ℝ) ^ (d * d) ≤
        ∏ k ∈ Finset.univ.erase l, ‖gramSchmidt ℝ (realCols B') k‖ ^ 2 := by
      rw [pow_mul, ← _root_.one_div_pow]
      exact (pow_le_pow_of_le_one (by positivity) ((div_le_one (by positivity)).2
        (one_le_pow₀ (by norm_num))) ((Finset.card_le_univ (Finset.univ.erase l)).trans
          (by simp))).trans ((Finset.prod_const ((1 : ℝ) / (2 : ℝ) ^ d)).symm ▸
            Finset.prod_le_prod₀ (fun _ _ => by positivity) fun k _ => hlow k)
    have hmul := mul_le_mul_of_nonneg_left hprod (sq_nonneg ‖gramSchmidt ℝ (realCols B') l‖)
    rwa [Finset.mul_prod_erase Finset.univ (fun k => ‖gramSchmidt ℝ (realCols B') k‖ ^ 2)
      (Finset.mem_univ l), ← show (Matrix.gram ℝ (realCols B')).det =
        ∏ k : Fin d, ‖gramSchmidt ℝ (realCols B') k‖ ^ 2 from
        det_gram_eq_prod_norm_gramSchmidt_sq (realCols B'),
      hgram, mul_one_div, div_le_iff₀ (by positivity)] at hmul
  have hcol_le : ‖realCols B' j‖ ^ 2 ≤ (d : ℝ) * ((B'.det.natAbs : ℝ) ^ 2 * (2 : ℝ) ^ (d * d)) := by
    rw [Cslib.ForMathlib.InnerProductSpace.norm_sq_eq_gramSchmidt_add_sum]
    have hsum : ∑ l ∈ Finset.Iio j, gramSchmidtCoeff ℝ (realCols B') j l ^ 2 *
        ‖gramSchmidt ℝ (realCols B') l‖ ^ 2 ≤
        ((Finset.Iio j).card : ℝ) * ((B'.det.natAbs : ℝ) ^ 2 * (2 : ℝ) ^ (d * d)) :=
      (Finset.sum_le_sum (g := fun _ => (B'.det.natAbs : ℝ) ^ 2 * (2 : ℝ) ^ (d * d)) fun l hl =>
        (mul_le_mul_of_nonneg_right (sq_le_one_iff_abs_le_one _ |>.2
          ((hred.sizeReduced j l (Finset.mem_Iio.1 hl)).trans (by norm_num))) (sq_nonneg _)).trans
          (by simpa only [one_mul] using hgs_le l)).trans_eq (by simp)
    have hcard : (1 : ℝ) + ((Finset.Iio j).card : ℝ) ≤ d :=
      Fin.card_Iio j ▸ (by exact_mod_cast (show 1 + j.val ≤ d by omega))
    nlinarith [hgs_le j]
  have hcoord : ((B' i j).natAbs : ℝ) ^ 2 ≤ ‖realCols B' j‖ ^ 2 :=
    (sq_le_sq₀ (Nat.cast_nonneg _) (norm_nonneg _)).2 <| by
      have h := PiLp.norm_apply_le (realCols B' j) i
      rwa [realCols_apply, Real.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs,
        Int.cast_natCast] at h
  have h1d : (1 : ℝ) ≤ d := by exact_mod_cast hd
  exact_mod_cast (sq_le_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).1 (show
    ((B' i j).natAbs : ℝ) ^ 2 ≤ ((d * B'.det.natAbs * 2 ^ (d * d) : ℕ) : ℝ) ^ 2 by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul (show (d : ℝ) ≤ (d : ℝ) ^ 2 by nlinarith)
      (show (2 : ℝ) ^ (d * d) ≤ ((2 : ℝ) ^ (d * d)) ^ 2 by
        nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := d * d)])
      (by positivity) (by positivity)) (sq_nonneg (B'.det.natAbs : ℝ))])

private theorem branch_Bint_B'_bounds {d b : ℕ} {hd : 0 < d} {origin : List ℚ}
    {M_inv : Matrix (Fin d) (Fin d) ℚ} {q B_int B' U Uinv t_q e}
    (D : LLLBranchSpec hd origin M_inv q B_int B' U Uinv t_q e)
    (hMb : ∀ i j : Fin d, (M_inv i j).num.natAbs.size ≤ b ∧ (M_inv i j).den.size ≤ b) :
    q ≤ 2 ^ (d * d * b) ∧
      (∀ i j : Fin d, (B_int i j).natAbs ≤ 2 ^ ((d * d + 1) * b)) ∧
      (∀ i j : Fin d,
        (B' i j).natAbs < 2 ^ (d * ((d * d + 1) * b) + d * d + (d + 1) * d.size + 1)) := by
  have hwf := RowTable.wellFormed_ofMatrix M_inv
  have hq_le : q ≤ 2 ^ (d * d * b) := by
    rw [D.q_eq, tableDenomProd]
    refine (rowDenomProd_le_pow (b := b) fun q hq => ?_).trans_eq (by
      rw [List.length_flatten, List.map_congr_left (g := fun _ => d) fun r hr => hwf.2 r hr,
        List.map_const', List.sum_replicate, smul_eq_mul, hwf.1, RowTable.numRows_ofMatrix])
    obtain ⟨row, hrow, hqrow⟩ := List.mem_flatten.1 hq
    obtain ⟨r, c, hr, hc, hrc⟩ := RowTable.exists_entry_eq_of_mem hrow hqrow
    have hr' : r < d := (hwf.1 ▸ hr : r < (RowTable.ofMatrix M_inv).numRows)
    have hc' : c < d := (hwf.2 row hrow ▸ hc : c < (RowTable.ofMatrix M_inv).numCols)
    exact ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by omega)
      (hrc ▸ RowTable.entry_ofMatrix_of_lt M_inv hr' hc' ▸ (hMb ⟨r, hr'⟩ ⟨c, hc'⟩).2))).le
  set bB := (d * d + 1) * b
  have hB_le (i j : Fin d) : (B_int i j).natAbs ≤ 2 ^ bB := by
    have h1 : ((B_int i j).natAbs : ℝ) = |(M_inv i j : ℝ)| * (q : ℝ) := by
      have h2 := congrArg abs (show (B_int i j : ℝ) = (q : ℝ) * (M_inv i j : ℝ) by
        exact_mod_cast D.B_int_eq i j)
      rwa [abs_mul, abs_of_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ (q : ℝ)), mul_comm,
        ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at h2
    exact (Nat.cast_le (α := ℝ)).1 (show ((B_int i j).natAbs : ℝ) ≤
        ((2 ^ b * 2 ^ (d * d * b) : ℕ) : ℝ) by
      rw [h1, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact mul_le_mul (abs_rat_le_two_pow (hMb i j).1) (by exact_mod_cast hq_le)
        (Nat.cast_nonneg _) (by positivity)) |>.trans_eq
      (by rw [← pow_add, show b + d * d * b = bB by ring])
  refine ⟨hq_le, hB_le, fun i j => ((reduced_entry_le_of_det D.B'_det D.B'_red i j).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left d ((Int.natAbs_eq_natAbs_iff.2
      (abs_eq_abs.1 D.B'_abs_det)) ▸ abs_det_le_fact_mul_pow hB_le)))).trans_lt <|
    (show d * (d.factorial * (2 ^ bB) ^ d) * 2 ^ (d * d) =
        (d * d.factorial) * 2 ^ (d * bB + d * d) by
      rw [← pow_mul, mul_comm bB, pow_add]
      ring) ▸ (Nat.mul_lt_mul_of_pos_right (mul_factorial_lt_two_pow d) (by positivity)).trans <|
        (pow_add 2 ((d + 1) * d.size) (d * bB + d * d)).symm ▸
          Nat.pow_lt_pow_right (by omega) (by omega)⟩

/-- **Linear bit-length bound on unimodular output matrices** of `lllBabaiBranch`: for fixed
dimension `d`, every entry of `res.unimodular` and `res.unimodularInv` has bit-length bounded
linearly in the rational bit-length `b` of `M_inv`. -/
theorem lllBabaiBranch_unimodular_size_le {d b : ℕ} (origin : List ℚ)
    {M_inv : Matrix (Fin d) (Fin d) ℚ}
    (hMb : ∀ i j : Fin d, (M_inv i j).num.natAbs.size ≤ b ∧ (M_inv i j).den.size ≤ b) :
    let res := lllBabaiBranch origin (RowTable.ofMatrix M_inv)
    let bound := 3 * (d + 1) ^ 4 * (b + d.size + 2)
    (∀ r c, (res.unimodular.entry r c).natAbs.size ≤ bound) ∧
      (∀ r c, (res.unimodularInv.entry r c).natAbs.size ≤ bound) := by
  by_cases hvalid : 0 < d ∧ M_inv.det ≠ 0
  · obtain ⟨hd, hM⟩ := hvalid
    obtain ⟨_, _, _, U, Uinv, _, _, D⟩ := lllBranchCtx_exists hd origin hM
    obtain ⟨_, hB_le, hB'_lt⟩ := branch_Bint_B'_bounds D hMb
    have hdims := lllBabaiBranch_dims origin hM
    have hwf := lllBabaiBranch_wellFormed origin (RowTable.ofMatrix M_inv)
    intro res bound
    have hstep (r c : ℕ) (M : Matrix (Fin d) (Fin d) ℤ) (T : IntTable) (hTwf : T.WellFormed)
        (hnr : T.numRows = d) (hnc : T.numCols = d) (htab : ofLists d d T.rows = M)
        (hMsz : ∀ i j : Fin d, (M i j).natAbs.size ≤ bound) :
        (T.entry r c).natAbs.size ≤ bound := by
      by_cases hrc : r < d ∧ c < d
      · exact (show T.entry r c = M ⟨r, hrc.1⟩ ⟨c, hrc.2⟩ by
          simpa [RowTable.entry] using congrFun (congrFun htab ⟨r, hrc.1⟩) ⟨c, hrc.2⟩) ▸
          hMsz ⟨r, hrc.1⟩ ⟨c, hrc.2⟩
      · exact hTwf.entry_eq_zero (fun ⟨h1, h2⟩ => hrc ⟨hnr ▸ h1, hnc ▸ h2⟩) ▸ Nat.zero_le _
    have h12 : d * ((d * d + 1) * b) + (d * ((d * d + 1) * b) + d * d + (d + 1) * d.size + 1) +
          (d + 1) * d.size + 1 ≤ bound ∧
        d * (d * ((d * d + 1) * b) + d * d + (d + 1) * d.size + 1) + (d * d + 1) * b +
          (d + 1) * d.size + 1 ≤ bound := by
      have h4 : (d + 1) ^ 4 = (d * d + 2 * d + 1) * (d * d + 2 * d + 1) := by ring
      dsimp only [bound]
      exact ⟨by nlinarith [Nat.mul_le_mul_right b (show 2 * d * (d * d + 1) ≤ 3 * (d + 1) ^ 4 by
            nlinarith), Nat.mul_le_mul_right d.size (show 2 * (d + 1) ≤ 3 * (d + 1) ^ 4 by
            nlinarith)],
        by nlinarith [Nat.mul_le_mul_right b (show d * d * (d * d + 1) + (d * d + 1) ≤
            3 * (d + 1) ^ 4 by nlinarith), Nat.mul_le_mul_right d.size
            (show d * (d + 1) + (d + 1) ≤ 3 * (d + 1) ^ 4 by nlinarith)]⟩
    refine ⟨fun r c => hstep r c U _ hwf.1 hdims.1 hdims.2.1 D.U_tab fun i j =>
        (cramer_vec_size_le D.B_int_det (funext fun k => congrFun (congrFun D.B'_eq k) j)
          hB_le (fun u => (hB'_lt u j).le) i).trans h12.1,
      fun r c => hstep r c Uinv _ hwf.2 hdims.2.2.1 hdims.2.2.2.1 D.Uinv_tab fun i j =>
        (cramer_vec_size_le D.B'_det (funext fun k => congrFun (congrFun D.B_int_eq' k) j)
          (fun u v => (hB'_lt u v).le) (fun u => hB_le u j) i).trans h12.2⟩
  · have hf : ratTableSquareNonsing (RowTable.ofMatrix M_inv) = false :=
      Bool.eq_false_iff.2 fun h => hvalid (ratTableSquareNonsing_ofMatrix.1 h)
    simp [lllBabaiBranch, hf, RowTable.entry, RowTable.tabulate]

/-- **Linear bit-length growth of `lllBabaiBranch`:** for fixed dimension `d`, every integer output
entry (`unimodular`, `unimodularInv`, `candidate`, `kLo`, `kHi`) has bit-length bounded by
`8 * (d + 1) ^ 4 * (b + d.size + 2)` whenever `M_inv` and `origin` have bit-lengths `≤ b`. -/
theorem lllBabaiBranch_size_le {d b : ℕ} {origin : List ℚ}
    {M_inv : Matrix (Fin d) (Fin d) ℚ}
    (hMb : ∀ i j : Fin d, (M_inv i j).num.natAbs.size ≤ b ∧ (M_inv i j).den.size ≤ b)
    (hob : ∀ i : Fin d, (origin.getD i.val 0).num.natAbs.size ≤ b) :
    let res := lllBabaiBranch origin (RowTable.ofMatrix M_inv)
    let bound := 8 * (d + 1) ^ 4 * (b + d.size + 2)
    (∀ r c, (res.unimodular.entry r c).natAbs.size ≤ bound) ∧
      (∀ r c, (res.unimodularInv.entry r c).natAbs.size ≤ bound) ∧
      (∀ i, (res.candidate.getD i 0).natAbs.size ≤ bound) ∧
      res.kLo.natAbs.size ≤ bound ∧ res.kHi.natAbs.size ≤ bound := by
  refine (em (0 < d ∧ M_inv.det ≠ 0)).elim (fun ⟨hd, hM⟩ => ?_) fun hbad => by
    simp [lllBabaiBranch, Bool.eq_false_iff.2 fun h => hbad (ratTableSquareNonsing_ofMatrix.1 h),
      RowTable.entry, RowTable.tabulate]
  obtain ⟨q, _, _, U, _, t_q, e, D⟩ := lllBranchCtx_exists hd origin hM
  obtain ⟨hU_all, hUinv_all⟩ := lllBabaiBranch_unimodular_size_le origin hMb
  obtain ⟨hq_le, _, hB'_lt⟩ := branch_Bint_B'_bounds D hMb
  intro res bound
  set bE := (d + 1) * (d * ((d * d + 1) * b) + d * d + (d + 1) * d.size + 1) +
    ((d * d + 1) * b + b + d.size + 2) + (d + 2) * d.size + 2
  set bU := 3 * (d + 1) ^ 4 * (b + d.size + 2)
  have htq_abs (i : Fin d) : |(t_q.getD i.val 0 : ℝ)| ≤
      (2 : ℝ) ^ ((d * d + 1) * b + b + d.size + 2) := by
    let s : ℝ := ((M_inv *ᵥ fun j => origin.getD j.val 0) i : ℝ)
    have hsum : |s| ≤ (d : ℝ) * (2 : ℝ) ^ (2 * b) := by
      simpa only [s, Matrix.mulVec, dotProduct, Rat.cast_sum] using (Finset.abs_sum_le_sum_abs _
        _).trans ((Finset.sum_le_sum (g := fun _ => (2 : ℝ) ^ (2 * b)) fun j _ =>
          Rat.cast_mul (α := ℝ) _ _ ▸ abs_mul (M_inv i j : ℝ) _ ▸ (two_mul b ▸ pow_add (2 : ℝ) b
            b).symm ▸ mul_le_mul (abs_rat_le_two_pow (hMb i j).1) (abs_rat_le_two_pow (hob j))
            (abs_nonneg _) (by positivity)).trans_eq (by simp))
    rw [D.t_q_get i, Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_natCast,
      Rat.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
    refine (mul_le_mul (by exact_mod_cast hq_le : (q : ℝ) ≤ (2 : ℝ) ^ (d * d * b)) (by
      rw [pow_add]
      nlinarith [abs_add_le s (1 / ((d + 1 : ℕ) : ℝ)), one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        (n := 2 * b), (abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((d + 1 : ℕ) : ℝ))).symm ▸
          (div_le_one (by positivity)).2 (by exact_mod_cast Nat.le_add_left 1 d),
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_size_self d :
          (d : ℝ) + 1 ≤ (2 : ℝ) ^ d.size) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * b))] :
      |s + 1 / ((d + 1 : ℕ) : ℝ)| ≤ (2 : ℝ) ^ (d.size + 2 * b)) (abs_nonneg _)
        (by positivity)).trans <| (pow_add (2 : ℝ) (d * d * b) _).symm ▸
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by nlinarith)
  have he_sz (j : Fin d) : (e j).natAbs.size ≤ bE := D.e_eq j ▸
    babaiRatTarget_entry_size_le (fun r c => Nat.size_le.2 (hB'_lt r c)) htq_abs j.val
  have hW_sz : (lenstraHalfWidth d : ℤ).natAbs.size ≤ 3 * d.size + d + 5 :=
    Int.natAbs_natCast _ ▸ Nat.size_le.2 ((Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_le
      (Nat.mul_lt_mul_of_lt_of_le (by decide : 3 < 2 ^ 2)
        (Nat.pow_le_pow_left (Nat.lt_size_self d).le 2) (by positivity))
      (Nat.lt_size_self d) (by positivity)) (by positivity)).trans_le <| by
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega))
  have hcomb : bU + bE + 3 * d.size + d + 6 ≤ bound := by
    have h4 : (d + 1) ^ 4 = (d * d + 2 * d + 1) ^ 2 := by ring
    dsimp only [bU, bE, bound]
    nlinarith [Nat.mul_le_mul_right b (show (d + 1) * d * (d * d + 1) + (d * d + 2) ≤
        5 * (d + 1) ^ 4 by nlinarith),
      Nat.mul_le_mul_right d.size (show (d + 1) ^ 2 + d + 6 ≤ 5 * (d + 1) ^ 4 by nlinarith)]
  have heLast := he_sz ⟨d - 1, by omega⟩
  exact ⟨fun r c => (hU_all r c).trans (by omega), fun r c => (hUinv_all r c).trans (by omega),
    fun i => if hi : i < d then by
      simpa only [res, D.cand_eq ⟨i, hi⟩, Matrix.mulVec, dotProduct, Fin.sum_univ_def] using
        (Int.size_natAbs_sum_le (l := (List.finRange d).map fun j => U ⟨i, hi⟩ j * e j)
          (b := bU + bE) fun z hz => let ⟨j, _, hj⟩ := List.mem_map.mp hz
            hj ▸ (Int.size_natAbs_mul_le _ _).trans (Nat.add_le_add
              ((by simpa [RowTable.entry] using congrFun (congrFun D.U_tab ⟨i, hi⟩) j) ▸
                hU_all i j.val) (he_sz j))).trans
          (by simpa using (by omega : bU + bE + d.size ≤ bound))
    else (List.getD_eq_default _ _ (by linarith [(lllBabaiBranch_dims origin hM).2.2.2.2.1])).symm ▸
      Nat.zero_le _,
    D.kLo_eq ▸ (Int.size_natAbs_sub_le _ _).trans (by omega),
    D.kHi_eq ▸ (Int.size_natAbs_add_le _ _).trans (by omega)⟩

@[local fun_prop]
private theorem computableInPolyTime_tableDenomProd :
    ComputableInPolyTime tableDenomProd RatTable.enc encNat :=
  rowDenomProd_computableInPolyTime.comp ((ComputableInPolyTime.flatten encRat).comp (by polytime))

@[local fun_prop]
private theorem computableInPolyTime_scaleRatTableToInt {α : Type} {encIn : α ↪ List Bool}
    {M : α → RatTable} {q : α → ℕ} (hM : ComputableInPolyTime M encIn RatTable.enc)
    (hq : ComputableInPolyTime q encIn encNat) :
    ComputableInPolyTime (fun a => scaleRatTableToInt (M a) (q a)) encIn IntTable.enc :=
  IntTable.enc_mk_polyTime (by polytime) (by polytime)
    (computableInPolyTime_tabulateTable (by polytime) (by polytime) (by polytime))

@[local fun_prop]
private theorem computableInPolyTime_intToRatTable {α : Type} {encIn : α ↪ List Bool}
    {T : α → IntTable} (hT : ComputableInPolyTime T encIn IntTable.enc) :
    ComputableInPolyTime (fun a => intToRatTable (T a)) encIn RatTable.enc := by
  polytime [intToRatTable, RowTable.tabulate]

@[local fun_prop]
private theorem computableInPolyTime_ratMulIntTable {α : Type} {encIn : α ↪ List Bool}
    {A : α → RatTable} {B : α → IntTable} (hA : ComputableInPolyTime A encIn RatTable.enc)
    (hB : ComputableInPolyTime B encIn IntTable.enc) :
    ComputableInPolyTime (fun a => ratMulIntTable (A a) (B a)) encIn IntTable.enc :=
  IntTable.enc_mk_polyTime (by polytime) (by polytime)
    (computableInPolyTime_tabulateTable (by polytime) (by polytime) (by polytime))

@[local fun_prop]
private theorem computableInPolyTime_lenstraHalfWidth :
    ComputableInPolyTime lenstraHalfWidth encUnary encNat := by
  have _ := ComputableInPolyTime.binary_two_pow
  polytime [lenstraHalfWidth]

/-- `lllBabaiBranch` is unconditionally computable in deterministic polynomial time. -/
@[fun_prop] theorem computableInPolyTime_lllBabaiBranch :
    ComputableInPolyTime (fun p : List ℚ × RatTable => lllBabaiBranch p.1 p.2)
      (encProd (encList encRat) RatTable.enc) LLLBabaiBranchResult.enc := by
  have _ := Cslib.Circuits.Rational.detRows_polytime
  have _ := computableInPolyTime_lllIntTableCols
  have _ := ratMatrixInvViaSolve_computableInPolyTime
  polytime [lllBabaiBranch, ratTableSquareNonsing]

/-! ### Part 3: Reusable Banaszczyk-Ellipsoid Flatness Theorem -/

private noncomputable def basisOfMatrixCols {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  e.toBasis.map <| LinearEquiv.ofLinearMap (Matrix.toLin e.toBasis e.toBasis B)
    (Matrix.toLin e.toBasis e.toBasis B⁻¹)
    (by rw [← Matrix.toLin_mul, Matrix.mul_nonsing_inv B hu, Matrix.toLin_one])
    (by rw [← Matrix.toLin_mul, Matrix.nonsing_inv_mul B hu, Matrix.toLin_one])

private theorem span_matrix_cols_eq_span_basis {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) :
    Submodule.span ℤ (Set.range fun j : Fin d =>
      (WithLp.toLp 2 fun i : Fin d => B i j : EuclideanSpace ℝ (Fin d))) =
    Submodule.span ℤ (Set.range (basisOfMatrixCols hB)) := by
  refine congrArg (Submodule.span ℤ) (Set.ext fun x => exists_congr fun j => ?_)
  rw [show basisOfMatrixCols hB j = WithLp.toLp 2 fun i => B i j by
    ext i
    simp [basisOfMatrixCols, Matrix.toLin_apply, Matrix.mulVec, dotProduct,
      EuclideanSpace.basisFun_apply, Pi.single_apply]]

private theorem mem_span_matrix_cols_iff {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ Submodule.span ℤ (Set.range fun j : Fin d =>
      (WithLp.toLp 2 fun i : Fin d => B i j : EuclideanSpace ℝ (Fin d))) ↔
    ∃ z : Fin d → ℤ, x = WithLp.toLp 2 (B *ᵥ fun j => (z j : ℝ)) := by
  rw [Submodule.mem_span_range_iff_exists_fun ℤ]
  refine exists_congr fun z => ?_
  have hsum : ∑ j : Fin d, z j • (WithLp.toLp 2 fun i : Fin d => B i j : EuclideanSpace ℝ (Fin d)) =
      WithLp.toLp 2 (B *ᵥ fun j => (z j : ℝ)) := by
    ext i
    simp [WithLp.ofLp_sum, Finset.sum_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [hsum, eq_comm]

private theorem infDist_gt_of_forall_dist_gt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] (u : E) {r : ℝ}
    (hgt : ∀ y ∈ L, r < dist u y) : r < Metric.infDist u (L : Set E) := by
  have hfin : {y : E | y ∈ L ∧ ‖y - u‖ ≤ ‖u‖}.Finite :=
    (Cslib.ForMathlib.ZLattice.finite_mem_and_norm_le L (‖u‖ + ‖u‖)).subset fun y hy =>
      ⟨hy.1, by simpa [sub_add_cancel] using (norm_add_le (y - u) u).trans (by linarith [hy.2])⟩
  obtain ⟨y₀, hy₀, hmin⟩ := Set.exists_min_image _ (dist u) hfin ⟨0, L.zero_mem, by simp⟩
  refine (hgt y₀ hy₀.1).trans_le ((Metric.le_infDist ⟨0, L.zero_mem⟩).2 fun y hy => ?_)
  by_cases hdy : ‖y - u‖ ≤ ‖u‖
  · exact hmin y ⟨hy, hdy⟩
  · have h0 : ‖y₀ - u‖ ≤ ‖u‖ := by simpa [dist_eq_norm'] using hmin 0 ⟨L.zero_mem, by simp⟩
    rw [dist_eq_norm', dist_eq_norm']
    linarith [not_le.1 hdy]

/-- **Banaszczyk-Ellipsoid Flatness Theorem** (atop [Banaszczyk1993], Theorem 2.2,
`Cslib.ForMathlib.ZLattice.minimum_mul_coveringRadius_dual_le`): if
`B_2(p, r) ⊆ M⁻¹(P - v₀) ⊆ B_2(p, R)` (`r > 0`) and `P ∩ ℤ^d = ∅`, then any vector `Mᵀ w`
achieving the first minimum of `Mᵀ(ℤ^d)` (automatically nonzero) satisfies `‖Mᵀ w‖₂ < d / (2 r)`
and `|w · x - w · y| < d * (R / r)` for all `x, y ∈ P`. -/
theorem banaszczyk_ellipsoid_flatness {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0)
    {v₀ : Fin d → ℝ} {p : EuclideanSpace ℝ (Fin d)} {r R : ℝ} (hr : 0 < r) {P : Set (Fin d → ℝ)}
    (hIn : ∀ x : Fin d → ℝ, ‖WithLp.toLp 2 (M⁻¹ *ᵥ (x - v₀)) - p‖ ≤ r → x ∈ P)
    (hOut : ∀ x ∈ P, ‖WithLp.toLp 2 (M⁻¹ *ᵥ (x - v₀)) - p‖ ≤ R)
    (hFree : ∀ z : Fin d → ℤ, (fun i => (z i : ℝ)) ∉ P) {w : Fin d → ℤ}
    (hmin : ‖WithLp.toLp 2 (Mᵀ *ᵥ fun i => (w i : ℝ))‖ =
      ZLattice.minimum (Submodule.span ℤ (Set.range fun j : Fin d =>
        (WithLp.toLp 2 fun i : Fin d => Mᵀ i j : EuclideanSpace ℝ (Fin d))))) :
    ‖WithLp.toLp 2 (Mᵀ *ᵥ fun i => (w i : ℝ))‖ < (d : ℝ) / (2 * r) ∧
      ∀ x ∈ P, ∀ y ∈ P,
        |((fun i => (w i : ℝ)) ⬝ᵥ x) - ((fun i => (w i : ℝ)) ⬝ᵥ y)| < (d : ℝ) * (R / r) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 => by
    subst h0
    exact hFree 0 ((Subsingleton.elim _ _ : (fun i : Fin 0 => ((0 : Fin 0 → ℤ) i : ℝ)) = 0).symm ▸
      hIn 0 ((Subsingleton.elim _ _ : WithLp.toLp 2 _ = p).symm ▸ by simpa using hr.le))
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have hMinv_det : M⁻¹.det ≠ 0 :=
    Matrix.det_nonsing_inv M ▸ congrFun Ring.inverse_eq_inv' M.det ▸ inv_ne_zero hM
  set mw : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Mᵀ *ᵥ fun i => (w i : ℝ))
  let φ (x : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (M⁻¹ *ᵥ (x - v₀)) - p
  let L := Submodule.span ℤ (Set.range (basisOfMatrixCols hMinv_det))
  have hL_eq : L = _ := (span_matrix_cols_eq_span_basis hMinv_det).symm
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin d))) L
  have : DiscreteTopology D := ZLattice.discreteTopology_dualSubmodule L
  have : IsZLattice ℝ D := ZLattice.isZLattice_dualSubmodule L
  have hD_eq : D = Submodule.span ℤ (Set.range fun j : Fin d =>
      (WithLp.toLp 2 fun i : Fin d => Mᵀ i j : EuclideanSpace ℝ (Fin d))) := by
    rw [show D = LinearMap.BilinForm.dualSubmodule (innerₗ _) L from rfl, hL_eq]
    simpa only [Matrix.nonsing_inv_nonsing_inv M hu] using
      ZLattice.dualSubmodule_span_matrix_cols hMinv_det
  let u : EuclideanSpace ℝ (Fin d) := p + WithLp.toLp 2 (M⁻¹ *ᵥ v₀)
  have hcov : r < Cslib.ForMathlib.ZLattice.coveringRadius L :=
    (infDist_gt_of_forall_dist_gt L u fun y hy => by
      obtain ⟨z, rfl⟩ := (mem_span_matrix_cols_iff M⁻¹ y).1 (hL_eq ▸ hy)
      exact lt_of_not_ge fun hle => hFree z (hIn _ (by
        change ‖φ (fun i => (z i : ℝ))‖ ≤ r
        rw [show φ (fun i => (z i : ℝ)) = WithLp.toLp 2 (M⁻¹ *ᵥ fun j => (z j : ℝ)) - u from
          PiLp.ext fun i => by
            simp only [φ, u, PiLp.sub_apply, PiLp.add_apply, Matrix.mulVec_sub, Pi.sub_apply]
            ring, ← dist_eq_norm']
        exact hle))).trans_le (Cslib.ForMathlib.ZLattice.infDist_le_coveringRadius L u)
  have htrans := Cslib.ForMathlib.ZLattice.minimum_mul_coveringRadius_dual_le D
  rw [ZLattice.dualSubmodule_dualSubmodule L, finrank_euclideanSpace_fin, hD_eq, ← hmin] at htrans
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace_fin])
  have hw_pos : 0 < ‖mw‖ := hmin ▸ hD_eq ▸ ZLattice.minimum_pos (ZLattice.ne_bot D)
  have hnorm_lt : ‖mw‖ < (d : ℝ) / (2 * r) :=
    (lt_div_iff₀ (by positivity)).2 (by linarith [mul_lt_mul_of_pos_left hcov hw_pos])
  refine ⟨hnorm_lt, fun x hx y hy => ?_⟩
  have hR_pos : 0 < R := by
    let x₁ := M *ᵥ WithLp.ofLp (p + r • EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd_pos⟩) + v₀
    have hv : ‖φ x₁‖ = r := by
      simp [φ, x₁, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hu, norm_smul, abs_of_pos hr]
    exact hr.trans_le (hv ▸ hOut x₁ (hIn x₁ hv.le))
  have hinner : ((fun i => (w i : ℝ)) ⬝ᵥ x) - ((fun i => (w i : ℝ)) ⬝ᵥ y) =
      inner ℝ mw (φ x - φ y) := by
    rw [show φ x - φ y = WithLp.toLp 2 (M⁻¹ *ᵥ (x - y)) from
        PiLp.ext fun i => by simp [φ, Matrix.mulVec_sub], PiLp.inner_apply, ← dotProduct_sub]
    have hdot : (M⁻¹ *ᵥ (x - y)) ⬝ᵥ (Mᵀ *ᵥ fun k => (w k : ℝ)) =
        (fun k => (w k : ℝ)) ⬝ᵥ (x - y) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hu, Matrix.one_mulVec, dotProduct_comm]
    simpa only [mw, RCLike.inner_apply, conj_trivial, dotProduct] using hdot.symm
  exact ((Real.norm_eq_abs _ ▸ hinner ▸ norm_inner_le_norm (𝕜 := ℝ) mw (φ x - φ y)).trans
    (mul_le_mul_of_nonneg_left (by linarith [norm_sub_le (φ x) (φ y), hOut x hx, hOut y hy])
      hw_pos.le)).trans_lt
    ((mul_lt_mul_of_pos_right hnorm_lt (by positivity : 0 < 2 * R)).trans_eq
      (by field_simp [hr.ne']))

/-- **Existential Banaszczyk-Ellipsoid Flatness Theorem:** every lattice-point-free set `P`
sandwiched as `B_2(p, r) ⊆ M⁻¹(P - v₀) ⊆ B_2(p, R)` (`r > 0`) admits a nonzero integer direction
`w ∈ ℤ^d \ {0}` achieving the dual lattice first minimum with `‖Mᵀ w‖₂ < d / (2 r)` and
`width_w(P) < d * (R / r)`. -/
theorem exists_banaszczyk_flat_direction {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0)
    {v₀ : Fin d → ℝ} {p : EuclideanSpace ℝ (Fin d)} {r R : ℝ} (hr : 0 < r) {P : Set (Fin d → ℝ)}
    (hIn : ∀ x : Fin d → ℝ, ‖WithLp.toLp 2 (M⁻¹ *ᵥ (x - v₀)) - p‖ ≤ r → x ∈ P)
    (hOut : ∀ x ∈ P, ‖WithLp.toLp 2 (M⁻¹ *ᵥ (x - v₀)) - p‖ ≤ R)
    (hFree : ∀ z : Fin d → ℤ, (fun i => (z i : ℝ)) ∉ P) :
    ∃ w : Fin d → ℤ, w ≠ 0 ∧
      ‖WithLp.toLp 2 (Mᵀ *ᵥ fun i => (w i : ℝ))‖ =
        ZLattice.minimum (Submodule.span ℤ (Set.range fun j : Fin d =>
          (WithLp.toLp 2 fun i : Fin d => Mᵀ i j : EuclideanSpace ℝ (Fin d)))) ∧
      ‖WithLp.toLp 2 (Mᵀ *ᵥ fun i => (w i : ℝ))‖ < (d : ℝ) / (2 * r) ∧
      ∀ x ∈ P, ∀ y ∈ P,
        |((fun i => (w i : ℝ)) ⬝ᵥ x) - ((fun i => (w i : ℝ)) ⬝ᵥ y)| < (d : ℝ) * (R / r) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 => by
    subst h0
    exact hFree 0 ((Subsingleton.elim _ _ : (fun i : Fin 0 => ((0 : Fin 0 → ℤ) i : ℝ)) = 0).symm ▸
      hIn 0 ((Subsingleton.elim _ _ : WithLp.toLp 2 _ = p).symm ▸ by simpa using hr.le))
  let D := Submodule.span ℤ (Set.range (basisOfMatrixCols (Matrix.det_transpose M ▸ hM)))
  have hD_eq : D = _ := (span_matrix_cols_eq_span_basis (Matrix.det_transpose M ▸ hM)).symm
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace_fin])
  obtain ⟨v, hvD, hv0, hvmin⟩ := ZLattice.exists_norm_eq_minimum (ZLattice.ne_bot D)
  obtain ⟨w, rfl⟩ := (mem_span_matrix_cols_iff Mᵀ v).1 (hD_eq ▸ hvD)
  have hw : w ≠ 0 := fun h0 => hv0 (PiLp.ext fun i => by simp [h0, Matrix.mulVec, dotProduct])
  have h := banaszczyk_ellipsoid_flatness hM hr hIn hOut hFree (hD_eq ▸ hvmin)
  exact ⟨w, hw, hD_eq ▸ hvmin, h.1, h.2⟩

/-! ### Part 4: Concrete non-vacuity and boundary witnesses -/

/-- Concrete 2D `babaiRatTarget` witness on a sheared basis and rational target `[5/2, 1/3]`. -/
private example :
    let B : Matrix (Fin 2) (Fin 2) ℤ := ![![1, -2], ![1, 1]]
    let t : List ℚ := [5 / 2, 1 / 3]
    let e := babaiRatTarget (RowTable.ofMatrix B) t
    e.length = 2 ∧ IsNearestPlane (realCols B) (ratToEuclidean fun i : Fin 2 => t.getD i.val 0)
        (intToEuclidean (B *ᵥ fun j : Fin 2 => e.getD j.val 0)) :=
  ⟨(length_babaiRatTarget (RowTable.ofMatrix ![![1, -2], ![1, 1]]) [5 / 2, 1 / 3]).trans
      (RowTable.numCols_ofMatrix _),
    babaiRatTarget_isNearestPlane ![![1, -2], ![1, 1]] (by decide) [5 / 2, 1 / 3]⟩

/-- Concrete 2D `lllBabaiBranch` witness on a non-integral rational matrix with denominator `3`. -/
private example :
    let M_inv : Matrix (Fin 2) (Fin 2) ℚ := ![![10 / 3, 7 / 3], ![1 / 3, 1 / 3]]
    let res := lllBabaiBranch [1 / 2, -1 / 4] (RowTable.ofMatrix M_inv)
    res.unimodular.WellFormed ∧ res.unimodularInv.WellFormed ∧ res.candidate.length = 2 ∧
      res.kHi - res.kLo = 2 * (lenstraHalfWidth 2 : ℤ) ∧
      ofLists 2 2 res.unimodular.rows * ofLists 2 2 res.unimodularInv.rows = 1 ∧
      |(ofLists 2 2 res.unimodular.rows).det| = 1 := by
  let M_inv : Matrix (Fin 2) (Fin 2) ℚ := ![![10 / 3, 7 / 3], ![1 / 3, 1 / 3]]
  have hdet : M_inv.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    norm_num [M_inv]
  exact ⟨(lllBabaiBranch_wellFormed _ _).1, (lllBabaiBranch_wellFormed _ _).2,
    (lllBabaiBranch_dims _ hdet).2.2.2.2.1,
    (lllBabaiBranch_dims _ hdet).2.2.2.2.2,
    (lllBabaiBranch_unimodular (by decide) _ hdet).1,
    (lllBabaiBranch_unimodular (by decide) _ hdet).2.2.1⟩

/-- Concrete 1D Banaszczyk-ellipsoid flatness witness on the lattice-free interval `[1/4, 3/4]`. -/
private example :
    ∃ w : Fin 1 → ℤ, w ≠ 0 ∧
      ‖WithLp.toLp 2 ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *ᵥ fun i => (w i : ℝ))‖ < 2 ∧
      ∀ x ∈ {v : Fin 1 → ℝ | 1 / 4 ≤ v 0 ∧ v 0 ≤ 3 / 4},
        ∀ y ∈ {v : Fin 1 → ℝ | 1 / 4 ≤ v 0 ∧ v 0 ≤ 3 / 4},
          |((fun i => (w i : ℝ)) ⬝ᵥ x) - ((fun i => (w i : ℝ)) ⬝ᵥ y)| < 1 := by
  obtain ⟨w, hw, _, h1, h2⟩ := exists_banaszczyk_flat_direction
    (M := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (by simp) (v₀ := 0)
    (p := WithLp.toLp 2 fun _ => (1 / 2 : ℝ)) (r := 1 / 4) (R := 1 / 4) (by norm_num)
    (P := {v : Fin 1 → ℝ | 1 / 4 ≤ v 0 ∧ v 0 ≤ 3 / 4})
    (fun x hx => abs_le.1 (by
      simpa [EuclideanSpace.norm_eq, Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using hx) |>
        fun h => ⟨by linarith, by linarith⟩)
    (fun x hx => by
      simpa [EuclideanSpace.norm_eq, Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using
        abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (fun z hz => (le_or_gt (z 0) 0).elim
      (fun h => by linarith [hz.1, Int.cast_nonpos (R := ℝ).2 h])
      (fun h => by linarith [hz.2, show (1 : ℝ) ≤ (z 0 : ℝ) by exact_mod_cast h]))
  exact ⟨w, hw, h1.trans_eq (by norm_num), fun x hx y hy => (h2 x hx y hy).trans_eq (by norm_num)⟩

/-- Boundary fallback witnesses on singular and 0D inputs. -/
private example :
    let sing : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 2], ![2, 4]]
    babaiRatTarget (RowTable.ofMatrix sing) [1, 2] = [0, 0] ∧
      (lllBabaiBranch [] (RowTable.tabulate 0 0 fun _ _ => 0)).candidate = [] :=
  ⟨babaiRatTarget_of_singular (by decide) [1, 2], by rw [lllBabaiBranch_of_zero_rows _ rfl]⟩

end Cslib.Algorithms.IntegerProgramming
