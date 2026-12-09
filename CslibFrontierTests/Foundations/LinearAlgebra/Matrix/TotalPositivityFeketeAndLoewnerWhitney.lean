/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalPositivityFeketeAndLoewnerWhitney
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete witnesses and axiom guards for `TotalPositivityFeketeAndLoewnerWhitney`

Ordinary-`import` client verification covering all 29 public theorems of
`CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalPositivityFeketeAndLoewnerWhitney` over
`ZMod 2`, `ZMod 4`, `ℤ`, and `ℚ`, including:
* All-`CommRing` Cauchy–Binet (`orderedMinor_mul`) and Desnanot–Jacobi (`desnanot_jacobi_det`)
  over `ZMod 2`, `ZMod 4`, and `ℚ`.
* Total positivity and nonnegativity closure, sharpness of `min m n ≤ p`, and checkerboard inverse.
* Exact `m * n` count of initial-contiguous pairs, Fekete and Gasca–Peña criteria, and `3 × 3`
  total-nonnegativity counterexamples.
* Explicit all-`1` Loewner–Whitney factorization of `pascalMatrix ℚ 4 4` and uniqueness.
* Schoenberg–Gantmacher–Krein strong and weak variation-diminishing witnesses.
* Vandermonde, generalized `ℕ`-exponent alternant, `4 × 4` Hilbert / Cauchy (`det = 1 / 6048000`),
  and Pascal matrix witnesses, plus `#guard_msgs` axiom checks on all 29 public theorems.
-/

assert_not_exists Real

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.LinearAlgebra.Matrix.TotalPositivityFeketeAndLoewnerWhitney

open Finset _root_.Matrix Cslib.LinearAlgebra.TotalPositivity
open scoped BigOperators Matrix

/-! ### 1. All-`CommRing` Cauchy–Binet, Desnanot–Jacobi, and TP/TN closure -/

private def sampleZMod4A : Matrix (Fin 3) (Fin 3) (ZMod 4) :=
  !![1, 2, 1; 2, 1, 3; 1, 3, 2]

private def sampleZMod4B : Matrix (Fin 3) (Fin 3) (ZMod 4) :=
  !![3, 1, 2; 1, 2, 1; 2, 3, 1]

private def sampleZMod2 : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![1, 1, 0; 1, 0, 1; 0, 1, 1]

example :
    orderedMinor (sampleZMod4A * sampleZMod4B) {0, 2} {0, 1} (by decide) =
      ∑ S ∈ ((Finset.univ : Finset (Fin 3)).powersetCard ({0, 2} : Finset (Fin 3)).card).attach,
        orderedMinor sampleZMod4A {0, 2} S.val
          (Finset.mem_powersetCard.mp S.property).right.symm *
        orderedMinor sampleZMod4B S.val {0, 1}
          ((Finset.mem_powersetCard.mp S.property).right.trans (by decide)) :=
  orderedMinor_mul sampleZMod4A sampleZMod4B {0, 2} {0, 1} (by decide)

example :
    let dropFirst : Fin 2 → Fin 3 := Fin.succ
    let dropLast : Fin 2 → Fin 3 := Fin.castSucc
    let dropBoth : Fin 1 → Fin 3 := fun i => (Fin.castSucc i).succ
    sampleZMod4A.det * (sampleZMod4A.submatrix dropBoth dropBoth).det =
      (sampleZMod4A.submatrix dropFirst dropFirst).det *
          (sampleZMod4A.submatrix dropLast dropLast).det -
        (sampleZMod4A.submatrix dropFirst dropLast).det *
          (sampleZMod4A.submatrix dropLast dropFirst).det :=
  desnanot_jacobi_det sampleZMod4A

example :
    let dropFirst : Fin 2 → Fin 3 := Fin.succ
    let dropLast : Fin 2 → Fin 3 := Fin.castSucc
    let dropBoth : Fin 1 → Fin 3 := fun i => (Fin.castSucc i).succ
    sampleZMod2.det * (sampleZMod2.submatrix dropBoth dropBoth).det =
      (sampleZMod2.submatrix dropFirst dropFirst).det *
          (sampleZMod2.submatrix dropLast dropLast).det -
        (sampleZMod2.submatrix dropFirst dropLast).det *
          (sampleZMod2.submatrix dropLast dropFirst).det :=
  desnanot_jacobi_det sampleZMod2

example :
    ∃ (A : Matrix (Fin 2) (Fin 1) ℚ) (B : Matrix (Fin 1) (Fin 2) ℚ),
      IsTotallyPositive A ∧ IsTotallyPositive B ∧ ¬ IsTotallyPositive (A * B) :=
  exists_isTotallyPositive_mul_not_of_lt

example :
    let P3 := pascalMatrix ℚ 3 3
    let J : Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonal fun i => (-1 : ℚ) ^ i.val
    IsTotallyPositive (P3 * P3) ∧
      IsTotallyPositive P3.transpose ∧
      IsTotallyPositive (P3.submatrix Fin.rev Fin.rev) ∧
      IsTotallyPositive (Matrix.diagonal ![1, 2, 3] * P3 * Matrix.diagonal ![2, 1, 4]) ∧
      IsUnit P3.det ∧ IsTotallyPositive (J * P3⁻¹ * J) := by
  have hP3 : IsTotallyPositive (pascalMatrix ℚ 3 3) := isTotallyPositive_pascalMatrix ℚ 3 3
  refine ⟨hP3.mul le_rfl hP3, hP3.transpose, hP3.rev_submatrix, ?_, hP3.checkerboard_inv⟩
  refine hP3.diagonal_mul_diagonal ?_ ?_ <;> (intro i; fin_cases i <;> norm_num)

example :
    let A := pascalMatrix ℚ 2 1
    let B := pascalMatrix ℚ 1 2
    IsTotallyNonnegative (A * B) ∧ IsTotallyNonnegative (A * B).transpose := by
  have hA : IsTotallyNonnegative (pascalMatrix ℚ 2 1) :=
    (isTotallyPositive_pascalMatrix ℚ 2 1).isTotallyNonnegative
  have hB : IsTotallyNonnegative (pascalMatrix ℚ 1 2) :=
    (isTotallyPositive_pascalMatrix ℚ 1 2).isTotallyNonnegative
  exact ⟨hA.mul hB, (hA.mul hB).transpose⟩

/-! ### 2. Fekete, Gasca–Peña, `m * n` count, and `3 × 3` TN failure witnesses -/

example :
    ((Finset.univ : Finset (Finset (Fin 3) × Finset (Fin 4))).filter fun p =>
      p.fst.card = p.snd.card ∧ p.fst.Nonempty ∧
      IsContiguousFinset p.fst ∧ IsContiguousFinset p.snd ∧
      (IsInitialFinset p.fst ∨ IsInitialFinset p.snd)).card = 12 :=
  card_initialContiguousPairs 3 4

example :
    (∀ (I : Finset (Fin 3)) (J : Finset (Fin 3)) (hIJ : I.card = J.card),
      I.Nonempty → IsContiguousFinset I → IsContiguousFinset J →
      0 < orderedMinor (pascalMatrix ℚ 3 3) I J hIJ) ∧
    (∀ (I : Finset (Fin 3)) (J : Finset (Fin 3)) (hIJ : I.card = J.card),
      I.Nonempty → IsContiguousFinset I → IsContiguousFinset J →
      (IsInitialFinset I ∨ IsInitialFinset J) →
      0 < orderedMinor (pascalMatrix ℚ 3 3) I J hIJ) :=
  ⟨(isTotallyPositive_iff_contiguous (pascalMatrix ℚ 3 3)).mp
      (isTotallyPositive_pascalMatrix ℚ 3 3),
    (isTotallyPositive_iff_initialContiguous (pascalMatrix ℚ 3 3)).mp
      (isTotallyPositive_pascalMatrix ℚ 3 3)⟩

private theorem orderedMinor_sample2x2_pos :
    let M : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 1, 3]
    ∀ (I J : Finset (Fin 2)) (hIJ : I.card = J.card), I.Nonempty →
      0 < orderedMinor M I J hIJ := by
  intro M I J hIJ hIne
  have hle : I.card ≤ 2 := by simpa [Fintype.card_fin] using Finset.card_le_univ I
  have hpos : 1 ≤ I.card := Finset.card_pos.mpr hIne
  have hcases : I.card = 1 ∨ I.card = 2 := by omega
  rcases hcases with h1 | h2
  · unfold orderedMinor
    rw [← Matrix.det_submatrix_equiv_self (finCongr h1).symm, Matrix.det_fin_one]
    have hEntry : ∀ a b : Fin 2, 0 < M a b := fun a b => by
      fin_cases a <;> fin_cases b <;> norm_num [M]
    exact hEntry _ _
  · unfold orderedMinor
    have hIuniv : I = Finset.univ := Finset.eq_univ_of_card I (by simpa [Fintype.card_fin] using h2)
    have hJuniv : J = Finset.univ :=
      Finset.eq_univ_of_card J (by simpa [Fintype.card_fin] using hIJ.symm.trans h2)
    rw [← Matrix.det_submatrix_equiv_self (finCongr h2).symm]
    have hsub : (M.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).submatrix
        (finCongr h2).symm (finCongr h2).symm = M := by
      have hcastI : ∀ a : Fin 2, I.orderEmbOfFin rfl ((finCongr h2).symm a) = a := fun a =>
        congrFun
          ((Finset.orderEmbOfFin_unique h2
            (fun x => Finset.orderEmbOfFin_mem I rfl ((finCongr h2).symm x))
            (fun _ _ h => (I.orderEmbOfFin rfl).strictMono h)).trans
          (Finset.orderEmbOfFin_unique h2
            (fun x => by rw [hIuniv]; exact Finset.mem_univ x) strictMono_id).symm) a
      have hcastJ : ∀ b : Fin 2, J.orderEmbOfFin hIJ.symm ((finCongr h2).symm b) = b := fun b =>
        congrFun
          ((Finset.orderEmbOfFin_unique (hIJ.symm.trans h2)
            (fun x => Finset.orderEmbOfFin_mem J hIJ.symm ((finCongr h2).symm x))
            (fun _ _ h => (J.orderEmbOfFin hIJ.symm).strictMono h)).trans
          (Finset.orderEmbOfFin_unique (hIJ.symm.trans h2)
            (fun x => by rw [hJuniv]; exact Finset.mem_univ x) strictMono_id).symm) b
      ext a b
      simp only [Matrix.submatrix_apply, hcastI, hcastJ]
    rw [hsub, Matrix.det_fin_two]
    norm_num [M]

example :
    let M : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 1, 3]
    IsTotallyPositive M ∧ IsTotallyPositive M ∧ IsTotallyPositive (pascalMatrix ℚ 3 3) := by
  refine ⟨(isTotallyPositive_iff_contiguous !![(1 : ℚ), 1; 1, 3]).mpr ?_,
    (isTotallyPositive_iff_initialContiguous !![(1 : ℚ), 1; 1, 3]).mpr ?_,
    (isTotallyPositive_iff_initialContiguous (pascalMatrix ℚ 3 3)).mpr ?_⟩
  · intro I J hIJ hIne _ _
    exact orderedMinor_sample2x2_pos I J hIJ hIne
  · intro I J hIJ hIne _ _ _
    exact orderedMinor_sample2x2_pos I J hIJ hIne
  · intro I J hIJ _ hIc hJc hinit
    rw [orderedMinor_pascalMatrix_initial I J hIJ hIc hJc hinit]
    exact zero_lt_one

example :
    (∃ A : Matrix (Fin 3) (Fin 3) ℚ,
      (∀ I J hIJ, I.Nonempty → IsContiguousFinset I → IsContiguousFinset J →
        (IsInitialFinset I ∨ IsInitialFinset J) → 0 ≤ orderedMinor A I J hIJ) ∧
      ∃ I J hIJ, IsContiguousFinset I ∧ IsContiguousFinset J ∧ orderedMinor A I J hIJ < 0) ∧
    (∃ B : Matrix (Fin 3) (Fin 3) ℚ,
      (∀ I J hIJ, I.Nonempty → IsContiguousFinset I → IsContiguousFinset J →
        0 ≤ orderedMinor B I J hIJ) ∧
      ¬ IsTotallyNonnegative B) :=
  exists_contiguous_nonneg_not_isTotallyNonnegative

/-! ### 3. Loewner–Whitney bidiagonal factorization and variation-diminishing -/

private def pascalLW4 : LoewnerWhitneyData 4 ℚ where
  lower _ _ := 1
  diag _ := 1
  upper _ _ := 1

private theorem pascalLW4_spec :
    pascalLW4.IsPositive ∧ pascalLW4.toMatrix = pascalMatrix ℚ 4 4 := by
  refine ⟨⟨fun _ _ => zero_lt_one, fun _ => zero_lt_one, fun _ _ => zero_lt_one⟩, ?_⟩
  have hS : ∀ (i : Fin 3) (M : Matrix (Fin 4) (Fin 4) ℚ) (a b : Fin 4),
      (lowerJacobiShear (n := 4) i (1 : ℚ) * M) a b =
        M a b + if a = ⟨i.val + 1, by omega⟩ then M ⟨i.val, by omega⟩ b else 0 := by
    intro i M a b
    by_cases ha : a = ⟨i.val + 1, by omega⟩
    · subst ha
      simp only [lowerJacobiShear, Matrix.transvection_mul_apply_same, one_mul, ↓reduceIte]
    · simp [lowerJacobiShear, Matrix.transvection, Matrix.add_mul, ha]
  have hr4 : List.finRange 4 = [0, 1, 2, 3] := rfl
  have hr3 : List.finRange 3 = [0, 1, 2] := rfl
  have hr2 : List.finRange 2 = [0, 1] := rfl
  have hr1 : List.finRange 1 = [0] := rfl
  have hr0 : List.finRange 0 = [] := rfl
  have hL :
      (((List.finRange 4).map fun s =>
        ((List.finRange (4 - 1 - s.val)).map fun t =>
          lowerJacobiShear ⟨4 - 2 - t.val, by omega⟩ (pascalLW4.lower s t)).prod).prod) =
      !![(1 : ℚ), 0, 0, 0; 1, 1, 0, 0; 1, 2, 1, 0; 1, 3, 3, 1] := by
    rw [hr4]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one,
      pascalLW4]
    change ((((List.finRange 3).map fun t =>
          lowerJacobiShear (n := 4) ⟨2 - t.val, by omega⟩ (1 : ℚ)).prod) *
        ((((List.finRange 2).map fun t =>
          lowerJacobiShear (n := 4) ⟨2 - t.val, by omega⟩ (1 : ℚ)).prod) *
        (((List.finRange 1).map fun t =>
          lowerJacobiShear (n := 4) ⟨2 - t.val, by omega⟩ (1 : ℚ)).prod *
        ((List.finRange 0).map fun t =>
          lowerJacobiShear (n := 4) ⟨2 - t.val, by omega⟩ (1 : ℚ)).prod))) = _
    rw [hr3, hr2, hr1, hr0]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one]
    ext i j
    simp only [Matrix.mul_assoc, hS]
    fin_cases i <;> fin_cases j <;>
      norm_num [lowerJacobiShear, Matrix.transvection, Matrix.single_apply]
  have hU :
      (((List.finRange 4).reverse.map fun s =>
        ((List.finRange (4 - 1 - s.val)).reverse.map fun t =>
          upperJacobiShear ⟨4 - 2 - t.val, by omega⟩ (pascalLW4.upper s t)).prod).prod) =
      (!![(1 : ℚ), 0, 0, 0; 1, 1, 0, 0; 1, 2, 1, 0; 1, 3, 3, 1]).transpose := by
    have hUT : ∀ (i : Fin 3), upperJacobiShear (n := 4) i (1 : ℚ) =
        (lowerJacobiShear (n := 4) i (1 : ℚ)).transpose := by
      intro i
      ext a b
      fin_cases i <;> fin_cases a <;> fin_cases b <;>
        norm_num [upperJacobiShear, lowerJacobiShear, Matrix.transvection, Matrix.single_apply]
    have hprodT : ∀ L : List (Matrix (Fin 4) (Fin 4) ℚ),
        L.prod.transpose = (L.reverse.map Matrix.transpose).prod := by
      intro L
      induction L with
      | nil => simp
      | cons M rest ih =>
        simp [List.prod_cons, Matrix.transpose_mul, ih, List.reverse_cons, List.map_append,
          List.prod_append]
    rw [← hL, hprodT, ← List.map_reverse, List.map_map]
    congr 1
    refine List.map_congr_left fun s _ => ?_
    simp only [Function.comp_apply, hprodT, ← List.map_reverse, List.map_map]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply, pascalLW4]
    exact hUT _
  unfold LoewnerWhitneyData.toMatrix
  rw [hL, hU]
  have hdiag : Matrix.diagonal pascalLW4.diag = (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
    ext i j; simp [pascalLW4, Matrix.diagonal_apply, Matrix.one_apply]
  rw [hdiag, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pascalMatrix, Matrix.mul_apply, Fin.sum_univ_four, Nat.choose] <;> norm_num

example :
    IsTotallyPositive (pascalMatrix ℚ 4 4) ∧
      (∃ P : LoewnerWhitneyData 4 ℚ,
        P.IsPositive ∧ P.toMatrix = pascalMatrix ℚ 4 4 ∧ P = pascalLW4) := by
  have hTP : IsTotallyPositive (pascalMatrix ℚ 4 4) :=
    (isTotallyPositive_iff_loewnerWhitney (pascalMatrix ℚ 4 4)).mpr
      ⟨pascalLW4, pascalLW4_spec.left, pascalLW4_spec.right⟩
  rcases (isTotallyPositive_iff_loewnerWhitney (pascalMatrix ℚ 4 4)).mp hTP with
    ⟨P, hPpos, hPmat⟩
  exact ⟨hTP, P, hPpos, hPmat,
    LoewnerWhitneyData.eq_of_toMatrix_eq hPpos pascalLW4_spec.left
      (hPmat.trans pascalLW4_spec.right.symm)⟩

example :
    IsTotallyNonnegative pascalLW4.toMatrix ∧
      (∀ Q : LoewnerWhitneyData 4 ℚ,
        Q.IsPositive → Q.toMatrix = pascalLW4.toMatrix → Q = pascalLW4) := by
  have hpos : pascalLW4.IsPositive :=
    ⟨fun _ _ => zero_lt_one, fun _ => zero_lt_one, fun _ _ => zero_lt_one⟩
  have hnn : pascalLW4.IsNonnegative :=
    ⟨fun _ _ => zero_le_one, fun _ => zero_le_one, fun _ _ => zero_le_one⟩
  exact ⟨pascalLW4.isTotallyNonnegative hnn,
    fun Q hQ heq => LoewnerWhitneyData.eq_of_toMatrix_eq hQ hpos heq⟩

example :
    let v : Fin 3 → ℚ := ![1, -3, 2]
    let A := pascalMatrix ℚ 3 3
    strictSignChanges v ≤ maxSignChanges v ∧
      maxSignChanges (A *ᵥ v) ≤ strictSignChanges v ∧
      strictSignChanges (A *ᵥ v) ≤ strictSignChanges v := by
  have hA : IsTotallyPositive (pascalMatrix ℚ 3 3) := isTotallyPositive_pascalMatrix ℚ 3 3
  have hv : (![(1 : ℚ), -3, 2] : Fin 3 → ℚ) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  exact ⟨strictSignChanges_le_maxSignChanges _,
    hA.maxSignChanges_mulVec_le hv,
    hA.isTotallyNonnegative.strictSignChanges_mulVec_le _⟩

example :
    let v : Fin 3 → ℚ := ![2, -3, 1]
    let A : Matrix (Fin 2) (Fin 3) ℚ := pascalMatrix ℚ 2 3
    maxSignChanges (A *ᵥ v) ≤ strictSignChanges v := by
  have hA : IsTotallyPositive (pascalMatrix ℚ 2 3) := isTotallyPositive_pascalMatrix ℚ 2 3
  have hv : (![(2 : ℚ), -3, 1] : Fin 3 → ℚ) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  exact hA.maxSignChanges_mulVec_le hv

/-! ### 4. Vandermonde, alternant, `4 × 4` Hilbert / Cauchy, and Pascal TP atlas -/

example :
    let x : Fin 3 → ℚ := ![1, 2, 3]
    let α : Fin 3 → ℕ := ![0, 2, 5]
    IsTotallyPositive (Matrix.vandermonde x) ∧
      0 < (alternantMatrix x α).det ∧
      IsTotallyPositive (alternantMatrix x α) := by
  have hxpos : ∀ i : Fin 3, (0 : ℚ) < (![1, 2, 3] : Fin 3 → ℚ) i := by
    intro i; fin_cases i <;> norm_num
  have hx : StrictMono (![1, 2, 3] : Fin 3 → ℚ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num
  have hα : StrictMono (![0, 2, 5] : Fin 3 → ℕ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  exact ⟨isTotallyPositive_vandermonde hxpos hx,
    det_alternantMatrix_pos hxpos hx hα,
    isTotallyPositive_alternantMatrix hxpos hx hα⟩

example :
    let x : Fin 4 → ℚ := fun i => (i.val + 1 : ℚ)
    let y : Fin 4 → ℚ := fun j => (j.val : ℚ)
    IsTotallyPositive (ordCauchyMatrix x y) ∧
      (ordCauchyMatrix x y).det = 1 / 6048000 := by
  let x : Fin 4 → ℚ := fun i => (i.val + 1 : ℚ)
  let y : Fin 4 → ℚ := fun j => (j.val : ℚ)
  have hx : StrictMono x := fun i j hij => by
    dsimp [x]; exact_mod_cast Nat.add_lt_add_right hij 1
  have hy : StrictMono y := fun i j hij => by
    dsimp [y]; exact_mod_cast hij
  have hxy : ∀ i j : Fin 4, 0 < x i + y j := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [x, y]
  refine ⟨isTotallyPositive_ordCauchyMatrix hx hy hxy, ?_⟩
  have hdet := det_ordCauchyMatrix x y (fun i j => ne_of_gt (hxy i j))
  have hden : (∏ i : Fin 4, ∏ j : Fin 4, (x i + y j)) = 870912000 := by
    norm_num [x, y, Fin.prod_univ_four]
  have hfil :
      (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.fst < p.snd) =
        {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by
    decide
  have hnum :
      (∏ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.fst < p.snd),
        (x p.snd - x p.fst)) *
      (∏ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.fst < p.snd),
        (y p.snd - y p.fst)) = 144 := by
    rw [hfil]
    norm_num [x, y]
  rw [hden, hnum] at hdet
  have hdiv : (ordCauchyMatrix x y).det = (144 : ℚ) / 870912000 :=
    eq_div_of_mul_eq (by norm_num) hdet
  rw [hdiv]
  norm_num

example :
    orderedMinor (pascalMatrix (ZMod 4) 4 4) {0, 1} {2, 3} (by decide) = 1 ∧
      (pascalMatrix ℤ 4 4).det = 1 ∧
      (pascalMatrix (ZMod 4) 4 4).det = 1 ∧
      IsTotallyPositive (pascalMatrix ℚ 4 4) :=
  ⟨orderedMinor_pascalMatrix_initial {0, 1} {2, 3} (by decide) (by decide) (by decide)
      (Or.inl (by decide)),
    det_pascalMatrix ℤ 4,
    det_pascalMatrix (ZMod 4) 4,
    isTotallyPositive_pascalMatrix ℚ 4 4⟩

/-! ### 5. Standard-axiom guards on all 29 public theorems -/

/--
info: 'Cslib.LinearAlgebra.TotalPositivity.orderedMinor_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.LinearAlgebra.TotalPositivity.orderedMinor_mul

/--
info: 'Cslib.LinearAlgebra.TotalPositivity.desnanot_jacobi_det' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.LinearAlgebra.TotalPositivity.desnanot_jacobi_det

/--
info: 'Cslib.LinearAlgebra.TotalPositivity.IsTotallyPositive.isTotallyNonnegative'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.LinearAlgebra.TotalPositivity.IsTotallyPositive.isTotallyNonnegative

/--
info: 'Cslib.LinearAlgebra.TotalPositivity.IsTotallyNonnegative.mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.LinearAlgebra.TotalPositivity.IsTotallyNonnegative.mul

/--
info: 'Cslib.LinearAlgebra.TotalPositivity.IsTotallyPositive.mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.LinearAlgebra.TotalPositivity.IsTotallyPositive.mul

/--
info: 'Cslib.LinearAlgebra.TotalPositivity.exists_isTotallyPositive_mul_not_of_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.LinearAlgebra.TotalPositivity.exists_isTotallyPositive_mul_not_of_lt

/--
info: 'Cslib.LinearAlgebra.TotalPositivity.IsTotallyPositive.transpose' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.LinearAlgebra.TotalPositivity.IsTotallyPositive.transpose

/--
info: 'Cslib.LinearAlgebra.TotalPositivity.IsTotallyNonnegative.transpose' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.LinearAlgebra.TotalPositivity.IsTotallyNonnegative.transpose

/--
info: 'Cslib.LinearAlgebra.TotalPositivity.IsTotallyPositive.rev_submatrix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.LinearAlgebra.TotalPositivity.IsTotallyPositive.rev_submatrix

/--
info: 'Cslib.LinearAlgebra.TotalPositivity.IsTotallyPositive.diagonal_mul_diagonal'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.LinearAlgebra.TotalPositivity.IsTotallyPositive.diagonal_mul_diagonal

/--
info: 'Cslib.LinearAlgebra.TotalPositivity.IsTotallyPositive.checkerboard_inv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.LinearAlgebra.TotalPositivity.IsTotallyPositive.checkerboard_inv

/--
info: 'Cslib.LinearAlgebra.TotalPositivity.card_initialContiguousPairs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.LinearAlgebra.TotalPositivity.card_initialContiguousPairs

/--
info: 'Cslib.LinearAlgebra.TotalPositivity.isTotallyPositive_iff_contiguous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.LinearAlgebra.TotalPositivity.isTotallyPositive_iff_contiguous

/--
info: 'Cslib.LinearAlgebra.TotalPositivity.isTotallyPositive_iff_initialContiguous'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.LinearAlgebra.TotalPositivity.isTotallyPositive_iff_initialContiguous

/--
info: 'Cslib.LinearAlgebra.TotalPositivity.exists_contiguous_nonneg_not_isTotallyNonnegative'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.LinearAlgebra.TotalPositivity.exists_contiguous_nonneg_not_isTotallyNonnegative

/--
info: 'Cslib.LinearAlgebra.TotalPositivity.LoewnerWhitneyData.isTotallyNonnegative'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.LinearAlgebra.TotalPositivity.LoewnerWhitneyData.isTotallyNonnegative

/--
info: 'Cslib.LinearAlgebra.TotalPositivity.isTotallyPositive_iff_loewnerWhitney' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.LinearAlgebra.TotalPositivity.isTotallyPositive_iff_loewnerWhitney

/--
info: 'Cslib.LinearAlgebra.TotalPositivity.LoewnerWhitneyData.eq_of_toMatrix_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.LinearAlgebra.TotalPositivity.LoewnerWhitneyData.eq_of_toMatrix_eq

/--
info: 'Cslib.LinearAlgebra.TotalPositivity.strictSignChanges_le_maxSignChanges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.LinearAlgebra.TotalPositivity.strictSignChanges_le_maxSignChanges

/--
info: 'Cslib.LinearAlgebra.TotalPositivity.IsTotallyPositive.maxSignChanges_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.LinearAlgebra.TotalPositivity.IsTotallyPositive.maxSignChanges_mulVec_le

/--
info: 'Cslib.LinearAlgebra.TotalPositivity.IsTotallyNonnegative.strictSignChanges_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.LinearAlgebra.TotalPositivity.IsTotallyNonnegative.strictSignChanges_mulVec_le

/--
info: 'Cslib.LinearAlgebra.TotalPositivity.isTotallyPositive_vandermonde' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.LinearAlgebra.TotalPositivity.isTotallyPositive_vandermonde

/--
info: 'Cslib.LinearAlgebra.TotalPositivity.det_alternantMatrix_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.LinearAlgebra.TotalPositivity.det_alternantMatrix_pos

/--
info: 'Cslib.LinearAlgebra.TotalPositivity.isTotallyPositive_alternantMatrix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.LinearAlgebra.TotalPositivity.isTotallyPositive_alternantMatrix

/--
info: 'Cslib.LinearAlgebra.TotalPositivity.det_ordCauchyMatrix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.LinearAlgebra.TotalPositivity.det_ordCauchyMatrix

/--
info: 'Cslib.LinearAlgebra.TotalPositivity.isTotallyPositive_ordCauchyMatrix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.LinearAlgebra.TotalPositivity.isTotallyPositive_ordCauchyMatrix

/--
info: 'Cslib.LinearAlgebra.TotalPositivity.orderedMinor_pascalMatrix_initial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.LinearAlgebra.TotalPositivity.orderedMinor_pascalMatrix_initial

/--
info: 'Cslib.LinearAlgebra.TotalPositivity.det_pascalMatrix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.LinearAlgebra.TotalPositivity.det_pascalMatrix

/--
info: 'Cslib.LinearAlgebra.TotalPositivity.isTotallyPositive_pascalMatrix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.LinearAlgebra.TotalPositivity.isTotallyPositive_pascalMatrix

end CslibFrontierTests.Foundations.LinearAlgebra.Matrix.TotalPositivityFeketeAndLoewnerWhitney
