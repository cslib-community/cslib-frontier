/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.SingularValueWeyl
public import Mathlib.Data.Matrix.Basic

import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import Mathlib.Tactic.Linarith

/-!
# Quality of secret vectors for `extLWE`

Formalizes the secret-quality definitions and Claim 4.6 from Section 4.2 (p. 15) of Brakerski,
Langlois, Peikert, Regev, and Stehlé ([BrakerskiLangloisPeikertRegevStehle2013]), adapted from
`anthropics/formal-math` (`QL.Cited.BLPRS13.Extended`, commit
`6bb031d7ecd6f25331359cd20e5d4333f389da9b`) to `cslib-frontier`'s `singularValues` API.

## Main definitions

* `Cslib.Crypto.LWE.ExtendedLWE.dropFirstCol`: submatrix formed by columns `1..m-1` of an
  `m × m` integer matrix `U`.
* `Cslib.Crypto.LWE.ExtendedLWE.IsQualityBasis`, `HasBasisQuality`: Definition 4.5 (`ξ`-quality
  unimodular basis for `z : Fin m → ℤ`; vacuous in the singular-value bound when `m ≤ 1` and
  `ξ < 0`).

## Main results

* `Cslib.Crypto.LWE.ExtendedLWE.hasBasisQuality_binary`: Claim 4.6 (p. 15), proving that every
  binary vector `z : Fin m → ℤ` (`z i ∈ {0, 1}`) has quality `ξ = 2` via permutation and
  upper bidiagonal elimination bounded by Schur's test.

## References

* [Z. Brakerski, A. Langlois, C. Peikert, O. Regev, and D. Stehlé, *Classical Hardness of
  Learning with Errors*][BrakerskiLangloisPeikertRegevStehle2013], Section 4.2 (Definition 4.5,
  Claim 4.6, p. 15 of ePrint 2013/069).
-/

open scoped BigOperators Matrix

namespace Cslib.Crypto.LWE.ExtendedLWE

@[expose] public section

section Quality

/-- Submatrix consisting of columns `1..m-1` of `U : Matrix (Fin m) (Fin m) ℤ`. -/
def dropFirstCol {m : ℕ} (U : Matrix (Fin m) (Fin m) ℤ) :
    Matrix (Fin m) (Fin (m - 1)) ℤ :=
  fun i j => U i ⟨j.val + 1, by have := j.isLt; omega⟩

/-- **Definition 4.5 (explicit basis)** (BLPRS13, p. 15): `U` is a quality-`ξ` unimodular basis for
`z : Fin m → ℤ` if `IsUnit U.det`, columns `1..m-1` of `U` are orthogonal to `z`, and all singular
values of `(dropFirstCol U).map Int.cast` are at most `ξ`. -/
def IsQualityBasis {m : ℕ} (z : Fin m → ℤ) (ξ : ℝ)
    (U : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  IsUnit U.det ∧
    (∀ j : Fin (m - 1), (∑ i : Fin m, z i * dropFirstCol U i j) = 0) ∧
    ∀ k : Fin (Fintype.card (Fin (m - 1))),
      Cslib.ForMathlib.Matrix.singularValues ((dropFirstCol U).map (Int.cast : ℤ → ℝ)) k ≤ ξ

/-- **Definition 4.5** (BLPRS13, p. 15): `z : Fin m → ℤ` has quality `ξ` if there exists
`U : Matrix (Fin m) (Fin m) ℤ` satisfying `IsQualityBasis z ξ U`. -/
def HasBasisQuality {m : ℕ} (z : Fin m → ℤ) (ξ : ℝ) : Prop :=
  ∃ U : Matrix (Fin m) (Fin m) ℤ, IsQualityBasis z ξ U

private noncomputable def binaryPivotPerm {m : ℕ} (z : Fin m → ℤ) : Equiv.Perm (Fin m) :=
  let s : Finset (Fin m) := Finset.univ.filter fun i => z i = 1
  have hcard : s.card + sᶜ.card = m := by rw [Finset.card_add_card_compl, Fintype.card_fin]
  let e1 : ↥s ⊕ ↥sᶜ ≃ Fin m :=
    (s.equivFin.sumCongr sᶜ.equivFin).trans
      (finSumFinEquiv.trans (Fin.castOrderIso hcard).toEquiv)
  let e2 : ↥s ⊕ ↥sᶜ ≃ Fin m :=
    ((Equiv.subtypeEquivRight fun _ => Iff.rfl).sumCongr
      (Equiv.subtypeEquivRight fun x => by simp)).trans (Equiv.Set.sumCompl (s : Set (Fin m)))
  e1.symm.trans e2

private theorem binaryPivotPerm_mem {m : ℕ} (z : Fin m → ℤ) (j : Fin m) :
    binaryPivotPerm z j ∈ (Finset.univ.filter fun i : Fin m => z i = 1) ↔
      j.val < (Finset.univ.filter fun i : Fin m => z i = 1).card := by
  classical
  let s : Finset (Fin m) := Finset.univ.filter fun i => z i = 1
  have hcard : s.card + sᶜ.card = m := by rw [Finset.card_add_card_compl, Fintype.card_fin]
  let e1 : ↥s ⊕ ↥sᶜ ≃ Fin m :=
    (s.equivFin.sumCongr sᶜ.equivFin).trans
      (finSumFinEquiv.trans (Fin.castOrderIso hcard).toEquiv)
  let e2 : ↥s ⊕ ↥sᶜ ≃ Fin m :=
    ((Equiv.subtypeEquivRight fun _ => Iff.rfl).sumCongr
      (Equiv.subtypeEquivRight fun x => by simp)).trans (Equiv.Set.sumCompl (s : Set (Fin m)))
  change e2 (e1.symm j) ∈ s ↔ j.val < s.card
  rcases h : e1.symm j with a | b
  · have hj : j = e1 (Sum.inl a) := by rw [← h, Equiv.apply_symm_apply]
    have hlt : j.val < s.card := by
      have : j.val = (s.equivFin a).val := congrArg Fin.val hj
      exact this ▸ (s.equivFin a).isLt
    have hm : e2 (Sum.inl a) ∈ s := a.property
    simp [hm, hlt]
  · have hj : j = e1 (Sum.inr b) := by rw [← h, Equiv.apply_symm_apply]
    have hge : s.card ≤ j.val := by
      have : j.val = s.card + (sᶜ.equivFin b).val := congrArg Fin.val hj
      omega
    have hm : e2 (Sum.inr b) ∉ s := Finset.mem_compl.mp b.property
    simp [hm, hge]

private def binaryCoreMatrix (m k : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  fun i j => (if i = j then 1 else 0) + (if i.val + 1 = j.val ∧ j.val < k then (-1 : ℤ) else 0)

private lemma binaryCoreMatrix_axisSum_le (m k : ℕ) (isRow : Bool) (x₀ : Fin m) :
    ∑ x : Fin m, |((if isRow then binaryCoreMatrix m k x₀ x else
        binaryCoreMatrix m k x x₀ : ℤ) : ℝ)| ≤ 2 := by
  let P : Fin m → Prop := fun x => if isRow then x₀.val + 1 = x.val else x.val + 1 = x₀.val
  have hle (x : Fin m) :
      |((if isRow then binaryCoreMatrix m k x₀ x else
          binaryCoreMatrix m k x x₀ : ℤ) : ℝ)| ≤
        (if x = x₀ then (1 : ℝ) else 0) + (if P x then 1 else 0) := by
    have hsplit (r c : Fin m) (hdiag : r = c ↔ x = x₀) (hP : r.val + 1 = c.val ↔ P x) :
        |((binaryCoreMatrix m k r c : ℤ) : ℝ)| ≤
          (if x = x₀ then (1 : ℝ) else 0) + (if P x then 1 else 0) := by
      rw [binaryCoreMatrix, Int.cast_add]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [← if_congr hdiag rfl rfl]; split_ifs <;> norm_num
      · refine le_trans ?_ (le_of_eq (if_congr hP rfl rfl))
        by_cases h1 : r.val + 1 = c.val
        · by_cases h2 : c.val < k <;> simp [h1, h2]
        · simp [h1]
    cases isRow
    · exact hsplit x x₀ Iff.rfl (by simp [P])
    · exact hsplit x₀ x eq_comm (by simp [P])
  have hsumP : ∑ x : Fin m, (if P x then (1 : ℝ) else 0) ≤ 1 := by
    by_cases h : ∃ x, P x
    · obtain ⟨a, ha⟩ := h
      rw [Finset.sum_eq_single a (fun b _ hb => ite_eq_right_iff.mpr fun hpb => False.elim <|
        hb (Fin.ext (by cases isRow <;> simp only [P, ↓reduceIte, Bool.false_eq_true] at ha hpb <;>
          omega))) (by simp)]
      simp [ha]
    · simp_all
  calc ∑ x : Fin m, _ ≤ ∑ x : Fin m, ((if x = x₀ then (1 : ℝ) else 0) + if P x then 1 else 0) :=
        Finset.sum_le_sum fun x _ => hle x
    _ = 1 + ∑ x : Fin m, (if P x then (1 : ℝ) else 0) := by rw [Finset.sum_add_distrib]; simp
    _ ≤ 2 := by linarith

open scoped Matrix.Norms.L2Operator in
private lemma binaryCoreMatrix_opNorm_le (m k : ℕ) :
    ‖((binaryCoreMatrix m k).map Int.cast : Matrix (Fin m) (Fin m) ℝ)‖ ≤ 2 := by
  have hsqrt := Matrix.opNorm_toEuclideanCLM_le_sqrt
    ((binaryCoreMatrix m k).map Int.cast : Matrix (Fin m) (Fin m) ℝ) zero_le_two zero_le_two
    (fun i => by simpa using binaryCoreMatrix_axisSum_le m k true i)
    (fun j => by simpa using binaryCoreMatrix_axisSum_le m k false j)
  rw [Matrix.l2_opNorm_toEuclideanCLM] at hsqrt
  simpa [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num] using hsqrt

/-- **Claim 4.6** (BLPRS13, p. 15): every binary vector `z : Fin m → ℤ` (`z i ∈ {0, 1}`) has
basis quality `ξ = 2`. -/
theorem hasBasisQuality_binary {m : ℕ} (z : Fin m → ℤ) (hz : ∀ i, z i ∈ ({0, 1} : Set ℤ)) :
    HasBasisQuality z 2 := by
  classical
  let s := Finset.univ.filter fun i : Fin m => z i = 1
  let π := binaryPivotPerm z
  let B := binaryCoreMatrix m s.card
  let U : Matrix (Fin m) (Fin m) ℤ := B.submatrix π.symm id
  refine ⟨U, ?_, ?_, ?_⟩
  · have hB : B.det = 1 := (Matrix.det_of_isUpperTriangular fun i j (hij : j < i) => by
        simp [B, binaryCoreMatrix, Fin.ne_of_gt hij,
          show ¬ (i.val + 1 = j.val ∧ j.val < s.card) by
            have : j.val < i.val := hij
            omega]).trans (Finset.prod_eq_one fun i _ => by simp [B, binaryCoreMatrix])
    rw [Matrix.det_permute π.symm B, hB, mul_one]
    exact Units.isUnit _
  · intro j
    let j1 : Fin m := ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩
    rw [show (∑ i : Fin m, z i * dropFirstCol U i j) = ∑ i' : Fin m, z (π i') * B i' j1 from
      Fintype.sum_equiv π.symm _ _ fun i => by simp [U, dropFirstCol, B, π, j1]]
    have hpi1 {x : Fin m} (hx : x.val < s.card) : z (π x) = 1 :=
      (Finset.mem_filter.mp ((binaryPivotPerm_mem z x).mpr hx)).2
    rcases lt_or_ge j1.val s.card with hj_lt | hj_ge
    · let j0 : Fin m := ⟨j.val, Nat.lt_of_succ_lt j1.isLt⟩
      simp only [B, binaryCoreMatrix, hj_lt, and_true, mul_add, mul_ite, mul_one, mul_zero,
        mul_neg, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_eq_single j0
          (fun i' _ h2 => ite_eq_right_iff.mpr fun h => absurd (Fin.ext (Nat.succ.inj h)) h2)
          (fun h => absurd (Finset.mem_univ _) h),
        ite_eq_left_iff.mpr fun h => absurd rfl h,
        hpi1 (x := j0) (Nat.lt_of_succ_lt hj_lt), hpi1 hj_lt]
      norm_num
    · have hnot : ¬ j1.val < s.card := not_lt.mpr hj_ge
      simp [B, binaryCoreMatrix, hnot, (hz (π j1)).elim id fun h1 => absurd (Finset.mem_filter.mpr
        ⟨Finset.mem_univ (π j1), h1⟩) fun hm => hnot ((binaryPivotPerm_mem z j1).mp hm)]
  · refine (Cslib.ForMathlib.Matrix.norm_toEuclideanLin_le_iff_singularValues_le _).mp fun v => ?_
    rcases m with _ | m'
    · simp [Subsingleton.elim (Matrix.toEuclideanLin _ v) 0]
    · let w : EuclideanSpace ℝ (Fin (m' + 1)) := WithLp.toLp 2 fun i : Fin (m' + 1) =>
        if h : i.val = 0 then 0
        else v ⟨i.val - 1, Nat.sub_lt_right_of_lt_add (Nat.pos_of_ne_zero h) i.isLt⟩
      have hw_norm : ‖w‖ = ‖v‖ := (sq_eq_sq₀ (norm_nonneg w) (norm_nonneg v)).mp (by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
        simp [w])
      have hmul : (Matrix.toEuclideanLin ((dropFirstCol U).map Int.cast)) v =
          (Matrix.toEuclideanLin (U.map Int.cast)) w := by
        ext i
        change ∑ j : Fin m', ((dropFirstCol U).map Int.cast i j : ℝ) * v j =
          ∑ j : Fin (m' + 1), (U.map Int.cast i j : ℝ) * w j
        rw [Fin.sum_univ_succ]
        simp only [w, dropFirstCol, Fin.val_zero, ↓reduceDIte, mul_zero, zero_add,
          Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, add_tsub_cancel_right,
          Matrix.map_apply]
        exact Finset.sum_congr rfl fun _ _ => rfl
      have hnorm : ‖(Matrix.toEuclideanLin (U.map Int.cast)) w‖ =
          ‖(Matrix.toEuclideanLin (B.map Int.cast)) w‖ := (sq_eq_sq₀ (norm_nonneg _)
        (norm_nonneg _)).mp (by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          exact Fintype.sum_equiv π.symm _ _ fun _ => rfl)
      rw [hmul, hnorm, ← hw_norm]
      open scoped Matrix.Norms.L2Operator in
      exact (Matrix.l2_opNorm_mulVec _ w.ofLp).trans
        (mul_le_mul_of_nonneg_right (binaryCoreMatrix_opNorm_le (m' + 1) s.card) (norm_nonneg w))

end Quality

end

end Cslib.Crypto.LWE.ExtendedLWE
