/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.BranchingProgram.MatrixMultiplicationTimeSpace
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for Matrix Multiplication Time–Space Lower Bounds

Strict-`module` client checks exercising:
* Public unfolding and length lemmas (`matPairInput_inl`, `matPairInput_inr`, `rowMajorList_eq`,
  `length_rowMajorList`, `getElem_rowMajorList`, `encodeMatBits_eq`, `length_encodeMatBits`,
  `encodeMatPair_eq`, `hasSubmatrixRankProperty_iff`);
* Positive and negative `HasSubmatrixRankProperty` witnesses: totally regular Cauchy matrices
  `Matrix.cauchyNat (ZMod 5) 2` and `Matrix.cauchyNat (ZMod 7) 3`, the `ZMod 2` `8 × 8` witness
  `J_8 - I_8` (`HasSubmatrixRankProperty 1 2` and `1 5`), and failure on the `2 × 2` zero matrix;
* Concrete non-trivial `MultiOutputBranchingProgram` witnesses:
  - `n = 1` labeled `ZMod 2` witness (`size = 3, T = 2`) for `matMul_labeled_timeSpace_lower_bound`,
  - `n = 2, p = 1` labeled `ZMod 5` witness for `Matrix.cauchyNat (ZMod 5) 2` instantiating
    `fixedMatMul_labeled_timeSpace_lower_bound_of_isTotallyRegular` (`2 ^ 2 * 1 = 4 ≤ 12 * 2 * 2`),
  - `exists_schoolbook_matMul_program` instantiations (`n = 0, 1, 2`) for
    `matMul_ordered_timeSpace_lower_bound`;
* Native `0`-tape `Turing.MultiTapeTM` `n = 1` `ZMod 2` multiplication witness (`T = 2, s = 0`)
  instantiating both `Turing.MultiTapeTM.matMul_timeSpace_lower_bound` and
  `Turing.MultiTapeTM.matMul_linearSpace_lower_bound`.
-/

public section

namespace CslibFrontierTests.Computability.BranchingProgram.MatrixMultiplicationTimeSpace

open Cslib.BranchingPrograms Matrix

/-! ### 1. Encoding and unfolding sanity checks -/

/-- Concrete `2 × 2` `ZMod 2` checks for `matPairInput`, `rowMajorList`, `encodeMatBits`, and
`encodeMatPair`. -/
theorem witness_encodings :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 0; 1, 1]
    let B : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 1]
    matPairInput A B (.inl (1, 0)) = 1 ∧
    matPairInput A B (.inr (0, 1)) = 1 ∧
    rowMajorList A = [1, 0, 1, 1] ∧
    (rowMajorList A).length = 4 ∧
    (rowMajorList A)[2]'(by rw [length_rowMajorList]; decide) = A 1 0 ∧
    encodeMatBits A = [true, false, true, true] ∧
    (encodeMatBits A).length = 4 ∧
    encodeMatPair A B = [true, false, true, true, false, true, true, true] := by
  intro A B
  refine ⟨matPairInput_inl A B 1 0, matPairInput_inr A B 0 1, ?_, length_rowMajorList A, ?_, ?_,
    length_encodeMatBits A, ?_⟩
  · rw [rowMajorList_eq]
    decide
  · simpa using getElem_rowMajorList A 2 (by decide)
  · rw [encodeMatBits_eq, rowMajorList_eq]
    decide
  · rw [encodeMatPair_eq, encodeMatBits_eq, encodeMatBits_eq, rowMajorList_eq, rowMajorList_eq]
    decide

/-! ### 2. Positive and negative `HasSubmatrixRankProperty` witnesses -/

/-- Positive Cauchy witnesses (`ZMod 5` at `n = 2`, `ZMod 7` at `n = 3`) and negative witness
(the `2 × 2` zero matrix over `ZMod 2`). -/
theorem witness_cauchy_and_zero_submatrixRank :
    (∀ [Fact (Nat.Prime 5)], HasSubmatrixRankProperty (Matrix.cauchyNat (ZMod 5) 2) (2 / 2) 2) ∧
    (∀ [Fact (Nat.Prime 7)], HasSubmatrixRankProperty (Matrix.cauchyNat (ZMod 7) 3) (3 / 2) 2) ∧
    ¬ HasSubmatrixRankProperty (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 5 := by
  refine ⟨?_, ?_, ?_⟩
  · exact hasSubmatrixRankProperty_of_isTotallyRegular
      (Matrix.isTotallyRegular_cauchyNat_zmod (q := 5) (N := 2) (by decide))
  · exact hasSubmatrixRankProperty_of_isTotallyRegular
      (Matrix.isTotallyRegular_cauchyNat_zmod (q := 7) (N := 3) (by decide))
  · rw [hasSubmatrixRankProperty_iff]
    intro h
    have h0 := h Finset.univ Finset.univ (by decide)
    have hzero : (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)).submatrix
        (fun i : (Finset.univ : Finset (Fin 2)) => i.val)
        (fun k : (Finset.univ : Finset (Fin 2)) => k.val) = 0 := by
      ext i k
      rfl
    rw [hzero] at h0
    simp at h0

private def j8MinusI8 : Matrix (Fin 8) (Fin 8) (ZMod 2) := fun i j =>
  if i = j then 0 else 1

private theorem j8MinusI8_ker_eq {E U : Finset (Fin 8)}
    (v : LinearMap.ker (j8MinusI8.submatrix (fun a : E => a.val) (fun b : U => b.val))ᵀ.mulVecLin)
    (j : U) :
    (∑ i : E, v.val i) - (if hj : j.val ∈ E then v.val ⟨j.val, hj⟩ else 0) = 0 := by
  have hv := congrFun (LinearMap.mem_ker.mp v.property) j
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.submatrix_apply, j8MinusI8, Pi.zero_apply] at hv
  have hrewrite :
      (∑ i : E, (if i.val = j.val then (0 : ZMod 2) else 1) * v.val i) =
        (∑ i : E, v.val i) - (if hj : j.val ∈ E then v.val ⟨j.val, hj⟩ else 0) := by
    by_cases hj : j.val ∈ E
    · simp only [hj, ↓reduceDIte]
      have hsplit := Finset.add_sum_erase Finset.univ v.val (Finset.mem_univ (⟨j.val, hj⟩ : E))
      rw [← hsplit, add_sub_cancel_left]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨j.val, hj⟩ : E))]
      simp only [↓reduceIte, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i.val ≠ j.val := fun heq => (Finset.mem_erase.mp hi).1 (Subtype.ext heq)
      simp [hne]
    · simp only [hj, ↓reduceDIte, sub_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hne : i.val ≠ j.val := fun heq => hj (heq ▸ i.property)
      simp [hne]
  rw [← hrewrite]
  exact hv

open scoped Classical in
private theorem j8MinusI8_card_ker_le {E U : Finset (Fin 8)} (hU : 7 ≤ U.card) :
    Fintype.card
      (LinearMap.ker (j8MinusI8.submatrix (fun a : E => a.val) (fun b : U => b.val))ᵀ.mulVecLin) ≤
      Fintype.card (ZMod 2) := by
  classical
  let M := j8MinusI8.submatrix (fun a : E => a.val) (fun b : U => b.val)
  have hUc : (Finset.univ \ U).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
    omega
  by_cases hUE : ∃ j₀ : Fin 8, j₀ ∈ U ∧ j₀ ∉ E
  · obtain ⟨j₀, hj₀U, hj₀E⟩ := hUE
    have hS0 : ∀ v : LinearMap.ker Mᵀ.mulVecLin, (∑ i : E, v.val i) = 0 := fun v => by
      have h := j8MinusI8_ker_eq v ⟨j₀, hj₀U⟩
      simp only [hj₀E, ↓reduceDIte, sub_zero] at h
      exact h
    have hU0 : ∀ (v : LinearMap.ker Mᵀ.mulVecLin) (i : E), i.val ∈ U → v.val i = 0 :=
      fun v i hiU => by
        have h := j8MinusI8_ker_eq v ⟨i.val, hiU⟩
        simp only [i.property, ↓reduceDIte] at h
        rw [hS0 v, zero_sub, neg_eq_zero] at h
        exact h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hUc with hc0 | hc1
    · have hall : ∀ x : Fin 8, x ∈ U := fun x => by
        by_contra hx
        have : 0 < (Finset.univ \ U).card :=
          Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩
        omega
      refine Fintype.card_le_of_injective (fun _ : LinearMap.ker Mᵀ.mulVecLin => (0 : ZMod 2)) ?_
      intro v₁ v₂ _
      exact Subtype.ext <| funext fun i => by rw [hU0 v₁ i (hall _), hU0 v₂ i (hall _)]
    · obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hc1
      refine Fintype.card_le_of_injective (fun v : LinearMap.ker Mᵀ.mulVecLin =>
        if hk : k₀ ∈ E then v.val ⟨k₀, hk⟩ else 0) ?_
      intro v₁ v₂ heq
      apply Subtype.ext
      funext i
      by_cases hiU : i.val ∈ U
      · rw [hU0 v₁ i hiU, hU0 v₂ i hiU]
      · have hi_mem : i.val ∈ ({k₀} : Finset (Fin 8)) := by
          rw [← hk₀]
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiU⟩
        rcases Finset.mem_singleton.mp hi_mem with rfl
        simpa [i.property] using heq
  · push Not at hUE
    refine Fintype.card_le_of_injective (fun v : LinearMap.ker Mᵀ.mulVecLin => ∑ i : E, v.val i) ?_
    intro v₁ v₂ heq
    dsimp only at heq
    apply Subtype.ext
    funext i
    by_cases hiU : i.val ∈ U
    · have h1 := j8MinusI8_ker_eq v₁ ⟨i.val, hiU⟩
      have h2 := j8MinusI8_ker_eq v₂ ⟨i.val, hiU⟩
      simp only [i.property, ↓reduceDIte, sub_eq_zero] at h1 h2
      rw [← h1, ← h2, heq]
    · have heq_erase : ∀ j : E, j ≠ i → v₁.val j = v₂.val j := fun j hji => by
        have hjU : j.val ∈ U := by
          by_contra hjn
          have hsub : ({i.val, j.val} : Finset (Fin 8)) ⊆ Finset.univ \ U := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiU⟩
            · rw [Finset.mem_singleton.mp hx']
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjn⟩
          have hne : i.val ≠ j.val := fun h => hji (Subtype.ext h).symm
          have h2c : 2 ≤ (Finset.univ \ U).card := by
            simpa [Finset.card_pair hne] using Finset.card_le_card hsub
          omega
        have h1 := j8MinusI8_ker_eq v₁ ⟨j.val, hjU⟩
        have h2 := j8MinusI8_ker_eq v₂ ⟨j.val, hjU⟩
        simp only [j.property, ↓reduceDIte, sub_eq_zero] at h1 h2
        rw [← h1, ← h2, heq]
      have hs1 := Finset.add_sum_erase Finset.univ v₁.val (Finset.mem_univ i)
      have hs2 := Finset.add_sum_erase Finset.univ v₂.val (Finset.mem_univ i)
      have hsum_er : ∑ j ∈ Finset.univ.erase i, v₁.val j =
          ∑ j ∈ Finset.univ.erase i, v₂.val j :=
        Finset.sum_congr rfl fun j hj => heq_erase j (Finset.mem_erase.mp hj).1
      rw [← hs1, ← hs2, hsum_er] at heq
      exact add_right_cancel heq

/-- Explicit `ZMod 2` `8 × 8` matrix `J_8 - I_8` satisfies `HasSubmatrixRankProperty` at `(1, 2)`
and `(1, 5)`. -/
theorem witness_j8MinusI8_hasSubmatrixRankProperty :
    ∃ A : Matrix (Fin 8) (Fin 8) (ZMod 2),
      HasSubmatrixRankProperty A 1 2 ∧ HasSubmatrixRankProperty A 1 5 := by
  classical
  refine ⟨j8MinusI8, ?_⟩
  have h2 : HasSubmatrixRankProperty j8MinusI8 1 2 := by
    rw [hasSubmatrixRankProperty_iff]
    intro E U hU
    by_cases hE0 : E.card = 0
    · omega
    · by_cases hE1 : E.card = 1
      · rcases Finset.card_eq_one.mp hE1 with ⟨i, rfl⟩
        have hUe : 1 ≤ (U.erase i).card := by
          by_cases hiU : i ∈ U
          · rw [Finset.card_erase_of_mem hiU]
            omega
          · rw [Finset.erase_eq_of_notMem hiU]
            omega
        obtain ⟨j, hj⟩ := Finset.card_pos.mp hUe
        rcases Finset.mem_erase.mp hj with ⟨hji, hjU⟩
        let M := j8MinusI8.submatrix (fun a : ({i} : Finset (Fin 8)) => a.val) (fun b : U => b.val)
        have hne : M ⟨i, Finset.mem_singleton_self i⟩ ⟨j, hjU⟩ ≠ 0 := by
          simp [M, j8MinusI8, hji.symm]
        have hrk : 1 ≤ M.rank := by
          by_contra h0
          have hbot : LinearMap.range M.mulVecLin = ⊥ :=
            Submodule.finrank_eq_zero.mp (M.finrank_range_mulVecLin.trans (by omega))
          have hmem : M.mulVecLin (Pi.single ⟨j, hjU⟩ 1) ∈
              (⊥ : Submodule (ZMod 2) (({i} : Finset (Fin 8)) → ZMod 2)) :=
            hbot ▸ LinearMap.mem_range_self M.mulVecLin _
          rw [Submodule.mem_bot] at hmem
          have hzero := congrFun hmem ⟨i, Finset.mem_singleton_self i⟩
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite,
            mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            Pi.zero_apply] at hzero
          exact hne hzero
        have hcs : ({i} : Finset (Fin 8)).card = 1 := Finset.card_singleton i
        change ({i} : Finset (Fin 8)).card ≤ 2 * M.rank
        omega
      · let M := j8MinusI8.submatrix (fun a : E => a.val) (fun b : U => b.val)
        have hker := j8MinusI8_card_ker_le (E := E) (U := U) (by omega)
        have hrk_le1 : Module.finrank (ZMod 2) (LinearMap.ker Mᵀ.mulVecLin) ≤ 1 := by
          let b := Module.finBasis (ZMod 2) (LinearMap.ker Mᵀ.mulVecLin)
          have hcb : Fintype.card (LinearMap.ker Mᵀ.mulVecLin) =
              2 ^ Module.finrank (ZMod 2) (LinearMap.ker Mᵀ.mulVecLin) := by
            rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin,
              ZMod.card 2]
          have hpow : (2 : ℕ) ^ Module.finrank (ZMod 2) (LinearMap.ker Mᵀ.mulVecLin) ≤ 2 := by
            rw [← hcb]
            rw [ZMod.card 2] at hker
            exact hker
          by_contra hgt
          have : (2 : ℕ) ^ 2 ≤ 2 ^ Module.finrank (ZMod 2) (LinearMap.ker Mᵀ.mulVecLin) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hrn := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrn
        rw [(Matrix.rank_transpose M).symm, ← Matrix.finrank_range_mulVecLin]
        omega
  exact ⟨h2, by
    rw [hasSubmatrixRankProperty_iff] at h2 ⊢
    intro E U hU
    exact (h2 E U hU).trans (Nat.mul_le_mul_right _ (by decide))⟩

/-! ### 3. Concrete branching-program witnesses (`n = 0, 1, 2`, `p = 1`) and schoolbook UB -/

private def compactOneLabeledBP :
    MultiOutputBranchingProgram ((Fin 1 × Fin 1) ⊕ (Fin 1 × Fin 1)) (ZMod 2)
      ((Fin 1 × Fin 1) × ZMod 2) where
  size := 3
  nodes :=
    .node
      (.node
        (.node .empty (.sink []))
        (.branch (.inr (0, 0)) (fun b => [((0, 0), b)]) (fun _ => 0)))
      (.branch (.inl (0, 0)) (fun a => if a = 0 then [((0, 0), 0)] else []) fun a =>
        if a = 0 then 0 else 1)
  start := 2

private theorem zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  have hv := ZMod.val_lt z
  have h01 : z.val = 0 ∨ z.val = 1 := by omega
  rcases h01 with h0v | h1v
  · left
    rw [← ZMod.natCast_zmod_val z, h0v]
    rfl
  · right
    rw [← ZMod.natCast_zmod_val z, h1v]
    rfl

/-- Concrete `n = 1` labeled `ZMod 2` branching program (`size = 3, T = 2`) instantiating
`matMul_labeled_timeSpace_lower_bound`. -/
theorem witness_compactOneLabeledBP :
    ∃ P : MultiOutputBranchingProgram ((Fin 1 × Fin 1) ⊕ (Fin 1 × Fin 1)) (ZMod 2)
        ((Fin 1 × Fin 1) × ZMod 2),
      P.size = 3 ∧
      P.RunsInTime 2 ∧
      (∀ (A B : Matrix (Fin 1) (Fin 1) (ZMod 2)) (i j : Fin 1) (v : ZMod 2),
        ((i, j), v) ∈ P.eval (matPairInput A B) ↔ v = (A * B) i j) ∧
      1 ^ 3 ≤ 96 * 2 * Nat.clog 2 P.size := by
  have h0_1 : (0 : Fin 1) = Fin.last 0 := rfl
  have h0_2 : (0 : Fin 2) = (Fin.last 0).castSucc := rfl
  have h1_2 : (1 : Fin 2) = Fin.last 1 := rfl
  have h2_3 : (2 : Fin 3) = Fin.last 2 := rfl
  have hT : compactOneLabeledBP.RunsInTime 2 := fun x => by
    dsimp only [compactOneLabeledBP, MultiOutputBranchingProgram.evalTime,
      MultiOutputBranchingProgram.Nodes.evalTime]
    rw [h2_3, Fin.lastCases_last]
    rcases zmod2_eq_zero_or_one (x (.inl (0, 0))) with hx0 | hx1
    · simp only [hx0, ↓reduceIte]
      rw [h0_2, Fin.lastCases_castSucc, Fin.lastCases_last]
      omega
    · simp only [hx1, show (1 : ZMod 2) ≠ 0 from by decide, ↓reduceIte]
      rw [h1_2, Fin.lastCases_last, h0_1, Fin.lastCases_last]
  have hspec :
      ∀ (A B : Matrix (Fin 1) (Fin 1) (ZMod 2)) (i j : Fin 1) (v : ZMod 2),
        ((i, j), v) ∈ compactOneLabeledBP.eval (matPairInput A B) ↔ v = (A * B) i j := by
    intro A B i j v
    have hi0 : i = 0 := Subsingleton.elim i 0
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hi0 hj0
    rcases zmod2_eq_zero_or_one (A 0 0) with ha0 | ha1 <;>
      rcases zmod2_eq_zero_or_one (B 0 0) with hb0 | hb1
    · simp only [compactOneLabeledBP, MultiOutputBranchingProgram.eval,
        MultiOutputBranchingProgram.Nodes.eval, matPairInput_inl, ha0, ↓reduceIte,
        Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
        Finset.sum_singleton]
      rw [h2_3, Fin.lastCases_last, h0_2, Fin.lastCases_castSucc, Fin.lastCases_last]
      simp [Prod.ext_iff]
    · simp only [compactOneLabeledBP, MultiOutputBranchingProgram.eval,
        MultiOutputBranchingProgram.Nodes.eval, matPairInput_inl, ha0, ↓reduceIte,
        Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
        Finset.sum_singleton]
      rw [h2_3, Fin.lastCases_last, h0_2, Fin.lastCases_castSucc, Fin.lastCases_last]
      simp [Prod.ext_iff]
    · simp only [compactOneLabeledBP, MultiOutputBranchingProgram.eval,
        MultiOutputBranchingProgram.Nodes.eval, matPairInput_inl, matPairInput_inr, ha1, hb0,
        show (1 : ZMod 2) ≠ 0 from by decide, ↓reduceIte, Matrix.mul_apply, Finset.univ_unique,
        Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
      rw [h2_3, Fin.lastCases_last, h1_2, Fin.lastCases_last, h0_1, Fin.lastCases_last]
      simp [Prod.ext_iff]
    · simp only [compactOneLabeledBP, MultiOutputBranchingProgram.eval,
        MultiOutputBranchingProgram.Nodes.eval, matPairInput_inl, matPairInput_inr, ha1, hb1,
        show (1 : ZMod 2) ≠ 0 from by decide, ↓reduceIte, Matrix.mul_apply, Finset.univ_unique,
        Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
      rw [h2_3, Fin.lastCases_last, h1_2, Fin.lastCases_last, h0_1, Fin.lastCases_last]
      simp [Prod.ext_iff]
  have hlb := matMul_labeled_timeSpace_lower_bound compactOneLabeledBP hT hspec
  rw [ZMod.card 2] at hlb
  exact ⟨compactOneLabeledBP, rfl, hT, hspec, hlb⟩

private def matVec2Graph (A : Matrix (Fin 2) (Fin 2) (ZMod 5)) :
    MultiOutputBranchingProgram.Graph
      ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 1)) (ZMod 5) ((Fin 2 × Fin 1) × ZMod 5)
      (Option (Option (ZMod 5))) where
  start := some none
  node := fun
    | none => .sink []
    | some none => .branch (.inr (0, 0)) (fun _ => []) (fun b0 => some (some b0))
    | some (some b0) =>
      .branch (.inr (1, 0))
        (fun b1 => [((0, 0), A 0 0 * b0 + A 0 1 * b1), ((1, 0), A 1 0 * b0 + A 1 1 * b1)])
        (fun _ => none)
  rank := fun
    | none => 0
    | some (some _) => 1
    | some none => 2
  rank_lt := fun v _ _ _ _ h => by
    cases v with
    | none => simp at h
    | some o =>
      cases o with
      | none =>
        simp only at h
        cases h
        simp
      | some _ =>
        simp only at h
        cases h
        simp

/-- Concrete `n = 2, p = 1` labeled branching program (`size = 7, T = 2`) computing
`B ↦ Matrix.cauchyNat (ZMod 5) 2 * B`, instantiating
`fixedMatMul_labeled_timeSpace_lower_bound_of_isTotallyRegular` with non-trivial LHS `4`. -/
theorem witness_cauchy2VecBP :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ P : MultiOutputBranchingProgram ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 1)) (ZMod 5)
        ((Fin 2 × Fin 1) × ZMod 5),
      P.size = 7 ∧
      P.RunsInTime 2 ∧
      (∀ B : Matrix (Fin 2) (Fin 1) (ZMod 5), ∀ i j v,
        ((i, j), v) ∈ P.eval (matPairInput (Matrix.cauchyNat (ZMod 5) 2) B) ↔
          v = (Matrix.cauchyNat (ZMod 5) 2 * B) i j) ∧
      2 ^ 2 * 1 ≤ 12 * 2 * Nat.clog 5 P.size := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let G := matVec2Graph (Matrix.cauchyNat (ZMod 5) 2)
  obtain ⟨P, hsize, heval, htime⟩ := G.exists_program_runsInTime
  have hsz7 : P.size = 7 := by
    rw [hsize]
    simp [Fintype.card_option, ZMod.card]
  have hspec : ∀ B : Matrix (Fin 2) (Fin 1) (ZMod 5), ∀ i j v,
      ((i, j), v) ∈ P.eval (matPairInput (Matrix.cauchyNat (ZMod 5) 2) B) ↔
        v = (Matrix.cauchyNat (ZMod 5) 2 * B) i j := by
    intro B i j v
    rw [heval, G.evalNode_branch _ (by rfl), List.nil_append,
      G.evalNode_branch _ (by rfl), G.evalNode_sink _ (by rfl), List.append_nil]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hlb := fixedMatMul_labeled_timeSpace_lower_bound_of_isTotallyRegular
    (Matrix.isTotallyRegular_cauchyNat_zmod (q := 5) (N := 2) (by decide)) P htime hspec
  rw [ZMod.card 5] at hlb
  exact ⟨P, hsz7, htime, hspec, hlb⟩

/-- Concrete instantiations of `exists_schoolbook_matMul_program` and
`matMul_ordered_timeSpace_lower_bound` at `n = 0, 1, 2` over `ZMod 2`. -/
theorem witness_schoolbook_matMul :
    (∃ P : MultiOutputBranchingProgram ((Fin 0 × Fin 0) ⊕ (Fin 0 × Fin 0)) (ZMod 2) (ZMod 2),
      P.size = 1 ∧ P.RunsInTime 0 ∧
      (∀ A B : Matrix (Fin 0) (Fin 0) (ZMod 2), P.eval (matPairInput A B) = rowMajorList (A * B)) ∧
      0 ^ 3 ≤ 144 * 0 * Nat.clog 2 P.size) ∧
    (∃ P : MultiOutputBranchingProgram ((Fin 1 × Fin 1) ⊕ (Fin 1 × Fin 1)) (ZMod 2) (ZMod 2),
      P.size = 7 ∧ P.RunsInTime 2 ∧
      (∀ A B : Matrix (Fin 1) (Fin 1) (ZMod 2), P.eval (matPairInput A B) = rowMajorList (A * B)) ∧
      1 ^ 3 ≤ 144 * 2 * Nat.clog 2 P.size) ∧
    (∃ P : MultiOutputBranchingProgram ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) (ZMod 2) (ZMod 2),
      P.size = 49 ∧ P.RunsInTime 16 ∧
      (∀ A B : Matrix (Fin 2) (Fin 2) (ZMod 2), P.eval (matPairInput A B) = rowMajorList (A * B)) ∧
      2 ^ 3 ≤ 144 * 16 * Nat.clog 2 P.size) := by
  obtain ⟨P0, hs0, hT0, he0⟩ := exists_schoolbook_matMul_program 0 (ZMod 2)
  obtain ⟨P1, hs1, hT1, he1⟩ := exists_schoolbook_matMul_program 1 (ZMod 2)
  obtain ⟨P2, hs2, hT2, he2⟩ := exists_schoolbook_matMul_program 2 (ZMod 2)
  rw [ZMod.card 2] at hs0 hs1 hs2
  exact ⟨⟨P0, hs0, hT0, he0, by
      have hlb := matMul_ordered_timeSpace_lower_bound P0 hT0 he0
      rw [ZMod.card 2] at hlb
      exact hlb⟩,
    ⟨P1, hs1, hT1, he1, by
      have hlb := matMul_ordered_timeSpace_lower_bound P1 hT1 he1
      rw [ZMod.card 2] at hlb
      exact hlb⟩,
    ⟨P2, hs2, hT2, he2, by
      have hlb := matMul_ordered_timeSpace_lower_bound P2 hT2 he2
      rw [ZMod.card 2] at hlb
      exact hlb⟩⟩

/-! ### 4. Native `0`-tape `Turing.MultiTapeTM` `n = 1` `ZMod 2` multiplication witness -/

private def mul1TM : Turing.MultiTapeTM 0 Bool (Option Bool) :=
  Turing.MultiTapeTM.ofTr none fun st inp _ =>
    match st with
    | none =>
      { inputTape := .pos
        workTapes := Fin.elim0
        output := none
        state := some (some (inp.getD false)) }
    | some b0 =>
      { inputTape := .zero
        workTapes := Fin.elim0
        output := some (b0 && inp.getD false)
        state := none }

/-- Concrete `0`-tape `Turing.MultiTapeTM` computing `1 × 1` `ZMod 2` matrix multiplication in
`T = 2` steps and `s = 0` space, instantiating both
`Turing.MultiTapeTM.matMul_timeSpace_lower_bound` and
`Turing.MultiTapeTM.matMul_linearSpace_lower_bound`. -/
theorem witness_mul1TM :
    ∃ tm : Turing.MultiTapeTM 0 Bool (Option Bool),
      (∀ A B : Matrix (Fin 1) (Fin 1) (ZMod 2), tm.RunsInSpace (encodeMatPair A B) 0) ∧
      (∀ A B : Matrix (Fin 1) (Fin 1) (ZMod 2),
        (tm.runFrom (tm.initCfg (encodeMatPair A B)) 2).output = encodeMatBits (A * B)) ∧
      (1 ^ 3 ≤ 144 * 2 *
        Nat.clog 2 ((2 + 1) * (2 * 1 * 1 + 2) *
          Fintype.card (Turing.BoundedStorage Bool (Option Bool) (fun _ : Fin 0 => 0)) * 3)) ∧
      (1 ^ 3 ≤ 144 * 2 *
        (Turing.storageBoundExp Bool 0 * (0 + 1) * 0 +
          Nat.clog 2 (Turing.storageBoundBase Bool (Option Bool) 0) +
          Nat.clog 2 (2 + 1) + Nat.clog 2 (2 * 1 * 1 + 2) + 2)) := by
  have hspace : ∀ A B : Matrix (Fin 1) (Fin 1) (ZMod 2),
      mul1TM.RunsInSpace (encodeMatPair A B) 0 :=
    fun _ _ => Turing.MultiTapeNTM.runsInSpace_zero_tapes _ _ _
  have hencB : ∀ C : Matrix (Fin 1) (Fin 1) (ZMod 2),
      encodeMatBits C = [decide (C 0 0 = 1)] := fun C => by
    rw [encodeMatBits_eq, rowMajorList_eq]
    rfl
  have hspec : ∀ A B : Matrix (Fin 1) (Fin 1) (ZMod 2),
      (mul1TM.runFrom (mul1TM.initCfg (encodeMatPair A B)) 2).output = encodeMatBits (A * B) := by
    intro A B
    set w := encodeMatPair A B
    have hw_eq : w = [decide (A 0 0 = 1), decide (B 0 0 = 1)] := by
      simp only [w, encodeMatPair_eq, hencB, List.singleton_append]
    have hw_len : w.length = 2 := by
      rw [hw_eq]
      rfl
    set c0 := mul1TM.initCfg w
    have hinp0 : c0.inputSymbol = some (w[0]'(by rw [hw_len]; omega)) :=
      Turing.inputSymbolInner 0 rfl (by rw [hw_len]; omega)
    have hstep1 : mul1TM.runFrom c0 1 = mul1TM.step c0 := Function.iterate_succ_apply' _ 0 c0
    have hst0 : c0.state = some none := rfl
    have hc1_st : (mul1TM.runFrom c0 1).state = some (some (w[0]'(by rw [hw_len]; omega))) := by
      rw [hstep1, Turing.MultiTapeTM.step_of_state hst0]
      simp [mul1TM, Turing.MultiTapeTM.tr_ofTr, hinp0]
    have hc1_out : (mul1TM.runFrom c0 1).output = [] := by
      rw [hstep1, Turing.MultiTapeTM.step_of_state hst0]
      simp only [mul1TM, Turing.MultiTapeTM.tr_ofTr, hinp0, Option.getD_some]
      rw [Turing.Action.apply_output]
      rfl
    have hc1_pos : (mul1TM.runFrom c0 1).inputPos.val = 2 := by
      rw [hstep1, Turing.MultiTapeTM.step_of_state hst0]
      simp only [mul1TM, Turing.MultiTapeTM.tr_ofTr, hinp0, Option.getD_some]
      rw [Turing.Action.apply_inputPos]
      have hmv := Turing.val_moveInputPos_eq c0.inputPos .pos
      have hc0_pos : c0.inputPos.val = 1 := rfl
      simp only [SignType.pos_eq_one, SignType.coe_one, hc0_pos, hw_len] at hmv
      have hgoal : ((Turing.moveInputPos c0.inputPos SignType.pos).val : ℤ) = (2 : ℕ) := by
        rw [SignType.pos_eq_one, hmv]
        omega
      exact_mod_cast hgoal
    have hinp1 : (mul1TM.runFrom c0 1).inputSymbol = some (w[1]'(by rw [hw_len]; omega)) :=
      Turing.inputSymbolInner 1 (by omega) (by rw [hw_len]; omega)
    have hstep2 : mul1TM.runFrom c0 2 = mul1TM.step (mul1TM.runFrom c0 1) :=
      Function.iterate_succ_apply' _ 1 c0
    rw [hstep2, Turing.MultiTapeTM.step_of_state hc1_st, Turing.Action.apply_output]
    change (mul1TM.runFrom c0 1).output ++
      (mul1TM.tr (some (w[0]'(by rw [hw_len]; omega))) (mul1TM.runFrom c0 1).inputSymbol
        (fun i => Fin.elim0 i)).output.toList = encodeMatBits (A * B)
    rw [hc1_out, hinp1, List.nil_append]
    simp only [mul1TM, Turing.MultiTapeTM.tr_ofTr, Option.getD_some, Option.toList_some, hencB]
    have hw0 : w[0]'(by rw [hw_len]; omega) = decide (A 0 0 = 1) := by simp [hw_eq]
    have hw1 : w[1]'(by rw [hw_len]; omega) = decide (B 0 0 = 1) := by simp [hw_eq]
    rw [hw0, hw1]
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton]
    rcases zmod2_eq_zero_or_one (A 0 0) with ha0 | ha1 <;>
      rcases zmod2_eq_zero_or_one (B 0 0) with hb0 | hb1
    · rw [ha0, hb0]
      decide
    · rw [ha0, hb1]
      decide
    · rw [ha1, hb0]
      decide
    · rw [ha1, hb1]
      decide
  exact ⟨mul1TM, hspace, hspec, Turing.MultiTapeTM.matMul_timeSpace_lower_bound mul1TM hspace hspec,
    Turing.MultiTapeTM.matMul_linearSpace_lower_bound mul1TM hspace hspec⟩

end CslibFrontierTests.Computability.BranchingProgram.MatrixMultiplicationTimeSpace
