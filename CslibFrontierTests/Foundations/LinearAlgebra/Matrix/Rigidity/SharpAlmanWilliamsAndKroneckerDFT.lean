/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.SharpAlmanWilliamsAndKroneckerDFT
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy

/-!
# Tests for explicit `Θ(ε² / log²(1 / ε))` Alman–Williams and Kronecker DFT non-rigidity

Client-test module for
`CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.SharpAlmanWilliamsAndKroneckerDFT`
exercising:
1. Concrete positivity and `< 1 / 2` bounds for `Matrix.explicitAlmanWilliamsEta`,
   `Matrix.explicitAlmanWilliamsDrop`, and `Matrix.explicitAlmanWilliamsThreshold`.
2. Non-vacuous finite instantiations of
   `Matrix.exists_rank_le_sylvesterHadamard_explicit_row_edits` over `ZMod 2` (`ε = 1 / 2`) and
   `ℚ` (`ε = 1 / 4`), certifying strict rank drop `B.rank < 2 ^ n`, strict per-row edit bound
   `< 2 ^ n`, and strict rigidity bound `< 4 ^ n`.
3. Non-trivial finite `n = 150, τ = 1 / 10` instantiations of
   `Matrix.rigidity_sylvesterHadamard_subpoly_le` over both `ZMod 2` and `ℚ`, certifying both
   `r < 2 ^ 150` and `(sylvesterHadamard K 150).rigidity r < 4 ^ 150`.
4. Concrete central-slice overlap-polynomial barrier checks for
   `Matrix.walsh_centralSlice_poly_row_errors_ge` over `ℚ`: exact tightness
   (`m = 2, d = 1, P(X) = 1 - 2 X`, attaining error count `1`), constant (`m = 3, d = 0`),
   quadratic polynomial (`m = 4, d = 2`), and the `m = 0, d = 1` boundary case.
5. Concrete checks of `Matrix.kroneckerDFTMatrix`, `Matrix.kroneckerDFTMatrix_apply`,
   `Matrix.rank_kroneckerDFTMatrix_eq` (composite `q = 4` over `ZMod 5` and prime `q = 2` over `ℚ`),
   and `Matrix.exists_rank_le_kroneckerDFTMatrix_band` (`A.rank ≤ 7 < 16` on `Fin 2 → Fin 4`).
6. Strictly non-trivial finite instantiations of `Matrix.exists_rank_le_kroneckerDFTMatrix_expDrop`
   and `Matrix.rigidity_kroneckerDFTMatrix_subpoly_le` for composite `q = 4` (`ZMod 5`, `ζ = 2`)
   and prime `q = 2` (`ℚ`, `ζ = -1`), strictly below `q ^ n` and `q ^ (2 * n)`.
-/

public section

namespace CslibFrontierTests.SharpAlmanWilliamsAndKroneckerDFT

open Finset Matrix

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem exp_neg_le_inv_two_pow (k : ℕ) : Real.exp (-(k : ℝ)) ≤ (1 / 2 : ℝ) ^ k := by
  have h2 : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
    calc (2 : ℝ) ^ k
        ≤ (Real.exp 1) ^ k :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) k
      _ = Real.exp (k : ℝ) := by rw [← Real.exp_natCast_mul, mul_one]
  rw [Real.exp_neg, one_div_pow, one_div]
  exact inv_anti₀ (by positivity) h2

private theorem exp_mul_qaryEntropy_lt_pow {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1 - 1 / (q : ℝ)) :
    Real.exp ((n : ℝ) * Real.qaryEntropy q α) < ((q ^ n : ℕ) : ℝ) := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < q := by linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1q_le : 1 / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr (by linarith)
  have hlt1 : Real.qaryEntropy q α < Real.qaryEntropy q (1 - 1 / (q : ℝ)) :=
    Real.qaryEntropy_strictMonoOn hq ⟨hα0, hα1.le⟩ ⟨by linarith, le_rfl⟩ hα1
  have hle2 : Real.qaryEntropy q (1 - 1 / (q : ℝ)) ≤ Real.log q :=
    Cslib.qaryEntropy_le_log hq (by linarith) (by linarith [show 0 ≤ 1 / (q : ℝ) by positivity])
  calc Real.exp ((n : ℝ) * Real.qaryEntropy q α)
      < Real.exp ((n : ℝ) * Real.log q) :=
        Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (hlt1.trans_le hle2) hn_pos)
    _ = ((q ^ n : ℕ) : ℝ) := by rw [Real.exp_natCast_mul, Real.exp_log hq_pos, Nat.cast_pow]

private theorem explicitAlmanWilliamsThreshold_pos {ε : ℝ} (hε : 0 < ε) :
    0 < explicitAlmanWilliamsThreshold ε := by
  unfold explicitAlmanWilliamsThreshold
  refine Nat.ceil_pos.mpr ?_
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hη : 0 < explicitAlmanWilliamsEta ε := by
    unfold explicitAlmanWilliamsEta; dsimp only
    have he₀ : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hden : 0 < Real.log (8 / min ε (1 / 2)) := Real.log_pos <| by
      rw [lt_div_iff₀ he₀]; linarith [min_le_right ε (1 / 2)]
    positivity
  positivity

/-- Concrete parameter positivity and range witnesses for `explicitAlmanWilliamsDrop`,
`explicitAlmanWilliamsEta`, and `explicitAlmanWilliamsThreshold`. -/
theorem witness_explicit_params :
    (0 < explicitAlmanWilliamsDrop (1 / 2) ∧ explicitAlmanWilliamsDrop (1 / 2) < 1 / 2) ∧
    (0 < explicitAlmanWilliamsDrop (1 / 100) ∧ explicitAlmanWilliamsDrop (1 / 100) < 1 / 2) ∧
    0 < explicitAlmanWilliamsEta (1 / 4) ∧
    0 < explicitAlmanWilliamsThreshold (1 / 2) := by
  refine ⟨explicitAlmanWilliamsDrop_pos (by norm_num),
    explicitAlmanWilliamsDrop_pos (by norm_num), ?_,
    explicitAlmanWilliamsThreshold_pos (by norm_num)⟩
  unfold explicitAlmanWilliamsEta; dsimp only
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hden : 0 < Real.log (8 / min (1 / 4 : ℝ) (1 / 2)) := Real.log_pos (by norm_num)
  have hmin : 0 < min (1 / 4 : ℝ) (1 / 2) := by norm_num
  positivity

/-- Non-vacuous finite instantiation of `exists_rank_le_sylvesterHadamard_explicit_row_edits` over
`ZMod 2` (`ε = 1 / 2`) certifying strict rank drop, per-row edits `< 2 ^ n`, and rigidity
`< 4 ^ n`. -/
theorem witness_explicit_row_edits_zmod2 :
    let n := explicitAlmanWilliamsThreshold (1 / 2)
    ∃ B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2),
      B.rank < 2 ^ n ∧
      (∀ x : Fin (2 ^ n),
        ({y | sylvesterHadamard (ZMod 2) n x y ≠ B x y} : Set (Fin (2 ^ n))).ncard < 2 ^ n) ∧
      (sylvesterHadamard (ZMod 2) n).rigidity
        ⌊(2 : ℝ) ^ ((1 - explicitAlmanWilliamsDrop (1 / 2)) * (n : ℝ))⌋₊ < 4 ^ n := by
  set n := explicitAlmanWilliamsThreshold (1 / 2)
  obtain ⟨B, hrank, hrows, hrig⟩ :=
    exists_rank_le_sylvesterHadamard_explicit_row_edits (ZMod 2) (ε := 1 / 2) (by norm_num)
      (n := n) le_rfl
  have hn_pos : 0 < (n : ℝ) := by
    exact_mod_cast explicitAlmanWilliamsThreshold_pos (ε := 1 / 2) (by norm_num)
  have hdrop := (explicitAlmanWilliamsDrop_pos (ε := 1 / 2) (by norm_num)).1
  have hlt_rank :
      (2 : ℝ) ^ ((1 - explicitAlmanWilliamsDrop (1 / 2)) * (n : ℝ)) < ((2 ^ n : ℕ) : ℝ) := by
    calc (2 : ℝ) ^ ((1 - explicitAlmanWilliamsDrop (1 / 2)) * (n : ℝ))
        < (2 : ℝ) ^ (n : ℝ) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by nlinarith)
      _ = ((2 ^ n : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
  have hlt_row : (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)) < ((2 ^ n : ℕ) : ℝ) := by
    calc (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ))
        < (2 : ℝ) ^ (n : ℝ) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
      _ = ((2 ^ n : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
  have hlt_rig : (2 : ℝ) ^ ((1 + (1 / 2 : ℝ)) * (n : ℝ)) < ((4 ^ n : ℕ) : ℝ) := by
    calc (2 : ℝ) ^ ((1 + (1 / 2 : ℝ)) * (n : ℝ))
        < (2 : ℝ) ^ ((2 : ℝ) * (n : ℝ)) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
      _ = ((4 ^ n : ℕ) : ℝ) := by
          rw [show (2 : ℝ) * (n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
            show (4 : ℕ) ^ n = 2 ^ (2 * n) by rw [pow_mul]; norm_num, Nat.cast_pow, Nat.cast_ofNat]
  exact ⟨B, by exact_mod_cast hrank.trans_lt hlt_rank,
    fun x => by exact_mod_cast (hrows x).trans_lt hlt_row,
    by exact_mod_cast hrig.trans_lt hlt_rig⟩

/-- Non-vacuous finite instantiation over `ℚ` (`ε = 1 / 4`). -/
theorem witness_explicit_row_edits_rat :
    let n := explicitAlmanWilliamsThreshold (1 / 4)
    ∃ B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℚ,
      B.rank < 2 ^ n ∧
      (sylvesterHadamard ℚ n).rigidity
        ⌊(2 : ℝ) ^ ((1 - explicitAlmanWilliamsDrop (1 / 4)) * (n : ℝ))⌋₊ < 4 ^ n := by
  set n := explicitAlmanWilliamsThreshold (1 / 4)
  obtain ⟨B, hrank, _, hrig⟩ :=
    exists_rank_le_sylvesterHadamard_explicit_row_edits ℚ (ε := 1 / 4) (by norm_num)
      (n := n) le_rfl
  have hn_pos : 0 < (n : ℝ) := by
    exact_mod_cast explicitAlmanWilliamsThreshold_pos (ε := 1 / 4) (by norm_num)
  have hdrop := (explicitAlmanWilliamsDrop_pos (ε := 1 / 4) (by norm_num)).1
  have hlt_rank :
      (2 : ℝ) ^ ((1 - explicitAlmanWilliamsDrop (1 / 4)) * (n : ℝ)) < ((2 ^ n : ℕ) : ℝ) := by
    calc (2 : ℝ) ^ ((1 - explicitAlmanWilliamsDrop (1 / 4)) * (n : ℝ))
        < (2 : ℝ) ^ (n : ℝ) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by nlinarith)
      _ = ((2 ^ n : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
  have hlt_rig : (2 : ℝ) ^ ((1 + (1 / 4 : ℝ)) * (n : ℝ)) < ((4 ^ n : ℕ) : ℝ) := by
    calc (2 : ℝ) ^ ((1 + (1 / 4 : ℝ)) * (n : ℝ))
        < (2 : ℝ) ^ ((2 : ℝ) * (n : ℝ)) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
      _ = ((4 ^ n : ℕ) : ℝ) := by
          rw [show (2 : ℝ) * (n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
            show (4 : ℕ) ^ n = 2 ^ (2 * n) by rw [pow_mul]; norm_num, Nat.cast_pow, Nat.cast_ofNat]
  exact ⟨B, by exact_mod_cast hrank.trans_lt hlt_rank, by exact_mod_cast hrig.trans_lt hlt_rig⟩

private theorem sylvesterHadamard_subpoly_nontrivial (K : Type*) [Field K] :
    let n : ℕ := 150
    let r := ∑ j ∈ range (⌊4 * (1 / 10 : ℝ) * (n : ℝ)⌋₊ + 2), n.choose j
    r < 2 ^ n ∧ (sylvesterHadamard K n).rigidity r < 4 ^ n := by
  set n : ℕ := 150
  obtain ⟨hr, hrig⟩ :=
    rigidity_sylvesterHadamard_subpoly_le K (τ := 1 / 10) (n := n)
      (by norm_num) le_rfl (by norm_num [n])
  have hr_lt : ((∑ j ∈ range (⌊4 * (1 / 10 : ℝ) * (n : ℝ)⌋₊ + 2), n.choose j : ℕ) : ℝ) <
      ((2 ^ n : ℕ) : ℝ) := by
    have hent := exp_mul_qaryEntropy_lt_pow (q := 2) (n := n) (by decide) (by decide)
      (α := 17 / 4 * (1 / 10 : ℝ)) (by norm_num) (by norm_num)
    rw [Real.qaryEntropy_two] at hent
    exact hr.trans_lt hent
  have hrig_lt : (((sylvesterHadamard K n).rigidity
      (∑ j ∈ range (⌊4 * (1 / 10 : ℝ) * (n : ℝ)⌋₊ + 2), n.choose j) : ℕ) : ℝ) <
      ((4 ^ n : ℕ) : ℝ) := by
    have hexp : Real.exp (-2 * (1 / 10 : ℝ) ^ 2 * (n : ℝ)) ≤ (1 / 8 : ℝ) := by
      rw [show -2 * (1 / 10 : ℝ) ^ 2 * (n : ℝ) = -(3 : ℝ) by norm_num [n]]
      exact (exp_neg_le_inv_two_pow 3).trans_eq (by norm_num)
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
    calc (((sylvesterHadamard K n).rigidity _ : ℕ) : ℝ)
        ≤ 2 * (4 : ℝ) ^ n * Real.exp (-2 * (1 / 10 : ℝ) ^ 2 * (n : ℝ)) := hrig
      _ ≤ 2 * (4 : ℝ) ^ n * (1 / 8 : ℝ) := by gcongr
      _ < (4 : ℝ) ^ n := by linarith
      _ = ((4 ^ n : ℕ) : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat]
  exact ⟨by exact_mod_cast hr_lt, by exact_mod_cast hrig_lt⟩

/-- Non-trivial finite `n = 150, τ = 1 / 10` Sylvester–Hadamard small-bandwidth rigidity witnesses
over `ZMod 2` and `ℚ`. -/
theorem witness_sylvesterHadamard_subpoly :
    let r := ∑ j ∈ range (⌊4 * (1 / 10 : ℝ) * (150 : ℝ)⌋₊ + 2), Nat.choose 150 j
    r < 2 ^ 150 ∧ (sylvesterHadamard (ZMod 2) 150).rigidity r < 4 ^ 150 ∧
      (sylvesterHadamard ℚ 150).rigidity r < 4 ^ 150 :=
  ⟨(sylvesterHadamard_subpoly_nontrivial (ZMod 2)).1,
    (sylvesterHadamard_subpoly_nontrivial (ZMod 2)).2,
    (sylvesterHadamard_subpoly_nontrivial ℚ).2⟩

/-- Exact tightness (`m = 2, d = 1, P(X) = 1 - 2 X`), constant (`m = 3, d = 0`), quadratic
(`m = 4, d = 2`), and boundary (`m = 0, d = 1`) witnesses for
`walsh_centralSlice_poly_row_errors_ge` over `ℚ`. -/
theorem witness_centralSlice_barrier :
    let P₁ : Polynomial ℚ := 1 - Polynomial.C 2 * Polynomial.X
    let x₂ : Finset (Fin 4) := {0, 1}
    let errs₂ := #(univ.filter fun y : Finset (Fin 4) =>
      y.card = 2 ∧ P₁.eval (((x₂ ∩ y).card : ℕ) : ℚ) ≠ (-1 : ℚ) ^ (x₂ ∩ y).card)
    (1 ≤ errs₂ ∧ errs₂ = 1) ∧
    2 ≤ #(univ.filter fun y : Finset (Fin 6) =>
      y.card = 3 ∧ (Polynomial.C 1 : Polynomial ℚ).eval ((({0, 1, 2} ∩ y).card : ℕ) : ℚ) ≠
        (-1 : ℚ) ^ ({0, 1, 2} ∩ y).card) ∧
    0 ≤ #(univ.filter fun y : Finset (Fin 0) =>
      y.card = 0 ∧ (Polynomial.X : Polynomial ℚ).eval (((∅ ∩ y).card : ℕ) : ℚ) ≠
        (-1 : ℚ) ^ (∅ ∩ y).card) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · let P₁ : Polynomial ℚ := 1 - Polynomial.C 2 * Polynomial.X
    let x₂ : Finset (Fin 4) := {0, 1}
    have hx₂ : x₂.card = 2 := by decide
    have hdeg : P₁.natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le 2 Polynomial.X).trans
          Polynomial.natDegree_X_le))
    have hlb := walsh_centralSlice_poly_row_errors_ge (K := ℚ) (m := 2) (d := 1) P₁ hdeg x₂ hx₂
    dsimp only at hlb
    have hlb1 : 1 ≤ #(univ.filter fun y : Finset (Fin 4) =>
        y.card = 2 ∧ P₁.eval (((x₂ ∩ y).card : ℕ) : ℚ) ≠ (-1 : ℚ) ^ (x₂ ∩ y).card) := by
      simpa [Nat.choose] using hlb
    have hsingleton : (univ.filter fun y : Finset (Fin 4) =>
        y.card = 2 ∧ P₁.eval (((x₂ ∩ y).card : ℕ) : ℚ) ≠ (-1 : ℚ) ^ (x₂ ∩ y).card) = {x₂} := by
      ext y; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨hy2, hne⟩
        have hle : (x₂ ∩ y).card ≤ 2 := (card_le_card inter_subset_left).trans_eq hx₂
        rcases (by omega : (x₂ ∩ y).card = 0 ∨ (x₂ ∩ y).card = 1 ∨ (x₂ ∩ y).card = 2) with
          hc | hc | hc
        · exfalso; apply hne; rw [hc]; simp [P₁]
        · exfalso; apply hne; rw [hc]; norm_num [P₁]
        · have h1 := eq_of_subset_of_card_le inter_subset_left (by rw [hx₂, hc])
          have h2 := eq_of_subset_of_card_le inter_subset_right (by rw [hy2, hc])
          exact h2.symm.trans h1
      · rintro rfl; refine ⟨hx₂, ?_⟩; rw [inter_self, hx₂]; norm_num [P₁]
    exact ⟨hlb1, by rw [hsingleton, card_singleton]⟩
  · have h := walsh_centralSlice_poly_row_errors_ge (K := ℚ) (m := 3) (d := 0) (Polynomial.C 1)
      (by simp) ({0, 1, 2} : Finset (Fin 6)) (by decide)
    dsimp only at h
    rw [Finset.filter_congr_decidable] at h
    have hlhs : 2 * (∑ j ∈ range (min ((3 + 1) / 2) (3 + 1 - 2 * 0) / 2), Nat.choose 3 j ^ 2) +
        min ((3 + 1) / 2) (3 + 1 - 2 * 0) % 2 *
          Nat.choose 3 (min ((3 + 1) / 2) (3 + 1 - 2 * 0) / 2) ^ 2 = 2 := by decide
    rwa [hlhs] at h
  · have h := walsh_centralSlice_poly_row_errors_ge (K := ℚ) (m := 0) (d := 1) Polynomial.X
      Polynomial.natDegree_X_le ∅ rfl
    dsimp only at h
    rwa [Finset.filter_congr_decidable] at h

private theorem isPrimitiveRoot_two_zmod5 : IsPrimitiveRoot (2 : ZMod 5) 4 :=
  IsPrimitiveRoot.mk_of_lt (2 : ZMod 5) (by decide) (by decide) fun l hl0 hlt => by
    rcases (by omega : l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl <;> decide

private theorem isPrimitiveRoot_neg_one_rat : IsPrimitiveRoot (-1 : ℚ) 2 :=
  IsPrimitiveRoot.mk_of_lt (-1 : ℚ) (by decide) (by norm_num) fun l hl0 hlt => by
    obtain rfl : l = 1 := by omega
    norm_num

/-- Kronecker DFT full-rank (`rank_kroneckerDFTMatrix_eq`) and low-rank band approximation
(`exists_rank_le_kroneckerDFTMatrix_band`) witnesses for composite `q = 4` (`ZMod 5`, `ζ = 2`) and
prime `q = 2` (`ℚ`, `ζ = -1`). -/
theorem witness_kroneckerDFT_rank_and_band :
    ¬ Nat.Prime 4 ∧
      (kroneckerDFTMatrix (ZMod 5) 4 (2 : ZMod 5) 2).rank = 16 ∧
      (kroneckerDFTMatrix ℚ 2 (-1 : ℚ) 3).rank = 8 ∧
      kroneckerDFTMatrix (ZMod 5) 4 (2 : ZMod 5) 2 ![1, 3] ![2, 1] = 2 ∧
      ∃ A : Matrix (Fin 2 → Fin 4) (Fin 2 → Fin 4) (ZMod 5),
        A.rank ≤ 7 ∧ A 0 0 = 1 ∧ A ![1, 0] ![1, 0] = 2 := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · simpa using rank_kroneckerDFTMatrix_eq (ZMod 5) isPrimitiveRoot_two_zmod5 (by decide) 2
  · simpa using rank_kroneckerDFTMatrix_eq ℚ isPrimitiveRoot_neg_one_rat (by norm_num) 3
  · simp only [kroneckerDFTMatrix_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]; decide
  · obtain ⟨A, hrank, hon⟩ := exists_rank_le_kroneckerDFTMatrix_band (ZMod 5) (q := 4) (n := 2)
      (by decide) (2 : ZMod 5) (by decide) (fun _ => 0) ![2, 1, 1]
    have hsum : (∑ m ∈ range ((∑ r : Fin 3, ((![2, 1, 1] : Fin 3 → ℕ) r - 1)) + 1),
        Nat.choose 2 m * 3 ^ m) = 7 := by decide
    rw [hsum] at hrank
    have h00 : A 0 0 = 1 := by
      rw [hon 0 0 (by decide)]
      simp only [kroneckerDFTMatrix_apply, Fin.sum_univ_two, Pi.zero_apply, Fin.val_zero]; decide
    have h10 : A ![1, 0] ![1, 0] = 2 := by
      rw [hon ![1, 0] ![1, 0] (by decide)]
      simp only [kroneckerDFTMatrix_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]; decide
    exact ⟨A, hrank, h00, h10⟩

/-- Strictly non-trivial finite instantiation of `exists_rank_le_kroneckerDFTMatrix_expDrop` for
composite `q = 4` (`ZMod 5`, `ζ = 2`, `n = 655360`). -/
theorem witness_kroneckerDFT_expDrop_q4 :
    ¬ Nat.Prime 4 ∧
    let n : ℕ := 655360
    ∃ B : Matrix (Fin n → Fin 4) (Fin n → Fin 4) (ZMod 5),
      B.rank < 4 ^ n ∧
      ∀ x : Fin n → Fin 4,
        #(univ.filter fun y => kroneckerDFTMatrix (ZMod 5) 4 (2 : ZMod 5) n x y ≠ B x y) < 4 ^ n :=
  by
  refine ⟨by decide, ?_⟩
  set n : ℕ := 655360
  obtain ⟨B, hrank, hrows⟩ := exists_rank_le_kroneckerDFTMatrix_expDrop (ZMod 5) (q := 4) (n := n)
    (by decide) (2 : ZMod 5) (by decide)
  have h4n_pos : (0 : ℝ) < ((4 ^ n : ℕ) : ℝ) := by positivity
  have hexp_rank : Real.exp (-(n : ℝ) / (32 * (4 : ℝ) ^ 6)) ≤ (1 / 32 : ℝ) := by
    rw [show -(n : ℝ) / (32 * (4 : ℝ) ^ 6) = -(5 : ℝ) by norm_num [n]]
    exact (exp_neg_le_inv_two_pow 5).trans_eq (by norm_num)
  have hrank_lt : (B.rank : ℝ) < ((4 ^ n : ℕ) : ℝ) := by
    calc (B.rank : ℝ)
        ≤ ((2 * 4 + 1 : ℕ) : ℝ) * ((4 ^ n : ℕ) : ℝ) *
            Real.exp (-(n : ℝ) / (32 * (4 : ℝ) ^ 6)) := hrank
      _ ≤ 9 * ((4 ^ n : ℕ) : ℝ) * (1 / 32 : ℝ) := by
          rw [show ((2 * 4 + 1 : ℕ) : ℝ) = 9 by norm_num]; gcongr
      _ < ((4 ^ n : ℕ) : ℝ) := by linarith
  have hexp_row : Real.exp (-(n : ℝ) / (32 * (4 : ℝ) ^ 4)) ≤ (1 / 32 : ℝ) := by
    exact (Real.exp_le_exp.mpr (by norm_num [n] : -(n : ℝ) / (32 * (4 : ℝ) ^ 4) ≤ -(5 : ℝ))).trans
      ((exp_neg_le_inv_two_pow 5).trans_eq (by norm_num))
  refine ⟨B, by exact_mod_cast hrank_lt, fun x => ?_⟩
  have hx := hrows x
  rw [Finset.filter_congr_decidable] at hx
  have hx_lt : ((#(univ.filter fun y =>
      kroneckerDFTMatrix (ZMod 5) 4 (2 : ZMod 5) n x y ≠ B x y) : ℕ) : ℝ) < ((4 ^ n : ℕ) : ℝ) := by
    calc ((#(univ.filter fun y =>
            kroneckerDFTMatrix (ZMod 5) 4 (2 : ZMod 5) n x y ≠ B x y) : ℕ) : ℝ)
        ≤ ((4 - 1 : ℕ) : ℝ) * ((4 ^ n : ℕ) : ℝ) *
            Real.exp (-(n : ℝ) / (32 * (4 : ℝ) ^ 4)) := hx
      _ ≤ 3 * ((4 ^ n : ℕ) : ℝ) * (1 / 32 : ℝ) := by
          rw [show ((4 - 1 : ℕ) : ℝ) = 3 by norm_num]; gcongr
      _ < ((4 ^ n : ℕ) : ℝ) := by linarith
  exact_mod_cast hx_lt

/-- Strictly non-trivial finite instantiation of `rigidity_kroneckerDFTMatrix_subpoly_le` for
composite `q = 4` (`ZMod 5`, `ζ = 2`, `n = 576000`) and prime `q = 2` (`ℚ`, `ζ = -1`,
`n = 3200`). -/
theorem witness_kroneckerDFT_subpoly_q4_and_q2 :
    (let n : ℕ := 576000
     let r := ∑ m ∈ range ((4 - 1) * (⌊2 * (1 / 60 : ℝ) * (n : ℝ)⌋₊ + 1) + 1),
       n.choose m * (4 - 1) ^ m
     r < 4 ^ n ∧ (kroneckerDFTMatrix (ZMod 5) 4 (2 : ZMod 5) n).rigidity r < 4 ^ (2 * n)) ∧
    (let n : ℕ := 3200
     let r := ∑ m ∈ range ((2 - 1) * (⌊2 * (1 / 10 : ℝ) * (n : ℝ)⌋₊ + 1) + 1),
       n.choose m * (2 - 1) ^ m
     r < 2 ^ n ∧ (kroneckerDFTMatrix ℚ 2 (-1 : ℚ) n).rigidity r < 2 ^ (2 * n)) := by
  constructor
  · intro n r
    obtain ⟨hr, hrig⟩ :=
      rigidity_kroneckerDFTMatrix_subpoly_le (ZMod 5) (q := 4) (n := n) (τ := 1 / 60)
        (by decide) (by norm_num) (by norm_num) (by norm_num [n]) (2 : ZMod 5) (by decide)
    have hent := exp_mul_qaryEntropy_lt_pow (q := 4) (n := n) (by decide) (by decide)
      (α := 9 / 4 * ((4 - 1 : ℕ) : ℝ) * (1 / 60 : ℝ)) (by norm_num) (by norm_num)
    have h4pos : (0 : ℝ) < ((4 ^ (2 * n) : ℕ) : ℝ) := by positivity
    have hexp : Real.exp (-((1 / 60 : ℝ) ^ 2) * (n : ℝ) / (2 * (4 : ℝ) ^ 2)) ≤ (1 / 32 : ℝ) := by
      rw [show -((1 / 60 : ℝ) ^ 2) * (n : ℝ) / (2 * (4 : ℝ) ^ 2) = -(5 : ℝ) by norm_num [n]]
      exact (exp_neg_le_inv_two_pow 5).trans_eq (by norm_num)
    have hrig_lt : (((kroneckerDFTMatrix (ZMod 5) 4 (2 : ZMod 5) n).rigidity r : ℕ) : ℝ) <
        ((4 ^ (2 * n) : ℕ) : ℝ) := by
      calc (((kroneckerDFTMatrix (ZMod 5) 4 (2 : ZMod 5) n).rigidity r : ℕ) : ℝ)
          ≤ ((4 * 4 : ℕ) : ℝ) * ((4 ^ (2 * n) : ℕ) : ℝ) *
              Real.exp (-((1 / 60 : ℝ) ^ 2) * (n : ℝ) / (2 * (4 : ℝ) ^ 2)) := hrig
        _ ≤ 16 * ((4 ^ (2 * n) : ℕ) : ℝ) * (1 / 32 : ℝ) := by
            rw [show ((4 * 4 : ℕ) : ℝ) = 16 by norm_num]; gcongr
        _ = (1 / 2 : ℝ) * ((4 ^ (2 * n) : ℕ) : ℝ) := by ring
        _ < ((4 ^ (2 * n) : ℕ) : ℝ) := mul_lt_of_lt_one_left h4pos (by norm_num)
    exact ⟨by exact_mod_cast hr.trans_lt hent, by exact_mod_cast hrig_lt⟩
  · intro n r
    obtain ⟨hr, hrig⟩ :=
      rigidity_kroneckerDFTMatrix_subpoly_le ℚ (q := 2) (n := n) (τ := 1 / 10)
        (by decide) (by norm_num) (by norm_num) (by norm_num [n]) (-1 : ℚ) (by norm_num)
    have hent := exp_mul_qaryEntropy_lt_pow (q := 2) (n := n) (by decide) (by decide)
      (α := 9 / 4 * ((2 - 1 : ℕ) : ℝ) * (1 / 10 : ℝ)) (by norm_num) (by norm_num)
    have h2pos : (0 : ℝ) < ((2 ^ (2 * n) : ℕ) : ℝ) := by positivity
    have hexp : Real.exp (-((1 / 10 : ℝ) ^ 2) * (n : ℝ) / (2 * (2 : ℝ) ^ 2)) ≤ (1 / 16 : ℝ) := by
      rw [show -((1 / 10 : ℝ) ^ 2) * (n : ℝ) / (2 * (2 : ℝ) ^ 2) = -(4 : ℝ) by norm_num [n]]
      exact (exp_neg_le_inv_two_pow 4).trans_eq (by norm_num)
    have hrig_lt : (((kroneckerDFTMatrix ℚ 2 (-1 : ℚ) n).rigidity r : ℕ) : ℝ) <
        ((2 ^ (2 * n) : ℕ) : ℝ) := by
      calc (((kroneckerDFTMatrix ℚ 2 (-1 : ℚ) n).rigidity r : ℕ) : ℝ)
          ≤ ((4 * 2 : ℕ) : ℝ) * ((2 ^ (2 * n) : ℕ) : ℝ) *
              Real.exp (-((1 / 10 : ℝ) ^ 2) * (n : ℝ) / (2 * (2 : ℝ) ^ 2)) := hrig
        _ ≤ 8 * ((2 ^ (2 * n) : ℕ) : ℝ) * (1 / 16 : ℝ) := by
            rw [show ((4 * 2 : ℕ) : ℝ) = 8 by norm_num]; gcongr
        _ = (1 / 2 : ℝ) * ((2 ^ (2 * n) : ℕ) : ℝ) := by ring
        _ < ((2 ^ (2 * n) : ℕ) : ℝ) := mul_lt_of_lt_one_left h2pos (by norm_num)
    exact ⟨by exact_mod_cast hr.trans_lt hent, by exact_mod_cast hrig_lt⟩

end CslibFrontierTests.SharpAlmanWilliamsAndKroneckerDFT
